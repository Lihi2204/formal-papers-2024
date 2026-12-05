module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Xin Mao, Can Chen,
   "Controllability and Observability of Temporal Hypergraphs", arXiv:2408.12085 (v1),
   https://arxiv.org/abs/2408.12085. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.TimeVarying
public import Papers.arxiv_2408_12085.Controllability

import PaperLib.LinearAlgebra.KalmanObservability.RankSupport
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.Exponential
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Time-Varying Linear Controllability Sufficiency, Drift Obstruction, and Case-2 Refutations

This module completes the Section III controllability analysis of *Controllability and
Observability of Temporal Hypergraphs* by Anqi Dong, Xin Mao, and Can Chen (`arXiv:2408.12085v1`)
under standard Lean axioms:

1. **Repaired Corollary 3 (`manuscript.tex:274-287`) — Time-varying linear controllability**:
   - `linearCtrlBlock_eq_neg_one_pow_smul_silvermanMeadows`: exact sign-alternating bridge
     $M_i(t) = (-1)^i K_i(t)$ between the paper's linear controllability blocks and the
     Silverman–Meadows differential sequence `Matrix.silvermanMeadows`.
   - `isContinuousControllableOn_of_rank_linearControllabilityMatrix`: full rank of
     `linearControllabilityMatrix` at $t_0$ implies continuous-time linear controllability on
     $[t_0, t_1]$ for every $t_1 > t_0$.
   - `isLocallyWeaklyControllableAt_of_rank_linearControllabilityMatrix` and
     `isWeaklyControllable_of_rank_linearControllabilityMatrix`: full rank at $t_0$ (resp. for all
     $t_0 > 0$) implies local weak controllability (resp. global weak controllability) for $k = 2$.
   - `isWeaklyControllable_const_two_iff_rank`: exact equivalence between weak controllability and
     Kalman rank $n$ in the time-invariant linear case $k = 2$.
   - `rampLinearA`, `rampLinearB`, `isWeaklyControllable_rampLinear`: non-degenerate time-varying
     single-input witness on $\mathbb{R}^2$ whose input matrix has rank $1 < 2$ at every instant
     while `linearControllabilityMatrix` has rank $2$.
2. **Higher-order drift obstruction and formal Case-2 refutations**:
   - `errataDriftTensor`, `errataDriftA`, `errataDriftB` ($n = 2$, $k = 3$): symmetric 3-uniform
     system $\dot{x}_0 = 2 x_0 x_1 + u$, $\dot{x}_1 = x_0^2$ where $x_1(t)$ is nondecreasing
     along every controlled trajectory (`errataDrift_coord1_monotone`), refuting local weak
     controllability (`not_isLocallyWeaklyControllableAt_errataDrift`) even though both
     `lieControllabilityMatrix` and `homoLieControllabilityMatrix` have full rank $2$ at
     $([1, 0]^\top, t_0)$.
   - `refute_prop1_paperControllabilityMatrix_sufficiency`,
     `refute_cor2_homoPaperControllabilityMatrix_sufficiency`, `refute_prop1_cor3_necessity`,
     `refute_lieControllabilityMatrix_necessity`,
     `refute_cor3_linearControllabilityMatrix_necessity`, and
     `refute_lieControllabilityMatrix_sufficiency_for_def3`: formal Case-2 refutations of
     the false sufficiency and necessity claims under all standing hypotheses.
-/

@[expose] public section

open scoped Finset Matrix Topology ContDiff

namespace Papers.arxiv_2408_12085

/-! ### Section 1: Repaired Corollary 3 — Time-Varying Linear Controllability -/

section LinearControllability

open scoped Matrix.Norms.Elementwise

private lemma contDiff_silvermanMeadows_entries {n m : ℕ} {A₂ : ℝ → CubicTensor 2 n ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : ∀ idx, ContDiff ℝ ∞ (fun t ↦ A₂ t idx))
    (hB : ∀ r q, ContDiff ℝ ∞ (fun t ↦ B t r q)) :
    ∀ (i : ℕ) (r : Fin n) (q : Fin m),
      ContDiff ℝ ∞ (fun t ↦ Matrix.silvermanMeadows (fun s ↦ (A₂ s).toMatrix) B i t r q)
  | 0, r, q => hB r q
  | i + 1, r, q => by
    have ih := contDiff_silvermanMeadows_entries hA hB i
    have heq : (fun t ↦ Matrix.silvermanMeadows (fun s ↦ (A₂ s).toMatrix) B (i + 1) t r q) =
        fun t ↦ -(∑ l : Fin n, A₂ t ![r, l] *
          Matrix.silvermanMeadows (fun s ↦ (A₂ s).toMatrix) B i t l q) +
          deriv (fun s ↦ Matrix.silvermanMeadows (fun s' ↦ (A₂ s').toMatrix) B i s r q) t := by
      funext t
      rw [Matrix.silvermanMeadows_succ, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply]
      congr 1
      have hpi : HasDerivAt
          (fun s r' q' ↦ Matrix.silvermanMeadows (fun s' ↦ (A₂ s').toMatrix) B i s r' q')
          (fun r' q' ↦ deriv (fun s ↦ Matrix.silvermanMeadows (fun s' ↦ (A₂ s').toMatrix) B i s
            r' q') t) t := by
        rw [hasDerivAt_pi]; intro r'; rw [hasDerivAt_pi]; intro q'
        exact ((ih r' q').differentiable (by simp) t).hasDerivAt
      exact congrFun (congrFun hpi.deriv r) q
    rw [heq]
    exact (ContDiff.sum fun l _ ↦ (hA ![r, l]).mul (ih l q)).neg.add (ContDiff.deriv' (ih r q))

/-- Bridge between the linear controllability blocks `linearCtrlBlock` and the Silverman–Meadows
differential sequence: `M_i(t) = (-1)^i K_i(t)` for all `i : ℕ` and `t : ℝ`. -/
theorem linearCtrlBlock_eq_neg_one_pow_smul_silvermanMeadows {n m : ℕ}
    (A₂ : ℝ → CubicTensor 2 n ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (hA : ∀ idx, ContDiff ℝ ∞ (fun t ↦ A₂ t idx))
    (hB : ∀ r q, ContDiff ℝ ∞ (fun t ↦ B t r q)) :
    ∀ (i : ℕ) (t : ℝ),
      linearCtrlBlock A₂ B i t =
        (-1 : ℝ) ^ i • Matrix.silvermanMeadows (fun s ↦ (A₂ s).toMatrix) B i t
  | 0, t => by simp [linearCtrlBlock_zero, Matrix.silvermanMeadows_zero]
  | i + 1, t => by
    have hK_cd := contDiff_silvermanMeadows_entries hA hB i
    have ih_fun : linearCtrlBlock A₂ B i =
        fun s ↦ (-1 : ℝ) ^ i • Matrix.silvermanMeadows (fun s' ↦ (A₂ s').toMatrix) B i s :=
      funext fun s ↦ linearCtrlBlock_eq_neg_one_pow_smul_silvermanMeadows A₂ B hA hB i s
    ext r q
    have hderiv_lhs : deriv (fun s r' ↦ linearCtrlBlock A₂ B i s r' q) t r =
        (-1 : ℝ) ^ i *
          deriv (fun s ↦ Matrix.silvermanMeadows (fun s' ↦ (A₂ s').toMatrix) B i s r q) t := by
      have hd_col : HasDerivAt (fun s r' ↦ linearCtrlBlock A₂ B i s r' q)
          (fun r' ↦ (-1 : ℝ) ^ i *
            deriv (fun s ↦ Matrix.silvermanMeadows (fun s' ↦ (A₂ s').toMatrix) B i s r' q) t)
          t := by
        have hfun : (fun s r' ↦ linearCtrlBlock A₂ B i s r' q) = fun s r' ↦ (-1 : ℝ) ^ i *
            Matrix.silvermanMeadows (fun s' ↦ (A₂ s').toMatrix) B i s r' q := by
          funext s r'; rw [ih_fun]; rfl
        rw [hfun, hasDerivAt_pi]
        intro r'
        exact ((hK_cd r' q).differentiable (by simp) t).hasDerivAt.const_mul ((-1 : ℝ) ^ i)
      exact congrFun hd_col.deriv r
    have hderiv_rhs : deriv (Matrix.silvermanMeadows (fun s ↦ (A₂ s).toMatrix) B i) t r q =
        deriv (fun s ↦ Matrix.silvermanMeadows (fun s' ↦ (A₂ s').toMatrix) B i s r q) t := by
      have hpi : HasDerivAt
          (fun s r' q' ↦ Matrix.silvermanMeadows (fun s' ↦ (A₂ s').toMatrix) B i s r' q')
          (fun r' q' ↦ deriv (fun s ↦ Matrix.silvermanMeadows (fun s' ↦ (A₂ s').toMatrix) B i s
            r' q') t) t := by
        rw [hasDerivAt_pi]; intro r'; rw [hasDerivAt_pi]; intro q'
        exact ((hK_cd r' q').differentiable (by simp) t).hasDerivAt
      exact congrFun (congrFun hpi.deriv r) q
    rw [linearCtrlBlock_succ, Matrix.sub_apply, Matrix.of_apply, hderiv_lhs, ih_fun,
      Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.silvermanMeadows_succ,
      Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul, hderiv_rhs, pow_succ]
    ring

private lemma silvermanMeadowsWithin_Icc_eq_silvermanMeadows {n m : ℕ}
    {A₂ : ℝ → CubicTensor 2 n ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : ∀ idx, ContDiff ℝ ∞ (fun t ↦ A₂ t idx))
    (hB : ∀ r q, ContDiff ℝ ∞ (fun t ↦ B t r q))
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    ∀ (j : ℕ) {t : ℝ}, t ∈ Set.Icc t₀ t₁ →
      Matrix.silvermanMeadowsWithin (fun s ↦ (A₂ s).toMatrix) B (Set.Icc t₀ t₁) j t =
        Matrix.silvermanMeadows (fun s ↦ (A₂ s).toMatrix) B j t
  | 0, _, _ => rfl
  | j + 1, t, hmem => by
    have hK_cd := contDiff_silvermanMeadows_entries hA hB j
    have hd_global : HasDerivAt (Matrix.silvermanMeadows (fun s ↦ (A₂ s).toMatrix) B j)
        (deriv (Matrix.silvermanMeadows (fun s ↦ (A₂ s).toMatrix) B j) t) t :=
      (differentiableAt_pi.mpr fun r ↦ differentiableAt_pi.mpr fun q ↦
        (hK_cd r q).differentiable (by simp) t).hasDerivAt
    have hd_within : HasDerivWithinAt
        (Matrix.silvermanMeadowsWithin (fun s ↦ (A₂ s).toMatrix) B (Set.Icc t₀ t₁) j)
        (deriv (Matrix.silvermanMeadows (fun s ↦ (A₂ s).toMatrix) B j) t) (Set.Icc t₀ t₁) t :=
      hd_global.hasDerivWithinAt.congr
        (fun s hs ↦ silvermanMeadowsWithin_Icc_eq_silvermanMeadows hA hB ht j hs)
        (silvermanMeadowsWithin_Icc_eq_silvermanMeadows hA hB ht j hmem)
    have hdw : derivWithin
        (Matrix.silvermanMeadowsWithin (fun s ↦ (A₂ s).toMatrix) B (Set.Icc t₀ t₁) j)
        (Set.Icc t₀ t₁) t =
        deriv (Matrix.silvermanMeadows (fun s ↦ (A₂ s).toMatrix) B j) t :=
      hd_within.derivWithin (uniqueDiffOn_Icc ht t hmem)
    rw [Matrix.silvermanMeadowsWithin_succ, Matrix.silvermanMeadows_succ,
      silvermanMeadowsWithin_Icc_eq_silvermanMeadows hA hB ht j hmem, hdw]

/-- **Repaired Corollary 3 (continuous-time LTV sufficiency)**: when `0 < n` and the linear
time-varying controllability matrix `linearControllabilityMatrix A₂ B t₀` has full rank `n`, the
continuous-time LTV system `ẋ = A₂(t) x + B(t) u` is controllable on `[t₀, t₁]` for every
`t₁ > t₀`. -/
theorem isContinuousControllableOn_of_rank_linearControllabilityMatrix {n m : ℕ} (hn : 0 < n)
    {A₂ : ℝ → CubicTensor 2 n ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : ∀ idx, ContDiff ℝ ∞ (fun t ↦ A₂ t idx))
    (hB : ∀ r q, ContDiff ℝ ∞ (fun t ↦ B t r q))
    {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hrank : (linearControllabilityMatrix A₂ B t₀).rank = n) :
    Matrix.IsContinuousControllableOn (fun s ↦ (A₂ s).toMatrix) B t₀ t₁ := by
  let Amat : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ (A₂ s).toMatrix
  have hAmat_cd : ContDiff ℝ ∞ Amat := contDiff_pi.mpr fun r ↦ contDiff_pi.mpr fun l ↦ hA ![r, l]
  have hB_cd : ContDiff ℝ ∞ B := contDiff_pi.mpr fun r ↦ contDiff_pi.mpr fun q ↦ hB r q
  let M : Matrix (Fin n) (Fin ((n - 1) + 1) × Fin m) ℝ :=
    Matrix.silvermanMeadowsBlock
      (fun j ↦ Matrix.silvermanMeadowsWithin Amat B (Set.Icc t₀ t₁) j t₀) (n - 1)
  set e : Fin n ≃ Fin ((n - 1) + 1) := finCongr (Nat.sub_add_cancel hn).symm
  have hM_entry (r : Fin n) (i : Fin n) (q : Fin m) :
      linearControllabilityMatrix A₂ B t₀ r (i, q) = (-1 : ℝ) ^ i.val * M r (e i, q) := by
    rw [linearControllabilityMatrix_apply,
      linearCtrlBlock_eq_neg_one_pow_smul_silvermanMeadows A₂ B hA hB i.val t₀,
      Matrix.smul_apply, smul_eq_mul]
    congr 1
    dsimp only [M, Matrix.silvermanMeadowsBlock_apply, e, finCongr_apply, Fin.cast_mk]
    exact congrFun (congrFun (silvermanMeadowsWithin_Icc_eq_silvermanMeadows hA hB ht i.val
      (Set.left_mem_Icc.mpr ht.le)).symm r) q
  have hrng : LinearMap.range M.mulVecLin =
      LinearMap.range (linearControllabilityMatrix A₂ B t₀).mulVecLin := by
    ext y; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨fun p ↦ (-1 : ℝ) ^ p.1.val * v (e p.1, p.2), ?_⟩
      ext r; simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      conv_rhs => rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hM_entry]
      have hsign : (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ i.val = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℝ) ^ i.val * M r (e i, q) * ((-1 : ℝ) ^ i.val * v (e i, q))
          = ((-1 : ℝ) ^ i.val * (-1 : ℝ) ^ i.val) * (M r (e i, q) * v (e i, q)) := by ac_rfl
        _ = M r (e i, q) * v (e i, q) := by rw [hsign, one_mul]
    · rintro ⟨u, rfl⟩
      refine ⟨fun p ↦ (-1 : ℝ) ^ (e.symm p.1).val * u (e.symm p.1, p.2), ?_⟩
      ext r; simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      conv_lhs => rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [e.symm_apply_apply]; rw [hM_entry]; ac_rfl
  have hMrank : M.rank = Fintype.card (Fin n) := by
    rw [Matrix.rank, hrng, ← Matrix.rank, hrank, Fintype.card_fin]
  exact Matrix.isContinuousControllableOn_of_silvermanMeadowsWithin_rank
    hAmat_cd.continuous hB_cd.continuous ht (Set.left_mem_Icc.mpr ht.le)
    (hAmat_cd.contDiffOn.of_le (by simp)) (hB_cd.contDiffOn.of_le (by simp)) hMrank

/-- **Repaired Corollary 3 (local weak controllability sufficiency)**: for `k = 2`, smooth `A₂` and
`B`, if `(linearControllabilityMatrix (A 2) B t₀).rank = n`, then `(A, B, 2)` is locally weakly
controllable at `(x₀, t₀)` for every initial state `x₀ : Fin n → ℝ`. -/
theorem isLocallyWeaklyControllableAt_of_rank_linearControllabilityMatrix {n m : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (hA : ∀ idx, ContDiff ℝ ∞ (fun t ↦ A 2 t idx))
    (hB : ∀ r q, ContDiff ℝ ∞ (fun t ↦ B t r q))
    {t₀ : ℝ} (hrank : (linearControllabilityMatrix (A 2) B t₀).rank = n)
    (x₀ : Fin n → ℝ) :
    IsLocallyWeaklyControllableAt A B 2 x₀ t₀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨Set.univ, Filter.univ_mem, fun x₁ _ ↦ ⟨t₀ + 1, by linarith, 0, 0,
      isPiecewiseContinuousOn_const 0 t₀ (t₀ + 1),
      IsSmoothControlTrajectoryOn.isControlTrajectoryOn ⟨by linarith, fun t _ ↦ ?_⟩,
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
    rw [Subsingleton.elim (temporalControlRHS A B 2 ((0 : ℝ → Fin 0 → ℝ) t) ((0 : ℝ → Fin m → ℝ) t)
      t) 0]
    exact hasDerivAt_const t 0
  · let Amat : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ (A 2 s).toMatrix
    have hAmat_cont : Continuous Amat :=
      continuous_pi fun r ↦ continuous_pi fun l ↦ (hA ![r, l]).continuous
    have hctrl := isContinuousControllableOn_of_rank_linearControllabilityMatrix hn hA hB
      (by linarith : t₀ < t₀ + 1) hrank
    refine ⟨Set.univ, Filter.univ_mem, fun x₁ _ ↦ ?_⟩
    let y₀ : Fin n → ℝ := x₀ - Matrix.stateTransitionMatrix Amat t₀ (t₀ + 1) *ᵥ x₁
    obtain ⟨u, z, hu, hz₀, hz₁, hz_deriv⟩ := hctrl y₀
    let x : ℝ → Fin n → ℝ := fun t ↦ z t + Matrix.stateTransitionMatrix Amat t (t₀ + 1) *ᵥ x₁
    refine ⟨t₀ + 1, by linarith, u, x, Continuous.isPiecewiseContinuousOn hu t₀ (t₀ + 1),
      IsSmoothControlTrajectoryOn.isControlTrajectoryOn ⟨by linarith, fun t _ ↦ ?_⟩, ?_, ?_⟩
    · let evalX₁ : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) :=
        { toFun := fun M ↦ M *ᵥ x₁
          map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ x₁
          map_smul' := fun c M ↦ Matrix.smul_mulVec c M x₁
          cont := by
            refine continuous_pi fun i ↦ ?_
            change Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ ∑ j : Fin n, M i j * x₁ j
            exact continuous_finsetSum _ fun j _ ↦
              ((continuous_apply j).comp (continuous_apply i :
                Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i)).mul continuous_const }
      have hΦ_deriv : HasDerivAt (fun τ ↦ Matrix.stateTransitionMatrix Amat τ (t₀ + 1) *ᵥ x₁)
          (Amat t *ᵥ (Matrix.stateTransitionMatrix Amat t (t₀ + 1) *ᵥ x₁)) t := by
        have hd := evalX₁.hasFDerivAt.comp_hasDerivAt t
          (Matrix.hasDerivAt_stateTransitionMatrix_left hAmat_cont t (t₀ + 1))
        refine hd.congr_deriv ?_
        change (Amat t * Matrix.stateTransitionMatrix Amat t (t₀ + 1)) *ᵥ x₁ = _
        rw [Matrix.mulVec_mulVec]
      refine ((hz_deriv t).add hΦ_deriv).congr_deriv ?_
      rw [temporalControlRHS_def, temporalHypergraphDrift_two]
      change (Amat t *ᵥ z t + B t *ᵥ u t) +
          Amat t *ᵥ (Matrix.stateTransitionMatrix Amat t (t₀ + 1) *ᵥ x₁) =
        Amat t *ᵥ (z t + Matrix.stateTransitionMatrix Amat t (t₀ + 1) *ᵥ x₁) + B t *ᵥ u t
      rw [Matrix.mulVec_add]; abel
    · simp [x, y₀, hz₀]
    · simp [x, hz₁, Matrix.stateTransitionMatrix_self hAmat_cont (t₀ + 1)]

/-- **Repaired Corollary 3 (global weak controllability sufficiency)**: for `k = 2`, smooth `A₂` and
`B`, if `(linearControllabilityMatrix (A 2) B t₀).rank = n` for all `t₀ > 0`, then `(A, B, 2)` is
weakly controllable. -/
theorem isWeaklyControllable_of_rank_linearControllabilityMatrix {n m : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (hA : ∀ idx, ContDiff ℝ ∞ (fun t ↦ A 2 t idx))
    (hB : ∀ r q, ContDiff ℝ ∞ (fun t ↦ B t r q))
    (hrank : ∀ t₀ > 0, (linearControllabilityMatrix (A 2) B t₀).rank = n) :
    IsWeaklyControllable A B 2 :=
  fun x₀ t₀ ht₀ ↦
    isLocallyWeaklyControllableAt_of_rank_linearControllabilityMatrix A B hA hB (hrank t₀ ht₀) x₀

end LinearControllability

section TimeInvariantEquivalence

open scoped Matrix.Norms.Operator

private lemma dotProduct_exp_mulVec_eq_zero {n m : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {w : Fin n → ℝ}
    (hw : ∀ (j : ℕ) (u : Fin m → ℝ), w ⬝ᵥ ((A₀ ^ j * B₀) *ᵥ u) = 0)
    (τ : ℝ) (u : Fin m → ℝ) :
    w ⬝ᵥ ((NormedSpace.exp (τ • A₀) * B₀) *ᵥ u) = 0 := by
  let Llin : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ w ⬝ᵥ ((M * B₀) *ᵥ u)
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mul, Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul] }
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := Llin.toContinuousLinearMap
  have hsum : Summable (fun j : ℕ ↦ ((Nat.factorial j : ℝ)⁻¹ • (τ • A₀) ^ j)) :=
    (NormedSpace.expSeries_summable (𝕂 := ℝ) (τ • A₀)).congr fun j ↦ by
      simp [NormedSpace.expSeries_apply_eq]
  change L (NormedSpace.exp (τ • A₀)) = 0
  rw [NormedSpace.exp_eq_tsum ℝ]
  change L (∑' j : ℕ, ((Nat.factorial j : ℝ)⁻¹ • (τ • A₀) ^ j)) = 0
  rw [L.map_tsum hsum]
  have h0 : ∀ j : ℕ, L ((Nat.factorial j : ℝ)⁻¹ • (τ • A₀) ^ j) = 0 := by
    intro j; rw [map_smul, smul_eq_mul, smul_pow]
    change (Nat.factorial j : ℝ)⁻¹ * L ((τ ^ j) • (A₀ ^ j)) = 0
    have hj : L (A₀ ^ j) = 0 := hw j u
    rw [map_smul, smul_eq_mul, hj, mul_zero, mul_zero]
  simp [h0]

/-- **Time-Invariant Exact Equivalence (`k = 2`)**: when `A 2 t = A₂₀` and `B t = B₀` are constant,
`(A, fun _ ↦ B₀, 2)` is weakly controllable if and only if
`(linearControllabilityMatrix (fun _ ↦ A₂₀) (fun _ ↦ B₀) 0).rank = n`. -/
theorem isWeaklyControllable_const_two_iff_rank {n m : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (A₂₀ : CubicTensor 2 n ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (hA : ∀ t, A 2 t = A₂₀) :
    IsWeaklyControllable A (fun _ ↦ B₀) 2 ↔
      (linearControllabilityMatrix (fun _ ↦ A₂₀) (fun _ ↦ B₀) 0).rank = n := by
  constructor
  · intro hctrl; by_contra hne
    let C := linearControllabilityMatrix (fun _ ↦ A₂₀) (fun _ ↦ B₀) 0
    have hlt : C.rank < n := lt_of_le_of_ne (C.rank_le_card_height.trans (by simp)) hne
    have hsum := Matrix.rank_add_finrank_ker_vecMulLinear C; rw [Fintype.card_fin] at hsum
    have hpos : 0 < Module.finrank ℝ (LinearMap.ker C.vecMulLinear) := by omega
    obtain ⟨⟨w, hCw⟩, hw0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    have hw : w ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
    have hW_orth : ∀ v ∈ Matrix.controllabilitySubspace A₂₀.toMatrix B₀, w ⬝ᵥ v = 0 := by
      rintro v ⟨u, rfl⟩; rw [Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec]
      have hvec : w ᵥ* Matrix.controllabilityMatrix A₂₀.toMatrix B₀ = 0 := by
        ext ⟨i, q⟩
        simpa [C, Matrix.vecMul, dotProduct, linearCtrlBlock_const] using
          congrFun hCw (⟨i.val, by simpa using i.isLt⟩, q)
      rw [hvec, zero_dotProduct]
    have hw_pow : ∀ (j : ℕ) (u : Fin m → ℝ), w ⬝ᵥ ((A₂₀.toMatrix ^ j * B₀) *ᵥ u) = 0 := by
      intro j u; refine hW_orth _ ?_; rw [Matrix.controllabilitySubspace_eq_reachableSubmodule]
      exact Matrix.pow_mul_mulVec_mem_reachableSubmodule A₂₀.toMatrix B₀ j u
    obtain ⟨U, hU, hreach⟩ := hctrl 0 1 zero_lt_one
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
    let S_w : ℝ := ∑ i : Fin n, |w i|
    have hSw_nonneg : 0 ≤ S_w := Finset.sum_nonneg fun i _ ↦ abs_nonneg (w i)
    let c : ℝ := δ / (2 * (S_w + 1)); have hc_pos : 0 < c := div_pos hδ (by linarith)
    let x₁ : Fin n → ℝ := c • w
    have hx₁_mem : x₁ ∈ U := by
      refine hball ?_; rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ]; intro i
      change |c * w i| < δ; rw [abs_mul, abs_of_pos hc_pos]
      have hwi : |w i| ≤ S_w :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (w j)) (Finset.mem_univ i)
      calc c * |w i| ≤ c * (S_w + 1) := mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
        _ = δ / 2 := by dsimp [c]; field_simp
        _ < δ := half_lt_self hδ
    obtain ⟨t₁, ht₁, u, x, _, ⟨_, hcont, S, hderiv⟩, hx0, hx1⟩ := hreach x₁ hx₁_mem
    let Φ : ℝ → Matrix (Fin n) (Fin n) ℝ :=
      fun s ↦ Matrix.stateTransitionMatrix (fun _ ↦ A₂₀.toMatrix) t₁ s
    let g : ℝ → ℝ := fun s ↦ w ⬝ᵥ (Φ s *ᵥ x s)
    have hΦ_cont : Continuous Φ :=
      (Matrix.continuous_stateTransitionMatrix continuous_const).comp
        (continuous_const.prodMk continuous_id)
    have hg_cont : ContinuousOn g (Set.Icc 1 t₁) := by
      have heq : g = fun s ↦ ∑ i : Fin n, w i * ∑ j : Fin n, Φ s i j * x s j := by
        funext s; simp [g, Matrix.mulVec, dotProduct]
      rw [heq]; refine continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_const.mul ?_
      refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
      have hΦij : Continuous fun s ↦ Φ s i j :=
        (continuous_apply j).comp ((continuous_apply i :
          Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i).comp hΦ_cont)
      exact hΦij.continuousOn.mul ((continuous_apply j).comp_continuousOn hcont)
    have hg_deriv : ∀ s ∈ Set.Ioo 1 t₁ \ (S : Set ℝ), HasDerivAt g 0 s := by
      intro s hs; have hxs := hderiv s hs
      rw [temporalControlRHS_def, temporalHypergraphDrift_two, hA s] at hxs
      have hΦs := Matrix.hasDerivAt_stateTransitionMatrix_right (A := fun _ ↦ A₂₀.toMatrix)
        continuous_const t₁ s
      have hprod : ∀ i j : Fin n, HasDerivAt (fun τ ↦ Φ τ i j * x τ j)
          ((-(Φ s * A₂₀.toMatrix)) i j * x s j +
            Φ s i j * (A₂₀.toMatrix *ᵥ x s + B₀ *ᵥ u s) j) s := fun i j ↦
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp hΦs i) j).mul (hasDerivAt_pi.mp hxs j)
      have hsum : HasDerivAt g
          (∑ i : Fin n, w i * ∑ j : Fin n,
            ((-(Φ s * A₂₀.toMatrix)) i j * x s j +
              Φ s i j * (A₂₀.toMatrix *ᵥ x s + B₀ *ᵥ u s) j)) s := by
        have heq : g = fun τ ↦ ∑ i : Fin n, w i * ∑ j : Fin n, Φ τ i j * x τ j := by
          funext τ; simp [g, Matrix.mulVec, dotProduct]
        rw [heq]; exact HasDerivAt.fun_sum fun i _ ↦
          (HasDerivAt.fun_sum fun j _ ↦ hprod i j).const_mul (w i)
      refine hsum.congr_deriv ?_
      have hval : (∑ i : Fin n, w i * ∑ j : Fin n,
            ((-(Φ s * A₂₀.toMatrix)) i j * x s j +
              Φ s i j * (A₂₀.toMatrix *ᵥ x s + B₀ *ᵥ u s) j)) =
          w ⬝ᵥ (-(Φ s * A₂₀.toMatrix) *ᵥ x s +
            Φ s *ᵥ (A₂₀.toMatrix *ᵥ x s + B₀ *ᵥ u s)) := by
        simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      rw [hval, Matrix.neg_mulVec, Matrix.mulVec_add, ← Matrix.mulVec_mulVec,
        neg_add_cancel_left, Matrix.mulVec_mulVec]
      change w ⬝ᵥ ((Matrix.stateTransitionMatrix (fun _ ↦ A₂₀.toMatrix) t₁ s * B₀) *ᵥ u s) = 0
      rw [Matrix.stateTransitionMatrix_const]
      exact dotProduct_exp_mulVec_eq_zero A₂₀.toMatrix B₀ hw_pow (t₁ - s) (u s)
    have hgt1 : g t₁ = g 1 := eq_of_hasDerivAt_zero_off_finset S ht₁.le hg_cont hg_deriv
    have hg1 : g 1 = 0 := by simp [g, hx0]
    have hgt1' : g t₁ = w ⬝ᵥ x₁ := by simp [g, Φ, hx1]
    rw [hgt1', hg1] at hgt1
    have hdot : c * (w ⬝ᵥ w) = 0 := by simpa [x₁, smul_dotProduct] using hgt1
    rcases mul_eq_zero.mp hdot with hc0 | hww0
    · exact hc_pos.ne' hc0
    · exact hw (dotProduct_self_eq_zero.mp hww0)
  · intro hrank; have hA_eq : (A 2) = fun _ ↦ A₂₀ := funext hA
    refine isWeaklyControllable_of_rank_linearControllabilityMatrix A (fun _ ↦ B₀)
      (fun idx ↦ by rw [hA_eq]; exact contDiff_const) (fun _ _ ↦ contDiff_const) ?_
    intro t₀ _
    have hmat : linearControllabilityMatrix (A 2) (fun _ ↦ B₀) t₀ =
        linearControllabilityMatrix (fun _ ↦ A₂₀) (fun _ ↦ B₀) 0 := by
      rw [hA_eq]; ext r ⟨i, q⟩; simp [linearControllabilityMatrix_apply, linearCtrlBlock_const]
    rwa [hmat]

end TimeInvariantEquivalence

/-- Zero temporal tensor family on `Fin 2` for the time-varying ramp witness. -/
def rampLinearA : (j : ℕ) → ℝ → CubicTensor j 2 ℝ := fun _ _ ↦ 0

lemma rampLinearA_def (j : ℕ) (t : ℝ) : rampLinearA j t = 0 := rfl

@[simp, grind =] theorem rampLinearA_apply (j : ℕ) (t : ℝ) (idx : Fin j → Fin 2) :
    rampLinearA j t idx = 0 := rfl

/-- Time-varying single-input ramp matrix `B(t) = (1, t)ᵀ` on `Fin 2`. -/
def rampLinearB : ℝ → Matrix (Fin 2) (Fin 1) ℝ := Matrix.timeVaryingRampInput

lemma rampLinearB_def (t : ℝ) : rampLinearB t = Matrix.timeVaryingRampInput t := rfl

@[simp, grind =] theorem rampLinearB_apply (t : ℝ) (i : Fin 2) (j : Fin 1) :
    rampLinearB t i j = if i = 0 then 1 else t := rfl

/-- `rampLinearA` is a symmetric temporal tensor family up to order `2`. -/
theorem isSymmetricTemporalFamily_rampLinearA : IsSymmetricTemporalFamily rampLinearA 2 :=
  fun _ _ _ _ _ ↦ rfl

/-- At every instant `t : ℝ`, `rampLinearB t` has rank strictly less than `2`. -/
theorem rank_rampLinearB_lt (t : ℝ) : (rampLinearB t).rank < 2 :=
  (rampLinearB t).rank_le_card_width.trans_lt (by simp)

/-- At every instant `t : ℝ`, `linearControllabilityMatrix (rampLinearA 2) rampLinearB t` has full
rank `2`. -/
theorem rank_linearControllabilityMatrix_rampLinear (t : ℝ) :
    (linearControllabilityMatrix (rampLinearA 2) rampLinearB t).rank = 2 := by
  have h1 : linearCtrlBlock (rampLinearA 2) rampLinearB 1 t =
      Matrix.of fun i (_ : Fin 1) ↦ if i = 0 then (0 : ℝ) else -1 := by
    rw [linearCtrlBlock_succ, linearCtrlBlock_zero]
    have hA0 : (rampLinearA 2 t).toMatrix = 0 := by ext i j; rfl
    rw [hA0, Matrix.zero_mul, zero_sub]; ext i j; fin_cases j
    have hd : HasDerivAt (fun s r' ↦ linearCtrlBlock (rampLinearA 2) rampLinearB 0 s r' 0)
        (fun r' ↦ if r' = 0 then (0 : ℝ) else 1) t := by
      rw [hasDerivAt_pi]; intro r'; fin_cases r'
      · simpa using hasDerivAt_const t (1 : ℝ)
      · exact hasDerivAt_id' t
    rw [Matrix.neg_apply, Matrix.of_apply]
    change -deriv (fun s r' ↦ linearCtrlBlock (rampLinearA 2) rampLinearB 0 s r' 0) t i = _
    rw [hd.deriv]; fin_cases i <;> simp
  let L := linearControllabilityMatrix (rampLinearA 2) rampLinearB t
  let c : Fin 2 ↪ Fin 2 × Fin 1 := ⟨fun k ↦ (k, 0), fun a b h ↦ by simpa using h⟩
  have hdet : (L.submatrix (Function.Embedding.refl (Fin 2)) c).det = -1 := by
    rw [Matrix.det_fin_two]
    dsimp only [L, c, Matrix.submatrix_apply, Function.Embedding.refl_apply,
      Function.Embedding.coeFn_mk, linearControllabilityMatrix_apply]
    change linearCtrlBlock (rampLinearA 2) rampLinearB 0 t 0 0 *
        linearCtrlBlock (rampLinearA 2) rampLinearB 1 t 1 0 -
      linearCtrlBlock (rampLinearA 2) rampLinearB 1 t 0 0 *
        linearCtrlBlock (rampLinearA 2) rampLinearB 0 t 1 0 = -1
    rw [linearCtrlBlock_zero, h1]; norm_num [rampLinearB_apply]
  have h2le : 2 ≤ L.rank := by
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    exact ⟨Function.Embedding.refl (Fin 2), c, by rw [hdet]; norm_num⟩
  exact le_antisymm (L.rank_le_card_height.trans (by simp)) h2le

/-- `(rampLinearA, rampLinearB, 2)` is weakly controllable despite `(rampLinearB t).rank < 2` for
every `t : ℝ`. -/
theorem isWeaklyControllable_rampLinear : IsWeaklyControllable rampLinearA rampLinearB 2 := by
  refine isWeaklyControllable_of_rank_linearControllabilityMatrix rampLinearA rampLinearB
    (fun _ ↦ contDiff_const) (fun r q ↦ ?_)
    (fun t₀ _ ↦ rank_linearControllabilityMatrix_rampLinear t₀)
  fin_cases r <;> fin_cases q
  · exact contDiff_const
  · exact contDiff_id

/-! ### Section 2: Higher-Order Drift Obstruction and Formal Case-2 Refutations -/

/-- Order-`3` tensor on `Fin 2` assigning weight `1` to multi-indices with index sum `1`
(`![1, 0, 0]`, `![0, 1, 0]`, `![0, 0, 1]`) and `0` otherwise. -/
def errataDriftTensor : CubicTensor 3 2 ℝ :=
  fun idx ↦ if (idx 0).val + (idx 1).val + (idx 2).val = 1 then 1 else 0

lemma errataDriftTensor_def (idx : Fin 3 → Fin 2) :
    errataDriftTensor idx =
      if (idx 0).val + (idx 1).val + (idx 2).val = 1 then 1 else 0 := rfl

@[simp, grind =] theorem errataDriftTensor_apply (idx : Fin 3 → Fin 2) :
    errataDriftTensor idx =
      if (idx 0).val + (idx 1).val + (idx 2).val = 1 then 1 else 0 := rfl

/-- Multi-order temporal tensor family on `Fin 2` with `errataDriftA 3 t = errataDriftTensor`. -/
def errataDriftA : (j : ℕ) → ℝ → CubicTensor j 2 ℝ
  | 3, _ => errataDriftTensor
  | _, _ => 0

lemma errataDriftA_three (t : ℝ) : errataDriftA 3 t = errataDriftTensor := rfl

/-- Single-input control matrix `B(t) = ![1, 0]ᵀ` actuating coordinate `0` of `Fin 2`. -/
def errataDriftB (_ : ℝ) : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]

lemma errataDriftB_def (t : ℝ) : errataDriftB t = Matrix.of ![![1], ![0]] := rfl

@[simp, grind =] theorem errataDriftB_apply (t : ℝ) (i : Fin 2) (j : Fin 1) :
    errataDriftB t i j = Matrix.of ![![1], ![0]] i j := rfl

/-- `errataDriftTensor` is symmetric under all mode permutations. -/
theorem isSymmetric_errataDriftTensor : errataDriftTensor.IsSymmetric := by
  intro π idx; simp only [errataDriftTensor_apply]
  have hsum : (idx (π 0)).val + (idx (π 1)).val + (idx (π 2)).val =
      (idx 0).val + (idx 1).val + (idx 2).val := by
    have h1 : (idx (π 0)).val + (idx (π 1)).val + (idx (π 2)).val =
        ∑ l : Fin 3, (idx (π l)).val := by simp [Fin.sum_univ_three, add_assoc]
    have h2 : (idx 0).val + (idx 1).val + (idx 2).val =
        ∑ l : Fin 3, (idx l).val := by simp [Fin.sum_univ_three, add_assoc]
    rw [h1, h2, Equiv.sum_comp π (fun l ↦ (idx l).val)]
  simp only [Function.comp_apply, hsum]

/-- `errataDriftA` is a symmetric temporal tensor family up to order `3`. -/
theorem isSymmetricTemporalFamily_errataDriftA : IsSymmetricTemporalFamily errataDriftA 3 := by
  intro j hj _; rcases Finset.mem_Icc.mp hj with ⟨_, _⟩
  have hj23 : j = 2 ∨ j = 3 := by omega
  rcases hj23 with rfl | rfl
  · intro _ _; rfl
  · exact isSymmetric_errataDriftTensor

/-- Explicit closed form `![2 * x 0 * x 1, (x 0) ^ 2]` for `temporalHypergraphDrift errataDriftA 3`.
-/
theorem temporalHypergraphDrift_errataDriftA (x : Fin 2 → ℝ) (t : ℝ) :
    temporalHypergraphDrift errataDriftA 3 x t = ![2 * x 0 * x 1, (x 0) ^ 2] := by
  rw [temporalHypergraphDrift_eq_single_of_homogeneous errataDriftA (by decide) t]
  · rw [errataDriftA_three, ← CubicTensor.mulVec_matContract (by decide : 2 ≤ 3)]
    funext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        matContract_three_apply, errataDriftTensor_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num; ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        matContract_three_apply, errataDriftTensor_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num; ring
  · intro j hj hne; rcases Finset.mem_Icc.mp hj with ⟨_, _⟩
    have hj2 : j = 2 := by omega
    subst hj2; rfl

/-- Explicit Jacobian matrix `Matrix.of ![![2 * x 1, 2 * x 0], ![2 * x 0, 0]]` of
`temporalHypergraphDrift errataDriftA 3`. -/
theorem temporalDriftJacobian_errataDriftA (x : Fin 2 → ℝ) (t : ℝ) :
    temporalDriftJacobian errataDriftA 3 x t =
      Matrix.of ![![2 * x 1, 2 * x 0], ![2 * x 0, 0]] := by
  rw [temporalDriftJacobian_eq_single_of_homogeneous errataDriftA (by decide) t]
  · ext i j
    rw [errataDriftA_three, Matrix.smul_apply, smul_eq_mul, matContract_three_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.sum_univ_two, errataDriftTensor_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.of_apply] <;>
      norm_num
  · intro l hl hne; rcases Finset.mem_Icc.mp hl with ⟨_, _⟩
    have hl2 : l = 2 := by omega
    subst hl2; rfl

/-- A function continuous on `[a, b]` with nonnegative derivative at every point of `(a, b) \ S`
for a finite exception set `S` satisfies `f a ≤ f b`. -/
theorem le_of_hasDerivAt_nonneg_off_finset (S : Finset ℝ) :
    ∀ {a b : ℝ} {f : ℝ → ℝ}, a ≤ b → ContinuousOn f (Set.Icc a b) →
      (∀ t ∈ Set.Ioo a b \ (S : Set ℝ), ∃ f' : ℝ, 0 ≤ f' ∧ HasDerivAt f f' t) → f a ≤ f b := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro a b f hab hfc hf'
    let g' : ℝ → ℝ := fun t ↦
      if h : t ∈ Set.Ioo a b \ (∅ : Finset ℝ) then (hf' t h).choose else 0
    have hmono : MonotoneOn f (Set.Icc a b) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hfc (f' := g')
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          have htS : t ∈ Set.Ioo a b \ (∅ : Finset ℝ) := by simpa using ht
          dsimp only [g']; split_ifs; exact (hf' t htS).choose_spec.2.hasDerivWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          have htS : t ∈ Set.Ioo a b \ (∅ : Finset ℝ) := by simpa using ht
          dsimp only [g']; split_ifs; exact (hf' t htS).choose_spec.1)
    exact hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  | @insert c S _ ih =>
    intro a b f hab hfc hf'
    by_cases hc : c ∈ Set.Ioo a b
    · have h1 : f a ≤ f c := ih hc.1.le (hfc.mono (Set.Icc_subset_Icc_right hc.2.le))
        fun t ht ↦ hf' t ⟨⟨ht.1.1, ht.1.2.trans hc.2⟩, by
          simp only [Finset.coe_insert, Set.mem_insert_iff, not_or]; exact ⟨ht.1.2.ne, ht.2⟩⟩
      have h2 : f c ≤ f b := ih hc.2.le (hfc.mono (Set.Icc_subset_Icc_left hc.1.le))
        fun t ht ↦ hf' t ⟨⟨hc.1.trans ht.1.1, ht.1.2⟩, by
          simp only [Finset.coe_insert, Set.mem_insert_iff, not_or]; exact ⟨ht.1.1.ne', ht.2⟩⟩
      exact h1.trans h2
    · exact ih hab hfc fun t ht ↦ hf' t ⟨ht.1, by
        simp only [Finset.coe_insert, Set.mem_insert_iff, not_or]
        exact ⟨fun htc ↦ hc (htc ▸ ht.1), ht.2⟩⟩

/-- Along every controlled trajectory of `(errataDriftA, errataDriftB, 3)` on `[t₀, t₁]`, the
second state coordinate is nondecreasing: `x t₀ 1 ≤ x t₁ 1`. -/
theorem errataDrift_coord1_monotone {u : ℝ → (Fin 1 → ℝ)} {x : ℝ → (Fin 2 → ℝ)} {t₀ t₁ : ℝ}
    (hx : IsControlTrajectoryOn errataDriftA errataDriftB 3 u x t₀ t₁) :
    x t₀ 1 ≤ x t₁ 1 := by
  rcases hx with ⟨ht, hcont, S, hderiv⟩
  refine le_of_hasDerivAt_nonneg_off_finset S ht ((continuous_apply 1).comp_continuousOn hcont)
    fun t htS ↦ ?_
  have hp := (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
    (hderiv t htS)
  change HasDerivAt (fun s ↦ x s 1)
    (temporalControlRHS errataDriftA errataDriftB 3 (x t) (u t) t 1) t at hp
  have hval : temporalControlRHS errataDriftA errataDriftB 3 (x t) (u t) t 1 = (x t 0) ^ 2 := by
    rw [temporalControlRHS_def, temporalHypergraphDrift_errataDriftA]; simp [errataDriftB,
      dotProduct]
  rw [hval] at hp
  exact ⟨(x t 0) ^ 2, sq_nonneg (x t 0), hp⟩

/-- `(errataDriftA, errataDriftB, 3)` is not locally weakly controllable at any `(x₀, t₀)`. -/
theorem not_isLocallyWeaklyControllableAt_errataDrift (x₀ : Fin 2 → ℝ) (t₀ : ℝ) :
    ¬ IsLocallyWeaklyControllableAt errataDriftA errataDriftB 3 x₀ t₀ := by
  rintro ⟨U, hU, hreach⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  let x₁ : Fin 2 → ℝ := ![x₀ 0, x₀ 1 - δ / 2]
  have hx₁_mem : x₁ ∈ U := by
    refine hball ?_; rw [Metric.mem_ball, dist_pi_lt_iff hδ]; intro i; fin_cases i
    · simp [x₁, hδ]
    · simp only [Fin.mk_one, Fin.isValue, x₁, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        dist_self_sub_left, Real.norm_eq_abs, abs_div, Nat.abs_ofNat, abs_of_pos hδ]
      exact half_lt_self hδ
  obtain ⟨t₁, _, u, x, _, htraj, hx0, hx1⟩ := hreach x₁ hx₁_mem
  have hmono := errataDrift_coord1_monotone htraj
  rw [hx0, hx1] at hmono; dsimp [x₁] at hmono; linarith

/-- At `(![1, 0], t₀)`, `lieControllabilityMatrix errataDriftA errataDriftB 3` has full rank `2`. -/
theorem rank_lieControllabilityMatrix_errataDrift_eq_two (t₀ : ℝ) :
    (lieControllabilityMatrix errataDriftA errataDriftB 3 ![1, 0] t₀).rank = 2 := by
  have hcol1 : lieCtrlCol errataDriftA errataDriftB 3 1 (Sum.inl 0) ![1, 0] t₀ = ![0, 2] := by
    rw [lieCtrlCol_one_eq_paperCtrlCol_one, paperCtrlCol_succ_inl, paperDriftStep_def,
      temporalDriftJacobian_errataDriftA]
    have h0 : (fun s ↦ paperCtrlCol errataDriftA errataDriftB 3 0 (0 : Fin 1) ![1, 0] s) =
        fun _ r' ↦ errataDriftB 0 r' 0 := rfl
    rw [h0, deriv_const, sub_zero]
    funext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, errataDriftB]
  let C := lieControllabilityMatrix errataDriftA errataDriftB 3 ![1, 0] t₀
  let c : Fin 2 ↪ Σ i : Fin 2, CtrlColIdx 1 i.val :=
    ⟨fun k ↦ match k with | ⟨0, _⟩ => ⟨0, 0⟩ | ⟨1, _⟩ => ⟨1, Sum.inl 0⟩,
      fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp at h ⊢⟩
  have hdet : (C.submatrix (Function.Embedding.refl (Fin 2)) c).det = 2 := by
    rw [Matrix.det_fin_two]
    dsimp only [C, c, Matrix.submatrix_apply, Function.Embedding.refl_apply,
      Function.Embedding.coeFn_mk, lieControllabilityMatrix_apply]
    change lieCtrlCol errataDriftA errataDriftB 3 0 0 ![1, 0] t₀ 0 *
        lieCtrlCol errataDriftA errataDriftB 3 1 (Sum.inl 0) ![1, 0] t₀ 1 -
      lieCtrlCol errataDriftA errataDriftB 3 1 (Sum.inl 0) ![1, 0] t₀ 0 *
        lieCtrlCol errataDriftA errataDriftB 3 0 0 ![1, 0] t₀ 1 = 2
    rw [hcol1]; simp [errataDriftB]
  have h2le : 2 ≤ C.rank := by
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    exact ⟨Function.Embedding.refl (Fin 2), c, by rw [hdet]; norm_num⟩
  exact le_antisymm (C.rank_le_card_height.trans (by simp)) h2le

/-- At `(![1, 0], t₀)`, `homoLieControllabilityMatrix (errataDriftA 3) errataDriftB` also has full
rank `2`. -/
theorem rank_homoLieControllabilityMatrix_errataDrift_eq_two (t₀ : ℝ) :
    (homoLieControllabilityMatrix (errataDriftA 3) errataDriftB ![1, 0] t₀).rank = 2 := by
  have heq := lieControllabilityMatrix_eq_homoLieControllabilityMatrix errataDriftA errataDriftB
    (by decide : 2 ≤ 3)
    (fun j hj hne _ ↦ by
      rcases Finset.mem_Icc.mp hj with ⟨_, _⟩; have hj2 : j = 2 := by omega
      subst hj2; rfl)
    ![1, 0] t₀
  rw [← heq]; exact rank_lieControllabilityMatrix_errataDrift_eq_two t₀

/-- **Case-2 Refutation 1**: Full rank of the paper's `paperControllabilityMatrix` under all
standing symmetry and smoothness hypotheses does NOT imply local weak controllability (`Prop. 1`,
`manuscript.tex:202-215`). -/
theorem refute_prop1_paperControllabilityMatrix_sufficiency :
    ¬ (∀ (n m k : ℕ) (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
        (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (x₀ : Fin n → ℝ) (t₀ : ℝ),
      2 ≤ k → IsSymmetricTemporalFamily A k →
      (∀ j idx, ContDiff ℝ ∞ (fun t ↦ A j t idx)) →
      (∀ r q, ContDiff ℝ ∞ (fun t ↦ B t r q)) →
      t₀ > 0 → (paperControllabilityMatrix A B k x₀ t₀).rank = n →
      IsLocallyWeaklyControllableAt A B k x₀ t₀) := by
  intro hall
  have hA_cd : ∀ j idx, ContDiff ℝ ∞ (fun t ↦ errataThreeA j t idx) := by
    intro j idx
    have hconst : (fun t ↦ errataThreeA j t idx) = fun _ ↦ errataThreeA j 0 idx := by
      funext t; rcases j with _ | _ | _ | _ | j <;> rfl
    rw [hconst]; exact contDiff_const
  exact not_isLocallyWeaklyControllableAt_errataThree ![1, 1, 2] 1
    (hall 3 1 3 errataThreeA errataThreeB ![1, 1, 2] 1 (by decide)
      isSymmetricTemporalFamily_errataThreeA hA_cd (fun _ _ ↦ contDiff_const)
      zero_lt_one (rank_paperControllabilityMatrix_errataThree_eq_three 1))

/-- **Case-2 Refutation 2**: Full rank of the paper's homogeneous `homoPaperControllabilityMatrix`
under all standing symmetry and smoothness hypotheses does NOT imply local weak controllability
(`Cor. 2`, `manuscript.tex:260-267`). -/
theorem refute_cor2_homoPaperControllabilityMatrix_sufficiency :
    ¬ (∀ (n m k : ℕ) (A_k : ℝ → CubicTensor k n ℝ)
        (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (x₀ : Fin n → ℝ) (t₀ : ℝ),
      2 ≤ k → (∀ t, (A_k t).IsSymmetric) →
      (∀ idx, ContDiff ℝ ∞ (fun t ↦ A_k t idx)) →
      (∀ r q, ContDiff ℝ ∞ (fun t ↦ B t r q)) →
      t₀ > 0 → (homoPaperControllabilityMatrix A_k B x₀ t₀).rank = n →
      IsLocallyWeaklyControllableAt (fun j t ↦ if h : j = k then h ▸ A_k t else 0) B k x₀ t₀) := by
  intro hall
  let A_rec : (j : ℕ) → ℝ → CubicTensor j 3 ℝ :=
    fun j t ↦ if h : j = 3 then h ▸ errataThreeA 3 t else 0
  have hA_eq : A_rec = errataThreeA := by
    funext j t; dsimp only [A_rec]
    by_cases h : j = 3
    · subst h; rfl
    · simp only [h, ↓reduceDIte]; rcases j with _ | _ | _ | _ | j <;> simp at h ⊢ <;> rfl
  have hrank : (homoPaperControllabilityMatrix (errataThreeA 3) errataThreeB ![1, 1, 2] 1).rank =
      3 := by
    have heq := paperControllabilityMatrix_eq_homoPaperControllabilityMatrix errataThreeA
      errataThreeB (by decide : 2 ≤ 3)
      (fun j hj hne _ ↦ by
        rcases Finset.mem_Icc.mp hj with ⟨_, _⟩; have hj2 : j = 2 := by omega
        subst hj2; rfl)
      ![1, 1, 2] 1
    rw [← heq]; exact rank_paperControllabilityMatrix_errataThree_eq_three 1
  have hctrl : IsLocallyWeaklyControllableAt A_rec errataThreeB 3 ![1, 1, 2] 1 :=
    hall 3 1 3 (errataThreeA 3) errataThreeB ![1, 1, 2] 1 (by decide)
      (fun _ ↦ isSymmetric_errataThreeTensor) (fun _ ↦ contDiff_const) (fun _ _ ↦ contDiff_const)
      zero_lt_one hrank
  rw [hA_eq] at hctrl
  exact not_isLocallyWeaklyControllableAt_errataThree ![1, 1, 2] 1 hctrl

/-- **Case-2 Refutation 3**: Even for linear time-varying systems (`k = 2`) under all standing
smoothness hypotheses, local (and global) weak controllability at `t₀ > 0` does NOT imply full rank
of the finite-step controllability matrix at `t₀` (`Prop. 1` and `Cor. 3`,
`manuscript.tex:202-215, 274-287`). -/
theorem refute_prop1_cor3_necessity :
    ¬ (∀ (n m k : ℕ) (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
        (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (x₀ : Fin n → ℝ) (t₀ : ℝ),
      2 ≤ k → IsSymmetricTemporalFamily A k →
      (∀ j idx, ContDiff ℝ ∞ (fun t ↦ A j t idx)) →
      (∀ r q, ContDiff ℝ ∞ (fun t ↦ B t r q)) →
      t₀ > 0 → IsLocallyWeaklyControllableAt A B k x₀ t₀ →
      (paperControllabilityMatrix A B k x₀ t₀).rank = n) := by
  intro hall
  have hB_cd : ∀ r q, ContDiff ℝ ∞ (fun t ↦ errataLinearB t r q) := fun r q ↦
    (((contDiff_id.sub contDiff_const).pow 2).mul contDiff_const)
  have hrank := hall 2 2 2 errataLinearA errataLinearB 0 1 le_rfl
    isSymmetricTemporalFamily_errataLinearA
    (fun _ _ ↦ contDiff_const) hB_cd zero_lt_one
    (isWeaklyControllable_errataLinear 0 1 zero_lt_one)
  rw [rank_paperControllabilityMatrix_errataLinear_at_one 0] at hrank; norm_num at hrank

/-- **Case-2 Refutation 4**: Even when BOTH the full Lie-bracket controllability matrix
`lieControllabilityMatrix` and its homogeneous specialization `homoLieControllabilityMatrix` have
full rank `n`, a higher-order system (`k ≥ 3`) can fail to be locally weakly controllable due to
unilateral drift obstruction (`Def. 3`, `Prop. 1`, `Cor. 2`). -/
theorem refute_lieControllabilityMatrix_sufficiency_for_def3 :
    ¬ (∀ (n m k : ℕ) (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
        (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (x₀ : Fin n → ℝ) (t₀ : ℝ),
      2 ≤ k → IsSymmetricTemporalFamily A k →
      (∀ j idx, ContDiff ℝ ∞ (fun t ↦ A j t idx)) →
      (∀ r q, ContDiff ℝ ∞ (fun t ↦ B t r q)) →
      t₀ > 0 →
      (lieControllabilityMatrix A B k x₀ t₀).rank = n ∧
        (homoLieControllabilityMatrix (A k) B x₀ t₀).rank = n →
      IsLocallyWeaklyControllableAt A B k x₀ t₀) := by
  intro hall
  have hA_cd : ∀ j idx, ContDiff ℝ ∞ (fun t ↦ errataDriftA j t idx) := by
    intro j idx
    have hconst : (fun t ↦ errataDriftA j t idx) = fun _ ↦ errataDriftA j 0 idx := by
      funext t; rcases j with _ | _ | _ | _ | j <;> rfl
    rw [hconst]; exact contDiff_const
  exact not_isLocallyWeaklyControllableAt_errataDrift ![1, 0] 1
    (hall 2 1 3 errataDriftA errataDriftB ![1, 0] 1 (by decide)
      isSymmetricTemporalFamily_errataDriftA hA_cd (fun _ _ ↦ contDiff_const)
      zero_lt_one ⟨rank_lieControllabilityMatrix_errataDrift_eq_two 1,
        rank_homoLieControllabilityMatrix_errataDrift_eq_two 1⟩)

/-- **Case-2 Refutation 5**: Even under all standing symmetry and $C^\infty$ smoothness
hypotheses, local weak controllability at `(x₀, t₀)` does NOT imply that the repaired Lie-bracket
controllability matrix `lieControllabilityMatrix A B k x₀ t₀` has full rank `n` (`Prop. 1`,
`Cor. 3`, `manuscript.tex:202-215, 274-287`). -/
theorem refute_lieControllabilityMatrix_necessity :
    ¬ (∀ (n m k : ℕ) (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
        (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (x₀ : Fin n → ℝ) (t₀ : ℝ),
      2 ≤ k → IsSymmetricTemporalFamily A k →
      (∀ j idx, ContDiff ℝ ∞ (fun t ↦ A j t idx)) →
      (∀ r q, ContDiff ℝ ∞ (fun t ↦ B t r q)) →
      t₀ > 0 → IsLocallyWeaklyControllableAt A B k x₀ t₀ →
      (lieControllabilityMatrix A B k x₀ t₀).rank = n) := by
  intro hall
  have hB_cd : ∀ r q, ContDiff ℝ ∞ (fun t ↦ errataLinearB t r q) := fun r q ↦
    (((contDiff_id.sub contDiff_const).pow 2).mul contDiff_const)
  have hrank := hall 2 2 2 errataLinearA errataLinearB 0 1 le_rfl
    isSymmetricTemporalFamily_errataLinearA
    (fun _ _ ↦ contDiff_const) hB_cd zero_lt_one
    (isWeaklyControllable_errataLinear 0 1 zero_lt_one)
  rw [lieControllabilityMatrix_errataLinear_at_one 0, Matrix.rank_zero] at hrank
  norm_num at hrank

/-- **Case-2 Refutation 6**: For linear time-varying systems (`k = 2`) under all standing
symmetry and $C^\infty$ smoothness hypotheses, weak controllability does NOT imply that
`(linearControllabilityMatrix (A 2) B t₀).rank = n` at every `t₀ > 0` (`Cor. 3`,
`manuscript.tex:274-287`). -/
theorem refute_cor3_linearControllabilityMatrix_necessity :
    ¬ (∀ (n m : ℕ) (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
        (B : ℝ → Matrix (Fin n) (Fin m) ℝ),
      IsSymmetricTemporalFamily A 2 →
      (∀ j idx, ContDiff ℝ ∞ (fun t ↦ A j t idx)) →
      (∀ r q, ContDiff ℝ ∞ (fun t ↦ B t r q)) →
      IsWeaklyControllable A B 2 →
      ∀ t₀ > 0, (linearControllabilityMatrix (A 2) B t₀).rank = n) := by
  intro hall
  have hB_cd : ∀ r q, ContDiff ℝ ∞ (fun t ↦ errataLinearB t r q) := fun r q ↦
    (((contDiff_id.sub contDiff_const).pow 2).mul contDiff_const)
  have hrank := hall 2 2 errataLinearA errataLinearB
    isSymmetricTemporalFamily_errataLinearA
    (fun _ _ ↦ contDiff_const) hB_cd
    isWeaklyControllable_errataLinear 1 zero_lt_one
  rw [linearControllabilityMatrix_errataLinear_at_one, Matrix.rank_zero] at hrank
  norm_num at hrank

end Papers.arxiv_2408_12085
