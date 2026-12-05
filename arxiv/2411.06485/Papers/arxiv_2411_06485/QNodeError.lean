module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Dubus, Joseph Cunningham, Jérémie
   Roland, "New random compiler for Hamiltonians via Markov Chains", arXiv:2411.06485,
   https://arxiv.org/abs/2411.06485. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06485.TwoNodeError

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module

/-!
# Error bounds for the `Q`-node balanced scheme (Section 4.2 & Appendix A)

Formalization of Section 4.2 (`main.tex:383-393`) and Appendix A (`main.tex:526-581`) of
Dubus–Cunningham–Roland (`arXiv:2411.06485`, "New random compiler for Hamiltonians via
Markov Chains", `main.tex`):

* `schattenNorm_source_commutator_le_moment`, `schattenNorm_source_commutator_le_holder`,
  `schattenNorm_source_commutator_le`: **Eq. (37)** (`main.tex:561-566`).
* `schattenNorm_residualState_le_integral`: **Eq. (38)** (`main.tex:571`), proved directly via
  unitary-interaction Duhamel and variable-rate Grönwall without any positivity assumption on `𝓟`.
* `schattenNorm_residualState_const_le_sharp` & `schattenNorm_residualState_const_le`:
  **Eq. (39)** (`main.tex:576`).
* `inducedSchattenNorm_exact_sub_sim_qNode_le_sharp` & `inducedSchattenNorm_exact_sub_sim_qNode_le`:
  **Eq. (25) / Eq. (40)** (`main.tex:386, 580`).
* `inducedSchattenNorm_one_exact_sub_sim_le`, `inducedSchattenNorm_one_exact_sub_sim_lt`,
  `inducedSchattenNorm_uniform_exact_sub_sim_le`,
  `inducedSchattenNorm_one_timeDep_exact_sub_sim_le`:
  **Eq. (26)** (`Eq:NormNNode`, `main.tex:390`) in both non-strict and strict (`<`) forms, for
  constant and time-dependent weights/Hamiltonians (`p = 1`) as well as uniform weights (all
  `1 ≤ p ≤ ∞`).
-/

public section

open Matrix Cslib.Quantum MeasureTheory Set
open scoped ENNReal Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2411_06485

/-- Local real normed-algebra instance on square complex matrices with the `ℓ²` operator norm. -/
noncomputable local instance instQNodeL2OpNormedAlgebraReal {n : Type*} [Fintype n]
    [DecidableEq n] : NormedAlgebra ℝ (Matrix n n ℂ) :=
  Matrix.l2OpNormedAlgebraReal

section SourceCommutator

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Helper identity: the source commutator `[ℋ - H ⊗ 1, ρ ⊗ W]` is block-diagonal with `k`-th
block `w_k [H_k - H, ρ]`. -/
theorem source_commutator_eq_blockDiag (w : κ → ℝ) (H : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    (controlledHam H - targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ)) *
        (ρ ⊗ₖ Matrix.diagonal (fun k ↦ (w k : ℂ))) -
      (ρ ⊗ₖ Matrix.diagonal (fun k ↦ (w k : ℂ))) *
        (controlledHam H - targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ)) =
      blockDiag (fun k ↦ (w k : ℂ) • ((H k - targetHam w H) * ρ - ρ * (H k - targetHam w H))) := by
  have hone : targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ) = blockDiag (fun _ : κ ↦ targetHam w H) := by
    have : (1 : Matrix κ κ ℂ) = Matrix.diagonal (fun _ : κ ↦ (1 : ℂ)) := by
      ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
    rw [this, kronecker_diagonal_eq_blockDiag]
    congr 1; funext _; simp
  rw [controlledHam_eq_blockDiag, hone, ← blockDiag_sub, kronecker_diagonal_eq_blockDiag,
    blockDiag_commutator]
  congr 1
  funext k
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

end SourceCommutator

section QNodeCase

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- Continuity of `s ↦ ‖WithLp.toLp p (w s)‖` for any `1 ≤ p ≤ ∞` and continuous `w`. -/
private theorem continuous_lpNorm_toLp (p : ℝ≥0∞) [Fact (1 ≤ p)] {w : ℝ → κ → ℝ}
    (hw : Continuous w) :
    Continuous fun s ↦ ‖WithLp.toLp p (w s)‖ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · simp_rw [PiLp.norm_toLp]
    exact continuous_norm.comp hw
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp
    simp_rw [PiLp.norm_eq_sum hp0]
    have hsum : Continuous fun s ↦ ∑ k : κ, ‖w s k‖ ^ p.toReal :=
      continuous_finset_sum_of_continuous Finset.univ (fun k s ↦ ‖w s k‖ ^ p.toReal) fun k _ ↦
        (continuous_norm.comp ((continuous_apply k).comp hw)).rpow_const fun _ ↦ Or.inr hp0.le
    exact hsum.rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr hp0.le)

/-- **Eq. (37), first inequality** (`main.tex:562`): centered-moment source bound for finite
`1 ≤ p < ∞`:
`‖[ℋ - H ⊗ 1, ρ ⊗ W]‖_p ≤ 2 (∑_i w_i^p ‖H_i - H‖_∞^p)^(1/p) ‖ρ‖_p`. -/
theorem schattenNorm_source_commutator_le_moment (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k) (H : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    schattenNorm p ((controlledHam H - targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ)) *
        (ρ ⊗ₖ Matrix.diagonal (fun k ↦ (w k : ℂ))) -
      (ρ ⊗ₖ Matrix.diagonal (fun k ↦ (w k : ℂ))) *
        (controlledHam H - targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ))) ≤
      2 * (∑ k : κ, w k ^ p.toReal * ‖H k - targetHam w H‖ ^ p.toReal) ^ (1 / p.toReal) *
        schattenNorm p ρ := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp
  rw [source_commutator_eq_blockDiag, schattenNorm_blockDiag_of_ne_top p hp]
  have hsum_le : ∑ k : κ, schattenNorm p
        ((w k : ℂ) • ((H k - targetHam w H) * ρ - ρ * (H k - targetHam w H))) ^ p.toReal ≤
      (2 * schattenNorm p ρ) ^ p.toReal *
        ∑ k : κ, w k ^ p.toReal * ‖H k - targetHam w H‖ ^ p.toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk : schattenNorm p ((w k : ℂ) •
          ((H k - targetHam w H) * ρ - ρ * (H k - targetHam w H))) ≤
        (2 * schattenNorm p ρ) * (w k * ‖H k - targetHam w H‖) := by
      rw [schattenNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hw k)]
      have hc := schattenNorm_commutator_le p (H k - targetHam w H) ρ
      calc w k * schattenNorm p ((H k - targetHam w H) * ρ - ρ * (H k - targetHam w H))
          ≤ w k * (2 * ‖H k - targetHam w H‖ * schattenNorm p ρ) :=
            mul_le_mul_of_nonneg_left hc (hw k)
        _ = (2 * schattenNorm p ρ) * (w k * ‖H k - targetHam w H‖) := by ring
    calc schattenNorm p _ ^ p.toReal
        ≤ ((2 * schattenNorm p ρ) * (w k * ‖H k - targetHam w H‖)) ^ p.toReal :=
          Real.rpow_le_rpow (schattenNorm_nonneg p _) hk hp0.le
      _ = (2 * schattenNorm p ρ) ^ p.toReal *
            (w k ^ p.toReal * ‖H k - targetHam w H‖ ^ p.toReal) := by
          rw [Real.mul_rpow (mul_nonneg zero_le_two (schattenNorm_nonneg p ρ))
              (mul_nonneg (hw k) (norm_nonneg _)),
            Real.mul_rpow (hw k) (norm_nonneg _)]
  have hrpow := Real.rpow_le_rpow
    (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (schattenNorm_nonneg p _) _)
    hsum_le (one_div_nonneg.mpr hp0.le)
  rw [Real.mul_rpow (Real.rpow_nonneg (mul_nonneg zero_le_two (schattenNorm_nonneg p ρ)) _)
      (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (Real.rpow_nonneg (hw k) _) (Real.rpow_nonneg (norm_nonneg _) _)),
    ← Real.rpow_mul (mul_nonneg zero_le_two (schattenNorm_nonneg p ρ)),
    mul_one_div_cancel hp0.ne', Real.rpow_one] at hrpow
  refine hrpow.trans_eq ?_
  ring

/-- **Eq. (37), second inequality** (`main.tex:563`): general Hölder source bound for finite
`1 ≤ p < ∞` and conjugate exponents `q.HolderConjugate r` (`1/q + 1/r = 1`):
`‖[ℋ - H ⊗ 1, ρ ⊗ W]‖_p ≤ 2 ‖w‖_{p q} ‖(‖H_i - H‖_∞)‖_{p r} ‖ρ‖_p`. -/
theorem schattenNorm_source_commutator_le_holder (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {q r : ℝ} (hqr : q.HolderConjugate r)
    {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k) (H : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    schattenNorm p ((controlledHam H - targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ)) *
        (ρ ⊗ₖ Matrix.diagonal (fun k ↦ (w k : ℂ))) -
      (ρ ⊗ₖ Matrix.diagonal (fun k ↦ (w k : ℂ))) *
        (controlledHam H - targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ))) ≤
      2 * (∑ k : κ, w k ^ (p.toReal * q)) ^ (1 / (p.toReal * q)) *
        (∑ k : κ, ‖H k - targetHam w H‖ ^ (p.toReal * r)) ^ (1 / (p.toReal * r)) *
        schattenNorm p ρ := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp
  have hm := schattenNorm_source_commutator_le_moment p hp hw H ρ
  have hh := rpow_sum_mul_le_holder hp0 hqr hw (fun k ↦ norm_nonneg (H k - targetHam w H))
  have hρ_nn := schattenNorm_nonneg p ρ
  calc schattenNorm p _
      ≤ 2 * (∑ k : κ, w k ^ p.toReal * ‖H k - targetHam w H‖ ^ p.toReal) ^ (1 / p.toReal) *
          schattenNorm p ρ := hm
    _ ≤ 2 * ((∑ k : κ, w k ^ (p.toReal * q)) ^ (1 / (p.toReal * q)) *
          (∑ k : κ, ‖H k - targetHam w H‖ ^ (p.toReal * r)) ^ (1 / (p.toReal * r))) *
          schattenNorm p ρ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh zero_le_two) hρ_nn
    _ = 2 * (∑ k : κ, w k ^ (p.toReal * q)) ^ (1 / (p.toReal * q)) *
          (∑ k : κ, ‖H k - targetHam w H‖ ^ (p.toReal * r)) ^ (1 / (p.toReal * r)) *
          schattenNorm p ρ := by ring

/-- **Eq. (37), `(q, r) = (1, ∞)` specialization** (`main.tex:566`), valid uniformly for ALL
`1 ≤ p ≤ ∞`:
`‖[ℋ - H ⊗ 1, ρ ⊗ W]‖_p ≤ 2 ‖w‖_p ‖ℋ - H ⊗ 1‖_∞ ‖ρ‖_p`. -/
theorem schattenNorm_source_commutator_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k) (H : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    schattenNorm p ((controlledHam H - targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ)) *
        (ρ ⊗ₖ Matrix.diagonal (fun k ↦ (w k : ℂ))) -
      (ρ ⊗ₖ Matrix.diagonal (fun k ↦ (w k : ℂ))) *
        (controlledHam H - targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ))) ≤
      2 * ‖WithLp.toLp p w‖ * ‖controlledHam H - targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ)‖ *
        schattenNorm p ρ := by
  have h1 := schattenNorm_commutator_le p
    (controlledHam H - targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ))
    (ρ ⊗ₖ Matrix.diagonal (fun k ↦ (w k : ℂ)))
  rw [schattenNorm_kronecker_diagonal p ρ hw] at h1
  refine h1.trans_eq ?_
  ring

/-- **Eq. (38)** (`main.tex:571`): time-dependent Schatten `p`-norm bound on the residual `𝓡(t)`
for the `Q`-node balanced scheme (`1 ≤ p ≤ ∞`), proved directly via unitary-interaction Duhamel
and variable-rate Grönwall without assuming positivity of `𝓟`. -/
theorem schattenNorm_residualState_le_integral (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {H : ℝ → κ → Matrix ι ι ℂ} {w w' : ℝ → κ → ℝ} {lam : ℝ → ℝ}
    (hH : Continuous H) (hHerm : ∀ s k, (H s k).IsHermitian)
    (hw' : Continuous w') (hlam : Continuous lam)
    (hw_deriv : ∀ s i, HasDerivAt (fun u ↦ w u i) (w' s i) s)
    (hw_nonneg : ∀ s k, 0 ≤ w s k)
    (hw_sum : ∀ s, ∑ k : κ, w s k = 1)
    (ha_nonneg : ∀ s k, 0 ≤ w' s k + lam s * w s k)
    (σ : Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t) :
    let a : ℝ → κ → ℝ := fun s k ↦ w' s k + lam s * w s k
    let A : ℝ → Matrix κ κ ℝ := fun s ↦ balancedRateMatrix (a s)
    let α : ℝ → ℝ := fun s ↦
      2 * (Fintype.card κ : ℝ) ^ qExp p * ‖controlledHam (H s)‖ * ‖WithLp.toLp p (w s)‖
    let β : ℝ → ℝ := fun s ↦
      2 * ‖WithLp.toLp p (w s)‖ *
        ‖controlledHam (H s) - targetHam (w s) (H s) ⊗ₖ (1 : Matrix κ κ ℂ)‖ *
        schattenNorm p (partialTraceRight (coupledState H A (w 0) s σ))
    schattenNorm p (residualState H A w t σ) ≤
      ∫ τ in 0..t, Real.exp (∫ u in τ..t, (α u - lam u)) * β τ := by
  intro a A α β
  have hw_cont : Continuous w :=
    continuous_pi fun k ↦ continuous_iff_continuousAt.mpr fun s ↦ (hw_deriv s k).continuousAt
  have ha_cont : Continuous a :=
    continuous_pi fun k ↦ ((continuous_apply k).comp hw').add
      (hlam.mul ((continuous_apply k).comp hw_cont))
  have hA_cont : Continuous A := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [A, balancedRateMatrix_apply]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      exact ((continuous_apply j).comp ha_cont).sub
        (continuous_finset_sum_of_continuous Finset.univ (fun k s ↦ a s k)
          fun k _ ↦ (continuous_apply k).comp ha_cont)
    · simp only [hij, ↓reduceIte]
      exact (continuous_apply j).comp ha_cont
  have hctrl_cont : Continuous fun s ↦ controlledHam (H s) := continuous_controlledHam hH
  have hctrl_herm : ∀ s, (controlledHam (H s)).IsHermitian := fun s ↦ by
    rw [controlledHam_eq_blockDiag]; exact blockDiag_isHermitian (hHerm s)
  let R : ℝ → Matrix (ι × κ) (ι × κ) ℂ := fun s ↦ residualState H A w s σ
  let ρ : ℝ → Matrix ι ι ℂ := fun s ↦ partialTraceRight (coupledState H A (w 0) s σ)
  let W : ℝ → Matrix κ κ ℂ := fun s ↦ Matrix.diagonal (fun k ↦ (w s k : ℂ))
  have hR_cont : Continuous R := continuous_residualState hH hA_cont hw_cont σ
  have hρ_cont : Continuous ρ :=
    continuous_partialTraceRight (continuous_coupledState hH hA_cont (w 0) σ)
  have hW_cont : Continuous W := continuous_diagonalReal hw_cont
  have hHbar_cont : Continuous fun s ↦ targetHam (w s) (H s) := continuous_targetHam hw_cont hH
  let F : ℝ → Matrix (ι × κ) (ι × κ) ℂ := fun s ↦
    Complex.I • (partialTraceRight (controlledHam (H s) * R s - R s * controlledHam (H s)) ⊗ₖ W s) +
      (-Complex.I) • ((controlledHam (H s) - targetHam (w s) (H s) ⊗ₖ (1 : Matrix κ κ ℂ)) *
        (ρ s ⊗ₖ W s) -
        (ρ s ⊗ₖ W s) * (controlledHam (H s) - targetHam (w s) (H s) ⊗ₖ (1 : Matrix κ κ ℂ)))
  have hF_cont : Continuous F := by
    have h1 : Continuous fun s ↦
        Complex.I • (partialTraceRight (controlledHam (H s) * R s - R s * controlledHam (H s)) ⊗ₖ
          W s) :=
      (continuous_kronecker
        (continuous_partialTraceRight ((hctrl_cont.mul hR_cont).sub (hR_cont.mul hctrl_cont)))
        hW_cont).const_smul Complex.I
    have hdiff : Continuous fun s ↦
        controlledHam (H s) - targetHam (w s) (H s) ⊗ₖ (1 : Matrix κ κ ℂ) :=
      hctrl_cont.sub (continuous_kronecker hHbar_cont continuous_const)
    have hρW : Continuous fun s ↦ ρ s ⊗ₖ W s := continuous_kronecker hρ_cont hW_cont
    have h2 : Continuous fun s ↦
        (-Complex.I) • ((controlledHam (H s) - targetHam (w s) (H s) ⊗ₖ (1 : Matrix κ κ ℂ)) *
          (ρ s ⊗ₖ W s) -
          (ρ s ⊗ₖ W s) * (controlledHam (H s) - targetHam (w s) (H s) ⊗ₖ (1 : Matrix κ κ ℂ))) :=
      ((hdiff.mul hρW).sub (hρW.mul hdiff)).const_smul (-Complex.I)
    exact h1.add h2
  have hR_ode : ∀ s, HasDerivAt R
      ((-Complex.I) • (controlledHam (H s) * R s - R s * controlledHam (H s)) -
        lam s • R s + F s) s := fun s ↦ by
    have hbal := hasDerivAt_residualState_balanced hH hw' hlam hw_deriv hw_sum ha_nonneg σ s
    refine hbal.congr_deriv ?_
    simp only [R, ρ, W, F, projPi_eq]
    module
  have hF_norm_le : ∀ s, schattenNorm p (F s) ≤ α s * schattenNorm p (R s) + β s := fun s ↦ by
    have htri := schattenNorm_add_le p
      (Complex.I • (partialTraceRight
        (controlledHam (H s) * R s - R s * controlledHam (H s)) ⊗ₖ W s))
      ((-Complex.I) • ((controlledHam (H s) - targetHam (w s) (H s) ⊗ₖ (1 : Matrix κ κ ℂ)) *
        (ρ s ⊗ₖ W s) -
        (ρ s ⊗ₖ W s) * (controlledHam (H s) - targetHam (w s) (H s) ⊗ₖ (1 : Matrix κ κ ℂ))))
    have hterm1 : schattenNorm p (Complex.I •
          (partialTraceRight (controlledHam (H s) * R s - R s * controlledHam (H s)) ⊗ₖ W s)) ≤
        α s * schattenNorm p (R s) := by
      rw [schattenNorm_smul, Complex.norm_I, one_mul,
        schattenNorm_kronecker_diagonal p _ (hw_nonneg s)]
      have hbd := residualState_eq_blockDiag hH hA_cont w σ s
      have hcomm_bd : controlledHam (H s) * R s - R s * controlledHam (H s) =
          blockDiag (fun k ↦ H s k * diagBlock (R s) k - diagBlock (R s) k * H s k) := by
        dsimp only [R]; conv_lhs => rw [hbd]
        rw [controlledHam_eq_blockDiag, blockDiag_commutator]
      have hrast : schattenNorm p (partialTraceRight (controlledHam (H s) * R s -
            R s * controlledHam (H s))) ≤
          (Fintype.card κ : ℝ) ^ qExp p *
            schattenNorm p (controlledHam (H s) * R s - R s * controlledHam (H s)) := by
        rw [hcomm_bd]
        exact schattenNorm_partialTraceRight_blockDiag_le p _
      have hcomm_le := schattenNorm_commutator_le p (controlledHam (H s)) (R s)
      calc schattenNorm p (partialTraceRight (controlledHam (H s) * R s -
              R s * controlledHam (H s))) * ‖WithLp.toLp p (w s)‖
          ≤ ((Fintype.card κ : ℝ) ^ qExp p *
              (2 * ‖controlledHam (H s)‖ * schattenNorm p (R s))) *
              ‖WithLp.toLp p (w s)‖ := by
            gcongr
            exact hrast.trans (mul_le_mul_of_nonneg_left hcomm_le
              (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        _ = α s * schattenNorm p (R s) := by dsimp only [α]; ring
    have hterm2 : schattenNorm p ((-Complex.I) •
          ((controlledHam (H s) - targetHam (w s) (H s) ⊗ₖ (1 : Matrix κ κ ℂ)) * (ρ s ⊗ₖ W s) -
            (ρ s ⊗ₖ W s) * (controlledHam (H s) - targetHam (w s) (H s) ⊗ₖ (1 : Matrix κ κ ℂ)))) ≤
        β s := by
      rw [schattenNorm_smul, norm_neg, Complex.norm_I, one_mul]
      exact schattenNorm_source_commutator_le p (hw_nonneg s) (H s) (ρ s)
    exact htri.trans (add_le_add hterm1 hterm2)
  let L : ℝ → ℝ := fun s ↦ ∫ u in 0..s, lam u
  have hL_cont : Continuous L := continuous_iff_continuousAt.mpr fun s ↦
    (hlam.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt
  have hwp_cont : Continuous fun s ↦ ‖WithLp.toLp p (w s)‖ := continuous_lpNorm_toLp p hw_cont
  have hα_cont : Continuous α :=
    ((continuous_const.mul (continuous_norm.comp hctrl_cont)).mul hwp_cont)
  have hβ_cont : Continuous β :=
    ((continuous_const.mul hwp_cont).mul
      (continuous_norm.comp
        (hctrl_cont.sub (continuous_kronecker hHbar_cont continuous_const)))).mul
      ((continuous_schattenNorm p).comp hρ_cont)
  have hα_nn : ∀ s, 0 ≤ α s := fun s ↦ by
    dsimp only [α]
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (norm_nonneg _)) (norm_nonneg _)
  let f : ℝ → ℝ := fun s ↦ Real.exp (L s) * schattenNorm p (R s)
  have hf_cont : Continuous f :=
    (Real.continuous_exp.comp hL_cont).mul ((continuous_schattenNorm p).comp hR_cont)
  have hf_le : ∀ s, 0 ≤ s →
      f s ≤ 0 + ∫ τ in 0..s, (α τ * f τ + Real.exp (L τ) * β τ) := by
    intro s hs
    have hdu := unitarilyInvariantSeminorm_le_of_hasDerivAt_commutator_damped
      (TauCeti.UnitarilyInvariantSeminorm.schatten ℂ (EuclideanSpace ℂ (ι × κ))
        (EuclideanSpace ℂ (ι × κ)) p)
      hctrl_cont hctrl_herm hlam hF_cont hR_ode hs
    simp only [← schattenNorm_eq_uis] at hdu
    have hR0 : R 0 = 0 := residualState_zero (hw_sum 0) σ
    rw [hR0, schattenNorm_zero, mul_zero, zero_add] at hdu
    have hmul := mul_le_mul_of_nonneg_left hdu (Real.exp_pos (L s)).le
    rw [← intervalIntegral.integral_const_mul] at hmul
    have hrew : (∫ τ in 0..s, Real.exp (L s) *
          (Real.exp (-∫ u in τ..s, lam u) * schattenNorm p (F τ))) =
        ∫ τ in 0..s, Real.exp (L τ) * schattenNorm p (F τ) := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [← mul_assoc, ← Real.exp_add]
      have hsp : (∫ u in 0..τ, lam u) + ∫ u in τ..s, lam u = ∫ u in 0..s, lam u :=
        intervalIntegral.integral_add_adjacent_intervals
          (hlam.intervalIntegrable 0 τ) (hlam.intervalIntegrable τ s)
      have heq : L s + -(∫ u in τ..s, lam u) = L τ := by dsimp only [L]; linarith
      rw [heq]
    rw [hrew] at hmul
    rw [zero_add]
    calc f s ≤ ∫ τ in 0..s, Real.exp (L τ) * schattenNorm p (F τ) := hmul
      _ ≤ ∫ τ in 0..s, (α τ * f τ + Real.exp (L τ) * β τ) :=
          intervalIntegral.integral_mono_on hs
            (((Real.continuous_exp.comp hL_cont).mul
              ((continuous_schattenNorm p).comp hF_cont)).intervalIntegrable (μ := volume) 0 s)
            (((hα_cont.mul hf_cont).add
              ((Real.continuous_exp.comp hL_cont).mul hβ_cont)).intervalIntegrable
                (μ := volume) 0 s)
            fun τ _ ↦ by
              calc Real.exp (L τ) * schattenNorm p (F τ)
                  ≤ Real.exp (L τ) * (α τ * schattenNorm p (R τ) + β τ) :=
                    mul_le_mul_of_nonneg_left (hF_norm_le τ) (Real.exp_pos _).le
                _ = α τ * f τ + Real.exp (L τ) * β τ := by dsimp only [f]; ring
  have hgr := integral_gronwall_var hf_cont hα_cont
    ((Real.continuous_exp.comp hL_cont).mul hβ_cont) hα_nn hf_le ht
  rw [zero_mul, zero_add] at hgr
  have hdiv := mul_le_mul_of_nonneg_left hgr (Real.exp_pos (-L t)).le
  dsimp only [f] at hdiv
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
    ← intervalIntegral.integral_const_mul] at hdiv
  refine hdiv.trans_eq ?_
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  have hsp : (∫ u in 0..τ, lam u) + ∫ u in τ..t, lam u = ∫ u in 0..t, lam u :=
    intervalIntegral.integral_add_adjacent_intervals
      (hlam.intervalIntegrable 0 τ) (hlam.intervalIntegrable τ t)
  have hexp : Real.exp (-L t) * (Real.exp (∫ u in τ..t, α u) * (Real.exp (L τ) * β τ)) =
      Real.exp (∫ u in τ..t, (α u - lam u)) * β τ := by
    rw [intervalIntegral.integral_sub (hα_cont.intervalIntegrable (μ := volume) τ t)
      (hlam.intervalIntegrable (μ := volume) τ t)]
    have hsum_exp : -L t + (∫ u in τ..t, α u) + L τ =
        (∫ u in τ..t, α u) - ∫ u in τ..t, lam u := by
      dsimp only [L]; linarith
    calc Real.exp (-L t) * (Real.exp (∫ u in τ..t, α u) * (Real.exp (L τ) * β τ))
        = (Real.exp (-L t) * Real.exp (∫ u in τ..t, α u) * Real.exp (L τ)) * β τ := by ring
      _ = Real.exp (-L t + (∫ u in τ..t, α u) + L τ) * β τ := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ = Real.exp ((∫ u in τ..t, α u) - ∫ u in τ..t, lam u) * β τ := by rw [hsum_exp]
  exact hexp

/-- **Eq. (39)** (`main.tex:576`): sharp constant-parameter bound on `‖𝓡(t)‖_p` for `0 ≤ t` and
`2 Q^((p-1)/p) ‖ℋ‖_∞ ‖w‖_p < λ`, keeping the `(1 - exp(-δ t))` factor (so `< 1` strictly). -/
theorem schattenNorm_residualState_const_le_sharp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {H : κ → Matrix ι ι ℂ} (hHerm : ∀ k, (H k).IsHermitian)
    {w : κ → ℝ} (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k : κ, w k = 1)
    {lam t : ℝ} (ht : 0 ≤ t)
    (hgap : 2 * (Fintype.card κ : ℝ) ^ qExp p * ‖controlledHam H‖ * ‖WithLp.toLp p w‖ < lam)
    (σ : Matrix ι ι ℂ) :
    let A : ℝ → Matrix κ κ ℝ := fun _ ↦ balancedRateMatrix (fun k ↦ lam * w k)
    let δ : ℝ :=
      lam - 2 * (Fintype.card κ : ℝ) ^ qExp p * ‖controlledHam H‖ * ‖WithLp.toLp p w‖
    schattenNorm p (residualState (fun _ ↦ H) A (fun _ ↦ w) t σ) ≤
      (2 * ‖WithLp.toLp p w‖ * ‖controlledHam H - targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ)‖ *
        schattenNorm p σ / δ) * (1 - Real.exp (-δ * t)) := by
  intro A δ
  have hδ : 0 < δ := sub_pos.mpr hgap
  have hα_nn : 0 ≤ 2 * (Fintype.card κ : ℝ) ^ qExp p * ‖controlledHam H‖ * ‖WithLp.toLp p w‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (norm_nonneg _)) (norm_nonneg _)
  have hlam_nn : 0 ≤ lam := hα_nn.trans hgap.le
  have ha_nn : ∀ (_s : ℝ) k, 0 ≤ (0 : ℝ) + lam * w k := fun _ k ↦ by
    simpa using mul_nonneg hlam_nn (hw_nonneg k)
  have h38 := schattenNorm_residualState_le_integral p (H := fun _ ↦ H) (w := fun _ ↦ w)
    (w' := fun _ _ ↦ 0) (lam := fun _ ↦ lam) continuous_const (fun _ ↦ hHerm) continuous_const
    continuous_const (fun s i ↦ hasDerivAt_const s (w i)) (fun _ ↦ hw_nonneg) (fun _ ↦ hw_sum)
    ha_nn σ ht
  have hAeq : (fun _ : ℝ ↦ balancedRateMatrix (fun k ↦ (0 : ℝ) + lam * w k)) = A := by
    funext _; simp [A]
  simp only [hAeq] at h38
  let B : ℝ := 2 * ‖WithLp.toLp p w‖ * ‖controlledHam H - targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ)‖
  have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) (norm_nonneg _)
  have hρ_cont : Continuous fun s ↦ partialTraceRight (coupledState (fun _ ↦ H) A w s σ) :=
    continuous_partialTraceRight (continuous_coupledState continuous_const continuous_const w σ)
  have hexp_eq : ∀ τ, Real.exp (∫ _u in τ..t, (2 * (Fintype.card κ : ℝ) ^ qExp p *
        ‖controlledHam H‖ * ‖WithLp.toLp p w‖ - lam)) = Real.exp (-δ * (t - τ)) := fun τ ↦ by
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    congr 1; dsimp only [δ]; ring
  simp_rw [hexp_eq] at h38
  have hmono : ∫ τ in 0..t, Real.exp (-δ * (t - τ)) *
        (B * schattenNorm p (partialTraceRight (coupledState (fun _ ↦ H) A w τ σ))) ≤
      ∫ τ in 0..t, Real.exp (-δ * (t - τ)) * (B * schattenNorm p σ) := by
    have hexp_c : Continuous fun τ ↦ Real.exp (-δ * (t - τ)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    refine intervalIntegral.integral_mono_on ht
      ((hexp_c.mul (continuous_const.mul
        ((continuous_schattenNorm p).comp hρ_cont))).intervalIntegrable (μ := volume) 0 t)
      ((hexp_c.mul continuous_const).intervalIntegrable (μ := volume) 0 t) fun τ hτ ↦ ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hB_nn) (Real.exp_pos _).le
    exact schattenNorm_simChannel_le p continuous_const (fun _ ↦ hHerm) continuous_const
      (fun _ k ↦ mul_nonneg hlam_nn (hw_nonneg k)) hw_nonneg hw_sum σ hτ.1
  calc schattenNorm p (residualState (fun _ ↦ H) A (fun _ ↦ w) t σ)
      ≤ ∫ τ in 0..t, Real.exp (-δ * (t - τ)) * (B * schattenNorm p σ) := h38.trans hmono
    _ = (∫ τ in 0..t, Real.exp (-δ * (t - τ))) * (B * schattenNorm p σ) :=
        intervalIntegral.integral_mul_const _ _
    _ = ((1 - Real.exp (-δ * t)) / δ) * (B * schattenNorm p σ) := by
        rw [integral_exp_neg_mul_sub hδ.ne' t]
    _ = (B * schattenNorm p σ / δ) * (1 - Real.exp (-δ * t)) := by ring

/-- **Eq. (39)** (`main.tex:576`): constant-parameter bound on `‖𝓡(t)‖_p`:
`‖𝓡(t)‖_p ≤ (2 ‖w‖_p ‖ℋ - H ⊗ 1‖_∞ ‖σ‖_p) / (λ - 2 Q^((p-1)/p) ‖ℋ‖_∞ ‖w‖_p)`. -/
theorem schattenNorm_residualState_const_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {H : κ → Matrix ι ι ℂ} (hHerm : ∀ k, (H k).IsHermitian)
    {w : κ → ℝ} (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k : κ, w k = 1)
    {lam t : ℝ} (ht : 0 ≤ t)
    (hgap : 2 * (Fintype.card κ : ℝ) ^ qExp p * ‖controlledHam H‖ * ‖WithLp.toLp p w‖ < lam)
    (σ : Matrix ι ι ℂ) :
    let A : ℝ → Matrix κ κ ℝ := fun _ ↦ balancedRateMatrix (fun k ↦ lam * w k)
    schattenNorm p (residualState (fun _ ↦ H) A (fun _ ↦ w) t σ) ≤
      (2 * ‖WithLp.toLp p w‖ * ‖controlledHam H - targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ)‖ *
        schattenNorm p σ) /
      (lam - 2 * (Fintype.card κ : ℝ) ^ qExp p * ‖controlledHam H‖ * ‖WithLp.toLp p w‖) := by
  intro A
  have hsharp := schattenNorm_residualState_const_le_sharp p hHerm hw_nonneg hw_sum ht hgap σ
  have hδ : 0 < lam - 2 * (Fintype.card κ : ℝ) ^ qExp p * ‖controlledHam H‖ * ‖WithLp.toLp p w‖ :=
    sub_pos.mpr hgap
  have hfac_le : 1 - Real.exp (-(lam - 2 * (Fintype.card κ : ℝ) ^ qExp p *
      ‖controlledHam H‖ * ‖WithLp.toLp p w‖) * t) ≤ 1 := by
    linarith [Real.exp_pos (-(lam - 2 * (Fintype.card κ : ℝ) ^ qExp p *
      ‖controlledHam H‖ * ‖WithLp.toLp p w‖) * t)]
  have hfrac_nn : 0 ≤ (2 * ‖WithLp.toLp p w‖ *
      ‖controlledHam H - targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ)‖ * schattenNorm p σ) /
      (lam - 2 * (Fintype.card κ : ℝ) ^ qExp p * ‖controlledHam H‖ * ‖WithLp.toLp p w‖) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _))
      (norm_nonneg _)) (schattenNorm_nonneg p σ)) hδ.le
  exact hsharp.trans (mul_le_of_le_one_right hfrac_nn hfac_le)

/-- **Eq. (25) / Eq. (40) sharp form** (`main.tex:386, 580`): general `Q`-node balanced-scheme
induced `p → p` error bound with the exact factor `(1 - exp(-δ T)) < 1`. -/
theorem inducedSchattenNorm_exact_sub_sim_qNode_le_sharp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {H : κ → Matrix ι ι ℂ} (hHerm : ∀ k, (H k).IsHermitian)
    {w : κ → ℝ} (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k : κ, w k = 1)
    {lam T : ℝ} (hT : 0 ≤ T)
    (hgap : 2 * (Fintype.card κ : ℝ) ^ qExp p * ‖controlledHam H‖ * ‖WithLp.toLp p w‖ < lam) :
    let A : ℝ → Matrix κ κ ℝ := fun _ ↦ balancedRateMatrix (fun k ↦ lam * w k)
    let δ : ℝ :=
      lam - 2 * (Fintype.card κ : ℝ) ^ qExp p * ‖controlledHam H‖ * ‖WithLp.toLp p w‖
    inducedSchattenNorm p
      (exactChannel (fun _ ↦ targetHam w H) T -
        simChannel (fun _ ↦ H) A w continuous_const continuous_const T) ≤
      ((4 * (Fintype.card κ : ℝ) ^ qExp p * ‖WithLp.toLp p w‖ *
          ‖controlledHam H - targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ)‖ * ‖controlledHam H‖ * T) / δ) *
        (1 - Real.exp (-δ * T)) := by
  intro A δ
  have hδ : 0 < δ := sub_pos.mpr hgap
  have hfac_nn : 0 ≤ 1 - Real.exp (-δ * T) := by
    have : Real.exp (-δ * T) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith)
    linarith [Real.exp_zero]
  have hB_nn : 0 ≤ ((4 * (Fintype.card κ : ℝ) ^ qExp p * ‖WithLp.toLp p w‖ *
      ‖controlledHam H - targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ)‖ * ‖controlledHam H‖ * T) / δ) *
      (1 - Real.exp (-δ * T)) := by
    refine mul_nonneg (div_nonneg ?_ hδ.le) hfac_nn
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (norm_nonneg _)) (norm_nonneg _))
      (norm_nonneg _)) hT
  rw [inducedSchattenNorm_le_iff p _ hB_nn]
  intro σ
  have h17 := unitarilyInvariantSeminorm_exact_sub_sim_le
    (TauCeti.UnitarilyInvariantSeminorm.schatten ℂ (EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι) p)
    (H := fun _ ↦ H) (A := A) (w := fun _ ↦ w) continuous_const (fun _ ↦ hHerm) continuous_const
    continuous_const hw_sum σ hT
  simp only [← schattenNorm_eq_uis] at h17
  have hR_cont : Continuous fun τ ↦ residualState (fun _ ↦ H) A (fun _ ↦ w) τ σ :=
    continuous_residualState continuous_const continuous_const continuous_const σ
  have hlhs_cont : Continuous fun τ ↦ schattenNorm p (partialTraceRight
      (controlledHam H * residualState (fun _ ↦ H) A (fun _ ↦ w) τ σ -
        residualState (fun _ ↦ H) A (fun _ ↦ w) τ σ * controlledHam H)) :=
    (continuous_schattenNorm p).comp (continuous_partialTraceRight
      ((continuous_const.mul hR_cont).sub (hR_cont.mul continuous_const)))
  let K : ℝ := (4 * (Fintype.card κ : ℝ) ^ qExp p * ‖WithLp.toLp p w‖ *
      ‖controlledHam H - targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ)‖ * ‖controlledHam H‖ *
      schattenNorm p σ) / δ
  have hK_nn : 0 ≤ K := div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (norm_nonneg _))
    (norm_nonneg _)) (norm_nonneg _)) (schattenNorm_nonneg p σ)) hδ.le
  have hpt : ∀ τ ∈ Set.Icc 0 T,
      schattenNorm p (partialTraceRight
        (controlledHam H * residualState (fun _ ↦ H) A (fun _ ↦ w) τ σ -
          residualState (fun _ ↦ H) A (fun _ ↦ w) τ σ * controlledHam H)) ≤
      K * (1 - Real.exp (-δ * τ)) := by
    intro τ hτ
    have hbd := residualState_eq_blockDiag (H := fun _ ↦ H) (A := A) continuous_const
      continuous_const (fun _ ↦ w) σ τ
    have hcomm_bd : controlledHam H * residualState (fun _ ↦ H) A (fun _ ↦ w) τ σ -
        residualState (fun _ ↦ H) A (fun _ ↦ w) τ σ * controlledHam H =
        blockDiag (fun k ↦ H k * diagBlock (residualState (fun _ ↦ H) A (fun _ ↦ w) τ σ) k -
          diagBlock (residualState (fun _ ↦ H) A (fun _ ↦ w) τ σ) k * H k) := by
      conv_lhs => rw [hbd]
      rw [controlledHam_eq_blockDiag, blockDiag_commutator]
    have hrast : schattenNorm p (partialTraceRight (controlledHam H *
          residualState (fun _ ↦ H) A (fun _ ↦ w) τ σ -
          residualState (fun _ ↦ H) A (fun _ ↦ w) τ σ * controlledHam H)) ≤
        2 * (Fintype.card κ : ℝ) ^ qExp p * ‖controlledHam H‖ *
          schattenNorm p (residualState (fun _ ↦ H) A (fun _ ↦ w) τ σ) := by
      calc schattenNorm p _
          ≤ (Fintype.card κ : ℝ) ^ qExp p *
              schattenNorm p (controlledHam H * residualState (fun _ ↦ H) A (fun _ ↦ w) τ σ -
                residualState (fun _ ↦ H) A (fun _ ↦ w) τ σ * controlledHam H) := by
            rw [hcomm_bd]; exact schattenNorm_partialTraceRight_blockDiag_le p _
        _ ≤ (Fintype.card κ : ℝ) ^ qExp p *
              (2 * ‖controlledHam H‖ *
                schattenNorm p (residualState (fun _ ↦ H) A (fun _ ↦ w) τ σ)) :=
            mul_le_mul_of_nonneg_left (schattenNorm_commutator_le p _ _)
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = 2 * (Fintype.card κ : ℝ) ^ qExp p * ‖controlledHam H‖ *
              schattenNorm p (residualState (fun _ ↦ H) A (fun _ ↦ w) τ σ) := by ring
    have h39 := schattenNorm_residualState_const_le_sharp p hHerm hw_nonneg hw_sum hτ.1 hgap σ
    calc schattenNorm p _
        ≤ 2 * (Fintype.card κ : ℝ) ^ qExp p * ‖controlledHam H‖ *
            ((2 * ‖WithLp.toLp p w‖ *
              ‖controlledHam H - targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ)‖ *
              schattenNorm p σ / δ) * (1 - Real.exp (-δ * τ))) :=
          hrast.trans (mul_le_mul_of_nonneg_left h39 (mul_nonneg (mul_nonneg zero_le_two
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (norm_nonneg _)))
      _ = K * (1 - Real.exp (-δ * τ)) := by dsimp only [K]; ring
  have hcont_rhs : Continuous fun τ ↦ K * (1 - Real.exp (-δ * τ)) :=
    continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)))
  have hstep : schattenNorm p ((exactChannel (fun _ ↦ targetHam w H) T -
      simChannel (fun _ ↦ H) A w continuous_const continuous_const T) σ) ≤
      K * (T * (1 - Real.exp (-δ * T))) := by
    calc schattenNorm p ((exactChannel (fun _ ↦ targetHam w H) T -
            simChannel (fun _ ↦ H) A w continuous_const continuous_const T) σ)
        ≤ ∫ τ in 0..T, schattenNorm p (partialTraceRight
            (controlledHam H * residualState (fun _ ↦ H) A (fun _ ↦ w) τ σ -
              residualState (fun _ ↦ H) A (fun _ ↦ w) τ σ * controlledHam H)) := h17
      _ ≤ ∫ τ in 0..T, K * (1 - Real.exp (-δ * τ)) :=
          intervalIntegral.integral_mono_on hT (hlhs_cont.intervalIntegrable (μ := volume) 0 T)
            (hcont_rhs.intervalIntegrable (μ := volume) 0 T) hpt
      _ = K * ∫ τ in 0..T, (1 - Real.exp (-δ * τ)) := intervalIntegral.integral_const_mul _ _
      _ ≤ K * (T * (1 - Real.exp (-δ * T))) :=
          mul_le_mul_of_nonneg_left (integral_one_sub_exp_neg_le hδ hT) hK_nn
  refine hstep.trans_eq ?_
  dsimp only [K]
  ring

/-- **Eq. (25) / Eq. (40)** (`main.tex:386, 580`): general `Q`-node balanced-scheme bound:
`‖E_T - S_T‖_{p → p} ≤
  (4 Q^((p-1)/p) ‖w‖_p ‖ℋ - H ⊗ 1‖_∞ ‖ℋ‖_∞ T) / (λ - 2 Q^((p-1)/p) ‖ℋ‖_∞ ‖w‖_p)`. -/
theorem inducedSchattenNorm_exact_sub_sim_qNode_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {H : κ → Matrix ι ι ℂ} (hHerm : ∀ k, (H k).IsHermitian)
    {w : κ → ℝ} (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k : κ, w k = 1)
    {lam T : ℝ} (hT : 0 ≤ T)
    (hgap : 2 * (Fintype.card κ : ℝ) ^ qExp p * ‖controlledHam H‖ * ‖WithLp.toLp p w‖ < lam) :
    let A : ℝ → Matrix κ κ ℝ := fun _ ↦ balancedRateMatrix (fun k ↦ lam * w k)
    inducedSchattenNorm p
      (exactChannel (fun _ ↦ targetHam w H) T -
        simChannel (fun _ ↦ H) A w continuous_const continuous_const T) ≤
      (4 * (Fintype.card κ : ℝ) ^ qExp p * ‖WithLp.toLp p w‖ *
          ‖controlledHam H - targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ)‖ * ‖controlledHam H‖ * T) /
        (lam - 2 * (Fintype.card κ : ℝ) ^ qExp p * ‖controlledHam H‖ * ‖WithLp.toLp p w‖) := by
  intro A
  have hsharp := inducedSchattenNorm_exact_sub_sim_qNode_le_sharp p hHerm hw_nonneg hw_sum hT hgap
  have hδ : 0 < lam - 2 * (Fintype.card κ : ℝ) ^ qExp p * ‖controlledHam H‖ * ‖WithLp.toLp p w‖ :=
    sub_pos.mpr hgap
  have hfrac_nn : 0 ≤ (4 * (Fintype.card κ : ℝ) ^ qExp p * ‖WithLp.toLp p w‖ *
      ‖controlledHam H - targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ)‖ * ‖controlledHam H‖ * T) /
      (lam - 2 * (Fintype.card κ : ℝ) ^ qExp p * ‖controlledHam H‖ * ‖WithLp.toLp p w‖) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (norm_nonneg _)) (norm_nonneg _))
      (norm_nonneg _)) hT) hδ.le
  have hfac_le : 1 - Real.exp (-(lam - 2 * (Fintype.card κ : ℝ) ^ qExp p *
      ‖controlledHam H‖ * ‖WithLp.toLp p w‖) * T) ≤ 1 := by
    linarith [Real.exp_pos (-(lam - 2 * (Fintype.card κ : ℝ) ^ qExp p *
      ‖controlledHam H‖ * ‖WithLp.toLp p w‖) * T)]
  exact hsharp.trans (mul_le_of_le_one_right hfrac_nn hfac_le)

/-- Operator-norm bounds `‖ℋ‖ ≤ C` and `‖ℋ - H ⊗ 1‖ ≤ 2 C` whenever `‖H k‖ ≤ C` for all `k`,
`0 ≤ w k`, and `∑ k, w k = 1`. -/
theorem controlledHam_norm_bounds {H : κ → Matrix ι ι ℂ} {w : κ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hH : ∀ k, ‖H k‖ ≤ C) (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k : κ, w k = 1) :
    ‖controlledHam H‖ ≤ C ∧
      ‖controlledHam H - targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ)‖ ≤ 2 * C := by
  have h1 : ‖controlledHam H‖ ≤ C := by
    rw [controlledHam_eq_blockDiag, l2OpNorm_blockDiag_le_iff _ hC]
    exact hH
  have hHbar : ‖targetHam w H‖ ≤ C := by
    rw [targetHam_eq_sum]
    calc ‖∑ k : κ, (w k : ℂ) • H k‖
        ≤ ∑ k : κ, ‖(w k : ℂ) • H k‖ := norm_sum_le _ _
      _ = ∑ k : κ, w k * ‖H k‖ := Finset.sum_congr rfl fun k _ ↦ by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw_nonneg k)]
      _ ≤ ∑ k : κ, w k * C :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hH k) (hw_nonneg k)
      _ = (∑ k : κ, w k) * C := (Finset.sum_mul ..).symm
      _ = C := by rw [hw_sum, one_mul]
  have h2 : ‖controlledHam H - targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ)‖ ≤ 2 * C := by
    have hone : targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ) = blockDiag (fun _ : κ ↦ targetHam w H) := by
      have : (1 : Matrix κ κ ℂ) = Matrix.diagonal (fun _ : κ ↦ (1 : ℂ)) := by
        ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
      rw [this, kronecker_diagonal_eq_blockDiag]
      congr 1; funext _; simp
    rw [controlledHam_eq_blockDiag, hone, ← blockDiag_sub,
      l2OpNorm_blockDiag_le_iff _ (by linarith)]
    intro k
    calc ‖H k - targetHam w H‖ ≤ ‖H k‖ + ‖targetHam w H‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add (hH k) hHbar
      _ = 2 * C := by ring
  exact ⟨h1, h2⟩

/-- Helper reducing Eq. (25) to Eq. (26) whenever `Q^(qExp p) * ‖w‖_p = 1` and `∀ k, ‖H k‖ ≤ C`.
Includes BOTH non-strict `≤` (for `0 ≤ C, 0 ≤ T`) and strict `<` (when `0 < C, 0 < T`). -/
private theorem inducedSchattenNorm_exact_sub_sim_eq26_of_prod_eq_one (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {H : κ → Matrix ι ι ℂ} (hHerm : ∀ k, (H k).IsHermitian)
    {w : κ → ℝ} (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k : κ, w k = 1)
    (hprod : (Fintype.card κ : ℝ) ^ qExp p * ‖WithLp.toLp p w‖ = 1)
    {C lam T : ℝ} (hC : 0 ≤ C) (hH_le : ∀ k, ‖H k‖ ≤ C)
    (hT : 0 ≤ T) (hlam : 2 * C < lam) :
    let A : ℝ → Matrix κ κ ℝ := fun _ ↦ balancedRateMatrix (fun k ↦ lam * w k)
    inducedSchattenNorm p
      (exactChannel (fun _ ↦ targetHam w H) T -
        simChannel (fun _ ↦ H) A w continuous_const continuous_const T) ≤
      (8 * C ^ 2 * T / (lam - 2 * C)) * (1 - Real.exp (-(lam - 2 * C) * T)) := by
  intro A
  obtain ⟨hctrl, hdiff⟩ := controlledHam_norm_bounds hC hH_le hw_nonneg hw_sum
  have hα_eq : 2 * (Fintype.card κ : ℝ) ^ qExp p * ‖controlledHam H‖ * ‖WithLp.toLp p w‖ =
      2 * ‖controlledHam H‖ := by
    calc 2 * (Fintype.card κ : ℝ) ^ qExp p * ‖controlledHam H‖ * ‖WithLp.toLp p w‖
        = 2 * ((Fintype.card κ : ℝ) ^ qExp p * ‖WithLp.toLp p w‖) * ‖controlledHam H‖ := by ring
      _ = 2 * ‖controlledHam H‖ := by rw [hprod, mul_one]
  have hgap : 2 * (Fintype.card κ : ℝ) ^ qExp p * ‖controlledHam H‖ * ‖WithLp.toLp p w‖ < lam := by
    rw [hα_eq]; linarith
  have hsharp := inducedSchattenNorm_exact_sub_sim_qNode_le_sharp p hHerm hw_nonneg hw_sum hT hgap
  set δ := lam - 2 * (Fintype.card κ : ℝ) ^ qExp p * ‖controlledHam H‖ * ‖WithLp.toLp p w‖
  have hδ_pos : 0 < δ := sub_pos.mpr hgap
  have hδ0_pos : 0 < lam - 2 * C := sub_pos.mpr hlam
  have hδ_ge : lam - 2 * C ≤ δ := by
    dsimp only [δ]; rw [hα_eq]; linarith
  have hnum_le : 4 * (Fintype.card κ : ℝ) ^ qExp p * ‖WithLp.toLp p w‖ *
      ‖controlledHam H - targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ)‖ * ‖controlledHam H‖ * T ≤
      8 * C ^ 2 * T := by
    have hrw : 4 * (Fintype.card κ : ℝ) ^ qExp p * ‖WithLp.toLp p w‖ *
        ‖controlledHam H - targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ)‖ * ‖controlledHam H‖ * T =
        4 * ((Fintype.card κ : ℝ) ^ qExp p * ‖WithLp.toLp p w‖) *
        ‖controlledHam H - targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ)‖ * ‖controlledHam H‖ * T := by ring
    rw [hrw, hprod, mul_one]
    calc 4 * ‖controlledHam H - targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ)‖ * ‖controlledHam H‖ * T
        ≤ 4 * (2 * C) * C * T := by gcongr
      _ = 8 * C ^ 2 * T := by ring
  have hanti : (1 - Real.exp (-δ * T)) / δ ≤
      (1 - Real.exp (-(lam - 2 * C) * T)) / (lam - 2 * C) := by
    rw [← integral_exp_neg_mul_sub hδ_pos.ne' T, ← integral_exp_neg_mul_sub hδ0_pos.ne' T]
    have hc1 : Continuous fun τ ↦ Real.exp (-δ * (T - τ)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    have hc2 : Continuous fun τ ↦ Real.exp (-(lam - 2 * C) * (T - τ)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    refine intervalIntegral.integral_mono_on hT (hc1.intervalIntegrable (μ := volume) 0 T)
      (hc2.intervalIntegrable (μ := volume) 0 T) fun τ hτ ↦ ?_
    exact Real.exp_le_exp.mpr (by nlinarith [hτ.2, hδ_ge])
  have hfac_nn : 0 ≤ (1 - Real.exp (-δ * T)) / δ := by
    rw [← integral_exp_neg_mul_sub hδ_pos.ne' T]
    exact intervalIntegral.integral_nonneg hT fun τ _ ↦ (Real.exp_pos _).le
  refine hsharp.trans ?_
  calc ((4 * (Fintype.card κ : ℝ) ^ qExp p * ‖WithLp.toLp p w‖ *
          ‖controlledHam H - targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ)‖ * ‖controlledHam H‖ * T) / δ) *
          (1 - Real.exp (-δ * T))
      = (4 * (Fintype.card κ : ℝ) ^ qExp p * ‖WithLp.toLp p w‖ *
          ‖controlledHam H - targetHam w H ⊗ₖ (1 : Matrix κ κ ℂ)‖ * ‖controlledHam H‖ * T) *
          ((1 - Real.exp (-δ * T)) / δ) := by ring
    _ ≤ (8 * C ^ 2 * T) * ((1 - Real.exp (-(lam - 2 * C) * T)) / (lam - 2 * C)) :=
        mul_le_mul hnum_le hanti hfac_nn (by positivity)
    _ = (8 * C ^ 2 * T / (lam - 2 * C)) * (1 - Real.exp (-(lam - 2 * C) * T)) := by ring

/-- **Eq. (26) for `p = 1` (constant `H, w`)** (`Eq:NormNNode`, `main.tex:390`):
`‖E_T - S_T‖_{1 → 1} ≤ 8 C² T / (λ - 2 C)` for any probability distribution `w` and `λ > 2 C`. -/
theorem inducedSchattenNorm_one_exact_sub_sim_le
    {H : κ → Matrix ι ι ℂ} (hHerm : ∀ k, (H k).IsHermitian)
    {w : κ → ℝ} (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k : κ, w k = 1)
    {C lam T : ℝ} (hC : 0 ≤ C) (hH_le : ∀ k, ‖H k‖ ≤ C)
    (hT : 0 ≤ T) (hlam : 2 * C < lam) :
    let A : ℝ → Matrix κ κ ℝ := fun _ ↦ balancedRateMatrix (fun k ↦ lam * w k)
    inducedSchattenNorm 1
      (exactChannel (fun _ ↦ targetHam w H) T -
        simChannel (fun _ ↦ H) A w continuous_const continuous_const T) ≤
      8 * C ^ 2 * T / (lam - 2 * C) := by
  intro A
  have hsharp := inducedSchattenNorm_exact_sub_sim_eq26_of_prod_eq_one 1 hHerm hw_nonneg hw_sum
    (card_rpow_qExp_one_mul_lpNorm hw_nonneg hw_sum) hC hH_le hT hlam
  have hδ0 : 0 < lam - 2 * C := sub_pos.mpr hlam
  exact hsharp.trans (mul_le_of_le_one_right (div_nonneg (by positivity) hδ0.le)
    (by linarith [Real.exp_pos (-(lam - 2 * C) * T)]))

/-- **Strict Eq. (26) for `p = 1` (constant `H, w`)**: when `0 < C` and `0 < T` and `2 C < λ`,
`‖E_T - S_T‖_{1 → 1} < 8 C² T / (λ - 2 C)` strictly. -/
theorem inducedSchattenNorm_one_exact_sub_sim_lt
    {H : κ → Matrix ι ι ℂ} (hHerm : ∀ k, (H k).IsHermitian)
    {w : κ → ℝ} (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k : κ, w k = 1)
    {C lam T : ℝ} (hC : 0 < C) (hH_le : ∀ k, ‖H k‖ ≤ C)
    (hT : 0 < T) (hlam : 2 * C < lam) :
    let A : ℝ → Matrix κ κ ℝ := fun _ ↦ balancedRateMatrix (fun k ↦ lam * w k)
    inducedSchattenNorm 1
      (exactChannel (fun _ ↦ targetHam w H) T -
        simChannel (fun _ ↦ H) A w continuous_const continuous_const T) <
      8 * C ^ 2 * T / (lam - 2 * C) := by
  intro A
  have hsharp := inducedSchattenNorm_exact_sub_sim_eq26_of_prod_eq_one 1 hHerm hw_nonneg hw_sum
    (card_rpow_qExp_one_mul_lpNorm hw_nonneg hw_sum) hC.le hH_le hT.le hlam
  have hδ0 : 0 < lam - 2 * C := sub_pos.mpr hlam
  have hpos : 0 < 8 * C ^ 2 * T / (lam - 2 * C) := div_pos (by positivity) hδ0
  have hfac : 1 - Real.exp (-(lam - 2 * C) * T) < 1 := by
    linarith [Real.exp_pos (-(lam - 2 * C) * T)]
  exact hsharp.trans_lt (mul_lt_of_lt_one_right hpos hfac)

/-- **Eq. (26) for uniform weights `w_k = 1 / Q` and ALL `1 ≤ p ≤ ∞`** (`Eq:NormNNode`,
`main.tex:388-390`): `‖E_T - S_T‖_{p → p} ≤ 8 C² T / (λ - 2 C)`. -/
theorem inducedSchattenNorm_uniform_exact_sub_sim_le [Nonempty κ] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {H : κ → Matrix ι ι ℂ} (hHerm : ∀ k, (H k).IsHermitian)
    {C lam T : ℝ} (hC : 0 ≤ C) (hH_le : ∀ k, ‖H k‖ ≤ C)
    (hT : 0 ≤ T) (hlam : 2 * C < lam) :
    let w : κ → ℝ := fun _ ↦ (Fintype.card κ : ℝ)⁻¹
    let A : ℝ → Matrix κ κ ℝ := fun _ ↦ balancedRateMatrix (fun k ↦ lam * w k)
    inducedSchattenNorm p
      (exactChannel (fun _ ↦ targetHam w H) T -
        simChannel (fun _ ↦ H) A w continuous_const continuous_const T) ≤
      8 * C ^ 2 * T / (lam - 2 * C) := by
  intro w A
  have hQpos : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hw_nn : ∀ k, 0 ≤ w k := fun _ ↦ inv_nonneg.mpr hQpos.le
  have hw_sum : ∑ k : κ, w k = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul]
  have hsharp := inducedSchattenNorm_exact_sub_sim_eq26_of_prod_eq_one p hHerm hw_nn hw_sum
    (card_rpow_qExp_mul_lpNorm_uniform p) hC hH_le hT hlam
  have hδ0 : 0 < lam - 2 * C := sub_pos.mpr hlam
  exact hsharp.trans (mul_le_of_le_one_right (div_nonneg (by positivity) hδ0.le)
    (by linarith [Real.exp_pos (-(lam - 2 * C) * T)]))

/-- **Eq. (26) for `p = 1` with time-dependent `H(t)` and slowly varying `w(t)`**
(`main.tex:390, 397`): whenever `a_k(t) = w'_k(t) + λ w_k(t) ≥ 0`, `‖H_k(t)‖_∞ ≤ C`, and
`λ > 2 C`, `‖E_T - S_T‖_{1 → 1} ≤ (8 C² T / (λ - 2 C)) (1 - exp(-(λ - 2 C) T))`. -/
theorem inducedSchattenNorm_one_timeDep_exact_sub_sim_le
    {H : ℝ → κ → Matrix ι ι ℂ} {w w' : ℝ → κ → ℝ} {C lam T : ℝ}
    (hH : Continuous H) (hHerm : ∀ s k, (H s k).IsHermitian)
    (hw' : Continuous w')
    (hw_deriv : ∀ s i, HasDerivAt (fun u ↦ w u i) (w' s i) s)
    (hw_nonneg : ∀ s k, 0 ≤ w s k)
    (hw_sum : ∀ s, ∑ k : κ, w s k = 1)
    (ha_nonneg : ∀ s k, 0 ≤ w' s k + lam * w s k)
    (hC : 0 ≤ C) (hH_le : ∀ s k, ‖H s k‖ ≤ C)
    (hT : 0 ≤ T) (hlam : 2 * C < lam) :
    let a : ℝ → κ → ℝ := fun s k ↦ w' s k + lam * w s k
    let A : ℝ → Matrix κ κ ℝ := fun s ↦ balancedRateMatrix (a s)
    have hA_cont : Continuous A := by
      have hw_c : Continuous w :=
        continuous_pi fun k ↦ continuous_iff_continuousAt.mpr fun s ↦ (hw_deriv s k).continuousAt
      have ha_c : Continuous a :=
        continuous_pi fun k ↦ ((continuous_apply k).comp hw').add
          (continuous_const.mul ((continuous_apply k).comp hw_c))
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      simp only [A, balancedRateMatrix_apply]
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]
        exact ((continuous_apply j).comp ha_c).sub
          (continuous_finset_sum_of_continuous Finset.univ (fun k s ↦ a s k)
            fun k _ ↦ (continuous_apply k).comp ha_c)
      · simp only [hij, ↓reduceIte]
        exact (continuous_apply j).comp ha_c
    inducedSchattenNorm 1
      (exactChannel (fun s ↦ targetHam (w s) (H s)) T -
        simChannel H A (w 0) hH hA_cont T) ≤
      (8 * C ^ 2 * T / (lam - 2 * C)) * (1 - Real.exp (-(lam - 2 * C) * T)) := by
  intro a A hA_cont
  have hw_cont : Continuous w :=
    continuous_pi fun k ↦ continuous_iff_continuousAt.mpr fun s ↦ (hw_deriv s k).continuousAt
  have ha_cont : Continuous a :=
    continuous_pi fun k ↦ ((continuous_apply k).comp hw').add
      (continuous_const.mul ((continuous_apply k).comp hw_cont))
  have hδ0 : 0 < lam - 2 * C := sub_pos.mpr hlam
  have hfac_nn : 0 ≤ 1 - Real.exp (-(lam - 2 * C) * T) := by
    have : Real.exp (-(lam - 2 * C) * T) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith)
    linarith [Real.exp_zero]
  rw [inducedSchattenNorm_le_iff 1 _ (mul_nonneg (div_nonneg (by positivity) hδ0.le) hfac_nn)]
  intro σ
  have hσ_nn := schattenNorm_nonneg 1 σ
  have h17 := unitarilyInvariantSeminorm_exact_sub_sim_le
    (TauCeti.UnitarilyInvariantSeminorm.schatten ℂ (EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι) 1)
    hH hHerm hA_cont hw_cont (hw_sum 0) σ hT
  simp only [← schattenNorm_eq_uis] at h17
  have hwp_one : ∀ s, ‖WithLp.toLp (1 : ℝ≥0∞) (w s)‖ = 1 := fun s ↦ by
    have h := card_rpow_qExp_one_mul_lpNorm (hw_nonneg s) (hw_sum s)
    simpa only [qExp_one, Real.rpow_zero, one_mul] using h
  have hR_le : ∀ τ, 0 ≤ τ →
      schattenNorm 1 (residualState H A w τ σ) ≤
        (4 * C * schattenNorm 1 σ / (lam - 2 * C)) * (1 - Real.exp (-(lam - 2 * C) * τ)) := by
    intro τ hτ
    have h38 := schattenNorm_residualState_le_integral 1 hH hHerm hw' continuous_const
      hw_deriv hw_nonneg hw_sum ha_nonneg σ hτ
    have hctrl_cont : Continuous fun s ↦ controlledHam (H s) := continuous_controlledHam hH
    have hHbar_cont : Continuous fun s ↦ targetHam (w s) (H s) := continuous_targetHam hw_cont hH
    have hρ_cont : Continuous fun s ↦ partialTraceRight (coupledState H A (w 0) s σ) :=
      continuous_partialTraceRight (continuous_coupledState hH hA_cont (w 0) σ)
    let γ : ℝ → ℝ := fun u ↦
      2 * (Fintype.card κ : ℝ) ^ qExp 1 * ‖controlledHam (H u)‖ * ‖WithLp.toLp 1 (w u)‖ - lam
    have hγ_cont : Continuous γ := by
      have hα_c : Continuous fun s ↦
          2 * (Fintype.card κ : ℝ) ^ qExp 1 * ‖controlledHam (H s)‖ * ‖WithLp.toLp 1 (w s)‖ := by
        simp_rw [qExp_one, Real.rpow_zero, mul_one, hwp_one, mul_one]
        exact continuous_const.mul (continuous_norm.comp hctrl_cont)
      exact hα_c.sub continuous_const
    have hβ_cont : Continuous fun s ↦
        2 * ‖WithLp.toLp 1 (w s)‖ *
          ‖controlledHam (H s) - targetHam (w s) (H s) ⊗ₖ (1 : Matrix κ κ ℂ)‖ *
          schattenNorm 1 (partialTraceRight (coupledState H A (w 0) s σ)) := by
      simp_rw [hwp_one, mul_one]
      exact (continuous_const.mul (continuous_norm.comp
        (hctrl_cont.sub (continuous_kronecker hHbar_cont continuous_const)))).mul
        ((continuous_schattenNorm 1).comp hρ_cont)
    have hLγ_cont : Continuous fun s ↦ ∫ u in 0..s, γ u :=
      continuous_iff_continuousAt.mpr fun s ↦
        (hγ_cont.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt
    have hexp_lhs_cont : Continuous fun s ↦ Real.exp (∫ u in s..τ, γ u) := by
      have hrew : (fun s ↦ Real.exp (∫ u in s..τ, γ u)) =
          fun s ↦ Real.exp ((∫ u in 0..τ, γ u) - ∫ u in 0..s, γ u) := by
        funext s; congr 1
        have hsp : (∫ u in 0..s, γ u) + ∫ u in s..τ, γ u = ∫ u in 0..τ, γ u :=
          intervalIntegral.integral_add_adjacent_intervals
            (hγ_cont.intervalIntegrable (μ := volume) 0 s)
            (hγ_cont.intervalIntegrable (μ := volume) s τ)
        linarith
      rw [hrew]
      exact Real.continuous_exp.comp (continuous_const.sub hLγ_cont)
    have hexp_rhs_cont : Continuous fun s ↦ Real.exp (-(lam - 2 * C) * (τ - s)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    have hmono : ∫ s in 0..τ, Real.exp (∫ u in s..τ, γ u) *
          (2 * ‖WithLp.toLp 1 (w s)‖ *
            ‖controlledHam (H s) - targetHam (w s) (H s) ⊗ₖ (1 : Matrix κ κ ℂ)‖ *
            schattenNorm 1 (partialTraceRight (coupledState H A (w 0) s σ))) ≤
        ∫ s in 0..τ, Real.exp (-(lam - 2 * C) * (τ - s)) * (4 * C * schattenNorm 1 σ) := by
      refine intervalIntegral.integral_mono_on hτ
        ((hexp_lhs_cont.mul hβ_cont).intervalIntegrable (μ := volume) 0 τ)
        ((hexp_rhs_cont.mul continuous_const).intervalIntegrable (μ := volume) 0 τ) fun s hs ↦ ?_
      have hexp_le : Real.exp (∫ u in s..τ, γ u) ≤ Real.exp (-(lam - 2 * C) * (τ - s)) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : ∫ u in s..τ, γ u ≤ ∫ _u in s..τ, (2 * C - lam) := by
          refine intervalIntegral.integral_mono_on hs.2
            (hγ_cont.intervalIntegrable (μ := volume) s τ)
            (continuous_const.intervalIntegrable (μ := volume) s τ) fun u _ ↦ ?_
          dsimp only [γ]
          rw [qExp_one, Real.rpow_zero, mul_one, hwp_one u, mul_one]
          have hnb := (controlledHam_norm_bounds hC (hH_le u) (hw_nonneg u) (hw_sum u)).1
          linarith
        simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
        linarith
      have hβ_le : 2 * ‖WithLp.toLp 1 (w s)‖ *
          ‖controlledHam (H s) - targetHam (w s) (H s) ⊗ₖ (1 : Matrix κ κ ℂ)‖ *
          schattenNorm 1 (partialTraceRight (coupledState H A (w 0) s σ)) ≤
          4 * C * schattenNorm 1 σ := by
        rw [hwp_one s, mul_one]
        have hnb := (controlledHam_norm_bounds hC (hH_le s) (hw_nonneg s) (hw_sum s)).2
        have hcon := schattenNorm_simChannel_le 1 hH hHerm ha_cont ha_nonneg
          (hw_nonneg 0) (hw_sum 0) σ hs.1
        have hρ_nn := schattenNorm_nonneg 1 (partialTraceRight (coupledState H A (w 0) s σ))
        calc 2 * ‖controlledHam (H s) - targetHam (w s) (H s) ⊗ₖ (1 : Matrix κ κ ℂ)‖ *
              schattenNorm 1 (partialTraceRight (coupledState H A (w 0) s σ))
            ≤ 2 * (2 * C) * schattenNorm 1 σ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hnb zero_le_two) hcon hρ_nn (by positivity)
          _ = 4 * C * schattenNorm 1 σ := by ring
      have hβ_nn : 0 ≤ 2 * ‖WithLp.toLp 1 (w s)‖ *
          ‖controlledHam (H s) - targetHam (w s) (H s) ⊗ₖ (1 : Matrix κ κ ℂ)‖ *
          schattenNorm 1 (partialTraceRight (coupledState H A (w 0) s σ)) :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) (norm_nonneg _))
          (schattenNorm_nonneg 1 _)
      exact mul_le_mul hexp_le hβ_le hβ_nn (Real.exp_pos _).le
    calc schattenNorm 1 (residualState H A w τ σ)
        ≤ ∫ s in 0..τ, Real.exp (-(lam - 2 * C) * (τ - s)) * (4 * C * schattenNorm 1 σ) :=
          h38.trans hmono
      _ = (∫ s in 0..τ, Real.exp (-(lam - 2 * C) * (τ - s))) * (4 * C * schattenNorm 1 σ) :=
          intervalIntegral.integral_mul_const _ _
      _ = ((1 - Real.exp (-(lam - 2 * C) * τ)) / (lam - 2 * C)) * (4 * C * schattenNorm 1 σ) := by
          rw [integral_exp_neg_mul_sub hδ0.ne' τ]
      _ = (4 * C * schattenNorm 1 σ / (lam - 2 * C)) * (1 - Real.exp (-(lam - 2 * C) * τ)) := by
          ring
  have hR_cont : Continuous fun τ ↦ residualState H A w τ σ :=
    continuous_residualState hH hA_cont hw_cont σ
  have hctrl_cont : Continuous fun τ ↦ controlledHam (H τ) := continuous_controlledHam hH
  have hlhs_cont : Continuous fun τ ↦ schattenNorm 1 (partialTraceRight
      (controlledHam (H τ) * residualState H A w τ σ -
        residualState H A w τ σ * controlledHam (H τ))) :=
    (continuous_schattenNorm 1).comp (continuous_partialTraceRight
      ((hctrl_cont.mul hR_cont).sub (hR_cont.mul hctrl_cont)))
  let K : ℝ := 8 * C ^ 2 * schattenNorm 1 σ / (lam - 2 * C)
  have hK_nn : 0 ≤ K := div_nonneg (mul_nonneg (by positivity) hσ_nn) hδ0.le
  have hpt : ∀ τ ∈ Set.Icc 0 T,
      schattenNorm 1 (partialTraceRight
        (controlledHam (H τ) * residualState H A w τ σ -
          residualState H A w τ σ * controlledHam (H τ))) ≤
      K * (1 - Real.exp (-(lam - 2 * C) * τ)) := by
    intro τ hτ
    have hbd := residualState_eq_blockDiag hH hA_cont w σ τ
    have hcomm_bd : controlledHam (H τ) * residualState H A w τ σ -
        residualState H A w τ σ * controlledHam (H τ) =
        blockDiag (fun k ↦ H τ k * diagBlock (residualState H A w τ σ) k -
          diagBlock (residualState H A w τ σ) k * H τ k) := by
      conv_lhs => rw [hbd]
      rw [controlledHam_eq_blockDiag, blockDiag_commutator]
    have hrast : schattenNorm 1 (partialTraceRight
          (controlledHam (H τ) * residualState H A w τ σ -
            residualState H A w τ σ * controlledHam (H τ))) ≤
        2 * C * schattenNorm 1 (residualState H A w τ σ) := by
      have hnb := (controlledHam_norm_bounds hC (hH_le τ) (hw_nonneg τ) (hw_sum τ)).1
      have hR_nn := schattenNorm_nonneg 1 (residualState H A w τ σ)
      calc schattenNorm 1 _
          ≤ (Fintype.card κ : ℝ) ^ qExp 1 *
              schattenNorm 1 (controlledHam (H τ) * residualState H A w τ σ -
                residualState H A w τ σ * controlledHam (H τ)) := by
            rw [hcomm_bd]; exact schattenNorm_partialTraceRight_blockDiag_le 1 _
        _ = schattenNorm 1 (controlledHam (H τ) * residualState H A w τ σ -
              residualState H A w τ σ * controlledHam (H τ)) := by
            rw [qExp_one, Real.rpow_zero, one_mul]
        _ ≤ 2 * ‖controlledHam (H τ)‖ * schattenNorm 1 (residualState H A w τ σ) :=
            schattenNorm_commutator_le 1 _ _
        _ ≤ 2 * C * schattenNorm 1 (residualState H A w τ σ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnb zero_le_two) hR_nn
    calc schattenNorm 1 _
        ≤ 2 * C * ((4 * C * schattenNorm 1 σ / (lam - 2 * C)) *
            (1 - Real.exp (-(lam - 2 * C) * τ))) :=
          hrast.trans (mul_le_mul_of_nonneg_left (hR_le τ hτ.1) (by positivity))
      _ = K * (1 - Real.exp (-(lam - 2 * C) * τ)) := by dsimp only [K]; ring
  have hcont_rhs : Continuous fun τ ↦ K * (1 - Real.exp (-(lam - 2 * C) * τ)) :=
    continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)))
  have hstep : schattenNorm 1 ((exactChannel (fun s ↦ targetHam (w s) (H s)) T -
      simChannel H A (w 0) hH hA_cont T) σ) ≤ K * (T * (1 - Real.exp (-(lam - 2 * C) * T))) := by
    calc schattenNorm 1 ((exactChannel (fun s ↦ targetHam (w s) (H s)) T -
            simChannel H A (w 0) hH hA_cont T) σ)
        ≤ ∫ τ in 0..T, schattenNorm 1 (partialTraceRight
            (controlledHam (H τ) * residualState H A w τ σ -
              residualState H A w τ σ * controlledHam (H τ))) := h17
      _ ≤ ∫ τ in 0..T, K * (1 - Real.exp (-(lam - 2 * C) * τ)) :=
          intervalIntegral.integral_mono_on hT (hlhs_cont.intervalIntegrable (μ := volume) 0 T)
            (hcont_rhs.intervalIntegrable (μ := volume) 0 T) hpt
      _ = K * ∫ τ in 0..T, (1 - Real.exp (-(lam - 2 * C) * τ)) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ K * (T * (1 - Real.exp (-(lam - 2 * C) * T))) :=
          mul_le_mul_of_nonneg_left (integral_one_sub_exp_neg_le hδ0 hT) hK_nn
  refine hstep.trans_eq ?_
  dsimp only [K]
  ring

end QNodeCase

end Papers.arxiv_2411_06485
