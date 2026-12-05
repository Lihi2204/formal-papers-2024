module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiping Zuo, Jiajia Guo, Biyun Sheng, Chen
   Dai, Fu Xiao, Shi Jin, "Fluid Antenna for Mobile Edge Computing", arXiv:2403.11806 (v1),
   https://arxiv.org/abs/2403.11806v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2403_11806.Optimization

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Convexity Analysis and General Non-Convexity of Subproblem `P2-1`

Analyzes the optimization subproblem `P2-1` (`equ:P2-1`) from Section 3
(`sec:ProblemFormulation`) of `arXiv:2403.11806v1` (`MA_MEC.tex`), proving blockwise convexity
and establishing exact Hessian indefiniteness and general non-convexity results underlying the
Case-2 refutation of `Theorem:p2-1` (`ProofTheorem:p2-1`, `equ:HessianMatrix`), proved under
standard Lean axioms. Concrete Table-1-scale witnesses and refutations live in
`Counterexample.lean`.

## Main declarations

- `IsConvexP2_1`: formalization of the claim that `P2-1` has convex feasible set and convex
  objective on its feasible set (`Theorem:p2-1`).
- `claimedHessian`, `claimedHessian_posSemidef`: the diagonal Hessian stated in
  `equ:HessianMatrix`.
- `trueHessian`, `trueHessian_eq_secondFDeriv`, `trueHessian_det`, `trueHessian_not_posSemidef`,
  `trueHessian_ne_claimedHessian`: exact second Fréchet derivative of `T_n(β_n, f_n^M)`, showing
  nonzero off-diagonal mixed partial `-C_M D_n ε_M ι_M / (f_n^M)²`, negative determinant, and
  strict indefiniteness for all positive physical parameters.
- `convexOn_objectiveP2_1_beta_fixed_freq`, `convexOn_objectiveP2_1_freq_fixed_beta`: positive
  blockwise convexity of `T` in `β` alone and in `f^M` alone.
- `objectiveP2_1_not_convexOn_unconstrained`, `objectiveP2_1_not_convexOn_of_two_feasible`,
  `feasibleSetP2_1_not_convex_of_mid_violates`: general non-convexity results.

## Source correspondence

- `MA_MEC.tex:157-174` (`Theorem:p2-1`, `ProofTheorem:p2-1`, `equ:HessianMatrix`).

## Formalization Notes

- `Theorem:p2-1` (`MA_MEC.tex:158-160`) and `ProofTheorem:p2-1` (`MA_MEC.tex:162-174`) are
  false: `equ:HessianMatrix` omits the nonzero mixed partial derivative `∂²T / (∂β_n ∂f_n^M)`,
  making every user's true Hessian strictly indefinite; `T` is non-convex on the relaxed domain
  `C2' × C3` for all positive system parameters, and the `C5`-constrained feasible set
  `feasibleSetP2_1` is non-convex when `T̄_n` restricts midpoint latency violations. Concrete
  refutations on Table 1 scales are proved in `Counterexample.lean`, and downstream
  convexity-based claims (`MA_MEC.tex:175`, `Algorithm_IPPSO` Step 4 at `MA_MEC.tex:223`) are
  accordingly omitted.
-/

public section

namespace Papers.arxiv_2403_11806

open Matrix
open scoped ComplexConjugate InnerProductSpace Topology

/-! ### Convexity Claim for `P2-1` and Hessian Comparison (`Theorem:p2-1`, `equ:HessianMatrix`) -/

/-- Formal statement of `Theorem:p2-1`: subproblem `P2-1` (`equ:P2-1`) is a convex optimization
problem (its feasible set is convex and its objective is convex on that feasible set). -/
def IsConvexP2_1 {N M : ℕ} (lam : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask) (sigmaSq : ℝ)
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) : Prop :=
  Convex ℝ (feasibleSetP2_1 lam L ch srv u sigmaSq d) ∧
    ConvexOn ℝ (feasibleSetP2_1 lam L ch srv u sigmaSq d)
      (objectiveP2_1 lam L ch srv u sigmaSq d)

@[simp]
theorem isConvexP2_1_iff {N M : ℕ} (lam : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask) (sigmaSq : ℝ)
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) :
    IsConvexP2_1 lam L ch srv u sigmaSq d ↔
      Convex ℝ (feasibleSetP2_1 lam L ch srv u sigmaSq d) ∧
        ConvexOn ℝ (feasibleSetP2_1 lam L ch srv u sigmaSq d)
          (objectiveP2_1 lam L ch srv u sigmaSq d) := by
  rfl

/-- MEC server effective workload constant `K_n = C_M D_n ε_M ι_M` for user `n`. -/
noncomputable def mecWorkload (srv : MECServer) (u : UserTask) : ℝ :=
  srv.cyclesPerSample * u.dataSize * srv.miniBatchRatio * (srv.sgdIters : ℝ)

theorem mecWorkload_def (srv : MECServer) (u : UserTask) :
    mecWorkload srv u =
      srv.cyclesPerSample * u.dataSize * srv.miniBatchRatio * (srv.sgdIters : ℝ) := by
  rfl

/-- Positivity of `mecWorkload` under strictly positive server and task parameters. -/
theorem mecWorkload_pos {srv : MECServer} {u : UserTask}
    (hsrv : srv.IsPositive) (hu : u.IsPositive) :
    0 < mecWorkload srv u := by
  rw [MECServer.isPositive_iff] at hsrv
  rw [UserTask.isPositive_iff] at hu
  rcases hsrv with ⟨hCM, hεM, -, hιM, -, -⟩
  rcases hu with ⟨-, hDn, -, -, -, -, -, -⟩
  exact mul_pos (mul_pos (mul_pos hCM hDn) hεM) (Nat.cast_pos.mpr hιM)

/-- Paper's claimed Hessian matrix `ℋ_n` in `equ:HessianMatrix` (`MA_MEC.tex:165-171`), with
off-diagonal entries erroneously set to zero. -/
noncomputable def claimedHessian (srv : MECServer) (u : UserTask) (β fM : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 1 ∧ j = 1 then
      2 * srv.cyclesPerSample * u.dataSize * srv.miniBatchRatio * (srv.sgdIters : ℝ) * β /
        (fM ^ 3)
    else 0

/-- The erroneous diagonal matrix `claimedHessian` is positive semidefinite for `β ≥ 0`, `fM > 0`,
explaining why `ProofTheorem:p2-1` falsely inferred convexity from `equ:HessianMatrix`. -/
theorem claimedHessian_posSemidef {srv : MECServer} {u : UserTask}
    (hsrv : srv.IsPositive) (hu : u.IsPositive) {β fM : ℝ} (hβ : 0 ≤ β) (hf : 0 < fM) :
    (claimedHessian srv u β fM).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [claimedHessian]
  · have hK : 0 < mecWorkload srv u := mecWorkload_pos hsrv hu
    have hdiag : 0 ≤
        2 * srv.cyclesPerSample * u.dataSize * srv.miniBatchRatio * (srv.sgdIters : ℝ) * β /
          (fM ^ 3) := by
      have hnum : 0 ≤
          2 * srv.cyclesPerSample * u.dataSize * srv.miniBatchRatio * (srv.sgdIters : ℝ) * β := by
        simpa [mecWorkload, mul_assoc] using mul_nonneg (mul_nonneg zero_le_two hK.le) hβ
      exact div_nonneg hnum (pow_pos hf 3).le
    have hquad : star v ⬝ᵥ (claimedHessian srv u β fM *ᵥ v) =
        (2 * srv.cyclesPerSample * u.dataSize * srv.miniBatchRatio * (srv.sgdIters : ℝ) * β /
          (fM ^ 3)) * (v 1) ^ 2 := by
      simp [claimedHessian, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    exact mul_nonneg hdiag (sq_nonneg _)

/-- True `2 × 2` Hessian matrix of `(β, fM) ↦ userLatency srv u R β fM` for `fM ≠ 0`,
including the nonzero mixed partial derivative `-C_M D_n ε_M ι_M / (f_n^M)²`. -/
noncomputable def trueHessian (srv : MECServer) (u : UserTask) (β fM : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 0
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then
      -(srv.cyclesPerSample * u.dataSize * srv.miniBatchRatio * (srv.sgdIters : ℝ)) / (fM ^ 2)
    else
      2 * srv.cyclesPerSample * u.dataSize * srv.miniBatchRatio * (srv.sgdIters : ℝ) * β /
        (fM ^ 3)

/-- The true Hessian matrix is symmetric (Hermitian over `ℝ`). -/
theorem trueHessian_isHermitian (srv : MECServer) (u : UserTask) (β fM : ℝ) :
    (trueHessian srv u β fM).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [trueHessian]

private noncomputable def userLatencyFirstDeriv (srv : MECServer) (u : UserTask) (R : ℝ)
    (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (offloadLatency R u - (localLatency u + uploadLatency srv.paramRatio R u) +
      mecWorkload srv u * p.2⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (-(mecWorkload srv u * p.1 * (p.2 ^ 2)⁻¹)) • ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma hasFDerivAt_userLatency {srv : MECServer} {u : UserTask} {R : ℝ}
    {p : ℝ × ℝ} (hp : p.2 ≠ 0) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ userLatency srv u R q.1 q.2)
      (userLatencyFirstDeriv srv u R p) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have hinv : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2⁻¹)
      ((-(p.2 ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simpa [Function.comp_def] using (hasDerivAt_inv hp).comp_hasFDerivAt p h2
  have honeMinus : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 - q.1)
      (-ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    simpa using (hasFDerivAt_const (1 : ℝ) p).fun_sub h1
  have hterm1 : HasFDerivAt
      (fun q : ℝ × ℝ ↦ (1 - q.1) * (localLatency u + uploadLatency srv.paramRatio R u))
      ((localLatency u + uploadLatency srv.paramRatio R u) • (-ContinuousLinearMap.fst ℝ ℝ ℝ))
      p := by
    simpa using honeMinus.mul_const (localLatency u + uploadLatency srv.paramRatio R u)
  have hBplus : HasFDerivAt (fun q : ℝ × ℝ ↦ offloadLatency R u + mecWorkload srv u * q.2⁻¹)
      (mecWorkload srv u • ((-(p.2 ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    simpa using (hasFDerivAt_const (offloadLatency R u) p).fun_add
      (hinv.const_mul (mecWorkload srv u))
  have hterm2 : HasFDerivAt
      (fun q : ℝ × ℝ ↦ q.1 * (offloadLatency R u + mecWorkload srv u * q.2⁻¹))
      (p.1 • (mecWorkload srv u • ((-(p.2 ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
        (offloadLatency R u + mecWorkload srv u * p.2⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    h1.fun_mul hBplus
  have hsum := hterm1.fun_add hterm2
  have hfun : (fun q : ℝ × ℝ ↦ userLatency srv u R q.1 q.2) =
      (fun q : ℝ × ℝ ↦
        (1 - q.1) * (localLatency u + uploadLatency srv.paramRatio R u) +
          q.1 * (offloadLatency R u + mecWorkload srv u * q.2⁻¹)) := by
    ext q
    rw [userLatency_def, mecExecLatency_def, div_eq_mul_inv]
    rfl
  have hderiv :
      ((localLatency u + uploadLatency srv.paramRatio R u) • (-ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (p.1 • (mecWorkload srv u • ((-(p.2 ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
          (offloadLatency R u + mecWorkload srv u * p.2⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ)) =
        userLatencyFirstDeriv srv u R p := by
    apply ContinuousLinearMap.ext
    intro v
    simp [userLatencyFirstDeriv]
    ring
  rw [hfun, ← hderiv]
  exact hsum

private noncomputable def userLatencySecondDeriv (srv : MECServer) (u : UserTask) (β fM : ℝ) :
    ℝ × ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ) :=
  (((-(mecWorkload srv u / fM ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
      (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
    (((-(mecWorkload srv u / fM ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * mecWorkload srv u * β / fM ^ 3) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
      (ContinuousLinearMap.snd ℝ ℝ ℝ))

private lemma hasFDerivAt_userLatencyFirstDeriv {srv : MECServer} {u : UserTask} {R : ℝ}
    {β fM : ℝ} (hf : fM ≠ 0) :
    HasFDerivAt (userLatencyFirstDeriv srv u R) (userLatencySecondDeriv srv u β fM) (β, fM) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (β, fM) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (β, fM) :=
    hasFDerivAt_snd
  have hinv : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2⁻¹)
      ((-(fM ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) (β, fM) := by
    simpa [Function.comp_def] using (hasDerivAt_inv hf).comp_hasFDerivAt (β, fM) h2
  have hc1 : HasFDerivAt
      (fun q : ℝ × ℝ ↦
        offloadLatency R u - (localLatency u + uploadLatency srv.paramRatio R u) +
          mecWorkload srv u * q.2⁻¹)
      ((-(mecWorkload srv u / fM ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (β, fM) := by
    have ht := (hasFDerivAt_const
      (offloadLatency R u - (localLatency u + uploadLatency srv.paramRatio R u)) (β, fM)).fun_add
      (hinv.const_mul (mecWorkload srv u))
    have hder :
        0 + mecWorkload srv u • ((-(fM ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
          (-(mecWorkload srv u / fM ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro v
      simp [div_eq_mul_inv]
      ring
    rw [hder] at ht
    exact ht
  have hinv2 : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.2 ^ 2)⁻¹)
      ((-(2 / fM ^ 3)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (β, fM) := by
    have hmul := hinv.fun_mul hinv
    have hfun : (fun q : ℝ × ℝ ↦ q.2⁻¹ * q.2⁻¹) = (fun q : ℝ × ℝ ↦ (q.2 ^ 2)⁻¹) := by
      ext q
      simp [sq]
    have hder :
        fM⁻¹ • ((-(fM ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
          fM⁻¹ • ((-(fM ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
          (-(2 / fM ^ 3)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro v
      simp
      field_simp [hf]
      ring
    rw [hfun, hder] at hmul
    exact hmul
  have hprod : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 * (q.2 ^ 2)⁻¹)
      (β • ((-(2 / fM ^ 3)) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        (fM ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) (β, fM) :=
    h1.fun_mul hinv2
  have hc2 : HasFDerivAt (fun q : ℝ × ℝ ↦ -(mecWorkload srv u * q.1 * (q.2 ^ 2)⁻¹))
      ((-(mecWorkload srv u / fM ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * mecWorkload srv u * β / fM ^ 3) • ContinuousLinearMap.snd ℝ ℝ ℝ) (β, fM) := by
    have hm := hprod.const_mul (-mecWorkload srv u)
    have hfun : (fun q : ℝ × ℝ ↦ -mecWorkload srv u * (q.1 * (q.2 ^ 2)⁻¹)) =
        (fun q : ℝ × ℝ ↦ -(mecWorkload srv u * q.1 * (q.2 ^ 2)⁻¹)) := by
      ext q
      ring
    have hder :
        (-mecWorkload srv u) •
            (β • ((-(2 / fM ^ 3)) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
              (fM ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) =
          (-(mecWorkload srv u / fM ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (2 * mecWorkload srv u * β / fM ^ 3) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro v
      simp [div_eq_mul_inv]
      field_simp [hf]
      ring
    rw [hfun, hder] at hm
    exact hm
  have hsum := (hc1.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).fun_add
    (hc2.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hfunsum :
      (fun y : ℝ × ℝ ↦
        (offloadLatency R u - (localLatency u + uploadLatency srv.paramRatio R u) +
            mecWorkload srv u * y.2⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-(mecWorkload srv u * y.1 * (y.2 ^ 2)⁻¹)) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
        userLatencyFirstDeriv srv u R := rfl
  rw [hfunsum] at hsum
  simpa [userLatencySecondDeriv] using hsum

/-- The true `2 × 2` Hessian matrix `trueHessian` matches the exact second Fréchet derivative
`iteratedFDeriv ℝ 2` of `(β, fM) ↦ userLatency srv u R β fM` whenever `fM ≠ 0`. -/
theorem trueHessian_eq_secondFDeriv (srv : MECServer) (u : UserTask) (R β : ℝ)
    {fM : ℝ} (hf : fM ≠ 0) (v w : ℝ × ℝ) :
    iteratedFDeriv ℝ 2 (fun p : ℝ × ℝ ↦ userLatency srv u R p.1 p.2) (β, fM)
        (fun k : Fin 2 ↦ if k = 0 then v else w) =
      ![v.1, v.2] ⬝ᵥ (trueHessian srv u β fM *ᵥ ![w.1, w.2]) := by
  have hev : (fderiv ℝ (fun p : ℝ × ℝ ↦ userLatency srv u R p.1 p.2)) =ᶠ[𝓝 (β, fM)]
      userLatencyFirstDeriv srv u R := by
    have hopen : IsOpen {p : ℝ × ℝ | p.2 ≠ 0} := isOpen_ne.preimage continuous_snd
    filter_upwards [hopen.mem_nhds hf] with p hp
    exact (hasFDerivAt_userLatency hp).fderiv
  have hf2 : HasFDerivAt (fderiv ℝ (fun p : ℝ × ℝ ↦ userLatency srv u R p.1 p.2))
      (userLatencySecondDeriv srv u β fM) (β, fM) :=
    (hasFDerivAt_userLatencyFirstDeriv (R := R) hf).congr_of_eventuallyEq hev
  rw [iteratedFDeriv_two_apply, hf2.fderiv]
  simp [userLatencySecondDeriv, trueHessian, mecWorkload, dotProduct, Matrix.mulVec,
    Fin.sum_univ_two]
  ring

/-- The determinant of `trueHessian` is strictly negative (`-(K_n / fM²)² < 0`) whenever server
and task parameters are positive and `fM ≠ 0`. -/
theorem trueHessian_det {srv : MECServer} {u : UserTask}
    (hsrv : srv.IsPositive) (hu : u.IsPositive) (β : ℝ) {fM : ℝ} (hf : fM ≠ 0) :
    Matrix.det (trueHessian srv u β fM) = -(mecWorkload srv u / fM ^ 2) ^ 2 ∧
      Matrix.det (trueHessian srv u β fM) < 0 := by
  have hK : 0 < mecWorkload srv u := mecWorkload_pos hsrv hu
  have hdiv : 0 < mecWorkload srv u / fM ^ 2 := div_pos hK (sq_pos_of_ne_zero hf)
  have hdet : Matrix.det (trueHessian srv u β fM) = -(mecWorkload srv u / fM ^ 2) ^ 2 := by
    rw [Matrix.det_fin_two]
    simp [trueHessian, mecWorkload]
    ring
  refine ⟨hdet, ?_⟩
  rw [hdet]
  linarith [sq_pos_of_pos hdiv]

/-- Every user's true Hessian fails positive semidefiniteness for all positive system parameters,
arbitrary `β : ℝ`, and arbitrary `fM ≠ 0`. -/
theorem trueHessian_not_posSemidef {srv : MECServer} {u : UserTask}
    (hsrv : srv.IsPositive) (hu : u.IsPositive) (β : ℝ) {fM : ℝ} (hf : fM ≠ 0) :
    ¬ (trueHessian srv u β fM).PosSemidef := by
  intro hpsd
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd
  set a : ℝ := mecWorkload srv u / fM ^ 2
  set b : ℝ := 2 * mecWorkload srv u * β / fM ^ 3
  have ha : 0 < a := div_pos (mecWorkload_pos hsrv hu) (sq_pos_of_ne_zero hf)
  let v : Fin 2 → ℝ := ![(b + 1) / (2 * a), 1]
  have hnonneg := hpsd.2 v
  have hquad0 : star v ⬝ᵥ (trueHessian srv u β fM *ᵥ v) =
      -2 * (mecWorkload srv u / fM ^ 2) * v 0 +
        (2 * mecWorkload srv u * β / fM ^ 3) := by
    simp only [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_trivial, trueHessian, Matrix.of_apply, mecWorkload,
      div_eq_mul_inv]
    norm_num
    ring
  have hquad : star v ⬝ᵥ (trueHessian srv u β fM *ᵥ v) = -1 := by
    rw [hquad0]
    change -2 * a * ((b + 1) / (2 * a)) + b = -1
    field_simp [ha.ne']
    ring
  linarith

/-- The true Hessian strictly differs from `equ:HessianMatrix` (`claimedHessian`) in its nonzero
mixed partial entry `(0, 1)`. -/
theorem trueHessian_ne_claimedHessian {srv : MECServer} {u : UserTask}
    (hsrv : srv.IsPositive) (hu : u.IsPositive) (β : ℝ) {fM : ℝ} (hf : fM ≠ 0) :
    trueHessian srv u β fM 0 1 < 0 ∧
      trueHessian srv u β fM 0 1 ≠ claimedHessian srv u β fM 0 1 := by
  have hK : 0 < mecWorkload srv u := mecWorkload_pos hsrv hu
  have hlt : -(mecWorkload srv u) / fM ^ 2 < 0 := by
    rw [neg_div]
    exact neg_neg_of_pos (div_pos hK (sq_pos_of_ne_zero hf))
  have hval : trueHessian srv u β fM 0 1 = -(mecWorkload srv u) / fM ^ 2 := by
    simp [trueHessian, mecWorkload]
  have hclaim : claimedHessian srv u β fM 0 1 = 0 := by
    simp [claimedHessian]
  rw [hval, hclaim]
  exact ⟨hlt, hlt.ne⟩

/-! ### Blockwise Convexity (What Holds in `P2-1`) -/

/-- For any fixed CPU frequency vector `fM`, the `P2-1` objective `T` is affine in `β`, hence
convex on the relaxed offloading box `C2'`. -/
theorem convexOn_objectiveP2_1_beta_fixed_freq {N M : ℕ} (lam : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask) (sigmaSq : ℝ)
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) (fM : Fin N → ℝ) :
    ConvexOn ℝ {β : Fin N → ℝ | InUnitOffload β}
      (fun β ↦ objectiveP2_1 lam L ch srv u sigmaSq d (β, fM)) := by
  refine (convexOn_iff_forall_pos).mpr ⟨convex_inUnitOffload N, ?_⟩
  intro x _ y _ a b _ _ hab
  simp only [objectiveP2_1_def, totalLatency_def, userLatency_def, smul_eq_mul,
    Pi.add_apply, Pi.smul_apply]
  have hline : ∀ n : Fin N,
      (1 - (a * x n + b * y n)) *
          (localLatency (u n) +
            uploadLatency srv.paramRatio (userRate lam L ch u sigmaSq d n) (u n)) +
        (a * x n + b * y n) *
          (offloadLatency (userRate lam L ch u sigmaSq d n) (u n) +
            mecExecLatency srv (u n) (fM n)) =
      a * ((1 - x n) *
            (localLatency (u n) +
              uploadLatency srv.paramRatio (userRate lam L ch u sigmaSq d n) (u n)) +
          x n *
            (offloadLatency (userRate lam L ch u sigmaSq d n) (u n) +
              mecExecLatency srv (u n) (fM n))) +
        b * ((1 - y n) *
            (localLatency (u n) +
              uploadLatency srv.paramRatio (userRate lam L ch u sigmaSq d n) (u n)) +
          y n *
            (offloadLatency (userRate lam L ch u sigmaSq d n) (u n) +
              mecExecLatency srv (u n) (fM n))) := by
    intro n
    linear_combination
      -(localLatency (u n) +
        uploadLatency srv.paramRatio (userRate lam L ch u sigmaSq d n) (u n)) * hab
  have heq :
      ∑ n : Fin N,
          ((1 - (a * x n + b * y n)) *
              (localLatency (u n) +
                uploadLatency srv.paramRatio (userRate lam L ch u sigmaSq d n) (u n)) +
            (a * x n + b * y n) *
              (offloadLatency (userRate lam L ch u sigmaSq d n) (u n) +
                mecExecLatency srv (u n) (fM n))) =
        a * ∑ n : Fin N,
            ((1 - x n) *
                (localLatency (u n) +
                  uploadLatency srv.paramRatio (userRate lam L ch u sigmaSq d n) (u n)) +
              x n *
                (offloadLatency (userRate lam L ch u sigmaSq d n) (u n) +
                  mecExecLatency srv (u n) (fM n))) +
          b * ∑ n : Fin N,
            ((1 - y n) *
                (localLatency (u n) +
                  uploadLatency srv.paramRatio (userRate lam L ch u sigmaSq d n) (u n)) +
              y n *
                (offloadLatency (userRate lam L ch u sigmaSq d n) (u n) +
                  mecExecLatency srv (u n) (fM n))) := by
    simp_rw [hline]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact le_of_eq heq

/-- For any fixed nonnegative offloading vector `β`, the `P2-1` objective `T` is convex in `fM`
on the positive CPU budget simplex `C3`. -/
theorem convexOn_objectiveP2_1_freq_fixed_beta {N M : ℕ} (lam : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask) (sigmaSq : ℝ)
    (hsrv : srv.IsPositive) (hu : ∀ n, (u n).IsPositive)
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) {β : Fin N → ℝ} (hβ : ∀ n, 0 ≤ β n) :
    ConvexOn ℝ {fM : Fin N → ℝ | WithinCpuBudget srv.maxCpuFreq fM}
      (fun fM ↦ objectiveP2_1 lam L ch srv u sigmaSq d (β, fM)) := by
  refine (convexOn_iff_forall_pos).mpr ⟨convex_withinCpuBudget N srv.maxCpuFreq, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, withinCpuBudget_iff] at hx hy
  rcases hx with ⟨hxPos, -⟩
  rcases hy with ⟨hyPos, -⟩
  have hinv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t⁻¹) := by
    simpa [_root_.zpow_neg_one] using (convexOn_zpow (-1 : ℤ) : ConvexOn ℝ (Set.Ioi (0 : ℝ)) _)
  have hinv_le : ∀ n : Fin N, (a * x n + b * y n)⁻¹ ≤ a * (x n)⁻¹ + b * (y n)⁻¹ := by
    intro n
    have hle := (convexOn_iff_forall_pos.mp hinv).2 (hxPos n) (hyPos n) ha hb hab
    simpa [smul_eq_mul] using hle
  simp only [objectiveP2_1_def, totalLatency_def, userLatency_def, smul_eq_mul,
    Pi.add_apply, Pi.smul_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hK : 0 ≤ mecWorkload srv (u n) * β n :=
    mul_nonneg (mecWorkload_pos hsrv (hu n)).le (hβ n)
  have hterm : mecWorkload srv (u n) * β n * (a * x n + b * y n)⁻¹ ≤
      mecWorkload srv (u n) * β n * (a * (x n)⁻¹ + b * (y n)⁻¹) :=
    mul_le_mul_of_nonneg_left (hinv_le n) hK
  have hdecomp : ∀ f : ℝ,
      (1 - β n) *
          (localLatency (u n) +
            uploadLatency srv.paramRatio (userRate lam L ch u sigmaSq d n) (u n)) +
        β n * (offloadLatency (userRate lam L ch u sigmaSq d n) (u n) +
          mecExecLatency srv (u n) f) =
      ((1 - β n) *
          (localLatency (u n) +
            uploadLatency srv.paramRatio (userRate lam L ch u sigmaSq d n) (u n)) +
        β n * offloadLatency (userRate lam L ch u sigmaSq d n) (u n)) +
        mecWorkload srv (u n) * β n * f⁻¹ := by
    intro f
    rw [mecExecLatency_def, div_eq_mul_inv]
    simp only [mecWorkload]
    ring
  rw [hdecomp, hdecomp, hdecomp]
  have hconst :
      a * ((1 - β n) *
          (localLatency (u n) +
            uploadLatency srv.paramRatio (userRate lam L ch u sigmaSq d n) (u n)) +
        β n * offloadLatency (userRate lam L ch u sigmaSq d n) (u n)) +
      b * ((1 - β n) *
          (localLatency (u n) +
            uploadLatency srv.paramRatio (userRate lam L ch u sigmaSq d n) (u n)) +
        β n * offloadLatency (userRate lam L ch u sigmaSq d n) (u n)) =
      (1 - β n) *
          (localLatency (u n) +
            uploadLatency srv.paramRatio (userRate lam L ch u sigmaSq d n) (u n)) +
        β n * offloadLatency (userRate lam L ch u sigmaSq d n) (u n) := by
    linear_combination
      ((1 - β n) *
        (localLatency (u n) +
          uploadLatency srv.paramRatio (userRate lam L ch u sigmaSq d n) (u n)) +
        β n * offloadLatency (userRate lam L ch u sigmaSq d n) (u n)) * hab
  linarith

/-! ### General Non-Convexity of `P2-1` Objective and Feasible Set -/

/-- Exact midpoint excess identity for `userLatency`:
`T_n((β₁+β₂)/2, (f₁+f₂)/2) - (T_n(β₁, f₁) + T_n(β₂, f₂))/2 =
  K_n (f₂ - f₁)(β₂ f₁ - β₁ f₂) / (2 f₁ f₂ (f₁ + f₂))`. -/
theorem userLatency_midpoint_sub (srv : MECServer) (u : UserTask) (R β₁ β₂ : ℝ)
    {f₁ f₂ : ℝ} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hf12 : f₁ + f₂ ≠ 0) :
    userLatency srv u R ((β₁ + β₂) / 2) ((f₁ + f₂) / 2) -
        (userLatency srv u R β₁ f₁ + userLatency srv u R β₂ f₂) / 2 =
      mecWorkload srv u * ((f₂ - f₁) * (β₂ * f₁ - β₁ * f₂)) /
        (2 * f₁ * f₂ * (f₁ + f₂)) := by
  rw [userLatency_def, userLatency_def, userLatency_def,
    mecExecLatency_def, mecExecLatency_def, mecExecLatency_def]
  field_simp [hf₁, hf₂, hf12]
  simp only [mecWorkload]
  ring

private lemma objectiveP2_1_midpoint_excess {N M : ℕ} (lam : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask) (sigmaSq : ℝ)
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) (n₀ : Fin N)
    {y₁ y₂ : (Fin N → ℝ) × (Fin N → ℝ)} (hf₁Pos : 0 < y₁.2 n₀)
    (hb₁ : y₁.1 n₀ = 1 / 4) (hb₂ : y₂.1 n₀ = 3 / 4) (hf₂ : y₂.2 n₀ = 2 * y₁.2 n₀)
    (hrest₁ : ∀ n, n ≠ n₀ → y₁.1 n = y₂.1 n) (hrest₂ : ∀ n, n ≠ n₀ → y₁.2 n = y₂.2 n) :
    objectiveP2_1 lam L ch srv u sigmaSq d ((1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂) -
        ((1 / 2 : ℝ) * objectiveP2_1 lam L ch srv u sigmaSq d y₁ +
          (1 / 2 : ℝ) * objectiveP2_1 lam L ch srv u sigmaSq d y₂) =
      mecWorkload srv (u n₀) / (48 * y₁.2 n₀) := by
  simp only [objectiveP2_1_def, totalLatency_def, smul_eq_mul, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply]
  have hsplit : ∀ n : Fin N,
      userLatency srv (u n) (userRate lam L ch u sigmaSq d n)
          ((1 / 2) * y₁.1 n + (1 / 2) * y₂.1 n) ((1 / 2) * y₁.2 n + (1 / 2) * y₂.2 n) -
        ((1 / 2) * userLatency srv (u n) (userRate lam L ch u sigmaSq d n) (y₁.1 n) (y₁.2 n) +
          (1 / 2) * userLatency srv (u n) (userRate lam L ch u sigmaSq d n) (y₂.1 n) (y₂.2 n)) =
      if n = n₀ then mecWorkload srv (u n₀) / (48 * y₁.2 n₀) else 0 := by
    intro n
    by_cases hn : n = n₀
    · have hstep := userLatency_midpoint_sub srv (u n₀) (userRate lam L ch u sigmaSq d n₀)
        (1 / 4) (3 / 4) hf₁Pos.ne' (mul_ne_zero two_ne_zero hf₁Pos.ne') (by linarith)
      rw [ite_eq_left hn, hn, hb₁, hb₂, hf₂]
      have h1 : (1 / 2 : ℝ) * (1 / 4) + (1 / 2) * (3 / 4) = ((1 / 4 : ℝ) + 3 / 4) / 2 := by ring
      have h2 : (1 / 2 : ℝ) * y₁.2 n₀ + (1 / 2) * (2 * y₁.2 n₀) =
          (y₁.2 n₀ + 2 * y₁.2 n₀) / 2 := by ring
      rw [h1, h2]
      have h3 :
          (1 / 2 : ℝ) * userLatency srv (u n₀) (userRate lam L ch u sigmaSq d n₀)
              (1 / 4) (y₁.2 n₀) +
            (1 / 2 : ℝ) * userLatency srv (u n₀) (userRate lam L ch u sigmaSq d n₀)
              (3 / 4) (2 * y₁.2 n₀) =
          (userLatency srv (u n₀) (userRate lam L ch u sigmaSq d n₀) (1 / 4) (y₁.2 n₀) +
            userLatency srv (u n₀) (userRate lam L ch u sigmaSq d n₀)
              (3 / 4) (2 * y₁.2 n₀)) / 2 := by
        ring
      rw [h3, hstep]
      field_simp [hf₁Pos.ne']
      ring
    · rw [ite_eq_right hn, ← hrest₁ n hn, ← hrest₂ n hn]
      have h1 : (1 / 2 : ℝ) * y₁.1 n + (1 / 2) * y₁.1 n = y₁.1 n := by ring
      have h2 : (1 / 2 : ℝ) * y₁.2 n + (1 / 2) * y₁.2 n = y₁.2 n := by ring
      rw [h1, h2]
      ring
  calc ∑ n : Fin N, userLatency srv (u n) (userRate lam L ch u sigmaSq d n)
          ((1 / 2) * y₁.1 n + (1 / 2) * y₂.1 n) ((1 / 2) * y₁.2 n + (1 / 2) * y₂.2 n) -
        ((1 / 2) * ∑ n : Fin N, userLatency srv (u n) (userRate lam L ch u sigmaSq d n)
          (y₁.1 n) (y₁.2 n) +
          (1 / 2) * ∑ n : Fin N, userLatency srv (u n) (userRate lam L ch u sigmaSq d n)
          (y₂.1 n) (y₂.2 n))
    _ = ∑ n : Fin N, (userLatency srv (u n) (userRate lam L ch u sigmaSq d n)
          ((1 / 2) * y₁.1 n + (1 / 2) * y₂.1 n) ((1 / 2) * y₁.2 n + (1 / 2) * y₂.2 n) -
        ((1 / 2) * userLatency srv (u n) (userRate lam L ch u sigmaSq d n) (y₁.1 n) (y₁.2 n) +
          (1 / 2) * userLatency srv (u n) (userRate lam L ch u sigmaSq d n)
          (y₂.1 n) (y₂.2 n))) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    _ = ∑ n : Fin N, (if n = n₀ then mecWorkload srv (u n₀) / (48 * y₁.2 n₀) else 0) := by
      simp_rw [hsplit]
    _ = mecWorkload srv (u n₀) / (48 * y₁.2 n₀) := by simp

/-- Universal non-convexity on `C2' × C3`: for every positive parameter configuration with `N ≥ 1`,
`objectiveP2_1` fails `ConvexOn` on the relaxed offloading and CPU budget set `{y | C2'(y.1) ∧
C3(y.2)}`. -/
theorem objectiveP2_1_not_convexOn_unconstrained {N M : ℕ} (hN : 1 ≤ N) (lam : ℝ)
    (L : Fin N → ℕ) (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask)
    (sigmaSq : ℝ) (hsrv : srv.IsPositive) (hu : ∀ n, (u n).IsPositive)
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) :
    ¬ ConvexOn ℝ {y : (Fin N → ℝ) × (Fin N → ℝ) |
        InUnitOffload y.1 ∧ WithinCpuBudget srv.maxCpuFreq y.2}
      (objectiveP2_1 lam L ch srv u sigmaSq d) := by
  intro hconv
  have hsrv' := (MECServer.isPositive_iff srv).mp hsrv
  rcases hsrv' with ⟨-, -, -, -, hfMax, -⟩
  let n0 : Fin N := ⟨0, hN⟩
  let f0 : ℝ := srv.maxCpuFreq / (4 * (N : ℝ))
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hf0 : 0 < f0 := div_pos hfMax (mul_pos (by norm_num) hNR)
  let β₁ : Fin N → ℝ := fun n ↦ if n = n0 then 1 / 4 else 0
  let β₂ : Fin N → ℝ := fun n ↦ if n = n0 then 3 / 4 else 0
  let f₁ : Fin N → ℝ := fun _ ↦ f0
  let f₂ : Fin N → ℝ := fun n ↦ if n = n0 then 2 * f0 else f0
  have hy₁ : (β₁, f₁) ∈ {y : (Fin N → ℝ) × (Fin N → ℝ) |
      InUnitOffload y.1 ∧ WithinCpuBudget srv.maxCpuFreq y.2} := by
    simp only [Set.mem_ofPred_eq, inUnitOffload_iff, withinCpuBudget_iff]
    refine ⟨fun n ↦ ?_, ⟨fun n ↦ hf0, ?_⟩⟩
    · by_cases h : n = n0 <;> simp [β₁, h]; norm_num
    · calc ∑ n : Fin N, f₁ n
        _ = (N : ℝ) * f0 := by simp [f₁]
        _ = srv.maxCpuFreq / 4 := by
          dsimp [f0]
          field_simp [hNR.ne']
        _ ≤ srv.maxCpuFreq := by linarith
  have hy₂ : (β₂, f₂) ∈ {y : (Fin N → ℝ) × (Fin N → ℝ) |
      InUnitOffload y.1 ∧ WithinCpuBudget srv.maxCpuFreq y.2} := by
    simp only [Set.mem_ofPred_eq, inUnitOffload_iff, withinCpuBudget_iff]
    refine ⟨fun n ↦ ?_, ⟨fun n ↦ ?_, ?_⟩⟩
    · by_cases h : n = n0 <;> simp [β₂, h]; norm_num
    · by_cases h : n = n0 <;> simp [f₂, h, hf0, mul_pos zero_lt_two hf0]
    · have hsum : ∑ n : Fin N, f₂ n = (N : ℝ) * f0 + f0 := by
        have hadd : ∀ n : Fin N, f₂ n = f0 + if n = n0 then f0 else 0 := by
          intro n
          by_cases h : n = n0 <;> simp [f₂, h]; ring
        simp_rw [hadd]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ n0)]
      rw [hsum]
      have hN1 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
        linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
      calc (N : ℝ) * f0 + f0 = ((N : ℝ) + 1) * f0 := by ring
        _ ≤ (2 * (N : ℝ)) * f0 := mul_le_mul_of_nonneg_right hN1 hf0.le
        _ = srv.maxCpuFreq / 2 := by
          dsimp [f0]
          field_simp [hNR.ne']
          ring
        _ ≤ srv.maxCpuFreq := by linarith
  have hmid := (convexOn_iff_forall_pos.mp hconv).2 hy₁ hy₂ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hcalc := objectiveP2_1_midpoint_excess lam L ch srv u sigmaSq d n0
    (y₁ := (β₁, f₁)) (y₂ := (β₂, f₂)) hf0
    (by simp [β₁]) (by simp [β₂]) (by simp [f₁, f₂])
    (fun n hn ↦ by simp [β₁, β₂, hn]) (fun n hn ↦ by simp [f₁, f₂, hn])
  have hpos : 0 < mecWorkload srv (u n0) / (48 * f0) :=
    div_pos (mecWorkload_pos hsrv (hu n0)) (mul_pos (by norm_num) hf0)
  simp only [smul_eq_mul] at hmid
  linarith

/-- If any two feasible points of `P2-1` differ at one user `n₀` by `(β₁ n₀ = 1/4, β₂ n₀ = 3/4,
f₂ n₀ = 2 f₁ n₀)` while agreeing elsewhere, `objectiveP2_1` is not convex on `feasibleSetP2_1`
(regardless of whether the midpoint remains feasible). -/
theorem objectiveP2_1_not_convexOn_of_two_feasible {N M : ℕ} (lam : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask) (sigmaSq : ℝ)
    (hsrv : srv.IsPositive) (hu : ∀ n, (u n).IsPositive)
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) (n₀ : Fin N)
    {y₁ y₂ : (Fin N → ℝ) × (Fin N → ℝ)}
    (hy₁ : y₁ ∈ feasibleSetP2_1 lam L ch srv u sigmaSq d)
    (hy₂ : y₂ ∈ feasibleSetP2_1 lam L ch srv u sigmaSq d)
    (hb₁ : y₁.1 n₀ = 1 / 4) (hb₂ : y₂.1 n₀ = 3 / 4) (hf₂ : y₂.2 n₀ = 2 * y₁.2 n₀)
    (hrest₁ : ∀ n, n ≠ n₀ → y₁.1 n = y₂.1 n) (hrest₂ : ∀ n, n ≠ n₀ → y₁.2 n = y₂.2 n) :
    ¬ ConvexOn ℝ (feasibleSetP2_1 lam L ch srv u sigmaSq d)
      (objectiveP2_1 lam L ch srv u sigmaSq d) := by
  intro hconv
  have hy₁' := mem_feasibleSetP2_1.mp hy₁
  rw [withinCpuBudget_iff] at hy₁'
  have hf₁Pos : 0 < y₁.2 n₀ := hy₁'.2.1.1 n₀
  have hmid := (convexOn_iff_forall_pos.mp hconv).2 hy₁ hy₂ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hcalc := objectiveP2_1_midpoint_excess lam L ch srv u sigmaSq d n₀ hf₁Pos
    hb₁ hb₂ hf₂ hrest₁ hrest₂
  have hpos : 0 < mecWorkload srv (u n₀) / (48 * y₁.2 n₀) :=
    div_pos (mecWorkload_pos hsrv (hu n₀)) (mul_pos (by norm_num) hf₁Pos)
  simp only [smul_eq_mul] at hmid
  linarith

/-- Whenever two `P2-1` feasible points have midpoint violating latency bound `C5`, the `P2-1`
feasible set is non-convex. -/
theorem feasibleSetP2_1_not_convex_of_mid_violates {N M : ℕ} (lam : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask) (sigmaSq : ℝ)
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) (n₀ : Fin N)
    {y₁ y₂ : (Fin N → ℝ) × (Fin N → ℝ)}
    (hy₁ : y₁ ∈ feasibleSetP2_1 lam L ch srv u sigmaSq d)
    (hy₂ : y₂ ∈ feasibleSetP2_1 lam L ch srv u sigmaSq d)
    (hviol : (u n₀).maxLatency < userLatency srv (u n₀) (userRate lam L ch u sigmaSq d n₀)
      ((1 / 2 : ℝ) * y₁.1 n₀ + (1 / 2 : ℝ) * y₂.1 n₀)
      ((1 / 2 : ℝ) * y₁.2 n₀ + (1 / 2 : ℝ) * y₂.2 n₀)) :
    ¬ Convex ℝ (feasibleSetP2_1 lam L ch srv u sigmaSq d) := by
  intro hconv
  have hmem := hconv hy₁ hy₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmem' := mem_feasibleSetP2_1.mp hmem
  rw [withinLatencyBound_iff] at hmem'
  have hC5 := hmem'.2.2 n₀
  simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    Pi.add_apply, Pi.smul_apply] at hC5
  linarith

end Papers.arxiv_2403_11806
