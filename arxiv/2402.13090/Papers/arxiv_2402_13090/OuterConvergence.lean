module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Schmitz, Manuel Schaller, Matthias
   Voigt, Karl Worthmann, "Fast and memory-efficient optimization for large-scale data-driven
   predictive control", arXiv:2402.13090 (v1), https://arxiv.org/abs/2402.13090. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13090.KKTResidual

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Global KKT and Trajectory Convergence of Augmented Lagrangian BFGS

This module formalizes global dual Lyapunov decrease, quantitative constraint decay, primal/dual
Karush–Kuhn–Tucker (KKT) convergence, unique DeePC optimal trajectory convergence, and the
end-to-end shift-register benchmark from Section 4 (`\label{alg:al}`, `main.tex`, lines 301–330)
and Section 5 (`main.tex`, lines 376–393) of Philipp Schmitz, Manuel Schaller, Matthias Voigt, and
Karl Worthmann, *"Fast and memory-efficient optimization for large-scale data-driven predictive
control"* (`arXiv:2402.13090v1`):

1. **Exact finite-rank BFGS outer loop and dual Lyapunov analysis**: `augLagBFGSStep` and
   `augLagBFGSSeq`, establishing the exact dual Lyapunov identity (`augLagBFGSSeq_lyapunov_eq`) and
   quantitative `O(1 / k)` primal feasibility decay (`norm_constraint_augLagBFGSSeq_le`).
2. **Global KKT, multiplier, and DeePC trajectory convergence**: primal constraint convergence
   (`tendsto_mulVec_P_augLagBFGSSeq`), Hessian-image convergence (`tendsto_mulVec_S_augLagBFGSSeq`),
   Lagrange multiplier convergence (`tendsto_lam_augLagBFGSSeq`), KKT residual convergence
   (`tendsto_docpKKTResidual_augLagBFGSSeq`), and convergence of the data-generated trajectories
   `(H_L(x̃) z_k, H_L(ũ) z_k)` to the unique optimal trajectory of the model-based OCP
   (`deePC_augLagBFGSSeq_converges`).
3. **End-to-end rank-deficient DeePC benchmark**: `deePC_shiftData_endToEnd_benchmark` on the
   controllable `2`-state shift-register system (`n = 2, m = 1, L = 2, N = 7, rank(S) = 4 < 6`).

## Main declarations

- `Papers.«arxiv-2402.13090».augLagBFGSStep`, `Papers.«arxiv-2402.13090».augLagBFGSSeq`,
  `Papers.«arxiv-2402.13090».augLagBFGSSeq_mu`,
  `Papers.«arxiv-2402.13090».augLagBFGSSeq_lyapunov_eq`,
  `Papers.«arxiv-2402.13090».norm_constraint_augLagBFGSSeq_le`.
- `Papers.«arxiv-2402.13090».tendsto_mulVec_P_augLagBFGSSeq`,
  `Papers.«arxiv-2402.13090».tendsto_mulVec_S_augLagBFGSSeq`,
  `Papers.«arxiv-2402.13090».tendsto_lam_augLagBFGSSeq`,
  `Papers.«arxiv-2402.13090».tendsto_docpKKTResidual_augLagBFGSSeq`,
  `Papers.«arxiv-2402.13090».deePC_augLagBFGSSeq_converges`.
- `Papers.«arxiv-2402.13090».deePC_shiftData_endToEnd_benchmark`.

## Source correspondence

In `main.tex` (`arXiv:2402.13090v1`):
- Algorithm 1 (`\label{alg:al}`, `main.tex:313–330`) & Section 5 (`main.tex:376–383`):
  `augLagBFGSStep`, `augLagBFGSSeq`, `augLagBFGSSeq_lyapunov_eq`,
  `norm_constraint_augLagBFGSSeq_le`, `tendsto_mulVec_P_augLagBFGSSeq`,
  `tendsto_mulVec_S_augLagBFGSSeq`, `tendsto_lam_augLagBFGSSeq`,
  `tendsto_docpKKTResidual_augLagBFGSSeq`, `deePC_augLagBFGSSeq_converges`,
  `deePC_shiftData_endToEnd_benchmark`.
-/

@[expose] public section

namespace Papers.arxiv_2402_13090

open Filter Matrix Set Topology
open scoped InnerProductSpace

/-! ### 1. Exact BFGS outer loop, Lyapunov decrease, and global convergence -/

section OuterLoopAndConvergence

/-- One outer iteration of the exact finite-rank BFGS-coupled augmented Lagrangian method:
minimizes `z ↦ augLagrangian S P xInit z st.lam st.mu` via `bfgsQuadSeq` initialized at
`bfgsQuadInit st.z` for `(augLagHessian S P st.mu).rank` steps, then updates `(z, lam, mu)` via
`augLagOuterUpdate`. -/
noncomputable def augLagBFGSStep {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ) (muDelta : ℝ)
    (st : AugLagIterate n q) : AugLagIterate n q :=
  let H_AL := augLagHessian S P st.mu
  let b_AL := augLagLinearVec P xInit st.lam st.mu
  let zNext := (bfgsQuadSeq H_AL b_AL (bfgsQuadInit st.z) H_AL.rank).z
  augLagOuterUpdate P xInit muDelta st zNext

/-- Definitional unfolding of `augLagBFGSStep`. -/
theorem augLagBFGSStep_def {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ) (muDelta : ℝ)
    (st : AugLagIterate n q) :
    augLagBFGSStep S P xInit muDelta st =
      augLagOuterUpdate P xInit muDelta st
        (bfgsQuadSeq (augLagHessian S P st.mu) (augLagLinearVec P xInit st.lam st.mu)
          (bfgsQuadInit st.z) (augLagHessian S P st.mu).rank).z := rfl

/-- Full outer-loop sequence `k ↦ st_k` generated by iterating `augLagBFGSStep` from initial
iterate `st₀`. -/
noncomputable def augLagBFGSSeq {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ) (muDelta : ℝ)
    (st₀ : AugLagIterate n q) : ℕ → AugLagIterate n q
  | 0 => st₀
  | k + 1 => augLagBFGSStep S P xInit muDelta (augLagBFGSSeq S P xInit muDelta st₀ k)

@[simp, grind =]
theorem augLagBFGSSeq_zero {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ) (muDelta : ℝ)
    (st₀ : AugLagIterate n q) :
    augLagBFGSSeq S P xInit muDelta st₀ 0 = st₀ := rfl

/-- One-step recurrence of `augLagBFGSSeq`. -/
theorem augLagBFGSSeq_succ {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ) (muDelta : ℝ)
    (st₀ : AugLagIterate n q) (k : ℕ) :
    augLagBFGSSeq S P xInit muDelta st₀ (k + 1) =
      augLagBFGSStep S P xInit muDelta (augLagBFGSSeq S P xInit muDelta st₀ k) := rfl

/-- Closed-form penalty schedule `μ_k = μ_0 + k * μ_Δ` of `augLagBFGSSeq`. -/
@[simp, grind =]
theorem augLagBFGSSeq_mu {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ) (muDelta : ℝ)
    (st₀ : AugLagIterate n q) (k : ℕ) :
    (augLagBFGSSeq S P xInit muDelta st₀ k).mu = st₀.mu + (k : ℝ) * muDelta := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [augLagBFGSSeq_succ, augLagBFGSStep_def, augLagOuterUpdate_mu, ih]
    push_cast
    ring

private lemma norm_sq_toLp_eq_dotProduct {d : ℕ} (v : Fin d → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

private lemma stationarity_augLagBFGSSeq_succ {n q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ}
    {P : Matrix (Fin n) (Fin q) ℝ} {xInit : Fin n → ℝ} {muDelta : ℝ}
    {st₀ : AugLagIterate n q}
    (hS : S.PosSemidef) (hker : LinearMap.ker S.mulVecLin ≤ LinearMap.ker P.mulVecLin)
    (hmu₀ : 0 < st₀.mu) (hmuD : 0 < muDelta) (k : ℕ) :
    S *ᵥ (augLagBFGSSeq S P xInit muDelta st₀ (k + 1)).z =
      Pᵀ *ᵥ (augLagBFGSSeq S P xInit muDelta st₀ (k + 1)).lam := by
  set stk := augLagBFGSSeq S P xInit muDelta st₀ k
  have hmuk : 0 ≤ stk.mu := by
    change 0 ≤ (augLagBFGSSeq S P xInit muDelta st₀ k).mu
    rw [augLagBFGSSeq_mu]
    positivity
  have hH_psd := posSemidef_augLagHessian hS P hmuk
  have hb_mem := augLagLinearVec_mem_range_augLagHessian hS hker hmuk xInit stk.lam
  have hg0 : quadGrad (augLagHessian S P stk.mu) (augLagLinearVec P xInit stk.lam stk.mu)
      (bfgsQuadSeq (augLagHessian S P stk.mu) (augLagLinearVec P xInit stk.lam stk.mu)
        (bfgsQuadInit stk.z) (augLagHessian S P stk.mu).rank).z = 0 :=
    quadGrad_bfgsQuadSeq_rank_eq_zero hH_psd hb_mem (posDef_bfgsQuadInit_H stk.z)
  have hstat : S *ᵥ (augLagBFGSSeq S P xInit muDelta st₀ (k + 1)).z -
      Pᵀ *ᵥ (augLagBFGSSeq S P xInit muDelta st₀ (k + 1)).lam = 0 := by
    rw [augLagBFGSSeq_succ, augLagBFGSStep_def, augLagOuterUpdate_z,
      sub_transpose_mulVec_augLagOuterUpdate_lam, augLagrangianGrad_eq_quadGrad]
    exact hg0
  exact sub_eq_zero.mp hstat

/-- **Exact dual Lyapunov identity** for `augLagBFGSSeq`: for any DOCP solution `zStar` and KKT
multiplier `lamStar` (`docpKKTResidual S P xInit zStar lamStar = 0`),
`‖λ_{k+1} - λ*‖₂² + ‖λ_{k+1} - λ_k‖₂² + 2 μ_k (z_{k+1} - z*)ᵀ S (z_{k+1} - z*) = ‖λ_k - λ*‖₂²`. -/
theorem augLagBFGSSeq_lyapunov_eq {n q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ}
    {P : Matrix (Fin n) (Fin q) ℝ} {xInit : Fin n → ℝ} {muDelta : ℝ}
    {st₀ : AugLagIterate n q} {zStar : Fin q → ℝ} {lamStar : Fin n → ℝ}
    (hS : S.PosSemidef) (hker : LinearMap.ker S.mulVecLin ≤ LinearMap.ker P.mulVecLin)
    (hKKT : docpKKTResidual S P xInit zStar lamStar = 0)
    (hmu₀ : 0 < st₀.mu) (hmuD : 0 < muDelta) (k : ℕ) :
    let st := augLagBFGSSeq S P xInit muDelta st₀
    ‖WithLp.toLp 2 ((st (k + 1)).lam - lamStar)‖ ^ 2 +
        ‖WithLp.toLp 2 ((st (k + 1)).lam - (st k).lam)‖ ^ 2 +
        2 * (st k).mu *
          (((st (k + 1)).z - zStar) ⬝ᵥ (S *ᵥ ((st (k + 1)).z - zStar))) =
      ‖WithLp.toLp 2 ((st k).lam - lamStar)‖ ^ 2 := by
  intro st
  obtain ⟨hstatStar, hfeasStar⟩ := docpKKTResidual_eq_zero_iff.mp hKKT
  have hSzStar : S *ᵥ zStar = Pᵀ *ᵥ lamStar := sub_eq_zero.mp hstatStar
  have hPzStar : P *ᵥ zStar = xInit := sub_eq_zero.mp hfeasStar
  have hSzNext : S *ᵥ (st (k + 1)).z = Pᵀ *ᵥ (st (k + 1)).lam :=
    stationarity_augLagBFGSSeq_succ hS hker hmu₀ hmuD k
  have hlam_diff : (st (k + 1)).lam - (st k).lam =
      -(st k).mu • (P *ᵥ ((st (k + 1)).z - zStar)) := by
    have hlam_upd : (st (k + 1)).lam =
        (st k).lam - (st k).mu • (P *ᵥ (st (k + 1)).z - xInit) := by
      dsimp only [st]
      rw [augLagBFGSSeq_succ, augLagBFGSStep_def, augLagOuterUpdate_lam, augLagOuterUpdate_z]
    rw [hlam_upd, ← hPzStar, ← mulVec_sub, neg_smul]
    abel
  let u : Fin n → ℝ := (st (k + 1)).lam - lamStar
  let v : Fin n → ℝ := (st (k + 1)).lam - (st k).lam
  have huv_sub : (st k).lam - lamStar = u - v := by
    dsimp only [u, v]
    abel
  rw [huv_sub, show (st (k + 1)).lam - lamStar = u from rfl,
    show (st (k + 1)).lam - (st k).lam = v from rfl,
    norm_sq_toLp_eq_dotProduct, norm_sq_toLp_eq_dotProduct, norm_sq_toLp_eq_dotProduct]
  have hnorm_sub : (u - v) ⬝ᵥ (u - v) = u ⬝ᵥ u + v ⬝ᵥ v - 2 * (u ⬝ᵥ v) := by
    have hsub : ∀ a b : Fin n → ℝ, (a - b) ⬝ᵥ (a - b) = a ⬝ᵥ a + b ⬝ᵥ b - 2 * (a ⬝ᵥ b) := by
      intro a b
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm b a]
      ring
    exact hsub u v
  have hcross : -(2 * (u ⬝ᵥ v)) =
      2 * (st k).mu * (((st (k + 1)).z - zStar) ⬝ᵥ (S *ᵥ ((st (k + 1)).z - zStar))) := by
    change -(2 * (((st (k + 1)).lam - lamStar) ⬝ᵥ ((st (k + 1)).lam - (st k).lam))) = _
    rw [hlam_diff, dotProduct_smul, smul_eq_mul, ← dotProduct_transpose_mulVec, mulVec_sub,
      ← hSzNext, ← hSzStar, ← mulVec_sub]
    ring
  linarith

private lemma norm_sq_lam_sub_le_init {n q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ}
    {P : Matrix (Fin n) (Fin q) ℝ} {xInit : Fin n → ℝ} {muDelta : ℝ}
    {st₀ : AugLagIterate n q} {zStar : Fin q → ℝ} {lamStar : Fin n → ℝ}
    (hS : S.PosSemidef) (hker : LinearMap.ker S.mulVecLin ≤ LinearMap.ker P.mulVecLin)
    (hKKT : docpKKTResidual S P xInit zStar lamStar = 0)
    (hmu₀ : 0 < st₀.mu) (hmuD : 0 < muDelta) (k : ℕ) :
    ‖WithLp.toLp 2 ((augLagBFGSSeq S P xInit muDelta st₀ k).lam - lamStar)‖ ^ 2 ≤
      ‖WithLp.toLp 2 (st₀.lam - lamStar)‖ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlyap := augLagBFGSSeq_lyapunov_eq hS hker hKKT hmu₀ hmuD k
    dsimp only at hlyap
    have hmuk : 0 ≤ (augLagBFGSSeq S P xInit muDelta st₀ k).mu := by
      rw [augLagBFGSSeq_mu]
      positivity
    set dz := (augLagBFGSSeq S P xInit muDelta st₀ (k + 1)).z - zStar
    have hS_nn : 0 ≤ dz ⬝ᵥ (S *ᵥ dz) := by
      simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg dz
    have h1 : 0 ≤ ‖WithLp.toLp 2 ((augLagBFGSSeq S P xInit muDelta st₀ (k + 1)).lam -
        (augLagBFGSSeq S P xInit muDelta st₀ k).lam)‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 2 * (augLagBFGSSeq S P xInit muDelta st₀ k).mu * (dz ⬝ᵥ (S *ᵥ dz)) := by
      positivity
    linarith

/-- Quantitative `O(1 / k)` primal feasibility residual bound along `augLagBFGSSeq`:
after outer pass `k`, `‖P z_{k+1} - x⁰‖₂ ≤ ‖st₀.lam - λ*‖₂ / (st₀.mu + k * muDelta)`. -/
theorem norm_constraint_augLagBFGSSeq_le {n q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ}
    {P : Matrix (Fin n) (Fin q) ℝ} {xInit : Fin n → ℝ} {muDelta : ℝ}
    {st₀ : AugLagIterate n q} {zStar : Fin q → ℝ} {lamStar : Fin n → ℝ}
    (hS : S.PosSemidef) (hker : LinearMap.ker S.mulVecLin ≤ LinearMap.ker P.mulVecLin)
    (hKKT : docpKKTResidual S P xInit zStar lamStar = 0)
    (hmu₀ : 0 < st₀.mu) (hmuD : 0 < muDelta) (k : ℕ) :
    ‖WithLp.toLp 2 (P *ᵥ (augLagBFGSSeq S P xInit muDelta st₀ (k + 1)).z - xInit)‖ ≤
      ‖WithLp.toLp 2 (st₀.lam - lamStar)‖ / (st₀.mu + (k : ℝ) * muDelta) := by
  set st := augLagBFGSSeq S P xInit muDelta st₀
  have hmuk_eq : (st k).mu = st₀.mu + (k : ℝ) * muDelta := augLagBFGSSeq_mu S P xInit muDelta st₀ k
  have hmuk_pos : 0 < (st k).mu := by rw [hmuk_eq]; positivity
  have hlyap := augLagBFGSSeq_lyapunov_eq hS hker hKKT hmu₀ hmuD k
  dsimp only at hlyap
  have hinit := norm_sq_lam_sub_le_init hS hker hKKT hmu₀ hmuD k
  set dz := (st (k + 1)).z - zStar
  have hS_nn : 0 ≤ 2 * (st k).mu * (dz ⬝ᵥ (S *ᵥ dz)) :=
    mul_nonneg (by positivity) (by simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg dz)
  have hstep_sq : ‖WithLp.toLp 2 ((st (k + 1)).lam - (st k).lam)‖ ^ 2 ≤
      ‖WithLp.toLp 2 (st₀.lam - lamStar)‖ ^ 2 := by
    linarith [sq_nonneg ‖WithLp.toLp 2 ((st (k + 1)).lam - lamStar)‖]
  have hstep_le : ‖WithLp.toLp 2 ((st (k + 1)).lam - (st k).lam)‖ ≤
      ‖WithLp.toLp 2 (st₀.lam - lamStar)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hstep_sq
  have hlam_diff : WithLp.toLp 2 ((st (k + 1)).lam - (st k).lam) =
      -((st k).mu • WithLp.toLp 2 (P *ᵥ (st (k + 1)).z - xInit)) := by
    ext i
    change ((st (k + 1)).lam - (st k).lam) i = -((st k).mu * (P *ᵥ (st (k + 1)).z - xInit) i)
    have hupd : (st (k + 1)).lam = (st k).lam - (st k).mu • (P *ᵥ (st (k + 1)).z - xInit) := by
      dsimp only [st]
      rw [augLagBFGSSeq_succ, augLagBFGSStep_def, augLagOuterUpdate_lam, augLagOuterUpdate_z]
    rw [hupd]
    simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hlam_diff, norm_neg, norm_smul, Real.norm_of_nonneg hmuk_pos.le, hmuk_eq] at hstep_le
  exact (le_div_iff₀' (by positivity)).mpr hstep_le

private lemma tendsto_const_div_linear_atTop (C a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun k : ℕ ↦ C / (a + (k : ℝ) * b)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun k : ℕ ↦ a + (k : ℝ) * b) atTop atTop :=
    tendsto_atTop_add_const_left atTop a ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hb)
  have hmul := (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero.comp hlin)
  simpa only [Function.comp_def, ← div_eq_mul_inv, mul_zero] using hmul

private lemma tendsto_vec_of_tendsto_norm_toLp {d : ℕ} {v : ℕ → Fin d → ℝ} {vStar : Fin d → ℝ}
    (h : Tendsto (fun k ↦ ‖WithLp.toLp 2 (v k - vStar)‖) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 vStar) := by
  have hlp : Tendsto (fun k ↦ WithLp.toLp 2 (v k - vStar)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr h
  have hoflp : Tendsto (fun k ↦ v k - vStar) atTop (𝓝 0) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).continuousAt.tendsto.comp hlp
  simpa only [sub_add_cancel, zero_add] using hoflp.add (tendsto_const_nhds (x := vStar))

/-- Global primal constraint convergence `P z_k → x⁰` as `k → ∞` along `augLagBFGSSeq`. -/
theorem tendsto_mulVec_P_augLagBFGSSeq {n q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ}
    {P : Matrix (Fin n) (Fin q) ℝ} {xInit : Fin n → ℝ} {muDelta : ℝ} {st₀ : AugLagIterate n q}
    (hS : S.PosSemidef) (hker : LinearMap.ker S.mulVecLin ≤ LinearMap.ker P.mulVecLin)
    (hopt : ∃ zStar, IsDOCPOptimal S P xInit zStar)
    (hmu₀ : 0 < st₀.mu) (hmuD : 0 < muDelta) :
    Tendsto (fun k ↦ P *ᵥ (augLagBFGSSeq S P xInit muDelta st₀ k).z) atTop (nhds xInit) := by
  obtain ⟨zStar, hzStar⟩ := hopt
  obtain ⟨lamStar, hKKT⟩ := (isDOCPOptimal_iff_exists_docpKKTResidual_eq_zero hS P xInit zStar).mp
    hzStar
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_vec_of_tendsto_norm_toLp (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_constraint_augLagBFGSSeq_le hS hker hKKT hmu₀ hmuD k)
    (tendsto_const_div_linear_atTop _ st₀.mu hmuD))

private lemma norm_sq_mulVec_le_of_posSemidef {q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ}
    (hS : S.PosSemidef) (w : Fin q → ℝ) :
    let T : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin S)
    let M : ℝ := max ‖T‖ 1
    ‖WithLp.toLp 2 (S *ᵥ w)‖ ^ 2 ≤ M * (w ⬝ᵥ (S *ᵥ w)) := by
  intro T M
  have hsym := hS.isHermitian.isSymm
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_ge : ‖T‖ ≤ M := le_max_left _ _
  set v : Fin q → ℝ := S *ᵥ w
  set vE : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 v
  have hnn : 0 ≤ (v - M • w) ⬝ᵥ (S *ᵥ (v - M • w)) := by
    simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg (v - M • w)
  have hexp : (v - M • w) ⬝ᵥ (S *ᵥ (v - M • w)) =
      v ⬝ᵥ (S *ᵥ v) - 2 * M * (v ⬝ᵥ v) + M ^ 2 * (w ⬝ᵥ (S *ᵥ w)) := by
    have h1 : v ⬝ᵥ (S *ᵥ w) = v ⬝ᵥ v := rfl
    have h2 : w ⬝ᵥ (S *ᵥ v) = v ⬝ᵥ v := by rw [hsym.dotProduct_mulVec_comm]
    simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, h1, h2]
    ring
  have hvSv : v ⬝ᵥ (S *ᵥ v) ≤ M * (v ⬝ᵥ v) := by
    have hTv : (T vE).ofLp = S *ᵥ v := rfl
    have hinner : v ⬝ᵥ (S *ᵥ v) = ⟪vE, T vE⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hTv, dotProduct_comm]
    calc v ⬝ᵥ (S *ᵥ v)
        ≤ |v ⬝ᵥ (S *ᵥ v)| := le_abs_self _
      _ = |⟪vE, T vE⟫_ℝ| := by rw [hinner]
      _ ≤ ‖vE‖ * ‖T vE‖ := abs_real_inner_le_norm vE (T vE)
      _ ≤ ‖vE‖ * (‖T‖ * ‖vE‖) := mul_le_mul_of_nonneg_left (T.le_opNorm vE) (norm_nonneg vE)
      _ = ‖T‖ * ‖vE‖ ^ 2 := by ring
      _ ≤ M * ‖vE‖ ^ 2 := mul_le_mul_of_nonneg_right hM_ge (sq_nonneg _)
      _ = M * (v ⬝ᵥ v) := by rw [norm_sq_toLp_eq_dotProduct]
  rw [norm_sq_toLp_eq_dotProduct]
  exact le_of_mul_le_mul_left (by linarith : M * (v ⬝ᵥ v) ≤ M * (M * (w ⬝ᵥ (S *ᵥ w)))) hM_pos

private lemma tendsto_quad_diff_augLagBFGSSeq_succ {n q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ}
    {P : Matrix (Fin n) (Fin q) ℝ} {xInit : Fin n → ℝ} {muDelta : ℝ}
    {st₀ : AugLagIterate n q} {zStar : Fin q → ℝ}
    (hS : S.PosSemidef) (hker : LinearMap.ker S.mulVecLin ≤ LinearMap.ker P.mulVecLin)
    (hzStar : IsDOCPOptimal S P xInit zStar)
    (hmu₀ : 0 < st₀.mu) (hmuD : 0 < muDelta) :
    Tendsto (fun k ↦ ((augLagBFGSSeq S P xInit muDelta st₀ (k + 1)).z - zStar) ⬝ᵥ
      (S *ᵥ ((augLagBFGSSeq S P xInit muDelta st₀ (k + 1)).z - zStar))) atTop (𝓝 0) := by
  obtain ⟨lamStar, hKKT⟩ := (isDOCPOptimal_iff_exists_docpKKTResidual_eq_zero hS P xInit zStar).mp
    hzStar
  set V₀ : ℝ := ‖WithLp.toLp 2 (st₀.lam - lamStar)‖ ^ 2
  refine squeeze_zero
    (fun k ↦ by simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg _) (fun k ↦ ?_)
    (tendsto_const_div_linear_atTop (V₀ / 2) st₀.mu hmuD)
  have hlyap := augLagBFGSSeq_lyapunov_eq hS hker hKKT hmu₀ hmuD k
  dsimp only at hlyap
  have hinit := norm_sq_lam_sub_le_init hS hker hKKT hmu₀ hmuD k
  have hmuk_eq := augLagBFGSSeq_mu S P xInit muDelta st₀ k
  rw [hmuk_eq] at hlyap
  rw [le_div_iff₀ (by positivity)]
  have hnn1 := sq_nonneg ‖WithLp.toLp 2 ((augLagBFGSSeq S P xInit muDelta st₀ (k + 1)).lam -
    lamStar)‖
  have hnn2 := sq_nonneg ‖WithLp.toLp 2 ((augLagBFGSSeq S P xInit muDelta st₀ (k + 1)).lam -
    (augLagBFGSSeq S P xInit muDelta st₀ k).lam)‖
  dsimp only [V₀]; linarith

/-- Global convergence `S z_k → S z*` as `k → ∞` along `augLagBFGSSeq` for every DOCP minimizer
`z*`. -/
theorem tendsto_mulVec_S_augLagBFGSSeq {n q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ}
    {P : Matrix (Fin n) (Fin q) ℝ} {xInit : Fin n → ℝ} {muDelta : ℝ}
    {st₀ : AugLagIterate n q} {zStar : Fin q → ℝ}
    (hS : S.PosSemidef) (hker : LinearMap.ker S.mulVecLin ≤ LinearMap.ker P.mulVecLin)
    (hzStar : IsDOCPOptimal S P xInit zStar)
    (hmu₀ : 0 < st₀.mu) (hmuD : 0 < muDelta) :
    Tendsto (fun k ↦ S *ᵥ (augLagBFGSSeq S P xInit muDelta st₀ k).z) atTop
      (nhds (S *ᵥ zStar)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_vec_of_tendsto_norm_toLp ?_
  let T : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin S)
  set M : ℝ := max ‖T‖ 1
  have hq := tendsto_quad_diff_augLagBFGSSeq_succ hS hker hzStar hmu₀ hmuD
  have hsq : Tendsto (fun k ↦
      ‖WithLp.toLp 2 (S *ᵥ (augLagBFGSSeq S P xInit muDelta st₀ (k + 1)).z - S *ᵥ zStar)‖ ^ 2)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := M)).mul hq)
    rw [← mulVec_sub]
    exact norm_sq_mulVec_le_of_posSemidef hS _
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq

private lemma tendsto_of_posDef_mulVec {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {v : ℕ → Fin d → ℝ} {vStar : Fin d → ℝ}
    (h : Tendsto (fun k ↦ A *ᵥ v k) atTop (𝓝 (A *ᵥ vStar))) :
    Tendsto v atTop (𝓝 vStar) := by
  have hinv : A⁻¹ * A = 1 := nonsing_inv_mul A ((isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hrec : ∀ u : Fin d → ℝ, A⁻¹.mulVecLin (A *ᵥ u) = u := fun u ↦ by
    change A⁻¹ *ᵥ (A *ᵥ u) = u
    rw [mulVec_mulVec, hinv, one_mulVec]
  have hcont : Continuous A⁻¹.mulVecLin := A⁻¹.mulVecLin.continuous_of_finiteDimensional
  simpa only [Function.comp_def, hrec] using (hcont.tendsto (A *ᵥ vStar)).comp h

/-- Global multiplier convergence `λ_k → λ*` as `k → ∞` along `augLagBFGSSeq` to the unique KKT
multiplier `λ*` when `P.mulVec` is surjective. -/
theorem tendsto_lam_augLagBFGSSeq {n q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ}
    {P : Matrix (Fin n) (Fin q) ℝ} {xInit : Fin n → ℝ} {muDelta : ℝ}
    {st₀ : AugLagIterate n q} {zStar : Fin q → ℝ} {lamStar : Fin n → ℝ}
    (hS : S.PosSemidef) (hker : LinearMap.ker S.mulVecLin ≤ LinearMap.ker P.mulVecLin)
    (hP : Function.Surjective P.mulVec)
    (hKKT : docpKKTResidual S P xInit zStar lamStar = 0)
    (hmu₀ : 0 < st₀.mu) (hmuD : 0 < muDelta) :
    Tendsto (fun k ↦ (augLagBFGSSeq S P xInit muDelta st₀ k).lam) atTop (nhds lamStar) := by
  have hzStar : IsDOCPOptimal S P xInit zStar :=
    (isDOCPOptimal_iff_exists_docpKKTResidual_eq_zero hS P xInit zStar).mpr ⟨lamStar, hKKT⟩
  have hPP_pd : (P * Pᵀ).PosDef := by
    have hsym : (P * Pᵀ).IsSymm := by rw [IsSymm, transpose_mul, transpose_transpose]
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsym) fun v hv ↦ ?_
    rw [star_trivial, ← mulVec_mulVec, ← dotProduct_transpose_mulVec]
    have hPTv : Pᵀ *ᵥ v ≠ 0 := by
      intro h0
      obtain ⟨w, hw⟩ := hP v
      have hself : star v ⬝ᵥ v = 0 := by
        rw [star_trivial]
        calc v ⬝ᵥ v = v ⬝ᵥ (P *ᵥ w) := by conv_lhs => rhs; rw [← hw]
          _ = w ⬝ᵥ (Pᵀ *ᵥ v) := by rw [← dotProduct_transpose_mulVec]
          _ = 0 := by rw [h0, dotProduct_zero]
      exact hv (dotProduct_star_self_eq_zero.mp hself)
    simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := Pᵀ *ᵥ v)).mpr hPTv
  obtain ⟨hstatStar, _⟩ := docpKKTResidual_eq_zero_iff.mp hKKT
  have hSzStar : S *ᵥ zStar = Pᵀ *ᵥ lamStar := sub_eq_zero.mp hstatStar
  have hPT_conv : Tendsto (fun k ↦ Pᵀ *ᵥ (augLagBFGSSeq S P xInit muDelta st₀ (k + 1)).lam)
      atTop (𝓝 (Pᵀ *ᵥ lamStar)) := by
    have hS_conv := (tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_mulVec_S_augLagBFGSSeq hS hker hzStar hmu₀ hmuD)
    have heq : (fun k ↦ Pᵀ *ᵥ (augLagBFGSSeq S P xInit muDelta st₀ (k + 1)).lam) =
        fun k ↦ S *ᵥ (augLagBFGSSeq S P xInit muDelta st₀ (k + 1)).z :=
      funext fun k ↦ (stationarity_augLagBFGSSeq_succ hS hker hmu₀ hmuD k).symm
    rwa [heq, ← hSzStar]
  have hPP_conv : Tendsto (fun k ↦ (P * Pᵀ) *ᵥ (augLagBFGSSeq S P xInit muDelta st₀ (k + 1)).lam)
      atTop (𝓝 ((P * Pᵀ) *ᵥ lamStar)) := by
    have hcont : Continuous P.mulVecLin := P.mulVecLin.continuous_of_finiteDimensional
    simpa only [Function.comp_def, mulVecLin_apply, mulVec_mulVec] using
      (hcont.tendsto (Pᵀ *ᵥ lamStar)).comp hPT_conv
  rw [← tendsto_add_atTop_iff_nat 1]
  exact tendsto_of_posDef_mulVec hPP_pd hPP_conv

/-- Global KKT residual convergence `docpKKTResidual S P xInit z_k λ_k → 0` as `k → ∞` along
`augLagBFGSSeq`. -/
theorem tendsto_docpKKTResidual_augLagBFGSSeq {n q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ}
    {P : Matrix (Fin n) (Fin q) ℝ} {xInit : Fin n → ℝ} {muDelta : ℝ}
    {st₀ : AugLagIterate n q}
    (hS : S.PosSemidef) (hker : LinearMap.ker S.mulVecLin ≤ LinearMap.ker P.mulVecLin)
    (hopt : ∃ zStar, IsDOCPOptimal S P xInit zStar)
    (hmu₀ : 0 < st₀.mu) (hmuD : 0 < muDelta) :
    Tendsto (fun k ↦ docpKKTResidual S P xInit
      (augLagBFGSSeq S P xInit muDelta st₀ k).z
      (augLagBFGSSeq S P xInit muDelta st₀ k).lam) atTop (nhds 0) := by
  rw [← tendsto_add_atTop_iff_nat 1, tendsto_pi_nhds]
  intro idx
  refine Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_) idx
  · have hstat : ∀ k, (docpKKTResidual S P xInit
        (augLagBFGSSeq S P xInit muDelta st₀ (k + 1)).z
        (augLagBFGSSeq S P xInit muDelta st₀ (k + 1)).lam) (Fin.castAdd n j) = 0 := by
      intro k
      rw [docpKKTResidual_castAdd, stationarity_augLagBFGSSeq_succ hS hker hmu₀ hmuD k, sub_self,
        Pi.zero_apply]
    simp only [hstat, Pi.zero_apply, tendsto_const_nhds]
  · have hfeas : Tendsto (fun k ↦
        (P *ᵥ (augLagBFGSSeq S P xInit muDelta st₀ (k + 1)).z - xInit) i) atTop (𝓝 0) := by
      have hp := (tendsto_add_atTop_iff_nat 1).mpr
        (tendsto_mulVec_P_augLagBFGSSeq hS hker hopt hmu₀ hmuD)
      have hsub : Tendsto (fun k ↦ P *ᵥ (augLagBFGSSeq S P xInit muDelta st₀ (k + 1)).z - xInit)
          atTop (𝓝 0) := by
        simpa only [sub_self] using hp.sub (tendsto_const_nhds (x := xInit))
      exact tendsto_pi_nhds.mp hsub i
    simpa only [docpKKTResidual_natAdd, Pi.zero_apply] using hfeas

private lemma tendsto_hankel_traj_of_quad_tendsto_zero {d N L : ℕ}
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosDef)
    (wTilde : Fin N → Fin d → ℝ) (zSeq : ℕ → Fin (N - L + 1) → ℝ)
    (zStar : Fin (N - L + 1) → ℝ) {Φ : ℕ → ℝ} (hΦ : Tendsto Φ atTop (𝓝 0))
    (hle : ∀ k (i : Fin L),
      let dw : Fin d → ℝ := fun s ↦ (blockHankel L wTilde *ᵥ (zSeq (k + 1) - zStar)) (i, s)
      dw ⬝ᵥ (W *ᵥ dw) ≤ Φ k) :
    Tendsto (fun k i r ↦ (blockHankel L wTilde *ᵥ zSeq k) (i, r)) atTop
      (nhds fun i r ↦ (blockHankel L wTilde *ᵥ zStar) (i, r)) := by
  rw [← tendsto_add_atTop_iff_nat 1, tendsto_pi_nhds]
  intro i
  let dw : ℕ → Fin d → ℝ := fun k s ↦ (blockHankel L wTilde *ᵥ (zSeq (k + 1) - zStar)) (i, s)
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin W)
  set M : ℝ := max ‖T‖ 1
  have hW_sq : Tendsto (fun k ↦ ‖WithLp.toLp 2 (W *ᵥ dw k)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := M)).mul hΦ)
    exact (norm_sq_mulVec_le_of_posSemidef hW.posSemidef (dw k)).trans
      (mul_le_mul_of_nonneg_left (hle k i) (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).le)
  have hW_norm : Tendsto (fun k ↦ ‖WithLp.toLp 2 (W *ᵥ dw k - 0)‖) atTop (𝓝 0) := by
    simpa only [sub_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hW_sq
  have hW_zero : Tendsto (fun k ↦ W *ᵥ dw k) atTop (𝓝 (W *ᵥ (0 : Fin d → ℝ))) := by
    simpa only [mulVec_zero] using tendsto_vec_of_tendsto_norm_toLp hW_norm
  have hdw_zero : Tendsto dw atTop (𝓝 0) := tendsto_of_posDef_mulVec hW hW_zero
  rw [tendsto_pi_nhds]
  intro r
  have hr : Tendsto (fun k ↦ dw k r) atTop (𝓝 0) := tendsto_pi_nhds.mp hdw_zero r
  have heq : (fun k ↦ (blockHankel L wTilde *ᵥ zSeq (k + 1)) (i, r)) =
      fun k ↦ dw k r + (blockHankel L wTilde *ᵥ zStar) (i, r) := by
    ext k
    dsimp only [dw]
    rw [mulVec_sub, Pi.sub_apply, sub_add_cancel]
  rw [heq]
  simpa only [zero_add] using
    hr.add (tendsto_const_nhds (x := (blockHankel L wTilde *ᵥ zStar) (i, r)))

/-- **End-to-end DeePC convergence theorem for `augLagBFGSSeq`**: for `1 ≤ L`, controllable
`(A, B)`, LTI data `(xTilde, uTilde)` with `uTilde` persistently exciting of order `L + n`,
`Q.PosDef`, `R.PosDef`, `0 < st₀.mu`, and `0 < muDelta`, the KKT residual converges to `0` and the
data-generated trajectories `(H_L(x̃) z_k, H_L(ũ) z_k)` converge to the **unique** optimal
trajectory `(x*, u*)` of the model-based OCP. -/
theorem deePC_augLagBFGSSeq_converges {n m N L : ℕ} (hL : 1 ≤ L)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B)
    {xTilde : Fin N → Fin n → ℝ} {uTilde : Fin N → Fin m → ℝ}
    (htraj : IsLTITrajectory A B xTilde uTilde)
    (hpe : IsPersistentlyExciting (L + n) uTilde)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef)
    (xInit : Fin n → ℝ) {muDelta : ℝ} {st₀ : AugLagIterate n (N - L + 1)}
    (hmu₀ : 0 < st₀.mu) (hmuD : 0 < muDelta) :
    let S := deePCMatrixS L Q R xTilde uTilde
    let P := deePCMatrixP L xTilde
    let seq := augLagBFGSSeq S P xInit muDelta st₀
    Tendsto (fun k ↦ docpKKTResidual S P xInit (seq k).z (seq k).lam) atTop (nhds 0) ∧
      ∃! xu : (Fin L → Fin n → ℝ) × (Fin L → Fin m → ℝ),
        IsOCPOptimal hL A B Q R xInit xu.1 xu.2 ∧
          Tendsto (fun k i r ↦ (blockHankel L xTilde *ᵥ (seq k).z) (i, r))
            atTop (nhds xu.1) ∧
          Tendsto (fun k i r ↦ (blockHankel L uTilde *ᵥ (seq k).z) (i, r))
            atTop (nhds xu.2) := by
  intro S P seq
  have hS := posSemidef_deePCMatrixS L hQ hR xTilde uTilde
  have hker := ker_deePCMatrixS_le_ker_deePCMatrixP L hQ hR xTilde uTilde
  obtain ⟨zStar, hzStar⟩ := exists_isDOCPOptimal hL hctrl htraj hpe hQ hR xInit
  have hkkt_conv := tendsto_docpKKTResidual_augLagBFGSSeq hS hker ⟨zStar, hzStar⟩ hmu₀ hmuD
  obtain ⟨xuStar, hxu_opt, hxu_uniq⟩ := existsUnique_isOCPOptimal hL A B hQ hR xInit
  have hz_traj_opt := (isDOCPOptimal_iff_isOCPOptimal_trajectory hL hctrl htraj hpe Q R
    xInit zStar).mp hzStar
  have hxu_eq : (fun i r ↦ (blockHankel L xTilde *ᵥ zStar) (i, r),
      fun i r ↦ (blockHankel L uTilde *ᵥ zStar) (i, r)) = xuStar :=
    hxu_uniq _ hz_traj_opt
  set Φ : ℕ → ℝ := fun k ↦ ((seq (k + 1)).z - zStar) ⬝ᵥ (S *ᵥ ((seq (k + 1)).z - zStar))
  set dx : ℕ → Fin L → Fin n → ℝ :=
    fun k t s ↦ (blockHankel L xTilde *ᵥ ((seq (k + 1)).z - zStar)) (t, s)
  set du : ℕ → Fin L → Fin m → ℝ :=
    fun k t s ↦ (blockHankel L uTilde *ᵥ ((seq (k + 1)).z - zStar)) (t, s)
  have hΦ_conv : Tendsto Φ atTop (𝓝 0) :=
    tendsto_quad_diff_augLagBFGSSeq_succ hS hker hzStar hmu₀ hmuD
  have hstep_le : ∀ k (i : Fin L),
      dx k i ⬝ᵥ (Q *ᵥ dx k i) + du k i ⬝ᵥ (R *ᵥ du k i) ≤ Φ k := by
    intro k i
    have hc := docpCost_deePCMatrixS_eq_ocpCost L Q R xTilde uTilde ((seq (k + 1)).z - zStar)
    rw [docpCost_def, ocpCost_def] at hc
    have hΦk : Φ k = ∑ t : Fin L, (dx k t ⬝ᵥ (Q *ᵥ dx k t) + du k t ⬝ᵥ (R *ᵥ du k t)) := by
      dsimp only [Φ, S, dx, du]; linarith
    rw [hΦk]
    exact Finset.single_le_sum
      (f := fun t : Fin L ↦ dx k t ⬝ᵥ (Q *ᵥ dx k t) + du k t ⬝ᵥ (R *ᵥ du k t))
      (fun t _ ↦ add_nonneg
        (by simpa using hQ.posSemidef.dotProduct_mulVec_nonneg (dx k t))
        (by simpa using hR.posSemidef.dotProduct_mulVec_nonneg (du k t)))
      (Finset.mem_univ i)
  have hx_conv : Tendsto (fun k i r ↦ (blockHankel L xTilde *ᵥ (seq k).z) (i, r))
      atTop (nhds xuStar.1) := by
    rw [← congrArg Prod.fst hxu_eq]
    refine tendsto_hankel_traj_of_quad_tendsto_zero hQ xTilde (fun k ↦ (seq k).z) zStar
      hΦ_conv fun k i ↦ ?_
    have hR_nn : 0 ≤ du k i ⬝ᵥ (R *ᵥ du k i) := by
      simpa using hR.posSemidef.dotProduct_mulVec_nonneg (du k i)
    dsimp only; linarith [hstep_le k i]
  have hu_conv : Tendsto (fun k i r ↦ (blockHankel L uTilde *ᵥ (seq k).z) (i, r))
      atTop (nhds xuStar.2) := by
    rw [← congrArg Prod.snd hxu_eq]
    refine tendsto_hankel_traj_of_quad_tendsto_zero hR uTilde (fun k ↦ (seq k).z) zStar
      hΦ_conv fun k i ↦ ?_
    have hQ_nn : 0 ≤ dx k i ⬝ᵥ (Q *ᵥ dx k i) := by
      simpa using hQ.posSemidef.dotProduct_mulVec_nonneg (dx k i)
    dsimp only; linarith [hstep_le k i]
  refine ⟨hkkt_conv, xuStar, ⟨hxu_opt, hx_conv, hu_conv⟩,
    fun xu' ⟨hopt', _, _⟩ ↦ hxu_uniq xu' hopt'⟩

end OuterLoopAndConvergence

/-! ### 2. Joint intended-domain non-vacuity benchmark -/

section EndToEndBenchmark

/-- **Joint intended-domain non-vacuity benchmark** on the `2`-state shift-register system
`(shiftControllableA, shiftControllableB)` (`n = 2, m = 1, L = 2, N = 7`) with persistently
exciting data `(shiftDataX, shiftDataU)`, `Q = 1`, `R = 1`, `xInit = ![1, 1]`, `st₀ = ⟨0, 0, 1⟩`,
and `muDelta = 1`: all standing hypotheses of Willems' fundamental lemma, rank-deficient positive
semidefinite DeePC structure (`rank(S) = 4 < 6`, `rank(P) = 2`), matrix-free DFT gradient
equivalence, `≤ 4`-step inner BFGS termination, inexact outer stationarity, and exact outer KKT and
trajectory convergence hold simultaneously. -/
theorem deePC_shiftData_endToEnd_benchmark :
    let A := shiftControllableA
    let B := shiftControllableB
    let xTilde := shiftDataX
    let uTilde := shiftDataU
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S := deePCMatrixS 2 Q R xTilde uTilde
    let P := deePCMatrixP 2 xTilde
    let xInit : Fin 2 → ℝ := ![1, 1]
    let st₀ : AugLagIterate 2 6 := ⟨0, 0, 1⟩
    let seq := augLagBFGSSeq S P xInit 1 st₀
    Matrix.IsControllable A B ∧
      IsLTITrajectory A B xTilde uTilde ∧
      IsPersistentlyExciting (2 + 2) uTilde ∧
      Q.PosDef ∧ R.PosDef ∧
      S.PosSemidef ∧ ¬ S.PosDef ∧ S.rank = 4 ∧ P.rank = 2 ∧ Function.Surjective P.mulVec ∧
      (∀ z lam mu,
        dftAugLagrangianGrad 2 Q R xTilde uTilde xInit z lam mu =
          augLagrangianGrad S P xInit z lam mu) ∧
      (∃ j ≤ 4,
        augLagrangianGrad S P xInit
          (bfgsQuadSeq (augLagHessian S P st₀.mu) (augLagLinearVec P xInit st₀.lam st₀.mu)
            (bfgsQuadInit st₀.z) j).z st₀.lam st₀.mu = 0 ∧
          IsMinOn (fun z ↦ augLagrangian S P xInit z st₀.lam st₀.mu) Set.univ
            (bfgsQuadSeq (augLagHessian S P st₀.mu) (augLagLinearVec P xInit st₀.lam st₀.mu)
              (bfgsQuadInit st₀.z) j).z) ∧
      (∀ δ > 0, ∀ k,
        let stIn := augLagInexactBFGSSeq S P xInit 1 δ st₀
        ‖WithLp.toLp 2 (S *ᵥ (stIn (k + 1)).z - Pᵀ *ᵥ (stIn (k + 1)).lam)‖ ≤ δ) ∧
      Tendsto (fun k ↦ docpKKTResidual S P xInit (seq k).z (seq k).lam) atTop (nhds 0) ∧
      ∃! xu : (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 1 → ℝ),
        IsOCPOptimal Nat.one_le_ofNat A B Q R xInit xu.1 xu.2 ∧
          Tendsto (fun k i r ↦ (blockHankel 2 xTilde *ᵥ (seq k).z) (i, r))
            atTop (nhds xu.1) ∧
          Tendsto (fun k i r ↦ (blockHankel 2 uTilde *ᵥ (seq k).z) (i, r))
            atTop (nhds xu.2) := by
  intro A B xTilde uTilde Q R S P xInit st₀ seq
  have hctrl := isControllable_shiftControllable
  have htraj := isLTITrajectory_shiftData
  have hpe := isPersistentlyExciting_shiftDataU
  have hQ : Q.PosDef := Matrix.PosDef.one
  have hR : R.PosDef := Matrix.PosDef.one
  have hL : 1 ≤ 2 := Nat.one_le_ofNat
  have hLN : 2 ≤ 7 := by omega
  have hS_psd := posSemidef_deePCMatrixS 2 hQ hR xTilde uTilde
  have hker := ker_deePCMatrixS_le_ker_deePCMatrixP 2 hQ hR xTilde uTilde
  have hmu₀ : (0 : ℝ) < st₀.mu := by norm_num [st₀]
  have hterm := deePC_bfgsQuadSeq_terminates_le_rank hL hctrl htraj hpe hQ hR xInit st₀.lam
    hmu₀.le (posDef_bfgsQuadInit_H st₀.z)
  have hconv := deePC_augLagBFGSSeq_converges hL hctrl htraj hpe hQ hR xInit
    (st₀ := st₀) (muDelta := 1) hmu₀ one_pos
  exact ⟨hctrl, htraj, hpe, hQ, hR,
    hS_psd,
    not_posDef_deePCMatrixS_shiftData,
    rank_deePCMatrixS_shiftData,
    rank_deePCMatrixP_shiftData,
    surjective_deePCMatrixP_mulVec hL hctrl htraj hpe,
    fun z lam mu ↦ dftAugLagrangianGrad_eq hL hLN Q R xTilde uTilde xInit z lam mu,
    by simpa using hterm,
    fun δ hδ k ↦ norm_stationarity_augLagInexactBFGSSeq_le hS_psd hker hmu₀ one_pos hδ k,
    hconv.1, hconv.2⟩

end EndToEndBenchmark

end Papers.arxiv_2402_13090
