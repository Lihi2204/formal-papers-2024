module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sriramkrishnan Muralikrishnan, Robert
   Speck, "Error Analysis and Parallel Scaling Study of a Parareal Parallel-in-Time Integration
   Algorithm for Particle-in-Fourier Schemes", arXiv:2407.00485,
   https://arxiv.org/abs/2407.00485, DOI: https://doi.org/10.1137/24m1673097. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00485.PhaseSpaceDynamics
public import PaperLib.NumericalAnalysis.TimeIntegration.PararealFlowSplitting

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Dynamics.Flow.Variational

/-!
# Parareal Convergence for Particle-in-Fourier and Particle-in-Cell Coarse Propagators

Formalization under standard Lean axioms of Sections 4, 5.2--5.5, 6.2, and Appendices A.2 and A.5
of Muralikrishnan and Speck (`arXiv:2407.00485`): phase-space parareal errors and additive
invariant conservation, convex-domain Gander–Hairer and substep `C¹` Lipschitz accumulation, the
Lemma 5.1 spatial propagator defect bridge, Theorems 5.2 and 5.3 (global, convex-domain, grid
specialization, and Section 6.2 scaling corollaries), Remark 5.4 invariant drift, the relative
stopping criterion `\eqnlab{stop_criteria}`, and Appendix A.5 multi-block parareal.

## Formalization Notes

None.
-/

public section

open Set WithLp NumericalAnalysis
open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2407_00485

namespace ParticleInFourier

/-! ### 1. Phase-Space Parareal Wrappers & Linear Invariant Conservation -/

section PhasePararealWrappers
variable {N_p : ℕ} (G F : ℕ → PhaseSpace3D N_p → PhaseSpace3D N_p)
  (u₀ : PhaseSpace3D N_p) (uInit : ℕ → PhaseSpace3D N_p)

/-- Combined phase-space `L²` parareal error at sweep `k` and slice node `n`. -/
noncomputable def phasePararealErr (k n : ℕ) : ℝ :=
  ‖pararealIter G F u₀ uInit k n - seqTraj F u₀ n‖
/-- Definitional unfolding of `phasePararealErr`. -/
lemma phasePararealErr_def (k n : ℕ) :
    phasePararealErr G F u₀ uInit k n = ‖pararealIter G F u₀ uInit k n - seqTraj F u₀ n‖ := by rfl
/-- Configuration-space position `L²` parareal error at sweep `k` and slice node `n`. -/
noncomputable def phasePararealPosErr (k n : ℕ) : ℝ :=
  ‖phasePos (pararealIter G F u₀ uInit k n) - phasePos (seqTraj F u₀ n)‖
/-- Definitional unfolding of `phasePararealPosErr`. -/
lemma phasePararealPosErr_def (k n : ℕ) :
    phasePararealPosErr G F u₀ uInit k n =
      ‖phasePos (pararealIter G F u₀ uInit k n) - phasePos (seqTraj F u₀ n)‖ := by rfl
/-- Velocity-space `L²` parareal error at sweep `k` and slice node `n`. -/
noncomputable def phasePararealVelErr (k n : ℕ) : ℝ :=
  ‖phaseVel (pararealIter G F u₀ uInit k n) - phaseVel (seqTraj F u₀ n)‖
/-- Definitional unfolding of `phasePararealVelErr`. -/
lemma phasePararealVelErr_def (k n : ℕ) :
    phasePararealVelErr G F u₀ uInit k n =
      ‖phaseVel (pararealIter G F u₀ uInit k n) - phaseVel (seqTraj F u₀ n)‖ := by rfl
/-- Position parareal error is bounded by the combined phase-space error. -/
theorem phasePararealPosErr_le (k n : ℕ) :
    phasePararealPosErr G F u₀ uInit k n ≤ phasePararealErr G F u₀ uInit k n :=
  norm_phasePos_sub_le _ _
/-- Velocity parareal error is bounded by the combined phase-space error. -/
theorem phasePararealVelErr_le (k n : ℕ) :
    phasePararealVelErr G F u₀ uInit k n ≤ phasePararealErr G F u₀ uInit k n :=
  norm_phaseVel_sub_le _ _
/-- Finite-horizon exactness of phase-space parareal whenever `n ≤ k` and `uInit 0 = u₀`. -/
theorem phasePararealErr_eq_zero_of_le {uInit : ℕ → PhaseSpace3D N_p} (hu₀ : uInit 0 = u₀)
    {k n : ℕ} (hn : n ≤ k) : phasePararealErr G F u₀ uInit k n = 0 := by
  rw [phasePararealErr_def, pararealIter_eq_seqTraj_of_le G F u₀ hu₀ hn, sub_self, norm_zero]
end PhasePararealWrappers

/-- Exact conservation of any additive invariant `M : X →+ Y` (e.g. total momentum, Appendix A.2)
across all parareal sweeps `k` and slices `n`. -/
theorem pararealIter_preserves_addMonoidHom {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (M : X →+ Y) {G F : ℕ → X → X} {u₀ : X} {uInit : ℕ → X}
    (hF : ∀ m u, M (F m u) = M u) (hG : ∀ m u, M (G m u) = M u)
    (hInit : ∀ n, M (uInit n) = M u₀) (k n : ℕ) : M (pararealIter G F u₀ uInit k n) = M u₀ := by
  cases k with
  | zero => rw [pararealIter_zero]; exact hInit n
  | succ k =>
    rw [pararealIter_succ]
    induction n with
    | zero => rw [pararealStep_zero]
    | succ m ih => rw [pararealStep_succ, map_add, map_sub, hG, hF, hG, sub_self, add_zero, ih]

/-! ### 2. Convex-Domain Gander–Hairer & Substep `C¹` Lipschitz Accumulation -/

/-- Localized Gander–Hairer nonlinear parareal convergence theorem on `D : Set X`. -/
theorem norm_pararealIter_sub_seqTraj_le_on {X : Type*} [SeminormedAddCommGroup X]
    (G F : ℕ → X → X) (y₀ : X) {yInit : ℕ → X} {D : Set X} {N : ℕ} {α β : ℝ}
    (hy₀ : yInit 0 = y₀) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hD_seq : ∀ m < N, seqTraj F y₀ m ∈ D)
    (hG : ∀ m < N, ∀ u ∈ D, ∀ v ∈ D, ‖G m u - G m v‖ ≤ β * ‖u - v‖)
    (hFG : ∀ m < N, ∀ u ∈ D, ∀ v ∈ D, ‖(F m u - G m u) - (F m v - G m v)‖ ≤ α * ‖u - v‖)
    {n : ℕ} (hn : n < N) (k : ℕ)
    (hD_iter : ∀ j ≤ k, ∀ m < N, pararealIter G F y₀ yInit j m ∈ D) :
    ‖pararealIter G F y₀ yInit k (n + 1) - seqTraj F y₀ (n + 1)‖ ≤
      pararealErrorBound β α n k (pararealInitMaxError F y₀ yInit N) := by
  have hδ : 0 ≤ pararealInitMaxError F y₀ yInit N := pararealInitMaxError_nonneg F y₀ yInit N
  induction k generalizing n with
  | zero =>
    rw [pararealIter_zero, pararealErrorBound_eq_choose]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
    exact (norm_sub_le_pararealInitMaxError F y₀ yInit (Nat.le_add_left 1 n) hn).trans
      (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (one_le_pow₀ (le_max_left 1 β)) hδ)
  | succ k ihk =>
    induction n with
    | zero =>
      rw [pararealIter_eq_seqTraj_of_le G F y₀ hy₀ (Nat.succ_le_succ (Nat.zero_le k)),
        sub_self, norm_zero]
      exact pararealErrorBound_nonneg hα hδ 0 (k + 1)
    | succ m ihm =>
      have hm : m < N := Nat.lt_of_succ_lt hn
      rw [show pararealIter G F y₀ yInit (k + 1) (m + 2) - seqTraj F y₀ (m + 2) =
          ((F (m + 1) (pararealIter G F y₀ yInit k (m + 1)) -
              G (m + 1) (pararealIter G F y₀ yInit k (m + 1))) -
            (F (m + 1) (seqTraj F y₀ (m + 1)) - G (m + 1) (seqTraj F y₀ (m + 1)))) +
          (G (m + 1) (pararealIter G F y₀ yInit (k + 1) (m + 1)) -
            G (m + 1) (seqTraj F y₀ (m + 1))) by
        rw [pararealIter_succ, pararealStep_succ, ← pararealIter_succ, seqTraj_succ]; abel]
      refine ((norm_add_le _ _).trans (add_le_add
        (hFG (m + 1) hn _ (hD_iter k (Nat.le_succ k) (m + 1) hn) _ (hD_seq (m + 1) hn))
        (hG (m + 1) hn _ (hD_iter (k + 1) le_rfl (m + 1) hn) _ (hD_seq (m + 1) hn)))).trans ?_
      exact (add_le_add (mul_le_mul_of_nonneg_left
          (ihk hm fun j hj r hr ↦ hD_iter j (hj.trans (Nat.le_succ k)) r hr) hα)
        (mul_le_mul_of_nonneg_left (ihm hm) hβ)).trans (pararealErrorBound_pascal_le hα hδ m k)

section ConvexSubstepAccum
private lemma affine_rec_le_mul_pow_local {u : ℕ → ℝ} {q B : ℝ} {N : ℕ}
    (hq : 1 ≤ q) (hB : 0 ≤ B) (hu0 : u 0 ≤ 0)
    (hstep : ∀ m < N, u (m + 1) ≤ q * u m + B) {m : ℕ} (hm : m ≤ N) :
    u m ≤ (m : ℝ) * q ^ m * B := by
  induction m with
  | zero => simpa using hu0
  | succ m ih =>
    have hm_lt : m < N := Nat.lt_of_succ_le hm
    have : B ≤ q ^ (m + 1) * B := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hq) hB
    have : q * ((m : ℝ) * q ^ m * B) + q ^ (m + 1) * B =
        ((m + 1 : ℕ) : ℝ) * q ^ (m + 1) * B := by rw [pow_succ']; push_cast; ring
    linarith [hstep m hm_lt, mul_le_mul_of_nonneg_left (ih hm_lt.le) (zero_le_one.trans hq)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma differentiableAt_iterate_of_mem {φ : E → E} {D : Set E}
    (hφ : ∀ y ∈ D, DifferentiableAt ℝ φ y) {x : E} {m : ℕ}
    (hmem : ∀ j < m, φ^[j] x ∈ D) : DifferentiableAt ℝ (φ^[m]) x := by
  induction m with
  | zero => exact differentiableAt_id
  | succ m ih =>
    exact (Function.iterate_succ' φ m).symm ▸ (hφ _ (hmem m (Nat.lt_succ_self m))).comp x
      (ih fun j hj ↦ hmem j (Nat.lt_succ_of_lt hj))
private lemma norm_fderiv_iterate_le_pow_on {φ : E → E} {D : Set E} {q : ℝ}
    (hφ : ∀ y ∈ D, DifferentiableAt ℝ φ y) (hq : 0 ≤ q) (hDφ : ∀ y ∈ D, ‖fderiv ℝ φ y‖ ≤ q)
    {x : E} {m : ℕ} (hmem : ∀ j < m, φ^[j] x ∈ D) : ‖fderiv ℝ (φ^[m]) x‖ ≤ q ^ m := by
  induction m with
  | zero => rw [Function.iterate_zero, fderiv_id, pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ m ih =>
    have hmem' : ∀ j < m, φ^[j] x ∈ D := fun j hj ↦ hmem j (Nat.lt_succ_of_lt hj)
    rw [Function.iterate_succ', fderiv_comp x (hφ _ (hmem m (Nat.lt_succ_self m)))
      (differentiableAt_iterate_of_mem hφ hmem'), pow_succ']
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hDφ _ (hmem m (Nat.lt_succ_self m))) (ih hmem') (norm_nonneg _) hq)

/-- Localized substep trajectory defect accumulation over `n_g` substeps inside convex `D₁`. -/
theorem norm_iterate_sub_le_on {φ ψ : E → E} {D₁ : Set E} (hD₁ : Convex ℝ D₁)
    (hφ : ∀ y ∈ D₁, DifferentiableAt ℝ φ y) {Λ C₀ Δt_g ΔT : ℝ} {n_g p : ℕ}
    (hΛ : 0 ≤ Λ) (hC₀ : 0 ≤ C₀) (hΔt : 0 ≤ Δt_g) (hΔT : ΔT = (n_g : ℝ) * Δt_g)
    (hDφ : ∀ y ∈ D₁, ‖fderiv ℝ φ y‖ ≤ Real.exp (Λ * Δt_g))
    (hLoc₀ : ∀ y ∈ D₁, ‖φ y - ψ y‖ ≤ C₀ * Δt_g ^ (p + 1)) {x : E}
    (hφ_mem : ∀ m < n_g, φ^[m] x ∈ D₁) (hψ_mem : ∀ m < n_g, ψ^[m] x ∈ D₁) :
    ‖φ^[n_g] x - ψ^[n_g] x‖ ≤ (Real.exp (Λ * ΔT) * C₀) * ΔT * Δt_g ^ p := by
  have hrec : ∀ m < n_g, ‖φ^[m + 1] x - ψ^[m + 1] x‖ ≤
      Real.exp (Λ * Δt_g) * ‖φ^[m] x - ψ^[m] x‖ + C₀ * Δt_g ^ (p + 1) := fun m hm ↦ by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show φ (φ^[m] x) - ψ (ψ^[m] x) =
        (φ (φ^[m] x) - φ (ψ^[m] x)) + (φ (ψ^[m] x) - ψ (ψ^[m] x)) by abel]
    exact (norm_add_le _ _).trans (add_le_add (Convex.norm_image_sub_le_of_norm_fderiv_le hφ hDφ
      hD₁ (hψ_mem m hm) (hφ_mem m hm)) (hLoc₀ _ (hψ_mem m hm)))
  refine (affine_rec_le_mul_pow_local (u := fun m ↦ ‖φ^[m] x - ψ^[m] x‖)
    (Real.one_le_exp (mul_nonneg hΛ hΔt)) (by positivity) (by simp) hrec le_rfl).trans_eq ?_
  rw [← Real.exp_nat_mul, show (n_g : ℝ) * (Λ * Δt_g) = Λ * ΔT by rw [hΔT]; ring, pow_succ]
  subst hΔT; ring

/-- Localized substep `C¹` Fréchet-derivative defect accumulation inside convex `D₁`. -/
theorem norm_fderiv_iterate_sub_le_on {φ ψ : E → E} {D₁ : Set E} (hD₁ : Convex ℝ D₁)
    (hφ : ∀ y ∈ D₁, DifferentiableAt ℝ φ y) (hψ : ∀ y ∈ D₁, DifferentiableAt ℝ ψ y)
    {Λ M₂ C₀ C₁ Δt_g ΔT : ℝ} {n_g p : ℕ}
    (hΛ : 0 ≤ Λ) (hM₂ : 0 ≤ M₂) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hΔt : 0 < Δt_g) (hn_g : 1 ≤ n_g) (hΔT : ΔT = (n_g : ℝ) * Δt_g)
    (hDφ : ∀ y ∈ D₁, ‖fderiv ℝ φ y‖ ≤ Real.exp (Λ * Δt_g))
    (hDψ : ∀ y ∈ D₁, ‖fderiv ℝ ψ y‖ ≤ Real.exp (Λ * Δt_g))
    (hLipDφ : ∀ y ∈ D₁, ∀ z ∈ D₁, ‖fderiv ℝ φ y - fderiv ℝ φ z‖ ≤ M₂ * Δt_g * ‖y - z‖)
    (hLoc₀ : ∀ y ∈ D₁, ‖φ y - ψ y‖ ≤ C₀ * Δt_g ^ (p + 1))
    (hLoc₁ : ∀ y ∈ D₁, ‖fderiv ℝ φ y - fderiv ℝ ψ y‖ ≤ C₁ * Δt_g ^ (p + 1)) {x : E}
    (hφ_mem : ∀ m < n_g, φ^[m] x ∈ D₁) (hψ_mem : ∀ m < n_g, ψ^[m] x ∈ D₁) :
    ‖fderiv ℝ (φ^[n_g]) x - fderiv ℝ (ψ^[n_g]) x‖ ≤
      (Real.exp (2 * Λ * ΔT) * (C₁ + M₂ * ΔT * Real.exp (Λ * ΔT) * C₀)) * ΔT * Δt_g ^ p := by
  have hΔT_nonneg : 0 ≤ ΔT := (hΔT ▸ mul_pos (Nat.cast_pos.mpr hn_g) hΔt).le
  have hq₁ : 1 ≤ Real.exp (Λ * Δt_g) := Real.one_le_exp (mul_nonneg hΛ hΔt.le)
  let B₁ : ℝ := Real.exp (Λ * ΔT) * (C₁ + M₂ * ΔT * Real.exp (Λ * ΔT) * C₀) * Δt_g ^ (p + 1)
  have hrec : ∀ m < n_g, ‖fderiv ℝ (φ^[m + 1]) x - fderiv ℝ (ψ^[m + 1]) x‖ ≤
      Real.exp (Λ * Δt_g) * ‖fderiv ℝ (φ^[m]) x - fderiv ℝ (ψ^[m]) x‖ + B₁ := fun m hm ↦ by
    have hm_le : (m : ℝ) * Δt_g ≤ ΔT :=
      hΔT ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm.le) hΔt.le
    have hexp_m : Real.exp (Λ * ((m : ℝ) * Δt_g)) ≤ Real.exp (Λ * ΔT) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm_le hΛ)
    have hφm' : ∀ j < m, φ^[j] x ∈ D₁ := fun j hj ↦ hφ_mem j (hj.trans hm)
    have hψm' : ∀ j < m, ψ^[j] x ∈ D₁ := fun j hj ↦ hψ_mem j (hj.trans hm)
    have htraj_m : ‖φ^[m] x - ψ^[m] x‖ ≤ (Real.exp (Λ * ΔT) * C₀) * ΔT * Δt_g ^ p :=
      (norm_iterate_sub_le_on hD₁ hφ hΛ hC₀ hΔt.le rfl hDφ hLoc₀ hφm' hψm').trans
        (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hexp_m hC₀) hm_le
          (mul_nonneg (Nat.cast_nonneg m) hΔt.le) (by positivity)) (pow_nonneg hΔt.le p))
    rw [Function.iterate_succ', Function.iterate_succ',
      fderiv_comp x (hφ _ (hφ_mem m hm)) (differentiableAt_iterate_of_mem hφ hφm'),
      fderiv_comp x (hψ _ (hψ_mem m hm)) (differentiableAt_iterate_of_mem hψ hψm'),
      show (fderiv ℝ φ (φ^[m] x)).comp (fderiv ℝ (φ^[m]) x) -
          (fderiv ℝ ψ (ψ^[m] x)).comp (fderiv ℝ (ψ^[m]) x) =
          (fderiv ℝ φ (φ^[m] x)).comp (fderiv ℝ (φ^[m]) x - fderiv ℝ (ψ^[m]) x) +
            (fderiv ℝ φ (φ^[m] x) - fderiv ℝ ψ (ψ^[m] x)).comp (fderiv ℝ (ψ^[m]) x) by
        rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]; abel]
    have hDψm_le : ‖fderiv ℝ (ψ^[m]) x‖ ≤ Real.exp (Λ * ΔT) :=
      (norm_fderiv_iterate_le_pow_on hψ (Real.exp_nonneg _) hDψ hψm').trans <| by
        rw [← Real.exp_nat_mul, show (m : ℝ) * (Λ * Δt_g) = Λ * ((m : ℝ) * Δt_g) by ring]
        exact hexp_m
    have hdiff_D : ‖fderiv ℝ φ (φ^[m] x) - fderiv ℝ ψ (ψ^[m] x)‖ ≤
        (C₁ + M₂ * ΔT * Real.exp (Λ * ΔT) * C₀) * Δt_g ^ (p + 1) := by
      rw [show fderiv ℝ φ (φ^[m] x) - fderiv ℝ ψ (ψ^[m] x) =
        (fderiv ℝ φ (ψ^[m] x) - fderiv ℝ ψ (ψ^[m] x)) +
          (fderiv ℝ φ (φ^[m] x) - fderiv ℝ φ (ψ^[m] x)) by abel]
      exact (((norm_add_le _ _).trans (add_le_add (hLoc₁ _ (hψ_mem m hm))
        (hLipDφ _ (hφ_mem m hm) _ (hψ_mem m hm)))).trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left htraj_m (mul_nonneg hM₂ hΔt.le)))).trans_eq
        (by rw [pow_succ]; ring)
    exact (norm_add_le _ _).trans (add_le_add
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hDφ _ (hφ_mem m hm)) (norm_nonneg _)))
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul hdiff_D hDψm_le (norm_nonneg _) (by positivity)).trans_eq (by ring))))
  refine (affine_rec_le_mul_pow_local
    (u := fun m ↦ ‖fderiv ℝ (φ^[m]) x - fderiv ℝ (ψ^[m]) x‖)
    hq₁ (by positivity) (by simp) hrec le_rfl).trans_eq ?_
  dsimp [B₁]
  rw [← Real.exp_nat_mul, show (n_g : ℝ) * (Λ * Δt_g) = Λ * ΔT by rw [hΔT]; ring, pow_succ,
    show Real.exp (2 * Λ * ΔT) = Real.exp (Λ * ΔT) * Real.exp (Λ * ΔT) by
      rw [← Real.exp_add]; ring_nf, hΔT]; ring

/-- Convex-domain substep `C¹` Lipschitz accumulation theorem on convex `D₀, D₁`. -/
theorem norm_iterate_sub_lipschitz_of_fderiv_on {φ ψ : E → E} {D₀ D₁ : Set E}
    (hD₀ : Convex ℝ D₀) (hD₁ : Convex ℝ D₁)
    (hφ : ∀ y ∈ D₁, DifferentiableAt ℝ φ y) (hψ : ∀ y ∈ D₁, DifferentiableAt ℝ ψ y)
    {Λ M₂ C₀ C₁ Δt_g ΔT : ℝ} {n_g p : ℕ}
    (hΛ : 0 ≤ Λ) (hM₂ : 0 ≤ M₂) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hΔt : 0 < Δt_g) (hn_g : 1 ≤ n_g) (hΔT : ΔT = (n_g : ℝ) * Δt_g)
    (hDφ : ∀ y ∈ D₁, ‖fderiv ℝ φ y‖ ≤ Real.exp (Λ * Δt_g))
    (hDψ : ∀ y ∈ D₁, ‖fderiv ℝ ψ y‖ ≤ Real.exp (Λ * Δt_g))
    (hLipDφ : ∀ y ∈ D₁, ∀ z ∈ D₁, ‖fderiv ℝ φ y - fderiv ℝ φ z‖ ≤ M₂ * Δt_g * ‖y - z‖)
    (hLoc₀ : ∀ y ∈ D₁, ‖φ y - ψ y‖ ≤ C₀ * Δt_g ^ (p + 1))
    (hLoc₁ : ∀ y ∈ D₁, ‖fderiv ℝ φ y - fderiv ℝ ψ y‖ ≤ C₁ * Δt_g ^ (p + 1))
    (hφ_mem : ∀ z ∈ D₀, ∀ m < n_g, φ^[m] z ∈ D₁)
    (hψ_mem : ∀ z ∈ D₀, ∀ m < n_g, ψ^[m] z ∈ D₁)
    {u w : E} (hu : u ∈ D₀) (hw : w ∈ D₀) :
    ‖(φ^[n_g] u - ψ^[n_g] u) - (φ^[n_g] w - ψ^[n_g] w)‖ ≤
      (Real.exp (2 * Λ * ΔT) * (C₁ + M₂ * ΔT * Real.exp (Λ * ΔT) * C₀)) *
        ΔT * Δt_g ^ p * ‖u - w‖ := by
  have hdφ := fun z hz ↦ differentiableAt_iterate_of_mem hφ (hφ_mem z hz)
  have hdψ := fun z hz ↦ differentiableAt_iterate_of_mem hψ (hψ_mem z hz)
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun z ↦ φ^[n_g] z - ψ^[n_g] z)
    (fun z hz ↦ (hdφ z hz).sub (hdψ z hz)) (fun z hz ↦ ?_) hD₀ hw hu
  rw [fderiv_fun_sub (hdφ z hz) (hdψ z hz)]
  exact norm_fderiv_iterate_sub_le_on hD₁ hφ hψ hΛ hM₂ hC₀ hC₁ hΔt hn_g hΔT hDφ hDψ hLipDφ
    hLoc₀ hLoc₁ (hφ_mem z hz) (hψ_mem z hz)

/-- Convex-domain exponential Lipschitz bound for `n_g` substeps of a `C¹` pusher `ψ`. -/
theorem norm_iterate_sub_le_exp_of_fderiv_on {ψ : E → E} {D₀ D₁ : Set E}
    (hD₀ : Convex ℝ D₀) (hψ : ∀ y ∈ D₁, DifferentiableAt ℝ ψ y)
    {Λ Δt_g ΔT : ℝ} {n_g : ℕ} (hΔT : ΔT = (n_g : ℝ) * Δt_g)
    (hDψ : ∀ y ∈ D₁, ‖fderiv ℝ ψ y‖ ≤ Real.exp (Λ * Δt_g))
    (hψ_mem : ∀ z ∈ D₀, ∀ m < n_g, ψ^[m] z ∈ D₁) {u w : E} (hu : u ∈ D₀) (hw : w ∈ D₀) :
    ‖ψ^[n_g] u - ψ^[n_g] w‖ ≤ Real.exp (Λ * ΔT) * ‖u - w‖ := by
  refine Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ differentiableAt_iterate_of_mem hψ (hψ_mem z hz)) (fun z hz ↦ ?_) hD₀ hw hu
  refine (norm_fderiv_iterate_le_pow_on hψ (Real.exp_nonneg _) hDψ (hψ_mem z hz)).trans_eq ?_
  rw [← Real.exp_nat_mul, hΔT]; ring_nf
end ConvexSubstepAccum

/-! ### 3. Coarse-Spatial Exact Flow & Lemma 5.1 Spatial Defect Bridge -/

private lemma contDiff_particleConfig_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N_p : ℕ} {n : WithTop ℕ∞} {f : E → ParticleConfig3D N_p}
    (h : ∀ (i : Fin N_p) (d : Fin 3), ContDiff ℝ n (fun z ↦ f z i d)) : ContDiff ℝ n f := by
  rw [show f = fun z ↦ (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3))).symm
        (fun i ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun d ↦ f z i d)) by ext z i d; rfl]
  exact (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3))).symm.contDiff.comp (contDiff_pi.mpr fun i ↦
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun d ↦ h i d))

/-- `C¹` regularity of `lorentzPhaseVectorField` whenever `E_self` and `E_ext` are `C¹`. -/
theorem contDiff_one_lorentzPhaseVectorField {N_p : ℕ} (q_e m_e : ℝ)
    {E_self : ParticleConfig3D N_p → ParticleConfig3D N_p} (hself : ContDiff ℝ 1 E_self)
    {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hext : ContDiff ℝ 1 E_ext)
    (B_ext : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ 1 (lorentzPhaseVectorField q_e m_e E_self E_ext B_ext) := by
  have hpos : ContDiff ℝ 1 (fun u : PhaseSpace3D N_p ↦ phasePos u) :=
    (funext fun u ↦ (phasePosCLM_apply u).symm) ▸ (phasePosCLM N_p).contDiff
  have hvel : ContDiff ℝ 1 (fun u : PhaseSpace3D N_p ↦ phaseVel u) :=
    (funext fun u ↦ (phaseVelCLM_apply u).symm) ▸ (phaseVelCLM N_p).contDiff
  rw [show lorentzPhaseVectorField q_e m_e E_self E_ext B_ext =
      fun u ↦ mkPhaseStateCLM N_p (phaseVel u, toLp 2 fun i ↦ VlasovPoisson.lorentzAccel q_e m_e
        (E_self (phasePos u) i + E_ext (phasePos u i)) B_ext (phaseVel u i)) from
    funext fun u ↦ by rw [lorentzPhaseVectorField_def, mkPhaseStateCLM_apply]]
  refine (mkPhaseStateCLM N_p).contDiff.comp (hvel.prodMk (contDiff_particleConfig_local fun i d ↦
    ?_))
  have hproj_i : ContDiff ℝ 1 (fun x : ParticleConfig3D N_p ↦ x i) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3)) i).contDiff
  exact (EuclideanSpace.proj (𝕜 := ℝ) d).contDiff.comp
    ((funext fun _ ↦ (VlasovPoisson.lorentzAccel_def ..).symm) ▸
      (contDiff_const (c := q_e / m_e)).smul
        (((hproj_i.comp (hself.comp hpos)).add (hext.comp (hproj_i.comp hpos))).add
          ((VlasovPoisson.contDiff_euclidCross.of_le le_top).comp
            ((hproj_i.comp hvel).prodMk (contDiff_const (c := B_ext))))))

section CoarseSpatialFlow
variable {N N_p : ℕ} (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (q_e m_e : ℝ)

section CoarseSpatialDefs
variable (P_h : ParticleConfig3D N_p → Matrix (Mode3D N) (Fin N_p) ℂ)

/-- Coarse-spatial electrostatic field `E_h(x) = matrixElectrostaticField wavevec q_e (P_h x)`. -/
noncomputable def coarseSpatialElectrostaticField (x : ParticleConfig3D N_p) :
    ParticleConfig3D N_p := matrixElectrostaticField wavevec q_e (P_h x)
/-- Definitional unfolding of `coarseSpatialElectrostaticField`. -/
lemma coarseSpatialElectrostaticField_def (x : ParticleConfig3D N_p) :
    coarseSpatialElectrostaticField wavevec q_e P_h x =
      matrixElectrostaticField wavevec q_e (P_h x) := by rfl
/-- Coordinatewise evaluation of `coarseSpatialElectrostaticField`. -/
@[simp, grind =] lemma coarseSpatialElectrostaticField_apply (x : ParticleConfig3D N_p)
    (i : Fin N_p) (d : Fin 3) :
    coarseSpatialElectrostaticField wavevec q_e P_h x i d =
      ((((P_h x)ᴴ * poissonFourierMatrix wavevec d * P_h x) *ᵥ (fun _ ↦ (q_e : ℂ))) i).re := by
  rw [coarseSpatialElectrostaticField_def, matrixElectrostaticField_apply]

variable (E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
  (B_ext : EuclideanSpace ℝ (Fin 3))

/-- Phase-space Newton–Lorentz vector field driven by `coarseSpatialElectrostaticField`. -/
noncomputable def coarseSpatialPhaseVectorField (u : PhaseSpace3D N_p) : PhaseSpace3D N_p :=
  lorentzPhaseVectorField q_e m_e (coarseSpatialElectrostaticField wavevec q_e P_h) E_ext B_ext u
/-- Definitional unfolding of `coarseSpatialPhaseVectorField`. -/
lemma coarseSpatialPhaseVectorField_def (u : PhaseSpace3D N_p) :
    coarseSpatialPhaseVectorField wavevec q_e m_e P_h E_ext B_ext u =
      lorentzPhaseVectorField q_e m_e
        (coarseSpatialElectrostaticField wavevec q_e P_h) E_ext B_ext u := by rfl
/-- Position component of `coarseSpatialPhaseVectorField`. -/
@[simp, grind =] lemma phasePos_coarseSpatialPhaseVectorField (u : PhaseSpace3D N_p) :
    phasePos (coarseSpatialPhaseVectorField wavevec q_e m_e P_h E_ext B_ext u) = phaseVel u := by
  rw [coarseSpatialPhaseVectorField_def, phasePos_lorentzPhaseVectorField]
/-- Velocity component of `coarseSpatialPhaseVectorField` on particle `i`. -/
@[simp, grind =] lemma phaseVel_coarseSpatialPhaseVectorField_apply (u : PhaseSpace3D N_p)
    (i : Fin N_p) :
    phaseVel (coarseSpatialPhaseVectorField wavevec q_e m_e P_h E_ext B_ext u) i =
      VlasovPoisson.lorentzAccel q_e m_e
        (coarseSpatialElectrostaticField wavevec q_e P_h (phasePos u) i + E_ext (phasePos u i))
        B_ext (phaseVel u i) := by
  rw [coarseSpatialPhaseVectorField_def, phaseVel_lorentzPhaseVectorField_apply]
end CoarseSpatialDefs

/-- Entrywise `C¹` regularity of `P_h` implies `C¹` of `coarseSpatialElectrostaticField`. -/
theorem contDiff_one_coarseSpatialElectrostaticField
    {P_h : ParticleConfig3D N_p → Matrix (Mode3D N) (Fin N_p) ℂ}
    (hPh : ∀ l j, ContDiff ℝ 1 (fun x : ParticleConfig3D N_p ↦ P_h x l j)) :
    ContDiff ℝ 1 (coarseSpatialElectrostaticField wavevec q_e P_h) := by
  refine contDiff_particleConfig_local fun i d ↦ ?_
  rw [show (fun x : ParticleConfig3D N_p ↦
        coarseSpatialElectrostaticField wavevec q_e P_h x i d) =
      fun x ↦ q_e * ∑ l : Mode3D N,
        (star (P_h x l i) * poissonFourierEntry (wavevec l) d * ∑ j : Fin N_p, P_h x l j).re by
    ext x
    rw [coarseSpatialElectrostaticField_apply, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    have hterm : ∀ l : Mode3D N, (P_h x)ᴴ i l * ((poissonFourierMatrix wavevec d *ᵥ
          (P_h x *ᵥ fun _ : Fin N_p ↦ (q_e : ℂ))) l) = (q_e : ℂ) * (star (P_h x l i) *
            poissonFourierEntry (wavevec l) d * ∑ j : Fin N_p, P_h x l j) := fun l ↦ by
      rw [Matrix.conjTranspose_apply, poissonFourierMatrix_def, Matrix.mulVec_diagonal,
        show (P_h x *ᵥ fun _ : Fin N_p ↦ (q_e : ℂ)) l = (q_e : ℂ) * ∑ j : Fin N_p, P_h x l j by
          simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul]; ring]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]]
  exact (contDiff_const (c := q_e)).mul (ContDiff.sum fun l _ ↦ Complex.reCLM.contDiff.comp
    (((Complex.conjCLE.contDiff.comp (hPh l i)).mul
      (contDiff_const (c := poissonFourierEntry (wavevec l) d))).mul
      (ContDiff.sum fun j _ ↦ hPh l j)))

/-- Global Lipschitz continuity of `coarseSpatialPhaseVectorField`. -/
theorem lipschitzWith_coarseSpatialPhaseVectorField
    {P_h : ParticleConfig3D N_p → Matrix (Mode3D N) (Fin N_p) ℂ} {K_h : ℝ≥0}
    (hEh : LipschitzWith K_h (coarseSpatialElectrostaticField wavevec q_e P_h))
    {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {K_ext : ℝ≥0}
    (hext : LipschitzWith K_ext E_ext) (B_ext : EuclideanSpace ℝ (Fin 3)) :
    LipschitzWith (lorentzPhaseLipschitzConst q_e m_e K_h K_ext B_ext)
      (coarseSpatialPhaseVectorField wavevec q_e m_e P_h E_ext B_ext) :=
  lipschitzWith_lorentzPhaseVectorField q_e m_e hEh hext B_ext

/-- `C¹` regularity of `coarseSpatialPhaseVectorField`. -/
theorem contDiff_one_coarseSpatialPhaseVectorField
    {P_h : ParticleConfig3D N_p → Matrix (Mode3D N) (Fin N_p) ℂ}
    (hPh : ∀ l j, ContDiff ℝ 1 (fun x : ParticleConfig3D N_p ↦ P_h x l j))
    {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hext : ContDiff ℝ 1 E_ext)
    (B_ext : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ 1 (coarseSpatialPhaseVectorField wavevec q_e m_e P_h E_ext B_ext) :=
  contDiff_one_lorentzPhaseVectorField q_e m_e
    (contDiff_one_coarseSpatialElectrostaticField wavevec q_e hPh) hext B_ext

section CoarseSpatialExactProp
variable {P_h : ParticleConfig3D N_p → Matrix (Mode3D N) (Fin N_p) ℂ} {K_h : ℝ≥0}
  (hEh : LipschitzWith K_h (coarseSpatialElectrostaticField wavevec q_e P_h))
  {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {K_ext : ℝ≥0}
  (hext : LipschitzWith K_ext E_ext) (B_ext : EuclideanSpace ℝ (Fin 3))

/-- Intermediate exact-in-time, coarse-in-space slice propagator `H(ΔT, u)` via
`TauCeti.flowOfLipschitz`. -/
noncomputable def coarseSpatialExactPropagator (ΔT : ℝ) (u : PhaseSpace3D N_p) :
    PhaseSpace3D N_p :=
  TauCeti.flowOfLipschitz (coarseSpatialPhaseVectorField wavevec q_e m_e P_h E_ext B_ext)
    (lipschitzWith_coarseSpatialPhaseVectorField wavevec q_e m_e hEh hext B_ext) ΔT u
/-- Definitional unfolding of `coarseSpatialExactPropagator`. -/
lemma coarseSpatialExactPropagator_def (ΔT : ℝ) (u : PhaseSpace3D N_p) :
    coarseSpatialExactPropagator wavevec q_e m_e hEh hext B_ext ΔT u =
      TauCeti.flowOfLipschitz (coarseSpatialPhaseVectorField wavevec q_e m_e P_h E_ext B_ext)
        (lipschitzWith_coarseSpatialPhaseVectorField wavevec q_e m_e hEh hext B_ext) ΔT u := by
  rfl
/-- Zero-time identity for `coarseSpatialExactPropagator`. -/
@[simp, grind =] lemma coarseSpatialExactPropagator_zero (u : PhaseSpace3D N_p) :
    coarseSpatialExactPropagator wavevec q_e m_e hEh hext B_ext 0 u = u := by
  rw [coarseSpatialExactPropagator_def, Flow.map_zero_apply]
/-- Semigroup law for `coarseSpatialExactPropagator`. -/
lemma coarseSpatialExactPropagator_add (t₁ t₂ : ℝ) (u : PhaseSpace3D N_p) :
    coarseSpatialExactPropagator wavevec q_e m_e hEh hext B_ext (t₁ + t₂) u =
      coarseSpatialExactPropagator wavevec q_e m_e hEh hext B_ext t₁
        (coarseSpatialExactPropagator wavevec q_e m_e hEh hext B_ext t₂ u) := by
  simp_rw [coarseSpatialExactPropagator_def]; exact Flow.map_add _ t₁ t₂ u
/-- Substep iteration law for `coarseSpatialExactPropagator`: `n_g` steps of `Δt_g` equal `ΔT`. -/
theorem coarseSpatialExactPropagator_iterate (Δt_g : ℝ) (n_g : ℕ) (u : PhaseSpace3D N_p) :
    (coarseSpatialExactPropagator wavevec q_e m_e hEh hext B_ext Δt_g)^[n_g] u =
      coarseSpatialExactPropagator wavevec q_e m_e hEh hext B_ext ((n_g : ℝ) * Δt_g) u := by
  induction n_g with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, ← coarseSpatialExactPropagator_add]; congr 1; push_cast
    ring
end CoarseSpatialExactProp
end CoarseSpatialFlow

/-- Difference norm between two `lorentzPhaseVectorField`s differing only in `E₁`, `E₂`. -/
theorem norm_lorentzPhaseVectorField_sub_eq {N_p : ℕ} (q_e m_e : ℝ)
    (E₁ E₂ : ParticleConfig3D N_p → ParticleConfig3D N_p)
    (E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (B_ext : EuclideanSpace ℝ (Fin 3)) (u : PhaseSpace3D N_p) :
    ‖lorentzPhaseVectorField q_e m_e E₁ E_ext B_ext u -
        lorentzPhaseVectorField q_e m_e E₂ E_ext B_ext u‖ =
      |q_e| / |m_e| * ‖E₁ (phasePos u) - E₂ (phasePos u)‖ := by
  set dV := lorentzPhaseVectorField q_e m_e E₁ E_ext B_ext u -
    lorentzPhaseVectorField q_e m_e E₂ E_ext B_ext u
  have hvel : phaseVel dV = (q_e / m_e) • (E₁ (phasePos u) - E₂ (phasePos u)) := by
    ext i d; simp only [dV, phaseVel_sub, PiLp.sub_apply, phaseVel_lorentzPhaseVectorField_apply,
      VlasovPoisson.lorentzAccel_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp <| by
    rw [norm_sq_phaseState dV, show phasePos dV = 0 by simp [dV], norm_zero, zero_pow two_ne_zero,
      zero_add, hvel, norm_smul, Real.norm_eq_abs, abs_div]

/-- Fréchet-derivative perturbation bound between two `lorentzPhaseVectorField`s differing only in
their self-consistent electrostatic fields `E₁` and `E₂`. -/
theorem norm_fderiv_lorentzPhaseVectorField_sub_self_le {N_p : ℕ} (q_e m_e : ℝ)
    {E₁ E₂ : ParticleConfig3D N_p → ParticleConfig3D N_p}
    (hE₁ : ContDiff ℝ 1 E₁) (hE₂ : ContDiff ℝ 1 E₂)
    {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hext : ContDiff ℝ 1 E_ext)
    (B_ext : EuclideanSpace ℝ (Fin 3)) (u : PhaseSpace3D N_p) :
    ‖fderiv ℝ (lorentzPhaseVectorField q_e m_e E₁ E_ext B_ext) u -
        fderiv ℝ (lorentzPhaseVectorField q_e m_e E₂ E_ext B_ext) u‖ ≤
      |q_e| / |m_e| * ‖fderiv ℝ E₁ (phasePos u) - fderiv ℝ E₂ (phasePos u)‖ := by
  let inrP : ParticleConfig3D N_p →L[ℝ] PhaseSpace3D N_p :=
    (mkPhaseStateCLM N_p).comp (ContinuousLinearMap.inr ℝ _ _)
  have hinr_norm : ∀ z : ParticleConfig3D N_p, ‖inrP z‖ = ‖z‖ := fun z ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by simpa [inrP] using norm_sq_phaseState (inrP z))
  have hhas : HasFDerivAt (fun z ↦ lorentzPhaseVectorField q_e m_e E₁ E_ext B_ext z -
      lorentzPhaseVectorField q_e m_e E₂ E_ext B_ext z) (inrP.comp ((q_e / m_e) •
        ((fderiv ℝ E₁ (phasePos u) - fderiv ℝ E₂ (phasePos u)).comp (phasePosCLM N_p)))) u := by
    rw [show (fun z ↦ lorentzPhaseVectorField q_e m_e E₁ E_ext B_ext z -
        lorentzPhaseVectorField q_e m_e E₂ E_ext B_ext z) =
        fun z ↦ inrP ((q_e / m_e) • (E₁ (phasePosCLM N_p z) - E₂ (phasePosCLM N_p z))) by
      ext z : 1; refine phaseState_ext (by simp [inrP]) ?_; ext i d
      simp only [inrP, phaseVel_sub, PiLp.sub_apply, phaseVel_lorentzPhaseVectorField_apply,
        VlasovPoisson.lorentzAccel_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply, mkPhaseStateCLM_apply, phaseVel_mkPhaseState,
        phasePosCLM_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring]
    exact (inrP.hasFDerivAt.comp u ((((hE₁.differentiable one_ne_zero _).hasFDerivAt.sub
      (hE₂.differentiable one_ne_zero _).hasFDerivAt).comp u
        (phasePosCLM N_p).hasFDerivAt).const_smul (q_e / m_e))).congr_fderiv (by ext h; simp)
  rw [← fderiv_fun_sub
    ((contDiff_one_lorentzPhaseVectorField q_e m_e hE₁ hext B_ext).differentiable one_ne_zero u)
    ((contDiff_one_lorentzPhaseVectorField q_e m_e hE₂ hext B_ext).differentiable one_ne_zero u),
    hhas.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, smul_apply, hinr_norm, norm_smul, Real.norm_eq_abs,
    abs_div, phasePosCLM_apply]
  exact (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left (by simpa using norm_phasePos_sub_le h 0) (norm_nonneg _)))
    (by positivity)).trans_eq (by ring)

/-- Explicit global Lipschitz constant for `fderiv ℝ (pifPhaseVectorField ...)`. -/
noncomputable def pifPhaseDerivLipschitzConst {N : ℕ} (N_p : ℕ) (L q_e m_e : ℝ)
    (S_k : Mode3D N → ℂ) (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (L_ext : ℝ) : ℝ :=
  |q_e| / |m_e| * (4 * Real.sqrt (3 * ((N_p : ℝ) ^ 3)) * |q_e| *
    (∑ l : Mode3D N, ∑ d : Fin 3, ‖poissonFourierEntry (wavevec l) d‖) *
    ((L ^ 3)⁻¹ * (⨆ l : Mode3D N, ‖S_k l‖) ^ 2 * (⨆ l : Mode3D N, ‖wavevec l‖) ^ 2) + L_ext)
/-- Definitional unfolding of `pifPhaseDerivLipschitzConst`. -/
lemma pifPhaseDerivLipschitzConst_def {N : ℕ} (N_p : ℕ) (L q_e m_e : ℝ)
    (S_k : Mode3D N → ℂ) (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (L_ext : ℝ) :
    pifPhaseDerivLipschitzConst N_p L q_e m_e S_k wavevec L_ext =
      |q_e| / |m_e| * (4 * Real.sqrt (3 * ((N_p : ℝ) ^ 3)) * |q_e| *
        (∑ l : Mode3D N, ∑ d : Fin 3, ‖poissonFourierEntry (wavevec l) d‖) *
        ((L ^ 3)⁻¹ * (⨆ l : Mode3D N, ‖S_k l‖) ^ 2 * (⨆ l : Mode3D N, ‖wavevec l‖) ^ 2) +
        L_ext) := by rfl

/-- Slice-level derivative Lipschitz constant `M₂` for `coarseSpatialExactPropagator`. -/
noncomputable def coarseSpatialFlowDerivLipConst (q_e m_e : ℝ) (K_h K_ext : ℝ≥0)
    (L_Eh L_ext : ℝ) (B_ext : EuclideanSpace ℝ (Fin 3)) (ΔT : ℝ) : ℝ :=
  |q_e| / |m_e| * (L_Eh + L_ext) *
    Real.exp (3 * (lorentzPhaseLipschitzConst q_e m_e K_h K_ext B_ext : ℝ) * ΔT)
/-- Definitional unfolding of `coarseSpatialFlowDerivLipConst`. -/
lemma coarseSpatialFlowDerivLipConst_def (q_e m_e : ℝ) (K_h K_ext : ℝ≥0)
    (L_Eh L_ext : ℝ) (B_ext : EuclideanSpace ℝ (Fin 3)) (ΔT : ℝ) :
    coarseSpatialFlowDerivLipConst q_e m_e K_h K_ext L_Eh L_ext B_ext ΔT =
      |q_e| / |m_e| * (L_Eh + L_ext) *
        Real.exp (3 * (lorentzPhaseLipschitzConst q_e m_e K_h K_ext B_ext : ℝ) * ΔT) := by rfl

/-- Explicit temporal defect constant `C_time = exp(2 Λ ΔT) * (C₁ + M₂ ΔT exp(Λ ΔT) C₀)`. -/
noncomputable def temporalDefectConst (Λ M₂ C₀ C₁ ΔT : ℝ) : ℝ :=
  Real.exp (2 * Λ * ΔT) * (C₁ + M₂ * ΔT * Real.exp (Λ * ΔT) * C₀)
/-- Definitional unfolding of `temporalDefectConst`. -/
lemma temporalDefectConst_def (Λ M₂ C₀ C₁ ΔT : ℝ) :
    temporalDefectConst Λ M₂ C₀ C₁ ΔT =
      Real.exp (2 * Λ * ΔT) * (C₁ + M₂ * ΔT * Real.exp (Λ * ΔT) * C₀) := by rfl

/-- Mesh spacing `h = L / N` on a cubic periodic domain `[0, L]^3` with `N` cells per axis. -/
noncomputable def picMeshSize (L : ℝ) (N : ℕ) : ℝ := L / (N : ℝ)
/-- Definitional unfolding of `picMeshSize`. -/
lemma picMeshSize_def (L : ℝ) (N : ℕ) : picMeshSize L N = L / (N : ℝ) := by rfl

/-- Number of particles per 3D Fourier mode or grid cell `P_c = N_p / N_g = N_p / N^3`. -/
noncomputable def particlesPerCell (N N_p : ℕ) : ℝ :=
  (N_p : ℝ) / (Fintype.card (Mode3D N) : ℝ)
/-- Definitional unfolding of `particlesPerCell`. -/
lemma particlesPerCell_def (N N_p : ℕ) :
    particlesPerCell N N_p = (N_p : ℝ) / (Fintype.card (Mode3D N) : ℝ) := by rfl
/-- Explicit `N_p / N^3` formula for `particlesPerCell`, matching `N_g = N_m = N^3`. -/
theorem particlesPerCell_eq_div_cube (N N_p : ℕ) :
    particlesPerCell N N_p = (N_p : ℝ) / (N : ℝ) ^ 3 := by
  rw [particlesPerCell_def, card_mode3D]; push_cast; rfl

section SpatialDefectScaleDefs
open scoped Matrix.Norms.L2Operator

/-- Explicit Lemma 5.1 spatial defect multiplier `γ_space` mapping a uniform matrix and
matrix-derivative bound `δ` to a Lipschitz constant for
`pifExactPropagator - coarseSpatialExactPropagator`. -/
noncomputable def spatialDefectScale {N : ℕ} (N_p : ℕ) (L q_e m_e : ℝ)
    (S_k : Mode3D N → ℂ) (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    (K_h K_ext : ℝ≥0) (L_ext : ℝ) (B_ext : EuclideanSpace ℝ (Fin 3))
    (B_Ph D_Ph ΔT : ℝ) : ℝ :=
  ΔT * Real.exp (((pifPhaseLipschitzConst N_p L q_e m_e S_k wavevec K_ext B_ext : ℝ) +
      (lorentzPhaseLipschitzConst q_e m_e K_h K_ext B_ext : ℝ)) * ΔT) *
    (|q_e| / |m_e| * (2 * Real.sqrt (3 * ((N_p : ℝ) ^ 3)) * |q_e| *
        (∑ l : Mode3D N, ∑ d : Fin 3, ‖poissonFourierEntry (wavevec l) d‖) *
        ((Real.sqrt (L ^ 3))⁻¹ * (⨆ l : Mode3D N, ‖S_k l‖) + D_Ph)) +
      pifPhaseDerivLipschitzConst N_p L q_e m_e S_k wavevec L_ext * ΔT *
        Real.exp ((pifPhaseLipschitzConst N_p L q_e m_e S_k wavevec K_ext B_ext : ℝ) * ΔT) *
        (|q_e| / |m_e| * (Real.sqrt (3 * (N_p : ℝ)) * |q_e| *
          (∑ d : Fin 3, ‖poissonFourierMatrix wavevec d‖) *
          (Real.sqrt ((N_p : ℝ) / L ^ 3 * ∑ l : Mode3D N, ‖S_k l‖ ^ 2) + B_Ph))))
/-- Definitional unfolding of `spatialDefectScale`. -/
lemma spatialDefectScale_def {N : ℕ} (N_p : ℕ) (L q_e m_e : ℝ)
    (S_k : Mode3D N → ℂ) (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    (K_h K_ext : ℝ≥0) (L_ext : ℝ) (B_ext : EuclideanSpace ℝ (Fin 3))
    (B_Ph D_Ph ΔT : ℝ) :
    spatialDefectScale N_p L q_e m_e S_k wavevec K_h K_ext L_ext B_ext B_Ph D_Ph ΔT =
      ΔT * Real.exp (((pifPhaseLipschitzConst N_p L q_e m_e S_k wavevec K_ext B_ext : ℝ) +
          (lorentzPhaseLipschitzConst q_e m_e K_h K_ext B_ext : ℝ)) * ΔT) *
        (|q_e| / |m_e| * (2 * Real.sqrt (3 * ((N_p : ℝ) ^ 3)) * |q_e| *
            (∑ l : Mode3D N, ∑ d : Fin 3, ‖poissonFourierEntry (wavevec l) d‖) *
            ((Real.sqrt (L ^ 3))⁻¹ * (⨆ l : Mode3D N, ‖S_k l‖) + D_Ph)) +
          pifPhaseDerivLipschitzConst N_p L q_e m_e S_k wavevec L_ext * ΔT *
            Real.exp ((pifPhaseLipschitzConst N_p L q_e m_e S_k wavevec K_ext B_ext : ℝ) * ΔT) *
            (|q_e| / |m_e| * (Real.sqrt (3 * (N_p : ℝ)) * |q_e| *
              (∑ d : Fin 3, ‖poissonFourierMatrix wavevec d‖) *
              (Real.sqrt ((N_p : ℝ) / L ^ 3 * ∑ l : Mode3D N, ‖S_k l‖ ^ 2) + B_Ph)))) := by rfl

/-- Every entry of a complex matrix is bounded in modulus by its `ℓ² → ℓ²` operator norm. -/
theorem norm_matrix_apply_le_l2_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ := by
  classical
  let e : EuclideanSpace ℂ n := EuclideanSpace.single j (1 : ℂ)
  let w : EuclideanSpace ℂ m := (EuclideanSpace.equiv m ℂ).symm (A *ᵥ e.ofLp)
  have hwi : w i = A i j := by
    change (A *ᵥ e.ofLp) i = A i j; simp [Matrix.mulVec, dotProduct, e]
  exact hwi ▸ (PiLp.norm_apply_le w i).trans ((A.l2_opNorm_mulVec e).trans_eq (by simp [e]))
end SpatialDefectScaleDefs

private lemma differentiableAt_nudftMatrix_entry {N N_p : ℕ} (L : ℝ) (S_k : Mode3D N → ℂ)
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (x : ParticleConfig3D N_p)
    (l : Mode3D N) (j : Fin N_p) :
    DifferentiableAt ℝ (fun y : ParticleConfig3D N_p ↦
      nudftMatrix L S_k wavevec (fun r ↦ y r) l j) x := by
  rw [show (fun y : ParticleConfig3D N_p ↦ nudftMatrix L S_k wavevec (fun r ↦ y r) l j) =
      fun y ↦ ((Real.sqrt (L ^ 3) : ℂ)⁻¹ * S_k l) *
        Complex.exp (-Complex.I * ((⟪wavevec l, y j⟫_ℝ : ℝ) : ℂ)) from
    funext fun y ↦ nudftMatrix_apply L S_k wavevec (fun r ↦ y r) l j]
  exact (differentiableAt_const _).mul (((differentiableAt_const (-Complex.I)).mul
    ((Complex.ofRealCLM.differentiableAt).comp x ((innerSL ℝ (wavevec l)).comp
      (PiLp.proj (p := 2) (𝕜 := ℝ)
        (β := fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3)) j)).differentiableAt)).cexp)

section PifBridgeSetup

open scoped Matrix.Norms.L2Operator

variable {N N_p : ℕ} (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (q_e m_e : ℝ)
  {P_h : ParticleConfig3D N_p → Matrix (Mode3D N) (Fin N_p) ℂ} {K_h : ℝ≥0}
  (hEh : LipschitzWith K_h (coarseSpatialElectrostaticField wavevec q_e P_h))
  (hPh_c1 : ∀ l j, ContDiff ℝ 1 (fun x : ParticleConfig3D N_p ↦ P_h x l j))
  {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {K_ext : ℝ≥0}
  (hext : LipschitzWith K_ext E_ext) (hext_c1 : ContDiff ℝ 1 E_ext)
  {L_ext : ℝ} (hL_ext : 0 ≤ L_ext)
  (hlip_ext : ∀ a b : EuclideanSpace ℝ (Fin 3),
    ‖fderiv ℝ E_ext a - fderiv ℝ E_ext b‖ ≤ L_ext * ‖a - b‖)
  (B_ext : EuclideanSpace ℝ (Fin 3)) {ΔT : ℝ}

section CoarseSubstepReg
variable {L_Eh : ℝ} (hLEh : 0 ≤ L_Eh)
  (hlip_DEh : ∀ x y : ParticleConfig3D N_p,
    ‖fderiv ℝ (coarseSpatialElectrostaticField wavevec q_e P_h) x -
      fderiv ℝ (coarseSpatialElectrostaticField wavevec q_e P_h) y‖ ≤ L_Eh * ‖x - y‖)
  {Λ Δt_g : ℝ} {n_g : ℕ}
  (hΛ : (lorentzPhaseLipschitzConst q_e m_e K_h K_ext B_ext : ℝ) ≤ Λ)
  (hΔt : 0 < Δt_g) (hn_g : 1 ≤ n_g) (hΔT : ΔT = (n_g : ℝ) * Δt_g)
include hPh_c1 hext_c1 hL_ext hlip_ext hLEh hlip_DEh hΛ hΔt hn_g hΔT

private lemma coarseSpatialSubstep_regularity :
    let φ := coarseSpatialExactPropagator wavevec q_e m_e hEh hext B_ext Δt_g
    Differentiable ℝ φ ∧
      (∀ z : PhaseSpace3D N_p, ‖fderiv ℝ φ z‖ ≤ Real.exp (Λ * Δt_g)) ∧
      (∀ z₁ z₂ : PhaseSpace3D N_p, ‖fderiv ℝ φ z₁ - fderiv ℝ φ z₂‖ ≤
        coarseSpatialFlowDerivLipConst q_e m_e K_h K_ext L_Eh L_ext B_ext ΔT *
          Δt_g * ‖z₁ - z₂‖) := by
  have hv_lip := lipschitzWith_coarseSpatialPhaseVectorField wavevec q_e m_e hEh hext B_ext
  have hv_c1 := contDiff_one_coarseSpatialPhaseVectorField wavevec q_e m_e hPh_c1 hext_c1 B_ext
  have hdt_le : Δt_g ≤ ΔT := hΔT ▸ le_mul_of_one_le_left hΔt.le (by exact_mod_cast hn_g)
  dsimp only
  rw [show coarseSpatialExactPropagator wavevec q_e m_e hEh hext B_ext Δt_g =
      TauCeti.flowOfLipschitz _ hv_lip Δt_g from
    funext fun u ↦ coarseSpatialExactPropagator_def ..]
  refine ⟨TauCeti.differentiable_flowOfLipschitz_apply hv_lip hv_c1 Δt_g, fun z ↦ ?_,
    fun z₁ z₂ ↦ ?_⟩
  · have h1 := TauCeti.norm_fderiv_flowOfLipschitz_le hv_lip z Δt_g
    rw [abs_of_pos hΔt] at h1
    exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hΛ hΔt.le))
  · have hDf : ∀ z₁ z₂ : PhaseSpace3D N_p,
        ‖fderiv ℝ (coarseSpatialPhaseVectorField wavevec q_e m_e P_h E_ext B_ext) z₁ -
          fderiv ℝ (coarseSpatialPhaseVectorField wavevec q_e m_e P_h E_ext B_ext) z₂‖ ≤
          (|q_e| / |m_e| * (L_Eh + L_ext)) * ‖z₁ - z₂‖ := fun z₁ z₂ ↦ by
      rw [show coarseSpatialPhaseVectorField wavevec q_e m_e P_h E_ext B_ext =
          lorentzPhaseVectorField q_e m_e (coarseSpatialElectrostaticField wavevec q_e P_h)
            E_ext B_ext from funext fun z ↦ coarseSpatialPhaseVectorField_def ..]
      exact norm_fderiv_lorentzPhaseVectorField_sub_le
        ((contDiff_one_coarseSpatialElectrostaticField wavevec q_e hPh_c1).differentiable
          one_ne_zero) hLEh hlip_DEh (hext_c1.differentiable one_ne_zero) hL_ext hlip_ext
        B_ext z₁ z₂
    refine (norm_fderiv_flowOfLipschitz_lipschitz hv_lip hv_c1 hΔt.le hDf z₁ z₂).trans ?_
    rw [coarseSpatialFlowDerivLipConst_def]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdt_le (by positivity))) (by positivity))
      hΔt.le) (norm_nonneg _)
end CoarseSubstepReg

variable {L : ℝ} (hL : 0 < L) (S_k : Mode3D N → ℂ) {B_Ph D_Ph : ℝ} (hD_Ph : 0 ≤ D_Ph)
  (hPh_op : ∀ x : ParticleConfig3D N_p, ‖P_h x‖ ≤ B_Ph)
  (hDPh_le : ∀ (x : ParticleConfig3D N_p) (l : Mode3D N) (j : Fin N_p),
    ‖fderiv ℝ (fun y ↦ P_h y l j) x‖ ≤ D_Ph)

section SpatialBridge
variable (hΔT : 0 ≤ ΔT)
include hPh_c1 hext_c1 hL_ext hlip_ext hD_Ph hPh_op hDPh_le hΔT

/-- **Lemma 5.1 Spatial Propagator Defect Bridge**: derives an explicit global Lipschitz bound
for `pifExactPropagator - coarseSpatialExactPropagator` linearly in `(δ_op, η_mat₀, η_mat₁)` via
Lemma 5.1, `norm_fderiv_matrixElectrostaticField_sub_le`, and variational flow perturbation. -/
theorem norm_pifExactPropagator_sub_coarseSpatialExactPropagator_lipschitz
    {δ_op η_mat₀ η_mat₁ : ℝ} (hδ_op : 0 ≤ δ_op) (hη₀ : 0 ≤ η_mat₀) (hη₁ : 0 ≤ η_mat₁)
    (hP_op_sub : ∀ x : ParticleConfig3D N_p,
      ‖nudftMatrix L S_k wavevec (fun j ↦ x j) - P_h x‖ ≤ δ_op)
    (hP_entry_sub : ∀ (x : ParticleConfig3D N_p) (l : Mode3D N) (j : Fin N_p),
      ‖nudftMatrix L S_k wavevec (fun r ↦ x r) l j - P_h x l j‖ ≤ η_mat₀)
    (hDP_sub : ∀ (x : ParticleConfig3D N_p) (l : Mode3D N) (j : Fin N_p),
      ‖fderiv ℝ (fun y ↦ nudftMatrix L S_k wavevec (fun r ↦ y r) l j) x -
        fderiv ℝ (fun y ↦ P_h y l j) x‖ ≤ η_mat₁)
    (u w : PhaseSpace3D N_p) :
    ‖(pifExactPropagator hL q_e m_e S_k wavevec hext B_ext ΔT u -
          coarseSpatialExactPropagator wavevec q_e m_e hEh hext B_ext ΔT u) -
        (pifExactPropagator hL q_e m_e S_k wavevec hext B_ext ΔT w -
          coarseSpatialExactPropagator wavevec q_e m_e hEh hext B_ext ΔT w)‖ ≤
      (ΔT * Real.exp (((pifPhaseLipschitzConst N_p L q_e m_e S_k wavevec K_ext B_ext : ℝ) +
          (lorentzPhaseLipschitzConst q_e m_e K_h K_ext B_ext : ℝ)) * ΔT) *
        (|q_e| / |m_e| * (2 * Real.sqrt (3 * ((N_p : ℝ) ^ 3)) * |q_e| *
            (∑ l : Mode3D N, ∑ d : Fin 3, ‖poissonFourierEntry (wavevec l) d‖) *
            (((Real.sqrt (L ^ 3))⁻¹ * (⨆ l : Mode3D N, ‖S_k l‖)) * η_mat₁ + D_Ph * η_mat₀)) +
          pifPhaseDerivLipschitzConst N_p L q_e m_e S_k wavevec L_ext * ΔT *
            Real.exp ((pifPhaseLipschitzConst N_p L q_e m_e S_k wavevec K_ext B_ext : ℝ) * ΔT) *
            (|q_e| / |m_e| * (Real.sqrt (3 * (N_p : ℝ)) * |q_e| *
              (∑ d : Fin 3, ‖poissonFourierMatrix wavevec d‖) *
              (Real.sqrt ((N_p : ℝ) / L ^ 3 * ∑ l : Mode3D N, ‖S_k l‖ ^ 2) + B_Ph) * δ_op)))) *
        ‖u - w‖ := by
  have hSL : 0 ≤ ∑ d : Fin 3, ‖poissonFourierMatrix wavevec d‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS_sup_nonneg : 0 ≤ ⨆ l : Mode3D N, ‖S_k l‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hL1_nonneg : 0 ≤ pifPhaseDerivLipschitzConst N_p L q_e m_e S_k wavevec L_ext := by
    rw [pifPhaseDerivLipschitzConst_def]
    have hK : 0 ≤ ⨆ l : Mode3D N, ‖wavevec l‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
    have hW : 0 ≤ ∑ l : Mode3D N, ∑ d : Fin 3, ‖poissonFourierEntry (wavevec l) d‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    positivity
  have hv₁_eq : pifPhaseVectorField (N_p := N_p) L q_e m_e S_k wavevec E_ext B_ext =
      lorentzPhaseVectorField q_e m_e (pifElectrostaticField L q_e S_k wavevec) E_ext B_ext :=
    funext fun z ↦ pifPhaseVectorField_def ..
  have hv₂_eq : coarseSpatialPhaseVectorField (N_p := N_p) wavevec q_e m_e P_h E_ext B_ext =
      lorentzPhaseVectorField q_e m_e (coarseSpatialElectrostaticField wavevec q_e P_h)
        E_ext B_ext := funext fun z ↦ coarseSpatialPhaseVectorField_def ..
  have hv₁_c1 :
      ContDiff ℝ 1 (pifPhaseVectorField (N_p := N_p) L q_e m_e S_k wavevec E_ext B_ext) :=
    hv₁_eq ▸ contDiff_one_lorentzPhaseVectorField q_e m_e
      ((contDiff_pifElectrostaticField L q_e S_k wavevec).of_le le_top) hext_c1 B_ext
  have hDf₁ : ∀ z₁ z₂ : PhaseSpace3D N_p,
      ‖fderiv ℝ (pifPhaseVectorField L q_e m_e S_k wavevec E_ext B_ext) z₁ -
          fderiv ℝ (pifPhaseVectorField L q_e m_e S_k wavevec E_ext B_ext) z₂‖ ≤
        pifPhaseDerivLipschitzConst N_p L q_e m_e S_k wavevec L_ext * ‖z₁ - z₂‖ := fun z₁ z₂ ↦
    pifPhaseDerivLipschitzConst_def .. ▸ norm_fderiv_pifPhaseVectorField_sub_le (N_p := N_p) hL
      q_e m_e S_k wavevec (hext_c1.differentiable one_ne_zero) hL_ext hlip_ext B_ext z₁ z₂
  have hv_sub : ∀ z : PhaseSpace3D N_p,
      ‖pifPhaseVectorField L q_e m_e S_k wavevec E_ext B_ext z -
          coarseSpatialPhaseVectorField wavevec q_e m_e P_h E_ext B_ext z‖ ≤
        |q_e| / |m_e| * (Real.sqrt (3 * (N_p : ℝ)) * |q_e| *
          (∑ d : Fin 3, ‖poissonFourierMatrix wavevec d‖) *
          (Real.sqrt ((N_p : ℝ) / L ^ 3 * ∑ l : Mode3D N, ‖S_k l‖ ^ 2) + B_Ph) * δ_op) :=
    fun z ↦ by
      rw [pifPhaseVectorField_def, coarseSpatialPhaseVectorField_def,
        norm_lorentzPhaseVectorField_sub_eq, pifElectrostaticField_def,
        coarseSpatialElectrostaticField_def]
      refine (mul_le_mul_of_nonneg_left (norm_matrixElectrostaticField_sub_le wavevec q_e _ _)
        (by positivity)).trans ?_
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul (hP_op_sub (phasePos z))
        (add_le_add (l2_opNorm_nudftMatrix_le hL S_k wavevec (fun j ↦ phasePos z j))
          (hPh_op (phasePos z)))
        (by positivity) hδ_op) (show 0 ≤ Real.sqrt (3 * (N_p : ℝ)) * |q_e| *
          ∑ d : Fin 3, ‖poissonFourierMatrix wavevec d‖ by positivity)
      exact (mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using hmul)
        (by positivity)).trans_eq (by ring)
  have hDv_sub : ∀ z : PhaseSpace3D N_p,
      ‖fderiv ℝ (pifPhaseVectorField L q_e m_e S_k wavevec E_ext B_ext) z -
          fderiv ℝ (coarseSpatialPhaseVectorField wavevec q_e m_e P_h E_ext B_ext) z‖ ≤
        |q_e| / |m_e| * (2 * Real.sqrt (3 * ((N_p : ℝ) ^ 3)) * |q_e| *
          (∑ l : Mode3D N, ∑ d : Fin 3, ‖poissonFourierEntry (wavevec l) d‖) *
          (((Real.sqrt (L ^ 3))⁻¹ * (⨆ l : Mode3D N, ‖S_k l‖)) * η_mat₁ + D_Ph * η_mat₀)) :=
    fun z ↦ by
      rw [hv₁_eq, hv₂_eq]
      have hfderiv_mat := norm_fderiv_matrixElectrostaticField_sub_le wavevec q_e
        (P₁ := fun y ↦ nudftMatrix L S_k wavevec (fun r ↦ y r)) (P₂ := P_h) (x := phasePos z)
        (M := (Real.sqrt (L ^ 3))⁻¹ * ⨆ l : Mode3D N, ‖S_k l‖) (D := D_Ph)
        (ε₀ := η_mat₀) (ε₁ := η_mat₁) (by positivity) hD_Ph hη₀ hη₁
        (fun l j ↦ differentiableAt_nudftMatrix_entry L S_k wavevec (phasePos z) l j)
        (fun l j ↦ (hPh_c1 l j).differentiable one_ne_zero (phasePos z))
        (fun l j ↦ by
          rw [nudftMatrix_apply, norm_mul, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _),
            show -Complex.I * ((⟪wavevec l, phasePos z j⟫_ℝ : ℝ) : ℂ) =
              ((-⟪wavevec l, phasePos z j⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact mul_le_mul_of_nonneg_left (le_ciSup
            (f := fun m : Mode3D N ↦ ‖S_k m‖) (Finite.bddAbove_range _) l) (by positivity))
        (fun l j ↦ hP_entry_sub (phasePos z) l j)
        (fun l j ↦ hDPh_le (phasePos z) l j) (fun l j ↦ hDP_sub (phasePos z) l j)
      rw [← (funext fun y ↦ pifElectrostaticField_def .. :
          pifElectrostaticField (N_p := N_p) L q_e S_k wavevec = _),
        ← (funext fun y ↦ coarseSpatialElectrostaticField_def .. :
          coarseSpatialElectrostaticField wavevec q_e P_h = _)] at hfderiv_mat
      exact (norm_fderiv_lorentzPhaseVectorField_sub_self_le q_e m_e
        ((contDiff_pifElectrostaticField L q_e S_k wavevec).of_le le_top)
        (contDiff_one_coarseSpatialElectrostaticField wavevec q_e hPh_c1) hext_c1 B_ext z).trans
          (mul_le_mul_of_nonneg_left hfderiv_mat (by positivity))
  simp_rw [pifExactPropagator_def, coarseSpatialExactPropagator_def]
  exact norm_flowOfLipschitz_sub_lipschitz
    (lipschitzWith_pifPhaseVectorField N_p hL q_e m_e S_k wavevec hext B_ext)
    (lipschitzWith_coarseSpatialPhaseVectorField wavevec q_e m_e hEh hext B_ext)
    hv₁_c1 (contDiff_one_coarseSpatialPhaseVectorField wavevec q_e m_e hPh_c1 hext_c1 B_ext)
    hL1_nonneg hΔT hDf₁ hv_sub hDv_sub u w

/-- Unified Lemma 5.1 spatial defect bridge: whenever `‖P - P_h‖, ‖DP - DP_h‖ ≤ δ`,
`pifExactPropagator - coarseSpatialExactPropagator` has Lipschitz constant
`spatialDefectScale * δ`. -/
theorem norm_pifExactPropagator_sub_coarseSpatialExactPropagator_lipschitz_of_bound {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hP_op_sub : ∀ x : ParticleConfig3D N_p,
      ‖nudftMatrix L S_k wavevec (fun j ↦ x j) - P_h x‖ ≤ δ)
    (hDP_sub : ∀ (x : ParticleConfig3D N_p) (l : Mode3D N) (j : Fin N_p),
      ‖fderiv ℝ (fun y ↦ nudftMatrix L S_k wavevec (fun r ↦ y r) l j) x -
        fderiv ℝ (fun y ↦ P_h y l j) x‖ ≤ δ)
    (u w : PhaseSpace3D N_p) :
    ‖(pifExactPropagator hL q_e m_e S_k wavevec hext B_ext ΔT u -
          coarseSpatialExactPropagator wavevec q_e m_e hEh hext B_ext ΔT u) -
        (pifExactPropagator hL q_e m_e S_k wavevec hext B_ext ΔT w -
          coarseSpatialExactPropagator wavevec q_e m_e hEh hext B_ext ΔT w)‖ ≤
      (spatialDefectScale N_p L q_e m_e S_k wavevec K_h K_ext L_ext B_ext B_Ph D_Ph ΔT * δ) *
        ‖u - w‖ :=
  (norm_pifExactPropagator_sub_coarseSpatialExactPropagator_lipschitz wavevec q_e m_e hEh hPh_c1
    hext hext_c1 hL_ext hlip_ext B_ext hL S_k hD_Ph hPh_op hDPh_le hΔT hδ hδ hδ hP_op_sub
    (fun x l j ↦ (norm_matrix_apply_le_l2_opNorm
      (nudftMatrix L S_k wavevec (fun r ↦ x r) - P_h x) l j).trans (hP_op_sub x))
    hDP_sub u w).trans_eq (by rw [spatialDefectScale_def]; ring)
end SpatialBridge

/-! ### 4. Theorems 5.2 & 5.3: Parareal Convergence for PIC and NUFFT-PIF Coarse Propagators -/

section ConvergenceBridge
variable {L_Eh : ℝ} (hLEh : 0 ≤ L_Eh)
  (hlip_DEh : ∀ x y : ParticleConfig3D N_p,
    ‖fderiv ℝ (coarseSpatialElectrostaticField wavevec q_e P_h) x -
      fderiv ℝ (coarseSpatialElectrostaticField wavevec q_e P_h) y‖ ≤ L_Eh * ‖x - y‖)
  {Λ C₀ C₁ Δt_g : ℝ} {n_g p : ℕ}
  (hΛ : (lorentzPhaseLipschitzConst q_e m_e K_h K_ext B_ext : ℝ) ≤ Λ)
  (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hΔt : 0 < Δt_g) (hn_g : 1 ≤ n_g)
  (hΔT : ΔT = (n_g : ℝ) * Δt_g)
include hEh hPh_c1 hext_c1 hL_ext hlip_ext hD_Ph hPh_op hDPh_le hLEh hlip_DEh hΛ hC₀ hC₁ hΔt
  hn_g hΔT

section ConvexSubstep
variable {ψ : PhaseSpace3D N_p → PhaseSpace3D N_p} {D₀ D₁ : Set (PhaseSpace3D N_p)}
  (hD₀ : Convex ℝ D₀) (hD₁ : Convex ℝ D₁)
  (hψ_diff : ∀ y ∈ D₁, DifferentiableAt ℝ ψ y)
  (hDψ : ∀ y ∈ D₁, ‖fderiv ℝ ψ y‖ ≤ Real.exp (Λ * Δt_g))
  (hLoc₀ : ∀ y ∈ D₁,
    ‖coarseSpatialExactPropagator wavevec q_e m_e hEh hext B_ext Δt_g y - ψ y‖ ≤
      C₀ * Δt_g ^ (p + 1))
  (hLoc₁ : ∀ y ∈ D₁,
    ‖fderiv ℝ (coarseSpatialExactPropagator wavevec q_e m_e hEh hext B_ext Δt_g) y -
      fderiv ℝ ψ y‖ ≤ C₁ * Δt_g ^ (p + 1))
  (hφ_mem : ∀ z ∈ D₀, ∀ m < n_g,
    (coarseSpatialExactPropagator wavevec q_e m_e hEh hext B_ext Δt_g)^[m] z ∈ D₁)
  (hψ_mem : ∀ z ∈ D₀, ∀ m < n_g, ψ^[m] z ∈ D₁)
include hD₀ hD₁ hψ_diff hDψ hLoc₀ hLoc₁ hφ_mem hψ_mem

/-- Four-stage slice-defect Lipschitz derivation on convex `D₀, D₁`: combines Lemma 5.1 spatial
flow perturbation (`F - H`) with substep `C¹` truncation accumulation (`H - ψ^[n_g]`). -/
theorem norm_pifExactPropagator_sub_coarseSubstep_lipschitz_on {δ_space : ℝ}
    (hδ_space : 0 ≤ δ_space)
    (hP_op_sub : ∀ x : ParticleConfig3D N_p,
      ‖nudftMatrix L S_k wavevec (fun j ↦ x j) - P_h x‖ ≤ δ_space)
    (hDP_sub : ∀ (x : ParticleConfig3D N_p) (l : Mode3D N) (j : Fin N_p),
      ‖fderiv ℝ (fun y ↦ nudftMatrix L S_k wavevec (fun r ↦ y r) l j) x -
        fderiv ℝ (fun y ↦ P_h y l j) x‖ ≤ δ_space)
    {u w : PhaseSpace3D N_p} (hu : u ∈ D₀) (hw : w ∈ D₀) :
    ‖(pifExactPropagator hL q_e m_e S_k wavevec hext B_ext ΔT u - ψ^[n_g] u) -
        (pifExactPropagator hL q_e m_e S_k wavevec hext B_ext ΔT w - ψ^[n_g] w)‖ ≤
      (spatialDefectScale N_p L q_e m_e S_k wavevec K_h K_ext L_ext B_ext B_Ph D_Ph ΔT * δ_space +
        temporalDefectConst Λ
          (coarseSpatialFlowDerivLipConst q_e m_e K_h K_ext L_Eh L_ext B_ext ΔT) C₀ C₁ ΔT *
          ΔT * Δt_g ^ p) * ‖u - w‖ := by
  have hΔT_nonneg : 0 ≤ ΔT := by rw [hΔT]; positivity
  obtain ⟨hφ_diff, hDφ, hLipDφ⟩ := coarseSpatialSubstep_regularity wavevec q_e m_e hEh hPh_c1
    hext hext_c1 hL_ext hlip_ext B_ext hLEh hlip_DEh hΛ hΔt hn_g hΔT
  let F := pifExactPropagator (N_p := N_p) hL q_e m_e S_k wavevec hext B_ext ΔT
  let H := coarseSpatialExactPropagator wavevec q_e m_e hEh hext B_ext ΔT
  let φ := coarseSpatialExactPropagator wavevec q_e m_e hEh hext B_ext Δt_g
  rw [show pifExactPropagator hL q_e m_e S_k wavevec hext B_ext ΔT = F from rfl,
    show (F u - ψ^[n_g] u) - (F w - ψ^[n_g] w) =
      ((F u - H u) - (F w - H w)) + ((φ^[n_g] u - ψ^[n_g] u) - (φ^[n_g] w - ψ^[n_g] w)) by
      simp only [φ, H, coarseSpatialExactPropagator_iterate, ← hΔT]; abel, add_mul]
  refine (norm_add_le _ _).trans (add_le_add
    (norm_pifExactPropagator_sub_coarseSpatialExactPropagator_lipschitz_of_bound wavevec q_e m_e
      hEh hPh_c1 hext hext_c1 hL_ext hlip_ext B_ext hL S_k hD_Ph hPh_op hDPh_le hΔT_nonneg
      hδ_space hP_op_sub hDP_sub u w) ?_)
  rw [temporalDefectConst_def]
  exact norm_iterate_sub_lipschitz_of_fderiv_on hD₀ hD₁ (fun z _ ↦ hφ_diff z) hψ_diff
    ((NNReal.coe_nonneg _).trans hΛ) (by rw [coarseSpatialFlowDerivLipConst_def]; positivity)
    hC₀ hC₁ hΔt hn_g hΔT (fun z _ ↦ hDφ z) hDψ (fun z₁ _ z₂ _ ↦ hLipDφ z₁ z₂) hLoc₀ hLoc₁
    hφ_mem hψ_mem hu hw

section ConvexParareal
variable {N_slices : ℕ} (u₀ : PhaseSpace3D N_p) {uInit : ℕ → PhaseSpace3D N_p}
  (hu₀ : uInit 0 = u₀)
  (hD_seq : ∀ r < N_slices,
    seqTraj (fun _ ↦ pifExactPropagator hL q_e m_e S_k wavevec hext B_ext ΔT) u₀ r ∈ D₀)
  {n : ℕ} (hn : n < N_slices) (k : ℕ)
  (hD_iter : ∀ j ≤ k, ∀ r < N_slices,
    pararealIter (fun _ ↦ ψ^[n_g])
      (fun _ ↦ pifExactPropagator hL q_e m_e S_k wavevec hext B_ext ΔT) u₀ uInit j r ∈ D₀)
include hu₀ hD_seq hn hD_iter

private lemma parareal_coarseSubstep_convergence_on {δ_space C_coarse : ℝ}
    (hδ_space : 0 ≤ δ_space) (hC_coarse : 0 ≤ C_coarse)
    (hP_op_sub : ∀ x : ParticleConfig3D N_p,
      ‖nudftMatrix L S_k wavevec (fun j ↦ x j) - P_h x‖ ≤ δ_space)
    (hDP_sub : ∀ (x : ParticleConfig3D N_p) (l : Mode3D N) (j : Fin N_p),
      ‖fderiv ℝ (fun y ↦ nudftMatrix L S_k wavevec (fun r ↦ y r) l j) x -
        fderiv ℝ (fun y ↦ P_h y l j) x‖ ≤ δ_space)
    (hG_lip : ∀ u ∈ D₀, ∀ w ∈ D₀, ‖ψ^[n_g] u - ψ^[n_g] w‖ ≤ C_coarse * ‖u - w‖) :
    phasePararealErr (fun _ ↦ ψ^[n_g])
        (fun _ ↦ pifExactPropagator hL q_e m_e S_k wavevec hext B_ext ΔT) u₀ uInit k (n + 1) ≤
      pararealErrorBound C_coarse
        (spatialDefectScale N_p L q_e m_e S_k wavevec K_h K_ext L_ext B_ext B_Ph D_Ph ΔT *
          δ_space + temporalDefectConst Λ
            (coarseSpatialFlowDerivLipConst q_e m_e K_h K_ext L_Eh L_ext B_ext ΔT) C₀ C₁ ΔT *
            ΔT * Δt_g ^ p) n k
        (pararealInitMaxError (fun _ ↦ pifExactPropagator hL q_e m_e S_k wavevec hext B_ext ΔT)
          u₀ uInit N_slices) := by
  have hΔT_nonneg : 0 ≤ ΔT := by rw [hΔT]; positivity
  have hγ_nonneg : 0 ≤ spatialDefectScale N_p L q_e m_e S_k wavevec K_h K_ext L_ext B_ext
      B_Ph D_Ph ΔT := by
    rw [spatialDefectScale_def, pifPhaseDerivLipschitzConst_def]
    have : 0 ≤ B_Ph := (norm_nonneg _).trans (hPh_op 0)
    have : 0 ≤ ⨆ l : Mode3D N, ‖S_k l‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
    have : 0 ≤ ⨆ l : Mode3D N, ‖wavevec l‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
    have : 0 ≤ ∑ l : Mode3D N, ∑ d : Fin 3, ‖poissonFourierEntry (wavevec l) d‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have : 0 ≤ ∑ d : Fin 3, ‖poissonFourierMatrix wavevec d‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    positivity
  have hCt_nonneg : 0 ≤ temporalDefectConst Λ
      (coarseSpatialFlowDerivLipConst q_e m_e K_h K_ext L_Eh L_ext B_ext ΔT) C₀ C₁ ΔT := by
    rw [temporalDefectConst_def, coarseSpatialFlowDerivLipConst_def]; positivity
  exact (phasePararealErr_def ..).symm ▸ norm_pararealIter_sub_seqTraj_le_on (fun _ ↦ ψ^[n_g])
    (fun _ ↦ pifExactPropagator hL q_e m_e S_k wavevec hext B_ext ΔT) u₀ hu₀ (by positivity)
    hC_coarse hD_seq (fun _ _ ↦ hG_lip)
    (fun _ _ _ hu _ hw ↦ norm_pifExactPropagator_sub_coarseSubstep_lipschitz_on wavevec q_e m_e
      hEh hPh_c1 hext hext_c1 hL_ext hlip_ext B_ext hL S_k hD_Ph hPh_op hDPh_le hLEh hlip_DEh hΛ
      hC₀ hC₁ hΔt hn_g hΔT hD₀ hD₁ hψ_diff hDψ hLoc₀ hLoc₁ hφ_mem hψ_mem hδ_space hP_op_sub
      hDP_sub hu hw) hn k hD_iter

/-- **Theorem 5.2 (`\theolab{conv_pic}`, Convex-Domain)**: parareal convergence with a PIC coarse
propagator (`P_h`, B-spline order `m`, mesh `h`, particles per cell `P_c`) on convex `D₀, D₁`. -/
theorem parareal_pic_convergence_on {A_grid A_noise h P_c C_pic : ℝ} {m : ℕ}
    (hA_grid : 0 ≤ A_grid) (hA_noise : 0 ≤ A_noise) (hh : 0 ≤ h) (hPc : 0 < P_c)
    (hC_pic : 0 ≤ C_pic)
    (hP_op_sub : ∀ x : ParticleConfig3D N_p, ‖nudftMatrix L S_k wavevec (fun j ↦ x j) - P_h x‖ ≤
      A_grid * h ^ min (m + 1) 2 + A_noise * P_c ^ (-(1 / 2 : ℝ)))
    (hDP_sub : ∀ (x : ParticleConfig3D N_p) (l : Mode3D N) (j : Fin N_p),
      ‖fderiv ℝ (fun y ↦ nudftMatrix L S_k wavevec (fun r ↦ y r) l j) x -
        fderiv ℝ (fun y ↦ P_h y l j) x‖ ≤
        A_grid * h ^ min (m + 1) 2 + A_noise * P_c ^ (-(1 / 2 : ℝ)))
    (hG_lip : ∀ u ∈ D₀, ∀ w ∈ D₀, ‖ψ^[n_g] u - ψ^[n_g] w‖ ≤ C_pic * ‖u - w‖) :
    phasePararealErr (fun _ ↦ ψ^[n_g])
        (fun _ ↦ pifExactPropagator hL q_e m_e S_k wavevec hext B_ext ΔT) u₀ uInit k (n + 1) ≤
      pararealErrorBound C_pic
        ((spatialDefectScale N_p L q_e m_e S_k wavevec K_h K_ext L_ext B_ext B_Ph D_Ph ΔT *
            A_grid) * h ^ min (m + 1) 2 +
          (spatialDefectScale N_p L q_e m_e S_k wavevec K_h K_ext L_ext B_ext B_Ph D_Ph ΔT *
            A_noise) * P_c ^ (-(1 / 2 : ℝ)) +
          temporalDefectConst Λ
            (coarseSpatialFlowDerivLipConst q_e m_e K_h K_ext L_Eh L_ext B_ext ΔT) C₀ C₁ ΔT *
            ΔT * Δt_g ^ p) n k
        (pararealInitMaxError (fun _ ↦ pifExactPropagator hL q_e m_e S_k wavevec hext B_ext ΔT)
          u₀ uInit N_slices) := by
  have hPc_rpow : 0 ≤ P_c ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hPc.le _
  exact (parareal_coarseSubstep_convergence_on wavevec q_e m_e hEh hPh_c1 hext hext_c1 hL_ext
    hlip_ext B_ext hL S_k hD_Ph hPh_op hDPh_le hLEh hlip_DEh hΛ hC₀ hC₁ hΔt hn_g hΔT hD₀ hD₁
    hψ_diff hDψ hLoc₀ hLoc₁ hφ_mem hψ_mem u₀ hu₀ hD_seq hn k hD_iter (by positivity) hC_pic
    hP_op_sub hDP_sub hG_lip).trans_eq (by congr 1; ring)

/-- **Theorem 5.3 (`\theolab{conv_pif}`, Convex-Domain)**: parareal convergence with a NUFFT-PIF
coarse propagator (`P_h`, tolerance `ε`) and `p`-th-order substep pusher `ψ` on convex `D₀, D₁`.
-/
theorem parareal_nufft_pif_convergence_on {A_nufft ε C_pif : ℝ}
    (hA_nufft : 0 ≤ A_nufft) (hε : 0 ≤ ε) (hC_pif : 0 ≤ C_pif)
    (hP_op_sub : ∀ x : ParticleConfig3D N_p,
      ‖nudftMatrix L S_k wavevec (fun j ↦ x j) - P_h x‖ ≤ A_nufft * ε)
    (hDP_sub : ∀ (x : ParticleConfig3D N_p) (l : Mode3D N) (j : Fin N_p),
      ‖fderiv ℝ (fun y ↦ nudftMatrix L S_k wavevec (fun r ↦ y r) l j) x -
        fderiv ℝ (fun y ↦ P_h y l j) x‖ ≤ A_nufft * ε)
    (hG_lip : ∀ u ∈ D₀, ∀ w ∈ D₀, ‖ψ^[n_g] u - ψ^[n_g] w‖ ≤ C_pif * ‖u - w‖) :
    phasePararealErr (fun _ ↦ ψ^[n_g])
        (fun _ ↦ pifExactPropagator hL q_e m_e S_k wavevec hext B_ext ΔT) u₀ uInit k (n + 1) ≤
      pararealErrorBound C_pif
        ((spatialDefectScale N_p L q_e m_e S_k wavevec K_h K_ext L_ext B_ext B_Ph D_Ph ΔT *
            A_nufft) * ε +
          temporalDefectConst Λ
            (coarseSpatialFlowDerivLipConst q_e m_e K_h K_ext L_Eh L_ext B_ext ΔT) C₀ C₁ ΔT *
            ΔT * Δt_g ^ p) n k
        (pararealInitMaxError (fun _ ↦ pifExactPropagator hL q_e m_e S_k wavevec hext B_ext ΔT)
          u₀ uInit N_slices) :=
  (parareal_coarseSubstep_convergence_on wavevec q_e m_e hEh hPh_c1 hext hext_c1 hL_ext hlip_ext
    B_ext hL S_k hD_Ph hPh_op hDPh_le hLEh hlip_DEh hΛ hC₀ hC₁ hΔt hn_g hΔT hD₀ hD₁ hψ_diff hDψ
    hLoc₀ hLoc₁ hφ_mem hψ_mem u₀ hu₀ hD_seq hn k hD_iter (mul_nonneg hA_nufft hε) hC_pif
    hP_op_sub hDP_sub hG_lip).trans_eq (by congr 1; ring)
end ConvexParareal
end ConvexSubstep

section GlobalSubstep
variable {ψ : PhaseSpace3D N_p → PhaseSpace3D N_p}
  (hψ_diff : Differentiable ℝ ψ)
  (hDψ : ∀ y : PhaseSpace3D N_p, ‖fderiv ℝ ψ y‖ ≤ Real.exp (Λ * Δt_g))
  (hLoc₀ : ∀ y : PhaseSpace3D N_p,
    ‖coarseSpatialExactPropagator wavevec q_e m_e hEh hext B_ext Δt_g y - ψ y‖ ≤
      C₀ * Δt_g ^ (p + 1))
  (hLoc₁ : ∀ y : PhaseSpace3D N_p,
    ‖fderiv ℝ (coarseSpatialExactPropagator wavevec q_e m_e hEh hext B_ext Δt_g) y -
      fderiv ℝ ψ y‖ ≤ C₁ * Δt_g ^ (p + 1))
  {N_slices : ℕ} (u₀ : PhaseSpace3D N_p) {uInit : ℕ → PhaseSpace3D N_p}
  (hu₀ : uInit 0 = u₀) {n : ℕ} (hn : n < N_slices) (k : ℕ)
include hψ_diff hDψ hLoc₀ hLoc₁ hu₀ hn

/-- **Theorem 5.2 (`\theolab{conv_pic}`, Global)**: global parareal convergence with PIC coarse
propagator (`P_h`, order `m`, mesh `h`, particles per cell `P_c`). -/
theorem parareal_pic_convergence {A_grid A_noise h P_c C_pic : ℝ} {m : ℕ}
    (hA_grid : 0 ≤ A_grid) (hA_noise : 0 ≤ A_noise) (hh : 0 ≤ h) (hPc : 0 < P_c)
    (hC_pic : 0 ≤ C_pic)
    (hP_op_sub : ∀ x : ParticleConfig3D N_p, ‖nudftMatrix L S_k wavevec (fun j ↦ x j) - P_h x‖ ≤
      A_grid * h ^ min (m + 1) 2 + A_noise * P_c ^ (-(1 / 2 : ℝ)))
    (hDP_sub : ∀ (x : ParticleConfig3D N_p) (l : Mode3D N) (j : Fin N_p),
      ‖fderiv ℝ (fun y ↦ nudftMatrix L S_k wavevec (fun r ↦ y r) l j) x -
        fderiv ℝ (fun y ↦ P_h y l j) x‖ ≤
        A_grid * h ^ min (m + 1) 2 + A_noise * P_c ^ (-(1 / 2 : ℝ)))
    (hG_lip : ∀ u w : PhaseSpace3D N_p, ‖ψ^[n_g] u - ψ^[n_g] w‖ ≤ C_pic * ‖u - w‖) :
    phasePararealErr (fun _ ↦ ψ^[n_g])
        (fun _ ↦ pifExactPropagator hL q_e m_e S_k wavevec hext B_ext ΔT) u₀ uInit k (n + 1) ≤
      pararealErrorBound C_pic
        ((spatialDefectScale N_p L q_e m_e S_k wavevec K_h K_ext L_ext B_ext B_Ph D_Ph ΔT *
            A_grid) * h ^ min (m + 1) 2 +
          (spatialDefectScale N_p L q_e m_e S_k wavevec K_h K_ext L_ext B_ext B_Ph D_Ph ΔT *
            A_noise) * P_c ^ (-(1 / 2 : ℝ)) +
          temporalDefectConst Λ
            (coarseSpatialFlowDerivLipConst q_e m_e K_h K_ext L_Eh L_ext B_ext ΔT) C₀ C₁ ΔT *
            ΔT * Δt_g ^ p) n k
        (pararealInitMaxError (fun _ ↦ pifExactPropagator hL q_e m_e S_k wavevec hext B_ext ΔT)
          u₀ uInit N_slices) :=
  parareal_pic_convergence_on wavevec q_e m_e hEh hPh_c1 hext hext_c1 hL_ext hlip_ext B_ext hL S_k
    hD_Ph hPh_op hDPh_le hLEh hlip_DEh hΛ hC₀ hC₁ hΔt hn_g hΔT convex_univ convex_univ
    (fun y _ ↦ hψ_diff y) (fun y _ ↦ hDψ y) (fun y _ ↦ hLoc₀ y) (fun y _ ↦ hLoc₁ y)
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) u₀ hu₀ (fun _ _ ↦ trivial) hn k
    (fun _ _ _ _ ↦ trivial) hA_grid hA_noise hh hPc hC_pic hP_op_sub hDP_sub
    (fun u _ w _ ↦ hG_lip u w)

/-- Theorem 5.2 specialization to `h = L / N` and `P_c = N_p / N^3 = particlesPerCell N N_p`. -/
theorem parareal_pic_convergence_grid (hN : 0 < N) (hNp : 0 < N_p)
    {A_grid A_noise C_pic : ℝ} {m : ℕ}
    (hA_grid : 0 ≤ A_grid) (hA_noise : 0 ≤ A_noise) (hC_pic : 0 ≤ C_pic)
    (hP_op_sub : ∀ x : ParticleConfig3D N_p, ‖nudftMatrix L S_k wavevec (fun j ↦ x j) - P_h x‖ ≤
      A_grid * (L / (N : ℝ)) ^ min (m + 1) 2 +
        A_noise * ((N_p : ℝ) / (N : ℝ) ^ 3) ^ (-(1 / 2 : ℝ)))
    (hDP_sub : ∀ (x : ParticleConfig3D N_p) (l : Mode3D N) (j : Fin N_p),
      ‖fderiv ℝ (fun y ↦ nudftMatrix L S_k wavevec (fun r ↦ y r) l j) x -
        fderiv ℝ (fun y ↦ P_h y l j) x‖ ≤
        A_grid * (L / (N : ℝ)) ^ min (m + 1) 2 +
          A_noise * ((N_p : ℝ) / (N : ℝ) ^ 3) ^ (-(1 / 2 : ℝ)))
    (hG_lip : ∀ u w : PhaseSpace3D N_p, ‖ψ^[n_g] u - ψ^[n_g] w‖ ≤ C_pic * ‖u - w‖) :
    phasePararealErr (fun _ ↦ ψ^[n_g])
        (fun _ ↦ pifExactPropagator hL q_e m_e S_k wavevec hext B_ext ΔT) u₀ uInit k (n + 1) ≤
      pararealErrorBound C_pic
        ((spatialDefectScale N_p L q_e m_e S_k wavevec K_h K_ext L_ext B_ext B_Ph D_Ph ΔT *
            A_grid) * (picMeshSize L N) ^ min (m + 1) 2 +
          (spatialDefectScale N_p L q_e m_e S_k wavevec K_h K_ext L_ext B_ext B_Ph D_Ph ΔT *
            A_noise) * (particlesPerCell N N_p) ^ (-(1 / 2 : ℝ)) +
          temporalDefectConst Λ
            (coarseSpatialFlowDerivLipConst q_e m_e K_h K_ext L_Eh L_ext B_ext ΔT) C₀ C₁ ΔT *
            ΔT * Δt_g ^ p) n k
        (pararealInitMaxError (fun _ ↦ pifExactPropagator hL q_e m_e S_k wavevec hext B_ext ΔT)
          u₀ uInit N_slices) :=
  parareal_pic_convergence wavevec q_e m_e hEh hPh_c1 hext hext_c1 hL_ext hlip_ext B_ext hL S_k
    hD_Ph hPh_op hDPh_le hLEh hlip_DEh hΛ hC₀ hC₁ hΔt hn_g hΔT hψ_diff hDψ hLoc₀ hLoc₁ u₀ hu₀ hn k
    hA_grid hA_noise (by rw [picMeshSize_def]; positivity)
    (by rw [particlesPerCell_eq_div_cube]; positivity) hC_pic
    (by simpa only [picMeshSize_def, particlesPerCell_eq_div_cube] using hP_op_sub)
    (by simpa only [picMeshSize_def, particlesPerCell_eq_div_cube] using hDP_sub) hG_lip

/-- **Theorem 5.3 (`\theolab{conv_pif}`, Global)**: global parareal convergence on
`PhaseSpace3D N_p` with a NUFFT-PIF coarse propagator (`P_h`, tolerance `ε`) and pusher `ψ`. -/
theorem parareal_nufft_pif_convergence {A_nufft ε C_pif : ℝ}
    (hA_nufft : 0 ≤ A_nufft) (hε : 0 ≤ ε) (hC_pif : 0 ≤ C_pif)
    (hP_op_sub : ∀ x : ParticleConfig3D N_p,
      ‖nudftMatrix L S_k wavevec (fun j ↦ x j) - P_h x‖ ≤ A_nufft * ε)
    (hDP_sub : ∀ (x : ParticleConfig3D N_p) (l : Mode3D N) (j : Fin N_p),
      ‖fderiv ℝ (fun y ↦ nudftMatrix L S_k wavevec (fun r ↦ y r) l j) x -
        fderiv ℝ (fun y ↦ P_h y l j) x‖ ≤ A_nufft * ε)
    (hG_lip : ∀ u w : PhaseSpace3D N_p, ‖ψ^[n_g] u - ψ^[n_g] w‖ ≤ C_pif * ‖u - w‖) :
    phasePararealErr (fun _ ↦ ψ^[n_g])
        (fun _ ↦ pifExactPropagator hL q_e m_e S_k wavevec hext B_ext ΔT) u₀ uInit k (n + 1) ≤
      pararealErrorBound C_pif
        ((spatialDefectScale N_p L q_e m_e S_k wavevec K_h K_ext L_ext B_ext B_Ph D_Ph ΔT *
            A_nufft) * ε +
          temporalDefectConst Λ
            (coarseSpatialFlowDerivLipConst q_e m_e K_h K_ext L_Eh L_ext B_ext ΔT) C₀ C₁ ΔT *
            ΔT * Δt_g ^ p) n k
        (pararealInitMaxError (fun _ ↦ pifExactPropagator hL q_e m_e S_k wavevec hext B_ext ΔT)
          u₀ uInit N_slices) :=
  parareal_nufft_pif_convergence_on wavevec q_e m_e hEh hPh_c1 hext hext_c1 hL_ext hlip_ext B_ext
    hL S_k hD_Ph hPh_op hDPh_le hLEh hlip_DEh hΛ hC₀ hC₁ hΔt hn_g hΔT convex_univ convex_univ
    (fun y _ ↦ hψ_diff y) (fun y _ ↦ hDψ y) (fun y _ ↦ hLoc₀ y) (fun y _ ↦ hLoc₁ y)
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) u₀ hu₀ (fun _ _ ↦ trivial) hn k
    (fun _ _ _ _ ↦ trivial) hA_nufft hε hC_pif hP_op_sub hDP_sub (fun u _ w _ ↦ hG_lip u w)
end GlobalSubstep
end ConvergenceBridge
end PifBridgeSetup

/-! ### 4b. Componentwise & Section 6.2 Scaling Corollaries -/

section ScalingCorollaries
variable {N_p : ℕ} {G F : ℕ → PhaseSpace3D N_p → PhaseSpace3D N_p}
  {u₀ : PhaseSpace3D N_p} {uInit : ℕ → PhaseSpace3D N_p}

/-- Power-form Theorem 5.2 corollary lifting to `phasePos` and `phaseVel` (Section 6.2). -/
theorem parareal_pic_convergence_pow {C_pic C_grid C_noise C_time h P_c ΔT Δt_g δ : ℝ}
    {m p n k : ℕ} (hC_grid : 0 ≤ C_grid) (hC_noise : 0 ≤ C_noise) (hC_time : 0 ≤ C_time)
    (hh : 0 ≤ h) (hPc : 0 < P_c) (hΔT : 0 ≤ ΔT) (hΔt : 0 ≤ Δt_g) (hδ : 0 ≤ δ)
    (herr : phasePararealErr G F u₀ uInit k (n + 1) ≤
      pararealErrorBound C_pic
        (C_grid * h ^ min (m + 1) 2 + C_noise * P_c ^ (-(1 / 2 : ℝ)) + C_time * ΔT * Δt_g ^ p)
        n k δ) :
    phasePararealPosErr G F u₀ uInit k (n + 1) ≤
        (max 1 C_pic) ^ ((n : ℤ) - (k : ℤ)) *
          ((C_grid * h ^ min (m + 1) 2 + C_noise * P_c ^ (-(1 / 2 : ℝ)) +
            C_time * ΔT * Δt_g ^ p) ^ k / (Nat.factorial k : ℝ)) * (n : ℝ) ^ k * δ ∧
      phasePararealVelErr G F u₀ uInit k (n + 1) ≤
        (max 1 C_pic) ^ ((n : ℤ) - (k : ℤ)) *
          ((C_grid * h ^ min (m + 1) 2 + C_noise * P_c ^ (-(1 / 2 : ℝ)) +
            C_time * ΔT * Δt_g ^ p) ^ k / (Nat.factorial k : ℝ)) * (n : ℝ) ^ k * δ := by
  have hPc_rpow : 0 ≤ P_c ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hPc.le _
  have hb := herr.trans (pararealErrorBound_le_pow (by positivity) hδ n k)
  exact ⟨(phasePararealPosErr_le ..).trans hb, (phasePararealVelErr_le ..).trans hb⟩

/-- Section 6.2.2 CIC (`m = 1`) mesh-size scaling: `O(h ^ (2 * k))` when noise/time vanish. -/
theorem parareal_pic_convergence_cic_mesh {C_pic C_grid h P_c ΔT Δt_g δ : ℝ} {p n k : ℕ}
    (hC_grid : 0 ≤ C_grid) (hδ : 0 ≤ δ)
    (herr : phasePararealErr G F u₀ uInit k (n + 1) ≤
      pararealErrorBound C_pic
        (C_grid * h ^ min (1 + 1) 2 + 0 * P_c ^ (-(1 / 2 : ℝ)) + 0 * ΔT * Δt_g ^ p) n k δ) :
    phasePararealErr G F u₀ uInit k (n + 1) ≤
      ((max 1 C_pic) ^ ((n : ℤ) - (k : ℤ)) * (C_grid ^ k / (Nat.factorial k : ℝ)) *
        (n : ℝ) ^ k * δ) * h ^ (2 * k) := by
  rw [show C_grid * h ^ min (1 + 1) 2 + 0 * P_c ^ (-(1 / 2 : ℝ)) + 0 * ΔT * Δt_g ^ p =
      C_grid * h ^ 2 by simp] at herr
  exact (herr.trans (pararealErrorBound_le_pow (by positivity) hδ n k)).trans_eq
    (by rw [mul_pow, ← pow_mul]; ring)

/-- Section 6.2.1 statistical-noise scaling: `O(P_c ^ (-0.5 * k))` when grid/time vanish. -/
theorem parareal_pic_convergence_noise {C_pic C_noise h P_c ΔT Δt_g δ : ℝ} {m p n k : ℕ}
    (hC_noise : 0 ≤ C_noise) (hPc : 0 < P_c) (hδ : 0 ≤ δ)
    (herr : phasePararealErr G F u₀ uInit k (n + 1) ≤
      pararealErrorBound C_pic
        (0 * h ^ min (m + 1) 2 + C_noise * P_c ^ (-(1 / 2 : ℝ)) + 0 * ΔT * Δt_g ^ p) n k δ) :
    phasePararealErr G F u₀ uInit k (n + 1) ≤
      ((max 1 C_pic) ^ ((n : ℤ) - (k : ℤ)) * (C_noise ^ k / (Nat.factorial k : ℝ)) *
        (n : ℝ) ^ k * δ) * P_c ^ (-(1 / 2 : ℝ) * (k : ℝ)) := by
  rw [show 0 * h ^ min (m + 1) 2 + C_noise * P_c ^ (-(1 / 2 : ℝ)) + 0 * ΔT * Δt_g ^ p =
      C_noise * P_c ^ (-(1 / 2 : ℝ)) by simp] at herr
  have hPc_rpow : 0 ≤ P_c ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hPc.le _
  exact (herr.trans (pararealErrorBound_le_pow (by positivity) hδ n k)).trans_eq
    (by rw [mul_pow, ← Real.rpow_natCast (P_c ^ (-(1 / 2 : ℝ))) k, ← Real.rpow_mul hPc.le]; ring)

/-- Power-form Theorem 5.3 corollary lifting to `phasePos` and `phaseVel` (Section 6.2). -/
theorem parareal_nufft_pif_convergence_pow {C_pif C_nufft C_time ε ΔT Δt_g δ : ℝ} {p n k : ℕ}
    (hC_nufft : 0 ≤ C_nufft) (hC_time : 0 ≤ C_time)
    (hε : 0 ≤ ε) (hΔT : 0 ≤ ΔT) (hΔt : 0 ≤ Δt_g) (hδ : 0 ≤ δ)
    (herr : phasePararealErr G F u₀ uInit k (n + 1) ≤
      pararealErrorBound C_pif (C_nufft * ε + C_time * ΔT * Δt_g ^ p) n k δ) :
    phasePararealPosErr G F u₀ uInit k (n + 1) ≤
        (max 1 C_pif) ^ ((n : ℤ) - (k : ℤ)) *
          ((C_nufft * ε + C_time * ΔT * Δt_g ^ p) ^ k / (Nat.factorial k : ℝ)) *
          (n : ℝ) ^ k * δ ∧
      phasePararealVelErr G F u₀ uInit k (n + 1) ≤
        (max 1 C_pif) ^ ((n : ℤ) - (k : ℤ)) *
          ((C_nufft * ε + C_time * ΔT * Δt_g ^ p) ^ k / (Nat.factorial k : ℝ)) *
          (n : ℝ) ^ k * δ := by
  have hb := herr.trans (pararealErrorBound_le_pow (by positivity) hδ n k)
  exact ⟨(phasePararealPosErr_le ..).trans hb, (phasePararealVelErr_le ..).trans hb⟩

/-- Section 6.2.4 coarse-NUFFT tolerance scaling: `O(ε ^ k)` when temporal error vanishes. -/
theorem parareal_nufft_pif_convergence_tol {C_pif C_nufft ε ΔT Δt_g δ : ℝ} {p n k : ℕ}
    (hC_nufft : 0 ≤ C_nufft) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (herr : phasePararealErr G F u₀ uInit k (n + 1) ≤
      pararealErrorBound C_pif (C_nufft * ε + 0 * ΔT * Δt_g ^ p) n k δ) :
    phasePararealErr G F u₀ uInit k (n + 1) ≤
      ((max 1 C_pif) ^ ((n : ℤ) - (k : ℤ)) * (C_nufft ^ k / (Nat.factorial k : ℝ)) *
        (n : ℝ) ^ k * δ) * ε ^ k := by
  rw [show C_nufft * ε + 0 * ΔT * Δt_g ^ p = C_nufft * ε by simp] at herr
  exact (herr.trans (pararealErrorBound_le_pow (by positivity) hδ n k)).trans_eq
    (by rw [mul_pow]; ring)

/-- Section 6.2.3 second-order coarse-timestep scaling (`p = 2`, `ε = 0`): `O((T Δt_g^2)^k)`. -/
theorem parareal_nufft_pif_convergence_time_order2 {C_pif C_nufft C_time ΔT Δt_g δ : ℝ}
    {n k : ℕ} (hC_time : 0 ≤ C_time) (hΔT : 0 ≤ ΔT) (hδ : 0 ≤ δ)
    (herr : phasePararealErr G F u₀ uInit k (n + 1) ≤
      pararealErrorBound C_pif (C_nufft * 0 + C_time * ΔT * Δt_g ^ 2) n k δ) :
    phasePararealErr G F u₀ uInit k (n + 1) ≤
      ((max 1 C_pif) ^ ((n : ℤ) - (k : ℤ)) * (C_time ^ k / (Nat.factorial k : ℝ)) * δ) *
        (((n : ℝ) * ΔT) * Δt_g ^ 2) ^ k := by
  rw [show C_nufft * 0 + C_time * ΔT * Δt_g ^ 2 = C_time * ΔT * Δt_g ^ 2 by simp] at herr
  exact (herr.trans (pararealErrorBound_le_pow (by positivity) hδ n k)).trans_eq
    (by rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring)
end ScalingCorollaries

/-! ### 5. Remark 5.4 (Structure Preservation), Stopping Criterion, and Multi-Block Parareal -/

section Remark54
private lemma invariant_seqTraj_local {X : Type*} (I : X → ℝ) {F : ℕ → X → X} (u₀ : X)
    (hI_inv : ∀ m u, I (F m u) = I u) (n : ℕ) : I (seqTraj F u₀ n) = I u₀ := by
  induction n with | zero => rfl | succ m ih => rw [seqTraj_succ, hI_inv, ih]

/-- **Remark 5.4 (`parapif.tex`, lines 454--457)**: under Gander–Hairer hypotheses, any
`L_I`-Lipschitz invariant `I` preserved by `F` has drift bounded by `L_I * pararealErrorBound`. -/
theorem abs_invariant_pararealIter_sub_le {X : Type*} [SeminormedAddCommGroup X]
    (I : X → ℝ) (G F : ℕ → X → X) (u₀ : X) {uInit : ℕ → X} {N : ℕ} {L_I α β : ℝ}
    (hu₀ : uInit 0 = u₀) (hLI : 0 ≤ L_I) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hI_lip : ∀ u w : X, |I u - I w| ≤ L_I * ‖u - w‖) (hI_inv : ∀ m u, I (F m u) = I u)
    (hG : ∀ m < N, ∀ u w : X, ‖G m u - G m w‖ ≤ β * ‖u - w‖)
    (hFG : ∀ m < N, ∀ u w : X, ‖(F m u - G m u) - (F m w - G m w)‖ ≤ α * ‖u - w‖)
    {n : ℕ} (hn : n < N) (k : ℕ) :
    |I (pararealIter G F u₀ uInit k (n + 1)) - I u₀| ≤
      L_I * pararealErrorBound β α n k (pararealInitMaxError F u₀ uInit N) := by
  rw [← invariant_seqTraj_local I u₀ hI_inv (n + 1)]
  exact (hI_lip _ _).trans (mul_le_mul_of_nonneg_left
    (norm_pararealIter_sub_seqTraj_le_errorBound G F u₀ hu₀ hα hβ hG hFG hn k) hLI)

/-- **Remark 5.4**: when `m ≤ k` and `uInit 0 = u₀`, parareal preserves `I` exactly. -/
theorem abs_invariant_pararealIter_sub_eq_zero_of_le {X : Type*} [AddCommGroup X]
    (I : X → ℝ) (G F : ℕ → X → X) (u₀ : X) {uInit : ℕ → X} (hu₀ : uInit 0 = u₀)
    (hI_inv : ∀ m u, I (F m u) = I u) {k m : ℕ} (hm : m ≤ k) :
    |I (pararealIter G F u₀ uInit k m) - I u₀| = 0 := by
  rw [pararealIter_eq_seqTraj_of_le G F u₀ hu₀ hm, invariant_seqTraj_local I u₀ hI_inv m,
    sub_self, abs_zero]
end Remark54

section StoppingCriterion
/-- Fine-Lipschitz stopping residual bound (`parapif.tex`, line 524):
`‖G_m(U_m^{k+1}) - G_m(U_m^k)‖ ≤ e_{m+1}^{k+1} + L_F * e_m^k`. -/
theorem norm_coarse_pararealIter_succ_sub_le_fine {X : Type*} [SeminormedAddCommGroup X]
    (G F : ℕ → X → X) (u₀ : X) (uInit : ℕ → X) {L_F : ℝ} {k m : ℕ}
    (hF : ∀ u w : X, ‖F m u - F m w‖ ≤ L_F * ‖u - w‖) :
    ‖G m (pararealIter G F u₀ uInit (k + 1) m) - G m (pararealIter G F u₀ uInit k m)‖ ≤
      ‖pararealIter G F u₀ uInit (k + 1) (m + 1) - seqTraj F u₀ (m + 1)‖ +
        L_F * ‖pararealIter G F u₀ uInit k m - seqTraj F u₀ m‖ := by
  rw [show G m (pararealIter G F u₀ uInit (k + 1) m) - G m (pararealIter G F u₀ uInit k m) =
      (pararealIter G F u₀ uInit (k + 1) (m + 1) - seqTraj F u₀ (m + 1)) -
        (F m (pararealIter G F u₀ uInit k m) - F m (seqTraj F u₀ m)) by
    rw [pararealIter_succ, pararealStep_succ, ← pararealIter_succ, seqTraj_succ]; abel]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (hF _ _))

section StopResidualDefs
variable {N_p : ℕ} (G F : ℕ → PhaseSpace3D N_p → PhaseSpace3D N_p)
  (u₀ : PhaseSpace3D N_p) (uInit : ℕ → PhaseSpace3D N_p)

/-- Relative position stopping residual `\eqnlab{stop_criteria}` (`parapif.tex`, line 520). -/
noncomputable def stopResidualPos (k n : ℕ) : ℝ :=
  ‖phasePos (G n (pararealIter G F u₀ uInit (k + 1) n)) -
      phasePos (G n (pararealIter G F u₀ uInit k n))‖ /
    ‖phasePos (G n (pararealIter G F u₀ uInit (k + 1) n))‖
/-- Definitional unfolding of `stopResidualPos`. -/
lemma stopResidualPos_def (k n : ℕ) :
    stopResidualPos G F u₀ uInit k n =
      ‖phasePos (G n (pararealIter G F u₀ uInit (k + 1) n)) -
          phasePos (G n (pararealIter G F u₀ uInit k n))‖ /
        ‖phasePos (G n (pararealIter G F u₀ uInit (k + 1) n))‖ := by rfl

/-- Relative velocity stopping residual `\eqnlab{stop_criteria}` (`parapif.tex`, line 520). -/
noncomputable def stopResidualVel (k n : ℕ) : ℝ :=
  ‖phaseVel (G n (pararealIter G F u₀ uInit (k + 1) n)) -
      phaseVel (G n (pararealIter G F u₀ uInit k n))‖ /
    ‖phaseVel (G n (pararealIter G F u₀ uInit (k + 1) n))‖
/-- Definitional unfolding of `stopResidualVel`. -/
lemma stopResidualVel_def (k n : ℕ) :
    stopResidualVel G F u₀ uInit k n =
      ‖phaseVel (G n (pararealIter G F u₀ uInit (k + 1) n)) -
          phaseVel (G n (pararealIter G F u₀ uInit k n))‖ /
        ‖phaseVel (G n (pararealIter G F u₀ uInit (k + 1) n))‖ := by rfl

/-- Practical stopping criterion `\eqnlab{stop_criteria}` on subdomain `Ω_n` at tolerance `ε`. -/
def SatisfiesPararealStopCriteria (k n : ℕ) (ε : ℝ) : Prop :=
  phasePos (G n (pararealIter G F u₀ uInit (k + 1) n)) ≠ 0 ∧
    phaseVel (G n (pararealIter G F u₀ uInit (k + 1) n)) ≠ 0 ∧
    stopResidualPos G F u₀ uInit k n ≤ ε ∧ stopResidualVel G F u₀ uInit k n ≤ ε
/-- Characterization of `SatisfiesPararealStopCriteria`. -/
lemma satisfiesPararealStopCriteria_iff (k n : ℕ) (ε : ℝ) :
    SatisfiesPararealStopCriteria G F u₀ uInit k n ε ↔
      phasePos (G n (pararealIter G F u₀ uInit (k + 1) n)) ≠ 0 ∧
        phaseVel (G n (pararealIter G F u₀ uInit (k + 1) n)) ≠ 0 ∧
        stopResidualPos G F u₀ uInit k n ≤ ε ∧ stopResidualVel G F u₀ uInit k n ≤ ε := Iff.rfl
end StopResidualDefs

section StopResidualCoarseBounds
variable {N_p : ℕ} (G F : ℕ → PhaseSpace3D N_p → PhaseSpace3D N_p)
  (u₀ : PhaseSpace3D N_p) {uInit : ℕ → PhaseSpace3D N_p} {N : ℕ} {α β : ℝ}
  (hu₀ : uInit 0 = u₀) (hα : 0 ≤ α) (hβ : 0 ≤ β)
  (hG : ∀ m < N, ∀ u w : PhaseSpace3D N_p, ‖G m u - G m w‖ ≤ β * ‖u - w‖)
  (hFG : ∀ m < N, ∀ u w : PhaseSpace3D N_p, ‖(F m u - G m u) - (F m w - G m w)‖ ≤ α * ‖u - w‖)
  {n : ℕ} (hn : n + 1 < N) (k : ℕ)
include hu₀ hα hβ hG hFG hn

/-- Coarse-Lipschitz Gander–Hairer upper bound on `stopResidualPos` at slice `n + 1 < N`. -/
theorem stopResidualPos_le
    (hden : phasePos (G (n + 1) (pararealIter G F u₀ uInit (k + 1) (n + 1))) ≠ 0) :
    stopResidualPos G F u₀ uInit k (n + 1) ≤
      (β * (pararealErrorBound β α n (k + 1) (pararealInitMaxError F u₀ uInit N) +
        pararealErrorBound β α n k (pararealInitMaxError F u₀ uInit N))) /
        ‖phasePos (G (n + 1) (pararealIter G F u₀ uInit (k + 1) (n + 1)))‖ :=
  (stopResidualPos_def ..).symm ▸ div_le_div_of_nonneg_right ((norm_phasePos_sub_le _ _).trans
    (norm_coarse_pararealIter_succ_sub_le G F u₀ hu₀ hα hβ hG hFG hn (Nat.lt_of_succ_lt hn) k))
    (norm_pos_iff.mpr hden).le

/-- Coarse-Lipschitz Gander–Hairer upper bound on `stopResidualVel` at slice `n + 1 < N`. -/
theorem stopResidualVel_le
    (hden : phaseVel (G (n + 1) (pararealIter G F u₀ uInit (k + 1) (n + 1))) ≠ 0) :
    stopResidualVel G F u₀ uInit k (n + 1) ≤
      (β * (pararealErrorBound β α n (k + 1) (pararealInitMaxError F u₀ uInit N) +
        pararealErrorBound β α n k (pararealInitMaxError F u₀ uInit N))) /
        ‖phaseVel (G (n + 1) (pararealIter G F u₀ uInit (k + 1) (n + 1)))‖ :=
  (stopResidualVel_def ..).symm ▸ div_le_div_of_nonneg_right ((norm_phaseVel_sub_le _ _).trans
    (norm_coarse_pararealIter_succ_sub_le G F u₀ hu₀ hα hβ hG hFG hn (Nat.lt_of_succ_lt hn) k))
    (norm_pos_iff.mpr hden).le
end StopResidualCoarseBounds
end StoppingCriterion

section MultiBlockParareal
section MultiBlockDefs
variable {X : Type*} [AddCommGroup X] (G F : ℕ → X → X) (blockLen sweeps : ℕ) (u₀ : X)

/-- **Appendix A.5 Multi-Block Parareal (`parapif.tex`, lines 906--916)**: advances block-by-block
across windows of `blockLen` slices using `sweeps` parareal iterations per block. -/
def multiBlockPararealState : ℕ → X
  | 0 => u₀
  | b + 1 =>
    let y_b := multiBlockPararealState b
    let G_b := fun m ↦ G (b * blockLen + m)
    pararealIter G_b (fun m ↦ F (b * blockLen + m)) y_b (seqTraj G_b y_b) sweeps blockLen
/-- Definitional unfolding of `multiBlockPararealState`. -/
lemma multiBlockPararealState_def (b : ℕ) :
    multiBlockPararealState G F blockLen sweeps u₀ b = match b with
      | 0 => u₀
      | r + 1 =>
        let y_r := multiBlockPararealState G F blockLen sweeps u₀ r
        let G_r := fun m ↦ G (r * blockLen + m)
        pararealIter G_r (fun m ↦ F (r * blockLen + m)) y_r
          (seqTraj G_r y_r) sweeps blockLen := by cases b <;> rfl
/-- Initial block state of `multiBlockPararealState`. -/
@[simp, grind =] lemma multiBlockPararealState_zero :
    multiBlockPararealState G F blockLen sweeps u₀ 0 = u₀ := by rfl
/-- One-block transition recurrence of `multiBlockPararealState`. -/
@[simp, grind =] lemma multiBlockPararealState_succ (b : ℕ) :
    multiBlockPararealState G F blockLen sweeps u₀ (b + 1) =
      pararealIter (fun m ↦ G (b * blockLen + m)) (fun m ↦ F (b * blockLen + m))
        (multiBlockPararealState G F blockLen sweeps u₀ b)
        (seqTraj (fun m ↦ G (b * blockLen + m))
          (multiBlockPararealState G F blockLen sweeps u₀ b)) sweeps blockLen := by rfl
end MultiBlockDefs

/-- Exactness of multi-block parareal whenever `blockLen ≤ sweeps`. -/
theorem multiBlockPararealState_eq_seqTraj_of_le {X : Type*} [AddCommGroup X]
    (G F : ℕ → X → X) {blockLen sweeps : ℕ} (hle : blockLen ≤ sweeps) (u₀ : X) (b : ℕ) :
    multiBlockPararealState G F blockLen sweeps u₀ b = seqTraj F u₀ (b * blockLen) := by
  induction b with
  | zero => simp
  | succ r ih =>
    rw [multiBlockPararealState_succ, pararealIter_seqTraj_eq_seqTraj_of_le _ _ _ hle, ih,
      ← seqTraj_add, Nat.succ_mul]

private lemma norm_seqTraj_sub_le {X : Type*} [SeminormedAddCommGroup X] (F : ℕ → X → X)
    {L_F : ℝ} (hLF : 0 ≤ L_F) {N : ℕ}
    (hF : ∀ m < N, ∀ u w : X, ‖F m u - F m w‖ ≤ L_F * ‖u - w‖)
    (u w : X) {m : ℕ} (hm : m ≤ N) : ‖seqTraj F u m - seqTraj F w m‖ ≤ L_F ^ m * ‖u - w‖ := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [seqTraj_succ, seqTraj_succ, pow_succ']
    exact ((hF r (Nat.lt_of_succ_le hm) _ _).trans
      (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hm)) hLF)).trans_eq (mul_assoc _ _ _).symm

/-- **Appendix A.5 Multi-Block Parareal Error Propagation**: each window of length `blockLen ≥ 1`
contributes `pararealErrorBound β α (blockLen - 1) sweeps δ_block`, amplified by
`L_F ^ blockLen`. -/
theorem norm_multiBlockPararealState_sub_seqTraj_le {X : Type*} [SeminormedAddCommGroup X]
    (G F : ℕ → X → X) (u₀ : X) {blockLen sweeps numBlocks : ℕ} {L_F α β δ_block : ℝ}
    (hLen : 1 ≤ blockLen) (hLF : 0 ≤ L_F) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hF : ∀ m < numBlocks * blockLen, ∀ u w : X, ‖F m u - F m w‖ ≤ L_F * ‖u - w‖)
    (hG : ∀ m < numBlocks * blockLen, ∀ u w : X, ‖G m u - G m w‖ ≤ β * ‖u - w‖)
    (hFG : ∀ m < numBlocks * blockLen, ∀ u w : X,
      ‖(F m u - G m u) - (F m w - G m w)‖ ≤ α * ‖u - w‖)
    (hInit : ∀ b < numBlocks,
      pararealInitMaxError (fun m ↦ F (b * blockLen + m))
        (multiBlockPararealState G F blockLen sweeps u₀ b)
        (seqTraj (fun m ↦ G (b * blockLen + m))
          (multiBlockPararealState G F blockLen sweeps u₀ b)) blockLen ≤ δ_block)
    {b : ℕ} (hb : b ≤ numBlocks) :
    ‖multiBlockPararealState G F blockLen sweeps u₀ b - seqTraj F u₀ (b * blockLen)‖ ≤
      (∑ j ∈ Finset.range b, (L_F ^ blockLen) ^ j) *
        pararealErrorBound β α (blockLen - 1) sweeps δ_block := by
  induction b with
  | zero => simp
  | succ r ih =>
    have hr_lt : r < numBlocks := Nat.lt_of_succ_le hb
    let y_r := multiBlockPararealState G F blockLen sweeps u₀ r
    let G_r := fun m ↦ G (r * blockLen + m); let F_r := fun m ↦ F (r * blockLen + m)
    have hidx : ∀ m < blockLen, r * blockLen + m < numBlocks * blockLen := fun m hm ↦ by
      have hle := Nat.mul_le_mul_right blockLen hb; rw [Nat.succ_mul] at hle; omega
    have hblock_err : ‖pararealIter G_r F_r y_r (seqTraj G_r y_r) sweeps blockLen -
        seqTraj F_r y_r blockLen‖ ≤ pararealErrorBound β α (blockLen - 1) sweeps δ_block := by
      have hbase := norm_pararealIter_sub_seqTraj_le_errorBound G_r F_r y_r
        (yInit := seqTraj G_r y_r) (N := blockLen) rfl hα hβ (fun m hm ↦ hG _ (hidx m hm))
        (fun m hm ↦ hFG _ (hidx m hm)) (n := blockLen - 1) (by omega) sweeps
      rw [Nat.sub_add_cancel hLen] at hbase
      refine hbase.trans ?_; rw [pararealErrorBound_eq_choose, pararealErrorBound_eq_choose]
      have hM : 0 ≤ max 1 β := zero_le_one.trans (le_max_left 1 β)
      exact mul_le_mul_of_nonneg_left (hInit r hr_lt) (by positivity)
    rw [show multiBlockPararealState G F blockLen sweeps u₀ (r + 1) -
        seqTraj F u₀ ((r + 1) * blockLen) =
        (pararealIter G_r F_r y_r (seqTraj G_r y_r) sweeps blockLen - seqTraj F_r y_r blockLen) +
          (seqTraj F_r y_r blockLen - seqTraj F_r (seqTraj F u₀ (r * blockLen)) blockLen) by
      rw [multiBlockPararealState_succ, Nat.succ_mul, seqTraj_add]; abel]
    refine ((norm_add_le _ _).trans (add_le_add hblock_err
      ((norm_seqTraj_sub_le F_r hLF (fun m hm ↦ hF _ (hidx m hm)) y_r _ le_rfl).trans
        (mul_le_mul_of_nonneg_left (ih hr_lt.le) (pow_nonneg hLF blockLen))))).trans_eq ?_
    rw [Finset.sum_range_succ', pow_zero, add_mul, one_mul, add_comm, ← mul_assoc, Finset.mul_sum]
    congr 1; congr 1; exact Finset.sum_congr rfl fun j _ ↦ (pow_succ' (L_F ^ blockLen) j).symm
end MultiBlockParareal

end ParticleInFourier

end Papers.arxiv_2407_00485

end
