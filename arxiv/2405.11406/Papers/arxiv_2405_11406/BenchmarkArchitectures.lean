module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingdong Zhang, Luan Yang, Qunxi Zhu, Wei
   Lin, "FESSNC: Fast Exponentially Stable and Safe Neural Controller", arXiv:2405.11406,
   https://arxiv.org/abs/2405.11406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2405_11406.Defs
public import Papers.arxiv_2405_11406.ModelsDefs
public import Papers.arxiv_2405_11406.NeuralArchitectures
public import Papers.arxiv_2405_11406.ExistenceAndComposition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Analytical Benchmarks, Coupled FHN Variance, and RBF Kernel Controls (`arXiv:2405.11406`)

Equilibrium, safe-set interior, compactness, Lipschitz regularity, tangent-diffusion, inertia
positive-definiteness, coupled FitzHugh–Nagumo synchronization variance, and RBF/FESS+Kernel
verifications for the stochastic benchmarks in `arXiv:2405.11406` (*"FESSNC: Fast Exponentially
Stable and Safe Neural Controller"*), together with a nontrivial joint neural-benchmark witness,
under standard Lean axioms.

## Main declarations

- **Pendulum & bicycle benchmarks**: `doublePendulum_denom_pos`,
  `doublePendulum_equilibrium_and_safe`, `kinematicBicycle_equilibrium_and_safe`,
  `posDef_threeLinkInertiaMatrix`, `threeLink_equilibrium_and_safe`.
- **Coupled FitzHugh–Nagumo synchronization variance**:
  `coupledFHNDrift_not_equilibrium_at_zero`, `coupledFHNVarianceDrift_eq_sub`,
  `isEquilibrium_coupledFHNVarianceDrift`, `isEquilibrium_coupledFHNLinearVarianceDrift`,
  `coupledFHNDiff_add_const_of_rowSum_zero`, `coupledFHNVarianceDrift_sub_linear`,
  `coupledFHN_zero_mem_interior`, `isBounded_safeRegion_coupledFHNZBF`,
  `isCompact_safeRegion_coupledFHNZBF`, `lipschitzOnWith_coupledFHNVarianceDrift_safeRegion`,
  `lipschitzOnWith_coupledFHNDiff_safeRegion`.
- **RBF kernel & FESS+Kernel controllers**: `rbfKernelDenom_pos`,
  `rbfKernelController_eq_empirical_expectation`, `rbfKernelController_zero_targets`,
  `rbfKernelController_kernel_lt_one`, `rbfKernelController_scaled_eq`,
  `rbfKernelController_zero_targets_scaled`, `lipschitzOnWith_rbfKernelController`,
  `fessKernelController_eq_fessncController`, `fessKernelController_mem_intersection`,
  `fessKernelController_ball_quadratic_nonvacuous`.
- **Joint neural-benchmark witness**: `exists_joint_neural_benchmark_witness`.

## Source correspondence & formalization notes

Anchored to `main.tex` (`arXiv:2405.11406v1`): Sections 6.1–6.2
and Appendices B.1–B.5.
`coupledFHNDrift_not_equilibrium_at_zero`, `coupledFHNVarianceDrift_eq_sub`,
`rbfKernelController_eq_empirical_expectation`, and `lipschitzOnWith_rbfKernelController` clarify
the variance-space centering, empirical normalization, and `t ≠ 1` / positive-sample guards left
implicit in Sections 6.2 and B.4–B.5; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_11406

noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set TauCeti Topology
open scoped ENNReal NNReal Gradient Matrix Matrix.Norms.Elementwise RealInnerProductSpace

section BenchmarkVerifications

private theorem grad_half_sub_sin_coord0_eq_zero {d : ℕ} [NeZero d]
    (x : EuclideanSpace ℝ (Fin d)) {i : Fin d} (hi : i ≠ 0) :
    (∇ (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) - Real.sin (y 0)) x) i = 0 := by
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (1 / 2 : ℝ) - Real.sin (y 0)
  rw [show (∇ F x) i = ⟪EuclideanSpace.single i (1 : ℝ), ∇ F x⟫ by rw [PiLp.inner_apply]; simp,
    inner_gradient_right]
  have hF_diff : DifferentiableAt ℝ F x := by
    change DifferentiableAt ℝ (fun y ↦ (1 / 2 : ℝ) -
      Real.sin ((EuclideanSpace.equiv (Fin d) ℝ y) 0)) x; fun_prop
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hF0 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
    simpa using hF_diff.hasFDerivAt
  have hcomp := hF0.comp_hasDerivAt 0 hline
  rw [show (F ∘ fun t : ℝ ↦ x + t • EuclideanSpace.single i (1 : ℝ)) = fun _ ↦ F x by
    ext t; simp [F, hi.symm]] at hcomp
  exact hcomp.unique (hasDerivAt_const 0 (F x))

/-- Positivity of the inertia denominator in `doublePendulumDrift` for positive masses/lengths. -/
theorem doublePendulum_denom_pos {m₁ m₂ l : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 ≤ m₂) (hl : 0 < l)
    (θ₁ θ₂ : ℝ) : 0 < l * (m₁ + m₂ * Real.sin (θ₁ - θ₂) ^ 2) :=
  mul_pos hl (add_pos_of_pos_of_nonneg hm₁ (mul_nonneg hm₂ (sq_nonneg _)))

/-- Upright equilibrium, interior safety of `0`, and vanishing ZBF diffusion coupling for the
shifted 4D stochastic double pendulum. -/
theorem doublePendulum_equilibrium_and_safe {m₁ m₂ l₁ l₂ : ℝ} (gAcc : ℝ)
    (hm₁ : 0 < m₁) (hm₂ : 0 ≤ m₂) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) :
    IsEquilibrium (doublePendulumDrift m₁ m₂ l₁ l₂ gAcc) doublePendulumDiff 0 ∧
      (0 : EuclideanSpace ℝ (Fin 4)) ∈ interior (safeRegion doublePendulumZBF) ∧
      (∀ x : EuclideanSpace ℝ (Fin 4),
        (doublePendulumDiff x)ᵀ *ᵥ (∇ doublePendulumZBF x).ofLp = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin 4),
        0 < l₁ * (m₁ + m₂ * Real.sin ((x 0 + Real.pi) - (x 2 + Real.pi)) ^ 2) ∧
        0 < l₂ * (m₁ + m₂ * Real.sin ((x 0 + Real.pi) - (x 2 + Real.pi)) ^ 2)) := by
  refine ⟨by rw [isEquilibrium_iff]; exact ⟨by ext i; fin_cases i <;> simp [Real.sin_pi],
    by ext i j; rw [Subsingleton.elim j 0]; fin_cases i <;> simp [Real.sin_pi]⟩, ?_, fun x ↦ ?_,
    fun x ↦ ⟨doublePendulum_denom_pos hm₁ hm₂ hl₁ _ _,
      doublePendulum_denom_pos hm₁ hm₂ hl₂ _ _⟩⟩
  · refine safeStrictRegion_subset_interior_safeRegion (by
      rw [doublePendulumZBF_def]; exact continuous_const.sub (Real.continuous_sin.comp
        ((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous))) ?_
    rw [mem_safeStrictRegion_iff, doublePendulumZBF_apply]; simp
  · ext j; rw [Subsingleton.elim j 0, doublePendulumZBF_def]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, Fin.sum_univ_four]
    rw [grad_half_sub_sin_coord0_eq_zero x (by decide : (1 : Fin 4) ≠ 0),
      grad_half_sub_sin_coord0_eq_zero x (by decide : (3 : Fin 4) ≠ 0)]; simp

/-- Origin equilibrium and interior safety for the 4D planar kinematic bicycle model. -/
theorem kinematicBicycle_equilibrium_and_safe :
    IsEquilibrium kinematicBicycleDrift kinematicBicycleDiff 0 ∧
      (0 : EuclideanSpace ℝ (Fin 4)) ∈ interior (safeRegion kinematicBicycleZBF) := by
  refine ⟨by rw [isEquilibrium_iff]; exact ⟨by ext i; fin_cases i <;> simp,
    by ext i j; rw [Subsingleton.elim j 0]; fin_cases i <;> simp⟩, ?_⟩
  refine safeStrictRegion_subset_interior_safeRegion (by
    rw [kinematicBicycleZBF_def]
    have c0 := (continuous_apply (0 : Fin 4)).comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous
    have c1 := (continuous_apply (1 : Fin 4)).comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous
    exact continuous_const.sub ((c0.pow 2).add (c1.pow 2))) ?_
  rw [mem_safeStrictRegion_iff, kinematicBicycleZBF_apply]; simp

/-- The unshifted FitzHugh–Nagumo drift does not vanish at `0` for any `n ≥ 1`, explaining why
the paper centers synchronization variance `δ = x - 1 ⊗ (vRef, wRef)` at `0`. -/
theorem coupledFHNDrift_not_equilibrium_at_zero (n : ℕ) [NeZero n]
    (L : Matrix (Fin n) (Fin n) ℝ) :
    coupledFHNDrift n 0 ⟨0, Nat.mul_pos (by decide) (NeZero.pos n)⟩ = 1 ∧
      ¬ IsEquilibrium (coupledFHNDrift n) (coupledFHNDiff n L) 0 := by
  have hval : coupledFHNDrift n 0 ⟨0, Nat.mul_pos (by decide) (NeZero.pos n)⟩ = 1 := by
    rw [coupledFHNDrift_apply]
    simp [Nat.pos_of_ne_zero (NeZero.ne n)]
  refine ⟨hval, fun hEq ↦ ?_⟩
  rw [isEquilibrium_iff] at hEq
  have hz : coupledFHNDrift n 0 ⟨0, Nat.mul_pos (by decide) (NeZero.pos n)⟩ = 0 := by
    rw [hEq.1]; rfl
  linarith

/-- Variance-coordinate drift `coupledFHNVarianceDrift` equals exact relative drift
`coupledFHNDrift n (δ + s) - coupledFHNDrift n s` relative to a synchronized reference state `s`
on the synchronization manifold. -/
theorem coupledFHNVarianceDrift_eq_sub {n : ℕ} (vRef wRef : ℝ)
    (δ s : EuclideanSpace ℝ (Fin (2 * n)))
    (hs : ∀ i : Fin n, s ⟨i.1, by omega⟩ = vRef ∧ s ⟨i.1 + n, by omega⟩ = wRef) :
    coupledFHNVarianceDrift n vRef wRef δ = coupledFHNDrift n (δ + s) - coupledFHNDrift n s := by
  ext idx
  rw [PiLp.sub_apply, coupledFHNVarianceDrift_apply, coupledFHNDrift_apply, coupledFHNDrift_apply]
  split_ifs with h
  · have hsv : s idx = vRef := (hs ⟨idx.1, h⟩).1
    have hsw : s ⟨idx.1 + n, by omega⟩ = wRef := (hs ⟨idx.1, h⟩).2
    simp [PiLp.add_apply, hsv, hsw]
  · let i : Fin n := ⟨idx.1 - n, by omega⟩
    have hi_idx : (⟨i.1 + n, by omega⟩ : Fin (2 * n)) = idx := by ext; simp [i]; omega
    have hsv : s ⟨idx.1 - n, by omega⟩ = vRef := (hs i).1
    have hsw : s idx = wRef := by simpa [hi_idx] using (hs i).2
    simp [PiLp.add_apply, hsv, hsw]

/-- Exact zero equilibrium of `coupledFHNVarianceDrift` and `coupledFHNDiff` at `δ = 0`. -/
theorem isEquilibrium_coupledFHNVarianceDrift (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ)
    (vRef wRef : ℝ) :
    IsEquilibrium (coupledFHNVarianceDrift n vRef wRef) (coupledFHNDiff n L) 0 := by
  rw [isEquilibrium_iff]; refine ⟨?_, ?_⟩
  · ext idx; rw [coupledFHNVarianceDrift_apply]; split_ifs <;> simp
  · ext idx k; rw [coupledFHNDiff_apply]; split_ifs <;> simp

/-- Exact zero equilibrium of the linearized FHN variance drift `(I ⊗ ∇f(vRef)) δ` at `δ = 0`. -/
theorem isEquilibrium_coupledFHNLinearVarianceDrift (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ)
    (vRef : ℝ) :
    IsEquilibrium (coupledFHNLinearVarianceDrift n vRef) (coupledFHNDiff n L) 0 := by
  rw [isEquilibrium_iff]; refine ⟨?_, ?_⟩
  · ext idx; rw [coupledFHNLinearVarianceDrift_apply]; split_ifs <;> simp
  · ext idx k; rw [coupledFHNDiff_apply]; split_ifs <;> simp

/-- For zero-row-sum (Laplacian) coupling matrices `L`, adding any constant synchronization
reference `1 ⊗ vRef` leaves the FHN network diffusion invariant. -/
theorem coupledFHNDiff_add_const_of_rowSum_zero {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ i : Fin n, ∑ j : Fin n, L i j = 0) {vRef : ℝ}
    (δ s : EuclideanSpace ℝ (Fin (2 * n))) (hs : ∀ i : Fin n, s ⟨i.1, by omega⟩ = vRef) :
    coupledFHNDiff n L (δ + s) = coupledFHNDiff n L δ := by
  ext idx k
  rw [coupledFHNDiff_apply, coupledFHNDiff_apply]
  split_ifs with h
  · simp only [PiLp.add_apply]
    have hzero : ∑ j : Fin n, L ⟨idx.1, h⟩ j * s ⟨j.1, by omega⟩ = 0 := by
      simp_rw [hs, ← Finset.sum_mul, hL ⟨idx.1, h⟩, zero_mul]
    simp_rw [mul_add, Finset.sum_add_distrib, hzero, add_zero]
  · rfl

/-- Cubic remainder bound `‖drift(δ) - linearDrift(δ)‖ ≤ (|vRef| + (1/3) ‖δ‖) ‖δ‖²` between
exact and linearized coupled FHN synchronization variance drifts. -/
theorem coupledFHNVarianceDrift_sub_linear (n : ℕ) (vRef wRef : ℝ)
    (δ : EuclideanSpace ℝ (Fin (2 * n))) :
    ‖coupledFHNVarianceDrift n vRef wRef δ - coupledFHNLinearVarianceDrift n vRef δ‖ ≤
      (|vRef| + (1 / 3 : ℝ) * ‖δ‖) * ‖δ‖ ^ 2 := by
  let diff := coupledFHNVarianceDrift n vRef wRef δ - coupledFHNLinearVarianceDrift n vRef δ
  let C : ℝ := |vRef| + (1 / 3 : ℝ) * ‖δ‖
  have hC_nn : 0 ≤ C := add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))
  have hcoord : ∀ idx : Fin (2 * n), ‖diff idx‖ ≤ C * (δ idx) ^ 2 := fun idx ↦ by
    by_cases h : idx.1 < n
    · have hid : diff idx = -vRef * (δ idx) ^ 2 - (δ idx) ^ 3 / 3 := by
        simp only [diff, PiLp.sub_apply, coupledFHNVarianceDrift_apply,
          coupledFHNLinearVarianceDrift_apply, h, ↓reduceDIte, fhnSingleDrift_fst]; ring
      have hle : |δ idx| ≤ ‖δ‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le δ idx
      rw [Real.norm_eq_abs, hid]
      calc |-vRef * (δ idx) ^ 2 - (δ idx) ^ 3 / 3|
          ≤ |-vRef * (δ idx) ^ 2| + |(δ idx) ^ 3 / 3| := abs_sub _ _
        _ = |vRef| * (δ idx) ^ 2 + (1 / 3 : ℝ) * |δ idx| * (δ idx) ^ 2 := by
            simp only [abs_mul, abs_neg, abs_div, abs_pow,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), sq_abs]
            rw [show |δ idx| ^ 3 = |δ idx| * (δ idx) ^ 2 by rw [← sq_abs (δ idx)]; ring]; ring
        _ ≤ |vRef| * (δ idx) ^ 2 + (1 / 3 : ℝ) * ‖δ‖ * (δ idx) ^ 2 := by
            gcongr
        _ = C * (δ idx) ^ 2 := by dsimp only [C]; ring
    · have hid : diff idx = 0 := by
        simp only [diff, PiLp.sub_apply, coupledFHNVarianceDrift_apply,
          coupledFHNLinearVarianceDrift_apply, h, ↓reduceDIte, fhnSingleDrift_snd]; ring
      rw [Real.norm_eq_abs, hid, abs_zero]
      exact mul_nonneg hC_nn (sq_nonneg _)
  have hsq : ‖diff‖ ^ 2 ≤ (C * ‖δ‖ ^ 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ idx : Fin (2 * n), ‖diff idx‖ ^ 2
        ≤ ∑ idx : Fin (2 * n), (C * (δ idx) ^ 2) ^ 2 :=
          Finset.sum_le_sum fun idx _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord idx) 2
      _ = C ^ 2 * ∑ idx : Fin (2 * n), (δ idx) ^ 2 * (δ idx) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ ↦ by ring
      _ ≤ C ^ 2 * ∑ idx : Fin (2 * n), (δ idx) ^ 2 * ∑ j : Fin (2 * n), ‖δ j‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun idx _ ↦ ?_) (sq_nonneg C)
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          simpa [Real.norm_eq_abs, sq_abs] using
            Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖δ j‖)) (Finset.mem_univ idx)
      _ = C ^ 2 * (∑ idx : Fin (2 * n), (δ idx) ^ 2) * ∑ j : Fin (2 * n), ‖δ j‖ ^ 2 := by
          rw [← Finset.sum_mul]; ring
      _ = (C * ‖δ‖ ^ 2) ^ 2 := by
          have hnorm := EuclideanSpace.norm_sq_eq δ
          have hsq' : (∑ idx : Fin (2 * n), (δ idx) ^ 2) = ‖δ‖ ^ 2 := by
            simpa [Real.norm_eq_abs, sq_abs] using hnorm.symm
          rw [hsq', ← hnorm]; ring
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hC_nn (sq_nonneg ‖δ‖))).2

private theorem continuous_coupledFHNZBF (n : ℕ) [NeZero n] :
    Continuous (coupledFHNZBF n) := by
  have hne : (Finset.univ : Finset (Fin (2 * n))).Nonempty :=
    ⟨⟨0, Nat.mul_pos (by decide) (NeZero.pos n)⟩, Finset.mem_univ _⟩
  rw [coupledFHNZBF_def]
  exact continuous_const.sub (Continuous.finset_sup'_apply hne fun i _ ↦
    (((continuous_apply i).comp (EuclideanSpace.equiv (Fin (2 * n)) ℝ).continuous).pow 2))

/-- Interior safety of `0` for the coupled `n`-oscillator FitzHugh–Nagumo model (`n ≥ 1`). -/
theorem coupledFHN_zero_mem_interior (n : ℕ) [NeZero n] :
    (0 : EuclideanSpace ℝ (Fin (2 * n))) ∈ interior (safeRegion (coupledFHNZBF n)) := by
  have hne : (Finset.univ : Finset (Fin (2 * n))).Nonempty :=
    ⟨⟨0, Nat.mul_pos (by decide) (NeZero.pos n)⟩, Finset.mem_univ _⟩
  refine safeStrictRegion_subset_interior_safeRegion (continuous_coupledFHNZBF n) ?_
  rw [mem_safeStrictRegion_iff, coupledFHNZBF_apply]
  linarith [show (Finset.univ.sup' hne fun idx : Fin (2 * n) ↦
    ((0 : EuclideanSpace ℝ (Fin (2 * n))) idx) ^ 2) ≤ 0 from
      Finset.sup'_le _ _ fun idx _ ↦ by simp]

/-- Metric boundedness of `safeRegion (coupledFHNZBF n)` in `EuclideanSpace ℝ (Fin (2 * n))`. -/
theorem isBounded_safeRegion_coupledFHNZBF (n : ℕ) [NeZero n] :
    Bornology.IsBounded (safeRegion (coupledFHNZBF n)) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨Real.sqrt (50 * n), fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]; rw [mem_safeRegion_iff, coupledFHNZBF_apply] at hx
  refine Real.le_sqrt_of_sq_le (by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ idx : Fin (2 * n), ‖x idx‖ ^ 2
        ≤ ∑ _idx : Fin (2 * n), (25 : ℝ) := Finset.sum_le_sum fun idx _ ↦ by
          rw [Real.norm_eq_abs, sq_abs]
          linarith [Finset.le_sup' (f := fun j : Fin (2 * n) ↦ (x j) ^ 2) (Finset.mem_univ idx)]
      _ = 50 * (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
          ring)

/-- Compactness of `safeRegion (coupledFHNZBF n)` for all `n ≥ 1`. -/
theorem isCompact_safeRegion_coupledFHNZBF (n : ℕ) [NeZero n] :
    IsCompact (safeRegion (coupledFHNZBF n)) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_safeRegion (continuous_coupledFHNZBF n))
    (isBounded_safeRegion_coupledFHNZBF n)

/-- Compact-domain Lipschitz continuity of `coupledFHNVarianceDrift` on `safeRegion`. -/
theorem lipschitzOnWith_coupledFHNVarianceDrift_safeRegion (n : ℕ) [NeZero n] (vRef wRef : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (coupledFHNVarianceDrift n vRef wRef)
      (safeRegion (coupledFHNZBF n)) := by
  have hc : ∀ k : Fin (2 * n), ContDiff ℝ 1 (fun δ : EuclideanSpace ℝ (Fin (2 * n)) ↦ δ k) :=
    fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hpi : ContDiff ℝ 1 (fun δ : EuclideanSpace ℝ (Fin (2 * n)) ↦ fun idx : Fin (2 * n) ↦
      if h : idx.1 < n then
        (fhnSingleDrift (δ idx + vRef) (δ ⟨idx.1 + n, by omega⟩ + wRef)).1 -
          (fhnSingleDrift vRef wRef).1
      else
        (fhnSingleDrift (δ ⟨idx.1 - n, by omega⟩ + vRef) (δ idx + wRef)).2 -
          (fhnSingleDrift vRef wRef).2) := by
    rw [contDiff_pi]; intro idx
    split_ifs <;> simp only [fhnSingleDrift_fst, fhnSingleDrift_snd] <;> fun_prop
  have hcd : ContDiff ℝ 1 (coupledFHNVarianceDrift n vRef wRef) := by
    simpa [Function.comp_def, coupledFHNVarianceDrift_def] using
      (EuclideanSpace.equiv (Fin (2 * n)) ℝ).symm.contDiff.comp hpi
  exact LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_safeRegion_coupledFHNZBF n) hcd.locallyLipschitz.locallyLipschitzOn

/-- Global-hence-local Lipschitz continuity of the coupled FHN diffusion `coupledFHNDiff n L`. -/
theorem lipschitzOnWith_coupledFHNDiff_safeRegion (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin (2 * n)))) :
    ∃ K : ℝ≥0, LipschitzOnWith K (coupledFHNDiff n L) S := by
  let K : ℝ≥0 := (1 / 3 : ℝ≥0) * Finset.univ.sup fun i : Fin n ↦ ∑ j : Fin n, ‖L i j‖₊
  have hK_coe : (K : ℝ) =
      (1 / 3 : ℝ) * ↑(Finset.univ.sup fun i : Fin n ↦ ∑ j : Fin n, ‖L i j‖₊) := rfl
  refine ⟨K, (LipschitzWith.of_dist_le_mul fun x y ↦ ?_).lipschitzOnWith⟩
  rw [dist_eq_norm, Matrix.norm_le_iff (mul_nonneg K.coe_nonneg dist_nonneg)]; intro idx k
  rw [Matrix.sub_apply, Real.norm_eq_abs, coupledFHNDiff_apply, coupledFHNDiff_apply]
  split_ifs with h
  · have hsub : (1 / 3 : ℝ) * ∑ j : Fin n, L ⟨idx.1, h⟩ j * x ⟨j.1, by omega⟩ -
        (1 / 3 : ℝ) * ∑ j : Fin n, L ⟨idx.1, h⟩ j * y ⟨j.1, by omega⟩ =
        (1 / 3 : ℝ) * ∑ j : Fin n, L ⟨idx.1, h⟩ j * (x ⟨j.1, by omega⟩ - y ⟨j.1, by omega⟩) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      refine congrArg ((1 / 3 : ℝ) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_); ring
    rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    have hsum : |∑ j : Fin n, L ⟨idx.1, h⟩ j * (x ⟨j.1, by omega⟩ - y ⟨j.1, by omega⟩)| ≤
        (∑ j : Fin n, |L ⟨idx.1, h⟩ j|) * dist x y := by
      calc |∑ j : Fin n, L ⟨idx.1, h⟩ j * (x ⟨j.1, by omega⟩ - y ⟨j.1, by omega⟩)|
          ≤ ∑ j : Fin n, |L ⟨idx.1, h⟩ j * (x ⟨j.1, by omega⟩ - y ⟨j.1, by omega⟩)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, |L ⟨idx.1, h⟩ j| * ‖(x - y) ⟨j.1, by omega⟩‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, Real.norm_eq_abs, PiLp.sub_apply]
        _ ≤ ∑ j : Fin n, |L ⟨idx.1, h⟩ j| * dist x y :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              ((PiLp.norm_apply_le (x - y) ⟨j.1, by omega⟩).trans_eq (dist_eq_norm x y).symm)
              (abs_nonneg _)
        _ = (∑ j : Fin n, |L ⟨idx.1, h⟩ j|) * dist x y := (Finset.sum_mul _ _ _).symm
    have hsup : (∑ j : Fin n, |L ⟨idx.1, h⟩ j|) ≤
        ↑(Finset.univ.sup fun i : Fin n ↦ ∑ j : Fin n, ‖L i j‖₊) := by
      simpa [Real.norm_eq_abs] using NNReal.coe_le_coe.mpr
        (Finset.le_sup (f := fun i : Fin n ↦ ∑ j : Fin n, ‖L i j‖₊) (Finset.mem_univ ⟨idx.1, h⟩))
    calc (1 / 3 : ℝ) * |∑ j : Fin n, L ⟨idx.1, h⟩ j * (x ⟨j.1, by omega⟩ - y ⟨j.1, by omega⟩)|
        ≤ (1 / 3 : ℝ) * ((∑ j : Fin n, |L ⟨idx.1, h⟩ j|) * dist x y) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ ≤ (K : ℝ) * dist x y := by
          rw [← mul_assoc, hK_coe]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsup (by norm_num))
            dist_nonneg
  · simp [mul_nonneg K.coe_nonneg dist_nonneg]

/-- Global positive definiteness of `threeLinkInertiaMatrix θ` for all joint angles `θ`. -/
theorem posDef_threeLinkInertiaMatrix (θ : Fin 3 → ℝ) :
    (threeLinkInertiaMatrix θ).PosDef := by
  have hcard : ∀ k : Fin 3, (Finset.univ.filter (k < ·)).card = 2 - k.1 := by decide
  have ha : threeLinkInertiaCoeff 0 0 = 4 ∧ threeLinkInertiaCoeff 0 1 = 2 ∧
      threeLinkInertiaCoeff 0 2 = 1 ∧ threeLinkInertiaCoeff 1 0 = 2 ∧
      threeLinkInertiaCoeff 1 1 = 3 ∧ threeLinkInertiaCoeff 1 2 = 1 ∧
      threeLinkInertiaCoeff 2 0 = 1 ∧ threeLinkInertiaCoeff 2 1 = 1 ∧
      threeLinkInertiaCoeff 2 2 = 2 := by simp [threeLinkInertiaCoeff_def, hcard]; norm_num
  rcases ha with ⟨ha00, ha01, ha02, ha10, ha11, ha12, ha20, ha21, ha22⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, threeLinkInertiaMatrix_apply]
    have hsym : threeLinkInertiaCoeff j i = threeLinkInertiaCoeff i j := by
      fin_cases i <;> fin_cases j <;> simp [ha00, ha01, ha02, ha10, ha11, ha12, ha20, ha21, ha22]
    rw [hsym, ← Real.cos_neg]; congr 2; ring
  · intro v hv
    simp only [star_trivial, dotProduct, Matrix.mulVec, threeLinkInertiaMatrix_apply,
      Fin.sum_univ_three, ha00, ha01, ha02, ha10, ha11, ha12, ha20, ha21, ha22, sub_self,
      Real.cos_zero]
    have hc (i j : Fin 3) : Real.cos (θ i - θ j) = Real.cos (θ j - θ i) := by
      rw [← Real.cos_neg]; congr 1; ring
    rw [hc 0 1, hc 0 2, hc 1 2, Real.cos_sub (θ 1) (θ 0), Real.cos_sub (θ 2) (θ 0),
      Real.cos_sub (θ 2) (θ 1)]
    let c : Fin 3 → ℝ := fun i ↦ Real.cos (θ i)
    let s : Fin 3 → ℝ := fun i ↦ Real.sin (θ i)
    let Q := v 0 * (4 * 1 * v 0 + 2 * (c 1 * c 0 + s 1 * s 0) * v 1 +
          1 * (c 2 * c 0 + s 2 * s 0) * v 2) +
        v 1 * (2 * (c 1 * c 0 + s 1 * s 0) * v 0 + 3 * 1 * v 1 +
          1 * (c 2 * c 1 + s 2 * s 1) * v 2) +
        v 2 * (1 * (c 2 * c 0 + s 2 * s 0) * v 0 + 1 * (c 2 * c 1 + s 2 * s 1) * v 1 + 2 * 1 * v 2)
    change 0 < Q
    have hdecomp : Q = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 0 ^ 2 + (v 0 * c 0 + v 1 * c 1) ^ 2 +
        (v 0 * s 0 + v 1 * s 1) ^ 2 + (v 0 * c 0 + v 1 * c 1 + v 2 * c 2) ^ 2 +
        (v 0 * s 0 + v 1 * s 1 + v 2 * s 2) ^ 2 := by
      dsimp [Q]
      linear_combination -(2 * v 0 ^ 2) * Real.sin_sq_add_cos_sq (θ 0) -
        (2 * v 1 ^ 2) * Real.sin_sq_add_cos_sq (θ 1) - (v 2 ^ 2) * Real.sin_sq_add_cos_sq (θ 2)
    rw [hdecomp]
    have hv_pos : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      by_contra hle; apply hv; ext i
      have hz (k : Fin 3) : v k ^ 2 = 0 := by
        fin_cases k <;> dsimp <;> linarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      exact sq_eq_zero_iff.mp (hz i)
    linarith [sq_nonneg (v 0), sq_nonneg (v 0 * c 0 + v 1 * c 1), sq_nonneg (v 0 * s 0 + v 1 * s 1),
      sq_nonneg (v 0 * c 0 + v 1 * c 1 + v 2 * c 2), sq_nonneg (v 0 * s 0 + v 1 * s 1 + v 2 * s 2)]

/-- Upright equilibrium, interior safety of `0`, and vanishing ZBF diffusion coupling for the
shifted 6D three-link planar pendulum. -/
theorem threeLink_equilibrium_and_safe :
    IsEquilibrium threeLinkDrift threeLinkDiff 0 ∧
      (0 : EuclideanSpace ℝ (Fin 6)) ∈ interior (safeRegion threeLinkZBF) ∧
      ∀ x : EuclideanSpace ℝ (Fin 6),
        (threeLinkDiff x)ᵀ *ᵥ (∇ threeLinkZBF x).ofLp = 0 := by
  refine ⟨?_, ?_, fun x ↦ ?_⟩
  · rw [isEquilibrium_iff]; refine ⟨?_, ?_⟩
    · have hgrav : threeLinkGravityVec (fun _ : Fin 3 ↦ Real.pi) = 0 := by ext i; simp [Real.sin_pi]
      ext idx; rw [threeLinkDrift_apply]
      simp only [PiLp.zero_apply, zero_add, show (fun _ : Fin 3 ↦ (0 : ℝ)) = 0 from rfl]
      split_ifs <;> simp [hgrav]
    · ext idx k; rw [Subsingleton.elim k 0, threeLinkDiff_apply]; split_ifs <;> simp [Real.sin_pi]
  · refine safeStrictRegion_subset_interior_safeRegion (by
      rw [threeLinkZBF_def]; exact continuous_const.sub (Real.continuous_sin.comp
        ((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 6) ℝ).continuous))) ?_
    rw [mem_safeStrictRegion_iff, threeLinkZBF_apply]; simp
  · ext j; rw [Subsingleton.elim j 0, threeLinkZBF_def]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_; rw [threeLinkDiff_apply]
    by_cases h : idx.1 < 3
    · simp [h]
    · rw [grad_half_sub_sin_coord0_eq_zero x (fun h0 ↦ h (by simp [h0])), mul_zero]

/-- Strict positivity of the Gaussian RBF normalization denominator whenever `N > 0`, `M > 0`,
and `hBW > 0`. -/
theorem rbfKernelDenom_pos {d N M : ℕ} (hN : 0 < N) (hM : 0 < M) {hBW : ℝ} (hhBW : 0 < hBW)
    (z0Samples : Fin N → EuclideanSpace ℝ (Fin d))
    (z1Samples : Fin M → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    0 < ∑ a : Fin N, ∑ b : Fin M,
      Real.exp (-‖((1 - t) • z0Samples a + t • z1Samples b) - z‖ ^ 2 / hBW) :=
  let _ := hhBW
  Finset.sum_pos (fun _ _ ↦ Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
    ⟨⟨0, hM⟩, Finset.mem_univ _⟩) ⟨⟨0, hN⟩, Finset.mem_univ _⟩

/-- Exact equivalence between `rbfKernelController` and the `(1 / (N * M))`-normalized empirical
expectation formula in `Appendix B.5` (`main.tex:1289`) when `N > 0`, `M > 0`, `hBW > 0`,
and `t ≠ 1`. -/
theorem rbfKernelController_eq_empirical_expectation {d N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {hBW : ℝ} (hhBW : 0 < hBW)
    (z0Samples : Fin N → EuclideanSpace ℝ (Fin d))
    (z1Samples : Fin M → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ≠ 1) :
    let kernel (a b : EuclideanSpace ℝ (Fin d)) : ℝ := Real.exp (-‖a - b‖ ^ 2 / hBW)
    let interp (z0 z1 : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
      (1 - t) • z0 + t • z1
    let empDenom : ℝ := (1 / ((N : ℝ) * (M : ℝ))) *
      ∑ a : Fin N, ∑ b : Fin M, kernel (interp (z0Samples a) (z1Samples b)) z
    rbfKernelController f hBW z0Samples z1Samples z t =
      ((1 / ((N : ℝ) * (M : ℝ))) • ∑ a : Fin N, ∑ b : Fin M,
        ((kernel (interp (z0Samples a) (z1Samples b)) z / empDenom) / (1 - t)) •
          (z1Samples b - z)) - f z := by
  dsimp only
  let _ := hhBW
  let _ := ht
  have hNM : (1 / ((N : ℝ) * (M : ℝ))) ≠ 0 := by positivity
  rw [rbfKernelController_apply]
  dsimp only
  congr 1
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [smul_smul]; congr 1; field_simp [hNM]

/-- Exact closed form `-(1 - t)⁻¹ • z - f z` of `rbfKernelController` when all target samples
equal `0` (`main.tex:1286`), provided `0 < N`, `0 < M`, `0 < hBW`, and `t ≠ 1`. -/
theorem rbfKernelController_zero_targets {d N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {hBW : ℝ} (hhBW : 0 < hBW)
    (z0Samples : Fin N → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ≠ 1) :
    rbfKernelController f hBW z0Samples (0 : Fin M → EuclideanSpace ℝ (Fin d)) z t =
      -(1 - t)⁻¹ • z - f z := by
  let _ := ht
  let denom : ℝ := ∑ a : Fin N, ∑ b : Fin M,
    Real.exp (-‖((1 - t) • z0Samples a + t • (0 : EuclideanSpace ℝ (Fin d))) - z‖ ^ 2 / hBW)
  have hpos : 0 < denom := rbfKernelDenom_pos hN hM hhBW z0Samples 0 z t
  rw [rbfKernelController_apply]
  simp_rw [Pi.zero_apply, zero_sub, ← Finset.sum_smul]
  have hsum : (∑ a : Fin N, ∑ b : Fin M,
      Real.exp (-‖((1 - t) • z0Samples a + t • (0 : EuclideanSpace ℝ (Fin d))) - z‖ ^ 2 / hBW) /
        denom / (1 - t)) = (1 - t)⁻¹ := by
    simp_rw [← Finset.sum_div]
    rw [show (∑ a : Fin N, ∑ b : Fin M, Real.exp
        (-‖((1 - t) • z0Samples a + t • (0 : EuclideanSpace ℝ (Fin d))) - z‖ ^ 2 / hBW)) = denom
      from rfl, div_self hpos.ne', one_div]
  rw [hsum, smul_neg, neg_smul]

/-- Non-degeneracy of the Gaussian RBF kernel when bandwidth `hBW > 0`: off-diagonal points
have kernel weight strictly below `1`, avoiding `hBW = 0` division totalization. -/
theorem rbfKernelController_kernel_lt_one {d : ℕ} {hBW : ℝ} (hhBW : 0 < hBW)
    (a b : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-‖a - b‖ ^ 2 / hBW) < 1 ↔ a ≠ b := by
  rw [Real.exp_lt_one_iff, div_neg_iff]
  refine ⟨fun h hab ↦ ?_, fun hab ↦ ?_⟩
  · subst hab; simp at h
  · right; exact ⟨neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab))), hhBW⟩

/-- Rectified-flow velocity identity for `rbfKernelController` when `N > 0`, `M > 0`, `hBW > 0`,
and `t ≠ 1`: multiplying `rbfKernelController ... + f z` by `1 - t` recovers the exact normalized
kernel-weighted convex combination of `(z1Samples b - z)`. -/
theorem rbfKernelController_scaled_eq {d N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {t : ℝ} (ht : t ≠ 1) (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {hBW : ℝ} (hhBW : 0 < hBW)
    (z0Samples : Fin N → EuclideanSpace ℝ (Fin d))
    (z1Samples : Fin M → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    let kernel (a b : EuclideanSpace ℝ (Fin d)) : ℝ := Real.exp (-‖a - b‖ ^ 2 / hBW)
    let interp (z0 z1 : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
      (1 - t) • z0 + t • z1
    let denom : ℝ := ∑ a : Fin N, ∑ b : Fin M, kernel (interp (z0Samples a) (z1Samples b)) z
    (1 - t) • (rbfKernelController f hBW z0Samples z1Samples z t + f z) =
      ∑ a : Fin N, ∑ b : Fin M,
        (kernel (interp (z0Samples a) (z1Samples b)) z / denom) • (z1Samples b - z) ∧
      (∑ a : Fin N, ∑ b : Fin M, kernel (interp (z0Samples a) (z1Samples b)) z / denom) = 1 := by
  dsimp only
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  have hpos := rbfKernelDenom_pos hN hM hhBW z0Samples z1Samples z t
  refine ⟨?_, ?_⟩
  · rw [rbfKernelController_apply, sub_add_cancel, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_smul, mul_div_cancel₀ _ h1t]
  · simp_rw [← Finset.sum_div]; exact div_self hpos.ne'

/-- Non-totalized zero-target identity `(1 - t) • (rbfKernelController ... 0 z t + f z) = -z`
requiring `0 < N`, `0 < M`, `0 < hBW`, and `t ≠ 1`. -/
theorem rbfKernelController_zero_targets_scaled {d N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {t : ℝ} (ht : t ≠ 1) (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {hBW : ℝ} (hhBW : 0 < hBW)
    (z0Samples : Fin N → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    (1 - t) • (rbfKernelController f hBW z0Samples
      (0 : Fin M → EuclideanSpace ℝ (Fin d)) z t + f z) = -z := by
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [rbfKernelController_zero_targets hN hM f hhBW z0Samples z ht, sub_add_cancel,
    smul_smul, mul_neg, mul_inv_cancel₀ h1t, neg_one_smul]

/-- Bounded-domain Lipschitz continuity of `rbfKernelController` whenever `N > 0`, `M > 0`,
`hBW > 0`, `t ≠ 1`, and `f` is Lipschitz on `S`. -/
theorem lipschitzOnWith_rbfKernelController {d N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {t : ℝ} (ht : t ≠ 1) (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {hBW : ℝ} (hhBW : 0 < hBW)
    (z0Samples : Fin N → EuclideanSpace ℝ (Fin d))
    (z1Samples : Fin M → EuclideanSpace ℝ (Fin d))
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : Bornology.IsBounded S)
    {Kf : ℝ≥0} (hf : LipschitzOnWith Kf f S) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun z ↦ rbfKernelController f hBW z0Samples z1Samples z t) S := by
  let _ := ht
  let kernel (a b : EuclideanSpace ℝ (Fin d)) : ℝ := Real.exp (-‖a - b‖ ^ 2 / hBW)
  let interp (z0 z1 : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
    (1 - t) • z0 + t • z1
  let denom (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
    ∑ a : Fin N, ∑ b : Fin M, kernel (interp (z0Samples a) (z1Samples b)) z
  let KPart (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
    ∑ a : Fin N, ∑ b : Fin M,
      ((kernel (interp (z0Samples a) (z1Samples b)) z / denom z) / (1 - t)) • (z1Samples b - z)
  have hkern_cd : ∀ a b, ContDiff ℝ 1 (fun z ↦ kernel (interp (z0Samples a) (z1Samples b)) z) :=
    fun a b ↦ (((((contDiff_norm_sq ℝ).comp (contDiff_const.sub contDiff_id)).of_le
      le_top).neg.div_const hBW).exp)
  have hdenom_cd : ContDiff ℝ 1 denom :=
    ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ hkern_cd a b
  have hdenom_ne : ∀ z, denom z ≠ 0 :=
    fun z ↦ (rbfKernelDenom_pos hN hM hhBW z0Samples z1Samples z t).ne'
  have hKPart_cd : ContDiff ℝ 1 KPart := by
    refine ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ ?_
    exact (((hkern_cd a b).div hdenom_cd hdenom_ne).div_const (1 - t)).smul
      (((contDiff_const (c := z1Samples b)).sub contDiff_id).of_le le_top)
  obtain ⟨Kk, hKk⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hS.isCompact_closure hKPart_cd.locallyLipschitz.locallyLipschitzOn
  have hsub := (hKk.mono subset_closure).sub hf
  refine ⟨Kk + Kf, ?_⟩
  simpa [rbfKernelController_apply, kernel, interp, denom, KPart] using hsub

/-- Identification of `fessKernelController` with `fessncController` on `rbfKernelController`. -/
theorem fessKernelController_eq_fessncController {d r N M : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ → ℝ) (hBW : ℝ) (z0Samples : Fin N → EuclideanSpace ℝ (Fin d))
    (z1Samples : Fin M → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    fessKernelController f g V c h α hBW z0Samples z1Samples t =
      fessncController f g V c h α (fun y ↦ rbfKernelController f hBW z0Samples z1Samples y t) :=
  fessKernelController_def f g V c h α hBW z0Samples z1Samples t

/-- **Compact-domain safety and stability membership for `fessKernelController`**: when `N, M > 0`,
`hBW > 0`, `t ≠ 1`, `rbfKernelController ... 0 t = 0`, and the domain/alignment regularity
conditions hold, the projected `fessKernelController` belongs to
`expStableControllers ∩ safeControllerSet` and preserves equilibrium `0`. -/
theorem fessKernelController_mem_intersection {d r N M : ℕ}
    (hN : 0 < N) (hM : 0 < M) {t hBW : ℝ} (ht : t ≠ 1) (hhBW : 0 < hBW)
    (z0Samples : Fin N → EuclideanSpace ℝ (Fin d))
    (z1Samples : Fin M → EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {V h : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ} {α : ℝ → ℝ} {Kf Kg Kα : NNReal}
    (hC_bdd : Bornology.IsBounded (safeRegion h)) (hV : ContDiff ℝ 3 V) (hh : ContDiff ℝ 3 h)
    (hEq : IsEquilibrium f g 0)
    (hu0 : rbfKernelController f hBW z0Samples z1Samples 0 t = 0)
    (hV0 : V 0 = 0) (hh0 : 0 ≤ α (h 0) ∨ ∇ h 0 = 0)
    (hf : LipschitzOnWith Kf f (safeRegion h)) (hg : LipschitzOnWith Kg g (safeRegion h))
    (hα : LipschitzOnWith Kα α (h '' safeRegion h))
    (hgrad_h : ∀ x ∈ safeRegion h,
      0 ≤ -derivativeOperator f g
        (fun y ↦ rbfKernelController f hBW z0Samples z1Samples y t) h x - α (h x) →
      ∇ h x ≠ 0)
    (hreg_V : ∀ x ∈ safeRegion h,
      (∀ᶠ y in 𝓝[safeRegion h] x,
        derivativeOperator f g (approxSafetyProj f g h α
          (fun z ↦ rbfKernelController f hBW z0Samples z1Samples z t)) V y ≤ c * V y) ∨
      ∇ V x ≠ 0)
    (halign : ∀ x ∈ safeRegion h, ⟪∇ h x, ∇ V x⟫ ≤ 0) :
    fessKernelController f g V c h α hBW z0Samples z1Samples t ∈
        expStableControllers f g V c (safeRegion h) ∩
          safeControllerSet f g h α (safeRegion h) ∧
      fessKernelController f g V c h α hBW z0Samples z1Samples t 0 = 0 := by
  obtain ⟨Ku, hKu⟩ :=
    lipschitzOnWith_rbfKernelController hN hM ht f hhBW z0Samples z1Samples hC_bdd hf
  rw [fessKernelController_eq_fessncController]
  exact fessncController_mem_intersection hC_bdd hV hh hEq hu0 hV0 hh0 hf hg hKu hα
    hgrad_h hreg_V halign

private lemma abs_exp_sub_exp_neg_div_add_le (r : ℝ) :
    |(Real.exp r - Real.exp (-r)) / (Real.exp r + Real.exp (-r))| ≤ |r| := by
  let φ : ℝ → ℝ := fun s ↦ s * (Real.exp s + Real.exp (-s)) - (Real.exp s - Real.exp (-s))
  have hderiv : ∀ s : ℝ, HasDerivAt φ (s * (Real.exp s - Real.exp (-s))) s := fun s ↦ by
    have h1 : HasDerivAt φ
        (1 * (Real.exp s + Real.exp (-s)) + s * (Real.exp s + Real.exp (-s) * -1) -
          (Real.exp s - Real.exp (-s) * -1)) s :=
      ((hasDerivAt_id s).mul ((Real.hasDerivAt_exp s).add
        ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)))).sub
        ((Real.hasDerivAt_exp s).sub ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)))
    exact h1.congr_deriv (by ring)
  have hmono : MonotoneOn φ (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt)
    fun s hs ↦ by
      rw [(hderiv s).deriv, interior_Ici] at *
      have hs0 : 0 < s := hs
      exact mul_nonneg hs0.le (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
  have hnonneg : 0 ≤ φ |r| := by
    have h := hmono (Set.mem_Ici.mpr le_rfl) (abs_nonneg r) (abs_nonneg r)
    simpa [φ] using h
  have hnum : |Real.exp r - Real.exp (-r)| ≤ |r| * (Real.exp r + Real.exp (-r)) := by
    rcases le_total 0 r with hr | hr
    · have h1 : Real.exp r - Real.exp (-r) ≤ r * (Real.exp r + Real.exp (-r)) := by
        simpa [φ, abs_of_nonneg hr] using hnonneg
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))), abs_of_nonneg hr]
      exact h1
    · have h1 : Real.exp (-r) - Real.exp r ≤ (-r) * (Real.exp (-r) + Real.exp r) := by
        simpa [φ, abs_of_nonpos hr] using hnonneg
      rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))), abs_of_nonpos hr,
        neg_sub]
      linarith
  have hpos : 0 < Real.exp r + Real.exp (-r) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  rw [abs_div, abs_of_pos hpos]
  exact (div_le_iff₀ hpos).mpr hnum

/-- **Non-vacuous FESS+Kernel projection certification**: on `safeRegion (1 - ‖x‖²) ⊆ ℝᵈ`
(`d > 0`) with symmetric targets `![0, 3 • e₀, (-3 : ℝ) • e₀]` at `t = 1/3` and bandwidth
`1/16`, `rbfKernelController` vanishes at `0` yet fails BOTH `expStableControllers` and
`safeControllerSet`, whereas `fessKernelController` belongs to
`expStableControllers ∩ safeControllerSet` and preserves `0`. -/
theorem fessKernelController_ball_quadratic_nonvacuous {d r : ℕ} (hd : 0 < d) :
    let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    let h : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
    let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ (2 * ‖x‖ ^ 2 - 1) • x
    let g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ := 0
    let α : ℝ → ℝ := fun s ↦ s
    let z0Samples : Fin 1 → EuclideanSpace ℝ (Fin d) := fun _ ↦ 0
    let z1Samples : Fin 3 → EuclideanSpace ℝ (Fin d) := ![0, (3 : ℝ) • e0, (-3 : ℝ) • e0]
    let uKer := fun z ↦ rbfKernelController f (1 / 16) z0Samples z1Samples z (1 / 3)
    uKer 0 = 0 ∧
      uKer ∉ expStableControllers f g V (-1) (safeRegion h) ∧
      uKer ∉ safeControllerSet f g h α (safeRegion h) ∧
      fessKernelController f g V (-1) h α (1 / 16) z0Samples z1Samples (1 / 3) ∈
        expStableControllers f g V (-1) (safeRegion h) ∩
          safeControllerSet f g h α (safeRegion h) ∧
      fessKernelController f g V (-1) h α (1 / 16) z0Samples z1Samples (1 / 3) 0 = 0 := by
  intro e0 h V f g α z0Samples z1Samples uKer
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : (∑ i : Fin d, ‖e0 i‖ ^ 2) = 1 := by
      rw [Finset.sum_eq_single ⟨0, hd⟩]
      · simp [e0]
      · intro j _ hj; simp [e0, hj]
      · intro h0; exact False.elim (h0 (Finset.mem_univ _))
    rw [hsum, Real.sqrt_one]
  have hball : safeRegion h = Metric.closedBall 0 1 := by
    ext x; rw [mem_safeRegion_iff, Metric.mem_closedBall, dist_zero_right]; dsimp only [h]
    constructor <;> intro hx <;> nlinarith [norm_nonneg x]
  have hgradV : ∀ x, ∇ V x = x := fun x ↦ by
    simpa [V] using TauCeti.gradient_mul_norm_sq_add (1 : ℝ) 0 x
  have hgradh : ∀ x, ∇ h x = (-2 : ℝ) • x := fun x ↦ by
    rw [show h = fun y : EuclideanSpace ℝ (Fin d) ↦ (-2 : ℝ) / 2 * ‖y‖ ^ 2 + 1 by
      ext y; dsimp only [h]; ring]
    exact TauCeti.gradient_mul_norm_sq_add (-2 : ℝ) 1 x
  let k0 : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ Real.exp (-‖z‖ ^ 2 * 16)
  let k1 : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ Real.exp (-‖e0 - z‖ ^ 2 * 16)
  let k2 : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ Real.exp (-‖-e0 - z‖ ^ 2 * 16)
  have hk0_pos : ∀ z, 0 < k0 z := fun z ↦ Real.exp_pos _
  have hk1_pos : ∀ z, 0 < k1 z := fun z ↦ Real.exp_pos _
  have hk2_pos : ∀ z, 0 < k2 z := fun z ↦ Real.exp_pos _
  have huKer_eq : ∀ z, f z + uKer z =
      (3 / 2 : ℝ) • ((3 * ((k1 z - k2 z) / (k0 z + k1 z + k2 z))) • e0 - z) := fun z ↦ by
    dsimp only [uKer]
    rw [rbfKernelController_apply]
    have harg0 : -‖((1 - (1 / 3 : ℝ)) • (0 : EuclideanSpace ℝ (Fin d)) + (1 / 3 : ℝ) • 0) - z‖ ^ 2 /
        (1 / 16 : ℝ) = -‖z‖ ^ 2 * 16 := by
      rw [smul_zero, smul_zero, add_zero, zero_sub, norm_neg]; ring
    have harg1 : -‖((1 - (1 / 3 : ℝ)) • (0 : EuclideanSpace ℝ (Fin d)) +
          (1 / 3 : ℝ) • ((3 : ℝ) • e0)) - z‖ ^ 2 / (1 / 16 : ℝ) = -‖e0 - z‖ ^ 2 * 16 := by
      rw [smul_zero, zero_add, smul_smul, show (1 / 3 : ℝ) * 3 = 1 by norm_num, one_smul]; ring
    have harg2 : -‖((1 - (1 / 3 : ℝ)) • (0 : EuclideanSpace ℝ (Fin d)) +
          (1 / 3 : ℝ) • ((-3 : ℝ) • e0)) - z‖ ^ 2 / (1 / 16 : ℝ) = -‖-e0 - z‖ ^ 2 * 16 := by
      rw [smul_zero, zero_add, smul_smul, show (1 / 3 : ℝ) * (-3) = -1 by norm_num, neg_one_smul]
      ring
    have hz1_0 : z1Samples 0 = 0 := rfl
    have hz1_1 : z1Samples 1 = (3 : ℝ) • e0 := rfl
    have hz1_2 : z1Samples 2 = (-3 : ℝ) • e0 := rfl
    dsimp only
    have hdenom_eq : (∑ a : Fin 1, ∑ b : Fin 3, Real.exp (-‖((1 - (1 / 3 : ℝ)) • z0Samples a +
        (1 / 3 : ℝ) • z1Samples b) - z‖ ^ 2 / (1 / 16 : ℝ))) = k0 z + k1 z + k2 z := by
      rw [Fin.sum_univ_one, Fin.sum_univ_three, hz1_0, hz1_1, hz1_2]
      dsimp only [z0Samples]; rw [harg0, harg1, harg2]
    simp_rw [hdenom_eq]
    rw [Fin.sum_univ_one, Fin.sum_univ_three, hz1_0, hz1_1, hz1_2]
    dsimp only [z0Samples]; rw [harg0, harg1, harg2]
    change f z + (((k0 z / (k0 z + k1 z + k2 z) / (1 - (1 / 3 : ℝ))) • (0 - z) +
        (k1 z / (k0 z + k1 z + k2 z) / (1 - (1 / 3 : ℝ))) • ((3 : ℝ) • e0 - z) +
        (k2 z / (k0 z + k1 z + k2 z) / (1 - (1 / 3 : ℝ))) • ((-3 : ℝ) • e0 - z)) - f z) = _
    rw [add_comm (f z), sub_add_cancel]
    have hden : k0 z + k1 z + k2 z ≠ 0 :=
      (add_pos (add_pos (hk0_pos z) (hk1_pos z)) (hk2_pos z)).ne'
    have h32 : ∀ r : ℝ, r / (k0 z + k1 z + k2 z) / (1 - (1 / 3 : ℝ)) =
        (3 / 2 : ℝ) * (r / (k0 z + k1 z + k2 z)) := fun r ↦ by ring
    simp_rw [h32]
    ext i; simp; field_simp [hden]; ring
  have hk_rel : ∀ z,
      k1 z = k0 z * Real.exp (-16) * Real.exp (32 * ⟪z, e0⟫) ∧
      k2 z = k0 z * Real.exp (-16) * Real.exp (-32 * ⟪z, e0⟫) := fun z ↦ by
    have hp : -‖e0 - z‖ ^ 2 * 16 = (-‖z‖ ^ 2 * 16) + (-16) + 32 * ⟪z, e0⟫ := by
      rw [norm_sub_sq_real, he0_norm, real_inner_comm]; ring
    have hm : -‖-e0 - z‖ ^ 2 * 16 = (-‖z‖ ^ 2 * 16) + (-16) + (-32 * ⟪z, e0⟫) := by
      rw [norm_sub_sq_real, norm_neg, he0_norm, inner_neg_left, real_inner_comm]; ring
    exact ⟨by simp only [k1, k0, hp, Real.exp_add], by simp only [k2, k0, hm, Real.exp_add]⟩
  have huKer0 : uKer 0 = 0 := by
    have hz : f 0 + uKer 0 = 0 := by
      have hk12 : k1 0 = k2 0 := by simp [(hk_rel 0).1, (hk_rel 0).2]
      rw [huKer_eq 0, hk12]; simp
    have hf0 : f 0 = 0 := by simp [f]
    simpa [hf0] using hz
  have he0_mem : e0 ∈ safeRegion h := by
    rw [hball, Metric.mem_closedBall, dist_zero_right, he0_norm]
  have he0_coef : 1 < (3 / 2 : ℝ) * (3 * ((k1 e0 - k2 e0) / (k0 e0 + k1 e0 + k2 e0)) - 1) := by
    have hk0_le : k0 e0 ≤ 1 / 17 := by
      dsimp only [k0]
      rw [he0_norm, one_pow, show (-1 : ℝ) * 16 = -16 by norm_num, Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (16 : ℝ)])
    have hk1_eq : k1 e0 = 1 := by simp [k1]
    have hk2_le : k2 e0 ≤ 1 / 65 := by
      dsimp only [k2]
      have hn : ‖-e0 - e0‖ ^ 2 = 4 := by
        rw [show -e0 - e0 = (-2 : ℝ) • e0 by module, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), he0_norm]; norm_num
      rw [hn, show (-4 : ℝ) * 16 = -64 by norm_num, Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (64 : ℝ)])
    have hden : 0 < k0 e0 + k1 e0 + k2 e0 :=
      add_pos (add_pos (hk0_pos e0) (hk1_pos e0)) (hk2_pos e0)
    have hnum : (2 : ℝ) * (k0 e0 + k1 e0 + k2 e0) < 3 * (k1 e0 - k2 e0) := by
      rw [hk1_eq]; linarith [hk0_le, hk2_le]
    have hgt2 : (2 : ℝ) < 3 * ((k1 e0 - k2 e0) / (k0 e0 + k1 e0 + k2 e0)) := by
      rw [mul_div_assoc', lt_div_iff₀ hden]; exact hnum
    linarith
  have huKer_not_es : uKer ∉ expStableControllers f g V (-1) (safeRegion h) := by
    rw [mem_expStableControllers_iff, isExpStableController_iff]; rintro ⟨_, hle⟩
    have hb := hle e0 he0_mem
    rw [derivativeOperator_apply, controlledDrift_apply, huKer_eq e0, hgradV] at hb
    dsimp only [g, V] at hb
    simp only [Pi.zero_apply, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.trace_zero, mul_zero, add_zero, he0_norm, one_pow] at hb
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      he0_norm, one_pow, mul_one] at hb
    linarith
  have huKer_not_sf : uKer ∉ safeControllerSet f g h α (safeRegion h) := by
    rw [mem_safeControllerSet_iff, isSafeController_iff]; rintro ⟨_, hle⟩
    have hb := hle e0 he0_mem
    rw [derivativeOperator_apply, controlledDrift_apply, huKer_eq e0, hgradh] at hb
    dsimp only [g, h, α] at hb
    simp only [Pi.zero_apply, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.trace_zero, mul_zero, add_zero, he0_norm, one_pow, sub_self] at hb
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he0_norm, one_pow, mul_one] at hb
    linarith
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f :=
    ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const).smul contDiff_id
  obtain ⟨Kf, hKf⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hball ▸ isCompact_closedBall 0 1)
    (hf_cd.of_le (by norm_num)).locallyLipschitz.locallyLipschitzOn
  have hEq : IsEquilibrium f g 0 := (isEquilibrium_iff f g 0).mpr ⟨by simp [f], rfl⟩
  have hgrad_h_act : ∀ x ∈ safeRegion h,
      0 ≤ -derivativeOperator f g uKer h x - α (h x) → ∇ h x ≠ 0 := fun x _ hact ↦ by
    by_cases hx0 : x = 0
    · subst hx0
      linarith [safetyResidual_neg_at_equilibrium f g (h := h) (α := α) (u := uKer) hEq huKer0
        (by simp [h]) ODE.isClassK_id]
    · rw [hgradh]; exact smul_ne_zero (by norm_num) hx0
  have hreg_V : ∀ x ∈ safeRegion h,
      (∀ᶠ y in 𝓝[safeRegion h] x,
        derivativeOperator f g (approxSafetyProj f g h α uKer) V y ≤ (-1) * V y) ∨
      ∇ V x ≠ 0 := by
    intro x _
    by_cases hx0 : x = 0
    · subst hx0; left
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 64))]
        with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      have hy2 : ‖y‖ ^ 2 ≤ 1 / 4096 := by nlinarith [norm_nonneg y]
      have harg_bd : |32 * ⟪y, e0⟫| ≤ 1 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
        calc 32 * |⟪y, e0⟫| ≤ 32 * (‖y‖ * ‖e0‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
          _ = 32 * ‖y‖ := by rw [he0_norm, mul_one]
          _ ≤ 1 := by linarith
      have hexp15 : (2000 : ℝ) ≤ Real.exp 15 := by
        have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 15) 5
        norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith
      have hratio_small : (k1 y + k2 y) / k0 y ≤ 1 / 1000 := by
        have h1 : Real.exp (32 * ⟪y, e0⟫) ≤ Real.exp 1 := Real.exp_le_exp.mpr (abs_le.mp harg_bd).2
        have h2 : Real.exp (-32 * ⟪y, e0⟫) ≤ Real.exp 1 :=
          Real.exp_le_exp.mpr (by linarith [(abs_le.mp harg_bd).1])
        rw [(hk_rel y).1, (hk_rel y).2]
        have hk0_ne : k0 y ≠ 0 := (hk0_pos y).ne'
        calc (k0 y * Real.exp (-16) * Real.exp (32 * ⟪y, e0⟫) +
              k0 y * Real.exp (-16) * Real.exp (-32 * ⟪y, e0⟫)) / k0 y
            = Real.exp (-16) * (Real.exp (32 * ⟪y, e0⟫) + Real.exp (-32 * ⟪y, e0⟫)) := by
              field_simp [hk0_ne]
          _ ≤ Real.exp (-16) * (2 * Real.exp 1) := by
              gcongr; linarith
          _ = 2 * Real.exp (-15) := by
              rw [show Real.exp (-16) * (2 * Real.exp 1) = 2 * (Real.exp (-16) * Real.exp 1) by
                ring, ← Real.exp_add]; norm_num
          _ ≤ 1 / 1000 := by
              rw [Real.exp_neg, inv_eq_one_div, mul_one_div]
              rw [div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]; linarith
      have hp_small : |(k1 y - k2 y) / (k0 y + k1 y + k2 y)| ≤ (32 / 1000 : ℝ) * ‖y‖ := by
        have hfact : (k1 y - k2 y) / (k0 y + k1 y + k2 y) =
            ((Real.exp (32 * ⟪y, e0⟫) - Real.exp (-(32 * ⟪y, e0⟫))) /
              (Real.exp (32 * ⟪y, e0⟫) + Real.exp (-(32 * ⟪y, e0⟫)))) *
            ((k1 y + k2 y) / (k0 y + k1 y + k2 y)) := by
          rw [(hk_rel y).1, (hk_rel y).2]
          have hpos_sum : Real.exp (32 * ⟪y, e0⟫) + Real.exp (-(32 * ⟪y, e0⟫)) ≠ 0 :=
            (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
          have hk0_ne : k0 y ≠ 0 := (hk0_pos y).ne'
          have he16_ne : Real.exp (-16 : ℝ) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hpos_sum, hk0_ne, he16_ne]
        have hpart1 : |(Real.exp (32 * ⟪y, e0⟫) - Real.exp (-(32 * ⟪y, e0⟫))) /
            (Real.exp (32 * ⟪y, e0⟫) + Real.exp (-(32 * ⟪y, e0⟫)))| ≤ 32 * ‖y‖ := by
          refine (abs_exp_sub_exp_neg_div_add_le _).trans ?_
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
          calc 32 * |⟪y, e0⟫| ≤ 32 * (‖y‖ * ‖e0‖) :=
                mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
            _ = 32 * ‖y‖ := by rw [he0_norm, mul_one]
        have hpart2 : |(k1 y + k2 y) / (k0 y + k1 y + k2 y)| ≤ 1 / 1000 := by
          have hnn : 0 ≤ (k1 y + k2 y) / (k0 y + k1 y + k2 y) :=
            div_nonneg (add_pos (hk1_pos y) (hk2_pos y)).le
              (add_pos (add_pos (hk0_pos y) (hk1_pos y)) (hk2_pos y)).le
          rw [abs_of_nonneg hnn]
          exact (div_le_div_of_nonneg_left (add_pos (hk1_pos y) (hk2_pos y)).le
            (hk0_pos y) (by linarith [hk1_pos y, hk2_pos y])).trans hratio_small
        rw [hfact, abs_mul]
        calc _ ≤ (32 * ‖y‖) * (1 / 1000 : ℝ) :=
              mul_le_mul hpart1 hpart2 (abs_nonneg _) (by positivity)
          _ = (32 / 1000 : ℝ) * ‖y‖ := by ring
      have hcross : |3 * ((k1 y - k2 y) / (k0 y + k1 y + k2 y)) * ⟪y, e0⟫| ≤
          (1 / 10 : ℝ) * ‖y‖ ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        calc 3 * |(k1 y - k2 y) / (k0 y + k1 y + k2 y)| * |⟪y, e0⟫|
            ≤ 3 * ((32 / 1000 : ℝ) * ‖y‖) * (‖y‖ * ‖e0‖) := by
              gcongr; exact abs_real_inner_le_norm _ _
          _ = (96 / 1000 : ℝ) * ‖y‖ ^ 2 := by rw [he0_norm, mul_one]; ring
          _ ≤ (1 / 10 : ℝ) * ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y‖]
      have hcross_le : 3 * ((k1 y - k2 y) / (k0 y + k1 y + k2 y)) * ⟪y, e0⟫ ≤
          (1 / 10 : ℝ) * ‖y‖ ^ 2 := (abs_le.mp hcross).2
      have hinner_fu : ⟪y, f y + uKer y⟫ ≤ -(27 / 20 : ℝ) * ‖y‖ ^ 2 := by
        rw [huKer_eq y, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        linarith [hcross_le, sq_nonneg ‖y‖]
      have hres_np : -derivativeOperator f g uKer h y - α (h y) ≤ 0 := by
        rw [derivativeOperator_apply, hgradh, controlledDrift_apply]; dsimp only [g, h, α]
        rw [Pi.zero_apply, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero,
          Matrix.trace_zero, mul_zero, add_zero, real_inner_smul_left]
        linarith [hinner_fu, hy2, sq_nonneg ‖y‖]
      have husf_eq : approxSafetyProj f g h α uKer y = uKer y := by
        rw [approxSafetyProj_apply, max_eq_left hres_np, zero_div, zero_smul, add_zero]
      rw [derivativeOperator_apply, hgradV, controlledDrift_apply, husf_eq]
      dsimp only [g, V]
      rw [Pi.zero_apply, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero,
        Matrix.trace_zero, mul_zero, add_zero]
      linarith [hinner_fu, sq_nonneg ‖y‖]
    · right; rw [hgradV]; exact hx0
  have halign : ∀ x ∈ safeRegion h, ⟪∇ h x, ∇ V x⟫ ≤ 0 := fun x _ ↦ by
    rw [hgradh, hgradV, real_inner_smul_left, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖x‖]
  have hV3 : ContDiff ℝ 3 V :=
    (contDiff_const.mul (contDiff_norm_sq (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)))).of_le le_top
  have hh3 : ContDiff ℝ 3 h :=
    (contDiff_const.sub (contDiff_norm_sq (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)))).of_le le_top
  have hmain := fessKernelController_mem_intersection (Kg := 0) (Kα := 1)
    Nat.zero_lt_one (by decide : 0 < 3) (by norm_num : (1 / 3 : ℝ) ≠ 1)
    (by norm_num : (0 : ℝ) < 1 / 16)
    z0Samples z1Samples (hball ▸ Metric.isBounded_closedBall) hV3 hh3 hEq huKer0
    (by simp [V]) (Or.inl (by simp [h])) hKf (by simp [g]) LipschitzWith.id.lipschitzOnWith
    hgrad_h_act hreg_V halign
  exact ⟨huKer0, huKer_not_es, huKer_not_sf, hmain.1, hmain.2⟩

private def rectifiedCubic (s : ℝ) : ℝ := if s ≤ 0 then 0 else s ^ 3

private theorem hasDerivAt_posPow {n : ℕ} (hn : 2 ≤ n) (c s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ if t ≤ 0 then 0 else c * t ^ n)
      (if s ≤ 0 then 0 else c * (n * s ^ (n - 1))) s := by
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · have heq : (fun t : ℝ ↦ if t ≤ 0 then 0 else c * t ^ n) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hlt] with t ht; simp [ht.le]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq heq
  · rw [hasDerivAt_iff_tendsto_slope_zero]; simp only [le_rfl, ↓reduceIte, zero_add, sub_zero]
    let bound : ℝ → ℝ := fun t ↦ |c| * |t| ^ (n - 1)
    have hb0 : bound 0 = 0 := by simp [bound, zero_pow (by omega : n - 1 ≠ 0)]
    have hlim : Tendsto bound (𝓝[≠] 0) (𝓝 (bound 0)) :=
      ((continuous_const.mul (continuous_abs.pow (n - 1))).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [hb0] at hlim
    have hle_norm : ∀ t, ‖if t ≤ 0 then (0 : ℝ) else c * t ^ (n - 1)‖ ≤ bound t := fun t ↦ by
      dsimp [bound]; split_ifs
      · simp only [abs_zero]; positivity
      · simp [abs_mul, abs_pow]
    refine (squeeze_zero_norm hle_norm hlim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Set.mem_compl_singleton_iff] at ht; simp only [smul_eq_mul]; split_ifs with hle
    · ring
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ,
        show t⁻¹ * (c * (t ^ m * t)) = c * t ^ m * (t⁻¹ * t) by ring, inv_mul_cancel₀ ht, mul_one]
  · have heq : (fun t : ℝ ↦ if t ≤ 0 then 0 else c * t ^ n) =ᶠ[𝓝 s] fun t ↦ c * t ^ n := by
      filter_upwards [lt_mem_nhds hgt] with t ht; simp [not_le.mpr ht]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]
    exact ((hasDerivAt_pow n s).const_mul c).congr_of_eventuallyEq heq

private theorem rectifiedCubic_props :
    rectifiedCubic 0 = 0 ∧ (∀ s, 0 ≤ rectifiedCubic s) ∧ Monotone rectifiedCubic ∧
      ConvexOn ℝ Set.univ rectifiedCubic ∧ ContDiff ℝ 2 rectifiedCubic := by
  have hnn : ∀ s, 0 ≤ rectifiedCubic s := fun s ↦ by
    unfold rectifiedCubic; split_ifs with hs
    · exact le_rfl
    · exact pow_nonneg (not_le.mp hs).le 3
  let d1 : ℝ → ℝ := fun s ↦ if s ≤ 0 then 0 else 3 * s ^ 2
  have hderiv : ∀ s, HasDerivAt rectifiedCubic (d1 s) s := fun s ↦ by
    convert hasDerivAt_posPow (by decide : 2 ≤ 3) 1 s using 1
    · ext t; simp [rectifiedCubic]
    · simp [d1]
  have hd1_mono : Monotone d1 := fun a b hab ↦ by
    simp only [d1]; split_ifs with ha hb hb
    · exact le_rfl
    · positivity
    · exact absurd (hab.trans hb) ha
    · push Not at ha hb; nlinarith
  have hdiff : Differentiable ℝ rectifiedCubic := fun s ↦ (hderiv s).differentiableAt
  have hderiv_eq : deriv rectifiedCubic = d1 := funext fun s ↦ (hderiv s).deriv
  have hmono : Monotone rectifiedCubic := monotone_of_deriv_nonneg hdiff fun s ↦ by
    rw [hderiv_eq]; simp only [d1]; split_ifs <;> positivity
  have hconv : ConvexOn ℝ Set.univ rectifiedCubic :=
    (hderiv_eq ▸ hd1_mono.monotoneOn (interior Set.univ)).convexOn_of_deriv convex_univ
      hdiff.continuous.continuousOn
      ((hdiff.differentiableOn : DifferentiableOn ℝ rectifiedCubic Set.univ).mono interior_subset)
  have hd2 : ∀ s, HasDerivAt d1 (if s ≤ 0 then 0 else 6 * s) s := fun s ↦ by
    convert hasDerivAt_posPow (by decide : 2 ≤ 2) 3 s using 1; split_ifs
    · rfl
    · norm_num; ring
  have hd2_cont : Continuous (fun s : ℝ ↦ if s ≤ 0 then (0 : ℝ) else 6 * s) :=
    Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      fun s hs ↦ by subst hs; simp
  have hd1_C1 : ContDiff ℝ 1 d1 :=
    contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hd2 s).differentiableAt,
      (funext fun s ↦ (hd2 s).deriv).symm ▸ hd2_cont⟩
  exact ⟨by simp [rectifiedCubic], hnn, hmono, hconv,
    (contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mpr ⟨hdiff, by simp, hderiv_eq.symm ▸ hd1_C1⟩⟩

/-- Joint intended-domain neural-benchmark witness simultaneously instantiating canonical
`Optimization.Ficnn` (`icnnPotential`), `TauCeti.Neuromanifold.MLPSpec` (`umnnClassK` and a
genuinely nonzero `θu` in `mlpZeroEquilibriumControl` with bounded-domain Lipschitz certification),
and the shifted 4D stochastic double pendulum at upright equilibrium. -/
theorem exists_joint_neural_benchmark_witness :
    ∃ (σ : ℝ → ℝ) (net : Optimization.Ficnn (k := 1) 4 1 (fun _ ↦ 4))
      (Aα : TauCeti.Neuromanifold.MLPSpec ℝ 2) (hInα : Aα.width 0 = 1)
      (hOutα : Aα.width (Fin.last 2) = 1) (θα : Aα.Parameters)
      (Au : TauCeti.Neuromanifold.MLPSpec ℝ 2) (hInu : Au.width 0 = 4)
      (hOutu : Au.width (Fin.last 2) = 4) (θu : Au.Parameters),
      net.IsNonnegWeights ∧ icnnPotential σ (1 / 1000) net 0 = 0 ∧
      (∀ x, (1 / 1000 : ℝ) * ‖x‖ ^ 2 ≤ icnnPotential σ (1 / 1000) net x) ∧
      ConvexOn ℝ Set.univ (icnnPotential σ (1 / 1000) net) ∧
      ContDiff ℝ 2 (icnnPotential σ (1 / 1000) net) ∧
      ODE.IsClassK (umnnClassK 1 Aα hInα hOutα θα) ∧
      ContDiff ℝ 1 (umnnClassK 1 Aα hInα hOutα θα) ∧
      mlpZeroEquilibriumControl 1 Au hInu hOutu θu 0 = 0 ∧
      (∃ x, mlpZeroEquilibriumControl 1 Au hInu hOutu θu x ≠ 0) ∧
      (∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0,
        LipschitzOnWith K (mlpZeroEquilibriumControl 1 Au hInu hOutu θu)
          (Metric.closedBall 0 R)) ∧
      IsEquilibrium (doublePendulumDrift 1 1 1 1 (98 / 10)) doublePendulumDiff 0 ∧
      (0 : EuclideanSpace ℝ (Fin 4)) ∈ interior (safeRegion doublePendulumZBF) := by
  rcases rectifiedCubic_props with ⟨hσ0, hσnn, hσmono, hσconv, hσC2⟩
  let net : Optimization.Ficnn (k := 1) 4 1 (fun _ ↦ 4) :=
    { firstSkip := 1, firstBias := 0, interWeight := fun _ ↦ 1, interSkip := fun _ ↦ 0,
      interBias := fun _ ↦ 0, outWeight := Matrix.of fun _ _ ↦ 1, outSkip := 0, outBias := 0 }
  have hW : net.IsNonnegWeights := by
    rw [Optimization.Ficnn.isNonnegWeights_iff]; refine ⟨fun _ i j ↦ ?_, fun _ _ ↦ zero_le_one⟩
    simp [net, Matrix.one_apply]; split_ifs <;> norm_num
  let Aα : TauCeti.Neuromanifold.MLPSpec ℝ 2 :=
    { width := ![1, 4, 1], activation := fun _ ↦ Real.relu }
  let Au : TauCeti.Neuromanifold.MLPSpec ℝ 2 :=
    { width := ![4, 4, 4], activation := fun _ ↦ Real.relu }
  have hInu : Au.width 0 = 4 := rfl
  have hOutu : Au.width (Fin.last 2) = 4 := rfl
  let θu : Au.Parameters := fun _ ↦ (Matrix.of fun _ _ ↦ (1 : ℝ), 0)
  have hrelu : Continuous Real.relu :=
    (show Real.relu = fun s : ℝ ↦ max 0 s from funext Real.relu_def) ▸
      continuous_const.max continuous_id
  have humnn := isClassK_umnnClassK 1 Aα rfl rfl (fun _ ↦ hrelu) 0
  have hdp := doublePendulum_equilibrium_and_safe (98 / 10) zero_lt_one zero_le_one
    zero_lt_one zero_lt_one
  have hnonzero : ∃ x, mlpZeroEquilibriumControl 1 Au hInu hOutu θu x ≠ 0 := by
    let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
    refine ⟨e0, fun hzero ↦ ?_⟩
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) hzero
    have hval : mlpZeroEquilibriumControl 1 Au hInu hOutu θu e0 0 = 4 := by
      rw [mlpZeroEquilibriumControl_apply 1 Au hInu hOutu θu e0 0]
      have he0_0 : e0 0 = 1 := by simp [e0]
      have he0_k : ∀ k : Fin 4, e0 k = if k = 0 then 1 else 0 := fun k ↦ by
        simp [e0, PiLp.single_apply]
      have hreal : Au.realize θu (e0.ofLp ∘ Fin.cast hInu) (Fin.cast hOutu.symm 0) = 4 := by
        rw [TauCeti.Neuromanifold.MLPSpec.realize_succ]
        have hθ : ∀ (i : Fin 2) (a : Fin (Au.width i.succ)) (b : Fin (Au.width i.castSucc)),
            (θu i).1 a b = 1 := fun _ _ _ ↦ rfl
        have hθb : ∀ (i : Fin 2) (a : Fin (Au.width i.succ)), (θu i).2 a = 0 := fun _ _ ↦ rfl
        have hp0 : ∀ k : Fin (Au.width (Fin.castSucc (0 : Fin 2))),
            Au.evalPrefix θu (e0.ofLp ∘ Fin.cast hInu) (Fin.castSucc (0 : Fin 2)) k =
              e0 (Fin.cast hInu k) := fun k ↦ by
          change Au.evalPrefix θu (e0.ofLp ∘ Fin.cast hInu) 0 k = _
          rw [TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero]; rfl
        have hp1 : ∀ j : Fin (Au.width (Fin.last 1).castSucc),
            Au.evalPrefix θu (e0.ofLp ∘ Fin.cast hInu) (Fin.last 1).castSucc j = 1 := fun j ↦ by
          change Au.evalPrefix θu (e0.ofLp ∘ Fin.cast hInu) (Fin.succ 0) j = 1
          rw [TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ,
            TauCeti.Neuromanifold.MLPSpec.layerActivation_of_lt _ (0 : Fin 2) (by decide)]
          simp only [Matrix.mulVec, dotProduct, hθ 0, one_mul, hp0, hθb 0, add_zero]
          have hsum_e0 : (∑ k : Fin (Au.width (Fin.castSucc (0 : Fin 2))),
              e0 (Fin.cast hInu k)) = 1 := by
            rw [show (∑ k : Fin (Au.width (Fin.castSucc (0 : Fin 2))), e0 (Fin.cast hInu k)) =
              ∑ k : Fin (Au.width 0), e0 (finCongr hInu k) from rfl,
              Equiv.sum_comp (finCongr hInu) (fun i : Fin 4 ↦ e0 i), Fin.sum_univ_four]
            simp [he0_k]
          rw [hsum_e0]; simp [Au, Real.relu_def]
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
        simp_rw [hθ (Fin.last 1), one_mul, hp1, hθb (Fin.last 1), add_zero]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          show Au.width (Fin.last 1).castSucc = 4 from rfl]
        norm_num
      rw [he0_0, hreal]; norm_num
    rw [hval] at hcoord; norm_num at hcoord
  have hlip : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0,
      LipschitzOnWith K (mlpZeroEquilibriumControl 1 Au hInu hOutu θu) (Metric.closedBall 0 R) :=
    fun R _ ↦ lipschitzOnWith_mlpZeroEquilibriumControl Au hInu hOutu (fun _ ↦ 1)
      (fun _ ↦ lipschitzWith_relu) θu Metric.isBounded_closedBall
  exact ⟨rectifiedCubic, net, Aα, rfl, rfl, 0, Au, hInu, hOutu, θu, hW,
    icnnPotential_zero hσ0 _ net, icnnPotential_lower_bound hσnn _ net,
    convexOn_icnnPotential hW hσconv hσmono (by norm_num), contDiff_icnnPotential hσC2 _ net,
    humnn.1, humnn.2.1, mlpZeroEquilibriumControl_zero 1 Au hInu hOutu θu, hnonzero, hlip,
    hdp.1, hdp.2.1⟩

end BenchmarkVerifications

end

end Papers.arxiv_2405_11406

end
