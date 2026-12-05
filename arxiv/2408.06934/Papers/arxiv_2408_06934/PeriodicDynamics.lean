module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akram Aldroubi, Carlos Cabrelli, Ursula
   Molter, "Periodic Source Detection in Discrete Dynamical Systems via space-time sampling",
   arXiv:2408.06934, https://arxiv.org/abs/2408.06934, DOI:
   https://doi.org/10.1016/j.exmath.2025.125730. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06934.HilbertDFT
public import Papers.arxiv_2408_06934.FramesAndResolvent
public import Papers.arxiv_2408_06934.SampleSpaces

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Periodic Solutions, General Solutions, and Space-Time Sample Matrices

This module formalizes Sections 3.1, 3.2, and the asymptotic sample convergence of Section 3.3
(together with Remark 2.1(1)) of Aldroubi, Cabrelli, and Molter (*Periodic Source Detection in
Discrete Dynamical Systems via space-time sampling*, `arXiv:2408.06934`):

* `IsPeriodicSeq` and `IsDynSolution`: $N$-periodic sequences and trajectories of the discrete
  dynamical system `x (n + 1) = A (x n) + w n` (`\eqref{DSPerSo}`, `\eqref{DS}`).
* `periodicFold` and `periodicExtend`: identification between $N$-periodic sequences and
  `HilbertPow H N`.
* `periodicSolution`, `hilbertDFT_periodicSolution`, and `existsUnique_periodicSolution`:
  existence, uniqueness, and Fourier characterization `\widehat{x_p}(k) = T_k \widehat{w}(k)`
  of the unique $N$-periodic solution (`Lemma \ref{perio}`, `\eqref{per-coef}`).
* `dynSolution_eq_sum` and `dynSolution_eq_transient_add_periodic`: closed-form trajectory
  formula (`\eqref{general}`) and transient-plus-periodic decomposition
  `x n = A^n (x 0 - x_p 0) + x_p n` (`\eqref{gen-per}`--`\eqref{GS}`).
* `tendsto_dynSolution_residue` and `tendsto_inner_dynSolution_residue`: asymptotic convergence
  along residue classes `N * k + r` (`\eqref{lim_meas}`).
* `sampleMatrix` and `sampleMatrixSubspace`: membership of the space-time sample matrix
  `{⟪g_j, x n⟫}_{n ≥ 0, j ∈ J}` in the closed periodic-limit subspace `\mathcal{M}_N`
  (`Remark 2.1(1)`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_2408_06934

open Filter Topology
open scoped InnerProductSpace ENNReal

/-! ### Periodic Sequences and Discrete Dynamical Systems -/

/-- A sequence `w : ℕ → α` is `N`-periodic if `w (n + N) = w n` for all `n : ℕ`. -/
def IsPeriodicSeq {α : Type*} (N : ℕ) (w : ℕ → α) : Prop :=
  ∀ n : ℕ, w (n + N) = w n

@[simp, grind =]
theorem isPeriodicSeq_iff {α : Type*} (N : ℕ) (w : ℕ → α) :
    IsPeriodicSeq N w ↔ ∀ n : ℕ, w (n + N) = w n :=
  Iff.rfl

theorem IsPeriodicSeq.add_mul {α : Type*} {N : ℕ} {w : ℕ → α} (hw : IsPeriodicSeq N w)
    (n k : ℕ) : w (n + N * k) = w n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, hw, ih]

theorem IsPeriodicSeq.mul_add {α : Type*} {N : ℕ} {w : ℕ → α} (hw : IsPeriodicSeq N w)
    (k : ℕ) (r : Fin N) : w (N * k + r.1) = w r.1 := by
  rw [Nat.add_comm]
  exact hw.add_mul r.1 k

/-- A sequence `x : ℕ → H` solves the forced discrete dynamical system `x (n + 1) = A (x n) + w n`
(`\eqref{DSPerSo}`, `\eqref{DS}`). -/
def IsDynSolution {H : Type*} [Add H] (A : H → H) (w x : ℕ → H) : Prop :=
  ∀ n : ℕ, x (n + 1) = A (x n) + w n

@[simp, grind =]
theorem isDynSolution_iff {H : Type*} [Add H] (A : H → H) (w x : ℕ → H) :
    IsDynSolution A w x ↔ ∀ n : ℕ, x (n + 1) = A (x n) + w n :=
  Iff.rfl

/-- Folding the first `N` entries of a sequence `w : ℕ → H` into `HilbertPow H N`. -/
noncomputable def periodicFold {H : Type*} (N : ℕ) (w : ℕ → H) :
    HilbertPow H N :=
  WithLp.toLp 2 fun k : Fin N ↦ w k.1

@[simp]
theorem periodicFold_apply {H : Type*} (N : ℕ) (w : ℕ → H) (k : Fin N) :
    periodicFold N w k = w k.1 :=
  rfl

/-- Periodic extension of a finite `N`-tuple `v : Fin N → H` to `ℕ → H` via `n ↦ v (n mod N)`. -/
def periodicExtend {H : Type*} (N : ℕ) [NeZero N] (v : Fin N → H) (n : ℕ) : H :=
  v ⟨n % N, Nat.mod_lt n (NeZero.pos N)⟩

theorem isPeriodicSeq_periodicExtend {H : Type*} (N : ℕ) [NeZero N] (v : Fin N → H) :
    IsPeriodicSeq N (periodicExtend N v) := by
  intro n
  simp only [periodicExtend, Nat.add_mod_right]

@[simp]
theorem periodicExtend_fin {H : Type*} (N : ℕ) [NeZero N] (v : Fin N → H) (k : Fin N) :
    periodicExtend N v k.1 = v k := by
  simp only [periodicExtend, Nat.mod_eq_of_lt k.2]

theorem periodicExtend_periodicFold {H : Type*} {N : ℕ} [NeZero N]
    {w : ℕ → H} (hw : IsPeriodicSeq N w) (n : ℕ) :
    periodicExtend N (fun k : Fin N ↦ periodicFold N w k) n = w n := by
  have hdiv : n % N + N * (n / N) = n := Nat.mod_add_div n N
  calc
    periodicExtend N (fun k : Fin N ↦ periodicFold N w k) n = w (n % N) := rfl
    _ = w (n % N + N * (n / N)) := (hw.add_mul (n % N) (n / N)).symm
    _ = w n := by rw [hdiv]

theorem periodicFold_periodicExtend {H : Type*} (N : ℕ) [NeZero N]
    (v : Fin N → H) :
    periodicFold N (periodicExtend N v) = WithLp.toLp 2 v := by
  ext k
  exact periodicExtend_fin N v k

/-! ### Unique Periodic Solution (`Lemma \ref{perio}`) -/

/-- The discrete Fourier coefficients `\widehat{x_p}(k) = T_k \widehat{w}(k)` of the periodic
solution associated with `w`. -/
noncomputable def periodicSolutionHat {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1)
    (N : ℕ) [NeZero N] (w : ℕ → H) : HilbertPow H N :=
  WithLp.toLp 2 fun k : Fin N ↦ resolventOp A hA N k (hilbertDFT H N (periodicFold N w) k)

@[simp]
theorem periodicSolutionHat_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1)
    (N : ℕ) [NeZero N] (w : ℕ → H) (k : Fin N) :
    periodicSolutionHat A hA N w k =
      resolventOp A hA N k (hilbertDFT H N (periodicFold N w) k) :=
  rfl

/-- The canonical `N`-periodic solution `x_p : ℕ → H` to `x (n + 1) = A (x n) + w n` obtained via
the inverse Hilbert-space DFT of `(T_k \widehat{w}(k))_{k < N}` (`Lemma \ref{perio}`). -/
noncomputable def periodicSolution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1)
    (N : ℕ) [NeZero N] (w : ℕ → H) (n : ℕ) : H :=
  periodicExtend N (fun r : Fin N ↦ (hilbertDFT H N).symm (periodicSolutionHat A hA N w) r) n

theorem isPeriodicSeq_periodicSolution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1)
    (N : ℕ) [NeZero N] (w : ℕ → H) :
    IsPeriodicSeq N (periodicSolution A hA N w) :=
  isPeriodicSeq_periodicExtend N _

theorem periodicFold_periodicSolution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1)
    (N : ℕ) [NeZero N] (w : ℕ → H) :
    periodicFold N (periodicSolution A hA N w) =
      (hilbertDFT H N).symm (periodicSolutionHat A hA N w) := by
  ext r
  exact periodicExtend_fin N
    (fun s : Fin N ↦ (hilbertDFT H N).symm (periodicSolutionHat A hA N w) s) r

/-- Fourier-domain identity `\widehat{x_p}(k) = T_k \widehat{w}(k)` for the periodic solution
(`Lemma \ref{perio}`). -/
theorem hilbertDFT_periodicSolution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1)
    (N : ℕ) [NeZero N] (w : ℕ → H) (k : Fin N) :
    hilbertDFT H N (periodicFold N (periodicSolution A hA N w)) k =
      resolventOp A hA N k (hilbertDFT H N (periodicFold N w) k) := by
  rw [periodicFold_periodicSolution, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Equivalent form `(e^{2π i k / N} I - A) \widehat{x_p}(k) = \widehat{w}(k)`
(`\eqref{per-coef}`). -/
theorem resolventOp_symm_hilbertDFT_periodicSolution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1)
    (N : ℕ) [NeZero N] (w : ℕ → H) (k : Fin N) :
    (resolventOp A hA N k).symm
        (hilbertDFT H N (periodicFold N (periodicSolution A hA N w)) k) =
      hilbertDFT H N (periodicFold N w) k := by
  rw [hilbertDFT_periodicSolution, ContinuousLinearEquiv.symm_apply_apply]

/-- If `w` takes values in a submodule `W ≤ H`, then `\widehat{x_p}(k) ∈ T_k(W)`. -/
theorem hilbertDFT_periodicSolution_mem_map {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1)
    (N : ℕ) [NeZero N] (W : Submodule ℂ H) {w : ℕ → H} (hwW : ∀ n : ℕ, w n ∈ W)
    (k : Fin N) :
    hilbertDFT H N (periodicFold N (periodicSolution A hA N w)) k ∈
      W.map (resolventOp A hA N k : H →ₗ[ℂ] H) := by
  rw [hilbertDFT_periodicSolution]
  refine Submodule.mem_map_of_mem ?_
  exact hilbertDFT_mem_submodule H N W (periodicFold N w) (fun r ↦ hwW r.1) k

private lemma exp_two_pi_mul_I_mod_eq (N : ℕ) [NeZero N] (k : Fin N) (m : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) * ((m % N : ℕ) : ℂ) / (N : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) * (m : ℂ) / (N : ℂ)) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hdiv : m % N + N * (m / N) = m := Nat.mod_add_div m N
  have hint :
      ((m % N : ℕ) : ℂ) = (m : ℂ) + (-((m / N : ℕ) : ℤ) : ℤ) * (N : ℂ) := by
    have hcast : ((m % N : ℕ) : ℂ) + (N : ℂ) * ((m / N : ℕ) : ℂ) = (m : ℂ) := by
      exact_mod_cast hdiv
    rw [Int.cast_neg, Int.cast_natCast]
    linear_combination hcast
  rw [hint, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-((k.1 : ℤ) * ((m / N : ℕ) : ℤ)), ?_⟩
  push_cast
  field_simp

private lemma idft_step_sub_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1)
    (N : ℕ) [NeZero N] (xHat : HilbertPow H N) (n : ℕ) :
    periodicExtend N (fun r : Fin N ↦ (hilbertDFT H N).symm xHat r) (n + 1) -
        A (periodicExtend N (fun r : Fin N ↦ (hilbertDFT H N).symm xHat r) n) =
      ((Real.sqrt N : ℂ)⁻¹) • ∑ k : Fin N,
        Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) * ((n % N : ℕ) : ℂ) / (N : ℂ)) •
          ((resolventOp A hA N k).symm (xHat k)) := by
  let r : Fin N := ⟨n % N, Nat.mod_lt n (NeZero.pos N)⟩
  let r1 : Fin N := ⟨(n + 1) % N, Nat.mod_lt (n + 1) (NeZero.pos N)⟩
  have hxp_n :
      periodicExtend N (fun s : Fin N ↦ (hilbertDFT H N).symm xHat s) n =
        (hilbertDFT H N).symm xHat r := rfl
  have hxp_n1 :
      periodicExtend N (fun s : Fin N ↦ (hilbertDFT H N).symm xHat s) (n + 1) =
        (hilbertDFT H N).symm xHat r1 := rfl
  rw [hxp_n1, hxp_n, hilbertDFT_symm_apply, hilbertDFT_symm_apply,
    map_smul, map_sum, ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp1 :
      Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) * (r1.1 : ℂ) / (N : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) * (r.1 : ℂ) / (N : ℂ)) := by
    have hm1 :
        Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) * (r1.1 : ℂ) / (N : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) * ((n + 1 : ℕ) : ℂ) / (N : ℂ)) :=
      exp_two_pi_mul_I_mod_eq N k (n + 1)
    have hm0 :
        Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) * (r.1 : ℂ) / (N : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) * (n : ℂ) / (N : ℂ)) :=
      exp_two_pi_mul_I_mod_eq N k n
    rw [hm1, hm0, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp1, mul_smul, smul_comm, map_smul, ← smul_sub, resolventOp_symm_apply]

/-- `periodicSolution A hA N w` solves `x (n + 1) = A (x n) + w n` whenever `w` is `N`-periodic
(`Lemma \ref{perio}`). -/
theorem isDynSolution_periodicSolution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1)
    (N : ℕ) [NeZero N] {w : ℕ → H} (hw : IsPeriodicSeq N w) :
    IsDynSolution A w (periodicSolution A hA N w) := by
  intro n
  rw [← sub_eq_iff_eq_add']
  have hstep := idft_step_sub_apply A hA N (periodicSolutionHat A hA N w) n
  change periodicExtend N (fun r : Fin N ↦ (hilbertDFT H N).symm (periodicSolutionHat A hA N w) r)
      (n + 1) -
    A (periodicExtend N (fun r : Fin N ↦ (hilbertDFT H N).symm (periodicSolutionHat A hA N w) r)
      n) = w n
  rw [hstep]
  let r : Fin N := ⟨n % N, Nat.mod_lt n (NeZero.pos N)⟩
  have hterm :
      ((Real.sqrt N : ℂ)⁻¹) • ∑ k : Fin N,
          Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) * ((n % N : ℕ) : ℂ) / (N : ℂ)) •
            ((resolventOp A hA N k).symm (periodicSolutionHat A hA N w k)) =
        (hilbertDFT H N).symm (hilbertDFT H N (periodicFold N w)) r := by
    rw [hilbertDFT_symm_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [periodicSolutionHat_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [hterm, LinearIsometryEquiv.symm_apply_apply, periodicFold_apply]
  exact periodicExtend_periodicFold hw n

private lemma idft_step_sub_periodicFold {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1)
    (N : ℕ) [NeZero N] {w y : ℕ → H} (hy_per : IsPeriodicSeq N y)
    (hy_sol : IsDynSolution A w y) (s : Fin N) :
    ((Real.sqrt N : ℂ)⁻¹) • ∑ k : Fin N,
        Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) * (s.1 : ℂ) / (N : ℂ)) •
          ((resolventOp A hA N k).symm (hilbertDFT H N (periodicFold N y) k)) =
      w s.1 := by
  have h1 := idft_step_sub_apply A hA N (hilbertDFT H N (periodicFold N y)) s.1
  have hmod : s.1 % N = s.1 := Nat.mod_eq_of_lt s.2
  rw [hmod] at h1
  have hy_fun :
      periodicExtend N
          (fun t : Fin N ↦ (hilbertDFT H N).symm (hilbertDFT H N (periodicFold N y)) t) =
        y := by
    ext n
    have h_eq_fold :
        (fun t : Fin N ↦ (hilbertDFT H N).symm (hilbertDFT H N (periodicFold N y)) t) =
          fun t : Fin N ↦ periodicFold N y t := by
      ext t
      rw [LinearIsometryEquiv.symm_apply_apply]
    rw [h_eq_fold]
    exact periodicExtend_periodicFold hy_per n
  rw [hy_fun, hy_sol s.1, add_sub_cancel_left] at h1
  exact h1.symm

/-- Uniqueness of the `N`-periodic solution to `x (n + 1) = A (x n) + w n` (`Lemma \ref{perio}`). -/
theorem periodicSolution_unique {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1)
    (N : ℕ) [NeZero N] {w y : ℕ → H} (hw : IsPeriodicSeq N w)
    (hy_per : IsPeriodicSeq N y) (hy_sol : IsDynSolution A w y) :
    y = periodicSolution A hA N w := by
  have hcoeff_eq : ∀ k : Fin N,
      (resolventOp A hA N k).symm (hilbertDFT H N (periodicFold N y) k) =
        (resolventOp A hA N k).symm (periodicSolutionHat A hA N w k) := by
    let u₁ : HilbertPow H N := WithLp.toLp 2 fun k : Fin N ↦
      (resolventOp A hA N k).symm (hilbertDFT H N (periodicFold N y) k)
    let u₂ : HilbertPow H N := WithLp.toLp 2 fun k : Fin N ↦
      (resolventOp A hA N k).symm (periodicSolutionHat A hA N w k)
    have hu : (hilbertDFT H N).symm u₁ = (hilbertDFT H N).symm u₂ := by
      ext s
      have h1s := idft_step_sub_periodicFold A hA N hy_per hy_sol s
      have h2s := idft_step_sub_periodicFold A hA N
        (isPeriodicSeq_periodicSolution A hA N w)
        (isDynSolution_periodicSolution A hA N hw) s
      simp_rw [hilbertDFT_periodicSolution] at h2s
      calc
        (hilbertDFT H N).symm u₁ s
          = ((Real.sqrt N : ℂ)⁻¹) • ∑ k : Fin N,
              Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) * (s.1 : ℂ) / (N : ℂ)) •
                ((resolventOp A hA N k).symm (hilbertDFT H N (periodicFold N y) k)) := rfl
        _ = w s.1 := h1s
        _ = ((Real.sqrt N : ℂ)⁻¹) • ∑ k : Fin N,
              Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) * (s.1 : ℂ) / (N : ℂ)) •
                ((resolventOp A hA N k).symm (periodicSolutionHat A hA N w k)) := h2s.symm
        _ = (hilbertDFT H N).symm u₂ s := rfl
    have hu12 : u₁ = u₂ := (hilbertDFT H N).symm.injective hu
    intro k
    exact congrFun (congrArg WithLp.ofLp hu12) k
  have hfold_eq : periodicFold N y = (hilbertDFT H N).symm (periodicSolutionHat A hA N w) := by
    apply (hilbertDFT H N).injective
    ext k
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (resolventOp A hA N k).symm.injective (hcoeff_eq k)
  ext n
  rw [← periodicExtend_periodicFold hy_per n, periodicSolution]
  congr 1
  ext r
  exact congrFun (congrArg WithLp.ofLp hfold_eq) r

/-- Existence and uniqueness of an `N`-periodic solution to `x (n + 1) = A (x n) + w n` for
`‖A‖ < 1` (`Lemma \ref{perio}`). -/
theorem existsUnique_periodicSolution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1)
    (N : ℕ) [NeZero N] {w : ℕ → H} (hw : IsPeriodicSeq N w) :
    ∃! x_p : ℕ → H, IsPeriodicSeq N x_p ∧ IsDynSolution A w x_p :=
  ⟨periodicSolution A hA N w,
    ⟨isPeriodicSeq_periodicSolution A hA N w,
      isDynSolution_periodicSolution A hA N hw⟩,
    fun _ ⟨hy_per, hy_sol⟩ ↦ periodicSolution_unique A hA N hw hy_per hy_sol⟩

/-! ### General Trajectory Decomposition and Residue Asymptotics
(`\eqref{general}`--`\eqref{lim_meas}`) -/

private lemma clm_pow_succ_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (m : ℕ) (v : H) :
    (A ^ (m + 1)) v = A ((A ^ m) v) := by
  rw [pow_succ']
  rfl

private lemma clm_one_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : H) : (1 : H →L[ℂ] H) v = v :=
  rfl

private lemma clm_norm_pow_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (m : ℕ) : ‖A ^ m‖ ≤ ‖A‖ ^ m := by
  induction m with
  | zero =>
    rw [pow_zero]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    simp
  | succ m ih =>
    rw [pow_succ', pow_succ']
    calc
      ‖A * A ^ m‖ ≤ ‖A‖ * ‖A ^ m‖ := ContinuousLinearMap.opNorm_comp_le A (A ^ m)
      _ ≤ ‖A‖ * ‖A‖ ^ m := mul_le_mul_of_nonneg_left ih (norm_nonneg A)

/-- Closed-form solution `x n = A^n (x 0) + ∑_{k < n} A^{n - 1 - k} (w k)` of the discrete
dynamical system (`\eqref{general}`). -/
theorem dynSolution_eq_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) {w x : ℕ → H} (hx : IsDynSolution A w x) (n : ℕ) :
    x n = (A ^ n) (x 0) + ∑ k ∈ Finset.range n, (A ^ (n - 1 - k)) (w k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hx n, ih, map_add, map_sum, Finset.sum_range_succ, clm_pow_succ_apply,
      Nat.add_sub_cancel, Nat.sub_self, pow_zero, clm_one_apply, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hsub : n - k = (n - 1 - k) + 1 := by omega
    rw [hsub, clm_pow_succ_apply]

/-- Transient-plus-periodic decomposition `x n = A^n (x 0 - x_p 0) + x_p n` for any solution `x`
driven by an `N`-periodic source `w` (`\eqref{GS}`). -/
theorem dynSolution_eq_transient_add_periodic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1)
    (N : ℕ) [NeZero N] {w x : ℕ → H} (hw : IsPeriodicSeq N w) (hx : IsDynSolution A w x)
    (n : ℕ) :
    x n = (A ^ n) (x 0 - periodicSolution A hA N w 0) + periodicSolution A hA N w n := by
  have hdiff : ∀ m : ℕ, x m - periodicSolution A hA N w m =
      (A ^ m) (x 0 - periodicSolution A hA N w 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [hx m, isDynSolution_periodicSolution A hA N hw m, add_sub_add_right_eq_sub, ← map_sub,
        ih, clm_pow_succ_apply]
  exact eq_add_of_sub_eq (hdiff n)

/-- Exponential decay of the transient `x (N * k + r) - x_p r` along each residue progression
`k ↦ N * k + r`. -/
theorem tendsto_dynSolution_residue {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1)
    (N : ℕ) [NeZero N] {w x : ℕ → H} (hw : IsPeriodicSeq N w) (hx : IsDynSolution A w x)
    (r : Fin N) :
    Filter.Tendsto (fun k : ℕ ↦ x (N * k + r.1)) Filter.atTop
      (nhds (periodicSolution A hA N w r.1)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_le : ∀ k : ℕ,
      ‖x (N * k + r.1) - periodicSolution A hA N w r.1‖ ≤
        ‖x 0 - periodicSolution A hA N w 0‖ * ‖A‖ ^ k := by
    intro k
    have hper : periodicSolution A hA N w (N * k + r.1) = periodicSolution A hA N w r.1 :=
      (isPeriodicSeq_periodicSolution A hA N w).mul_add k r
    rw [← hper, dynSolution_eq_transient_add_periodic A hA N hw hx, add_sub_cancel_right]
    have hpow_le : ‖A ^ (N * k + r.1)‖ ≤ ‖A‖ ^ k := by
      calc
        ‖A ^ (N * k + r.1)‖ ≤ ‖A‖ ^ (N * k + r.1) := clm_norm_pow_le A (N * k + r.1)
        _ ≤ ‖A‖ ^ k := by
          refine pow_le_pow_of_le_one (norm_nonneg A) hA.le ?_
          have hN1 : 1 ≤ N := NeZero.pos N
          calc
            k = 1 * k := (one_mul k).symm
            _ ≤ N * k := Nat.mul_le_mul_right k hN1
            _ ≤ N * k + r.1 := Nat.le_add_right _ _
    calc
      ‖(A ^ (N * k + r.1)) (x 0 - periodicSolution A hA N w 0)‖
        ≤ ‖A ^ (N * k + r.1)‖ * ‖x 0 - periodicSolution A hA N w 0‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖A‖ ^ k * ‖x 0 - periodicSolution A hA N w 0‖ := by gcongr
      _ = ‖x 0 - periodicSolution A hA N w 0‖ * ‖A‖ ^ k := mul_comm _ _
  have hlim :
      Filter.Tendsto (fun k : ℕ ↦ ‖x 0 - periodicSolution A hA N w 0‖ * ‖A‖ ^ k)
        Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg A) hA).const_mul
      ‖x 0 - periodicSolution A hA N w 0‖
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le hlim

/-- Asymptotic convergence of space-time samples `⟪g_j, x (N * k + r)⟫` to the periodic
equilibrium samples `⟪g_j, x_p r⟫` (`\eqref{lim_meas}`). -/
theorem tendsto_inner_dynSolution_residue {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1)
    (N : ℕ) [NeZero N] {w x : ℕ → H} (hw : IsPeriodicSeq N w) (hx : IsDynSolution A w x)
    (g_j : H) (r : Fin N) :
    Filter.Tendsto (fun k : ℕ ↦ ⟪g_j, x (N * k + r.1)⟫_ℂ) Filter.atTop
      (nhds ⟪g_j, periodicSolution A hA N w r.1⟫_ℂ) :=
  ((innerSL ℂ g_j).continuous.tendsto _).comp (tendsto_dynSolution_residue A hA N hw hx r)

/-! ### Space-Time Sample Matrix in `\mathcal{M}_N` (`Remark 2.1(1)`) -/

private lemma norm_dynSolution_bdd {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1)
    (N : ℕ) [NeZero N] {w x : ℕ → H} (hw : IsPeriodicSeq N w) (hx : IsDynSolution A w x) :
    ∃ M : ℝ, ∀ n : ℕ, ‖x n‖ ≤ M := by
  let S : Finset ℝ := Finset.univ.image fun r : Fin N ↦ ‖periodicSolution A hA N w r.1‖
  have hS_ne : S.Nonempty := Finset.univ_nonempty.image _
  refine ⟨‖x 0 - periodicSolution A hA N w 0‖ + S.max' hS_ne, fun n ↦ ?_⟩
  rw [dynSolution_eq_transient_add_periodic A hA N hw hx n]
  have htr : ‖(A ^ n) (x 0 - periodicSolution A hA N w 0)‖ ≤
      ‖x 0 - periodicSolution A hA N w 0‖ := by
    calc
      ‖(A ^ n) (x 0 - periodicSolution A hA N w 0)‖
        ≤ ‖A ^ n‖ * ‖x 0 - periodicSolution A hA N w 0‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖A‖ ^ n * ‖x 0 - periodicSolution A hA N w 0‖ := by
          gcongr
          exact clm_norm_pow_le A n
      _ ≤ 1 * ‖x 0 - periodicSolution A hA N w 0‖ := by
          gcongr
          exact pow_le_one₀ (norm_nonneg A) hA.le
      _ = ‖x 0 - periodicSolution A hA N w 0‖ := one_mul _
  have hper_eq :
      periodicSolution A hA N w n =
        periodicSolution A hA N w (⟨n % N, Nat.mod_lt n (NeZero.pos N)⟩ : Fin N).1 :=
    (periodicExtend_periodicFold (isPeriodicSeq_periodicSolution A hA N w) n).symm
  have hper_le : ‖periodicSolution A hA N w n‖ ≤ S.max' hS_ne := by
    rw [hper_eq]
    exact Finset.le_max' S _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  exact (norm_add_le _ _).trans (add_le_add htr hper_le)

/-- The space-time sample matrix `Y(x)_{n, j} = ⟪g_j, x n⟫` in `\mathcal{B}(\ell^2, \ell^\infty)`
associated with a Bessel sequence `g` and a trajectory `x` of `x (n + 1) = A (x n) + w n`. -/
noncomputable def sampleMatrix {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1)
    (N : ℕ) [NeZero N] {g : J → H} (hg : IsBesselSequence g)
    {w x : ℕ → H} (hw : IsPeriodicSeq N w) (hx : IsDynSolution A w x) :
    BoundedRowMatrix J :=
  ⟨fun n : ℕ ↦ analysisCLM hg (x n),
    memℓp_infty (by
      obtain ⟨M, hM⟩ := norm_dynSolution_bdd A hA N hw hx
      refine ⟨‖analysisCLM hg‖ * max M 0, ?_⟩
      rintro _ ⟨n, rfl⟩
      calc
        ‖analysisCLM hg (x n)‖ ≤ ‖analysisCLM hg‖ * ‖x n‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖analysisCLM hg‖ * max M 0 := by
          gcongr
          exact (hM n).trans (le_max_left _ _))⟩

@[simp]
theorem sampleMatrix_apply {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1)
    (N : ℕ) [NeZero N] {g : J → H} (hg : IsBesselSequence g)
    {w x : ℕ → H} (hw : IsPeriodicSeq N w) (hx : IsDynSolution A w x)
    (n : ℕ) (j : J) :
    sampleMatrix A hA N hg hw hx n j = ⟪g j, x n⟫_ℂ :=
  rfl

/-- Every space-time sample matrix `sampleMatrix A hA N hg hw hx` belongs to the closed
periodic-limit subspace `\mathcal{M}_N` (`Remark 2.1(1)`). -/
theorem sampleMatrix_mem_periodicLimitSubspace {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1)
    (N : ℕ) [NeZero N] {g : J → H} (hg : IsBesselSequence g)
    {w x : ℕ → H} (hw : IsPeriodicSeq N w) (hx : IsDynSolution A w x) :
    sampleMatrix A hA N hg hw hx ∈ periodicLimitSubspace N J := by
  intro r
  refine ⟨analysisCLM hg (periodicSolution A hA N w r.1), ?_⟩
  exact ((analysisCLM hg).continuous.tendsto _).comp (tendsto_dynSolution_residue A hA N hw hx r)

/-- The space-time sample matrix packaged directly as an element of `periodicLimitSubspace N J`
(`\mathcal{M}_N`). -/
noncomputable def sampleMatrixSubspace {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1)
    (N : ℕ) [NeZero N] {g : J → H} (hg : IsBesselSequence g)
    {w x : ℕ → H} (hw : IsPeriodicSeq N w) (hx : IsDynSolution A w x) :
    periodicLimitSubspace N J :=
  ⟨sampleMatrix A hA N hg hw hx, sampleMatrix_mem_periodicLimitSubspace A hA N hg hw hx⟩

@[simp]
theorem residueLimit_sampleMatrixSubspace {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1)
    (N : ℕ) [NeZero N] {g : J → H} (hg : IsBesselSequence g)
    {w x : ℕ → H} (hw : IsPeriodicSeq N w) (hx : IsDynSolution A w x) (r : Fin N) :
    residueLimit (sampleMatrixSubspace A hA N hg hw hx) r =
      analysisCLM hg (periodicSolution A hA N w r.1) :=
  residueLimit_unique _ r
    (((analysisCLM hg).continuous.tendsto _).comp (tendsto_dynSolution_residue A hA N hw hx r))

end Papers.arxiv_2408_06934
