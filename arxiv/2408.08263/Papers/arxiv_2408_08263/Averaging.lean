/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhen Qin, Fabio Pasqualetti, Danielle S.
   Bassett, Marcel van Gerven, "Vibrational Control of Complex Networks", arXiv:2408.08263v2,
   https://arxiv.org/abs/2408.08263v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08263.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Averaged Systems, Functioning Networks, and Section III Errata Counterexamples

Formalization of Section III of *Vibrational Control of Complex Networks* (`arXiv:2408.08263v2`):

1. **Repaired averaging lemma (`lemma_averaged_repaired`)**: finite-horizon class-$\mathcal{K}$
   (`ODE.IsClassK`) approximation in the transformed coordinates `z(s) = Ψ⁻¹(s) x(s)` and uniform
   exponential stability transfer for `0 < ε < ε₀` when `Abar` is Hurwitz stable (both in original
   timescale `t = ε s` and fast timescale `s`), proved from uniform zero Cesàro mean
   (`ODE.HasUniformZeroMean`) alone via Bogoliubov's moving-window averaging.
2. **Erratum 1 counterexamples**:
   - `erratum_1_unbounded_fundamental_matrix`: a 3-node negative-diagonal network `A`
     (`∀ i, A i i < 0`) and a strictly off-diagonal admissible zero-mean `2π`-periodic vibration
     `V(s)` (`∀ s i, V s i i = 0`, supported on existing arcs of `networkDigraph A`) for which
     every invertible fundamental matrix of `Ψ'(s) = V(s) Ψ(s)` is unbounded on `[0, ∞)`
     (disproving `main.tex:162`).
   - `erratum_1_original_coord_approximation_fails`: for `A = [[-1, 0], [1, -1]]` and `2π`-periodic
     zero-mean admissible `V(s) = [[0, 0], [2 sin s, 0]]`, `V` realizes `Abar = A` via
     mean-identity `Ψ(s) = [[1, 0], [-2 cos s, 1]]`, while the principal transition matrix
     `Φ(s) = [[1, 0], [2 - 2 cos s, 1]]` (`Φ(0) = 1`, `Φ⁻¹(s) A Φ(s) = A`) shows that solutions
     starting at `z(0) = x(0) = xbar(0) = ![1, 0]` satisfy `Φ⁻¹(s) x(s) = xbar(s)` yet
     `x(π) - xbar(π) → ![0, 4] ≠ 0` as `ε → 0⁺` (disproving literal Lemma 1(i) at
     `main.tex:177` without the `Ψ⁻¹` coordinate transformation).
3. **Figure 1 functioning-network benchmark (`example_fig1_functioning_network`)**: exact
   verification of the 5-node example from Figure 1 (`main.tex:197–235`).

## Source correspondence

- `main.tex:140–255` (Section III, Lemma 1, Figure 1).
- See `README.md#formalization-notes` (Note 1).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Matrix intervalIntegral

namespace Papers.arxiv_2408_08263

/-! ### 1. Repaired Averaging Lemma: Class-K Approximation and Stability Transfer -/

/-- Repaired Lemma 1: under uniform boundedness of `Ψ` and `Ψinv` on
`[0, ∞)` and entrywise uniform zero Cesàro mean of `Ψinv s * A * Ψ s - Abar` (`main.tex:170`,
Khalil Theorem 10.4):
(i) for every `T ≥ 0`, there exists a class-$\mathcal{K}$ function `κ` (`ODE.IsClassK κ`) such that
    `‖Ψinv s *ᵥ x s - xbar s‖ ≤ κ ε * ‖xbar 0‖` on `[0, T / ε]` whenever `Ψinv 0 *ᵥ x 0 = xbar 0`;
(ii) if `Abar` is Hurwitz stable, then for all `0 < ε < ε₀` both the original-timescale system
    `x'(t) = (A + ε⁻¹ V(t / ε)) x(t)` and the fast-timescale system `x'(s) = (ε A + V s) x(s)` are
    uniformly exponentially stable. -/
theorem lemma_averaged_repaired {n : ℕ} {A Abar : Matrix (Fin n) (Fin n) ℝ}
    {V Ψ Ψinv : ℝ → Matrix (Fin n) (Fin n) ℝ} {MΨ MΨinv : ℝ}
    (hΨinv_cont : ContinuousOn Ψinv (Ici 0))
    (hΨ_deriv : ∀ s ∈ Ici (0 : ℝ), ∀ i j,
      HasDerivWithinAt (fun r ↦ Ψ r i j) ((V s * Ψ s) i j) (Ici 0) s)
    (hΨ_mul : ∀ s ∈ Ici (0 : ℝ), Ψ s * Ψinv s = 1)
    (hΨinv_mul : ∀ s ∈ Ici (0 : ℝ), Ψinv s * Ψ s = 1)
    (hΨ_bdd : ∀ s ∈ Ici (0 : ℝ), ∀ i j, |Ψ s i j| ≤ MΨ)
    (hΨinv_bdd : ∀ s ∈ Ici (0 : ℝ), ∀ i j, |Ψinv s i j| ≤ MΨinv)
    (havg : ∀ i j, ODE.HasUniformZeroMean (fun s ↦ (Ψinv s * A * Ψ s - Abar) i j)) :
    (∀ T ≥ (0 : ℝ), ∃ κ : ℝ → ℝ, ODE.IsClassK κ ∧ ∀ ε > (0 : ℝ), ∀ x xbar : ℝ → Fin n → ℝ,
      ContinuousOn x (Ici 0) →
      (∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt x ((ε • A + V s) *ᵥ x s) (Ici 0) s) →
      ContinuousOn xbar (Ici 0) →
      (∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt xbar ((ε • Abar) *ᵥ xbar s) (Ici 0) s) →
      Ψinv 0 *ᵥ x 0 = xbar 0 →
      ∀ s ∈ Icc (0 : ℝ) (T / ε), ‖Ψinv s *ᵥ x s - xbar s‖ ≤ κ ε * ‖xbar 0‖) ∧
    (Abar.IsHurwitzStable →
      ∃ ε₀ > (0 : ℝ),
        (∀ ε ∈ Ioo (0 : ℝ) ε₀, IsExponentiallyStabilized A (fun t ↦ ε⁻¹ • V (t / ε))) ∧
        (∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ s₀ ≥ (0 : ℝ),
          ∀ x : ℝ → Fin n → ℝ, ContinuousOn x (Ici s₀) →
            (∀ s ∈ Ici s₀, HasDerivWithinAt x ((ε • A + V s) *ᵥ x s) (Ici s₀) s) →
            ∀ s ≥ s₀, ‖x s‖ ≤ K * Real.exp (-α * ε * (s - s₀)) * ‖x s₀‖)) := by
  refine ⟨fun T hT ↦ Matrix.exists_classK_norm_inv_mulVec_sub_le hΨinv_cont hΨ_deriv
    hΨ_mul hΨinv_mul hΨ_bdd hΨinv_bdd havg hT, fun hHur ↦ ?_⟩
  obtain ⟨ε₀, hε₀, K, hK, α, hα, hslow⟩ :=
    Matrix.exists_eps_expDecay_of_hasUniformZeroMean hΨinv_cont hΨ_deriv
      hΨ_mul hΨinv_mul hΨ_bdd hΨinv_bdd havg hHur
  have hslow_clm : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ s₀ ≥ (0 : ℝ), ∀ x : ℝ → Fin n → ℝ,
      ContinuousOn x (Ici s₀) →
      (∀ s ∈ Ici s₀, HasDerivWithinAt x ((ε • A.toMulVecCLM + (V s).toMulVecCLM) (x s))
        (Ici s₀) s) →
      ∀ s ≥ s₀, ‖x s‖ ≤ K * Real.exp (-α * ε * (s - s₀)) * ‖x s₀‖ :=
    fun ε hε s₀ hs₀ y hy hy' s hs ↦ hslow ε hε s₀ hs₀ y hy (fun r hr ↦ by
      convert hy' r hr using 1; simp [Matrix.add_mulVec, Matrix.smul_mulVec]) s hs
  have hrescaled := ODE.exists_eps_expDecay_rescaled_of_slow_decay hslow_clm
  refine ⟨ε₀, hε₀, fun ε hε ↦ ⟨K, hK, α, hα, fun t₀ ht₀ x hx_cont hx_deriv t ht ↦ ?_⟩,
    K, hK, α, hα, hslow⟩
  refine hrescaled ε hε t₀ ht₀ x hx_cont (fun r hr ↦ ?_) t ht
  convert hx_deriv r hr using 1
  simp [Matrix.add_mulVec, Matrix.smul_mulVec]

/-! ### 2. Erratum 1 Counterexamples -/

/-- For the 3-node negative-diagonal network `A = [[-1, 1, 0], [0, -1, 1], [0, 0, -1]]`, the
strictly off-diagonal `2π`-periodic zero-mean matrix
`V(s) = [[0, cos s, 0], [0, 0, sin s], [0, 0, 0]]` is an admissible vibration supported on
`networkDigraph A`, yet every invertible fundamental matrix `Ψtilde(s)` solving
`Ψtilde'(s) = V(s) Ψtilde(s)` is unbounded on `[0, ∞)` (disproving `main.tex:162`). -/
theorem erratum_1_unbounded_fundamental_matrix :
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![-1, 1, 0], ![0, -1, 1], ![0, 0, -1]]
    let V : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun s ↦ Matrix.of ![![0, Real.cos s, 0], ![0, 0, Real.sin s], ![0, 0, 0]]
    (∀ i, A i i < 0) ∧
      (∀ s i, V s i i = 0) ∧
      IsAdmissibleVibration A V ∧
      Function.Periodic V (2 * Real.pi) ∧
      (∀ i j, ∫ s in (0 : ℝ)..(2 * Real.pi), V s i j = 0) ∧
      ∀ (Ψtilde : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
        (∀ s : ℝ, ∀ i j, HasDerivAt (fun r ↦ Ψtilde r i j) ((V s * Ψtilde s) i j) s) →
        IsUnit (Ψtilde 0).det →
        ∀ M : ℝ, ∃ s ≥ (0 : ℝ), ∃ i j, M < |Ψtilde s i j| := by
  dsimp only
  set A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![-1, 1, 0], ![0, -1, 1], ![0, 0, -1]]
  set V : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun s ↦ Matrix.of ![![0, Real.cos s, 0], ![0, 0, Real.sin s], ![0, 0, 0]]
  have hdiag : ∀ i, A i i < 0 := fun i ↦ by fin_cases i <;> simp [A]
  have hVdiag : ∀ s i, V s i i = 0 := fun s i ↦ by fin_cases i <;> simp [V]
  have hVad : IsAdmissibleVibration A V := by
    refine ⟨fun i j ↦ ?_, fun i j hij s ↦ by
      fin_cases i <;> fin_cases j <;> simp [A] at hij <;> simp [V]⟩
    fin_cases i <;> fin_cases j
    · refine ⟨1, fun _ ↦ 0, fun _ ↦ 0, one_pos, ?_, fun s ↦ by simp [V]⟩
      simpa only [abs_zero] using summable_zero
    · refine ⟨1, fun ℓ ↦ if ℓ = 0 then 1 else 0, fun _ ↦ Real.pi / 2, one_pos,
        summable_of_ne_finset_zero (s := {0}) (fun ℓ hℓ ↦ by
          simp only [Finset.mem_singleton] at hℓ; simp [hℓ]),
        fun s ↦ ?_⟩
      rw [tsum_eq_single 0 (fun ℓ hℓ ↦ by simp [hℓ])]
      simp [V, Real.sin_add_pi_div_two]
    · refine ⟨1, fun _ ↦ 0, fun _ ↦ 0, one_pos, ?_, fun s ↦ by simp [V]⟩
      simpa only [abs_zero] using summable_zero
    · refine ⟨1, fun _ ↦ 0, fun _ ↦ 0, one_pos, ?_, fun s ↦ by simp [V]⟩
      simpa only [abs_zero] using summable_zero
    · refine ⟨1, fun _ ↦ 0, fun _ ↦ 0, one_pos, ?_, fun s ↦ by simp [V]⟩
      simpa only [abs_zero] using summable_zero
    · refine ⟨1, fun ℓ ↦ if ℓ = 0 then 1 else 0, fun _ ↦ 0, one_pos,
        summable_of_ne_finset_zero (s := {0}) (fun ℓ hℓ ↦ by
          simp only [Finset.mem_singleton] at hℓ; simp [hℓ]),
        fun s ↦ ?_⟩
      rw [tsum_eq_single 0 (fun ℓ hℓ ↦ by simp [hℓ])]
      simp [V]
    · refine ⟨1, fun _ ↦ 0, fun _ ↦ 0, one_pos, ?_, fun s ↦ by simp [V]⟩
      simpa only [abs_zero] using summable_zero
    · refine ⟨1, fun _ ↦ 0, fun _ ↦ 0, one_pos, ?_, fun s ↦ by simp [V]⟩
      simpa only [abs_zero] using summable_zero
    · refine ⟨1, fun _ ↦ 0, fun _ ↦ 0, one_pos, ?_, fun s ↦ by simp [V]⟩
      simpa only [abs_zero] using summable_zero
  have hper : Function.Periodic V (2 * Real.pi) := fun s ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hmean : ∀ i j, ∫ s in (0 : ℝ)..(2 * Real.pi), V s i j = 0 := fun i j ↦ by
    have hcos : ∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos s = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_sin x)
        (Real.continuous_cos.intervalIntegrable _ _)]
      simp [Real.sin_two_pi]
    have hsin : ∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin s = 0 := by
      have h : ∫ s in (0 : ℝ)..(2 * Real.pi), (-Real.sin s) = 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun x _ ↦ (Real.hasDerivAt_cos x).congr_deriv rfl)
            (Real.continuous_sin.neg.intervalIntegrable _ _)]
        simp [Real.cos_two_pi]
      rw [intervalIntegral.integral_neg] at h
      linarith
    fin_cases i <;> fin_cases j <;> simp [V, hcos, hsin]
  refine ⟨hdiag, hVdiag, hVad, hper, hmean, fun Ψtilde hΨd hdet M ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦ Real.sin s - s / 2 - Real.sin (2 * s) / 4
  let Ψ : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun s ↦ Matrix.of ![![1, Real.sin s, g s], ![0, 1, 1 - Real.cos s], ![0, 0, 1]]
  let Ψinv : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun s ↦ Matrix.of
      ![![1, -Real.sin s, Real.sin s * (1 - Real.cos s) - g s],
        ![0, 1, Real.cos s - 1],
        ![0, 0, 1]]
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (Real.cos s * (1 - Real.cos s)) s := fun s ↦ by
    have h1 := Real.hasDerivAt_sin s
    have h2 : HasDerivAt (fun r : ℝ ↦ r / 2) (1 / 2) s := by
      simpa using (hasDerivAt_id s).div_const 2
    have h3 : HasDerivAt (fun r : ℝ ↦ Real.sin (2 * r) / 4) (Real.cos (2 * s) / 2) s := by
      have harg : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 s := by
        simpa using (hasDerivAt_id s).const_mul 2
      have hc := ((Real.hasDerivAt_sin (2 * s)).comp s harg).div_const 4
      exact hc.congr_deriv (by ring)
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    rw [Real.cos_two_mul]
    ring
  have hΨ_mul1 : ∀ s : ℝ, Ψ s * Ψinv s = 1 := fun s ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ψ, Ψinv, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have hΨ_mul2 : ∀ s : ℝ, Ψinv s * Ψ s = 1 := fun s ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ψ, Ψinv, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have hΨ_deriv : ∀ s : ℝ, ∀ i j, HasDerivAt (fun r ↦ Ψ r i j) ((V s * Ψ s) i j) s := by
    intro s i j
    fin_cases i <;> fin_cases j
    · simpa [Ψ, V, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (1 : ℝ)
    · simpa [Ψ, V, Matrix.mul_apply, Fin.sum_univ_three] using Real.hasDerivAt_sin s
    · simpa [Ψ, V, Matrix.mul_apply, Fin.sum_univ_three] using hg_deriv s
    · simpa [Ψ, V, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (0 : ℝ)
    · simpa [Ψ, V, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (1 : ℝ)
    · have hc := (hasDerivAt_const s (1 : ℝ)).fun_sub (Real.hasDerivAt_cos s)
      simpa [Ψ, V, Matrix.mul_apply, Fin.sum_univ_three] using hc
    · simpa [Ψ, V, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (0 : ℝ)
    · simpa [Ψ, V, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (0 : ℝ)
    · simpa [Ψ, V, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (1 : ℝ)
  have hΨinvc : Continuous Ψinv := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [Ψinv, g, Matrix.of_apply] <;> fun_prop
  have hΨinv_deriv := hasDerivAt_inv_of_mul_eq_one hΨinvc hΨ_deriv hΨ_mul1 hΨ_mul2
  have hconst_prod : ∀ s : ℝ, Ψinv s * Ψtilde s = Ψtilde 0 := by
    have hderiv0 : ∀ s : ℝ, ∀ i j,
        HasDerivAt (fun r ↦ (Ψinv r * Ψtilde r) i j) 0 s := fun s i j ↦ by
      simp only [Matrix.mul_apply]
      have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
        (hΨinv_deriv s i k).fun_mul (hΨd s k j)
      refine hsum.congr_deriv ?_
      simp only [Finset.sum_add_distrib, Matrix.mul_apply]
      calc (∑ x : Fin 3, -(∑ x_1 : Fin 3, Ψinv s i x_1 * V s x_1 x) * Ψtilde s x j) +
            ∑ x : Fin 3, Ψinv s i x * ∑ x_1 : Fin 3, V s x x_1 * Ψtilde s x_1 j
          = -(∑ x : Fin 3, ∑ x_1 : Fin 3, Ψinv s i x_1 * V s x_1 x * Ψtilde s x j) +
            ∑ x : Fin 3, ∑ x_1 : Fin 3, Ψinv s i x * (V s x x_1 * Ψtilde s x_1 j) := by
            simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
        _ = 0 := by
            rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
              (f := fun x x_1 ↦ Ψinv s i x_1 * V s x_1 x * Ψtilde s x j)]
            simp only [mul_assoc, neg_add_cancel]
    have hΨinv0 : Ψinv 0 = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Ψinv, g]
    intro s
    ext i j
    have hc := is_const_of_deriv_eq_zero (fun r ↦ (hderiv0 r i j).differentiableAt)
      (fun r ↦ (hderiv0 r i j).deriv) s 0
    simpa [hΨinv0, Matrix.one_mul] using hc
  have hΨ_eq : ∀ s : ℝ, Ψ s = Ψtilde s * (Ψtilde 0)⁻¹ := fun s ↦ by
    have hmul := congrArg (fun N ↦ Ψ s * N) (hconst_prod s)
    rw [← Matrix.mul_assoc, hΨ_mul1 s, Matrix.one_mul] at hmul
    calc Ψ s = Ψ s * (Ψtilde 0 * (Ψtilde 0)⁻¹) := by
          rw [Matrix.mul_nonsing_inv (Ψtilde 0) hdet, Matrix.mul_one]
      _ = (Ψ s * Ψtilde 0) * (Ψtilde 0)⁻¹ := by rw [Matrix.mul_assoc]
      _ = Ψtilde s * (Ψtilde 0)⁻¹ := by rw [← hmul]
  have hg_nat : ∀ k : ℕ, g ((k : ℝ) * (2 * Real.pi)) = -(k : ℝ) * Real.pi := fun k ↦ by
    have hs1 : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi (2 * k)
    have hs2 : Real.sin (2 * ((k : ℝ) * (2 * Real.pi))) = 0 := by
      rw [show 2 * ((k : ℝ) * (2 * Real.pi)) = ((4 * k : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi (4 * k)
    dsimp only [g]
    rw [hs1, hs2]
    ring
  let Cinv : Matrix (Fin 3) (Fin 3) ℝ := (Ψtilde 0)⁻¹
  let B : ℝ := |Cinv 0 2| + |Cinv 1 2| + |Cinv 2 2|
  obtain ⟨k, hk⟩ := exists_nat_gt ((max M 0 * (B + 1)) / Real.pi)
  refine ⟨(k : ℝ) * (2 * Real.pi), mul_nonneg (Nat.cast_nonneg k) (by positivity), ?_⟩
  by_contra hle
  push Not at hle
  have hbd : ∀ i j, |Ψtilde ((k : ℝ) * (2 * Real.pi)) i j| ≤ max M 0 := fun i j ↦
    (hle i j).trans (le_max_left _ _)
  have hΨ_le : |Ψ ((k : ℝ) * (2 * Real.pi)) 0 2| ≤ max M 0 * B := by
    rw [hΨ_eq, Matrix.mul_apply, Fin.sum_univ_three]
    set s₀ : ℝ := (k : ℝ) * (2 * Real.pi)
    calc |Ψtilde s₀ 0 0 * Cinv 0 2 + Ψtilde s₀ 0 1 * Cinv 1 2 + Ψtilde s₀ 0 2 * Cinv 2 2|
        ≤ |Ψtilde s₀ 0 0 * Cinv 0 2 + Ψtilde s₀ 0 1 * Cinv 1 2| +
            |Ψtilde s₀ 0 2 * Cinv 2 2| := abs_add_le _ _
      _ ≤ |Ψtilde s₀ 0 0 * Cinv 0 2| + |Ψtilde s₀ 0 1 * Cinv 1 2| +
            |Ψtilde s₀ 0 2 * Cinv 2 2| := add_le_add_left (abs_add_le _ _) _
      _ = |Ψtilde s₀ 0 0| * |Cinv 0 2| + |Ψtilde s₀ 0 1| * |Cinv 1 2| +
            |Ψtilde s₀ 0 2| * |Cinv 2 2| := by rw [abs_mul, abs_mul, abs_mul]
      _ ≤ max M 0 * |Cinv 0 2| + max M 0 * |Cinv 1 2| + max M 0 * |Cinv 2 2| :=
            add_le_add (add_le_add
              (mul_le_mul_of_nonneg_right (hbd 0 0) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (hbd 0 1) (abs_nonneg _)))
              (mul_le_mul_of_nonneg_right (hbd 0 2) (abs_nonneg _))
      _ = max M 0 * B := by dsimp [B]; ring
  have hΨ_eq_g : |Ψ ((k : ℝ) * (2 * Real.pi)) 0 2| = (k : ℝ) * Real.pi := by
    have hval : Ψ ((k : ℝ) * (2 * Real.pi)) 0 2 = g ((k : ℝ) * (2 * Real.pi)) := by simp [Ψ]
    rw [hval, hg_nat k, show -(k : ℝ) * Real.pi = -((k : ℝ) * Real.pi) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) Real.pi_pos.le)]
  have hlt : max M 0 * B < (k : ℝ) * Real.pi := by
    have hk' := (div_lt_iff₀ Real.pi_pos).mp hk
    have hmax0 : 0 ≤ max M 0 := le_max_right _ _
    nlinarith
  linarith

/-- Counterexample without coordinate transformation: for the network matrix
`A = [[-1, 0], [1, -1]]` and the `2π`-periodic zero-mean admissible vibration
`V(s) = [[0, 0], [2 sin s, 0]]`, `V` realizes `Abar = A` via the mean-identity fundamental matrix
`Ψ(s) = [[1, 0], [-2 cos s, 1]]`, while the principal state transition matrix
`Φ(s) = [[1, 0], [2 - 2 cos s, 1]]` satisfies `Φ(0) = 1`, `Φ'(s) = V(s) Φ(s)`, and
`Φ⁻¹(s) A Φ(s) = A`. Starting from identical initial conditions `x(0) = xbar(0) = ![1, 0]` (so
`Φ⁻¹(0) *ᵥ x(0) = xbar(0)` and `Φ⁻¹(s) *ᵥ x(s) = xbar(s)` for all `s`), `x(π) - xbar(π) → ![0, 4]`
as `ε → 0⁺`. -/
theorem erratum_1_original_coord_approximation_fails :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 0], ![1, -1]]
    let V : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ Matrix.of ![![0, 0], ![2 * Real.sin s, 0]]
    let Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun s ↦ Matrix.of ![![1, 0], ![2 - 2 * Real.cos s, 1]]
    let Φinv : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun s ↦ Matrix.of ![![1, 0], ![2 * Real.cos s - 2, 1]]
    let x : ℝ → ℝ → Fin 2 → ℝ :=
      fun ε s ↦ Real.exp (-ε * s) • ![1, 2 - 2 * Real.cos s + ε * s]
    let xbar : ℝ → ℝ → Fin 2 → ℝ := fun ε s ↦ Real.exp (-ε * s) • ![1, ε * s]
    IsAdmissibleVibration A V ∧
      Φ 0 = 1 ∧ Φinv 0 = 1 ∧
      (∀ s : ℝ, ∀ i j, HasDerivAt (fun r ↦ Φ r i j) ((V s * Φ s) i j) s) ∧
      (∀ s : ℝ, Φ s * Φinv s = 1 ∧ Φinv s * Φ s = 1) ∧
      (∀ s : ℝ, Φinv s * A * Φ s = A) ∧
      RealizesAveragedMatrix A V A ∧
      (∀ ε s, HasDerivAt (x ε) ((ε • A + V s) *ᵥ x ε s) s) ∧
      (∀ ε s, HasDerivAt (xbar ε) ((ε • A) *ᵥ xbar ε s) s) ∧
      (∀ ε, x ε 0 = ![1, 0] ∧ xbar ε 0 = ![1, 0] ∧ Φinv 0 *ᵥ x ε 0 = xbar ε 0) ∧
      (∀ ε s, Φinv s *ᵥ x ε s - xbar ε s = 0) ∧
      Tendsto (fun ε ↦ x ε Real.pi - xbar ε Real.pi) (𝓝[>] 0) (𝓝 ![0, 4]) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 0], ![1, -1]]
  set V : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ Matrix.of ![![0, 0], ![2 * Real.sin s, 0]]
  set Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun s ↦ Matrix.of ![![1, 0], ![2 - 2 * Real.cos s, 1]]
  set Φinv : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun s ↦ Matrix.of ![![1, 0], ![2 * Real.cos s - 2, 1]]
  let x : ℝ → ℝ → Fin 2 → ℝ :=
    fun ε s ↦ Real.exp (-ε * s) • ![1, 2 - 2 * Real.cos s + ε * s]
  let xbar : ℝ → ℝ → Fin 2 → ℝ := fun ε s ↦ Real.exp (-ε * s) • ![1, ε * s]
  have hVad : IsAdmissibleVibration A V := by
    have hVeq : V = mkSinMatrix (Matrix.single 1 0 2) (Matrix.of fun _ _ ↦ 1) := by
      ext s i j; fin_cases i <;> fin_cases j <;> simp [V, mkSinMatrix_apply]
    rw [hVeq]
    refine isAdmissibleVibration_mkSinMatrix (fun _ _ ↦ one_pos) fun i j hij ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢
  have hΦ0 : Φ 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Φ]
  have hΦinv0 : Φinv 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Φinv]
  have hΦd : ∀ s : ℝ, ∀ i j, HasDerivAt (fun r ↦ Φ r i j) ((V s * Φ s) i j) s := fun s i j ↦ by
    fin_cases i <;> fin_cases j
    · simpa [Φ, V, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const s (1 : ℝ)
    · simpa [Φ, V, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const s (0 : ℝ)
    · have hc := (hasDerivAt_const s (2 : ℝ)).fun_sub ((Real.hasDerivAt_cos s).const_mul 2)
      refine hc.congr_deriv ?_
      simp [V, Φ, Matrix.mul_apply, Fin.sum_univ_two]
    · simpa [Φ, V, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const s (1 : ℝ)
  have hmul : ∀ s : ℝ, Φ s * Φinv s = 1 ∧ Φinv s * Φ s = 1 := fun s ↦ by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Φ, Φinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hconj : ∀ s : ℝ, Φinv s * A * Φ s = A := fun s ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Φ, Φinv, A, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hreal : RealizesAveragedMatrix A V A := by
    let Ψ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ Matrix.of ![![1, 0], ![-2 * Real.cos s, 1]]
    let Ψinv : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ Matrix.of ![![1, 0], ![2 * Real.cos s, 1]]
    refine realizesAveragedMatrix_of_hasBoundedPrimitive (Ψ := Ψ) (Ψinv := Ψinv)
      (MΨ := 2) (MΨinv := 2) ?_ ?_ (fun s i j ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_)
      (fun s i j ↦ ?_) (fun s i j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_)
    · refine continuous_matrix fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp only [Ψ, Matrix.of_apply] <;> fun_prop
    · refine continuous_matrix fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp only [Ψinv, Matrix.of_apply] <;> fun_prop
    · fin_cases i <;> fin_cases j
      · simpa [Ψ, V, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const s (1 : ℝ)
      · simpa [Ψ, V, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const s (0 : ℝ)
      · have hc := (Real.hasDerivAt_cos s).const_mul (-2)
        refine hc.congr_deriv ?_
        simp [V, Ψ, Matrix.mul_apply, Fin.sum_univ_two]
      · simpa [Ψ, V, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const s (1 : ℝ)
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Ψ, Ψinv, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Ψ, Ψinv, Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases i <;> fin_cases j
      · change |(1 : ℝ)| ≤ 2; norm_num
      · change |(0 : ℝ)| ≤ 2; norm_num
      · change |-2 * Real.cos s| ≤ 2; rw [abs_mul]; norm_num; exact Real.abs_cos_le_one s
      · change |(1 : ℝ)| ≤ 2; norm_num
    · fin_cases i <;> fin_cases j
      · change |(1 : ℝ)| ≤ 2; norm_num
      · change |(0 : ℝ)| ≤ 2; norm_num
      · change |2 * Real.cos s| ≤ 2; rw [abs_mul]; norm_num; exact Real.abs_cos_le_one s
      · change |(1 : ℝ)| ≤ 2; norm_num
    · fin_cases i <;> fin_cases j
      · simp [Ψ, ODE.hasBoundedPrimitive_zero]
      · simp [Ψ, ODE.hasBoundedPrimitive_zero]
      · change ODE.HasBoundedPrimitive fun s : ℝ ↦ (Ψ s - 1) 1 0
        have hc : (fun s : ℝ ↦ (Ψ s - 1) 1 0) = fun s : ℝ ↦ (-2 : ℝ) * Real.cos (1 * s) := by
          ext s; simp [Ψ]
        rw [hc]
        exact (ODE.hasBoundedPrimitive_cos one_ne_zero).const_mul (-2)
      · simp [Ψ, ODE.hasBoundedPrimitive_zero]
    · have hΨconj : ∀ s : ℝ, Ψinv s * A * Ψ s = A := fun s ↦ by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [Ψ, Ψinv, A, Matrix.mul_apply, Fin.sum_univ_two]
      simpa only [hΨconj, sub_self, Matrix.zero_apply] using ODE.hasBoundedPrimitive_zero
  have hx_deriv : ∀ ε s, HasDerivAt (x ε) ((ε • A + V s) *ᵥ x ε s) s := by
    intro ε s
    rw [hasDerivAt_pi]
    intro i
    have harg : HasDerivAt (fun r : ℝ ↦ -ε * r) (-ε) s := by
      simpa using (hasDerivAt_id s).const_mul (-ε)
    have hexp : HasDerivAt (fun r ↦ Real.exp (-ε * r)) (-ε * Real.exp (-ε * s)) s :=
      ((Real.hasDerivAt_exp (-ε * s)).comp s harg).congr_deriv (by ring)
    fin_cases i
    · have hrhs : ((ε • A + V s) *ᵥ x ε s) 0 = -ε * Real.exp (-ε * s) := by
        simp [A, V, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change HasDerivAt (fun r ↦ (x ε r) 0) (((ε • A + V s) *ᵥ x ε s) 0) s
      rw [hrhs]; simpa [x] using hexp
    · have hlin : HasDerivAt (fun r : ℝ ↦ 2 - 2 * Real.cos r + ε * r)
          (2 * Real.sin s + ε) s := by
        have h1 : HasDerivAt (fun r : ℝ ↦ 2 - 2 * Real.cos r) (2 * Real.sin s) s := by
          simpa using (hasDerivAt_const s (2 : ℝ)).fun_sub ((Real.hasDerivAt_cos s).const_mul 2)
        have h2 : HasDerivAt (fun r : ℝ ↦ ε * r) ε s := by
          simpa using (hasDerivAt_id s).const_mul ε
        exact h1.fun_add h2
      change HasDerivAt (fun r ↦ (x ε r) 1) (((ε • A + V s) *ᵥ x ε s) 1) s
      refine (hexp.fun_mul hlin).congr_deriv ?_
      simp [A, V, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
  have hxbar_deriv : ∀ ε s, HasDerivAt (xbar ε) ((ε • A) *ᵥ xbar ε s) s := by
    intro ε s
    rw [hasDerivAt_pi]
    intro i
    have harg : HasDerivAt (fun r : ℝ ↦ -ε * r) (-ε) s := by
      simpa using (hasDerivAt_id s).const_mul (-ε)
    have hexp : HasDerivAt (fun r ↦ Real.exp (-ε * r)) (-ε * Real.exp (-ε * s)) s :=
      ((Real.hasDerivAt_exp (-ε * s)).comp s harg).congr_deriv (by ring)
    fin_cases i
    · have hrhs : ((ε • A) *ᵥ xbar ε s) 0 = -ε * Real.exp (-ε * s) := by
        simp [A, xbar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change HasDerivAt (fun r ↦ (xbar ε r) 0) (((ε • A) *ᵥ xbar ε s) 0) s
      rw [hrhs]; simpa [xbar] using hexp
    · have hlin : HasDerivAt (fun r : ℝ ↦ ε * r) ε s := by
        simpa using (hasDerivAt_id s).const_mul ε
      change HasDerivAt (fun r ↦ (xbar ε r) 1) (((ε • A) *ᵥ xbar ε s) 1) s
      refine (hexp.fun_mul hlin).congr_deriv ?_
      simp [A, xbar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
  refine ⟨hVad, hΦ0, hΦinv0, hΦd, hmul, hconj, hreal, hx_deriv, hxbar_deriv, fun ε ↦ ?_,
    fun ε s ↦ ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp
    · ext i; fin_cases i <;> simp
    · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp; ring
  · have hpi : (fun ε : ℝ ↦ x ε Real.pi - xbar ε Real.pi) =
        fun ε : ℝ ↦ Real.exp (-ε * Real.pi) • ![0, 4] := by
      funext ε; ext i; fin_cases i
      · simp [x, xbar]
      · simp [x, xbar, Real.cos_pi]; ring
    rw [hpi]
    have hlim : Tendsto (fun ε : ℝ ↦ Real.exp (-ε * Real.pi)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun ε : ℝ ↦ Real.exp (-ε * Real.pi)) := by fun_prop
      simpa using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    simpa using hlim.smul (tendsto_const_nhds (x := (![0, 4] : Fin 2 → ℝ)))

/-! ### 3. Functioning-Network Benchmark -/

/-- Functioning-network benchmark: comparing `A` and `Abar`, edges `(3, 2)` and `(0, 4)` change
weight, `(0, 2)` is removed (`0`), and `(4, 2)` is created (`2 ≠ 0`). -/
theorem example_fig1_functioning_network :
    let A : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
      ![![-1, 0, 0, 0, 0],
        ![0, 0, 0, 0, -0.5],
        ![2, 2, 0, -0.2, 0],
        ![0, 0, 0, 1, 3],
        ![2, 0, -1, 0, -2]]
    let Abar : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
      ![![-1, 0, 0, 0, 0],
        ![0, 0, 0, 0, -0.5],
        ![0, 2, 0, 1, 2],
        ![0, 0, 0, 1, 3],
        ![1.2, 0, -1, 0, -2]]
    (networkDigraph A).Adj 0 2 ∧ ¬ (networkDigraph Abar).Adj 0 2 ∧
      ¬ (networkDigraph A).Adj 4 2 ∧ (networkDigraph Abar).Adj 4 2 ∧
      A 2 3 < Abar 2 3 ∧ Abar 4 0 < A 4 0 := by
  dsimp only
  refine ⟨⟨by decide, by norm_num⟩, fun h ↦ by norm_num at h,
    fun h ↦ by norm_num at h, ⟨by decide, by norm_num⟩, by norm_num, by norm_num⟩

end Papers.arxiv_2408_08263
