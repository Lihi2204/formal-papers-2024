module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Pablo Rincón-Zapatero, "What does a
   dynamic oligopoly maximize? The continuous time Markov case", arXiv:2407.20810 (v1),
   https://arxiv.org/abs/2407.20810. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20810.DifferentialGame

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix A.1: Constructive Verification Theorem for Conservative and MPNE PDEs

This module formalizes the constructive proof of Theorem 2 in Appendix A.1 of Juan Pablo
Rincón-Zapatero, *What does a dynamic oligopoly maximize? The continuous time Markov case*
(arXiv:2407.20810v1) under standard Lean axioms, building on
`Papers.arxiv_2407_20810.DifferentialGame`.

## Main declarations

* `Papers.arxiv_2407_20810.valueFromReducedHamiltonian`,
  `Papers.arxiv_2407_20810.valueFromReducedHamiltonian_def`,
  `Papers.arxiv_2407_20810.valueFromReducedHamiltonian_terminal`: explicit value function
  reconstruction $V^i(t, x) = e^{-r_i(T - t)} B^i(T, x) + \int_t^T e^{-r_i(s - t)}
  H^i(s, x, u^*(s, x), \Gamma^i(s, x))\,ds$ and terminal boundary value $V^i(T, x) = B^i(T, x)$.
* `Papers.arxiv_2407_20810.hasDerivAt_valueFromReducedHamiltonian_time`,
  `Papers.arxiv_2407_20810.hasDerivAt_valueFromReducedHamiltonian_coord`: time partial derivative
  $V^i_t = r_i V^i - H^i$ and spatial partial derivatives $V^i_{x_k} = \Gamma^i_k$ under
  differentiation under the integral sign and the conservative PDE.
* `Papers.arxiv_2407_20810.theorem2_mpne_of_conservative_pde`: general-$n$ Theorem 2 deriving
  joint continuity and interior total Fréchet differentiability of $V^i$ directly from continuous
  partials and establishing $V^i_x = \Gamma^i$, `IsMPNE`, and $J^i(\cdot; u^*) = V^i$.
* `Papers.arxiv_2407_20810.theorem2_mpne_of_scalar_mpne_pde`: $n = 1$ Theorem 2 bridge from the
  quasilinear MPNE PDE `\eqref{PDE_MPNE}`, terminal condition `\eqref{curva}`, non-degeneracy
  $F_{u^i} \ne 0$, and `scalarCostateGamma` into `theorem2_mpne_of_conservative_pde`.
* `Papers.arxiv_2407_20810.optimal_control_of_conservative_pde`: single-agent optimal control
  specialization of `theorem2_mpne_of_conservative_pde`.
* `Papers.arxiv_2407_20810.theorem2_mpne_of_conservative_pde_witness`: discounted ($r = 1$),
  time-varying $\mathcal{C}^1$ 2-player witness exercising `theorem2_mpne_of_scalar_mpne_pde`.

## Source correspondence

* Appendix A.1 (`\label{PDE_MPNE}`, `\label{aster}`
  Theorem 2): `valueFromReducedHamiltonian`, `hasDerivAt_valueFromReducedHamiltonian_time`,
  `hasDerivAt_valueFromReducedHamiltonian_coord`, `theorem2_mpne_of_conservative_pde`,
  `theorem2_mpne_of_scalar_mpne_pde`, `optimal_control_of_conservative_pde`,
  `theorem2_mpne_of_conservative_pde_witness`.
-/

public section

namespace Papers.arxiv_2407_20810

open scoped Topology Interval
open MeasureTheory Filter Set

/-- Derivative of $s \mapsto e^{-r_i(s-t)} V^i(s, y(s))$ along a trajectory $y$. -/
private theorem hasDerivAt_discounted_value_along_trajectory {N n : ℕ}
    (G : DifferentialGame N n) (i : Fin N) (t s : ℝ)
    (V V_t : ℝ → (Fin n → ℝ) → ℝ) (Γ_i : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (y : ℝ → Fin n → ℝ) (ϕ : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (hV : HasDerivAt (fun τ ↦ V τ (y τ))
      (V_t s (y s) + G.F s (y s) (fun j ↦ ϕ j s (y s)) ⬝ᵥ Γ_i s (y s)) s) :
    HasDerivAt (fun τ ↦ Real.exp (-G.r i * (τ - t)) * V τ (y τ))
      (Real.exp (-G.r i * (s - t)) * (-G.r i * V s (y s) + V_t s (y s) +
          G.F s (y s) (fun j ↦ ϕ j s (y s)) ⬝ᵥ Γ_i s (y s))) s := by
  have hexp : HasDerivAt (fun τ ↦ Real.exp (-G.r i * (τ - t)))
      (Real.exp (-G.r i * (s - t)) * (-G.r i)) s := by
    have hlin : HasDerivAt (fun τ ↦ -G.r i * (τ - t)) (-G.r i) s := by
      simpa using ((hasDerivAt_id s).sub_const t).const_mul (-G.r i)
    exact hlin.exp
  convert hexp.mul hV using 1; ring

/-! ### Constructive Proof of Theorem 2 from the Conservative PDE and Terminal Condition -/

/-- Value function reconstructed from the reduced Hamiltonian and terminal bequest:
$V^i(t, x) = e^{-r_i(T - t)} B^i(T, x) + \int_t^T e^{-r_i(s - t)}
H^i(s, x, u^*(s, x), \Gamma^i(s, x))\,ds$. -/
noncomputable def valueFromReducedHamiltonian {N n : ℕ} (G : DifferentialGame N n)
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (Γ : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (i : Fin N) (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.exp (-G.r i * (G.T - t)) * G.B i G.T x +
    ∫ s in t..G.T, Real.exp (-G.r i * (s - t)) *
      playerHamiltonian G i s x (fun j ↦ uStar j s x) (Γ i s x)

theorem valueFromReducedHamiltonian_def {N n : ℕ} (G : DifferentialGame N n)
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (Γ : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (i : Fin N) (t : ℝ) (x : Fin n → ℝ) :
    valueFromReducedHamiltonian G uStar Γ i t x =
      Real.exp (-G.r i * (G.T - t)) * G.B i G.T x +
        ∫ s in t..G.T, Real.exp (-G.r i * (s - t)) *
          playerHamiltonian G i s x (fun j ↦ uStar j s x) (Γ i s x) := by rfl

/-- At terminal time $t = T$, the reconstructed value function equals $B^i(T, x)$. -/
@[simp, grind =]
theorem valueFromReducedHamiltonian_terminal {N n : ℕ} (G : DifferentialGame N n)
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (Γ : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (i : Fin N) (x : Fin n → ℝ) :
    valueFromReducedHamiltonian G uStar Γ i G.T x = G.B i G.T x := by
  simp [valueFromReducedHamiltonian_def]

/-- Factorization of `valueFromReducedHamiltonian` separating the factor $e^{r_i t}$. -/
private theorem valueFromReducedHamiltonian_eq_exp_mul {N n : ℕ} (G : DifferentialGame N n)
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (Γ : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (i : Fin N) (t : ℝ) (x : Fin n → ℝ) :
    valueFromReducedHamiltonian G uStar Γ i t x =
      Real.exp (G.r i * t) * (Real.exp (-G.r i * G.T) * G.B i G.T x +
        ∫ s in t..G.T, Real.exp (-G.r i * s) *
          playerHamiltonian G i s x (fun j ↦ uStar j s x) (Γ i s x)) := by
  rw [valueFromReducedHamiltonian_def, mul_add, ← mul_assoc, ← Real.exp_add]
  have hT : G.r i * t + -G.r i * G.T = -G.r i * (G.T - t) := by ring
  rw [hT, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Time derivative of `valueFromReducedHamiltonian`:
$V^i_t(t, x) = r_i V^i(t, x) - H^i(t, x, u^*(t, x), \Gamma^i(t, x))$, so $V^i$ automatically
satisfies the HJB identity $-r_i V^i + V^i_t + H^i = 0$. -/
theorem hasDerivAt_valueFromReducedHamiltonian_time {N n : ℕ} (G : DifferentialGame N n)
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (Γ : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (i : Fin N) (t : ℝ) (x : Fin n → ℝ)
    (hInt : IntervalIntegrable (fun s ↦ Real.exp (-G.r i * s) *
      playerHamiltonian G i s x (fun j ↦ uStar j s x) (Γ i s x)) volume t G.T)
    (hMeas : StronglyMeasurableAtFilter (fun s ↦ Real.exp (-G.r i * s) *
      playerHamiltonian G i s x (fun j ↦ uStar j s x) (Γ i s x)) (𝓝 t) volume)
    (hCont : ContinuousAt
      (fun s ↦ playerHamiltonian G i s x (fun j ↦ uStar j s x) (Γ i s x)) t) :
    HasDerivAt (fun τ ↦ valueFromReducedHamiltonian G uStar Γ i τ x)
      (G.r i * valueFromReducedHamiltonian G uStar Γ i t x -
        playerHamiltonian G i t x (fun j ↦ uStar j t x) (Γ i t x)) t := by
  let f : ℝ → ℝ := fun s ↦
    Real.exp (-G.r i * s) * playerHamiltonian G i s x (fun j ↦ uStar j s x) (Γ i s x)
  have hf_cont : ContinuousAt f t :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul hCont
  have h1 : HasDerivAt (fun τ ↦ Real.exp (G.r i * τ)) (Real.exp (G.r i * t) * G.r i) t := by
    simpa using HasDerivAt.exp ((hasDerivAt_id t).const_mul (G.r i))
  have h2 : HasDerivAt
      (fun τ ↦ Real.exp (-G.r i * G.T) * G.B i G.T x + ∫ s in τ..G.T, f s) (-f t) t :=
    (intervalIntegral.integral_hasDerivAt_left hInt hMeas hf_cont).const_add _
  have hfun : (fun τ ↦ valueFromReducedHamiltonian G uStar Γ i τ x) =
      fun τ ↦ Real.exp (G.r i * τ) *
        (Real.exp (-G.r i * G.T) * G.B i G.T x + ∫ s in τ..G.T, f s) := by
    ext τ; exact valueFromReducedHamiltonian_eq_exp_mul G uStar Γ i τ x
  rw [hfun]
  convert h1.mul h2 using 1
  rw [valueFromReducedHamiltonian_eq_exp_mul G uStar Γ i t x]
  dsimp only [f]
  have hexp : Real.exp (G.r i * t) * Real.exp (-G.r i * t) = 1 := by rw [← Real.exp_add]; simp
  calc
    G.r i * (Real.exp (G.r i * t) *
        (Real.exp (-G.r i * G.T) * G.B i G.T x + ∫ s in t..G.T, f s)) -
        playerHamiltonian G i t x (fun j ↦ uStar j t x) (Γ i t x)
      = Real.exp (G.r i * t) * G.r i *
          (Real.exp (-G.r i * G.T) * G.B i G.T x + ∫ s in t..G.T, f s) -
        (Real.exp (G.r i * t) * Real.exp (-G.r i * t)) *
          playerHamiltonian G i t x (fun j ↦ uStar j t x) (Γ i t x) := by rw [hexp]; ring
    _ = Real.exp (G.r i * t) * G.r i *
          (Real.exp (-G.r i * G.T) * G.B i G.T x + ∫ s in t..G.T, f s) +
        Real.exp (G.r i * t) * -(Real.exp (-G.r i * t) *
            playerHamiltonian G i t x (fun j ↦ uStar j t x) (Γ i t x)) := by ring

/-- Spatial partial derivative of `valueFromReducedHamiltonian` in arbitrary dimension $n$:
if $B^i(T, \cdot)$ has $x_k$-derivative equal to $\Gamma^i_k(T, x)$ and the conservative PDE
$\partial_s(e^{-r_i s}\Gamma^i_k(s, x)) = -\partial_{x_k}(e^{-r_i s}\mathcal{H}^i(s, x))$ holds on
$[t, T]$ under Leibniz-rule domination, then $V^i_{x_k}(t, x) = \Gamma^i_k(t, x)$. -/
theorem hasDerivAt_valueFromReducedHamiltonian_coord {N n : ℕ} (G : DifferentialGame N n)
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (Γ : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (i : Fin N)
    {t : ℝ} (htT : t ≤ G.T) (x : Fin n → ℝ) (k : Fin n)
    (B_xk : ℝ) (u : Set ℝ) (dℋ : ℝ → ℝ → ℝ) (bound : ℝ → ℝ)
    (hB : HasDerivAt (fun ξ ↦ G.B i G.T (Function.update x k ξ)) B_xk (x k))
    (hTerm : Γ i G.T x k = B_xk) (hu : u ∈ 𝓝 (x k))
    (hΦ_meas : ∀ᶠ ξ in 𝓝 (x k), AEStronglyMeasurable
      (fun s ↦ Real.exp (-G.r i * s) * playerHamiltonian G i s (Function.update x k ξ)
        (fun j ↦ uStar j s (Function.update x k ξ)) (Γ i s (Function.update x k ξ)))
      (volume.restrict (Ι t G.T)))
    (hΦ_int : IntervalIntegrable (fun s ↦ Real.exp (-G.r i * s) *
      playerHamiltonian G i s x (fun j ↦ uStar j s x) (Γ i s x)) volume t G.T)
    (hdℋ_meas : AEStronglyMeasurable (dℋ (x k)) (volume.restrict (Ι t G.T)))
    (hbound_int : IntervalIntegrable bound volume t G.T)
    (hbound : ∀ᵐ s ∂volume, s ∈ Ι t G.T → ∀ ξ ∈ u, ‖dℋ ξ s‖ ≤ bound s)
    (hdiff : ∀ᵐ s ∂volume, s ∈ Ι t G.T → ∀ ξ ∈ u,
      HasDerivAt (fun ξ' ↦ Real.exp (-G.r i * s) *
        playerHamiltonian G i s (Function.update x k ξ')
          (fun j ↦ uStar j s (Function.update x k ξ')) (Γ i s (Function.update x k ξ')))
        (dℋ ξ s) ξ)
    (hCons : ∀ s ∈ Set.Icc t G.T,
      HasDerivAt (fun τ ↦ Real.exp (-G.r i * τ) * Γ i τ x k) (-dℋ (x k) s) s) :
    HasDerivAt (fun ξ ↦ valueFromReducedHamiltonian G uStar Γ i t (Function.update x k ξ))
      (Γ i t x k) (x k) := by
  let Φ : ℝ → ℝ → ℝ := fun ξ s ↦ Real.exp (-G.r i * s) *
    playerHamiltonian G i s (Function.update x k ξ)
      (fun j ↦ uStar j s (Function.update x k ξ)) (Γ i s (Function.update x k ξ))
  have hΦ_int' : IntervalIntegrable (Φ (x k)) volume t G.T := by
    simpa [Φ, Function.update_eq_self] using hΦ_int
  have hLeibniz := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hu hΦ_meas hΦ_int' hdℋ_meas hbound hbound_int hdiff
  have hCons_uIcc : ∀ s ∈ Set.uIcc t G.T,
      HasDerivAt (fun τ ↦ Real.exp (-G.r i * τ) * Γ i τ x k) (-dℋ (x k) s) s := by
    intro s hs; rw [Set.uIcc_of_le htT] at hs; exact hCons s hs
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hCons_uIcc hLeibniz.1.neg
  rw [intervalIntegral.integral_neg] at hFTC
  have hint_val : (∫ s in t..G.T, dℋ (x k) s) =
      Real.exp (-G.r i * t) * Γ i t x k - Real.exp (-G.r i * G.T) * Γ i G.T x k := by linarith
  have hsum := ((hB.const_mul (Real.exp (-G.r i * G.T))).add hLeibniz.2).const_mul
    (Real.exp (G.r i * t))
  have hfun : (fun ξ ↦ valueFromReducedHamiltonian G uStar Γ i t (Function.update x k ξ)) =
      fun ξ ↦ Real.exp (G.r i * t) * (Real.exp (-G.r i * G.T) * G.B i G.T (Function.update x k ξ) +
        ∫ s in t..G.T, Φ ξ s) := by
    ext ξ; exact valueFromReducedHamiltonian_eq_exp_mul G uStar Γ i t (Function.update x k ξ)
  rw [hfun]
  convert hsum using 1
  rw [hint_val, hTerm]
  have hexp : Real.exp (G.r i * t) * Real.exp (-G.r i * t) = 1 := by rw [← Real.exp_add]; simp
  calc
    Γ i t x k = (Real.exp (G.r i * t) * Real.exp (-G.r i * t)) * Γ i t x k := by rw [hexp, one_mul]
    _ = Real.exp (G.r i * t) * (Real.exp (-G.r i * G.T) * B_xk +
          (Real.exp (-G.r i * t) * Γ i t x k - Real.exp (-G.r i * G.T) * B_xk)) := by ring

/-! ### Private Multivariable Calculus Helpers: Joint Continuity and Total Differentiability -/

/-- Coordinate-wise interpolation from `x₀` to `x` updating the first `m` coordinates. -/
private def coordStep {n : ℕ} (x₀ x : Fin n → ℝ) (m : ℕ) : Fin n → ℝ :=
  fun j ↦ if (j : ℕ) < m then x j else x₀ j

private theorem coordStep_zero {n : ℕ} (x₀ x : Fin n → ℝ) : coordStep x₀ x 0 = x₀ := by
  ext j; simp [coordStep]

private theorem coordStep_self {n : ℕ} (x₀ x : Fin n → ℝ) : coordStep x₀ x n = x := by
  ext j; simp [coordStep, j.isLt]

private theorem coordStep_succ_eq_update {n : ℕ} (x₀ x : Fin n → ℝ) {m : ℕ} (hm : m < n) :
    coordStep x₀ x (m + 1) = Function.update (coordStep x₀ x m) ⟨m, hm⟩ (x ⟨m, hm⟩) := by
  ext j
  by_cases hj : j = ⟨m, hm⟩
  · subst hj; simp [coordStep]
  · have hne : (j : ℕ) ≠ m := fun h ↦ hj (Fin.ext h)
    simp [coordStep, hj, le_iff_lt_or_eq, hne]

private theorem update_coordStep_eq_self {n : ℕ} (x₀ x : Fin n → ℝ) {m : ℕ} (hm : m < n) :
    Function.update (coordStep x₀ x m) ⟨m, hm⟩ (x₀ ⟨m, hm⟩) = coordStep x₀ x m := by
  ext j
  by_cases hj : j = ⟨m, hm⟩
  · subst hj; simp [coordStep]
  · simp [hj]

private theorem norm_update_coordStep_sub_le {n : ℕ} (x₀ x : Fin n → ℝ) {m : ℕ} (hm : m < n)
    {ξ : ℝ} (hξ : ξ ∈ Set.uIcc (x₀ ⟨m, hm⟩) (x ⟨m, hm⟩)) :
    ‖Function.update (coordStep x₀ x m) ⟨m, hm⟩ ξ - x₀‖ ≤ ‖x - x₀‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg (x - x₀))]
  intro j
  by_cases hj : j = ⟨m, hm⟩
  · subst hj
    simp only [Pi.sub_apply, Function.update_self, Real.norm_eq_abs]
    have habs : |ξ - x₀ ⟨m, hm⟩| ≤ |x ⟨m, hm⟩ - x₀ ⟨m, hm⟩| := by
      rw [Set.mem_uIcc] at hξ
      rcases hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    exact habs.trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - x₀) ⟨m, hm⟩)
  · simp only [Pi.sub_apply, Function.update_of_ne hj, coordStep]
    split_ifs
    · exact norm_le_pi_norm (x - x₀) j
    · simp [norm_nonneg]

/-- Joint continuity of `valueFromReducedHamiltonian` on `[0, T] × X` from openness of `X`,
joint continuity of the reduced Hamiltonian and costate field, and the coordinate partial
derivatives $V^i_{x_k} = \Gamma^i_k$. -/
private theorem continuousOn_valueFromReducedHamiltonian {N n : ℕ} (G : DifferentialGame N n)
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (Γ : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (i : Fin N)
    (hX_open : IsOpen G.X)
    (hℋ_cont : ContinuousOn
      (fun p : ℝ × (Fin n → ℝ) ↦
        playerHamiltonian G i p.1 p.2 (fun j ↦ uStar j p.1 p.2) (Γ i p.1 p.2))
      (Set.Icc 0 G.T ×ˢ G.X))
    (hΓ_cont : ContinuousOn (Function.uncurry (Γ i)) (Set.Icc 0 G.T ×ˢ G.X))
    (hV_x : ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X, ∀ k : Fin n,
      HasDerivAt (fun ξ ↦ valueFromReducedHamiltonian G uStar Γ i t (Function.update x k ξ))
        (Γ i t x k) (x k)) :
    ContinuousOn (Function.uncurry (valueFromReducedHamiltonian G uStar Γ i))
      (Set.Icc 0 G.T ×ˢ G.X) := by
  let V := valueFromReducedHamiltonian G uStar Γ i
  intro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hball_X⟩ := Metric.isOpen_iff.mp hX_open x₀ hx₀
  obtain ⟨δ₂, hδ₂, hΓ_loc⟩ :=
    Metric.continuousWithinAt_iff.mp (hΓ_cont (t₀, x₀) ⟨ht₀, hx₀⟩) 1 zero_lt_one
  let M : ℝ := ‖Γ i t₀ x₀‖ + 1
  have hM_pos : 0 < M := by positivity
  have hT_nonneg : 0 ≤ G.T := ht₀.1.trans ht₀.2
  have hVt_cont : ContinuousOn (fun τ ↦ V τ x₀) (Set.Icc 0 G.T) := by
    let f : ℝ → ℝ := fun s ↦ Real.exp (-G.r i * s) *
      playerHamiltonian G i s x₀ (fun j ↦ uStar j s x₀) (Γ i s x₀)
    have hf_cont : ContinuousOn f (Set.Icc 0 G.T) := by
      have hexp : ContinuousOn (fun s ↦ Real.exp (-G.r i * s)) (Set.Icc 0 G.T) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      have hH_t : ContinuousOn
          (fun s ↦ playerHamiltonian G i s x₀ (fun j ↦ uStar j s x₀) (Γ i s x₀))
          (Set.Icc 0 G.T) :=
        hℋ_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, hx₀⟩
      exact hexp.mul hH_t
    have hf_int : IntegrableOn f (Set.uIcc 0 G.T) volume := by
      rw [Set.uIcc_of_le hT_nonneg]; exact hf_cont.integrableOn_Icc
    have hprim : ContinuousOn (fun τ ↦ ∫ s in τ..G.T, f s) (Set.Icc 0 G.T) := by
      simpa [Set.uIcc_of_le hT_nonneg] using
        intervalIntegral.continuousOn_primitive_interval_left hf_int
    have hfun : (fun τ ↦ V τ x₀) = fun τ ↦ Real.exp (G.r i * τ) *
        (Real.exp (-G.r i * G.T) * G.B i G.T x₀ + ∫ s in τ..G.T, f s) := by
      ext τ; exact valueFromReducedHamiltonian_eq_exp_mul G uStar Γ i τ x₀
    rw [hfun]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_const.add hprim)
  obtain ⟨δ₃, hδ₃, hVt_loc⟩ :=
    Metric.continuousWithinAt_iff.mp (hVt_cont t₀ ht₀) (ε / 2) (half_pos hε)
  have hdenom_pos : 0 < 2 * ((n : ℝ) * M + 1) := by positivity
  let δ : ℝ := min (min δ₁ δ₂) (min δ₃ (ε / (2 * ((n : ℝ) * M + 1))))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ (div_pos hε hdenom_pos))
  refine ⟨δ, hδ_pos, ?_⟩
  rintro ⟨t, x⟩ ⟨ht, hx⟩ hdist
  have hdist_t : dist t t₀ < δ := (le_max_left _ _).trans_lt hdist
  have hdist_x : dist x x₀ < δ := (le_max_right _ _).trans_lt hdist
  have hstep_bound : ∀ m : ℕ, (hm : m < n) →
      ‖V t (coordStep x₀ x (m + 1)) - V t (coordStep x₀ x m)‖ ≤ M * ‖x - x₀‖ := by
    intro m hm
    let k : Fin n := ⟨m, hm⟩
    let g : ℝ → ℝ := fun ξ ↦ V t (Function.update (coordStep x₀ x m) k ξ)
    have hg_deriv : ∀ ξ ∈ Set.uIcc (x₀ k) (x k),
        HasDerivWithinAt g (Γ i t (Function.update (coordStep x₀ x m) k ξ) k)
          (Set.uIcc (x₀ k) (x k)) ξ := by
      intro ξ hξ
      let z := Function.update (coordStep x₀ x m) k ξ
      have hz_norm : ‖z - x₀‖ ≤ ‖x - x₀‖ := norm_update_coordStep_sub_le x₀ x hm hξ
      have hz_X : z ∈ G.X := hball_X (by
        rw [Metric.mem_ball, dist_eq_norm]
        exact hz_norm.trans_lt (hdist_x.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
      have hV_z := hV_x t ht z hz_X k
      have hg_eq : (fun ξ' ↦ V t (Function.update z k ξ')) = g := by
        ext ξ'; simp [g, z, Function.update_idem]
      have hzk : z k = ξ := Function.update_self k ξ (coordStep x₀ x m)
      rw [hg_eq, hzk] at hV_z
      exact hV_z.hasDerivWithinAt
    have hg_bound : ∀ ξ ∈ Set.uIcc (x₀ k) (x k),
        ‖Γ i t (Function.update (coordStep x₀ x m) k ξ) k‖ ≤ M := by
      intro ξ hξ
      let z := Function.update (coordStep x₀ x m) k ξ
      have hz_norm : ‖z - x₀‖ ≤ ‖x - x₀‖ := norm_update_coordStep_sub_le x₀ x hm hξ
      have hz_X : z ∈ G.X := hball_X (by
        rw [Metric.mem_ball, dist_eq_norm]
        exact hz_norm.trans_lt (hdist_x.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
      have hz_dist : dist (t, z) (t₀, x₀) < δ₂ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨hdist_t.trans_le ((min_le_left _ _).trans (min_le_right _ _)), ?_⟩
        rw [dist_eq_norm]
        exact hz_norm.trans_lt (hdist_x.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      have hΓ_near : dist (Function.uncurry (Γ i) (t, z)) (Function.uncurry (Γ i) (t₀, x₀)) < 1 :=
        hΓ_loc ⟨ht, hz_X⟩ hz_dist
      have hΓ_le : ‖Γ i t z‖ ≤ M := by
        have htri : ‖Γ i t z‖ ≤ ‖Γ i t z - Γ i t₀ x₀‖ + ‖Γ i t₀ x₀‖ := by
          simpa [sub_add_cancel] using norm_add_le (Γ i t z - Γ i t₀ x₀) (Γ i t₀ x₀)
        rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, dist_eq_norm] at hΓ_near
        dsimp only [M]; linarith
      exact (norm_le_pi_norm (Γ i t z) k).trans hΓ_le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bound
      (convex_uIcc (x₀ k) (x k)) Set.left_mem_uIcc Set.right_mem_uIcc
    have hg_end : g (x k) - g (x₀ k) = V t (coordStep x₀ x (m + 1)) - V t (coordStep x₀ x m) := by
      simp [g, k, coordStep_succ_eq_update x₀ x hm, update_coordStep_eq_self x₀ x hm]
    rw [hg_end] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - x₀) k) hM_pos.le)
  have htele : V t x - V t x₀ =
      ∑ m ∈ Finset.range n, (V t (coordStep x₀ x (m + 1)) - V t (coordStep x₀ x m)) := by
    rw [Finset.sum_range_sub (fun m ↦ V t (coordStep x₀ x m)) n, coordStep_self, coordStep_zero]
  have hspatial : dist (V t x) (V t x₀) < ε / 2 := by
    rw [dist_eq_norm, htele]
    have hsum_le : ‖∑ m ∈ Finset.range n,
          (V t (coordStep x₀ x (m + 1)) - V t (coordStep x₀ x m))‖ ≤
        ∑ m ∈ Finset.range n, (M * ‖x - x₀‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
      exact hstep_bound m (Finset.mem_range.mp hm)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc] at hsum_le
    have hx_lt : ‖x - x₀‖ < ε / (2 * ((n : ℝ) * M + 1)) := by
      rw [← dist_eq_norm]
      exact hdist_x.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hmul_lt : (n : ℝ) * M * ‖x - x₀‖ < ε / 2 := by
      have h1 : (n : ℝ) * M * ‖x - x₀‖ ≤ ((n : ℝ) * M + 1) * ‖x - x₀‖ := by
        nlinarith [norm_nonneg (x - x₀)]
      have h2 : ((n : ℝ) * M + 1) * ‖x - x₀‖ <
          ((n : ℝ) * M + 1) * (ε / (2 * ((n : ℝ) * M + 1))) :=
        mul_lt_mul_of_pos_left hx_lt (by positivity)
      have h3 : ((n : ℝ) * M + 1) * (ε / (2 * ((n : ℝ) * M + 1))) = ε / 2 := by
        have hne : (n : ℝ) * M + 1 ≠ 0 := by positivity
        field_simp
      linarith
    exact hsum_le.trans_lt hmul_lt
  have htime : dist (V t x₀) (V t₀ x₀) < ε / 2 :=
    hVt_loc ht (hdist_t.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  calc
    dist (Function.uncurry V (t, x)) (Function.uncurry V (t₀, x₀))
      ≤ dist (V t x) (V t x₀) + dist (V t x₀) (V t₀ x₀) := dist_triangle (V t x) (V t x₀) (V t₀ x₀)
    _ < ε / 2 + ε / 2 := add_lt_add hspatial htime
    _ = ε := add_halves ε

/-- Total Fréchet differentiability of $V(t, x)$ at an interior point
$(t_0, x_0) \in (0, T) \times X$ from existence of the time partial derivative at $(t_0, x_0)$ and
existence plus joint continuity of all spatial coordinate partial derivatives $\Gamma_k$ on
$[0, T] \times X$. -/
private theorem hasFDerivAt_of_continuous_partials {n : ℕ}
    (V : ℝ → (Fin n → ℝ) → ℝ) (Γ_i : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (X : Set (Fin n → ℝ)) (T : ℝ) {t₀ : ℝ} {x₀ : Fin n → ℝ} (vt : ℝ)
    (hX_open : IsOpen X) (ht₀ : t₀ ∈ Set.Ioo 0 T) (hx₀ : x₀ ∈ X)
    (hV_t : HasDerivAt (fun τ ↦ V τ x₀) vt t₀)
    (hV_x : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ X, ∀ k : Fin n,
      HasDerivAt (fun ξ ↦ V t (Function.update x k ξ)) (Γ_i t x k) (x k))
    (hΓ_cont : ContinuousOn (Function.uncurry Γ_i) (Set.Icc 0 T ×ˢ X)) :
    HasFDerivAt (Function.uncurry V)
      (vt • ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ) +
        ∑ k : Fin n, (Γ_i t₀ x₀ k) •
          ((ContinuousLinearMap.proj (R := ℝ) k).comp
            (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)))) (t₀, x₀) := by
  let L : (ℝ × (Fin n → ℝ)) →L[ℝ] ℝ :=
    vt • ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ) +
      ∑ k : Fin n, (Γ_i t₀ x₀ k) •
        ((ContinuousLinearMap.proj (R := ℝ) k).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)))
  have hL_apply : ∀ (dt : ℝ) (dx : Fin n → ℝ),
      L (dt, dx) = vt * dt + ∑ k : Fin n, Γ_i t₀ x₀ k * dx k := by
    intro dt dx
    simp [L, smul_eq_mul]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ₁, hδ₁, hball_T⟩ := Metric.isOpen_iff.mp isOpen_Ioo t₀ ht₀
  obtain ⟨δ₂, hδ₂, hball_X⟩ := Metric.isOpen_iff.mp hX_open x₀ hx₀
  have hVt_o := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO_nhds_zero.mp hV_t)
    (half_pos hc)
  obtain ⟨δ₃, hδ₃, hVt_loc⟩ := Metric.eventually_nhds_iff.mp hVt_o
  let η : ℝ := c / (2 * ((n : ℝ) + 1))
  have hη_pos : 0 < η := div_pos hc (by positivity)
  obtain ⟨δ₄, hδ₄, hΓ_loc⟩ :=
    Metric.continuousWithinAt_iff.mp (hΓ_cont (t₀, x₀) ⟨Set.Ioo_subset_Icc_self ht₀, hx₀⟩) η hη_pos
  let δ : ℝ := min (min δ₁ δ₂) (min δ₃ δ₄)
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × (Fin n → ℝ)) hδ_pos] with h hh
  rcases h with ⟨dt, dx⟩
  have hnorm_lt : ‖(dt, dx)‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hdt_lt : ‖dt‖ < δ := (le_max_left _ _).trans_lt hnorm_lt
  have hdx_lt : ‖dx‖ < δ := (le_max_right _ _).trans_lt hnorm_lt
  let t : ℝ := t₀ + dt
  let x : Fin n → ℝ := x₀ + dx
  have ht_Icc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self (hball_T (by
    rw [Metric.mem_ball, dist_eq_norm]
    simpa [t] using hdt_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
  have htime_bound : ‖V t x₀ - V t₀ x₀ - vt * dt‖ ≤ (c / 2) * ‖(dt, dx)‖ := by
    have h1 := hVt_loc (by
      rw [dist_zero_right]
      exact hdt_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : ‖V t x₀ - V t₀ x₀ - vt * dt‖ ≤ (c / 2) * ‖dt‖ := by
      simpa [t, smul_eq_mul, mul_comm] using h1
    exact h2.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (half_pos hc).le)
  have hstep_bound : ∀ m : ℕ, (hm : m < n) →
      ‖V t (coordStep x₀ x (m + 1)) - V t (coordStep x₀ x m) -
          Γ_i t₀ x₀ ⟨m, hm⟩ * dx ⟨m, hm⟩‖ ≤ η * ‖(dt, dx)‖ := by
    intro m hm
    let k : Fin n := ⟨m, hm⟩
    let g : ℝ → ℝ := fun ξ ↦ V t (Function.update (coordStep x₀ x m) k ξ) - Γ_i t₀ x₀ k * ξ
    have hg_deriv : ∀ ξ ∈ Set.uIcc (x₀ k) (x k),
        HasDerivWithinAt g (Γ_i t (Function.update (coordStep x₀ x m) k ξ) k - Γ_i t₀ x₀ k)
          (Set.uIcc (x₀ k) (x k)) ξ := by
      intro ξ hξ
      let z := Function.update (coordStep x₀ x m) k ξ
      have hz_norm : ‖z - x₀‖ ≤ ‖dx‖ := by
        simpa [x] using norm_update_coordStep_sub_le x₀ x hm hξ
      have hz_X : z ∈ X := hball_X (by
        rw [Metric.mem_ball, dist_eq_norm]
        exact hz_norm.trans_lt (hdx_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
      have hV_z := hV_x t ht_Icc z hz_X k
      have hg_eq : (fun ξ' ↦ V t (Function.update z k ξ')) =
          fun ξ' ↦ V t (Function.update (coordStep x₀ x m) k ξ') := by
        ext ξ'; simp [z, Function.update_idem]
      have hzk : z k = ξ := Function.update_self k ξ (coordStep x₀ x m)
      rw [hg_eq, hzk] at hV_z
      have hlin : HasDerivAt (fun ξ' ↦ Γ_i t₀ x₀ k * ξ') (Γ_i t₀ x₀ k) ξ := by
        simpa using (hasDerivAt_id ξ).const_mul (Γ_i t₀ x₀ k)
      exact (hV_z.sub hlin).hasDerivWithinAt
    have hg_bound : ∀ ξ ∈ Set.uIcc (x₀ k) (x k),
        ‖Γ_i t (Function.update (coordStep x₀ x m) k ξ) k - Γ_i t₀ x₀ k‖ ≤ η := by
      intro ξ hξ
      let z := Function.update (coordStep x₀ x m) k ξ
      have hz_norm : ‖z - x₀‖ ≤ ‖dx‖ := by
        simpa [x] using norm_update_coordStep_sub_le x₀ x hm hξ
      have hz_X : z ∈ X := hball_X (by
        rw [Metric.mem_ball, dist_eq_norm]
        exact hz_norm.trans_lt (hdx_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
      have hz_dist : dist (t, z) (t₀, x₀) < δ₄ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨?_, ?_⟩
        · rw [dist_eq_norm]; simpa [t] using
            hdt_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        · rw [dist_eq_norm]
          exact hz_norm.trans_lt (hdx_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      have hΓ_near : ‖Γ_i t z - Γ_i t₀ x₀‖ < η := by
        simpa [dist_eq_norm] using hΓ_loc (x := (t, z)) ⟨ht_Icc, hz_X⟩ hz_dist
      exact (norm_le_pi_norm (Γ_i t z - Γ_i t₀ x₀) k).trans hΓ_near.le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bound
      (convex_uIcc (x₀ k) (x k)) Set.left_mem_uIcc Set.right_mem_uIcc
    have hg_end : g (x k) - g (x₀ k) =
        V t (coordStep x₀ x (m + 1)) - V t (coordStep x₀ x m) - Γ_i t₀ x₀ k * dx k := by
      simp only [g, k, coordStep_succ_eq_update x₀ x hm, update_coordStep_eq_self x₀ x hm,
        x, Pi.add_apply]; ring
    rw [hg_end] at hmvt
    have hxk : ‖x k - x₀ k‖ ≤ ‖(dt, dx)‖ := by
      have h1 : ‖x k - x₀ k‖ = ‖dx k‖ := by simp [x]
      rw [h1]; exact (norm_le_pi_norm dx k).trans (le_max_right _ _)
    exact hmvt.trans (mul_le_mul_of_nonneg_left hxk hη_pos.le)
  have hspatial_eq : V t x - V t x₀ - ∑ k : Fin n, Γ_i t₀ x₀ k * dx k =
      ∑ m ∈ Finset.range n,
        (V t (coordStep x₀ x (m + 1)) - V t (coordStep x₀ x m) -
          if hm : m < n then Γ_i t₀ x₀ ⟨m, hm⟩ * dx ⟨m, hm⟩ else 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun m ↦ V t (coordStep x₀ x m)) n,
      coordStep_self, coordStep_zero]
    congr 1
    have hsum_fin : (∑ k : Fin n, Γ_i t₀ x₀ k * dx k) =
        ∑ m : Fin n, if hm : (m : ℕ) < n then Γ_i t₀ x₀ ⟨m, hm⟩ * dx ⟨m, hm⟩ else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt]
    rw [hsum_fin, Fin.sum_univ_eq_sum_range
      (fun m : ℕ ↦ if hm : m < n then Γ_i t₀ x₀ ⟨m, hm⟩ * dx ⟨m, hm⟩ else 0)]
  have hspatial_bound : ‖V t x - V t x₀ - ∑ k : Fin n, Γ_i t₀ x₀ k * dx k‖ ≤
      (c / 2) * ‖(dt, dx)‖ := by
    rw [hspatial_eq]
    have hsum_le : ‖∑ m ∈ Finset.range n,
          (V t (coordStep x₀ x (m + 1)) - V t (coordStep x₀ x m) -
            if hm : m < n then Γ_i t₀ x₀ ⟨m, hm⟩ * dx ⟨m, hm⟩ else 0)‖ ≤
        ∑ _m ∈ Finset.range n, (η * ‖(dt, dx)‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
      have hm' : m < n := Finset.mem_range.mp hm
      simpa [hm'] using hstep_bound m hm'
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc] at hsum_le
    have hnη : (n : ℝ) * η ≤ c / 2 := by
      dsimp only [η]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 : (n : ℝ) * (c / (2 * ((n : ℝ) + 1))) = (c / 2) * ((n : ℝ) / ((n : ℝ) + 1)) := by
        field_simp
      rw [h1]
      exact mul_le_of_le_one_right (half_pos hc).le ((div_le_one hpos).mpr (by linarith))
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hnη (norm_nonneg _))
  have hsplit : Function.uncurry V ((t₀, x₀) + (dt, dx)) - Function.uncurry V (t₀, x₀) -
      L (dt, dx) =
      (V t x - V t x₀ - ∑ k : Fin n, Γ_i t₀ x₀ k * dx k) +
        (V t x₀ - V t₀ x₀ - vt * dt) := by
    simp only [Function.uncurry_apply_pair, Prod.mk_add_mk, hL_apply, t, x]; ring
  rw [hsplit]
  calc
    ‖(V t x - V t x₀ - ∑ k : Fin n, Γ_i t₀ x₀ k * dx k) + (V t x₀ - V t₀ x₀ - vt * dt)‖
      ≤ ‖V t x - V t x₀ - ∑ k : Fin n, Γ_i t₀ x₀ k * dx k‖ +
          ‖V t x₀ - V t₀ x₀ - vt * dt‖ := norm_add_le _ _
    _ ≤ (c / 2) * ‖(dt, dx)‖ + (c / 2) * ‖(dt, dx)‖ := add_le_add hspatial_bound htime_bound
    _ = c * ‖(dt, dx)‖ := by ring

/-! ### Theorem 2: General-$n$ Conservative PDE Verification and $n = 1$ MPNE PDE Bridge -/

/-- Theorem 2 (Appendix A.1): reconstructing $V^i$ via `valueFromReducedHamiltonian` from an
admissible feedback profile $u^*$ solving the conservative PDE system `\eqref{PDE_conservative}`
with terminal boundary condition `\eqref{curva}` and Hamiltonian maximization yields
$V^i_x(t, x) = \Gamma^i(t, x)$ in every coordinate $k$, $V^i(t, x) = J^i(t, x; u^*)$, and
`IsMPNE G U_adm uStar traj`. Total Fréchet differentiability of $V^i$ on $(0, T) \times X$ and
joint continuity on $[0, T] \times X$ are derived internally from the continuous partials. -/
theorem theorem2_mpne_of_conservative_pde {N n : ℕ} (G : DifferentialGame N n)
    (U_adm : Fin N → Set (ℝ → (Fin n → ℝ) → (Fin n → ℝ)))
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (traj : (Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) → ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (Γ : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (B_x : Fin N → Fin n → (Fin n → ℝ) → ℝ)
    (hX_open : IsOpen G.X)
    (hAdm : IsAdmissibleFeedbackProfile G uStar)
    (huStar_adm : ∀ i : Fin N, uStar i ∈ U_adm i)
    (htraj : ∀ i : Fin N, ∀ ui ∈ U_adm i, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
      IsClosedLoopTrajectoryOn G.F G.X G.U (updateFeedbackProfile uStar i ui) t G.T x
        (traj (updateFeedbackProfile uStar i ui) t x))
    (hB_deriv : ∀ i : Fin N, ∀ x ∈ G.X, ∀ k : Fin n,
      HasDerivAt (fun ξ ↦ G.B i G.T (Function.update x k ξ)) (B_x i k x) (x k))
    (hTerm : ∀ i : Fin N, ∀ x ∈ G.X, ∀ k : Fin n, Γ i G.T x k = B_x i k x)
    (hℋ_cont : ∀ i : Fin N, ContinuousOn
      (fun p : ℝ × (Fin n → ℝ) ↦
        playerHamiltonian G i p.1 p.2 (fun j ↦ uStar j p.1 p.2) (Γ i p.1 p.2))
      (Set.Icc 0 G.T ×ˢ G.X))
    (hΓ_cont : ∀ i : Fin N, ContinuousOn (Function.uncurry (Γ i)) (Set.Icc 0 G.T ×ˢ G.X))
    (hCons_leibniz : ∀ i : Fin N, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X, ∀ k : Fin n,
      ∃ (u : Set ℝ) (dℋ : ℝ → ℝ → ℝ) (bound : ℝ → ℝ),
        u ∈ 𝓝 (x k) ∧
        (∀ᶠ ξ in 𝓝 (x k), AEStronglyMeasurable (fun s ↦ Real.exp (-G.r i * s) *
          playerHamiltonian G i s (Function.update x k ξ)
            (fun j ↦ uStar j s (Function.update x k ξ)) (Γ i s (Function.update x k ξ)))
          (volume.restrict (Ι t G.T))) ∧
        AEStronglyMeasurable (dℋ (x k)) (volume.restrict (Ι t G.T)) ∧
        IntervalIntegrable bound volume t G.T ∧
        (∀ᵐ s ∂volume, s ∈ Ι t G.T → ∀ ξ ∈ u, ‖dℋ ξ s‖ ≤ bound s) ∧
        (∀ᵐ s ∂volume, s ∈ Ι t G.T → ∀ ξ ∈ u,
          HasDerivAt (fun ξ' ↦ Real.exp (-G.r i * s) *
            playerHamiltonian G i s (Function.update x k ξ')
              (fun j ↦ uStar j s (Function.update x k ξ')) (Γ i s (Function.update x k ξ')))
            (dℋ ξ s) ξ) ∧
        ∀ s ∈ Set.Icc t G.T,
          HasDerivAt (fun τ ↦ Real.exp (-G.r i * τ) * Γ i τ x k) (-dℋ (x k) s) s)
    (hMax : ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X, ∀ i : Fin N, ∀ w ∈ G.U i,
      playerHamiltonian G i t x (updateStrategy (fun j ↦ uStar j t x) i w) (Γ i t x) ≤
        playerHamiltonian G i t x (fun j ↦ uStar j t x) (Γ i t x))
    (hL_int : ∀ i : Fin N, ∀ ui ∈ U_adm i, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
      IntervalIntegrable (fun s ↦ Real.exp (-G.r i * (s - t)) *
        G.L i s (traj (updateFeedbackProfile uStar i ui) t x s)
          (fun j ↦ updateFeedbackProfile uStar i ui j s
            (traj (updateFeedbackProfile uStar i ui) t x s))) volume t G.T)
    (hD_int : ∀ i : Fin N, ∀ ui ∈ U_adm i, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
      IntervalIntegrable (fun s ↦ Real.exp (-G.r i * (s - t)) *
        (-playerHamiltonian G i s (traj (updateFeedbackProfile uStar i ui) t x s)
            (fun j ↦ uStar j s (traj (updateFeedbackProfile uStar i ui) t x s))
            (Γ i s (traj (updateFeedbackProfile uStar i ui) t x s)) +
          G.F s (traj (updateFeedbackProfile uStar i ui) t x s)
            (fun j ↦ updateFeedbackProfile uStar i ui j s
              (traj (updateFeedbackProfile uStar i ui) t x s)) ⬝ᵥ
            Γ i s (traj (updateFeedbackProfile uStar i ui) t x s))) volume t G.T) :
    let V := valueFromReducedHamiltonian G uStar Γ
    (∀ i : Fin N, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X, ∀ k : Fin n,
      HasDerivAt (fun ξ ↦ V i t (Function.update x k ξ)) (Γ i t x k) (x k)) ∧
      IsMPNE G U_adm uStar traj ∧
      ∀ i : Fin N, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
        playerPayoffAlong G i t (traj uStar t x) uStar = V i t x := by
  intro V
  let V_t : Fin N → ℝ → (Fin n → ℝ) → ℝ := fun i t x ↦
    G.r i * V i t x - playerHamiltonian G i t x (fun j ↦ uStar j t x) (Γ i t x)
  have hℋ_time_cont : ∀ i : Fin N, ∀ x ∈ G.X,
      ContinuousOn (fun s ↦ playerHamiltonian G i s x (fun j ↦ uStar j s x) (Γ i s x))
        (Set.Icc 0 G.T) := fun i x hx ↦
    (hℋ_cont i).comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, hx⟩
  have hV_t_deriv : ∀ i : Fin N, ∀ t ∈ Set.Ioo 0 G.T, ∀ x ∈ G.X,
      HasDerivAt (fun τ ↦ V i τ x) (V_t i t x) t := by
    intro i t ht x hx
    have hf_cont : ContinuousOn (fun s ↦ Real.exp (-G.r i * s) *
        playerHamiltonian G i s x (fun j ↦ uStar j s x) (Γ i s x)) (Set.Icc 0 G.T) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hℋ_time_cont i x hx)
    have hf_int : IntervalIntegrable (fun s ↦ Real.exp (-G.r i * s) *
        playerHamiltonian G i s x (fun j ↦ uStar j s x) (Γ i s x)) volume t G.T := by
      refine (hf_cont.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le ht.2.le]
      exact fun s hs ↦ ⟨le_trans ht.1.le hs.1, hs.2⟩
    have hf_meas : StronglyMeasurableAtFilter (fun s ↦ Real.exp (-G.r i * s) *
        playerHamiltonian G i s x (fun j ↦ uStar j s x) (Γ i s x)) (𝓝 t) volume :=
      (hf_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    have hH_at : ContinuousAt
        (fun s ↦ playerHamiltonian G i s x (fun j ↦ uStar j s x) (Γ i s x)) t :=
      (hℋ_time_cont i x hx).continuousAt (Icc_mem_nhds ht.1 ht.2)
    exact hasDerivAt_valueFromReducedHamiltonian_time G uStar Γ i t x hf_int hf_meas hH_at
  have hV_x_deriv : ∀ i : Fin N, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X, ∀ k : Fin n,
      HasDerivAt (fun ξ ↦ V i t (Function.update x k ξ)) (Γ i t x k) (x k) := by
    intro i t ht x hx k
    obtain ⟨u, dℋ, bound, hu, hΦ_meas, hdℋ_meas, hbound_int, hbound, hdiff, hCons⟩ :=
      hCons_leibniz i t ht x hx k
    have hf_cont : ContinuousOn (fun s ↦ Real.exp (-G.r i * s) *
        playerHamiltonian G i s x (fun j ↦ uStar j s x) (Γ i s x)) (Set.Icc 0 G.T) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hℋ_time_cont i x hx)
    have hf_int : IntervalIntegrable (fun s ↦ Real.exp (-G.r i * s) *
        playerHamiltonian G i s x (fun j ↦ uStar j s x) (Γ i s x)) volume t G.T := by
      refine (hf_cont.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le ht.2]
      exact fun s hs ↦ ⟨le_trans ht.1 hs.1, hs.2⟩
    exact hasDerivAt_valueFromReducedHamiltonian_coord G uStar Γ i ht.2 x k (B_x i k x)
      u dℋ bound (hB_deriv i x hx k) (hTerm i x hx k) hu hΦ_meas hf_int hdℋ_meas hbound_int
      hbound hdiff hCons
  have hV_cont : ∀ i : Fin N,
      ContinuousOn (Function.uncurry (V i)) (Set.Icc 0 G.T ×ˢ G.X) := fun i ↦
    continuousOn_valueFromReducedHamiltonian G uStar Γ i hX_open (hℋ_cont i) (hΓ_cont i)
      (hV_x_deriv i)
  have htraj_comp : ∀ i : Fin N, ∀ ϕ : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ),
      ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X, ∀ y : ℝ → Fin n → ℝ,
      IsClosedLoopTrajectoryOn G.F G.X G.U ϕ t G.T x y →
      ContinuousOn (fun τ ↦ Real.exp (-G.r i * (τ - t)) * V i τ (y τ)) (Set.Icc t G.T) ∧
      ∀ s ∈ Set.Ioo t G.T,
        HasDerivAt (fun τ ↦ Real.exp (-G.r i * (τ - t)) * V i τ (y τ))
          (Real.exp (-G.r i * (s - t)) *
            (-playerHamiltonian G i s (y s) (fun j ↦ uStar j s (y s)) (Γ i s (y s)) +
              G.F s (y s) (fun j ↦ ϕ j s (y s)) ⬝ᵥ Γ i s (y s))) s := by
    intro i ϕ t ht x _ y hy_raw
    have hy := (isClosedLoopTrajectoryOn_iff ..).mp hy_raw
    have hy_cont : ContinuousOn y (Set.Icc t G.T) :=
      continuousOn_pi.mpr fun k s hs ↦ (hy.2.2.2 s hs k).continuousWithinAt
    refine ⟨?_, ?_⟩
    · have hexp_cont : ContinuousOn (fun τ ↦ Real.exp (-G.r i * (τ - t))) (Set.Icc t G.T) :=
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
      have hpair_cont : ContinuousOn (fun τ ↦ (τ, y τ)) (Set.Icc t G.T) :=
        continuousOn_id.prodMk hy_cont
      have hV_along : ContinuousOn (fun τ ↦ V i τ (y τ)) (Set.Icc t G.T) :=
        (hV_cont i).comp hpair_cont fun s hs ↦ ⟨⟨le_trans ht.1 hs.1, hs.2⟩, hy.2.1 s hs⟩
      exact hexp_cont.mul hV_along
    · intro s hs
      have hs_icc : s ∈ Set.Icc t G.T := ⟨hs.1.le, hs.2.le⟩
      have hs_ioo : s ∈ Set.Ioo 0 G.T := ⟨lt_of_le_of_lt ht.1 hs.1, hs.2⟩
      have hys : y s ∈ G.X := hy.2.1 s hs_icc
      have hL := hasFDerivAt_of_continuous_partials (V i) (Γ i) G.X G.T (V_t i s (y s))
        hX_open hs_ioo hys (hV_t_deriv i s hs_ioo (y s) hys) (hV_x_deriv i) (hΓ_cont i)
      have hy_pair : HasDerivAt (fun τ ↦ (τ, y τ))
          (1, G.F s (y s) (fun j ↦ ϕ j s (y s))) s :=
        (hasDerivAt_id s).prodMk
          (hasDerivAt_pi.mpr fun k ↦ (hy.2.2.2 s hs_icc k).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      let L : (ℝ × (Fin n → ℝ)) →L[ℝ] ℝ :=
        V_t i s (y s) • ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ) +
          ∑ k : Fin n, (Γ i s (y s) k) •
            ((ContinuousLinearMap.proj (R := ℝ) k).comp
              (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)))
      have hc := (show HasFDerivAt (Function.uncurry (V i)) L (s, y s) from hL).comp_hasDerivAt
        s hy_pair
      have heq : L (1, G.F s (y s) (fun j ↦ ϕ j s (y s))) =
          V_t i s (y s) + G.F s (y s) (fun j ↦ ϕ j s (y s)) ⬝ᵥ Γ i s (y s) := by
        simp [L, smul_eq_mul, dotProduct, mul_comm]
      rw [heq] at hc
      convert hasDerivAt_discounted_value_along_trajectory G i t s (V i) (V_t i) (Γ i)
        y ϕ hc using 1
      dsimp only [V_t]; ring
  have hval : ∀ i : Fin N, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
      playerPayoffAlong G i t (traj uStar t x) uStar = V i t x := by
    intro i t ht x hx
    obtain ⟨⟨y₀, hy₀_traj⟩, huniq⟩ :=
      (isAdmissibleFeedbackProfile_iff G uStar).mp hAdm |>.2 t ht x hx
    have htraj_star : IsClosedLoopTrajectoryOn G.F G.X G.U uStar t G.T x (traj uStar t x) := by
      simpa using htraj i (uStar i) (huStar_adm i) t ht x hx
    have heq_y : Set.EqOn (traj uStar t x) y₀ (Set.Icc t G.T) := huniq _ _ htraj_star hy₀_traj
    rw [playerPayoffAlong_congr_trajectory G i ht.2 heq_y uStar]
    have hcomp := htraj_comp i uStar t ht x hx y₀ hy₀_traj
    have hy₀ := (isClosedLoopTrajectoryOn_iff ..).mp hy₀_traj
    have hL_star : IntervalIntegrable (fun s ↦ Real.exp (-G.r i * (s - t)) *
        G.L i s (y₀ s) (fun j ↦ uStar j s (y₀ s))) volume t G.T := by
      have hraw : IntervalIntegrable (fun s ↦ Real.exp (-G.r i * (s - t)) *
          G.L i s (traj uStar t x s) (fun j ↦ uStar j s (traj uStar t x s))) volume t G.T := by
        simpa using hL_int i (uStar i) (huStar_adm i) t ht x hx
      refine hraw.congr fun s hs ↦ ?_
      rw [Set.uIoc_of_le ht.2] at hs
      simp [heq_y ⟨hs.1.le, hs.2⟩]
    have hg_deriv : ∀ s ∈ Set.Ioo t G.T,
        HasDerivAt (fun τ ↦ Real.exp (-G.r i * (τ - t)) * V i τ (y₀ τ))
          (-(Real.exp (-G.r i * (s - t)) *
            G.L i s (y₀ s) (fun j ↦ uStar j s (y₀ s)))) s := by
      intro s hs; convert hcomp.2 s hs using 1; rw [playerHamiltonian_apply]; ring
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2 hcomp.1 hg_deriv
      hL_star.neg
    rw [intervalIntegral.integral_neg] at hFTC
    have hgt : Real.exp (-G.r i * (t - t)) * V i t (y₀ t) = V i t x := by simp [hy₀.1]
    have hgT : Real.exp (-G.r i * (G.T - t)) * V i G.T (y₀ G.T) =
        Real.exp (-G.r i * (G.T - t)) * G.B i G.T (y₀ G.T) := by simp [V]
    rw [playerPayoffAlong_def]; linarith
  refine ⟨hV_x_deriv, (isMPNE_iff ..).mpr ⟨huStar_adm, ?_⟩, hval⟩
  intro t ht x hx i ui hui
  rw [hval i t ht x hx]
  let ϕ := updateFeedbackProfile uStar i ui
  let y := traj ϕ t x
  have hcomp := htraj_comp i ϕ t ht x hx y (htraj i ui hui t ht x hx)
  have hy := (isClosedLoopTrajectoryOn_iff ..).mp (htraj i ui hui t ht x hx)
  let dg : ℝ → ℝ := fun s ↦ Real.exp (-G.r i * (s - t)) *
    (-playerHamiltonian G i s (y s) (fun j ↦ uStar j s (y s)) (Γ i s (y s)) +
      G.F s (y s) (fun j ↦ ϕ j s (y s)) ⬝ᵥ Γ i s (y s))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2 hcomp.1 hcomp.2
    (hD_int i ui hui t ht x hx)
  have h_bound : ∀ s ∈ Set.Icc t G.T,
      Real.exp (-G.r i * (s - t)) * G.L i s (y s) (fun j ↦ ϕ j s (y s)) ≤ -dg s := by
    intro s hs
    have h_max_s := hMax s ⟨le_trans ht.1 hs.1, hs.2⟩ (y s) (hy.2.1 s hs) i (ui s (y s))
      (by simpa [ϕ] using hy.2.2.1 s hs i)
    rw [← fun_updateFeedbackProfile_eval] at h_max_s
    simp only [playerHamiltonian_apply] at h_max_s
    have hnonpos : G.L i s (y s) (fun j ↦ ϕ j s (y s)) +
        (-playerHamiltonian G i s (y s) (fun j ↦ uStar j s (y s)) (Γ i s (y s)) +
          G.F s (y s) (fun j ↦ ϕ j s (y s)) ⬝ᵥ Γ i s (y s)) ≤ 0 := by
      rw [playerHamiltonian_apply]; linarith
    have hmul := mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg (-G.r i * (s - t))) hnonpos
    dsimp only [dg]; linarith
  have hD_neg : IntervalIntegrable (fun s ↦ -dg s) volume t G.T := (hD_int i ui hui t ht x hx).neg
  have hint_le : (∫ s in t..G.T, Real.exp (-G.r i * (s - t)) *
        G.L i s (y s) (fun j ↦ ϕ j s (y s))) ≤ ∫ s in t..G.T, -dg s :=
    intervalIntegral.integral_mono_on ht.2 (hL_int i ui hui t ht x hx) hD_neg h_bound
  rw [intervalIntegral.integral_neg, hFTC] at hint_le
  have hgt : Real.exp (-G.r i * (t - t)) * V i t (y t) = V i t x := by simp [y, ϕ, hy.1]
  have hgT : Real.exp (-G.r i * (G.T - t)) * V i G.T (y G.T) =
      Real.exp (-G.r i * (G.T - t)) * G.B i G.T (y G.T) := by simp [V]
  rw [playerPayoffAlong_def]; linarith

/-- Scalar ($n = 1$, autonomous $\Gamma^i_t = 0$) Theorem 2 bridge: connects the quasilinear MPNE
PDE `\eqref{PDE_MPNE}` (`scalarMPNEPDEExpr = 0`), terminal boundary condition `\eqref{curva}`
(`SatisfiesTerminalCondition`), non-degeneracy $F_{u^i} \ne 0$, first-order condition
$H^i_{u^i} = 0$, and `IsAdmissibleFeedbackProfile` directly into
`theorem2_mpne_of_conservative_pde` via `scalarPlayerHamiltonian_deriv_eq_zero_iff`,
`conservative_pde_eq_zero_iff_mpne_pde`, and `satisfiesTerminalCondition_iff_costate_eq`. -/
theorem theorem2_mpne_of_scalar_mpne_pde {N : ℕ} (G : DifferentialGame N 1)
    (U_adm : Fin N → Set (ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ)))
    (uStar : Fin N → ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ))
    (traj : (Fin N → ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ)) → ℝ → (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ))
    (Γ : Fin N → ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ))
    (B_x : Fin N → (Fin 1 → ℝ) → ℝ)
    (L_ui F_ui H_x Γ_x : Fin N → ℝ → (Fin 1 → ℝ) → ℝ)
    (Γ_u H_u : Fin N → ℝ → (Fin 1 → ℝ) → Fin N → ℝ)
    (u_t u_x : ℝ → (Fin 1 → ℝ) → Fin N → ℝ)
    (hX_open : IsOpen G.X)
    (hAdm : IsAdmissibleFeedbackProfile G uStar)
    (huStar_adm : ∀ i : Fin N, uStar i ∈ U_adm i)
    (htraj : ∀ i : Fin N, ∀ ui ∈ U_adm i, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
      IsClosedLoopTrajectoryOn G.F G.X G.U (updateFeedbackProfile uStar i ui) t G.T x
        (traj (updateFeedbackProfile uStar i ui) t x))
    (hB_deriv : ∀ i : Fin N, ∀ x ∈ G.X,
      HasDerivAt (fun ξ ↦ G.B i G.T (Function.update x 0 ξ)) (B_x i x) (x 0))
    (hL_ui : ∀ i : Fin N, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
      HasDerivAt
        (fun ui ↦ G.L i t x (updateStrategy (fun j ↦ uStar j t x) i (fun _ ↦ ui)))
        (L_ui i t x) (uStar i t x 0))
    (hF_ui : ∀ i : Fin N, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
      HasDerivAt
        (fun ui ↦ G.F t x (updateStrategy (fun j ↦ uStar j t x) i (fun _ ↦ ui)) 0)
        (F_ui i t x) (uStar i t x 0))
    (hdF_ne : ∀ i : Fin N, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X, F_ui i t x ≠ 0)
    (hH_ui : ∀ i : Fin N, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
      HasDerivAt
        (fun ui ↦ scalarPlayerHamiltonian
          (fun s ξ u ↦ G.L i s (fun _ ↦ ξ) (fun j _ ↦ u j))
          (fun s ξ u ↦ G.F s (fun _ ↦ ξ) (fun j _ ↦ u j) 0)
          t (x 0) (updateStrategy (fun j ↦ uStar j t x 0) i ui) (Γ i t x 0))
        (H_u i t x i) (uStar i t x 0))
    (hFOC : ∀ i : Fin N, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X, H_u i t x i = 0)
    (hΓ_t : ∀ i : Fin N, ∀ s ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
      HasDerivAt (fun τ ↦ Γ i τ x 0) (∑ j : Fin N, Γ_u i s x j * u_t s x j) s)
    (hℋ_x : ∀ i : Fin N, ∀ s ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
      HasDerivAt
        (fun ξ ↦ playerHamiltonian G i s (fun _ ↦ ξ)
          (fun j ↦ uStar j s (fun _ ↦ ξ)) (Γ i s (fun _ ↦ ξ)))
        (H_x i s x + (∑ j : Fin N, u_x s x j * H_u i s x j) +
          (Γ_x i s x + ∑ j : Fin N, Γ_u i s x j * u_x s x j) *
            G.F s x (fun j ↦ uStar j s x) 0) (x 0))
    (hMPNE_PDE : ∀ i : Fin N, ∀ s ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
      scalarMPNEPDEExpr i (G.r i) (Γ i s x 0) (G.F s x (fun j ↦ uStar j s x) 0)
        (H_x i s x) (Γ_x i s x) (Γ_u i s x) (H_u i s x) (u_t s x) (u_x s x) = 0)
    (hTerm_curva : ∀ i : Fin N, ∀ x ∈ G.X,
      SatisfiesTerminalCondition (fun _ : Fin 1 ↦ L_ui i G.T x)
        (Matrix.of fun _ _ ↦ F_ui i G.T x) (fun _ : Fin 1 ↦ B_x i x))
    (hℋ_cont : ∀ i : Fin N, ContinuousOn
      (fun p : ℝ × (Fin 1 → ℝ) ↦
        playerHamiltonian G i p.1 p.2 (fun j ↦ uStar j p.1 p.2) (Γ i p.1 p.2))
      (Set.Icc 0 G.T ×ˢ G.X))
    (hΓ_cont : ∀ i : Fin N, ContinuousOn (Function.uncurry (Γ i)) (Set.Icc 0 G.T ×ˢ G.X))
    (hdℋ_cont : ∀ i : Fin N, ContinuousOn
      (fun p : ℝ × (Fin 1 → ℝ) ↦
        H_x i p.1 p.2 + (∑ j : Fin N, u_x p.1 p.2 j * H_u i p.1 p.2 j) +
          (Γ_x i p.1 p.2 + ∑ j : Fin N, Γ_u i p.1 p.2 j * u_x p.1 p.2 j) *
            G.F p.1 p.2 (fun j ↦ uStar j p.1 p.2) 0)
      (Set.Icc 0 G.T ×ˢ G.X))
    (hMax : ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X, ∀ i : Fin N, ∀ w ∈ G.U i,
      playerHamiltonian G i t x (updateStrategy (fun j ↦ uStar j t x) i w) (Γ i t x) ≤
        playerHamiltonian G i t x (fun j ↦ uStar j t x) (Γ i t x))
    (hL_int : ∀ i : Fin N, ∀ ui ∈ U_adm i, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
      IntervalIntegrable (fun s ↦ Real.exp (-G.r i * (s - t)) *
        G.L i s (traj (updateFeedbackProfile uStar i ui) t x s)
          (fun j ↦ updateFeedbackProfile uStar i ui j s
            (traj (updateFeedbackProfile uStar i ui) t x s))) volume t G.T)
    (hD_int : ∀ i : Fin N, ∀ ui ∈ U_adm i, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
      IntervalIntegrable (fun s ↦ Real.exp (-G.r i * (s - t)) *
        (-playerHamiltonian G i s (traj (updateFeedbackProfile uStar i ui) t x s)
            (fun j ↦ uStar j s (traj (updateFeedbackProfile uStar i ui) t x s))
            (Γ i s (traj (updateFeedbackProfile uStar i ui) t x s)) +
          G.F s (traj (updateFeedbackProfile uStar i ui) t x s)
            (fun j ↦ updateFeedbackProfile uStar i ui j s
              (traj (updateFeedbackProfile uStar i ui) t x s)) ⬝ᵥ
            Γ i s (traj (updateFeedbackProfile uStar i ui) t x s))) volume t G.T) :
    let V := valueFromReducedHamiltonian G uStar Γ
    (∀ i : Fin N, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
      Γ i t x 0 = scalarCostateGamma
        (fun s ξ u ↦ G.L i s (fun _ ↦ ξ) (fun j _ ↦ u j))
        (fun s ξ u ↦ G.F s (fun _ ↦ ξ) (fun j _ ↦ u j) 0)
        i t (x 0) (fun j ↦ uStar j t x 0)) ∧
      (∀ i : Fin N, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X, ∀ k : Fin 1,
        HasDerivAt (fun ξ ↦ V i t (Function.update x k ξ)) (Γ i t x k) (x k)) ∧
      IsMPNE G U_adm uStar traj ∧
      ∀ i : Fin N, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
        playerPayoffAlong G i t (traj uStar t x) uStar = V i t x := by
  intro V
  by_cases hT : 0 ≤ G.T
  · have h_fin1_eq : ∀ z : Fin 1 → ℝ, (fun _ : Fin 1 ↦ z 0) = z := fun z ↦ by
      ext k; fin_cases k; rfl
    have h_upd_eq : ∀ (x : Fin 1 → ℝ) (ξ : ℝ), Function.update x 0 ξ = fun _ ↦ ξ := fun x ξ ↦ by
      ext k; fin_cases k; simp
    have h_strat_eq : ∀ (u : Fin N → Fin 1 → ℝ) (i : Fin N) (ui : ℝ),
        (fun j (_ : Fin 1) ↦ updateStrategy (fun k ↦ u k 0) i ui j) =
          updateStrategy u i (fun _ ↦ ui) := fun u i ui ↦ by
      ext j k; fin_cases k; by_cases hj : j = i <;> simp [hj]
    have hΓ_eq : ∀ i : Fin N, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
        Γ i t x 0 = scalarCostateGamma
          (fun s ξ u ↦ G.L i s (fun _ ↦ ξ) (fun j _ ↦ u j))
          (fun s ξ u ↦ G.F s (fun _ ↦ ξ) (fun j _ ↦ u j) 0)
          i t (x 0) (fun j ↦ uStar j t x 0) := by
      intro i t ht x hx
      have hL' : HasDerivAt
          (fun ui ↦ G.L i t (fun _ ↦ x 0)
            (fun j _ ↦ updateStrategy (fun k ↦ uStar k t x 0) i ui j))
          (L_ui i t x) (uStar i t x 0) := by
        simpa only [h_fin1_eq x, h_strat_eq (fun j ↦ uStar j t x) i] using hL_ui i t ht x hx
      have hF' : HasDerivAt
          (fun ui ↦ G.F t (fun _ ↦ x 0)
            (fun j _ ↦ updateStrategy (fun k ↦ uStar k t x 0) i ui j) 0)
          (F_ui i t x) (uStar i t x 0) := by
        simpa only [h_fin1_eq x, h_strat_eq (fun j ↦ uStar j t x) i] using hF_ui i t ht x hx
      have hderiv0 : deriv (fun ui ↦ scalarPlayerHamiltonian
            (fun s ξ u ↦ G.L i s (fun _ ↦ ξ) (fun j _ ↦ u j))
            (fun s ξ u ↦ G.F s (fun _ ↦ ξ) (fun j _ ↦ u j) 0)
            t (x 0) (updateStrategy (fun j ↦ uStar j t x 0) i ui) (Γ i t x 0))
          (uStar i t x 0) = 0 := by
        rw [(hH_ui i t ht x hx).deriv, hFOC i t ht x hx]
      exact (scalarPlayerHamiltonian_deriv_eq_zero_iff
        (fun s ξ u ↦ G.L i s (fun _ ↦ ξ) (fun j _ ↦ u j))
        (fun s ξ u ↦ G.F s (fun _ ↦ ξ) (fun j _ ↦ u j) 0)
        i t (x 0) (fun j ↦ uStar j t x 0) (Γ i t x 0) (L_ui i t x) (F_ui i t x)
        hL' hF' (hdF_ne i t ht x hx)).mp hderiv0
    have hTerm : ∀ i : Fin N, ∀ x ∈ G.X, ∀ k : Fin 1, Γ i G.T x k = B_x i x := by
      intro i x hx k; fin_cases k
      have hT_mem : G.T ∈ Set.Icc 0 G.T := ⟨hT, le_rfl⟩
      let F_mat : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ F_ui i G.T x
      let F_inv : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (F_ui i G.T x)⁻¹
      have hF_ne : F_ui i G.T x ≠ 0 := hdF_ne i G.T hT_mem x hx
      have hleft : F_inv * F_mat = 1 := by
        ext a b; fin_cases a; fin_cases b
        simp [F_inv, F_mat, Matrix.mul_apply, inv_mul_cancel₀ hF_ne]
      have hright : F_mat * F_inv = 1 := by
        ext a b; fin_cases a; fin_cases b
        simp [F_inv, F_mat, Matrix.mul_apply, mul_inv_cancel₀ hF_ne]
      have hvec := (satisfiesTerminalCondition_iff_costate_eq F_mat F_inv hleft hright
        (fun _ ↦ L_ui i G.T x) (fun _ ↦ B_x i x)).mp (hTerm_curva i x hx)
      have hvec0 : -(F_ui i G.T x)⁻¹ * L_ui i G.T x = B_x i x := by
        simpa [vectorCostateGamma_def, F_inv, Matrix.mulVec, dotProduct] using congrFun hvec 0
      have hL' : HasDerivAt
          (fun ui ↦ G.L i G.T (fun _ ↦ x 0)
            (fun j _ ↦ updateStrategy (fun k ↦ uStar k G.T x 0) i ui j))
          (L_ui i G.T x) (uStar i G.T x 0) := by
        simpa only [h_fin1_eq x, h_strat_eq (fun j ↦ uStar j G.T x) i] using
          hL_ui i G.T hT_mem x hx
      have hF' : HasDerivAt
          (fun ui ↦ G.F G.T (fun _ ↦ x 0)
            (fun j _ ↦ updateStrategy (fun k ↦ uStar k G.T x 0) i ui j) 0)
          (F_ui i G.T x) (uStar i G.T x 0) := by
        simpa only [h_fin1_eq x, h_strat_eq (fun j ↦ uStar j G.T x) i] using
          hF_ui i G.T hT_mem x hx
      change Γ i G.T x 0 = B_x i x
      rw [hΓ_eq i G.T hT_mem x hx, scalarCostateGamma_def, hL'.deriv, hF'.deriv, ← hvec0]; ring
    have hCons_leibniz : ∀ i : Fin N, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X, ∀ k : Fin 1,
        ∃ (u : Set ℝ) (dℋ : ℝ → ℝ → ℝ) (bound : ℝ → ℝ),
          u ∈ 𝓝 (x k) ∧
          (∀ᶠ ξ in 𝓝 (x k), AEStronglyMeasurable (fun s ↦ Real.exp (-G.r i * s) *
            playerHamiltonian G i s (Function.update x k ξ)
              (fun j ↦ uStar j s (Function.update x k ξ)) (Γ i s (Function.update x k ξ)))
            (volume.restrict (Ι t G.T))) ∧
          AEStronglyMeasurable (dℋ (x k)) (volume.restrict (Ι t G.T)) ∧
          IntervalIntegrable bound volume t G.T ∧
          (∀ᵐ s ∂volume, s ∈ Ι t G.T → ∀ ξ ∈ u, ‖dℋ ξ s‖ ≤ bound s) ∧
          (∀ᵐ s ∂volume, s ∈ Ι t G.T → ∀ ξ ∈ u,
            HasDerivAt (fun ξ' ↦ Real.exp (-G.r i * s) *
              playerHamiltonian G i s (Function.update x k ξ')
                (fun j ↦ uStar j s (Function.update x k ξ')) (Γ i s (Function.update x k ξ')))
              (dℋ ξ s) ξ) ∧
          ∀ s ∈ Set.Icc t G.T,
            HasDerivAt (fun τ ↦ Real.exp (-G.r i * τ) * Γ i τ x k) (-dℋ (x k) s) s := by
      intro i t ht x hx k; obtain rfl : k = 0 := Subsingleton.elim k 0
      obtain ⟨ε, hε, hball_X⟩ := Metric.isOpen_iff.mp hX_open x hx
      let δ : ℝ := ε / 2
      have hδ_pos : 0 < δ := half_pos hε
      have hcb_X : Metric.closedBall x δ ⊆ G.X :=
        (Metric.closedBall_subset_ball (by dsimp [δ]; linarith)).trans hball_X
      let dℋ_raw : ℝ → (Fin 1 → ℝ) → ℝ := fun s z ↦
        H_x i s z + (∑ j : Fin N, u_x s z j * H_u i s z j) +
          (Γ_x i s z + ∑ j : Fin N, Γ_u i s z j * u_x s z j) *
            G.F s z (fun j ↦ uStar j s z) 0
      let dℋ : ℝ → ℝ → ℝ := fun ξ s ↦ Real.exp (-G.r i * s) * dℋ_raw s (fun _ ↦ ξ)
      have hdℋ_prod_cont : ContinuousOn (fun p : ℝ × (Fin 1 → ℝ) ↦
          Real.exp (-G.r i * p.1) * dℋ_raw p.1 p.2) (Set.Icc 0 G.T ×ˢ G.X) :=
        ((Real.continuous_exp.comp
          (continuous_const.mul continuous_fst)).continuousOn).mul (hdℋ_cont i)
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall x δ)).exists_bound_of_continuousOn
        (hdℋ_prod_cont.mono (Set.prod_mono (fun s hs ↦ ⟨le_trans ht.1 hs.1, hs.2⟩) hcb_X))
      have hball_mem : ∀ ξ ∈ Metric.ball (x 0) δ, (fun _ : Fin 1 ↦ ξ) ∈ Metric.closedBall x δ := by
        intro ξ hξ; rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hδ_pos.le]
        intro j; fin_cases j; simpa [← dist_eq_norm] using (Metric.mem_ball.mp hξ).le
      refine ⟨Metric.ball (x 0) δ, dℋ, fun _ ↦ C, Metric.ball_mem_nhds (x 0) hδ_pos, ?_, ?_,
        intervalIntegrable_const, ?_, ?_, ?_⟩
      · filter_upwards [Metric.ball_mem_nhds (x 0) hδ_pos] with ξ hξ
        have hcont_s : ContinuousOn (fun s ↦ Real.exp (-G.r i * s) *
            playerHamiltonian G i s (Function.update x 0 ξ)
              (fun j ↦ uStar j s (Function.update x 0 ξ)) (Γ i s (Function.update x 0 ξ)))
            (Set.Ioc t G.T) := by
          simp only [h_upd_eq]
          exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
            ((hℋ_cont i).comp (continuousOn_id.prodMk continuousOn_const)
              fun s hs ↦ ⟨⟨le_trans ht.1 hs.1.le, hs.2⟩, hcb_X (hball_mem ξ hξ)⟩)
        rw [Set.uIoc_of_le ht.2]; exact hcont_s.aestronglyMeasurable measurableSet_Ioc
      · have hcont_d : ContinuousOn (dℋ (x 0)) (Set.Ioc t G.T) :=
          hdℋ_prod_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun s hs ↦ ⟨⟨le_trans ht.1 hs.1.le, hs.2⟩, by rwa [h_fin1_eq]⟩
        rw [Set.uIoc_of_le ht.2]; exact hcont_d.aestronglyMeasurable measurableSet_Ioc
      · refine Filter.Eventually.of_forall fun s hs ξ hξ ↦ ?_
        rw [Set.uIoc_of_le ht.2] at hs
        exact hC (s, fun _ ↦ ξ) ⟨⟨hs.1.le, hs.2⟩, hball_mem ξ hξ⟩
      · refine Filter.Eventually.of_forall fun s hs ξ hξ ↦ ?_
        rw [Set.uIoc_of_le ht.2] at hs
        have hderiv := (hℋ_x i s ⟨le_trans ht.1 hs.1.le, hs.2⟩ (fun _ ↦ ξ)
          (hcb_X (hball_mem ξ hξ))).const_mul (Real.exp (-G.r i * s))
        have hfun : (fun ξ' ↦ Real.exp (-G.r i * s) *
            playerHamiltonian G i s (Function.update x 0 ξ')
              (fun j ↦ uStar j s (Function.update x 0 ξ'))
              (Γ i s (Function.update x 0 ξ'))) =
            fun y ↦ Real.exp (-G.r i * s) *
              playerHamiltonian G i s (fun _ ↦ y) (fun j ↦ uStar j s (fun _ ↦ y))
                (Γ i s (fun _ ↦ y)) :=
          funext fun ξ' ↦ by simp only [h_upd_eq]
        rw [hfun]; exact hderiv
      · intro s hs
        have hs0 : s ∈ Set.Icc 0 G.T := ⟨le_trans ht.1 hs.1, hs.2⟩
        have hΓ_s := hΓ_t i s hs0 x hx
        have hℋ_s := hℋ_x i s hs0 x hx
        have hident := conservative_pde_deriv_identity (G.r i) s (x 0)
          (fun τ ↦ Γ i τ x 0)
          (fun ξ ↦ playerHamiltonian G i s (fun _ ↦ ξ)
            (fun j ↦ uStar j s (fun _ ↦ ξ)) (Γ i s (fun _ ↦ ξ)))
          (∑ j : Fin N, Γ_u i s x j * u_t s x j) (dℋ_raw s x) hΓ_s hℋ_s
        have heq0 := (conservative_pde_eq_zero_iff_mpne_pde i (G.r i) s (x 0)
          (G.F s x (fun j ↦ uStar j s x) 0) (H_x i s x) (Γ_x i s x)
          (fun τ ↦ Γ i τ x 0)
          (fun ξ ↦ playerHamiltonian G i s (fun _ ↦ ξ)
            (fun j ↦ uStar j s (fun _ ↦ ξ)) (Γ i s (fun _ ↦ ξ)))
          (Γ_u i s x) (H_u i s x) (u_t s x) (u_x s x)
          (hFOC i s hs0 x hx) hΓ_s hℋ_s).mpr (hMPNE_PDE i s hs0 x hx)
        rw [hident.1.deriv, hident.2.1.deriv] at heq0
        have hneg : Real.exp (-G.r i * s) * (-G.r i * Γ i s x 0 +
            ∑ j : Fin N, Γ_u i s x j * u_t s x j) = -dℋ (x 0) s := by
          dsimp only [dℋ]; rw [h_fin1_eq]; linarith
        rw [hneg] at hident; exact hident.1
    have hthm := theorem2_mpne_of_conservative_pde G U_adm uStar traj Γ
      (fun i _ z ↦ B_x i z) hX_open hAdm huStar_adm htraj
      (fun i x hx k ↦ by fin_cases k; exact hB_deriv i x hx)
      hTerm hℋ_cont hΓ_cont hCons_leibniz hMax hL_int hD_int
    exact ⟨hΓ_eq, hthm.1, hthm.2.1, hthm.2.2⟩
  · have hno : ∀ t ∈ Set.Icc 0 G.T, False := fun t ht ↦ hT (ht.1.trans ht.2)
    refine ⟨fun _ t ht ↦ (hno t ht).elim, fun _ t ht ↦ (hno t ht).elim,
      (isMPNE_iff ..).mpr ⟨huStar_adm, fun t ht ↦ (hno t ht).elim⟩,
      fun _ t ht ↦ (hno t ht).elim⟩

/-- One-player specialization of `theorem2_mpne_of_conservative_pde`: for a single-agent optimal
control problem `OC`, an admissible feedback control solving the conservative PDE with terminal
condition $\gamma(T, x) = b_x(x)$ and Hamiltonian maximization yields $V_x = \gamma$,
$V = J(\cdot; u^*)$, and `IsOptimalFeedbackControl`. -/
theorem optimal_control_of_conservative_pde {n : ℕ} (OC : OptimalControlProblem 1 n)
    (X U : Set (Fin n → ℝ)) (U_adm : Set (ℝ → (Fin n → ℝ) → (Fin n → ℝ)))
    (uStar : Fin 1 → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (traj : (Fin 1 → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) → ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (γ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (b_x : Fin n → (Fin n → ℝ) → ℝ)
    (hX_open : IsOpen X)
    (hAdm : IsAdmissibleFeedbackProfile
      { L := fun _ ↦ OC.ℓ, r := fun _ ↦ OC.ρ, F := OC.f, B := fun _ ↦ OC.b,
        X := X, U := fun _ ↦ U, T := OC.T } uStar)
    (huStar_adm : uStar 0 ∈ U_adm)
    (htraj : ∀ ui ∈ U_adm, ∀ t ∈ Set.Icc 0 OC.T, ∀ x ∈ X,
      IsClosedLoopTrajectoryOn OC.f X (fun _ ↦ U) (updateFeedbackProfile uStar 0 ui) t OC.T x
        (traj (updateFeedbackProfile uStar 0 ui) t x))
    (hb_deriv : ∀ x ∈ X, ∀ k : Fin n,
      HasDerivAt (fun ξ ↦ OC.b OC.T (Function.update x k ξ)) (b_x k x) (x k))
    (hTerm : ∀ x ∈ X, ∀ k : Fin n, γ OC.T x k = b_x k x)
    (hℋ_cont : ContinuousOn
      (fun p : ℝ × (Fin n → ℝ) ↦
        controlHamiltonian OC p.1 p.2 (fun j ↦ uStar j p.1 p.2) (γ p.1 p.2))
      (Set.Icc 0 OC.T ×ˢ X))
    (hγ_cont : ContinuousOn (Function.uncurry γ) (Set.Icc 0 OC.T ×ˢ X))
    (hCons_leibniz : ∀ t ∈ Set.Icc 0 OC.T, ∀ x ∈ X, ∀ k : Fin n,
      ∃ (u : Set ℝ) (dℋ : ℝ → ℝ → ℝ) (bound : ℝ → ℝ),
        u ∈ 𝓝 (x k) ∧
        (∀ᶠ ξ in 𝓝 (x k), AEStronglyMeasurable (fun s ↦ Real.exp (-OC.ρ * s) *
          controlHamiltonian OC s (Function.update x k ξ)
            (fun j ↦ uStar j s (Function.update x k ξ)) (γ s (Function.update x k ξ)))
          (volume.restrict (Ι t OC.T))) ∧
        AEStronglyMeasurable (dℋ (x k)) (volume.restrict (Ι t OC.T)) ∧
        IntervalIntegrable bound volume t OC.T ∧
        (∀ᵐ s ∂volume, s ∈ Ι t OC.T → ∀ ξ ∈ u, ‖dℋ ξ s‖ ≤ bound s) ∧
        (∀ᵐ s ∂volume, s ∈ Ι t OC.T → ∀ ξ ∈ u,
          HasDerivAt (fun ξ' ↦ Real.exp (-OC.ρ * s) *
            controlHamiltonian OC s (Function.update x k ξ')
              (fun j ↦ uStar j s (Function.update x k ξ')) (γ s (Function.update x k ξ')))
            (dℋ ξ s) ξ) ∧
        ∀ s ∈ Set.Icc t OC.T,
          HasDerivAt (fun τ ↦ Real.exp (-OC.ρ * τ) * γ τ x k) (-dℋ (x k) s) s)
    (hMax : ∀ t ∈ Set.Icc 0 OC.T, ∀ x ∈ X, ∀ w ∈ U,
      controlHamiltonian OC t x (updateStrategy (fun j ↦ uStar j t x) 0 w) (γ t x) ≤
        controlHamiltonian OC t x (fun j ↦ uStar j t x) (γ t x))
    (hL_int : ∀ ui ∈ U_adm, ∀ t ∈ Set.Icc 0 OC.T, ∀ x ∈ X,
      IntervalIntegrable (fun s ↦ Real.exp (-OC.ρ * (s - t)) *
        OC.ℓ s (traj (updateFeedbackProfile uStar 0 ui) t x s)
          (fun j ↦ updateFeedbackProfile uStar 0 ui j s
            (traj (updateFeedbackProfile uStar 0 ui) t x s))) volume t OC.T)
    (hD_int : ∀ ui ∈ U_adm, ∀ t ∈ Set.Icc 0 OC.T, ∀ x ∈ X,
      IntervalIntegrable (fun s ↦ Real.exp (-OC.ρ * (s - t)) *
        (-controlHamiltonian OC s (traj (updateFeedbackProfile uStar 0 ui) t x s)
            (fun j ↦ uStar j s (traj (updateFeedbackProfile uStar 0 ui) t x s))
            (γ s (traj (updateFeedbackProfile uStar 0 ui) t x s)) +
          OC.f s (traj (updateFeedbackProfile uStar 0 ui) t x s)
            (fun j ↦ updateFeedbackProfile uStar 0 ui j s
              (traj (updateFeedbackProfile uStar 0 ui) t x s)) ⬝ᵥ
            γ s (traj (updateFeedbackProfile uStar 0 ui) t x s))) volume t OC.T) :
    let V : ℝ → (Fin n → ℝ) → ℝ := fun t x ↦ Real.exp (-OC.ρ * (OC.T - t)) * OC.b OC.T x +
      ∫ s in t..OC.T, Real.exp (-OC.ρ * (s - t)) *
        controlHamiltonian OC s x (fun j ↦ uStar j s x) (γ s x)
    (∀ t ∈ Set.Icc 0 OC.T, ∀ x ∈ X, ∀ k : Fin n,
      HasDerivAt (fun ξ ↦ V t (Function.update x k ξ)) (γ t x k) (x k)) ∧
      IsOptimalFeedbackControl OC X {u | ∀ i : Fin 1, u i ∈ U_adm} uStar traj ∧
      ∀ t ∈ Set.Icc 0 OC.T, ∀ x ∈ X,
        controlPayoffAlong OC t (traj uStar t x) uStar = V t x := by
  let G : DifferentialGame 1 n :=
    { L := fun _ ↦ OC.ℓ, r := fun _ ↦ OC.ρ, F := OC.f, B := fun _ ↦ OC.b,
      X := X, U := fun _ ↦ U, T := OC.T }
  have hH_eq : ∀ i s z u p, playerHamiltonian G i s z u p = controlHamiltonian OC s z u p :=
    fun _ _ _ _ _ ↦ by rw [playerHamiltonian_apply, controlHamiltonian_def]
  have hV_eq : ∀ i, valueFromReducedHamiltonian G uStar (fun _ ↦ γ) i =
      fun τ z ↦ Real.exp (-OC.ρ * (OC.T - τ)) * OC.b OC.T z +
        ∫ s in τ..OC.T, Real.exp (-OC.ρ * (s - τ)) *
          controlHamiltonian OC s z (fun j ↦ uStar j s z) (γ s z) := by
    intro i; ext τ z; simp only [valueFromReducedHamiltonian_def, hH_eq, G]
  have hthm := theorem2_mpne_of_conservative_pde G (fun _ ↦ U_adm) uStar traj (fun _ ↦ γ)
    (fun _ ↦ b_x) hX_open hAdm (fun i ↦ by fin_cases i; exact huStar_adm)
    (fun i ui hui t ht x hx ↦ by fin_cases i; exact htraj ui hui t ht x hx)
    (fun _ x hx k ↦ hb_deriv x hx k) (fun _ x hx k ↦ hTerm x hx k)
    (fun i ↦ by simp only [hH_eq]; exact hℋ_cont)
    (fun _ ↦ hγ_cont)
    (fun i t ht x hx k ↦ by simp only [hH_eq, G]; exact hCons_leibniz t ht x hx k)
    (fun t ht x hx i w hw ↦ by fin_cases i; simp only [hH_eq]; exact hMax t ht x hx w hw)
    (fun i ui hui t ht x hx ↦ by fin_cases i; exact hL_int ui hui t ht x hx)
    (fun i ui hui t ht x hx ↦ by fin_cases i; simp only [hH_eq, G]; exact hD_int ui hui t ht x hx)
  refine ⟨fun t ht x hx k ↦ by simpa [hV_eq] using hthm.1 0 t ht x hx k,
    (isMPNE_one_iff_isOptimalFeedbackControl G (fun _ ↦ U_adm) uStar traj).mp hthm.2.1,
    fun t ht x hx ↦ ?_⟩
  have h := hthm.2.2 0 t ht x hx
  rw [← DifferentialGame.controlPayoffAlong_toOptimalControlProblem G, hV_eq] at h
  exact h

private theorem eq_zero_on_Icc_of_derivWithin_zero {t T : ℝ} {g : ℝ → ℝ}
    (hg_t : g t = 0)
    (hg_d : ∀ s ∈ Set.Icc t T, HasDerivWithinAt g 0 (Set.Icc t T) s) :
    ∀ s ∈ Set.Icc t T, g s = 0 := by
  intro s hs
  rcases eq_or_lt_of_le (le_trans hs.1 hs.2) with h_eq | h_lt
  · rw [le_antisymm (hs.2.trans_eq h_eq.symm) hs.1, hg_t]
  · have hdiff : DifferentiableOn ℝ g (Set.Icc t T) :=
      fun τ hτ ↦ (hg_d τ hτ).differentiableWithinAt
    have hderiv : ∀ τ ∈ Set.Ico t T, derivWithin g (Set.Icc t T) τ = 0 := fun τ hτ ↦
      (hg_d τ (Set.Ico_subset_Icc_self hτ)).derivWithin
        ((uniqueDiffOn_Icc h_lt) τ (Set.Ico_subset_Icc_self hτ))
    rw [constant_of_derivWithin_zero hdiff hderiv s hs, hg_t]

private theorem hasDerivWithinAt_integral_of_continuousOn_Icc {g : ℝ → ℝ} {t s : ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc t 1) :
    HasDerivWithinAt (fun τ ↦ ∫ r in t..τ, g r) (g s) (Set.Icc t 1) s := by
  let g_ext : ℝ → ℝ := fun r ↦ g (Set.projIcc (0 : ℝ) 1 zero_le_one r)
  have hg_ext_cont : Continuous g_ext :=
    hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun r ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one r).2
  have hderiv : HasDerivAt (fun τ ↦ ∫ r in t..τ, g_ext r) (g_ext s) s :=
    intervalIntegral.integral_hasDerivAt_right (hg_ext_cont.intervalIntegrable t s)
      hg_ext_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_ext_cont.continuousAt
  have hgs : g_ext s = g s := by
    simp [g_ext, Set.projIcc_of_mem zero_le_one ⟨le_trans ht.1 hs.1, hs.2⟩]
  rw [hgs] at hderiv
  refine hderiv.hasDerivWithinAt.congr (fun τ hτ ↦ intervalIntegral.integral_congr fun r hr ↦ ?_)
    (intervalIntegral.integral_congr fun r hr ↦ ?_)
  · rw [Set.uIcc_of_le hτ.1] at hr
    simp [g_ext, Set.projIcc_of_mem zero_le_one ⟨le_trans ht.1 hr.1, le_trans hr.2 hτ.2⟩]
  · rw [Set.uIcc_of_le hs.1] at hr
    simp [g_ext, Set.projIcc_of_mem zero_le_one ⟨le_trans ht.1 hr.1, le_trans hr.2 hs.2⟩]

/-- Non-vacuity witness exercising `theorem2_mpne_of_scalar_mpne_pde` (and hence
`theorem2_mpne_of_conservative_pde`): a discounted ($r_i = 1 > 0$), non-constant 2-player scalar
differential game with $L^i(u) = -(u^i)^2 / 2$, $F(u) = -(u^0 + u^1)$, $B^i(x) = x$, $T = 1$,
time-varying $\mathcal{C}^1$ equilibrium $u^{*i}(t, x) = -e^{t - 1}$, and costate
$\Gamma^i(t, x) = e^{t - 1}$ over the non-constant $\mathcal{C}^1$ open-loop control class. -/
theorem theorem2_mpne_of_conservative_pde_witness :
    let G : DifferentialGame 2 1 :=
      { L := fun i _ _ u ↦ -(u i 0) ^ 2 / 2, r := fun _ ↦ 1,
        F := fun _ _ u _ ↦ -(u 0 0 + u 1 0), B := fun _ _ x ↦ x 0,
        X := Set.univ, U := fun _ ↦ Set.univ, T := 1 }
    let U_adm : Fin 2 → Set (ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ)) :=
      fun _ ↦ {ϕ | ∃ c : ℝ → Fin 1 → ℝ, ContDiffOn ℝ 1 c (Set.Icc 0 1) ∧ ϕ = fun t _ ↦ c t}
    let uStar : Fin 2 → ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
      fun _ t _ _ ↦ -Real.exp (t - 1)
    let traj : (Fin 2 → ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ)) →
        ℝ → (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) :=
      fun ϕ t x s _ ↦ x 0 - ∫ τ in t..s, (ϕ 0 τ 0 0 + ϕ 1 τ 0 0)
    let Γ : Fin 2 → ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
      fun _ t _ _ ↦ Real.exp (t - 1)
    G.IsWellFormed ∧ G.IsSmoothData ∧ IsAdmissibleFeedbackProfile G uStar ∧
      (∀ i : Fin 2, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
        Γ i t x 0 = scalarCostateGamma
          (fun s ξ u ↦ G.L i s (fun _ ↦ ξ) (fun j _ ↦ u j))
          (fun s ξ u ↦ G.F s (fun _ ↦ ξ) (fun j _ ↦ u j) 0)
          i t (x 0) (fun j ↦ uStar j t x 0)) ∧
      (∀ i : Fin 2, ∀ s ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
        scalarMPNEPDEExpr i (G.r i) (Γ i s x 0) (G.F s x (fun j ↦ uStar j s x) 0)
          0 0 (fun j ↦ if j = i then -1 else 0)
          (fun j ↦ if j = i then 0 else -Real.exp (s - 1))
          (fun _ ↦ -Real.exp (s - 1)) (fun _ ↦ 0) = 0) ∧
      (∀ i : Fin 2, ∀ x ∈ G.X,
        SatisfiesTerminalCondition (n := 1) (Γ i G.T x)
          (Matrix.of fun _ _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ))) ∧
      (∀ i : Fin 2, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X, ∀ k : Fin 1,
        HasDerivAt (fun ξ ↦ valueFromReducedHamiltonian G uStar Γ i t (Function.update x k ξ))
          (Γ i t x k) (x k)) ∧
      IsMPNE G U_adm uStar traj ∧
      ∀ i : Fin 2, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
        playerPayoffAlong G i t (traj uStar t x) uStar =
          valueFromReducedHamiltonian G uStar Γ i t x := by
  intro G U_adm uStar traj Γ
  have hWF : G.IsWellFormed :=
    (DifferentialGame.isWellFormed_iff G).mpr ⟨by norm_num [G], fun _ ↦ by norm_num [G]⟩
  have hSmooth : G.IsSmoothData := by
    rw [DifferentialGame.isSmoothData_iff]
    have hcoord : ∀ j : Fin 2, ContDiff ℝ 2
        (fun p : ℝ × (Fin 1 → ℝ) × (Fin 2 → Fin 1 → ℝ) ↦ p.2.2 j 0) := fun j ↦
      (contDiff_apply ℝ _ 0).comp ((contDiff_apply ℝ _ j).comp (contDiff_snd.comp contDiff_snd))
    exact ⟨ContDiff.contDiffOn (n := 2) (contDiff_pi.mpr fun _ ↦ ((hcoord 0).add (hcoord 1)).neg),
      fun i ↦ ContDiff.contDiffOn (n := 2) (((hcoord i).pow 2).neg.div_const 2),
      fun _ ↦ ContDiff.contDiffOn (n := 2) ((contDiff_apply ℝ _ 0).comp contDiff_snd)⟩
  have huStar_cd : ∀ i : Fin 2,
      ContDiffOn ℝ 1 (fun t : ℝ ↦ (fun _ : Fin 1 ↦ -Real.exp (t - 1))) (Set.Icc 0 1) := fun _ ↦
    ContDiff.contDiffOn (n := 1)
      (contDiff_pi.mpr fun _ ↦ (Real.contDiff_exp.comp (contDiff_id.sub contDiff_const)).neg)
  have huStar_adm : ∀ i : Fin 2, uStar i ∈ U_adm i := fun i ↦
    ⟨fun t _ ↦ -Real.exp (t - 1), huStar_cd i, rfl⟩
  have h_upd_indep : ∀ i ui, ui ∈ U_adm i → ∀ j : Fin 2, ∀ s y,
      updateFeedbackProfile uStar i ui j s y = updateFeedbackProfile uStar i ui j s 0 := by
    rintro i ui ⟨c, _, hc⟩ j s y
    by_cases hj : j = i <;> simp [hj, hc, uStar]
  have h_upd_cont : ∀ i ui, ui ∈ U_adm i → ∀ j : Fin 2,
      ContinuousOn (fun s ↦ updateFeedbackProfile uStar i ui j s 0 0) (Set.Icc 0 1) := by
    rintro i ui ⟨c, hc_cd, hc⟩ j
    by_cases hj : j = i
    · subst hj; simpa [hc] using continuousOn_pi.mp hc_cd.continuousOn 0
    · simp only [updateFeedbackProfile_ne _ _ _ _ hj, uStar]
      exact (Real.continuous_exp.comp (continuous_id.sub continuous_const)).neg.continuousOn
  have htraj : ∀ i : Fin 2, ∀ ui ∈ U_adm i, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
      IsClosedLoopTrajectoryOn G.F G.X G.U (updateFeedbackProfile uStar i ui) t G.T x
        (traj (updateFeedbackProfile uStar i ui) t x) := by
    intro i ui hui t ht x _
    let ϕ := updateFeedbackProfile uStar i ui
    have hg_cont : ContinuousOn (fun τ ↦ ϕ 0 τ 0 0 + ϕ 1 τ 0 0) (Set.Icc 0 1) :=
      (h_upd_cont i ui hui 0).add (h_upd_cont i ui hui 1)
    refine (isClosedLoopTrajectoryOn_iff ..).mpr
      ⟨by ext k; fin_cases k; simp [traj], fun _ _ ↦ Set.mem_univ _, fun _ _ _ ↦ Set.mem_univ _,
        fun s hs k ↦ ?_⟩
    fin_cases k
    have hF_eq : G.F s (traj ϕ t x s) (fun j ↦ ϕ j s (traj ϕ t x s)) 0 =
        -(ϕ 0 s 0 0 + ϕ 1 s 0 0) := by
      simp only [G, ϕ, h_upd_indep i ui hui]
    rw [hF_eq]
    simpa using (hasDerivWithinAt_integral_of_continuousOn_Icc hg_cont ht hs).const_sub (x 0)
  have hAdm : IsAdmissibleFeedbackProfile G uStar := by
    rw [isAdmissibleFeedbackProfile_iff]
    refine ⟨fun i ↦ ⟨ContDiff.contDiffOn (n := 1) (contDiff_pi.mpr fun _ ↦
        (Real.contDiff_exp.comp (contDiff_fst.sub contDiff_const)).neg),
      fun _ _ _ _ ↦ Set.mem_univ _⟩, fun t ht x hx ↦ ⟨⟨traj uStar t x,
        by simpa using htraj 0 (uStar 0) (huStar_adm 0) t ht x hx⟩, ?_⟩⟩
    intro y₁ y₂ hy₁ hy₂ s hs
    have h1 := (isClosedLoopTrajectoryOn_iff ..).mp hy₁
    have h2 := (isClosedLoopTrajectoryOn_iff ..).mp hy₂
    have hdiff_zero : ∀ τ ∈ Set.Icc t G.T,
        HasDerivWithinAt (fun r ↦ y₁ r 0 - y₂ r 0) 0 (Set.Icc t G.T) τ := by
      intro τ hτ
      have hd1 := h1.2.2.2 τ hτ 0
      have heqF : G.F τ (y₁ τ) (fun j ↦ uStar j τ (y₁ τ)) 0 =
          G.F τ (y₂ τ) (fun j ↦ uStar j τ (y₂ τ)) 0 := by simp [G, uStar]
      rw [heqF] at hd1
      simpa using hd1.fun_sub (h2.2.2.2 τ hτ 0)
    have hsub0 := eq_zero_on_Icc_of_derivWithin_zero (by rw [h1.1, h2.1, sub_self]) hdiff_zero s hs
    ext k; have hk : k = 0 := Subsingleton.elim k 0; subst hk; exact sub_eq_zero.mp hsub0
  have hMPNE_PDE : ∀ i : Fin 2, ∀ s ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
      scalarMPNEPDEExpr i (G.r i) (Γ i s x 0) (G.F s x (fun j ↦ uStar j s x) 0)
        0 0 (fun j ↦ if j = i then -1 else 0)
        (fun j ↦ if j = i then 0 else -Real.exp (s - 1))
        (fun _ ↦ -Real.exp (s - 1)) (fun _ ↦ 0) = 0 := by
    intro i s _ x _
    rw [scalarMPNEPDEExpr_eq_total_deriv_form i (G.r i) (Γ i s x 0)
      (G.F s x (fun j ↦ uStar j s x) 0) 0 0 (fun j ↦ if j = i then -1 else 0)
      (fun j ↦ if j = i then 0 else -Real.exp (s - 1))
      (fun _ ↦ -Real.exp (s - 1)) (fun _ ↦ 0) (by simp)]
    fin_cases i <;> simp [G, Γ]
  have hTerm_curva : ∀ i : Fin 2, ∀ x ∈ G.X,
      SatisfiesTerminalCondition (n := 1) (fun _ ↦ Real.exp (G.T - 1))
        (Matrix.of fun _ _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ)) := fun _ _ _ ↦ by
    rw [satisfiesTerminalCondition_def]; ext k; fin_cases k; simp [G, Matrix.mulVec, dotProduct]
  have hH_val : ∀ i : Fin 2, ∀ s : ℝ, ∀ z : Fin 1 → ℝ,
      playerHamiltonian G i s z (fun j ↦ uStar j s z) (Γ i s z) =
        (3 / 2 : ℝ) * Real.exp (s - 1) ^ 2 := fun i s z ↦ by
    rw [playerHamiltonian_apply]; simp only [G, uStar, Γ, dotProduct, Fin.sum_univ_one]; ring
  have hL_deriv : ∀ (i : Fin 2) (t : ℝ) (x : Fin 1 → ℝ),
      HasDerivAt (fun ui : ℝ ↦ -(ui ^ 2) / 2) (Real.exp (t - 1)) (uStar i t x 0) := by
    intro i t x
    have h1 : HasDerivAt (fun ui : ℝ ↦ ui * ui)
        (uStar i t x 0 + uStar i t x 0) (uStar i t x 0) := by
      simpa using (hasDerivAt_id' (uStar i t x 0)).fun_mul (hasDerivAt_id' (uStar i t x 0))
    convert (h1.fun_neg).div_const 2 using 1
    · ext ui; ring
    · simp [uStar]
  have hexp_cont : ∀ (i : Fin 2) (t : ℝ),
      ContinuousOn (fun s ↦ Real.exp (-G.r i * (s - t))) (Set.Icc 0 1) := fun i t ↦
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hthm := theorem2_mpne_of_scalar_mpne_pde G U_adm uStar traj Γ
    (fun _ _ ↦ 1) (fun _ s _ ↦ Real.exp (s - 1)) (fun _ _ _ ↦ -1)
    (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
    (fun i _ _ j ↦ if j = i then -1 else 0)
    (fun i s _ j ↦ if j = i then 0 else -Real.exp (s - 1))
    (fun s _ _ ↦ -Real.exp (s - 1)) (fun _ _ _ ↦ 0)
    isOpen_univ hAdm huStar_adm htraj
    (fun _ x _ ↦ by simpa [G] using hasDerivAt_id' (x 0))
    (fun i t _ x _ ↦ by
      have hfn : (fun ui : ℝ ↦ G.L i t x
          (updateStrategy (fun j ↦ uStar j t x) i (fun _ ↦ ui))) =
          fun ui ↦ -(ui ^ 2) / 2 := by ext ui; simp [G]
      rw [hfn]; exact hL_deriv i t x)
    (fun i t _ x _ ↦ by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · have hfn : (fun ui : ℝ ↦ G.F t x
            (updateStrategy (fun j ↦ uStar j t x) 0 (fun _ ↦ ui)) 0) =
            fun ui ↦ -(ui + uStar 1 t x 0) := by ext ui; simp [G]
        rw [hfn]; exact ((hasDerivAt_id' (uStar 0 t x 0)).add_const (uStar 1 t x 0)).fun_neg
      · have hfn : (fun ui : ℝ ↦ G.F t x
            (updateStrategy (fun j ↦ uStar j t x) 1 (fun _ ↦ ui)) 0) =
            fun ui ↦ -(uStar 0 t x 0 + ui) := by ext ui; simp [G]
        rw [hfn]; exact ((hasDerivAt_id' (uStar 1 t x 0)).const_add (uStar 0 t x 0)).fun_neg)
    (fun _ _ _ _ _ ↦ by norm_num)
    (fun i t _ x _ ↦ by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · have hfn : (fun ui : ℝ ↦ scalarPlayerHamiltonian
              (fun s ξ u ↦ G.L 0 s (fun _ ↦ ξ) (fun j _ ↦ u j))
              (fun s ξ u ↦ G.F s (fun _ ↦ ξ) (fun j _ ↦ u j) 0)
              t (x 0) (updateStrategy (fun j ↦ uStar j t x 0) 0 ui) (Γ 0 t x 0)) =
            fun ui ↦ -(ui ^ 2) / 2 + -(ui + uStar 1 t x 0) * Real.exp (t - 1) := by
          ext ui; simp [G, Γ]
        rw [hfn]
        convert (hL_deriv 0 t x).fun_add ((((hasDerivAt_id' (uStar 0 t x 0)).add_const
          (uStar 1 t x 0)).fun_neg).mul_const (Real.exp (t - 1))) using 1
        simp
      · have hfn : (fun ui : ℝ ↦ scalarPlayerHamiltonian
              (fun s ξ u ↦ G.L 1 s (fun _ ↦ ξ) (fun j _ ↦ u j))
              (fun s ξ u ↦ G.F s (fun _ ↦ ξ) (fun j _ ↦ u j) 0)
              t (x 0) (updateStrategy (fun j ↦ uStar j t x 0) 1 ui) (Γ 1 t x 0)) =
            fun ui ↦ -(ui ^ 2) / 2 + -(uStar 0 t x 0 + ui) * Real.exp (t - 1) := by
          ext ui; simp [G, Γ]
        rw [hfn]
        convert (hL_deriv 1 t x).fun_add ((((hasDerivAt_id' (uStar 1 t x 0)).const_add
          (uStar 0 t x 0)).fun_neg).mul_const (Real.exp (t - 1))) using 1
        simp)
    (fun i _ _ _ _ ↦ by simp)
    (fun i s _ x _ ↦ by
      have hsum : (∑ j : Fin 2, (if j = i then (-1 : ℝ) else 0) * -Real.exp (s - 1)) =
          Real.exp (s - 1) := by fin_cases i <;> simp
      rw [hsum]; simpa using ((hasDerivAt_id s).sub_const 1).exp)
    (fun i s _ x _ ↦ by
      have hfn : (fun ξ : ℝ ↦ playerHamiltonian G i s (fun _ ↦ ξ)
          (fun j ↦ uStar j s (fun _ ↦ ξ)) (Γ i s (fun _ ↦ ξ))) =
          fun _ ↦ (3 / 2 : ℝ) * Real.exp (s - 1) ^ 2 := funext fun ξ ↦ hH_val i s (fun _ ↦ ξ)
      rw [hfn]; simpa using hasDerivAt_const (x 0) ((3 / 2 : ℝ) * Real.exp (s - 1) ^ 2))
    hMPNE_PDE hTerm_curva
    (fun i ↦ by
      have hfn : (fun p : ℝ × (Fin 1 → ℝ) ↦
          playerHamiltonian G i p.1 p.2 (fun j ↦ uStar j p.1 p.2) (Γ i p.1 p.2)) =
          fun p ↦ (3 / 2 : ℝ) * Real.exp (p.1 - 1) ^ 2 := funext fun ⟨s, z⟩ ↦ hH_val i s z
      rw [hfn]
      exact (continuous_const.mul
        ((Real.continuous_exp.comp (continuous_fst.sub continuous_const)).pow 2)).continuousOn)
    (fun _ ↦ (continuous_pi fun _ ↦
      Real.continuous_exp.comp (continuous_fst.sub continuous_const)).continuousOn)
    (fun _ ↦ by simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ × (Fin 1 → ℝ) ↦ (0 : ℝ))
      (Set.Icc 0 G.T ×ˢ G.X)))
    (fun t _ x _ i w _ ↦ by
      rw [hH_val, playerHamiltonian_apply]
      fin_cases i <;> simp [G, uStar, Γ, dotProduct] <;>
        nlinarith [sq_nonneg (w 0 + Real.exp (t - 1))])
    (fun i ui hui t ht x _ ↦ by
      have h2 : ContinuousOn (fun s ↦ -(updateFeedbackProfile uStar i ui i s 0 0) ^ 2 / 2)
          (Set.Icc 0 1) := (((h_upd_cont i ui hui i).pow 2).neg).div_const 2
      have heq : (fun s ↦ Real.exp (-G.r i * (s - t)) *
          G.L i s (traj (updateFeedbackProfile uStar i ui) t x s)
            (fun j ↦ updateFeedbackProfile uStar i ui j s
              (traj (updateFeedbackProfile uStar i ui) t x s))) =
          fun s ↦ Real.exp (-G.r i * (s - t)) *
            (-(updateFeedbackProfile uStar i ui i s 0 0) ^ 2 / 2) :=
        funext fun s ↦ by simp only [G, h_upd_indep i ui hui]
      rw [heq]
      exact (((hexp_cont i t).mul h2).mono (Set.uIcc_of_le ht.2 ▸
        fun s hs ↦ ⟨le_trans ht.1 hs.1, hs.2⟩)).intervalIntegrable)
    (fun i ui hui t ht x _ ↦ by
      have hH_c : ContinuousOn (fun s ↦ -((3 / 2 : ℝ) * Real.exp (s - 1) ^ 2)) (Set.Icc 0 1) :=
        ((continuous_const.mul ((Real.continuous_exp.comp
          (continuous_id.sub continuous_const)).pow 2)).neg).continuousOn
      have hF_c : ContinuousOn (fun s ↦ -(updateFeedbackProfile uStar i ui 0 s 0 0 +
          updateFeedbackProfile uStar i ui 1 s 0 0) * Real.exp (s - 1)) (Set.Icc 0 1) :=
        (((h_upd_cont i ui hui 0).add (h_upd_cont i ui hui 1)).neg).mul
          (Real.continuous_exp.comp (continuous_id.sub continuous_const)).continuousOn
      have heq : (fun s ↦ Real.exp (-G.r i * (s - t)) *
          (-playerHamiltonian G i s (traj (updateFeedbackProfile uStar i ui) t x s)
              (fun j ↦ uStar j s (traj (updateFeedbackProfile uStar i ui) t x s))
              (Γ i s (traj (updateFeedbackProfile uStar i ui) t x s)) +
            G.F s (traj (updateFeedbackProfile uStar i ui) t x s)
              (fun j ↦ updateFeedbackProfile uStar i ui j s
                (traj (updateFeedbackProfile uStar i ui) t x s)) ⬝ᵥ
              Γ i s (traj (updateFeedbackProfile uStar i ui) t x s))) =
          fun s ↦ Real.exp (-G.r i * (s - t)) *
            (-((3 / 2 : ℝ) * Real.exp (s - 1) ^ 2) +
              -(updateFeedbackProfile uStar i ui 0 s 0 0 +
                updateFeedbackProfile uStar i ui 1 s 0 0) * Real.exp (s - 1)) :=
        funext fun s ↦ by
          simp only [hH_val, G, Γ, dotProduct, Fin.sum_univ_one, h_upd_indep i ui hui]
      rw [heq]
      exact (((hexp_cont i t).mul (hH_c.add hF_c)).mono (Set.uIcc_of_le ht.2 ▸
        fun s hs ↦ ⟨le_trans ht.1 hs.1, hs.2⟩)).intervalIntegrable)
  exact ⟨hWF, hSmooth, hAdm, hthm.1, hMPNE_PDE, hTerm_curva, hthm.2.1, hthm.2.2.1, hthm.2.2.2⟩

end Papers.arxiv_2407_20810
