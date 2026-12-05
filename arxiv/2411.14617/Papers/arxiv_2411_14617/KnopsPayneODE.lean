module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred S. Carasso, "Data assimilation in 2D
   incompressible Navier-Stokes equations, using a stabilized explicit $O(\Delta t)^2$ leapfrog
   finite difference scheme run backward in time", arXiv:2411.14617,
   https://arxiv.org/abs/2411.14617, DOI: https://doi.org/10.6028/NIST.TN.2299. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14617.NavierStokes2D

import PaperLib.Analysis.PDE.Carleman
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv

/-!
# Knops–Payne Stabilizing Classes, ODE Log-Convexity, and Hurricane Ivan Thresholds

This module formalizes the Knops–Payne $L^2$ difference energy, the stabilizing velocity and
vorticity classes $\mathcal{E}$ and $\mathcal{Q}$, the stability parameters
$(a, b, c, \mu, \Gamma)$, the ODE logarithmic-convexity interpolation bound via shifted
three-lines Carleman interpolation, and the Hurricane Ivan numerical uncertainty thresholds, in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_14617.nsDiffEnergy`: $L^2$ difference energy $F(t) = \|u(t) - v(t)\|_2^2$
  on `unitSquareDomain`.
* `Papers.arxiv_2411_14617.InClassE`, `Papers.arxiv_2411_14617.InClassQ`: stabilizing
  bounds on $\sup_{\Omega \times [0, T]} \|u\|^2$ and
  $\sup_{\Omega \times [0, T]} (\|v\|^2 + \omega^2 + \|v_t\|^2)$.
* `Papers.arxiv_2411_14617.kpA`, `Papers.arxiv_2411_14617.kpB`,
  `Papers.arxiv_2411_14617.kpC`, `Papers.arxiv_2411_14617.kpMu`,
  `Papers.arxiv_2411_14617.kpGamma`: Knops–Payne stability constants, weight $\mu(t)$, and
  amplification factor $\Gamma(E, Q, \nu, t, T)$.
* `Papers.arxiv_2411_14617.knopsPayne_bound_of_diff_ineq`: ODE log-convexity inequality via
  $s = \mu(t)$ and `TauCeti.PDE.le_exp_mul_rpow_of_convexOn_log_add_sq_Ioo`, together with the
  strictly positive exponential witness `knopsPayne_bound_of_diff_ineq_witness`.
* `Papers.arxiv_2411_14617.hurricaneIvan_kpA`,
  `Papers.arxiv_2411_14617.hurricaneIvan_kpB_and_kpC`,
  `Papers.arxiv_2411_14617.hurricaneIvan_kpGamma_small`,
  `Papers.arxiv_2411_14617.hurricaneIvan_kpGamma_large`: Hurricane Ivan parameter values and
  two-sided $\mu(T/2)$ and $\Gamma(T/2)$ brackets across the transition from $T = 10^{-9}$
  ($\Gamma(T/2) \approx 1.97$) to $T = 10^{-8}$ ($\Gamma(T/2) \approx 3.05 \times 10^{29}$).

## Source correspondence

* `\label{eq:1a}`, `\label{eq:3a}`: `nsDiffEnergy`, `InClassE`,
  `InClassQ`, `kpA`, `kpB`, `kpC`, `kpMu`, `kpGamma`.
* `\label{eq:4}`, `\label{eq:5}`: `knopsPayne_bound_of_diff_ineq`,
  `hurricaneIvan_kpA`, `hurricaneIvan_kpB_and_kpC`, `hurricaneIvan_kpGamma_small`,
  `hurricaneIvan_kpGamma_large`.
-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace Real
open InnerProductSpace MeasureTheory Set Metric Filter Topology

namespace Papers.arxiv_2411_14617

/-! ### 1. Knops–Payne Energy, Stabilizing Classes, and Constants -/

section KnopsPayneDefs

/-- $L^2(\Omega)$ difference energy $F(t) = \int_\Omega \|u(t, x) - v(t, x)\|^2 \, dx$ on the
unit square. -/
@[expose] def nsDiffEnergy
    (u v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  ∫ x in (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))), ‖u t x - v t x‖ ^ 2

/-- Unfolding identity for `nsDiffEnergy`. -/
theorem nsDiffEnergy_def
    (u v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    nsDiffEnergy u v t =
      ∫ x in (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
        ‖u t x - v t x‖ ^ 2 := rfl

/-- Equivalent integral of `nsDiffEnergy` over the closed unit square `unitSquareBox`. -/
theorem nsDiffEnergy_eq_integral_unitSquareBox
    (u v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    nsDiffEnergy u v t = ∫ x in unitSquareBox, ‖u t x - v t x‖ ^ 2 := by
  rw [nsDiffEnergy_def, ← restrict_unitSquareBox_eq_unitSquareDomain]

/-- Nonnegativity of `nsDiffEnergy`. -/
theorem nsDiffEnergy_nonneg
    (u v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    0 ≤ nsDiffEnergy u v t :=
  setIntegral_nonneg unitSquareDomain.isOpen.measurableSet fun _ _ ↦ sq_nonneg _

/-- Stabilizing class $\mathcal{E}$: $\sup_{\Omega \times [0, T]} \|u(t, x)\|^2 \le E^2$. -/
@[expose] def InClassE (E T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ x ∈ unitSquareDomain, ‖u t x‖ ^ 2 ≤ E ^ 2

/-- Membership characterization for `InClassE`. -/
@[grind =]
theorem inClassE_iff {E T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} :
    InClassE E T u ↔
      ∀ t ∈ Icc 0 T, ∀ x ∈ unitSquareDomain, ‖u t x‖ ^ 2 ≤ E ^ 2 := Iff.rfl

/-- Stabilizing class $\mathcal{Q}$:
$\sup_{\Omega \times [0, T]} (\|v\|^2 + \omega^2 + \|v_t\|^2) \le Q^2$. -/
@[expose] def InClassQ (Q T : ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ x ∈ unitSquareDomain,
    ‖v t x‖ ^ 2 + vorticity (v t) x ^ 2 + ‖deriv (fun s ↦ v s x) t‖ ^ 2 ≤ Q ^ 2

/-- Membership characterization for `InClassQ`. -/
@[grind =]
theorem inClassQ_iff {Q T : ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} :
    InClassQ Q T v ↔
      ∀ t ∈ Icc 0 T, ∀ x ∈ unitSquareDomain,
        ‖v t x‖ ^ 2 + vorticity (v t) x ^ 2 + ‖deriv (fun s ↦ v s x) t‖ ^ 2 ≤ Q ^ 2 := Iff.rfl

/-- Component bound $\|v(t, x)\|^2 \le Q^2$ for solutions in `InClassQ`. -/
theorem InClassQ.norm_sq_le {Q T : ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hv : InClassQ Q T v) {t : ℝ} (ht : t ∈ Icc 0 T) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitSquareDomain) : ‖v t x‖ ^ 2 ≤ Q ^ 2 := by
  have h := hv t ht x hx
  linarith [sq_nonneg (vorticity (v t) x), sq_nonneg ‖deriv (fun s ↦ v s x) t‖]

/-- Knops–Payne constant $a = 2(E^2 + 1)/\nu$. -/
@[expose] def kpA (E ν : ℝ) : ℝ := 2 * (E ^ 2 + 1) / ν

/-- Unfolding identity for `kpA`. -/
theorem kpA_def (E ν : ℝ) : kpA E ν = 2 * (E ^ 2 + 1) / ν := rfl

/-- Positivity of `kpA` whenever $0 < \nu$. -/
theorem kpA_pos (E : ℝ) {ν : ℝ} (hν : 0 < ν) : 0 < kpA E ν := by
  rw [kpA_def]
  exact div_pos (by positivity) hν

/-- Knops–Payne constant $b = Q^2(1 + a/\nu)$. -/
@[expose] def kpB (Q a ν : ℝ) : ℝ := Q ^ 2 * (1 + a / ν)

/-- Unfolding identity for `kpB`. -/
theorem kpB_def (Q a ν : ℝ) : kpB Q a ν = Q ^ 2 * (1 + a / ν) := rfl

/-- Nonnegativity of `kpB` when $0 \le a$ and $0 < \nu$. -/
theorem kpB_nonneg (Q : ℝ) {a ν : ℝ} (ha : 0 ≤ a) (hν : 0 < ν) : 0 ≤ kpB Q a ν := by
  rw [kpB_def]
  have h : 0 ≤ 1 + a / ν := by positivity
  exact mul_nonneg (sq_nonneg Q) h

/-- Knops–Payne ratio $c = b / a$. -/
@[expose] def kpC (a b : ℝ) : ℝ := b / a

/-- Unfolding identity for `kpC`. -/
theorem kpC_def (a b : ℝ) : kpC a b = b / a := rfl

/-- Knops–Payne logarithmic-convexity exponent $\mu(t) = (e^{a t} - 1)/(e^{a T} - 1)$. -/
@[expose] def kpMu (a T t : ℝ) : ℝ := (Real.exp (a * t) - 1) / (Real.exp (a * T) - 1)

/-- Unfolding identity for `kpMu`. -/
theorem kpMu_def (a T t : ℝ) : kpMu a T t = (Real.exp (a * t) - 1) / (Real.exp (a * T) - 1) := rfl

/-- Endpoint value $\mu(0) = 0$. -/
@[simp]
theorem kpMu_zero (a T : ℝ) : kpMu a T 0 = 0 := by
  simp [kpMu_def]

/-- Endpoint value $\mu(T) = 1$ for $a \ne 0$ and $T \ne 0$. -/
@[simp]
theorem kpMu_one {a T : ℝ} (ha : a ≠ 0) (hT : T ≠ 0) : kpMu a T T = 1 := by
  rw [kpMu_def]
  have hne : Real.exp (a * T) - 1 ≠ 0 := by
    rcases lt_trichotomy (a * T) 0 with hlt | heq | hgt
    · linarith [Real.exp_lt_one_iff.mpr hlt]
    · exact absurd heq (mul_ne_zero ha hT)
    · linarith [Real.one_lt_exp_iff.mpr hgt]
  exact div_self hne

/-- Range bound $\mu(t) \in [0, 1]$ for $t \in [0, T]$ with $0 < a$ and $0 < T$. -/
theorem kpMu_mem_Icc {a T t : ℝ} (ha : 0 < a) (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    kpMu a T t ∈ Icc 0 1 := by
  rw [kpMu_def]
  have hden : 0 < Real.exp (a * T) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha hT))
  have hnum0 : 0 ≤ Real.exp (a * t) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg ha.le ht.1))
  have hnumT : Real.exp (a * t) - 1 ≤ Real.exp (a * T) - 1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 ha.le)) 1
  exact ⟨div_nonneg hnum0 hden.le, (div_le_one hden).mpr hnumT⟩

/-- Knops–Payne amplification factor $\Gamma(E, Q, \nu, t, T) = \exp(c(t - \mu(t)T))$. -/
@[expose] def kpGamma (E Q ν t T : ℝ) : ℝ :=
  Real.exp (kpC (kpA E ν) (kpB Q (kpA E ν) ν) * (t - kpMu (kpA E ν) T t * T))

/-- Unfolding identity for `kpGamma`. -/
theorem kpGamma_def (E Q ν t T : ℝ) :
    kpGamma E Q ν t T =
      Real.exp (kpC (kpA E ν) (kpB Q (kpA E ν) ν) * (t - kpMu (kpA E ν) T t * T)) := rfl

/-- Strict positivity of `kpGamma`. -/
theorem kpGamma_pos (E Q ν t T : ℝ) : 0 < kpGamma E Q ν t T :=
  Real.exp_pos _

/-- Initial endpoint value $\Gamma(E, Q, \nu, 0, T) = 1$. -/
@[simp]
theorem kpGamma_zero (E Q ν T : ℝ) : kpGamma E Q ν 0 T = 1 := by
  simp [kpGamma_def]

/-- Terminal endpoint value $\Gamma(E, Q, \nu, T, T) = 1$ for $\nu \ne 0$ and $T \ne 0$. -/
@[simp]
theorem kpGamma_T {E Q ν T : ℝ} (hν : ν ≠ 0) (hT : T ≠ 0) : kpGamma E Q ν T T = 1 := by
  have ha : kpA E ν ≠ 0 := by
    rw [kpA_def]
    exact div_ne_zero (by positivity) hν
  simp [kpGamma_def, kpMu_one ha hT]

end KnopsPayneDefs

/-! ### 2. ODE Log-Convexity Bound and Strictly Positive Witness -/

section ODELogConvexity

/-- **Knops–Payne ODE log-convexity bound.** Any continuous nonnegative function $F$ on $[0, T]$,
twice differentiable on $(0, T)$ and satisfying $F F'' - (F')^2 \ge a F F' - b F^2$ with
$0 < a$ and $0 < T$, satisfies the interpolated bound
$F(t) \le \exp(c(t - \mu(t)T)) F(0)^{1 - \mu(t)} F(T)^{\mu(t)}$ for all $t \in [0, T]$. -/
theorem knopsPayne_bound_of_diff_ineq {a b T : ℝ} (ha : 0 < a) (hT : 0 < T)
    {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Icc 0 T))
    (hF_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ F t)
    (hF_diff1 : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ F t)
    (hF_diff2 : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv F) t)
    (hineq : ∀ t ∈ Ioo 0 T,
      F t * deriv (deriv F) t - deriv F t ^ 2 ≥ a * F t * deriv F t - b * F t ^ 2)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    F t ≤ Real.exp (kpC a b * (t - kpMu a T t * T)) *
      F 0 ^ (1 - kpMu a T t) * F T ^ kpMu a T t := by
  let K : ℝ := Real.exp (a * T) - 1
  have hK_pos : 0 < K := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha hT))
  let τ : ℝ → ℝ := fun s ↦ Real.log (1 + K * s) / a
  have h_arg_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 + K * s := fun s hs ↦ by
    have : 0 ≤ K * s := mul_nonneg hK_pos.le hs.1
    linarith
  have hτ_mem_Icc : ∀ s ∈ Icc (0 : ℝ) 1, τ s ∈ Icc 0 T := fun s hs ↦ by
    have h1 : 1 ≤ 1 + K * s := by linarith [mul_nonneg hK_pos.le hs.1]
    have h2 : 1 + K * s ≤ Real.exp (a * T) := by
      have : K * s ≤ K * 1 := mul_le_mul_of_nonneg_left hs.2 hK_pos.le
      linarith
    have hlog2 : Real.log (1 + K * s) ≤ a * T :=
      (Real.log_le_log (h_arg_pos s hs) h2).trans_eq (Real.log_exp (a * T))
    exact ⟨div_nonneg (Real.log_nonneg h1) ha.le, (div_le_iff₀ ha).mpr (by linarith)⟩
  have hτ_mem_Ioo : ∀ s ∈ Ioo (0 : ℝ) 1, τ s ∈ Ioo 0 T := fun s hs ↦ by
    have h1 : 1 < 1 + K * s := by linarith [mul_pos hK_pos hs.1]
    have h2 : 1 + K * s < Real.exp (a * T) := by
      have : K * s < K * 1 := mul_lt_mul_of_pos_left hs.2 hK_pos
      linarith
    have hlog2 : Real.log (1 + K * s) < a * T :=
      (Real.log_lt_log (h_arg_pos s (Ioo_subset_Icc_self hs)) h2).trans_eq (Real.log_exp (a * T))
    exact ⟨div_pos (Real.log_pos h1) ha, (div_lt_iff₀ ha).mpr (by linarith)⟩
  have hτ_zero : τ 0 = 0 := by simp [τ]
  have hτ_one : τ 1 = T := by
    simp only [τ, mul_one, K, add_sub_cancel, Real.log_exp]
    exact mul_div_cancel_left₀ T ha.ne'
  have hτ_mu : τ (kpMu a T t) = t := by
    have hexp_t : 1 + K * kpMu a T t = Real.exp (a * t) := by
      rw [kpMu_def]
      dsimp only [K]
      rw [mul_div_cancel₀ _ hK_pos.ne']
      ring
    simp only [τ, hexp_t, Real.log_exp]
    exact mul_div_cancel_left₀ t ha.ne'
  let c : ℝ := kpC a b
  let H : ℝ → ℝ := fun s ↦ F (τ s) * Real.exp (-c * τ s)
  have hτ_cont : ContinuousOn τ (Icc 0 1) := by
    refine ContinuousOn.div_const (ContinuousOn.log ?_ fun s hs ↦ (h_arg_pos s hs).ne') a
    exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have hH_cont : ContinuousOn H (Icc 0 1) :=
    (hF_cont.comp hτ_cont hτ_mem_Icc).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hτ_cont))
  have hH_nonneg : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ H s := fun s hs ↦
    mul_nonneg (hF_nonneg (τ s) (hτ_mem_Icc s hs)) (Real.exp_pos _).le
  have hconv : ∀ α β, Ioo α β ⊆ Ioo 0 1 → (∀ s ∈ Ioo α β, 0 < H s) →
      ConvexOn ℝ (Ioo α β) (fun s ↦ Real.log (H s) + (0 / 2) * s ^ 2) := by
    intro α β hsub hpos
    simp only [zero_div, zero_mul, add_zero]
    let Φ : ℝ → ℝ := fun s ↦ Real.log (H s)
    let τ' : ℝ → ℝ := fun s ↦ K / (a * (1 + K * s))
    let τ'' : ℝ → ℝ := fun s ↦ -a * τ' s ^ 2
    let Φ' : ℝ → ℝ := fun s ↦ (deriv F (τ s) / F (τ s) - c) * τ' s
    let Φ'' : ℝ → ℝ := fun s ↦
      ((F (τ s) * deriv (deriv F) (τ s) - deriv F (τ s) ^ 2) / F (τ s) ^ 2 +
        (deriv F (τ s) / F (τ s) - c) * (-a)) * τ' s ^ 2
    have hF_pos : ∀ s ∈ Ioo α β, 0 < F (τ s) := fun s hs ↦
      (mul_pos_iff_of_pos_right (Real.exp_pos _)).mp (hpos s hs)
    have hτ_d : ∀ s ∈ Ioo α β, HasDerivAt τ (τ' s) s := fun s hs ↦ by
      have harg : 1 + K * s ≠ 0 := (h_arg_pos s (Ioo_subset_Icc_self (hsub hs))).ne'
      have hd_arg : HasDerivAt (fun u ↦ 1 + K * u) K s := by
        simpa using ((hasDerivAt_id s).const_mul K).const_add 1
      refine ((Real.hasDerivAt_log harg).comp s hd_arg |>.div_const a).congr_deriv ?_
      dsimp only [τ']
      field_simp [ha.ne', harg]
    have hτ'_d : ∀ s ∈ Ioo α β, HasDerivAt τ' (τ'' s) s := fun s hs ↦ by
      have harg : 1 + K * s ≠ 0 := (h_arg_pos s (Ioo_subset_Icc_self (hsub hs))).ne'
      have hden : a * (1 + K * s) ≠ 0 := mul_ne_zero ha.ne' harg
      have hd_den : HasDerivAt (fun u ↦ a * (1 + K * u)) (a * K) s := by
        simpa using (((hasDerivAt_id s).const_mul K).const_add 1).const_mul a
      refine ((hasDerivAt_const s K).div hd_den hden).congr_deriv ?_
      dsimp only [τ', τ'']
      field_simp [ha.ne', harg]
      ring
    have hΦ_eq : Set.EqOn Φ (fun s ↦ Real.log (F (τ s)) - c * τ s) (Ioo α β) := fun s hs ↦ by
      dsimp only [Φ, H]
      rw [Real.log_mul (hF_pos s hs).ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    have hΦ_cont : ContinuousOn Φ (Ioo α β) :=
      ContinuousOn.log (hH_cont.mono (hsub.trans Ioo_subset_Icc_self)) fun s hs ↦ (hpos s hs).ne'
    have hΦ_d : ∀ s ∈ interior (Ioo α β),
        HasDerivWithinAt Φ (Φ' s) (interior (Ioo α β)) s := fun s hs ↦ by
      rw [interior_Ioo] at hs ⊢
      have hF_d : HasDerivAt (fun u ↦ F (τ u)) (deriv F (τ s) * τ' s) s :=
        (hF_diff1 (τ s) (hτ_mem_Ioo s (hsub hs))).hasDerivAt.comp s (hτ_d s hs)
      have hlin_d : HasDerivAt (fun u ↦ Real.log (F (τ u)) - c * τ u) (Φ' s) s := by
        refine ((hF_d.log (hF_pos s hs).ne').sub ((hτ_d s hs).const_mul c)).congr_deriv ?_
        dsimp only [Φ']
        ring
      have hev : (fun u ↦ Real.log (F (τ u)) - c * τ u) =ᶠ[𝓝 s] Φ :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu ↦ (hΦ_eq hu).symm
      exact (hlin_d.congr_of_eventuallyEq hev.symm).hasDerivWithinAt (s := Ioo α β)
    have hΦ'_d : ∀ s ∈ interior (Ioo α β),
        HasDerivWithinAt Φ' (Φ'' s) (interior (Ioo α β)) s := fun s hs ↦ by
      rw [interior_Ioo] at hs ⊢
      have hτ_oo : τ s ∈ Ioo 0 T := hτ_mem_Ioo s (hsub hs)
      have hF_d : HasDerivAt (fun u ↦ F (τ u)) (deriv F (τ s) * τ' s) s :=
        (hF_diff1 (τ s) hτ_oo).hasDerivAt.comp s (hτ_d s hs)
      have hF'_d : HasDerivAt (fun u ↦ deriv F (τ u)) (deriv (deriv F) (τ s) * τ' s) s :=
        (hF_diff2 (τ s) hτ_oo).hasDerivAt.comp s (hτ_d s hs)
      have hdiv_d := (hF'_d.div hF_d (hF_pos s hs).ne').sub_const c
      have hmul_d : HasDerivAt (fun u ↦ (deriv F (τ u) / F (τ u) - c) * τ' u) (Φ'' s) s := by
        refine (hdiv_d.mul (hτ'_d s hs)).congr_deriv ?_
        simp only [Pi.div_apply]
        dsimp only [Φ'', τ'']
        have hFne : F (τ s) ≠ 0 := (hF_pos s hs).ne'
        field_simp [hFne]
      exact hmul_d.hasDerivWithinAt (s := Ioo α β)
    have hΦ''_nn : ∀ s ∈ interior (Ioo α β), 0 ≤ Φ'' s := fun s hs ↦ by
      rw [interior_Ioo] at hs
      have hFpos : 0 < F (τ s) := hF_pos s hs
      have hin := hineq (τ s) (hτ_mem_Ioo s (hsub hs))
      refine mul_nonneg ?_ (sq_nonneg _)
      have hrewrite :
          (F (τ s) * deriv (deriv F) (τ s) - deriv F (τ s) ^ 2) / F (τ s) ^ 2 +
            (deriv F (τ s) / F (τ s) - c) * (-a) =
          (F (τ s) * deriv (deriv F) (τ s) - deriv F (τ s) ^ 2 -
            (a * F (τ s) * deriv F (τ s) - b * F (τ s) ^ 2)) / F (τ s) ^ 2 := by
        dsimp only [c]
        rw [kpC_def]
        field_simp [ha.ne', hFpos.ne']
        ring
      rw [hrewrite]
      exact div_nonneg (sub_nonneg.mpr hin) (sq_nonneg _)
    exact convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioo α β) hΦ_cont hΦ_d hΦ'_d hΦ''_nn
  have hθ : kpMu a T t ∈ Icc (0 : ℝ) 1 := kpMu_mem_Icc ha hT ht
  have h3 := TauCeti.PDE.le_exp_mul_rpow_of_convexOn_log_add_sq_Ioo (μ := 0)
    zero_le_one hH_cont hH_nonneg hconv hθ
  simp only [zero_div, zero_mul, Real.exp_zero, one_mul, sub_zero, mul_one, mul_zero,
    zero_add] at h3
  have hH_mu : H (kpMu a T t) = F t * Real.exp (-c * t) := by dsimp only [H]; rw [hτ_mu]
  have hH_0 : H 0 = F 0 := by dsimp only [H]; rw [hτ_zero, mul_zero, Real.exp_zero, mul_one]
  have hH_1 : H 1 = F T * Real.exp (-c * T) := by dsimp only [H]; rw [hτ_one]
  rw [hH_mu, hH_0, hH_1, Real.mul_rpow (hF_nonneg T (right_mem_Icc.mpr hT.le))
    (Real.exp_pos _).le, ← Real.exp_mul] at h3
  have hexp_cancel : F t = F t * Real.exp (-c * t) * Real.exp (c * t) := by
    rw [mul_assoc, ← Real.exp_add, show -c * t + c * t = 0 by ring, Real.exp_zero, mul_one]
  have hexp_comb : Real.exp (-c * T * kpMu a T t) * Real.exp (c * t) =
      Real.exp (c * (t - kpMu a T t * T)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc F t = F t * Real.exp (-c * t) * Real.exp (c * t) := hexp_cancel
    _ ≤ (F 0 ^ (1 - kpMu a T t) * (F T ^ kpMu a T t * Real.exp (-c * T * kpMu a T t))) *
          Real.exp (c * t) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = Real.exp (c * (t - kpMu a T t * T)) * F 0 ^ (1 - kpMu a T t) * F T ^ kpMu a T t := by
        linear_combination (F 0 ^ (1 - kpMu a T t) * F T ^ kpMu a T t) * hexp_comb

/-- Nontrivial strictly positive witness for `knopsPayne_bound_of_diff_ineq`: $F(t) = e^{-t}$
with $a = 1$, $b = 1$, $T = 1$ satisfies all ODE hypotheses strictly and attains the
interpolated bound. -/
theorem knopsPayne_bound_of_diff_ineq_witness :
    let F : ℝ → ℝ := fun t ↦ Real.exp (-t)
    (∀ t ∈ Icc (0 : ℝ) 1, 0 < F t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        F t * deriv (deriv F) t - deriv F t ^ 2 ≥ 1 * F t * deriv F t - 1 * F t ^ 2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        F t ≤ Real.exp (kpC 1 1 * (t - kpMu 1 1 t * 1)) *
          F 0 ^ (1 - kpMu 1 1 t) * F 1 ^ kpMu 1 1 t) := by
  intro F
  have hF_hd : ∀ t : ℝ, HasDerivAt F (-Real.exp (-t)) t := fun t ↦ by
    have hd := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hF_deriv1 : ∀ t : ℝ, deriv F t = -Real.exp (-t) := fun t ↦ (hF_hd t).deriv
  have hF_deriv2 : ∀ t : ℝ, deriv (deriv F) t = Real.exp (-t) := fun t ↦ by
    rw [show deriv F = fun s ↦ -Real.exp (-s) from funext hF_deriv1]
    have hd := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).neg
    exact ((hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by ring)).deriv
  have hineq : ∀ t ∈ Ioo (0 : ℝ) 1,
      F t * deriv (deriv F) t - deriv F t ^ 2 ≥ 1 * F t * deriv F t - 1 * F t ^ 2 := by
    intro t _
    rw [hF_deriv1 t, hF_deriv2 t]
    dsimp only [F]
    nlinarith [sq_nonneg (Real.exp (-t))]
  refine ⟨fun t _ ↦ Real.exp_pos (-t), hineq, fun t ht ↦ ?_⟩
  refine knopsPayne_bound_of_diff_ineq zero_lt_one zero_lt_one
    (Real.continuous_exp.comp continuous_neg).continuousOn
    (fun s _ ↦ (Real.exp_pos (-s)).le)
    (fun s _ ↦ (hF_hd s).differentiableAt)
    (fun s _ ↦ ?_)
    hineq ht
  change DifferentiableAt ℝ (deriv F) s
  rw [show deriv F = fun r ↦ -Real.exp (-r) from funext hF_deriv1]
  exact ((Real.differentiableAt_exp).comp s (differentiableAt_id.neg)).neg

end ODELogConvexity

/-! ### 3. Hurricane Ivan Numerical Uncertainty Thresholds -/

section HurricaneIvan

/-- Exact value of `kpA` at the Hurricane Ivan parameters $E^2 = 12400$ and $\nu = 0.01$:
$a = 2480200 \approx 2.48 \times 10^6$. -/
theorem hurricaneIvan_kpA : kpA (Real.sqrt 12400) 0.01 = 2480200 := by
  rw [kpA_def, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Exact value of `kpB` and tight enclosure for `kpC` at the Hurricane Ivan parameters
$E^2 = 12400$, $Q^2 = 2.19 \times 10^{10}$, $\nu = 0.01$. -/
theorem hurricaneIvan_kpB_and_kpC :
    let E := Real.sqrt 12400
    let Q := Real.sqrt 2.19e10
    kpB Q (kpA E 0.01) 0.01 = 5431638021900000000 ∧
      (2.19e12 : ℝ) < kpC (kpA E 0.01) (kpB Q (kpA E 0.01) 0.01) ∧
      kpC (kpA E 0.01) (kpB Q (kpA E 0.01) 0.01) < 2.19001e12 := by
  intro E Q
  have ha : kpA E 0.01 = 2480200 := hurricaneIvan_kpA
  have hb : kpB Q (kpA E 0.01) 0.01 = 5431638021900000000 := by
    rw [kpB_def, ha, show Q ^ 2 = 2.19e10 from Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨hb, ?_, ?_⟩
  · rw [kpC_def, hb, ha]; norm_num
  · rw [kpC_def, hb, ha]; norm_num

private lemma half_sub_div_sq {T y : ℝ} (hm : y - 1 ≠ 0) (hp : y + 1 ≠ 0) :
    T / 2 - (y - 1) / ((y - 1) * (y + 1)) * T = (T / 2) * ((y - 1) / (y + 1)) := by
  field_simp [hm, hp]
  ring

private lemma kpMu_half_sub {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    T / 2 - kpMu a T (T / 2) * T =
      (T / 2) * ((Real.exp (a * T / 2) - 1) / (Real.exp (a * T / 2) + 1)) := by
  have hu : 0 < Real.exp (a * T / 2) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hp : 0 < Real.exp (a * T / 2) + 1 := by positivity
  have hexp : Real.exp (a * T) - 1 =
      (Real.exp (a * T / 2) - 1) * (Real.exp (a * T / 2) + 1) := by
    have hsq : Real.exp (a * T) = Real.exp (a * T / 2) * Real.exp (a * T / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [hsq]; ring
  rw [kpMu_def, mul_div_assoc' a T 2, hexp]
  exact half_sub_div_sq hu.ne' hp.ne'

private lemma exp_le_inv_one_sub {u : ℝ} (hu : u < 1) : Real.exp u ≤ 1 / (1 - u) := by
  have h1m : 0 < 1 - u := sub_pos.mpr hu
  have hge : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  rw [le_div_iff₀ h1m, Real.exp_neg] at *
  have h := mul_le_mul_of_nonneg_left hge (Real.exp_pos u).le
  rw [mul_inv_cancel₀ (Real.exp_pos u).ne'] at h
  linarith

private lemma kpMu_half {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    kpMu a T (T / 2) = 1 / (Real.exp (a * T / 2) + 1) := by
  have hu : 0 < Real.exp (a * T / 2) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hexp : Real.exp (a * T) - 1 =
      (Real.exp (a * T / 2) - 1) * (Real.exp (a * T / 2) + 1) := by
    have hsq : Real.exp (a * T) = Real.exp (a * T / 2) * Real.exp (a * T / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [hsq]; ring
  rw [kpMu_def, mul_div_assoc' a T 2, hexp, div_mul_eq_div_div, div_self hu.ne']

private lemma sub_one_div_add_one_mono {x y : ℝ} (hx : 0 < x + 1) (hy : 0 < y + 1) (hxy : x ≤ y) :
    (x - 1) / (x + 1) ≤ (y - 1) / (y + 1) := by
  rw [div_le_div_iff₀ hx hy]
  have hdiff : (y - 1) * (x + 1) - (x - 1) * (y + 1) = 2 * (y - x) := by ring
  linarith

private lemma one_add_div_pow_le_exp {u : ℝ} (hu : 0 ≤ u) (n : ℕ) (hn : n ≠ 0) :
    (1 + u / n) ^ n ≤ Real.exp u := by
  have h1 : 0 ≤ 1 + u / n := by positivity
  have h2 : 1 + u / n ≤ Real.exp (u / n) := by linarith [Real.add_one_le_exp (u / n)]
  have h3 : (1 + u / n) ^ n ≤ Real.exp (u / n) ^ n := pow_le_pow_left₀ h1 h2 n
  rw [← Real.exp_nat_mul] at h3
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rwa [mul_div_cancel₀ u hn'] at h3

private lemma exp_le_inv_one_sub_div_pow {u : ℝ} (n : ℕ) (hn : n ≠ 0) (hu : u / n < 1) :
    Real.exp u ≤ (1 / (1 - u / n)) ^ n := by
  have h2 : Real.exp (u / n) ≤ 1 / (1 - u / n) := exp_le_inv_one_sub hu
  have h3 : Real.exp (u / n) ^ n ≤ (1 / (1 - u / n)) ^ n :=
    pow_le_pow_left₀ (Real.exp_pos _).le h2 n
  rw [← Real.exp_nat_mul] at h3
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rwa [mul_div_cancel₀ u hn'] at h3

/-- Hurricane Ivan small-horizon bracket: at $T = 10^{-9}$ and $t = T/2$, the weight satisfies
$0.4996 < \mu(T/2) < 0.4997$ and the amplification factor satisfies
$1.96 < \Gamma(E, Q, \nu, T/2, T) < 1.98$. -/
theorem hurricaneIvan_kpGamma_small :
    let E := Real.sqrt 12400
    let Q := Real.sqrt 2.19e10
    let T : ℝ := 1e-9
    0.4996 < kpMu (kpA E 0.01) T (T / 2) ∧
      kpMu (kpA E 0.01) T (T / 2) < 0.4997 ∧
      1.96 < kpGamma E Q 0.01 (T / 2) T ∧
      kpGamma E Q 0.01 (T / 2) T < 1.98 := by
  intro E Q T
  have ha : kpA E 0.01 = 2480200 := hurricaneIvan_kpA
  have hc_gt := hurricaneIvan_kpB_and_kpC.2.1
  have hc_lt := hurricaneIvan_kpB_and_kpC.2.2
  have hc_pos : 0 < kpC (kpA E 0.01) (kpB Q (kpA E 0.01) 0.01) :=
    lt_trans (by norm_num) hc_gt
  let u : ℝ := kpA E 0.01 * T / 2
  have hmu_eq : kpMu (kpA E 0.01) T (T / 2) = 1 / (Real.exp u + 1) :=
    kpMu_half (a := kpA E 0.01) (T := T) (kpA_pos E (by norm_num)) (by norm_num)
  have hsub : T / 2 - kpMu (kpA E 0.01) T (T / 2) * T =
      (T / 2) * ((Real.exp u - 1) / (Real.exp u + 1)) :=
    kpMu_half_sub (a := kpA E 0.01) (T := T) (kpA_pos E (by norm_num)) (by norm_num)
  have hu_eq : u = 0.0012401 := by dsimp only [u]; rw [ha]; norm_num [T]
  have hu_lt1 : u < 1 := by rw [hu_eq]; norm_num
  have hexp_ge : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hexp_le : Real.exp u ≤ 1 / (1 - u) := exp_le_inv_one_sub hu_lt1
  have hden_pos : 0 < Real.exp u + 1 := by positivity
  have hmu_gt : 0.4996 < kpMu (kpA E 0.01) T (T / 2) := by
    rw [hmu_eq, lt_div_iff₀ hden_pos]
    have hub : Real.exp u ≤ 1.00125 := hexp_le.trans (by rw [hu_eq]; norm_num)
    linarith
  have hmu_lt : kpMu (kpA E 0.01) T (T / 2) < 0.4997 := by
    rw [hmu_eq, div_lt_iff₀ hden_pos]
    have hlb : 1.00124 ≤ Real.exp u := le_trans (by rw [hu_eq]; norm_num) hexp_ge
    linarith
  have hfrac_ge : (0.0006196 : ℝ) ≤ (Real.exp u - 1) / (Real.exp u + 1) := by
    have hlb : (1.0012401 : ℝ) ≤ Real.exp u := le_trans (by rw [hu_eq]; norm_num) hexp_ge
    have hm := sub_one_div_add_one_mono (by norm_num) hden_pos hlb
    exact le_trans (by norm_num) hm
  have hfrac_le : (Real.exp u - 1) / (Real.exp u + 1) ≤ (0.000621 : ℝ) := by
    have hub : Real.exp u ≤ (1.001242 : ℝ) := hexp_le.trans (by rw [hu_eq]; norm_num)
    have hm := sub_one_div_add_one_mono hden_pos (by norm_num) hub
    exact hm.trans (by norm_num)
  have harg_gt : (0.6784 : ℝ) < kpC (kpA E 0.01) (kpB Q (kpA E 0.01) 0.01) *
      (T / 2 - kpMu (kpA E 0.01) T (T / 2) * T) := by
    rw [hsub]
    calc (0.6784 : ℝ) < 2.19e12 * ((T / 2) * 0.0006196) := by norm_num [T]
      _ < kpC (kpA E 0.01) (kpB Q (kpA E 0.01) 0.01) * ((T / 2) * 0.0006196) := by gcongr
      _ ≤ kpC (kpA E 0.01) (kpB Q (kpA E 0.01) 0.01) *
            ((T / 2) * ((Real.exp u - 1) / (Real.exp u + 1))) := by gcongr
  have harg_lt : kpC (kpA E 0.01) (kpB Q (kpA E 0.01) 0.01) *
      (T / 2 - kpMu (kpA E 0.01) T (T / 2) * T) < (0.68 : ℝ) := by
    rw [hsub]
    calc kpC (kpA E 0.01) (kpB Q (kpA E 0.01) 0.01) *
          ((T / 2) * ((Real.exp u - 1) / (Real.exp u + 1)))
        ≤ kpC (kpA E 0.01) (kpB Q (kpA E 0.01) 0.01) * ((T / 2) * 0.000621) := by gcongr
      _ < 2.19001e12 * ((T / 2) * 0.000621) := by gcongr
      _ < 0.68 := by norm_num [T]
  have hlo : (1.96 : ℝ) < Real.exp 0.6784 := by
    have h1 : (0.6784 : ℝ) - Real.log 2 + 1 ≤ Real.exp (0.6784 - Real.log 2) :=
      Real.add_one_le_exp (0.6784 - Real.log 2)
    have h2 : (0.98 : ℝ) < Real.exp (0.6784 - Real.log 2) := by linarith [Real.log_two_lt_d9]
    have h3 : Real.exp (0.6784 : ℝ) = 2 * Real.exp (0.6784 - Real.log 2) := by
      rw [Real.exp_sub, Real.exp_log two_pos]
      ring
    linarith
  have hhi : Real.exp (0.68 : ℝ) < 1.98 := by
    have h1 : Real.log 2 - 0.68 + 1 ≤ Real.exp (Real.log 2 - 0.68) :=
      Real.add_one_le_exp (Real.log 2 - 0.68)
    have h2 : (1.013 : ℝ) < Real.exp (Real.log 2 - 0.68) := by linarith [Real.log_two_gt_d9]
    have h3 : Real.exp (0.68 : ℝ) * Real.exp (Real.log 2 - 0.68) = 2 := by
      rw [← Real.exp_add, show (0.68 : ℝ) + (Real.log 2 - 0.68) = Real.log 2 by ring,
        Real.exp_log two_pos]
    have hmul : Real.exp (0.68 : ℝ) * 1.013 < Real.exp (0.68 : ℝ) * Real.exp (Real.log 2 - 0.68) :=
      mul_lt_mul_of_pos_left h2 (Real.exp_pos _)
    linarith
  refine ⟨hmu_gt, hmu_lt, ?_, ?_⟩
  · rw [kpGamma_def]
    exact hlo.trans (Real.exp_lt_exp.mpr harg_gt)
  · rw [kpGamma_def]
    exact (Real.exp_lt_exp.mpr harg_lt).trans hhi

/-- Hurricane Ivan large-horizon bracket: at $T = 10^{-8}$ and $t = T/2$, the weight satisfies
$0.4968 < \mu(T/2) < 0.4970$ and the amplification factor satisfies
$2.9 \times 10^{29} < \Gamma(E, Q, \nu, T/2, T) < 3.2 \times 10^{29}$. -/
theorem hurricaneIvan_kpGamma_large :
    let E := Real.sqrt 12400
    let Q := Real.sqrt 2.19e10
    let T : ℝ := 1e-8
    0.4968 < kpMu (kpA E 0.01) T (T / 2) ∧
      kpMu (kpA E 0.01) T (T / 2) < 0.4970 ∧
      (2.9e29 : ℝ) < kpGamma E Q 0.01 (T / 2) T ∧
      kpGamma E Q 0.01 (T / 2) T < (3.2e29 : ℝ) := by
  intro E Q T
  have ha : kpA E 0.01 = 2480200 := hurricaneIvan_kpA
  have hc_gt := hurricaneIvan_kpB_and_kpC.2.1
  have hc_lt := hurricaneIvan_kpB_and_kpC.2.2
  have hc_pos : 0 < kpC (kpA E 0.01) (kpB Q (kpA E 0.01) 0.01) :=
    lt_trans (by norm_num) hc_gt
  let u : ℝ := kpA E 0.01 * T / 2
  have hmu_eq : kpMu (kpA E 0.01) T (T / 2) = 1 / (Real.exp u + 1) :=
    kpMu_half (a := kpA E 0.01) (T := T) (kpA_pos E (by norm_num)) (by norm_num)
  have hsub : T / 2 - kpMu (kpA E 0.01) T (T / 2) * T =
      (T / 2) * ((Real.exp u - 1) / (Real.exp u + 1)) :=
    kpMu_half_sub (a := kpA E 0.01) (T := T) (kpA_pos E (by norm_num)) (by norm_num)
  have hu_eq : u = 0.012401 := by dsimp only [u]; rw [ha]; norm_num [T]
  have hu_nn : 0 ≤ u := by rw [hu_eq]; norm_num
  have hu16_lt1 : u / (16 : ℕ) < 1 := by rw [hu_eq]; norm_num
  have hexp_ge16 : (1 + u / (16 : ℕ)) ^ 16 ≤ Real.exp u :=
    one_add_div_pow_le_exp hu_nn 16 (by norm_num)
  have hexp_le16 : Real.exp u ≤ (1 / (1 - u / (16 : ℕ))) ^ 16 :=
    exp_le_inv_one_sub_div_pow 16 (by norm_num) hu16_lt1
  have hlb_exp : (1.012473 : ℝ) ≤ Real.exp u :=
    le_trans (by rw [hu_eq]; norm_num) hexp_ge16
  have hub_exp : Real.exp u ≤ (1.012484 : ℝ) :=
    hexp_le16.trans (by rw [hu_eq]; norm_num)
  have hden_pos : 0 < Real.exp u + 1 := by positivity
  have hmu_gt : 0.4968 < kpMu (kpA E 0.01) T (T / 2) := by
    rw [hmu_eq, lt_div_iff₀ hden_pos]
    linarith
  have hmu_lt : kpMu (kpA E 0.01) T (T / 2) < 0.4970 := by
    rw [hmu_eq, div_lt_iff₀ hden_pos]
    linarith
  have hfrac_ge : (0.0061978 : ℝ) ≤ (Real.exp u - 1) / (Real.exp u + 1) := by
    have hm := sub_one_div_add_one_mono (by norm_num) hden_pos hlb_exp
    exact le_trans (by norm_num) hm
  have hfrac_le : (Real.exp u - 1) / (Real.exp u + 1) ≤ (0.0062035 : ℝ) := by
    have hm := sub_one_div_add_one_mono hden_pos (by norm_num) hub_exp
    exact hm.trans (by norm_num)
  have harg_gt : (67.86 : ℝ) < kpC (kpA E 0.01) (kpB Q (kpA E 0.01) 0.01) *
      (T / 2 - kpMu (kpA E 0.01) T (T / 2) * T) := by
    rw [hsub]
    calc (67.86 : ℝ) < 2.19e12 * ((T / 2) * 0.0061978) := by norm_num [T]
      _ < kpC (kpA E 0.01) (kpB Q (kpA E 0.01) 0.01) * ((T / 2) * 0.0061978) := by gcongr
      _ ≤ kpC (kpA E 0.01) (kpB Q (kpA E 0.01) 0.01) *
            ((T / 2) * ((Real.exp u - 1) / (Real.exp u + 1))) := by gcongr
  have harg_lt : kpC (kpA E 0.01) (kpB Q (kpA E 0.01) 0.01) *
      (T / 2 - kpMu (kpA E 0.01) T (T / 2) * T) < (67.93 : ℝ) := by
    rw [hsub]
    calc kpC (kpA E 0.01) (kpB Q (kpA E 0.01) 0.01) *
          ((T / 2) * ((Real.exp u - 1) / (Real.exp u + 1)))
        ≤ kpC (kpA E 0.01) (kpB Q (kpA E 0.01) 0.01) * ((T / 2) * 0.0062035) := by gcongr
      _ < 2.19001e12 * ((T / 2) * 0.0062035) := by gcongr
      _ < 67.93 := by norm_num [T]
  have hlo : (2.9e29 : ℝ) < Real.exp 67.86 := by
    have he1 : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h68 : (2.71828 : ℝ) ^ 68 < Real.exp (68 : ℝ) := by
      have hpow : (2.71828 : ℝ) ^ 68 < Real.exp ((68 : ℕ) * (1 : ℝ)) := by
        rw [Real.exp_nat_mul]
        exact pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      rw [Nat.cast_ofNat, mul_one] at hpow
      exact hpow
    have hneg : (0.86 : ℝ) ≤ Real.exp (-0.14 : ℝ) := by
      linarith [Real.add_one_le_exp (-0.14 : ℝ)]
    have hsplit : Real.exp (67.86 : ℝ) = Real.exp (68 : ℝ) * Real.exp (-0.14 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    rw [hsplit]
    calc (2.9e29 : ℝ) < (2.71828 : ℝ) ^ 68 * 0.86 := by norm_num
      _ < Real.exp (68 : ℝ) * 0.86 := by gcongr
      _ ≤ Real.exp (68 : ℝ) * Real.exp (-0.14 : ℝ) := by gcongr
  have hhi : Real.exp (67.93 : ℝ) < (3.2e29 : ℝ) := by
    have he1 : Real.exp 1 < (2.71829 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h68 : Real.exp (68 : ℝ) < (2.71829 : ℝ) ^ 68 := by
      have hpow : Real.exp ((68 : ℕ) * (1 : ℝ)) < (2.71829 : ℝ) ^ 68 := by
        rw [Real.exp_nat_mul]
        exact pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      rw [Nat.cast_ofNat, mul_one] at hpow
      exact hpow
    have hpos : (1.07 : ℝ) ≤ Real.exp (0.07 : ℝ) := by
      linarith [Real.add_one_le_exp (0.07 : ℝ)]
    have hsplit : Real.exp (67.93 : ℝ) * Real.exp (0.07 : ℝ) = Real.exp (68 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    have hmul : Real.exp (67.93 : ℝ) * 1.07 ≤ Real.exp (67.93 : ℝ) * Real.exp (0.07 : ℝ) :=
      mul_le_mul_of_nonneg_left hpos (Real.exp_pos _).le
    have hnum : (2.71829 : ℝ) ^ 68 < (3.2e29 : ℝ) * 1.07 := by norm_num
    linarith
  refine ⟨hmu_gt, hmu_lt, ?_, ?_⟩
  · rw [kpGamma_def]
    exact hlo.trans (Real.exp_lt_exp.mpr harg_gt)
  · rw [kpGamma_def]
    exact (Real.exp_lt_exp.mpr harg_lt).trans hhi

end HurricaneIvan

end Papers.arxiv_2411_14617

end
