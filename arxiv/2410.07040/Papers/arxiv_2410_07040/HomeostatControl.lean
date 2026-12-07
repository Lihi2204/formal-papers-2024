module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cédric Join, Emmanuel Delaleau, Michel
   Fliess, "The Euler-Lagrange equation and optimal control: Preliminary results",
   arXiv:2410.07040, https://arxiv.org/abs/2410.07040. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07040.ModuleSetting
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Closing the Loop: Homeostat Reduction and iP/iPD Algebraic Control

Formalization of Section 4 (lines 328–387) of Join, Delaleau, and Fliess,
*The Euler-Lagrange equation and optimal control: Preliminary results* (`arXiv:2410.07040`):

1. **Variational isomorphism (Section 4.1, line 330)**: $\mathbb{R}[\frac{d}{dt}]$-module
   isomorphism $\Delta : \Lambda \simeq_{\mathbb{R}[X]} \Lambda_\Delta$, commutation with
   differential operators $(X^k \cdot \Delta w = \Delta(X^k \cdot w))$ and trajectory derivatives,
   and preservation of controllability, flat outputs, and observability.
2. **SISO variational equation and homeostat reduction (Section 4.1, Eqs. 9–10)**: equivalence
   (`homeostat_reduction_iff`) between the SISO variational equation Eq. (9) and
   the homeostat form Eq. (10) $\frac{d^\nu}{dt^\nu} \Delta y = \mathfrak{F} +
   \mathfrak{a} \Delta u$ for $\nu \ge 1$ with $a_\nu \neq 0$, plus non-vanishing of the
   homeostat gain $\mathfrak{a} = b_0 / a_\nu$ from the minimum-phase property ($b_0 \neq 0$).
3. **Case $\nu = 1$ with iP controller and algebraic estimator (Section 4.2, Eq. 11)**:
   intelligent proportional controller `ipControl`, closed-loop error dynamics
   `ip_closed_loop_deriv`, exact exponential error decay `ip_exact_exponential_decay` when
   $\mathfrak{F}_{\mathrm{est}} = \mathfrak{F}$, and integral algebraic estimator `ipEstimator`
   with time-varying gain $\alpha(t - \tau + \sigma)$ and exact midpoint/constant recovery
   (`ipEstimator_exact_of_affine_F`, `ipEstimator_exact_of_const_F`) via integration by parts.
4. **Case $\nu = 2$ with iPD controller and 5th-order algebraic estimator (Section 4.2, Eq. 12)**:
   intelligent proportional-derivative controller `ipdControl`, second-order closed-loop error
   dynamics `ipd_closed_loop_second_deriv`, critically damped decay `ipd_critically_damped_decay`,
   and 5th-order integral algebraic estimator `ipdEstimator` with time-varying gain
   $\alpha(t - \tau + \sigma)$ and exact recovery (`ipdEstimator_exact_of_affine_F`,
   `ipdEstimator_exact_of_const_F`) via repeated integration by parts.

## Main declarations

- `Papers.arxiv_2410_07040.variational_smul_poly`,
  `Papers.arxiv_2410_07040.variational_smul_X_pow`
- `Papers.arxiv_2410_07040.evalDiffOp_X_pow`,
  `Papers.arxiv_2410_07040.variational_iteratedDeriv_sub`
- `Papers.arxiv_2410_07040.homeostatGain`, `Papers.arxiv_2410_07040.homeostatResidual`
- `Papers.arxiv_2410_07040.homeostat_reduction_iff`,
  `Papers.arxiv_2410_07040.homeostatGain_ne_zero_of_isMinimumPhasePoly`
- `Papers.arxiv_2410_07040.ipControl`, `Papers.arxiv_2410_07040.ip_closed_loop_deriv`
- `Papers.arxiv_2410_07040.ip_exact_exponential_decay`, `Papers.arxiv_2410_07040.ipEstimator`
- `Papers.arxiv_2410_07040.ipEstimator_exact_of_affine_F`
- `Papers.arxiv_2410_07040.ipdControl`, `Papers.arxiv_2410_07040.ipd_closed_loop_second_deriv`
- `Papers.arxiv_2410_07040.ipd_critically_damped_decay`, `Papers.arxiv_2410_07040.ipdEstimator`
- `Papers.arxiv_2410_07040.ipdEstimator_exact_of_affine_F`

## Source correspondence

Compiled `Conf_0.tex`, Section 4 (lines 328–387):
- Line 330 ($\Delta : \Lambda \to \Lambda_\Delta$): `variational_smul_poly`,
  `variational_smul_X_pow`, `evalDiffOp_X_pow`, `variational_iteratedDeriv_sub`
- Eq. (9) and Eq. (10): `homeostatGain`, `homeostatResidual`,
  `homeostat_reduction_iff`, `homeostatGain_ne_zero_of_isMinimumPhasePoly`
- Eq. (11) and line 360: `ipControl`, `ip_closed_loop_deriv`,
  `ip_exact_exponential_decay`, `ipEstimator`, `ipEstimator_exact_of_affine_F`
- Eq. (12) and line 376: `ipdControl`, `ipd_closed_loop_second_deriv`,
  `ipd_critically_damped_decay`, `ipdEstimator`, `ipdEstimator_exact_of_affine_F`
-/

public section

namespace Papers.arxiv_2410_07040

open Polynomial

/-! ### 1. Variational isomorphism $\Delta : \Lambda \simeq_{\mathbb{R}[X]} \Lambda_\Delta$ -/

section Variational

variable {Λ Λ_Δ : Type*} [AddCommGroup Λ] [Module ℝ[X] Λ] [AddCommGroup Λ_Δ] [Module ℝ[X] Λ_Δ]

/-- Section 4.1 (line 330): The variational $\mathbb{R}[\frac{d}{dt}]$-module isomorphism
$\Delta : \Lambda \simeq_{\mathbb{R}[X]} \Lambda_\Delta$ commutes with every polynomial
differential operator $P(\frac{d}{dt}) \in \mathbb{R}[X]$. -/
theorem variational_smul_poly (Δ : Λ ≃ₗ[ℝ[X]] Λ_Δ) (p : ℝ[X]) (w : Λ) :
    p • Δ w = Δ (p • w) :=
  (Δ.map_smul p w).symm

/-- Section 4.1 (line 330): First-order derivative commutation $\frac{d}{dt} \Delta w =
\Delta \dot{w}$ in the variational module $\Lambda_\Delta$. -/
theorem variational_smul_X (Δ : Λ ≃ₗ[ℝ[X]] Λ_Δ) (w : Λ) :
    (X : ℝ[X]) • Δ w = Δ ((X : ℝ[X]) • w) :=
  (Δ.map_smul X w).symm

/-- Section 4.1 (line 330): Higher-order derivative commutation $\frac{d^k}{dt^k} \Delta w =
\Delta w^{(k)}$ in the variational module $\Lambda_\Delta$. -/
theorem variational_smul_X_pow (Δ : Λ ≃ₗ[ℝ[X]] Λ_Δ) (k : ℕ) (w : Λ) :
    (X : ℝ[X]) ^ k • Δ w = Δ ((X : ℝ[X]) ^ k • w) :=
  (Δ.map_smul ((X : ℝ[X]) ^ k) w).symm

/-- Controllability is preserved across the variational isomorphism
$\Delta : \Lambda \simeq_{\mathbb{R}[X]} \Lambda_\Delta$. -/
theorem isControllableLTI_variational (Δ : Λ ≃ₗ[ℝ[X]] Λ_Δ) (hctrl : IsControllableLTI Λ) :
    IsControllableLTI Λ_Δ := by
  rcases hctrl with ⟨hfin, hfree⟩
  exact ⟨Module.Finite.equiv Δ, Module.Free.of_equiv Δ⟩

/-- A flat output $\mathbf{z}$ of $\Lambda$ maps to a flat output $\Delta \circ \mathbf{z}$ of
$\Lambda_\Delta$ under $\Delta : \Lambda \simeq_{\mathbb{R}[X]} \Lambda_\Delta$. -/
theorem isFlatOutput_variational {m : ℕ} (Δ : Λ ≃ₗ[ℝ[X]] Λ_Δ) {z : Fin m → Λ}
    (hz : IsFlatOutput Λ z) :
    IsFlatOutput Λ_Δ (Δ ∘ z) := by
  refine ⟨hz.1.map' Δ.toLinearMap (LinearMap.ker_eq_bot.mpr Δ.injective), ?_⟩
  have hrange : Set.range (Δ ∘ z) = Δ.toLinearMap '' Set.range z := Set.range_comp _ _
  rw [hrange, ← Submodule.map_span, hz.2, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr Δ.surjective

/-- Observability of $(\Lambda, \mathbf{u}, \mathbf{y})$ transfers to
$(\Lambda_\Delta, \Delta \circ \mathbf{u}, \Delta \circ \mathbf{y})$ under
$\Delta : \Lambda \simeq_{\mathbb{R}[X]} \Lambda_\Delta$. -/
theorem isObservableLTI_variational {m p : ℕ} (Δ : Λ ≃ₗ[ℝ[X]] Λ_Δ) {u : Fin m → Λ} {y : Fin p → Λ}
    (hobs : IsObservableLTI Λ u y) :
    IsObservableLTI Λ_Δ (Δ ∘ u) (Δ ∘ y) := by
  have hobs' : Submodule.span ℝ[X] (Set.range u ∪ Set.range y) = ⊤ := hobs
  change Submodule.span ℝ[X] (Set.range (Δ ∘ u) ∪ Set.range (Δ ∘ y)) = ⊤
  have hu : Set.range (Δ ∘ u) = Δ.toLinearMap '' Set.range u := Set.range_comp _ _
  have hy : Set.range (Δ ∘ y) = Δ.toLinearMap '' Set.range y := Set.range_comp _ _
  rw [hu, hy, ← Set.image_union, ← Submodule.map_span, hobs', Submodule.map_top]
  exact LinearMap.range_eq_top.mpr Δ.surjective

/-- Evaluation of the monomial differential operator $X^k$ on a real-valued trajectory $w$
equals the $k$-th iterated derivative `iteratedDeriv k w t`. -/
theorem evalDiffOp_X_pow (k : ℕ) (w : ℝ → ℝ) (t : ℝ) :
    evalDiffOp ((X : ℝ[X]) ^ k) w t = iteratedDeriv k w t := by
  have hmon : (X : ℝ[X]) ^ k = monomial k (1 : ℝ) := by
    rw [monomial_one_right_eq_X_pow]
  rw [hmon, evalDiffOp_monomial, one_mul]

private lemma contDiff_infty_of_le (k : ℕ) {w : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (t : ℝ) :
    ContDiffAt ℝ k w t :=
  hw.contDiffAt.of_le ((WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k)).le)

/-- For smooth trajectories $w, w^* : \mathbb{R} \to \mathbb{R}$, the $k$-th derivative of the
trajectory variation $\Delta w = w - w^*$ equals the difference of the $k$-th derivatives:
$\frac{d^k}{dt^k}(w - w^*)(t) = w^{(k)}(t) - (w^*)^{(k)}(t)$. -/
theorem variational_iteratedDeriv_sub (k : ℕ) {w w_nom : ℝ → ℝ}
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hw_nom : ContDiff ℝ (⊤ : ℕ∞) w_nom) (t : ℝ) :
    iteratedDeriv k (fun s ↦ w s - w_nom s) t = iteratedDeriv k w t - iteratedDeriv k w_nom t :=
  iteratedDeriv_sub (contDiff_infty_of_le k hw t) (contDiff_infty_of_le k hw_nom t)

end Variational

/-! ### 2. SISO variational equation (Eq. 9) and homeostat reduction (Eq. 10) -/

section Homeostat

/-- Section 4.1, Eq. (10): Effective control gain $\mathfrak{a} = b_0 / a_\nu$
of the SISO homeostat reduction. -/
noncomputable def homeostatGain (a b : ℕ → ℝ) (ν : ℕ) : ℝ :=
  b 0 / a ν

lemma homeostatGain_def (a b : ℕ → ℝ) (ν : ℕ) :
    homeostatGain a b ν = b 0 / a ν := by
  rfl

/-- Section 4.1, Eq. (10): Residual dynamics and disturbance term
$\mathfrak{F} = \frac{\sum_{\beta \neq 0} b_\beta \frac{d^\beta}{dt^\beta} \Delta u -
\sum_{\alpha \neq \nu} a_\alpha \frac{d^\alpha}{dt^\alpha} \Delta y}{a_\nu}$
in the SISO homeostat equation. -/
noncomputable def homeostatResidual (d_a d_b : ℕ) (a b : ℕ → ℝ) (ν : ℕ) (dy du : ℝ → ℝ)
    (t : ℝ) : ℝ :=
  ((∑ β ∈ (Finset.range (d_b + 1)).erase 0, b β * iteratedDeriv β du t) -
      ∑ α ∈ (Finset.range (d_a + 1)).erase ν, a α * iteratedDeriv α dy t) /
    a ν

lemma homeostatResidual_def (d_a d_b : ℕ) (a b : ℕ → ℝ) (ν : ℕ) (dy du : ℝ → ℝ) (t : ℝ) :
    homeostatResidual d_a d_b a b ν dy du t =
      ((∑ β ∈ (Finset.range (d_b + 1)).erase 0, b β * iteratedDeriv β du t) -
          ∑ α ∈ (Finset.range (d_a + 1)).erase ν, a α * iteratedDeriv α dy t) /
        a ν := by
  rfl

/-- Section 4.1, Eqs. (9)–(10): When $a_\nu \neq 0$
($\nu \le d_a$), the SISO variational differential equation
$\sum_{\alpha=0}^{d_a} a_\alpha \frac{d^\alpha}{dt^\alpha} \Delta y =
\sum_{\beta=0}^{d_b} b_\beta \frac{d^\beta}{dt^\beta} \Delta u$
is equivalent to the homeostat equation
$\frac{d^\nu}{dt^\nu} \Delta y = \mathfrak{F} + \mathfrak{a} \Delta u$. -/
theorem homeostat_reduction_iff (d_a d_b ν : ℕ) (a b : ℕ → ℝ) (dy du : ℝ → ℝ) (t : ℝ)
    (hν : ν ≤ d_a) (haν : a ν ≠ 0) :
    (∑ α ∈ Finset.range (d_a + 1), a α * iteratedDeriv α dy t =
        ∑ β ∈ Finset.range (d_b + 1), b β * iteratedDeriv β du t) ↔
      iteratedDeriv ν dy t =
        homeostatResidual d_a d_b a b ν dy du t + homeostatGain a b ν * du t := by
  have hmem_a : ν ∈ Finset.range (d_a + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hν)
  have hmem_b : 0 ∈ Finset.range (d_b + 1) := Finset.mem_range.mpr (Nat.succ_pos d_b)
  have hsplit_a :
      ∑ α ∈ Finset.range (d_a + 1), a α * iteratedDeriv α dy t =
        a ν * iteratedDeriv ν dy t +
          ∑ α ∈ (Finset.range (d_a + 1)).erase ν, a α * iteratedDeriv α dy t :=
    (Finset.add_sum_erase _ _ hmem_a).symm
  have hsplit_b :
      ∑ β ∈ Finset.range (d_b + 1), b β * iteratedDeriv β du t =
        b 0 * du t +
          ∑ β ∈ (Finset.range (d_b + 1)).erase 0, b β * iteratedDeriv β du t := by
    simp [iteratedDeriv_zero]
  rw [hsplit_a, hsplit_b, homeostatResidual, homeostatGain]
  constructor
  · intro heq
    have hmul :
        a ν * iteratedDeriv ν dy t =
          (∑ β ∈ (Finset.range (d_b + 1)).erase 0, b β * iteratedDeriv β du t) -
            (∑ α ∈ (Finset.range (d_a + 1)).erase ν, a α * iteratedDeriv α dy t) +
            b 0 * du t := by
      linarith
    calc
      iteratedDeriv ν dy t = (a ν * iteratedDeriv ν dy t) / a ν := by
        rw [mul_div_cancel_left₀ _ haν]
      _ = ((∑ β ∈ (Finset.range (d_b + 1)).erase 0, b β * iteratedDeriv β du t) -
            (∑ α ∈ (Finset.range (d_a + 1)).erase ν, a α * iteratedDeriv α dy t)) / a ν +
            b 0 / a ν * du t := by
        rw [hmul, add_div, div_mul_eq_mul_div]
  · intro hhomeo
    have hmul := congr_arg (fun r : ℝ ↦ a ν * r) hhomeo
    rw [mul_add, mul_div_cancel₀ _ haν, ← mul_assoc, mul_div_cancel₀ _ haν] at hmul
    linarith

/-- Polynomial-operator form of `homeostat_reduction_iff`: for $P_a, P_b \in \mathbb{R}[X]$ with
$P_a.\mathrm{coeff}\,\nu \neq 0$ ($\nu \le \deg P_a$), `evalDiffOp P_a dy t = evalDiffOp P_b du t`
is equivalent to the homeostat reduction of order $\nu$. -/
theorem homeostat_poly_reduction_iff (P_a P_b : ℝ[X]) (ν : ℕ) (dy du : ℝ → ℝ) (t : ℝ)
    (hν : ν ≤ P_a.natDegree) (haν : P_a.coeff ν ≠ 0) :
    evalDiffOp P_a dy t = evalDiffOp P_b du t ↔
      iteratedDeriv ν dy t =
        homeostatResidual P_a.natDegree P_b.natDegree P_a.coeff P_b.coeff ν dy du t +
          homeostatGain P_a.coeff P_b.coeff ν * du t := by
  rw [evalDiffOp_eq_sum_range P_a P_a.natDegree le_rfl,
    evalDiffOp_eq_sum_range P_b P_b.natDegree le_rfl]
  exact homeostat_reduction_iff P_a.natDegree P_b.natDegree ν P_a.coeff P_b.coeff dy du t hν haν

/-- For $\nu \ge 1$, the homeostat reduction expresses the first derivative of
$\frac{d^{\nu-1}}{dt^{\nu-1}} \Delta y$ as $\mathfrak{F} + \mathfrak{a} \Delta u$. -/
theorem homeostat_deriv_reduction {d_a d_b ν : ℕ} {a b : ℕ → ℝ} {dy du : ℝ → ℝ} {t : ℝ}
    (hν1 : 1 ≤ ν) (hν : ν ≤ d_a) (haν : a ν ≠ 0)
    (heq : ∑ α ∈ Finset.range (d_a + 1), a α * iteratedDeriv α dy t =
      ∑ β ∈ Finset.range (d_b + 1), b β * iteratedDeriv β du t) :
    deriv (iteratedDeriv (ν - 1) dy) t =
      homeostatResidual d_a d_b a b ν dy du t + homeostatGain a b ν * du t := by
  have hstep : iteratedDeriv ν dy t = deriv (iteratedDeriv (ν - 1) dy) t := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hν1
    simp [Nat.add_comm 1 m, iteratedDeriv_succ]
  rw [← hstep]
  exact (homeostat_reduction_iff d_a d_b ν a b dy du t hν haν).mp heq

/-- Section 4.1 (line 339): When $a_\nu \neq 0$ and $b_0 \neq 0$, the homeostat gain
$\mathfrak{a} = b_0 / a_\nu$ is nonzero. -/
theorem homeostatGain_ne_zero {a b : ℕ → ℝ} {ν : ℕ} (haν : a ν ≠ 0) (hb0 : b 0 ≠ 0) :
    homeostatGain a b ν ≠ 0 := by
  exact div_ne_zero hb0 haν

/-- Section 4.1 (line 339): If the numerator polynomial $b(s) \in \mathbb{R}[s]$ is minimum-phase
(`IsMinimumPhasePoly b`), then $b_0 \neq 0$ (`coeff_zero_ne_zero_of_isMinimumPhasePoly`), so
the homeostat gain $\mathfrak{a} = b_0 / a_\nu$ is nonzero whenever $a_\nu \neq 0$. -/
theorem homeostatGain_ne_zero_of_isMinimumPhasePoly {a b : ℝ[X]} {ν : ℕ}
    (haν : a.coeff ν ≠ 0) (hb : IsMinimumPhasePoly b) :
    homeostatGain a.coeff b.coeff ν ≠ 0 :=
  homeostatGain_ne_zero haν (coeff_zero_ne_zero_of_isMinimumPhasePoly hb)

end Homeostat

/-! ### 3. Case $\nu = 1$: iP controller (Eq. 11) and estimator (`Conf_0.tex`, line 360) -/

section IPController

/-- Section 4.2, Eq. (11): Intelligent proportional (iP) control law
$\Delta u = -\frac{\mathfrak{F}_{\mathrm{est}} + K_P \Delta y}{\alpha}$. -/
noncomputable def ipControl (α K_P F_est dy : ℝ) : ℝ :=
  -(F_est + K_P * dy) / α

lemma ipControl_def (α K_P F_est dy : ℝ) :
    ipControl α K_P F_est dy = -(F_est + K_P * dy) / α := by
  rfl

/-- Section 4.2, Eq. (11): Substituting the iP control law into the first-order homeostat
$\dot{e}(t) = \mathfrak{F}(t) + \alpha \Delta u(t)$ ($\alpha \neq 0$) yields the closed-loop
error equation $\dot{e}(t) + K_P e(t) = \mathfrak{F}(t) - \mathfrak{F}_{\mathrm{est}}(t)$. -/
theorem ip_closed_loop_deriv {α K_P : ℝ} (hα : α ≠ 0) {e du F F_est : ℝ → ℝ} {t : ℝ}
    (hhomeo : deriv e t = F t + α * du t)
    (hctrl : du t = ipControl α K_P (F_est t) (e t)) :
    deriv e t + K_P * e t = F t - F_est t := by
  rw [hhomeo, hctrl, ipControl, mul_div_cancel₀ _ hα]
  ring

/-- Section 4.2 (line 364): When the algebraic disturbance estimate is exact
($\mathfrak{F}_{\mathrm{est}} = \mathfrak{F}$), the iP closed-loop error satisfies
$e(t) = e(t_0) e^{-K_P (t - t_0)}$ for all $t, t_0 \in \mathbb{R}$, giving exponential decay
for $K_P > 0$. -/
theorem ip_exact_exponential_decay {K_P : ℝ} {e F F_est : ℝ → ℝ}
    (he : Differentiable ℝ e)
    (hloop : ∀ s, deriv e s + K_P * e s = F s - F_est s)
    (hest : ∀ s, F_est s = F s) (t₀ t : ℝ) :
    e t = e t₀ * Real.exp (-K_P * (t - t₀)) := by
  let g : ℝ → ℝ := fun s ↦ e s * Real.exp (K_P * (s - t₀))
  have hg_diff : Differentiable ℝ g := by
    intro s
    exact (he s).mul ((Real.differentiableAt_exp).comp s
      ((differentiableAt_id.sub (differentiableAt_const t₀)).const_mul K_P))
  have hg_deriv : ∀ s, deriv g s = 0 := by
    intro s
    have hinner : HasDerivAt (fun x ↦ K_P * (x - t₀)) K_P s := by
      simpa using ((hasDerivAt_id s).sub_const t₀).const_mul K_P
    have hexp : HasDerivAt (fun x ↦ Real.exp (K_P * (x - t₀)))
        (Real.exp (K_P * (s - t₀)) * K_P) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (K_P * (s - t₀))).comp s hinner
    have hprod : HasDerivAt g
        (deriv e s * Real.exp (K_P * (s - t₀)) + e s * (Real.exp (K_P * (s - t₀)) * K_P)) s :=
      ((he s).hasDerivAt).mul hexp
    rw [hprod.deriv]
    have hs := hloop s
    rw [hest s, sub_self] at hs
    calc
      deriv e s * Real.exp (K_P * (s - t₀)) + e s * (Real.exp (K_P * (s - t₀)) * K_P) =
          (deriv e s + K_P * e s) * Real.exp (K_P * (s - t₀)) := by ring
      _ = 0 := by rw [hs, zero_mul]
  have hconst : g t = g t₀ := is_const_of_deriv_eq_zero hg_diff hg_deriv t t₀
  simp only [g, sub_self, mul_zero, Real.exp_zero, mul_one] at hconst
  calc
    e t = (e t * Real.exp (K_P * (t - t₀))) * Real.exp (-K_P * (t - t₀)) := by
      rw [mul_assoc, ← Real.exp_add]
      have harg : K_P * (t - t₀) + -K_P * (t - t₀) = 0 := by ring
      rw [harg, Real.exp_zero, mul_one]
    _ = e t₀ * Real.exp (-K_P * (t - t₀)) := by rw [hconst]

/-- Section 4.2 (unnumbered estimator after Eq. 11, `Conf_0.tex`, line 360, sign-corrected):
First-order integral algebraic estimator over the sliding window $[t - \tau, t]$ with
time-varying gain $\alpha$:
$\mathfrak{F}_{\mathrm{est}}(t) = -\frac{6}{\tau^3} \int_0^\tau \big((\tau - 2\sigma)
\Delta y(t - \tau + \sigma) + \sigma(\tau - \sigma) \alpha(t - \tau + \sigma)
\Delta u(t - \tau + \sigma)\big)\,d\sigma$. -/
noncomputable def ipEstimator (τ : ℝ) (α dy du : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(6 / τ ^ 3) *
    ∫ σ in (0 : ℝ)..τ,
      ((τ - 2 * σ) * dy (t - τ + σ) + σ * (τ - σ) * α (t - τ + σ) * du (t - τ + σ))

lemma ipEstimator_def (τ : ℝ) (α dy du : ℝ → ℝ) (t : ℝ) :
    ipEstimator τ α dy du t =
      -(6 / τ ^ 3) *
        ∫ σ in (0 : ℝ)..τ,
          ((τ - 2 * σ) * dy (t - τ + σ) + σ * (τ - σ) * α (t - τ + σ) * du (t - τ + σ)) := by
  rfl

/-- Literal transcription of the unnumbered iP estimator (`Conf_0.tex`, line 360) with a minus
sign before $\sigma(\tau-\sigma)\alpha(t-\tau+\sigma)\Delta u(t-\tau+\sigma)$. -/
noncomputable def ipEstimatorPrinted (τ : ℝ) (α dy du : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(6 / τ ^ 3) *
    ∫ σ in (0 : ℝ)..τ,
      ((τ - 2 * σ) * dy (t - τ + σ) - σ * (τ - σ) * α (t - τ + σ) * du (t - τ + σ))

lemma ipEstimatorPrinted_def (τ : ℝ) (α dy du : ℝ → ℝ) (t : ℝ) :
    ipEstimatorPrinted τ α dy du t =
      -(6 / τ ^ 3) *
        ∫ σ in (0 : ℝ)..τ,
          ((τ - 2 * σ) * dy (t - τ + σ) - σ * (τ - σ) * α (t - τ + σ) * du (t - τ + σ)) := by
  rfl

/-- Exact difference between the printed Section 4.2 iP estimator (`ipEstimatorPrinted`) and
the cancellation-consistent estimator (`ipEstimator`) when the window integrands are integrable. -/
theorem ipEstimatorPrinted_sub_ipEstimator (τ : ℝ) (α dy du : ℝ → ℝ) (t : ℝ)
    (hy : IntervalIntegrable (fun σ ↦ (τ - 2 * σ) * dy (t - τ + σ)) MeasureTheory.volume 0 τ)
    (hu : IntervalIntegrable (fun σ ↦ σ * (τ - σ) * α (t - τ + σ) * du (t - τ + σ))
      MeasureTheory.volume 0 τ) :
    ipEstimatorPrinted τ α dy du t - ipEstimator τ α dy du t =
      (12 / τ ^ 3) *
        ∫ σ in (0 : ℝ)..τ, σ * (τ - σ) * α (t - τ + σ) * du (t - τ + σ) := by
  unfold ipEstimatorPrinted ipEstimator
  rw [intervalIntegral.integral_sub hy hu, intervalIntegral.integral_add hy hu]
  ring

private lemma hasDerivAt_ipKernel (τ σ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s * (τ - s)) (τ - 2 * σ) σ := by
  have h := (hasDerivAt_id σ).mul ((hasDerivAt_const σ τ).sub (hasDerivAt_id σ))
  convert h using 1
  · ext s
    simp only [Pi.mul_apply, Pi.sub_apply, id_eq]
  · simp only [Pi.sub_apply, id_eq]
    ring

private lemma hasDerivAt_ipMomentAntideriv (τ F₀ F₁ σ : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ (1 / 2) * F₀ * τ * s ^ 2 + (1 / 3) * (F₁ * τ - F₀) * s ^ 3 -
        (1 / 4) * F₁ * s ^ 4)
      (σ * (τ - σ) * (F₀ + F₁ * σ)) σ := by
  have h2 := ((hasDerivAt_pow 2 σ).const_mul ((1 / 2) * F₀ * τ))
  have h3 := ((hasDerivAt_pow 3 σ).const_mul ((1 / 3) * (F₁ * τ - F₀)))
  have h4 := ((hasDerivAt_pow 4 σ).const_mul ((1 / 4) * F₁))
  convert (h2.add h3).sub h4 using 1
  ring

/-- Section 4.2 (`Conf_0.tex`, line 360): By integration by parts on $[0, \tau]$ ($\tau > 0$),
when $\frac{d}{d\sigma}\Delta y(t - \tau + \sigma) = F_0 + F_1 \sigma + \alpha(t - \tau + \sigma)
\Delta u(t - \tau + \sigma)$ on $[0, \tau]$, the first-order algebraic estimator `ipEstimator`
cancels the control input and recovers the midpoint disturbance value
$F_0 + \frac{1}{2} F_1 \tau$. -/
theorem ipEstimator_exact_of_affine_F {τ F₀ F₁ : ℝ} (hτ : 0 < τ) {α dy du : ℝ → ℝ} {t : ℝ}
    (hz : ∀ σ ∈ Set.Icc (0 : ℝ) τ, DifferentiableAt ℝ (fun s ↦ dy (t - τ + s)) σ)
    (hα : ContinuousOn (fun σ ↦ α (t - τ + σ)) (Set.Icc 0 τ))
    (hdu : ContinuousOn (fun σ ↦ du (t - τ + σ)) (Set.Icc 0 τ))
    (hhomeo : ∀ σ ∈ Set.Icc (0 : ℝ) τ,
      deriv (fun s ↦ dy (t - τ + s)) σ = F₀ + F₁ * σ + α (t - τ + σ) * du (t - τ + σ)) :
    ipEstimator τ α dy du t = F₀ + F₁ * τ / 2 := by
  let z : ℝ → ℝ := fun s ↦ dy (t - τ + s)
  let p : ℝ → ℝ := fun s ↦ s * (τ - s)
  let p' : ℝ → ℝ := fun s ↦ τ - 2 * s
  have huIcc : Set.uIcc (0 : ℝ) τ = Set.Icc (0 : ℝ) τ := Set.uIcc_of_le hτ.le
  have hp_deriv : ∀ σ ∈ Set.uIcc (0 : ℝ) τ, HasDerivAt p (p' σ) σ :=
    fun σ _ ↦ hasDerivAt_ipKernel τ σ
  have hz_deriv : ∀ σ ∈ Set.uIcc (0 : ℝ) τ, HasDerivAt z (deriv z σ) σ :=
    fun σ hσ ↦ (hz σ (huIcc ▸ hσ)).hasDerivAt
  have hp'_int : IntervalIntegrable p' MeasureTheory.volume 0 τ :=
    (continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable 0 τ
  have hz'_cont : ContinuousOn (deriv z) (Set.Icc 0 τ) :=
    (((continuous_const.add (continuous_const.mul continuous_id)).continuousOn).add
      (hα.mul hdu)).congr fun σ hσ ↦ hhomeo σ hσ
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hp_deriv hz_deriv hp'_int (huIcc ▸ hz'_cont).intervalIntegrable
  have hz_cont : ContinuousOn z (Set.Icc 0 τ) :=
    fun σ hσ ↦ (hz σ hσ).continuousAt.continuousWithinAt
  have hint1 : IntervalIntegrable (fun σ ↦ p' σ * z σ) MeasureTheory.volume 0 τ :=
    (huIcc ▸ ((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.mul
      hz_cont)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun σ ↦ p σ * α (t - τ + σ) * du (t - τ + σ))
      MeasureTheory.volume 0 τ :=
    (huIcc ▸ (((continuous_id.mul (continuous_const.sub continuous_id)).continuousOn.mul
      hα).mul hdu)).intervalIntegrable
  have h_eq1 : ∫ σ in (0 : ℝ)..τ, p' σ * z σ = -∫ σ in (0 : ℝ)..τ, p σ * deriv z σ := by
    have hbdry : p τ * z τ - p 0 * z 0 = 0 := by simp [p]
    linarith
  have hpoly_int : IntervalIntegrable (fun σ ↦ p σ * (F₀ + F₁ * σ)) MeasureTheory.volume 0 τ :=
    ((continuous_id.mul (continuous_const.sub continuous_id)).mul
      (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable 0 τ
  have h_eq2 :
      ∫ σ in (0 : ℝ)..τ, p σ * deriv z σ =
        (∫ σ in (0 : ℝ)..τ, p σ * (F₀ + F₁ * σ)) +
          ∫ σ in (0 : ℝ)..τ, p σ * α (t - τ + σ) * du (t - τ + σ) := by
    have hcongr :
        ∫ σ in (0 : ℝ)..τ, p σ * deriv z σ =
          ∫ σ in (0 : ℝ)..τ,
            (p σ * (F₀ + F₁ * σ) + p σ * α (t - τ + σ) * du (t - τ + σ)) :=
      intervalIntegral.integral_congr fun σ hσ ↦ by rw [hhomeo σ (huIcc ▸ hσ)]; ring
    rw [hcongr, intervalIntegral.integral_add hpoly_int hint2]
  have hmoment : ∫ σ in (0 : ℝ)..τ, p σ * (F₀ + F₁ * σ) = (τ ^ 3 / 6) * (F₀ + F₁ * τ / 2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun σ _ ↦ hasDerivAt_ipMomentAntideriv τ F₀ F₁ σ) hpoly_int]
    ring
  unfold ipEstimator
  rw [intervalIntegral.integral_add hint1 hint2, h_eq1, h_eq2, hmoment]
  have hcancel :
      -(6 / τ ^ 3) *
          (-((τ ^ 3 / 6) * (F₀ + F₁ * τ / 2) +
              ∫ σ in (0 : ℝ)..τ, p σ * α (t - τ + σ) * du (t - τ + σ)) +
            ∫ σ in (0 : ℝ)..τ, p σ * α (t - τ + σ) * du (t - τ + σ)) =
        (6 / τ ^ 3) * ((τ ^ 3 / 6) * (F₀ + F₁ * τ / 2)) := by
    ring
  rw [hcancel]
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ
  field_simp [hτ_ne]

/-- Exact recovery of a constant disturbance $F_0$ by `ipEstimator` when $F_1 = 0$. -/
theorem ipEstimator_exact_of_const_F {τ F₀ : ℝ} (hτ : 0 < τ) {α dy du : ℝ → ℝ} {t : ℝ}
    (hz : ∀ σ ∈ Set.Icc (0 : ℝ) τ, DifferentiableAt ℝ (fun s ↦ dy (t - τ + s)) σ)
    (hα : ContinuousOn (fun σ ↦ α (t - τ + σ)) (Set.Icc 0 τ))
    (hdu : ContinuousOn (fun σ ↦ du (t - τ + σ)) (Set.Icc 0 τ))
    (hhomeo : ∀ σ ∈ Set.Icc (0 : ℝ) τ,
      deriv (fun s ↦ dy (t - τ + s)) σ = F₀ + α (t - τ + σ) * du (t - τ + σ)) :
    ipEstimator τ α dy du t = F₀ := by
  have h := ipEstimator_exact_of_affine_F (F₀ := F₀) (F₁ := 0) hτ hz hα hdu
    (by simpa using hhomeo)
  simpa using h

end IPController

/-! ### 4. Case $\nu = 2$: iPD controller (Eq. 12) and 5th-order algebraic estimator -/

section IPDController

/-- Section 4.2, Eq. (12): Intelligent proportional-derivative (iPD) control law
$\Delta u = -\frac{\mathfrak{F}_{\mathrm{est}} + K_P \Delta y + K_D \dot{\Delta y}}{\alpha}$. -/
noncomputable def ipdControl (α K_P K_D F_est dy ddy : ℝ) : ℝ :=
  -(F_est + K_P * dy + K_D * ddy) / α

lemma ipdControl_def (α K_P K_D F_est dy ddy : ℝ) :
    ipdControl α K_P K_D F_est dy ddy = -(F_est + K_P * dy + K_D * ddy) / α := by
  rfl

/-- Section 4.2, Eq. (12): Substituting the iPD control law into the second-order homeostat
$\ddot{e}(t) = \mathfrak{F}(t) + \alpha \Delta u(t)$ ($\alpha \neq 0$) yields the closed-loop
error equation $\ddot{e}(t) + K_D \dot{e}(t) + K_P e(t) = \mathfrak{F}(t) -
\mathfrak{F}_{\mathrm{est}}(t)$. -/
theorem ipd_closed_loop_second_deriv {α K_P K_D : ℝ} (hα : α ≠ 0)
    {e du F F_est : ℝ → ℝ} {t : ℝ}
    (hhomeo : iteratedDeriv 2 e t = F t + α * du t)
    (hctrl : du t = ipdControl α K_P K_D (F_est t) (e t) (deriv e t)) :
    iteratedDeriv 2 e t + K_D * deriv e t + K_P * e t = F t - F_est t := by
  rw [hhomeo, hctrl, ipdControl, mul_div_cancel₀ _ hα]
  ring

/-- Section 4.2 (line 384): For critically damped gains $K_P = \omega_0^2$, $K_D = 2\omega_0$
and an exact disturbance estimate $\mathfrak{F}_{\mathrm{est}} = \mathfrak{F}$, the iPD
closed-loop error satisfies $e(t) = \big(e(t_0) + (\dot{e}(t_0) + \omega_0 e(t_0))(t - t_0)\big)
e^{-\omega_0 (t - t_0)}$. -/
theorem ipd_critically_damped_decay {ω₀ : ℝ} {e F F_est : ℝ → ℝ}
    (he : Differentiable ℝ e) (he' : Differentiable ℝ (deriv e))
    (hloop : ∀ s, iteratedDeriv 2 e s + (2 * ω₀) * deriv e s + ω₀ ^ 2 * e s = F s - F_est s)
    (hest : ∀ s, F_est s = F s) (t₀ t : ℝ) :
    e t = (e t₀ + (deriv e t₀ + ω₀ * e t₀) * (t - t₀)) * Real.exp (-ω₀ * (t - t₀)) := by
  let g : ℝ → ℝ := fun s ↦ e s * Real.exp (ω₀ * (s - t₀))
  let g' : ℝ → ℝ := fun s ↦ (deriv e s + ω₀ * e s) * Real.exp (ω₀ * (s - t₀))
  have hexp_hasDeriv : ∀ s, HasDerivAt (fun x ↦ Real.exp (ω₀ * (x - t₀)))
      (Real.exp (ω₀ * (s - t₀)) * ω₀) s := by
    intro s
    have hinner : HasDerivAt (fun x ↦ ω₀ * (x - t₀)) ω₀ s := by
      simpa using ((hasDerivAt_id s).sub_const t₀).const_mul ω₀
    exact HasDerivAt.comp s (Real.hasDerivAt_exp (ω₀ * (s - t₀))) hinner
  have hg_hasDeriv : ∀ s, HasDerivAt g (g' s) s := by
    intro s
    convert ((he s).hasDerivAt).mul (hexp_hasDeriv s) using 1
    dsimp [g']
    ring
  have hg'_hasDeriv : ∀ s, HasDerivAt g' 0 s := by
    intro s
    have h1 : HasDerivAt (fun x ↦ deriv e x + ω₀ * e x)
        (iteratedDeriv 2 e s + ω₀ * deriv e s) s := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (he' s).hasDerivAt.add (((he s).hasDerivAt).const_mul ω₀)
    have hprod := h1.mul (hexp_hasDeriv s)
    convert hprod using 1
    have hs := hloop s
    rw [hest s, sub_self] at hs
    calc
      (0 : ℝ) = (iteratedDeriv 2 e s + (2 * ω₀) * deriv e s + ω₀ ^ 2 * e s) *
          Real.exp (ω₀ * (s - t₀)) := by rw [hs, zero_mul]
      _ = (iteratedDeriv 2 e s + ω₀ * deriv e s) * Real.exp (ω₀ * (s - t₀)) +
          (deriv e s + ω₀ * e s) * (Real.exp (ω₀ * (s - t₀)) * ω₀) := by ring
  have hg'_diff : Differentiable ℝ g' := fun s ↦ (hg'_hasDeriv s).differentiableAt
  have hg'_const : ∀ s, g' s = g' t₀ := fun s ↦
    is_const_of_deriv_eq_zero hg'_diff (fun x ↦ (hg'_hasDeriv x).deriv) s t₀
  let h : ℝ → ℝ := fun s ↦ g s - g' t₀ * (s - t₀)
  have hh_hasDeriv : ∀ s, HasDerivAt h 0 s := by
    intro s
    have hlin : HasDerivAt (fun x ↦ g' t₀ * (x - t₀)) (g' t₀) s := by
      simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (g' t₀)
    convert (hg_hasDeriv s).sub hlin using 1
    rw [hg'_const s, sub_self]
  have hh_diff : Differentiable ℝ h := fun s ↦ (hh_hasDeriv s).differentiableAt
  have hh_const : h t = h t₀ :=
    is_const_of_deriv_eq_zero hh_diff (fun x ↦ (hh_hasDeriv x).deriv) t t₀
  simp only [h, g, g', sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero] at hh_const
  have hgt : e t * Real.exp (ω₀ * (t - t₀)) = e t₀ + (deriv e t₀ + ω₀ * e t₀) * (t - t₀) := by
    linarith
  calc
    e t = (e t * Real.exp (ω₀ * (t - t₀))) * Real.exp (-ω₀ * (t - t₀)) := by
      rw [mul_assoc, ← Real.exp_add]
      have harg : ω₀ * (t - t₀) + -ω₀ * (t - t₀) = 0 := by ring
      rw [harg, Real.exp_zero, mul_one]
    _ = (e t₀ + (deriv e t₀ + ω₀ * e t₀) * (t - t₀)) * Real.exp (-ω₀ * (t - t₀)) := by
      rw [hgt]

/-- Section 4.2 (`Conf_0.tex`, lines 376–381): Second-order integral algebraic estimator over
$[t - \tau, t]$ with time-varying gain $\alpha$:
$\mathfrak{F}_{\mathrm{est}}(t) = \frac{60}{\tau^5} \left[
\int_0^\tau \big((\tau-\sigma)^2 - 4(\tau-\sigma)\sigma + \sigma^2\big)
\Delta y(t-\tau+\sigma)\,d\sigma
- \frac{1}{2} \int_0^\tau (\tau-\sigma)^2 \sigma^2 \alpha(t-\tau+\sigma)
\Delta u(t-\tau+\sigma)\,d\sigma \right]$. -/
noncomputable def ipdEstimator (τ : ℝ) (α dy du : ℝ → ℝ) (t : ℝ) : ℝ :=
  (60 / τ ^ 5) *
    ((∫ σ in (0 : ℝ)..τ,
        ((τ - σ) ^ 2 - 4 * (τ - σ) * σ + σ ^ 2) * dy (t - τ + σ)) -
      (1 / 2) *
        ∫ σ in (0 : ℝ)..τ,
          (τ - σ) ^ 2 * σ ^ 2 * α (t - τ + σ) * du (t - τ + σ))

lemma ipdEstimator_def (τ : ℝ) (α dy du : ℝ → ℝ) (t : ℝ) :
    ipdEstimator τ α dy du t =
      (60 / τ ^ 5) *
        ((∫ σ in (0 : ℝ)..τ,
            ((τ - σ) ^ 2 - 4 * (τ - σ) * σ + σ ^ 2) * dy (t - τ + σ)) -
          (1 / 2) *
            ∫ σ in (0 : ℝ)..τ,
              (τ - σ) ^ 2 * σ ^ 2 * α (t - τ + σ) * du (t - τ + σ)) := by
  rfl

private lemma hasDerivAt_ipdKernel (τ σ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2) * s ^ 2 * (τ - s) ^ 2)
      (σ * (τ - σ) * (τ - 2 * σ)) σ := by
  have hs2 := (hasDerivAt_pow 2 σ).const_mul (1 / 2 : ℝ)
  have hts2 := ((hasDerivAt_const σ τ).sub (hasDerivAt_id σ)).pow 2
  convert hs2.mul hts2 using 1
  · ext s
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, id_eq]
  · simp only [Pi.pow_apply, Pi.sub_apply, id_eq]
    ring

private lemma hasDerivAt_ipdKernelDeriv (τ σ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s * (τ - s) * (τ - 2 * s))
      ((τ - σ) ^ 2 - 4 * (τ - σ) * σ + σ ^ 2) σ := by
  have h1 := (hasDerivAt_id σ).mul ((hasDerivAt_const σ τ).sub (hasDerivAt_id σ))
  have h2 := (hasDerivAt_const σ τ).sub ((hasDerivAt_id σ).const_mul 2)
  convert h1.mul h2 using 1
  · ext s
    simp only [Pi.mul_apply, Pi.sub_apply, id_eq]
  · simp only [Pi.mul_apply, Pi.sub_apply, id_eq]
    ring

private lemma hasDerivAt_ipdMomentAntideriv (τ F₀ F₁ σ : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        (1 / 2) *
          ((1 / 3) * F₀ * τ ^ 2 * s ^ 3 +
            (1 / 4) * (F₁ * τ ^ 2 - 2 * F₀ * τ) * s ^ 4 +
            (1 / 5) * (F₀ - 2 * F₁ * τ) * s ^ 5 +
            (1 / 6) * F₁ * s ^ 6))
      ((1 / 2) * σ ^ 2 * (τ - σ) ^ 2 * (F₀ + F₁ * σ)) σ := by
  have h3 := (hasDerivAt_pow 3 σ).const_mul ((1 / 3) * F₀ * τ ^ 2)
  have h4 := (hasDerivAt_pow 4 σ).const_mul ((1 / 4) * (F₁ * τ ^ 2 - 2 * F₀ * τ))
  have h5 := (hasDerivAt_pow 5 σ).const_mul ((1 / 5) * (F₀ - 2 * F₁ * τ))
  have h6 := (hasDerivAt_pow 6 σ).const_mul ((1 / 6) * F₁)
  convert (((h3.add h4).add h5).add h6).const_mul (1 / 2 : ℝ) using 1
  ring

/-- Section 4.2 (`Conf_0.tex`, lines 376–381): By two integrations by parts on $[0, \tau]$
($\tau > 0$), when $\frac{d^2}{d\sigma^2}\Delta y(t - \tau + \sigma) = F_0 + F_1 \sigma +
\alpha(t - \tau + \sigma) \Delta u(t - \tau + \sigma)$ on $[0, \tau]$, the 5th-order algebraic
estimator `ipdEstimator` cancels the control input and recovers the midpoint disturbance value
$F_0 + \frac{1}{2} F_1 \tau$. -/
theorem ipdEstimator_exact_of_affine_F {τ F₀ F₁ : ℝ} (hτ : 0 < τ) {α dy du : ℝ → ℝ} {t : ℝ}
    (hz : ∀ σ ∈ Set.Icc (0 : ℝ) τ, DifferentiableAt ℝ (fun s ↦ dy (t - τ + s)) σ)
    (hz' : ∀ σ ∈ Set.Icc (0 : ℝ) τ,
      DifferentiableAt ℝ (deriv (fun s ↦ dy (t - τ + s))) σ)
    (hα : ContinuousOn (fun σ ↦ α (t - τ + σ)) (Set.Icc 0 τ))
    (hdu : ContinuousOn (fun σ ↦ du (t - τ + σ)) (Set.Icc 0 τ))
    (hhomeo : ∀ σ ∈ Set.Icc (0 : ℝ) τ,
      iteratedDeriv 2 (fun s ↦ dy (t - τ + s)) σ =
        F₀ + F₁ * σ + α (t - τ + σ) * du (t - τ + σ)) :
    ipdEstimator τ α dy du t = F₀ + F₁ * τ / 2 := by
  let z : ℝ → ℝ := fun s ↦ dy (t - τ + s)
  let p : ℝ → ℝ := fun s ↦ (1 / 2) * s ^ 2 * (τ - s) ^ 2
  let p' : ℝ → ℝ := fun s ↦ s * (τ - s) * (τ - 2 * s)
  let p'' : ℝ → ℝ := fun s ↦ (τ - s) ^ 2 - 4 * (τ - s) * s + s ^ 2
  have huIcc : Set.uIcc (0 : ℝ) τ = Set.Icc (0 : ℝ) τ := Set.uIcc_of_le hτ.le
  have hp_deriv : ∀ σ ∈ Set.uIcc (0 : ℝ) τ, HasDerivAt p (p' σ) σ :=
    fun σ _ ↦ hasDerivAt_ipdKernel τ σ
  have hp'_deriv : ∀ σ ∈ Set.uIcc (0 : ℝ) τ, HasDerivAt p' (p'' σ) σ :=
    fun σ _ ↦ hasDerivAt_ipdKernelDeriv τ σ
  have hz_deriv : ∀ σ ∈ Set.uIcc (0 : ℝ) τ, HasDerivAt z (deriv z σ) σ :=
    fun σ hσ ↦ (hz σ (huIcc ▸ hσ)).hasDerivAt
  have hz'_deriv : ∀ σ ∈ Set.uIcc (0 : ℝ) τ, HasDerivAt (deriv z) (iteratedDeriv 2 z σ) σ := by
    intro σ hσ
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hz' σ (huIcc ▸ hσ)).hasDerivAt
  have hp''_cont : Continuous p'' := by unfold p''; fun_prop
  have hp'_cont : Continuous p' := by unfold p'; fun_prop
  have hp_cont : Continuous p := by unfold p; fun_prop
  have hz'_cont : ContinuousOn (deriv z) (Set.Icc 0 τ) :=
    fun σ hσ ↦ (hz' σ hσ).continuousAt.continuousWithinAt
  have hz''_cont : ContinuousOn (iteratedDeriv 2 z) (Set.Icc 0 τ) :=
    (((continuous_const.add (continuous_const.mul continuous_id)).continuousOn).add
      (hα.mul hdu)).congr fun σ hσ ↦ hhomeo σ hσ
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hp'_deriv hz_deriv (hp''_cont.intervalIntegrable 0 τ) (huIcc ▸ hz'_cont).intervalIntegrable
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hp_deriv hz'_deriv (hp'_cont.intervalIntegrable 0 τ) (huIcc ▸ hz''_cont).intervalIntegrable
  have h_ibp_comb :
      ∫ σ in (0 : ℝ)..τ, p'' σ * z σ = ∫ σ in (0 : ℝ)..τ, p σ * iteratedDeriv 2 z σ := by
    have hb1 : p' τ * z τ - p' 0 * z 0 = 0 := by simp [p']
    have hb2 : p τ * deriv z τ - p 0 * deriv z 0 = 0 := by simp [p]
    linarith
  have hpoly_cont : Continuous (fun σ ↦ p σ * (F₀ + F₁ * σ)) :=
    hp_cont.mul (continuous_const.add (continuous_const.mul continuous_id))
  have hctrl_int :
      IntervalIntegrable (fun σ ↦ (τ - σ) ^ 2 * σ ^ 2 * α (t - τ + σ) * du (t - τ + σ))
        MeasureTheory.volume 0 τ := by
    have hpoly : Continuous (fun σ : ℝ ↦ (τ - σ) ^ 2 * σ ^ 2) := by fun_prop
    have hcont : ContinuousOn
        (fun σ ↦ (τ - σ) ^ 2 * σ ^ 2 * α (t - τ + σ) * du (t - τ + σ)) (Set.Icc 0 τ) :=
      (hpoly.continuousOn.mul hα).mul hdu
    exact (huIcc ▸ hcont).intervalIntegrable
  have h_split :
      ∫ σ in (0 : ℝ)..τ, p σ * iteratedDeriv 2 z σ =
        (∫ σ in (0 : ℝ)..τ, p σ * (F₀ + F₁ * σ)) +
          (1 / 2) *
            ∫ σ in (0 : ℝ)..τ,
              (τ - σ) ^ 2 * σ ^ 2 * α (t - τ + σ) * du (t - τ + σ) := by
    have hcongr :
        ∫ σ in (0 : ℝ)..τ, p σ * iteratedDeriv 2 z σ =
          ∫ σ in (0 : ℝ)..τ,
            (p σ * (F₀ + F₁ * σ) +
              (1 / 2) * ((τ - σ) ^ 2 * σ ^ 2 * α (t - τ + σ) * du (t - τ + σ))) :=
      intervalIntegral.integral_congr fun σ hσ ↦ by
        rw [hhomeo σ (huIcc ▸ hσ)]; dsimp [p]; ring
    rw [hcongr, intervalIntegral.integral_add (hpoly_cont.intervalIntegrable 0 τ)
      (hctrl_int.const_mul (1 / 2)), intervalIntegral.integral_const_mul]
  have hmoment : ∫ σ in (0 : ℝ)..τ, p σ * (F₀ + F₁ * σ) = (τ ^ 5 / 60) * (F₀ + F₁ * τ / 2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun σ _ ↦ hasDerivAt_ipdMomentAntideriv τ F₀ F₁ σ) (hpoly_cont.intervalIntegrable 0 τ)]
    ring
  unfold ipdEstimator
  change (60 / τ ^ 5) *
    ((∫ σ in (0 : ℝ)..τ, p'' σ * z σ) -
      (1 / 2) *
        ∫ σ in (0 : ℝ)..τ, (τ - σ) ^ 2 * σ ^ 2 * α (t - τ + σ) * du (t - τ + σ)) = _
  rw [h_ibp_comb, h_split, hmoment]
  have hcancel :
      (60 / τ ^ 5) *
          (((τ ^ 5 / 60) * (F₀ + F₁ * τ / 2) +
              (1 / 2) *
                ∫ σ in (0 : ℝ)..τ, (τ - σ) ^ 2 * σ ^ 2 * α (t - τ + σ) * du (t - τ + σ)) -
            (1 / 2) *
              ∫ σ in (0 : ℝ)..τ, (τ - σ) ^ 2 * σ ^ 2 * α (t - τ + σ) * du (t - τ + σ)) =
        (60 / τ ^ 5) * ((τ ^ 5 / 60) * (F₀ + F₁ * τ / 2)) := by
    ring
  rw [hcancel]
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ
  field_simp [hτ_ne]

/-- Exact recovery of a constant disturbance $F_0$ by `ipdEstimator` when $F_1 = 0$. -/
theorem ipdEstimator_exact_of_const_F {τ F₀ : ℝ} (hτ : 0 < τ) {α dy du : ℝ → ℝ} {t : ℝ}
    (hz : ∀ σ ∈ Set.Icc (0 : ℝ) τ, DifferentiableAt ℝ (fun s ↦ dy (t - τ + s)) σ)
    (hz' : ∀ σ ∈ Set.Icc (0 : ℝ) τ,
      DifferentiableAt ℝ (deriv (fun s ↦ dy (t - τ + s))) σ)
    (hα : ContinuousOn (fun σ ↦ α (t - τ + σ)) (Set.Icc 0 τ))
    (hdu : ContinuousOn (fun σ ↦ du (t - τ + σ)) (Set.Icc 0 τ))
    (hhomeo : ∀ σ ∈ Set.Icc (0 : ℝ) τ,
      iteratedDeriv 2 (fun s ↦ dy (t - τ + s)) σ = F₀ + α (t - τ + σ) * du (t - τ + σ)) :
    ipdEstimator τ α dy du t = F₀ := by
  have h := ipdEstimator_exact_of_affine_F (F₀ := F₀) (F₁ := 0) hτ hz hz' hα hdu
    (by simpa using hhomeo)
  simpa using h

end IPDController

end Papers.arxiv_2410_07040
