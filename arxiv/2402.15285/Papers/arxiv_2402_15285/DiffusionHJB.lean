module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Sommer, Robert Gruhlke, Max Kirstein,
   Martin Eigel, Claudia Schillings, "Generative Modelling with Tensor Train approximations of
   Hamilton--Jacobi--Bellman equations", arXiv:2402.15285 (v1),
   https://arxiv.org/abs/2402.15285v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15285.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reverse-Time Ornstein–Uhlenbeck Diffusion, Hopf–Cole HJB Equivalence, and LQR Analysis

Continuous-time PDE, optimal-control, and perturbation-sensitivity theory for `arXiv:2402.15285v1`
(*Generative Modelling with Tensor Train approximations of Hamilton--Jacobi--Bellman equations*,
David Sommer, Robert Gruhlke, Max Kirstein, Martin Eigel, and Claudia Schillings):
1. **Gibbs posterior & shift invariance**: `gibbsDensity`, positivity, $-\log \pi_\ast - \log Z =
   \Phi$, and spatial derivative shift-invariance (`gradVec_add_const`).
2. **Ornstein–Uhlenbeck Fokker–Planck & reverse continuity**: `SolvesOUFokkerPlanck`,
   `reverseDrift`, and continuity/Fokker–Planck PDE for $\rho_t(x) = \pi_{T-t}(x)$ across all
   $\lambda \in \mathbb{R}$ (`solvesReverseContinuity_of_solvesOUFokkerPlanck`).
3. **Hopf–Cole transformation**: `SolvesReverseHJB`, `SolvesShiftedHJB`, `laplacian_log_eq`,
   `solvesOUFokkerPlanck_iff_solvesReverseHJB`, score recovery, and $+ t d$ / $+ c$ shifts.
4. **LQR optimal control & Gaussian Riccati ODEs**: forward-LQR HJB time reversal, feedback
   optimality at $u(s) = -4 P_s x(s)$, `no_pure_quadratic_solvesShiftedHJB`, and
   `quadratic_add_scalar_solvesShiftedHJB_iff` with $c'_t = 2 \mathrm{tr}(P_t)$.
5. **Perturbation sensitivity**: `ouIsoVar`, positive probability-flow ODE eigenvalue with
   exponential perturbation growth, and negative homotopy Langevin eigenvalue.

## Main declarations

* `Papers.arxiv_2402_15285.gibbsDensity`, `Papers.arxiv_2402_15285.SolvesOUFokkerPlanck`,
  `Papers.arxiv_2402_15285.reverseDrift`,
  `Papers.arxiv_2402_15285.solvesReverseContinuity_of_solvesOUFokkerPlanck`.
* `Papers.arxiv_2402_15285.SolvesReverseHJB`, `Papers.arxiv_2402_15285.SolvesShiftedHJB`,
  `Papers.arxiv_2402_15285.laplacian_log_eq`,
  `Papers.arxiv_2402_15285.solvesOUFokkerPlanck_iff_solvesReverseHJB`.
* `Papers.arxiv_2402_15285.SolvesForwardLQRHJB`, `Papers.arxiv_2402_15285.detLQRCost`,
  `Papers.arxiv_2402_15285.no_pure_quadratic_solvesShiftedHJB`,
  `Papers.arxiv_2402_15285.quadratic_add_scalar_solvesShiftedHJB_iff`.
* `Papers.arxiv_2402_15285.ouIsoVar`, `Papers.arxiv_2402_15285.ouIsoDensity`,
  `Papers.arxiv_2402_15285.probFlow_drift_eigenvalue_pos`,
  `Papers.arxiv_2402_15285.probFlow_perturbation_exp_growth`,
  `Papers.arxiv_2402_15285.neg_gradVec_log_ouIsoDensity_pos_eigenvalue`,
  `Papers.arxiv_2402_15285.homotopyLangevin_drift_ouIsoDensity`,
  `Papers.arxiv_2402_15285.homotopyLangevin_perturbation_exp_decay`,
  `Papers.arxiv_2402_15285.langevin_drift_eigenvalue_neg`.

## Source correspondence

* `01_Introduction.tex` (`\eqref{eq:posterior}`), `02_diffusion_processes.tex`
  (`\eqref{eq:ornstein_fokker}`–`\eqref{eq:shifted_hjb}`), `05_Numerics.tex` (Section 5.3), and
  `08_Appendix.tex` of `arXiv:2402.15285v1`.

## Formalization Notes

* Homogeneous quadratic $v_t(x) = x^\intercal P_t x$ omits $\Delta v_t = 2 \mathrm{tr}(P_t)$ in
  `02_diffusion_processes.tex` (line 82) and `08_Appendix.tex` of
  `arXiv:2402.15285v1` (`no_pure_quadratic_solvesShiftedHJB`); $v_t(x) = x^\intercal P_t x + c_t$
  with $c'_t = 2 \mathrm{tr}(P_t)$ repairs the PDE (`quadratic_add_scalar_solvesShiftedHJB_iff`).
* In `05_Numerics.tex` (`\eqref{eq:homotopy_langevin}`, lines 309 and 316) of
  `arXiv:2402.15285v1`, $-\nabla \log \pi_{\max(T-\alpha(t),0)}$ equals
  $+\sigma_{\max(T-\alpha(t),0)}^{-2} I_d$ with positive eigenvalues
  (`neg_gradVec_log_ouIsoDensity_pos_eigenvalue`), whereas the intended homotopy Langevin drift
  $+\nabla \log \pi_{\max(T-\alpha(t),0)} = -\nabla v_{\max(T-\alpha(t),0)} =
  -\sigma_{\max(T-\alpha(t),0)}^{-2} I_d$ has uniformly negative eigenvalues $\le -c^{-1} < 0$ and
  contracts perturbations exponentially (`homotopyLangevin_drift_ouIsoDensity`,
  `homotopyLangevin_perturbation_exp_decay`).
-/

@[expose] public section

namespace Papers.arxiv_2402_15285

open Finset MeasureTheory
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise Topology

/-! ### 1. Gibbs Posterior Density and Additive Shift Invariance -/

section GibbsPosterior
variable {d : ℕ}

/-- Gibbs posterior Lebesgue density $\pi_\ast(y) = Z^{-1} \exp(-\Phi(y))$ on $\mathbb{R}^d$. -/
noncomputable def gibbsDensity (Z : ℝ) (Φ : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) : ℝ :=
  (1 / Z) * Real.exp (-Φ y)

theorem gibbsDensity_def (Z : ℝ) (Φ : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
    gibbsDensity Z Φ y = (1 / Z) * Real.exp (-Φ y) := rfl

/-- Strict positivity of `gibbsDensity Z Φ y` whenever $0 < Z$. -/
theorem gibbsDensity_pos {Z : ℝ} (hZ : 0 < Z) (Φ : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
    0 < gibbsDensity Z Φ y := mul_pos (one_div_pos.mpr hZ) (Real.exp_pos _)

/-- Subtracting $\log Z$ from $-\log \pi_\ast(y)$ recovers $\Phi(y)$ for $0 < Z$. -/
theorem neg_log_gibbsDensity_sub_log {Z : ℝ} (hZ : 0 < Z) (Φ : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
    -Real.log (gibbsDensity Z Φ y) - Real.log Z = Φ y := by
  rw [gibbsDensity_def, one_div, Real.log_mul (inv_ne_zero hZ.ne') (Real.exp_ne_zero _),
    Real.log_inv, Real.log_exp]; ring

/-- Functional form of `neg_log_gibbsDensity_sub_log` matching shifted HJB initial data. -/
theorem neg_log_gibbsDensity_sub_log_fun {Z : ℝ} (hZ : 0 < Z) (Φ : (Fin d → ℝ) → ℝ) :
    (fun y ↦ -Real.log (gibbsDensity Z Φ y) - Real.log Z) = Φ :=
  funext (neg_log_gibbsDensity_sub_log hZ Φ)

/-- Score shift-invariance: adding a spatial constant leaves `gradVec` unchanged. -/
@[simp] theorem gradVec_add_const (v : (Fin d → ℝ) → ℝ) (c : ℝ) (x : Fin d → ℝ) :
    gradVec (fun y ↦ v y + c) x = gradVec v x := by
  ext i; simp [gradVec_def, partialDeriv_def, deriv_add_const]

private lemma laplacian_add_const (v : (Fin d → ℝ) → ℝ) (c : ℝ) (x : Fin d → ℝ) :
    laplacian (fun y ↦ v y + c) x = laplacian v x := by
  rw [laplacian_def, laplacian_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [secondPartialDeriv_eq_deriv_deriv, secondPartialDeriv_eq_deriv_deriv]
  exact congrArg (fun f ↦ deriv f (x i)) (funext fun _ ↦ deriv_add_const c)

@[simp] theorem hjbLin_add_const (v : (Fin d → ℝ) → ℝ) (c : ℝ) (x : Fin d → ℝ) :
    hjbLin (fun y ↦ v y + c) x = hjbLin v x := by simp [hjbLin_def, laplacian_add_const]

@[simp] theorem hjbNonLin_add_const (v : (Fin d → ℝ) → ℝ) (c : ℝ) (x : Fin d → ℝ) :
    hjbNonLin (fun y ↦ v y + c) x = hjbNonLin v x := by simp [hjbNonLin_def]

end GibbsPosterior

/-! ### 2. Ornstein–Uhlenbeck Fokker–Planck PDE and Reverse-Time Continuity -/

section FokkerPlanckReverse
variable {d : ℕ}

/-- Forward Ornstein–Uhlenbeck Fokker–Planck PDE $\partial_t \pi_t = \Delta \pi_t +
x \cdot \nabla \pi_t + d \pi_t$ on $[0, T] \times \mathbb{R}^d$. -/
def SolvesOUFokkerPlanck (T : ℝ) (π : ℝ → (Fin d → ℝ) → ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T, ∀ x : Fin d → ℝ, HasDerivWithinAt (fun s ↦ π s x)
    (laplacian (π t) x + ⟪WithLp.toLp 2 x, gradVec (π t) x⟫_ℝ + (d : ℝ) * π t x) (Set.Icc 0 T) t

/-- Drift vector field $x + (2 - \lambda) \nabla \log \pi_{T - t}(x)$ of the $\lambda$-interpolated
reverse-time Ornstein–Uhlenbeck process. -/
noncomputable def reverseDrift (π : ℝ → (Fin d → ℝ) → ℝ) (T t lam : ℝ) (x : Fin d → ℝ) :
    Fin d → ℝ := fun i ↦ x i + (2 - lam) * (gradVec (fun y ↦ Real.log (π (T - t) y)) x).ofLp i

@[simp] theorem reverseDrift_apply (π : ℝ → (Fin d → ℝ) → ℝ) (T t lam : ℝ) (x : Fin d → ℝ)
    (i : Fin d) : reverseDrift π T t lam x i =
      x i + (2 - lam) * (gradVec (fun y ↦ Real.log (π (T - t) y)) x).ofLp i := rfl

private lemma hasDerivWithinAt_timeRev {T t : ℝ} {g : ℝ → ℝ} {g' : ℝ}
    (hg : HasDerivWithinAt g g' (Set.Icc 0 T) (T - t)) :
    HasDerivWithinAt (fun s ↦ g (T - s)) (-g') (Set.Icc 0 T) t := by
  have hsub : HasDerivWithinAt (fun s ↦ T - s) (-1) (Set.Icc 0 T) t := by
    simpa using ((hasDerivAt_const t T).fun_sub (hasDerivAt_id' t)).hasDerivWithinAt
  convert hg.comp t hsub (fun _ hs ↦ ⟨sub_nonneg.mpr hs.2, sub_le_self T hs.1⟩) using 1
  · rfl
  · ring

private lemma c2_log_jets {g : ℝ → ℝ} {a : ℝ} (hpos : ∀ s, 0 < g s) (hg : ContDiffAt ℝ 2 g a) :
    (deriv (fun u ↦ Real.log (g u)) =ᶠ[𝓝 a] fun s ↦ deriv g s / g s) ∧
      HasDerivAt g (deriv g a) a ∧ HasDerivAt (deriv g) (deriv (deriv g) a) a :=
  ⟨((hg.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by simp)).mono
      fun s hs ↦ deriv.log hs (hpos s).ne', (hg.differentiableAt (by simp)).hasDerivAt,
   ((hg.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt⟩

private lemma divergence_reverseDrift_mul {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (lam : ℝ)
    (hpos : ∀ y, 0 < f y)
    (hC2 : ∀ i, ContDiffAt ℝ 2 (fun s ↦ f (Function.update x i s)) (x i)) :
    divergence (fun y i ↦
        (y i + (2 - lam) * (gradVec (fun z ↦ Real.log (f z)) y).ofLp i) * f y) x =
      (d : ℝ) * f x + ⟪WithLp.toLp 2 x, gradVec f x⟫_ℝ + (2 - lam) * laplacian f x := by
  have hcoord : ∀ i : Fin d, partialDeriv i (fun y ↦
      (y i + (2 - lam) * (gradVec (fun z ↦ Real.log (f z)) y).ofLp i) * f y) x =
        f x + x i * partialDeriv i f x + (2 - lam) * secondPartialDeriv i f x := fun i ↦ by
    let g : ℝ → ℝ := fun s ↦ f (Function.update x i s)
    obtain ⟨hlog_ev, hg1, hg2⟩ :=
      c2_log_jets (g := g) (fun s ↦ hpos (Function.update x i s)) (hC2 i)
    have heq : (fun s ↦ (Function.update x i s i +
          (2 - lam) * (gradVec (fun z ↦ Real.log (f z)) (Function.update x i s)).ofLp i) *
          f (Function.update x i s)) =ᶠ[𝓝 (x i)] fun s ↦ s * g s + (2 - lam) * deriv g s := by
      refine hlog_ev.mono fun s hs ↦ ?_; dsimp only
      have hupd : (fun u ↦ Real.log (f (Function.update (Function.update x i s) i u))) =
          fun u ↦ Real.log (g u) := funext fun _ ↦ by rw [Function.update_idem]
      rw [gradVec_ofLp_apply, partialDeriv_def, Function.update_self, hupd, hs]
      have hne : g s ≠ 0 := (hpos (Function.update x i s)).ne'
      change (s + (2 - lam) * (deriv g s / g s)) * g s = s * g s + (2 - lam) * deriv g s
      field_simp [hne]
    have hmul : HasDerivAt (fun s ↦ s * g s) (f x + x i * partialDeriv i f x) (x i) := by
      simpa [g, partialDeriv_def] using (hasDerivAt_id' (x i)).fun_mul hg1
    rw [partialDeriv_def, heq.deriv_eq, secondPartialDeriv_eq_deriv_deriv]
    exact (hmul.fun_add (hg2.const_mul (2 - lam))).deriv
  rw [divergence_def, Finset.sum_congr rfl fun i _ ↦ hcoord i, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← inner_toLp_gradVec, ← Finset.mul_sum, ← laplacian_def]

/-- Reverse-time continuity / Fokker–Planck theorem: if $\pi$ is strictly positive, coordinatewise
$C^2$ in space, and solves `SolvesOUFokkerPlanck T π`, then for all $\lambda \in \mathbb{R}$,
$\rho_t(x) := \pi_{T - t}(x)$ satisfies $\rho_0 = \pi_T$, $\rho_T = \pi_0$, and $\partial_t \rho_t
= -\mathrm{div}(b^\lambda_t \rho_t) + (1 - \lambda) \Delta \rho_t$ on $[0, T] \times \mathbb{R}^d$.
-/
theorem solvesReverseContinuity_of_solvesOUFokkerPlanck {T : ℝ} {π : ℝ → (Fin d → ℝ) → ℝ}
    (lam : ℝ) (hpos : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 < π t x)
    (hC2 : ∀ t ∈ Set.Icc 0 T, ∀ x i, ContDiffAt ℝ 2 (fun s ↦ π t (Function.update x i s)) (x i))
    (hFP : SolvesOUFokkerPlanck T π) :
    let ρ : ℝ → (Fin d → ℝ) → ℝ := fun t x ↦ π (T - t) x
    ρ 0 = π T ∧ ρ T = π 0 ∧ ∀ t ∈ Set.Icc 0 T, ∀ x : Fin d → ℝ, HasDerivWithinAt (fun s ↦ ρ s x)
      (-divergence (fun y i ↦ reverseDrift π T t lam y i * ρ t y) x +
        (1 - lam) * laplacian (ρ t) x) (Set.Icc 0 T) t := by
  refine ⟨by ext x; simp, by ext x; simp, fun t ht x ↦ ?_⟩
  have hτ : T - t ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
  convert hasDerivWithinAt_timeRev (hFP (T - t) hτ x) using 1
  change -divergence (fun y i ↦
      (y i + (2 - lam) * (gradVec (fun z ↦ Real.log (π (T - t) z)) y).ofLp i) * π (T - t) y) x +
    (1 - lam) * laplacian (π (T - t)) x = _
  rw [divergence_reverseDrift_mul lam (hpos (T - t) hτ) (hC2 (T - t) hτ x)]; ring

end FokkerPlanckReverse

/-! ### 3. Hopf–Cole Transformation and Constant-Shift Equivalences -/

section HopfCole
variable {d : ℕ}

/-- Unshifted reverse-time HJB PDE $\partial_t v_t = \Delta v_t + x \cdot \nabla v_t -
\|\nabla v_t\|_2^2 - d$ on $[0, T] \times \mathbb{R}^d$. -/
def SolvesReverseHJB (T : ℝ) (v : ℝ → (Fin d → ℝ) → ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T, ∀ x : Fin d → ℝ,
    HasDerivWithinAt (fun s ↦ v s x) (hjbRhs (v t) x) (Set.Icc 0 T) t

/-- Constant-shifted HJB PDE $\partial_t v_t = \mathrm{Lin}(v_t) + \mathrm{NonLin}(v_t)$
on $[0, T] \times \mathbb{R}^d$. -/
def SolvesShiftedHJB (T : ℝ) (v : ℝ → (Fin d → ℝ) → ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T, ∀ x : Fin d → ℝ,
    HasDerivWithinAt (fun s ↦ v s x) (hjbLin (v t) x + hjbNonLin (v t) x) (Set.Icc 0 T) t

@[simp] theorem gradVec_neg (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    gradVec (fun y ↦ -f y) x = -gradVec f x := by
  ext i; simp [gradVec_def, partialDeriv_def, deriv.fun_neg]

private lemma laplacian_neg (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    laplacian (fun y ↦ -f y) x = -laplacian f x := by
  rw [laplacian_def, laplacian_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [secondPartialDeriv_eq_deriv_deriv, secondPartialDeriv_eq_deriv_deriv]
  have h1 : (deriv fun u : ℝ ↦ -f (Function.update x i u)) =
      fun u ↦ -deriv (fun s ↦ f (Function.update x i s)) u := funext fun _ ↦ deriv.fun_neg
  rw [h1, deriv.fun_neg]

/-- Score recovery from the negative log-density: $\nabla \log \pi_t = -\nabla(-\log \pi_t)$. -/
theorem gradVec_log_eq_neg_gradVec_neg_log (π : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    gradVec (fun y ↦ Real.log (π t y)) x = -gradVec (fun y ↦ -Real.log (π t y)) x := by
  rw [gradVec_neg, neg_neg]

private lemma partialDeriv_log_eq {i : Fin d} {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hne : f x ≠ 0) (hdiff : DifferentiableAt ℝ (fun s ↦ f (Function.update x i s)) (x i)) :
    partialDeriv i (fun y ↦ Real.log (f y)) x = partialDeriv i f x / f x := by
  rw [partialDeriv_def, partialDeriv_def]; simpa using deriv.log hdiff (by simpa using hne)

/-- Hopf–Cole Laplacian identity $\Delta \log f(x) = f(x)^{-1} \Delta f(x) -
\|\nabla \log f(x)\|_2^2$ for positive coordinatewise-$C^2$ $f$. -/
theorem laplacian_log_eq {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (hpos : ∀ y, 0 < f y)
    (hC2 : ∀ i, ContDiffAt ℝ 2 (fun s ↦ f (Function.update x i s)) (x i)) :
    laplacian (fun y ↦ Real.log (f y)) x =
      (1 / f x) * laplacian f x - ‖gradVec (fun y ↦ Real.log (f y)) x‖ ^ 2 := by
  have h2nd : ∀ i : Fin d, secondPartialDeriv i (fun y ↦ Real.log (f y)) x =
      secondPartialDeriv i f x / f x - partialDeriv i (fun y ↦ Real.log (f y)) x ^ 2 := fun i ↦ by
    let g : ℝ → ℝ := fun s ↦ f (Function.update x i s)
    obtain ⟨heq, hg1, hg2⟩ := c2_log_jets (g := g) (fun s ↦ hpos (Function.update x i s)) (hC2 i)
    have hne : f x ≠ 0 := (hpos x).ne'; have hgx : g (x i) = f x := by simp [g]
    rw [secondPartialDeriv_eq_deriv_deriv, heq.deriv_eq, (hg2.fun_div hg1 (hgx ▸ hne)).deriv, hgx,
      partialDeriv_log_eq hne hg1.differentiableAt, secondPartialDeriv_eq_deriv_deriv,
      partialDeriv_def]
    field_simp [hne]; dsimp [g]; ring
  rw [laplacian_def, Finset.sum_congr rfl fun i _ ↦ h2nd i, Finset.sum_sub_distrib,
    norm_gradVec_sq, laplacian_def, one_div, Finset.mul_sum]
  exact congrArg (· - _) (Finset.sum_congr rfl fun _ _ ↦ div_eq_inv_mul _ _)

private lemma hjbRhs_neg_log_eq {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (hpos : ∀ y, 0 < f y)
    (hC2 : ∀ i, ContDiffAt ℝ 2 (fun s ↦ f (Function.update x i s)) (x i)) :
    hjbRhs (fun y ↦ -Real.log (f y)) x =
      -(laplacian f x + ⟪WithLp.toLp 2 x, gradVec f x⟫_ℝ + (d : ℝ) * f x) / f x := by
  have hne : f x ≠ 0 := (hpos x).ne'
  have hgrad : gradVec (fun y ↦ Real.log (f y)) x = (f x)⁻¹ • gradVec f x := by
    ext i; simp [gradVec_def, partialDeriv_log_eq hne ((hC2 i).differentiableAt (by simp)),
      div_eq_inv_mul]
  rw [hjbRhs_def, hjbLin_def, hjbNonLin_def, hjbConst_apply, laplacian_neg,
    laplacian_log_eq hpos hC2, gradVec_neg, inner_neg_right, norm_neg, hgrad, inner_smul_right]
  field_simp [hne]; ring

/-- Full Hopf–Cole PDE equivalence: a strictly positive coordinatewise-$C^2$ density $\pi$
solves `SolvesOUFokkerPlanck T π` iff $v_t(x) := -\log \pi_t(x)$ solves `SolvesReverseHJB T v`. -/
theorem solvesOUFokkerPlanck_iff_solvesReverseHJB {T : ℝ} {π : ℝ → (Fin d → ℝ) → ℝ}
    (hpos : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 < π t x)
    (hC2 : ∀ t ∈ Set.Icc 0 T, ∀ x i, ContDiffAt ℝ 2 (fun s ↦ π t (Function.update x i s)) (x i)) :
    SolvesOUFokkerPlanck T π ↔ SolvesReverseHJB T (fun t x ↦ -Real.log (π t x)) := by
  refine ⟨fun hFP t ht x ↦ ?_, fun hHJB t ht x ↦ ?_⟩
  · have hlog := ((hFP t ht x).log (hpos t ht x).ne').fun_neg
    rwa [← neg_div, ← hjbRhs_neg_log_eq (hpos t ht) (hC2 t ht x)] at hlog
  · have heq : ∀ s ∈ Set.Icc 0 T, π s x = Real.exp (-(fun t y ↦ -Real.log (π t y)) s x) :=
      fun s hs ↦ by dsimp only; rw [neg_neg, Real.exp_log (hpos s hs x)]
    have hcongr := (hHJB t ht x).fun_neg.exp.congr heq (heq t ht); dsimp only at hcongr
    rwa [neg_neg, Real.exp_log (hpos t ht x), hjbRhs_neg_log_eq (hpos t ht) (hC2 t ht x),
      neg_div, neg_neg, mul_div_cancel₀ _ (hpos t ht x).ne'] at hcongr

/-- Constant-drift shift equivalence: `SolvesReverseHJB T v` iff $\bar{v}_t(x) := v_t(x) + t d$
solves `SolvesShiftedHJB T \bar{v}`. -/
theorem solvesReverseHJB_iff_solvesShiftedHJB_add_mul_dim {T : ℝ} (v : ℝ → (Fin d → ℝ) → ℝ) :
    SolvesReverseHJB T v ↔ SolvesShiftedHJB T (fun t x ↦ v t x + t * (d : ℝ)) := by
  have hlin : ∀ t, HasDerivWithinAt (fun s : ℝ ↦ s * (d : ℝ)) (d : ℝ) (Set.Icc 0 T) t :=
    fun t ↦ by simpa using ((hasDerivAt_id' t).mul_const (d : ℝ)).hasDerivWithinAt
  exact ⟨fun hv t ht x ↦ by
      simpa [hjbRhs_def, hjbLin_add_const, hjbNonLin_add_const] using (hv t ht x).fun_add (hlin t),
    fun hvbar t ht x ↦ by
      simpa [hjbRhs_def, hjbLin_add_const, hjbNonLin_add_const] using
        (hvbar t ht x).fun_sub (hlin t)⟩

/-- Additive constant shift equivalence on `SolvesShiftedHJB`. -/
theorem solvesShiftedHJB_iff_add_const {T : ℝ} (vbar : ℝ → (Fin d → ℝ) → ℝ) (c : ℝ) :
    SolvesShiftedHJB T vbar ↔ SolvesShiftedHJB T (fun t x ↦ vbar t x + c) :=
  ⟨fun hv t ht x ↦ by simpa [hjbLin_add_const, hjbNonLin_add_const] using (hv t ht x).add_const c,
   fun hvc t ht x ↦ by
     simpa [hjbLin_add_const, hjbNonLin_add_const] using (hvc t ht x).add_const (-c)⟩

/-- Combined Hopf–Cole and normalization-shift equivalence for Gibbs initial data
$\pi_0 = Z^{-1} \exp(-\Phi)$: $\tilde{v}_t(x) := -\log \pi_t(x) + t d - \log Z$ satisfies
`SolvesOUFokkerPlanck T π ↔ SolvesShiftedHJB T \tilde{v}`, $\tilde{v}_0 = \Phi$, and
$\nabla \log \pi_t(x) = -\nabla \tilde{v}_t(x)$. -/
theorem solvesOUFokkerPlanck_iff_solvesShiftedHJB_gibbs {T Z : ℝ} {Φ : (Fin d → ℝ) → ℝ}
    {π : ℝ → (Fin d → ℝ) → ℝ} (hZ : 0 < Z) (hπ0 : π 0 = gibbsDensity Z Φ)
    (hpos : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 < π t x)
    (hC2 : ∀ t ∈ Set.Icc 0 T, ∀ x i, ContDiffAt ℝ 2 (fun s ↦ π t (Function.update x i s)) (x i)) :
    let vtilde : ℝ → (Fin d → ℝ) → ℝ := fun t x ↦ -Real.log (π t x) + t * (d : ℝ) - Real.log Z
    (SolvesOUFokkerPlanck T π ↔ SolvesShiftedHJB T vtilde) ∧ vtilde 0 = Φ ∧
      ∀ t x, gradVec (fun y ↦ Real.log (π t y)) x = -gradVec (vtilde t) x := by
  refine ⟨?_, by ext x; simp [hπ0, neg_log_gibbsDensity_sub_log hZ], fun t x ↦ ?_⟩
  · rw [solvesOUFokkerPlanck_iff_solvesReverseHJB hpos hC2,
      solvesReverseHJB_iff_solvesShiftedHJB_add_mul_dim]
    simpa [sub_eq_add_neg] using
      solvesShiftedHJB_iff_add_const (fun t x ↦ -Real.log (π t x) + t * (d : ℝ)) (-Real.log Z)
  · have hshift : (fun y ↦ -Real.log (π t y) + t * (d : ℝ) - Real.log Z) =
        fun y ↦ -Real.log (π t y) + (t * (d : ℝ) - Real.log Z) := funext fun _ ↦ by ring
    change gradVec (fun y ↦ Real.log (π t y)) x =
      -gradVec (fun y ↦ -Real.log (π t y) + t * (d : ℝ) - Real.log Z) x
    rw [hshift, gradVec_add_const, gradVec_neg, neg_neg]

end HopfCole

/-! ### 4. Optimal Control LQR Perspective, Riccati Analysis, and Gaussian Ansatz Note -/

section OptimalControlRiccati
variable {d : ℕ}

/-- Finite-horizon forward stochastic LQR HJB PDE $\partial_t V = -x \cdot \nabla V +
\|\nabla V\|_2^2 - \Delta V$ on $[0, T] \times \mathbb{R}^d$. -/
def SolvesForwardLQRHJB (T : ℝ) (V : ℝ → (Fin d → ℝ) → ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T, ∀ x : Fin d → ℝ, HasDerivWithinAt (fun s ↦ V s x)
    (-⟪WithLp.toLp 2 x, gradVec (V t) x⟫_ℝ + ‖gradVec (V t) x‖ ^ 2 - laplacian (V t) x)
    (Set.Icc 0 T) t

/-- Time-reversal equivalence between forward stochastic LQR HJB with terminal cost $V(T, x) = E(x)$
and `SolvesShiftedHJB` for $\overleftarrow{V}(t, x) := V(T - t, x)$ with initial cost $E(x)$. -/
theorem solvesForwardLQRHJB_iff_solvesShiftedHJB_timeRev {T : ℝ} (V : ℝ → (Fin d → ℝ) → ℝ)
    (E : (Fin d → ℝ) → ℝ) :
    (SolvesForwardLQRHJB T V ∧ ∀ x, V T x = E x) ↔
      (SolvesShiftedHJB T (fun t x ↦ V (T - t) x) ∧ ∀ x, (fun t y ↦ V (T - t) y) 0 x = E x) := by
  refine and_congr ⟨fun hV t ht x ↦ ?_, fun hrev t ht x ↦ ?_⟩ (by simp)
  · convert hasDerivWithinAt_timeRev (hV (T - t) ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩ x)
      using 1
    rw [hjbLin_def, hjbNonLin_def]; ring
  · have h := hasDerivWithinAt_timeRev (g := fun s ↦ V (T - s) x)
      (hrev (T - t) ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩ x); dsimp only at h
    have hfn : (fun s ↦ V (T - (T - s)) x) = fun s ↦ V s x := funext fun _ ↦ by ring_nf
    have hpt : T - (T - t) = t := by ring
    rw [hfn, hpt, hjbLin_def, hjbNonLin_def] at h; convert h using 1; ring

/-- Deterministic finite-horizon LQR cost functional $J(t, x, u) = \int_t^T \frac{1}{4}
\|u(s)\|_2^2\,\mathrm{d}s + \frac{1}{2} x(T)^\intercal \Sigma^{-1} x(T)$. -/
noncomputable def detLQRCost (SigmaInv : Matrix (Fin d) (Fin d) ℝ) (t T : ℝ)
    (x u : ℝ → Fin d → ℝ) : ℝ :=
  (∫ s in t..T, (1 / 4 : ℝ) * ‖WithLp.toLp 2 (u s)‖ ^ 2) +
    (1 / 2 : ℝ) * (x T ⬝ᵥ (SigmaInv *ᵥ x T))

theorem detLQRCost_def (SigmaInv : Matrix (Fin d) (Fin d) ℝ) (t T : ℝ) (x u : ℝ → Fin d → ℝ) :
    detLQRCost SigmaInv t T x u = (∫ s in t..T, (1 / 4 : ℝ) * ‖WithLp.toLp 2 (u s)‖ ^ 2) +
      (1 / 2 : ℝ) * (x T ⬝ᵥ (SigmaInv *ᵥ x T)) := rfl

private lemma norm_toLp_sq (v : Fin d → ℝ) : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]

private lemma hasDerivWithinAt_quadForm {S : Set ℝ} {s : ℝ} {x : ℝ → Fin d → ℝ} {x' : Fin d → ℝ}
    {P : ℝ → Matrix (Fin d) (Fin d) ℝ} {P' : Matrix (Fin d) (Fin d) ℝ}
    (hx : HasDerivWithinAt x x' S s) (hP : HasDerivWithinAt P P' S s) :
    HasDerivWithinAt (fun r ↦ x r ⬝ᵥ (P r *ᵥ x r))
      (x' ⬝ᵥ (P s *ᵥ x s) + x s ⬝ᵥ (P' *ᵥ x s) + x s ⬝ᵥ (P s *ᵥ x')) S s := by
  have hx_i := hasDerivWithinAt_pi.mp hx
  have hP_ij := fun i j ↦ hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hP i) j
  have hfn : (fun r ↦ x r ⬝ᵥ (P r *ᵥ x r)) =
      fun r ↦ ∑ i : Fin d, ∑ j : Fin d, x r i * P r i j * x r j :=
    funext fun _ ↦ by simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [hfn]
  convert HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦
    ((hx_i i).fun_mul (hP_ij i j)).fun_mul (hx_i j) using 1
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_symm_mulVec {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    (v w : Fin d → ℝ) : v ⬝ᵥ (M *ᵥ w) = w ⬝ᵥ (M *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]

/-- Pointwise completion-of-squares derivative identity along trajectories $\dot{x} = x + u$ and
symmetric solutions of the backward Riccati ODE $\dot{P} = -2 P + 4 P^2$. -/
theorem lqr_completion_of_squares_hasDerivWithinAt {t T s : ℝ} {x u : ℝ → Fin d → ℝ}
    {P : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hx : HasDerivWithinAt x (x s + u s) (Set.Icc t T) s) (hPsym : (P s).IsSymm)
    (hPRicc : HasDerivWithinAt P (-(2 : ℝ) • P s + (4 : ℝ) • (P s * P s)) (Set.Icc t T) s) :
    HasDerivWithinAt (fun r ↦ x r ⬝ᵥ (P r *ᵥ x r))
      ((1 / 4 : ℝ) * ‖WithLp.toLp 2 (u s + (4 : ℝ) • (P s *ᵥ x s))‖ ^ 2 -
        (1 / 4 : ℝ) * ‖WithLp.toLp 2 (u s)‖ ^ 2) (Set.Icc t T) s := by
  convert hasDerivWithinAt_quadForm hx hPRicc using 1
  have h1 := dotProduct_symm_mulVec hPsym (x s) (x s + u s)
  have h2 : x s ⬝ᵥ ((P s * P s) *ᵥ x s) = (P s *ᵥ x s) ⬝ᵥ (P s *ᵥ x s) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_symm_mulVec hPsym]
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, h1, h2, add_dotProduct, norm_toLp_sq, norm_toLp_sq,
    add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul, smul_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm (P s *ᵥ x s) (u s)]; ring

/-- `derivWithin` form of the completion-of-squares identity on $[t, T]$ when $t < T$. -/
theorem lqr_completion_of_squares_derivWithin {t T s : ℝ} (htT : t < T)
    {x u : ℝ → Fin d → ℝ} {P : ℝ → Matrix (Fin d) (Fin d) ℝ} (hs : s ∈ Set.Icc t T)
    (hx : HasDerivWithinAt x (x s + u s) (Set.Icc t T) s) (hPsym : (P s).IsSymm)
    (hPRicc : HasDerivWithinAt P (-(2 : ℝ) • P s + (4 : ℝ) • (P s * P s)) (Set.Icc t T) s) :
    derivWithin (fun r ↦ x r ⬝ᵥ (P r *ᵥ x r)) (Set.Icc t T) s +
        (1 / 4 : ℝ) * ‖WithLp.toLp 2 (u s)‖ ^ 2 =
      (1 / 4 : ℝ) * ‖WithLp.toLp 2 (u s + (4 : ℝ) • (P s *ᵥ x s))‖ ^ 2 := by
  rw [(lqr_completion_of_squares_hasDerivWithinAt hx hPsym hPRicc).derivWithin
    (uniqueDiffOn_Icc htT s hs)]; ring

private lemma continuousOn_scaledNormSq {S : Set ℝ} {w : ℝ → Fin d → ℝ} (hw : ContinuousOn w S) :
    ContinuousOn (fun s ↦ (1 / 4 : ℝ) * ‖WithLp.toLp 2 (w s)‖ ^ 2) S := by
  simp only [norm_toLp_sq, dotProduct]
  exact continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun i _ ↦
    (continuousOn_pi.mp hw i).mul (continuousOn_pi.mp hw i))

/-- Deterministic LQR completion-of-squares identity and unique feedback optimality on $[t, T]$
($t < T$): `detLQRCost` equals $x_0^\intercal P_t x_0 + \int_t^T \frac{1}{4}
\|u(s) + 4 P_s x(s)\|_2^2\,\mathrm{d}s$, with minimum $x_0^\intercal P_t x_0$ attained uniquely at
$u(s) = -4 P_s x(s)$. -/
theorem detLQRCost_eq_quad_iff_feedback {t T : ℝ} (htT : t < T)
    {SigmaInv : Matrix (Fin d) (Fin d) ℝ} {x u : ℝ → Fin d → ℝ} {x₀ : Fin d → ℝ}
    {P : ℝ → Matrix (Fin d) (Fin d) ℝ} (hx0 : x t = x₀)
    (hx : ∀ s ∈ Set.Icc t T, HasDerivWithinAt x (x s + u s) (Set.Icc t T) s)
    (hu : ContinuousOn u (Set.Icc t T)) (hPsym : ∀ s ∈ Set.Icc t T, (P s).IsSymm)
    (hPRicc : ∀ s ∈ Set.Icc t T,
      HasDerivWithinAt P (-(2 : ℝ) • P s + (4 : ℝ) • (P s * P s)) (Set.Icc t T) s)
    (hPT : P T = (1 / 2 : ℝ) • SigmaInv) :
    detLQRCost SigmaInv t T x u = x₀ ⬝ᵥ (P t *ᵥ x₀) +
        ∫ s in t..T, (1 / 4 : ℝ) * ‖WithLp.toLp 2 (u s + (4 : ℝ) • (P s *ᵥ x s))‖ ^ 2 ∧
      x₀ ⬝ᵥ (P t *ᵥ x₀) ≤ detLQRCost SigmaInv t T x u ∧
      (detLQRCost SigmaInv t T x u = x₀ ⬝ᵥ (P t *ᵥ x₀) ↔
        ∀ s ∈ Set.Icc t T, u s = -(4 : ℝ) • (P s *ᵥ x s)) := by
  have hx_c : ContinuousOn x (Set.Icc t T) := fun s hs ↦ (hx s hs).continuousWithinAt
  have hP_c : ContinuousOn P (Set.Icc t T) := fun s hs ↦ (hPRicc s hs).continuousWithinAt
  have hw_c : ContinuousOn (fun s ↦ u s + (4 : ℝ) • (P s *ᵥ x s)) (Set.Icc t T) :=
    continuousOn_pi.mpr fun i ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      exact (continuousOn_pi.mp hu i).add (continuousOn_const.mul
        (continuousOn_finsetSum Finset.univ fun j _ ↦
          (continuousOn_pi.mp (continuousOn_pi.mp hP_c i) j).mul (continuousOn_pi.mp hx_c j)))
  let g : ℝ → ℝ := fun s ↦ (1 / 4 : ℝ) * ‖WithLp.toLp 2 (u s + (4 : ℝ) • (P s *ᵥ x s))‖ ^ 2
  have hf1_int := (continuousOn_scaledNormSq hu).intervalIntegrable_of_Icc (μ := volume) htT.le
  have hg_c : ContinuousOn g (Set.Icc t T) := continuousOn_scaledNormSq hw_c
  have hg_int := hg_c.intervalIntegrable_of_Icc (μ := volume) htT.le
  have hqd := fun s (hs : s ∈ Set.Icc t T) ↦
    lqr_completion_of_squares_hasDerivWithinAt (hx s hs) (hPsym s hs) (hPRicc s hs)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htT.le
    (fun s hs ↦ (hqd s hs).continuousWithinAt)
    (fun s hs ↦ (hqd s (Set.Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    (hg_int.sub hf1_int)
  rw [intervalIntegral.integral_sub hg_int hf1_int, hPT, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, hx0] at hftc
  have hident : detLQRCost SigmaInv t T x u = x₀ ⬝ᵥ (P t *ᵥ x₀) + ∫ s in t..T, g s := by
    rw [detLQRCost_def]; linarith
  have hg_nn : ∀ s, 0 ≤ g s := fun _ ↦ by positivity
  have hint_nn : 0 ≤ ∫ s in t..T, g s := intervalIntegral.integral_nonneg_of_forall htT.le hg_nn
  refine ⟨hident, by linarith, ⟨fun heq s hs ↦ ?_, fun hfb ↦ ?_⟩⟩
  · have hgs0 : g s = 0 := by
      by_contra hne
      exact (intervalIntegral.integral_pos htT hg_c (fun r _ ↦ hg_nn r)
        ⟨s, hs, lt_of_le_of_ne (hg_nn s) (Ne.symm hne)⟩).ne' (by linarith)
    have hsq : ‖WithLp.toLp 2 (u s + (4 : ℝ) • (P s *ᵥ x s))‖ ^ 2 = 0 := by
      dsimp only [g] at hgs0; linarith
    have h0 := congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    ext i; have hi := congr_fun h0 i
    simp only [WithLp.ofLp_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    linarith
  · have hzero : Set.EqOn g 0 (Set.Icc t T) := fun s hs ↦ by simp [g, hfb s hs]
    have hint0 : ∫ s in t..T, g s = 0 := by
      rw [intervalIntegral.integral_congr (Set.uIcc_of_le htT.le ▸ hzero)]; simp
    linarith

private lemma partialDeriv_quadForm (M : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (i : Fin d) :
    partialDeriv i (fun y ↦ y ⬝ᵥ (M *ᵥ y)) x = (M *ᵥ x) i + (Mᵀ *ᵥ x) i := by
  have h := hasDerivWithinAt_quadForm (S := Set.univ) (hasDerivAt_update x i (x i)).hasDerivWithinAt
    (hasDerivAt_const (x i) M).hasDerivWithinAt
  rw [hasDerivWithinAt_univ, Function.update_eq_self] at h
  rw [partialDeriv_def, h.deriv]; simp [Matrix.mulVec, dotProduct_comm]; rfl

private lemma laplacian_quadForm (M : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    laplacian (fun y ↦ y ⬝ᵥ (M *ᵥ y)) x = 2 * M.trace := by
  have h2nd : ∀ i : Fin d, secondPartialDeriv i (fun y ↦ y ⬝ᵥ (M *ᵥ y)) x = 2 * M i i := fun i ↦ by
    have hupd := hasDerivAt_pi.mp (hasDerivAt_update x i (x i))
    have hd : ∀ A : Matrix (Fin d) (Fin d) ℝ,
        HasDerivAt (fun s ↦ (A *ᵥ Function.update x i s) i) (A i i) (x i) := fun A ↦ by
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using HasDerivAt.fun_sum
        (u := Finset.univ) fun k _ ↦ (hupd k).const_mul (A i k)
    have hfn : (fun s ↦ partialDeriv i (fun y ↦ y ⬝ᵥ (M *ᵥ y)) (Function.update x i s)) =
        fun s ↦ (M *ᵥ Function.update x i s) i + (Mᵀ *ᵥ Function.update x i s) i :=
      funext fun _ ↦ partialDeriv_quadForm M _ i
    rw [secondPartialDeriv_def, partialDeriv_def, hfn, ((hd M).fun_add (hd Mᵀ)).deriv]
    simp [two_mul]
  rw [laplacian_def, Finset.sum_congr rfl fun i _ ↦ h2nd i, ← Finset.mul_sum, Matrix.trace]; rfl

/-- Spatial gradient of the repaired Gaussian ansatz $v_t(x) = x^\intercal P_t x + c_t$ equals
$2 P_t x$ whenever $P_t$ is symmetric. -/
theorem gradVec_quadratic_add_scalar_ofLp {P : ℝ → Matrix (Fin d) (Fin d) ℝ} (c : ℝ → ℝ)
    {t : ℝ} (hPsym : (P t).IsSymm) (x : Fin d → ℝ) :
    (gradVec (fun y ↦ y ⬝ᵥ (P t *ᵥ y) + c t) x).ofLp = (2 : ℝ) • (P t *ᵥ x) := by
  rw [gradVec_add_const]; ext i
  rw [gradVec_ofLp_apply, partialDeriv_quadForm, hPsym.eq, Pi.smul_apply, smul_eq_mul, two_mul]

private lemma hjbLin_add_hjbNonLin_quadForm_add_const {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    (c : ℝ) (x : Fin d → ℝ) :
    hjbLin (fun y ↦ y ⬝ᵥ (M *ᵥ y) + c) x + hjbNonLin (fun y ↦ y ⬝ᵥ (M *ᵥ y) + c) x =
      x ⬝ᵥ (((2 : ℝ) • M - (4 : ℝ) • (M * M)) *ᵥ x) + 2 * M.trace := by
  have hgrad : gradVec (fun y ↦ y ⬝ᵥ (M *ᵥ y)) x = WithLp.toLp 2 ((2 : ℝ) • (M *ᵥ x)) := by
    ext i; simpa using congr_fun
      (gradVec_quadratic_add_scalar_ofLp (P := fun _ ↦ M) (fun _ ↦ 0) (t := 0) hM x) i
  have hinner : ⟪WithLp.toLp 2 x, gradVec (fun y ↦ y ⬝ᵥ (M *ᵥ y)) x⟫_ℝ = 2 * (x ⬝ᵥ (M *ᵥ x)) := by
    rw [hgrad, PiLp.inner_apply]; simp only [Pi.smul_apply, RCLike.inner_apply, conj_trivial,
      smul_eq_mul, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsq : ‖gradVec (fun y ↦ y ⬝ᵥ (M *ᵥ y)) x‖ ^ 2 = 4 * (x ⬝ᵥ ((M * M) *ᵥ x)) := by
    rw [hgrad, norm_toLp_sq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← Matrix.mulVec_mulVec, dotProduct_symm_mulVec hM]; ring
  rw [hjbLin_add_const, hjbNonLin_add_const, hjbLin_def, hjbNonLin_def, laplacian_quadForm,
    hinner, hsq, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

/-- Counterexample refuting the pure homogeneous quadratic ansatz for `SolvesShiftedHJB`: for
$d \ge 1$, $0 < T$, and positive definite $\Sigma^{-1}$, there exists no differentiable matrix
trajectory $P$ on $[0, T]$ with $P_0 = \frac{1}{2} \Sigma^{-1}$ (or $P_0 = \Sigma^{-1}$) such
that $v_t(x) = x^\intercal P_t x$ solves `SolvesShiftedHJB T v`. -/
theorem no_pure_quadratic_solvesShiftedHJB (hd : 0 < d) {T : ℝ} (hT : 0 < T)
    {SigmaInv : Matrix (Fin d) (Fin d) ℝ} (hSigma : SigmaInv.PosDef) :
    ¬ ∃ P : ℝ → Matrix (Fin d) (Fin d) ℝ,
      DifferentiableOn ℝ P (Set.Icc 0 T) ∧ (P 0 = (1 / 2 : ℝ) • SigmaInv ∨ P 0 = SigmaInv) ∧
        SolvesShiftedHJB T (fun t x ↦ x ⬝ᵥ (P t *ᵥ x)) := by
  rintro ⟨P, -, hP0_cases, hsol⟩
  have htr_sig : 0 < SigmaInv.trace :=
    Finset.sum_pos (fun _ _ ↦ hSigma.diag_pos) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have htr_pos : 0 < (P 0).trace := by
    rcases hP0_cases with h | h <;> rw [h]
    · rw [Matrix.trace_smul, smul_eq_mul]; positivity
    · exact htr_sig
  have ht0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hd_zero : HasDerivWithinAt (fun s ↦ (0 : Fin d → ℝ) ⬝ᵥ (P s *ᵥ 0)) 0 (Set.Icc 0 T) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt
  have heq := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc hT 0 ht0) hd_zero (hsol 0 ht0 0)
  have hgrad0 : gradVec (fun y ↦ y ⬝ᵥ (P 0 *ᵥ y)) 0 = 0 := by
    ext i; simp [gradVec_def, partialDeriv_quadForm]
  rw [hjbLin_def, hjbNonLin_def, laplacian_quadForm, hgrad0, inner_zero_right, norm_zero] at heq
  linarith

private lemma eq_zero_of_isSymm_of_quadForm_eq_zero {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsSymm) (hq : ∀ x : Fin d → ℝ, x ⬝ᵥ (S *ᵥ x) = 0) : S = 0 := by
  ext i j; let ei : Fin d → ℝ := Pi.single i 1; let ej : Fin d → ℝ := Pi.single j 1
  have h1 : ei ⬝ᵥ (S *ᵥ ei) = 0 := hq ei; have h2 : ej ⬝ᵥ (S *ᵥ ej) = 0 := hq ej
  have h12 : (ei + ej) ⬝ᵥ (S *ᵥ (ei + ej)) = 0 := hq (ei + ej)
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add] at h12
  have heij : ei ⬝ᵥ (S *ᵥ ej) = S i j := by simp [ei, ej]
  have heji : ej ⬝ᵥ (S *ᵥ ei) = S i j := by simpa [ei, ej] using hS.apply i j
  change S i j = 0; linarith

/-- Sharp repaired Gaussian HJB characterization: for $0 < T$, symmetric differentiable
$P : \mathbb{R} \to \mathrm{Matrix}\,(\mathrm{Fin}\,d)\,(\mathrm{Fin}\,d)\,\mathbb{R}$, and
differentiable $c : \mathbb{R} \to \mathbb{R}$ on $[0, T]$, $v_t(x) := x^\intercal P_t x + c_t$
solves `SolvesShiftedHJB T v` if and only if $P'_t = 2 P_t - 4 P_t^2$ and
$c'_t = 2 \mathrm{tr}(P_t)$ on $[0, T]$. -/
theorem quadratic_add_scalar_solvesShiftedHJB_iff {T : ℝ} (hT : 0 < T)
    {P : ℝ → Matrix (Fin d) (Fin d) ℝ} {c : ℝ → ℝ}
    (hPsym : ∀ t ∈ Set.Icc 0 T, (P t).IsSymm) (hPdiff : DifferentiableOn ℝ P (Set.Icc 0 T))
    (hcdiff : DifferentiableOn ℝ c (Set.Icc 0 T)) :
    SolvesShiftedHJB T (fun t x ↦ x ⬝ᵥ (P t *ᵥ x) + c t) ↔
      ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt P ((2 : ℝ) • P t - (4 : ℝ) • (P t * P t)) (Set.Icc 0 T) t ∧
          HasDerivWithinAt c (2 * (P t).trace) (Set.Icc 0 T) t := by
  refine ⟨fun hsol t ht ↦ ?_, fun hode t ht x ↦ ?_⟩
  · let M : Matrix (Fin d) (Fin d) ℝ := derivWithin P (Set.Icc 0 T) t
    let c' : ℝ := derivWithin c (Set.Icc 0 T) t
    have hPM : HasDerivWithinAt P M (Set.Icc 0 T) t := (hPdiff t ht).hasDerivWithinAt
    have hcc : HasDerivWithinAt c c' (Set.Icc 0 T) t := (hcdiff t ht).hasDerivWithinAt
    have hMsym : M.IsSymm := by
      ext i j; have hPij := fun k l ↦ hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hPM k) l
      have heq_on : Set.EqOn (fun s ↦ P s j i) (fun s ↦ P s i j) (Set.Icc 0 T) :=
        fun s hs ↦ (hPsym s hs).apply i j
      exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc hT t ht) (hPij j i)
        ((hPij i j).congr heq_on (heq_on ht))
    have hpoly : ∀ x : Fin d → ℝ, x ⬝ᵥ (M *ᵥ x) + c' =
        x ⬝ᵥ (((2 : ℝ) • P t - (4 : ℝ) • (P t * P t)) *ᵥ x) + 2 * (P t).trace := fun x ↦ by
      have hq : HasDerivWithinAt (fun s ↦ x ⬝ᵥ (P s *ᵥ x)) (x ⬝ᵥ (M *ᵥ x)) (Set.Icc 0 T) t := by
        simpa using hasDerivWithinAt_quadForm (hasDerivAt_const t x).hasDerivWithinAt hPM
      have hd2 := hsol t ht x
      rw [hjbLin_add_hjbNonLin_quadForm_add_const (hPsym t ht) (c t) x] at hd2
      exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc hT t ht) (hq.fun_add hcc) hd2
    have hc_eq : c' = 2 * (P t).trace := by simpa using hpoly 0
    let R : Matrix (Fin d) (Fin d) ℝ := (2 : ℝ) • P t - (4 : ℝ) • (P t * P t)
    have hRsym : R.IsSymm := by
      change Rᵀ = R; simp only [R, Matrix.transpose_sub, Matrix.transpose_smul,
        Matrix.transpose_mul, (hPsym t ht).eq]
    have hdiff_zero : ∀ x : Fin d → ℝ, x ⬝ᵥ ((M - R) *ᵥ x) = 0 := fun x ↦ by
      have hx := hpoly x; rw [hc_eq] at hx
      rw [Matrix.sub_mulVec, dotProduct_sub]; dsimp [R]; linarith
    have hMR : M = R := sub_eq_zero.mp
      (eq_zero_of_isSymm_of_quadForm_eq_zero (hMsym.sub hRsym) hdiff_zero)
    rw [hMR] at hPM; rw [hc_eq] at hcc; exact ⟨hPM, hcc⟩
  · obtain ⟨hP', hc'⟩ := hode t ht
    have hq : HasDerivWithinAt (fun s ↦ x ⬝ᵥ (P s *ᵥ x))
        (x ⬝ᵥ (((2 : ℝ) • P t - (4 : ℝ) • (P t * P t)) *ᵥ x)) (Set.Icc 0 T) t := by
      simpa using hasDerivWithinAt_quadForm (hasDerivAt_const t x).hasDerivWithinAt hP'
    rw [hjbLin_add_hjbNonLin_quadForm_add_const (hPsym t ht) (c t) x]; exact hq.fun_add hc'

/-- Exact linear generative reverse-SDE drift $(I_d - 4 P_s) y$ at $\lambda = 0$ for a Gaussian
marginal $\log \pi_{T - s}(z) = -(z^\intercal P_s z + c_s)$ with symmetric $P_s$. -/
theorem reverseDrift_gaussian_zero_eq {π : ℝ → (Fin d → ℝ) → ℝ}
    {P : ℝ → Matrix (Fin d) (Fin d) ℝ} {c : ℝ → ℝ} {T s : ℝ} (hPsym : (P s).IsSymm)
    (hlog : ∀ z : Fin d → ℝ, Real.log (π (T - s) z) = -(z ⬝ᵥ (P s *ᵥ z) + c s))
    (y : Fin d → ℝ) :
    reverseDrift π T s 0 y = ((1 : Matrix (Fin d) (Fin d) ℝ) - (4 : ℝ) • P s) *ᵥ y := by
  ext i; rw [reverseDrift_apply, funext hlog, gradVec_neg, WithLp.ofLp_neg, Pi.neg_apply,
    congr_fun (gradVec_quadratic_add_scalar_ofLp c hPsym y) i, Pi.smul_apply, smul_eq_mul,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]; ring

end OptimalControlRiccati

/-! ### 5. Perturbation Sensitivity of Isotropic Reverse Flows vs. Homotopy Langevin -/

section PerturbationSensitivity

/-- Isotropic Ornstein–Uhlenbeck variance scalar $\sigma_t^2 = 1 + (c - 1) e^{-2 t}$. -/
noncomputable def ouIsoVar (c t : ℝ) : ℝ := 1 + (c - 1) * Real.exp (-2 * t)

theorem ouIsoVar_def (c t : ℝ) : ouIsoVar c t = 1 + (c - 1) * Real.exp (-2 * t) := rfl

@[simp] theorem ouIsoVar_zero (c : ℝ) : ouIsoVar c 0 = c := by simp [ouIsoVar_def]

/-- For $1 < c$, the isotropic Ornstein–Uhlenbeck variance satisfies $1 < \sigma_t^2$. -/
theorem ouIsoVar_gt_one {c : ℝ} (hc : 1 < c) (t : ℝ) : 1 < ouIsoVar c t := by
  rw [ouIsoVar_def, lt_add_iff_pos_right]; exact mul_pos (sub_pos.mpr hc) (Real.exp_pos _)

/-- Strict positivity of `ouIsoVar c t` for $1 < c$. -/
theorem ouIsoVar_pos {c : ℝ} (hc : 1 < c) (t : ℝ) : 0 < ouIsoVar c t :=
  lt_trans zero_lt_one (ouIsoVar_gt_one hc t)

/-- Probability-flow ODE ($\lambda = 1$) linear drift eigenvalue $1 - \sigma_{T - t}^{-2} > 0$
whenever $1 < c$. -/
theorem probFlow_drift_eigenvalue_pos {c : ℝ} (hc : 1 < c) (T t : ℝ) :
    0 < 1 - (ouIsoVar c (T - t))⁻¹ :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ (ouIsoVar_gt_one hc (T - t)))

/-- Exponential growth of initial perturbations along solutions of the isotropic linear
probability-flow ODE $\dot{y}_s = (1 - \sigma_{T - s}^{-2}) y_s$ on $[0, T]$ for $1 < c$. -/
theorem probFlow_perturbation_exp_growth {d : ℕ} {c T t : ℝ} (hc : 1 < c) (ht : t ∈ Set.Icc 0 T)
    {y₁ y₂ : ℝ → Fin d → ℝ}
    (hy₁ : ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt y₁ ((1 - (ouIsoVar c (T - s))⁻¹) • y₁ s) (Set.Icc 0 T) s)
    (hy₂ : ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt y₂ ((1 - (ouIsoVar c (T - s))⁻¹) • y₂ s) (Set.Icc 0 T) s) :
    0 < 1 - (ouIsoVar c T)⁻¹ ∧
      Real.exp ((1 - (ouIsoVar c T)⁻¹) * t) * ‖WithLp.toLp 2 (y₁ 0 - y₂ 0)‖ ≤
        ‖WithLp.toLp 2 (y₁ t - y₂ t)‖ := by
  let μ : ℝ := 1 - (ouIsoVar c T)⁻¹
  refine ⟨by simpa [μ] using probFlow_drift_eigenvalue_pos hc T 0, ?_⟩
  let δ : ℝ → Fin d → ℝ := fun s ↦ y₁ s - y₂ s
  have hcoord : ∀ i : Fin d, (δ 0 i) ^ 2 ≤ Real.exp (-(2 * μ * t)) * (δ t i) ^ 2 := fun i ↦ by
    let gi : ℝ → ℝ := fun s ↦ Real.exp (-(2 * μ * s)) * (δ s i) ^ 2
    have hgi_d : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt gi
        (Real.exp (-(2 * μ * s)) * (2 * ((1 - (ouIsoVar c (T - s))⁻¹) - μ) * (δ s i) ^ 2))
        (Set.Icc 0 T) s := fun s hs ↦ by
      have hi : HasDerivWithinAt (fun u ↦ δ u i)
          ((1 - (ouIsoVar c (T - s))⁻¹) * δ s i) (Set.Icc 0 T) s := by
        simpa [δ, mul_sub] using hasDerivWithinAt_pi.mp ((hy₁ s hs).fun_sub (hy₂ s hs)) i
      have hexp : HasDerivWithinAt (fun u ↦ Real.exp (-(2 * μ * u)))
          (Real.exp (-(2 * μ * s)) * (-(2 * μ))) (Set.Icc 0 T) s := by
        simpa using (((hasDerivAt_id' s).const_mul (2 * μ)).fun_neg).exp.hasDerivWithinAt
      convert hexp.fun_mul (hi.pow 2) using 1; simp [pow_one]; ring
    have hgi_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ Real.exp (-(2 * μ * s)) *
        (2 * ((1 - (ouIsoVar c (T - s))⁻¹) - μ) * (δ s i) ^ 2) := fun s hs ↦ by
      have hexp_le : -2 * T ≤ -2 * (T - s) := by linarith [hs.1]
      have hmul_le := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (sub_pos.mpr hc).le
      have hvar_le : ouIsoVar c T ≤ ouIsoVar c (T - s) := by
        rw [ouIsoVar_def, ouIsoVar_def]; linarith
      have hinv_le := inv_anti₀ (ouIsoVar_pos hc T) hvar_le
      have hr_ge : 0 ≤ (1 - (ouIsoVar c (T - s))⁻¹) - μ := by dsimp [μ]; linarith
      positivity
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (fun s hs ↦ (hgi_d s hs).continuousWithinAt)
      (fun s hs ↦ (hgi_d s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ hgi_nn s (interior_subset hs))
    simpa [gi] using hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have hsum := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hcoord i) (Real.exp_pos (2 * μ * t)).le
  rw [← Finset.mul_sum, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hsum
  have hsq : ∀ u, (∑ i : Fin d, (δ u i) ^ 2) = ‖WithLp.toLp 2 (δ u)‖ * ‖WithLp.toLp 2 (δ u)‖ :=
    fun u ↦ by rw [← sq, norm_toLp_sq, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ sq _
  have hexp2 : Real.exp (2 * μ * t) = Real.exp (μ * t) * Real.exp (μ * t) := by
    rw [← Real.exp_add]; ring_nf
  rw [hsq 0, hsq t, hexp2] at hsum
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by linarith)

/-- Homotopy Langevin score-gradient drift eigenvalue $-\sigma_{\max(T - \alpha(t), 0)}^{-2}$ is
strictly negative for every time-dilation schedule $\alpha : \mathbb{R} \to \mathbb{R}$ whenever
$1 < c$. -/
theorem langevin_drift_eigenvalue_neg {c : ℝ} (hc : 1 < c) (T : ℝ) (α : ℝ → ℝ) (t : ℝ) :
    -(ouIsoVar c (max (T - α t) 0))⁻¹ < 0 :=
  neg_lt_zero.mpr (inv_pos.mpr (ouIsoVar_pos hc (max (T - α t) 0)))

/-- Normalized $d$-dimensional isotropic Gaussian Ornstein–Uhlenbeck density
$\pi_s(x) = (2\pi \sigma_s^2)^{-d/2} \exp\bigl(-\frac{1}{2}\sigma_s^{-2} \|x\|_2^2\bigr)$ with
$\sigma_s^2 = \mathrm{ouIsoVar}\,c\,s$. -/
noncomputable def ouIsoDensity (d : ℕ) (c s : ℝ) (x : Fin d → ℝ) : ℝ :=
  gibbsDensity (Real.sqrt (2 * Real.pi * ouIsoVar c s) ^ d)
    (fun y : Fin d → ℝ ↦ ((1 / 2 : ℝ) * (ouIsoVar c s)⁻¹) * ∑ i : Fin d, y i ^ 2) x

theorem ouIsoDensity_def (d : ℕ) (c s : ℝ) (x : Fin d → ℝ) :
    ouIsoDensity d c s x =
      gibbsDensity (Real.sqrt (2 * Real.pi * ouIsoVar c s) ^ d)
        (fun y : Fin d → ℝ ↦ ((1 / 2 : ℝ) * (ouIsoVar c s)⁻¹) * ∑ i : Fin d, y i ^ 2) x := rfl

private lemma ouIsoNormConst_pos (d : ℕ) {c : ℝ} (hc : 1 < c) (s : ℝ) :
    0 < Real.sqrt (2 * Real.pi * ouIsoVar c s) ^ d :=
  pow_pos (Real.sqrt_pos.mpr (mul_pos (mul_pos zero_lt_two Real.pi_pos) (ouIsoVar_pos hc s))) d

/-- Strict positivity of `ouIsoDensity d c s x` whenever $1 < c$. -/
theorem ouIsoDensity_pos (d : ℕ) {c : ℝ} (hc : 1 < c) (s : ℝ) (x : Fin d → ℝ) :
    0 < ouIsoDensity d c s x :=
  gibbsDensity_pos (ouIsoNormConst_pos d hc s) _ x

/-- Upper bound $\mathrm{ouIsoVar}\,c\,s \le c$ for $1 < c$ and $0 \le s$. -/
theorem ouIsoVar_le_of_nonneg {c s : ℝ} (hc : 1 < c) (hs : 0 ≤ s) : ouIsoVar c s ≤ c := by
  have hexp : Real.exp (-2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hmul : (c - 1) * Real.exp (-2 * s) ≤ (c - 1) * 1 :=
    mul_le_mul_of_nonneg_left hexp (sub_pos.mpr hc).le
  rw [ouIsoVar_def]; linarith

/-- Spatial gradient $\nabla(-\log \pi_s)(x) = \sigma_s^{-2} x$ of the negative log-density of
`ouIsoDensity` for $1 < c$. -/
theorem gradVec_neg_log_ouIsoDensity_ofLp {d : ℕ} {c : ℝ} (hc : 1 < c) (s : ℝ) (x : Fin d → ℝ) :
    (gradVec (fun y ↦ -Real.log (ouIsoDensity d c s y)) x).ofLp = (ouIsoVar c s)⁻¹ • x := by
  let Z := Real.sqrt (2 * Real.pi * ouIsoVar c s) ^ d
  let M : Matrix (Fin d) (Fin d) ℝ :=
    ((1 / 2 : ℝ) * (ouIsoVar c s)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hlog : (fun y : Fin d → ℝ ↦ -Real.log (ouIsoDensity d c s y)) =
      fun y ↦ y ⬝ᵥ (M *ᵥ y) + Real.log Z := by
    ext y
    have hgibbs := neg_log_gibbsDensity_sub_log (ouIsoNormConst_pos d hc s)
      (fun z : Fin d → ℝ ↦ ((1 / 2 : ℝ) * (ouIsoVar c s)⁻¹) * ∑ i : Fin d, z i ^ 2) y
    have hquad : y ⬝ᵥ (M *ᵥ y) = ((1 / 2 : ℝ) * (ouIsoVar c s)⁻¹) * ∑ i : Fin d, y i ^ 2 := by
      simp only [M, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [ouIsoDensity_def, hquad]; linarith
  have hsymm : M.IsSymm := by change Mᵀ = M; simp [M, Matrix.transpose_smul]
  rw [hlog, gradVec_quadratic_add_scalar_ofLp (P := fun _ : ℝ ↦ M) (c := fun _ : ℝ ↦ Real.log Z)
    (t := (0 : ℝ)) hsymm x]
  ext i; simp only [M, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]; ring

/-- Score gradient $\nabla \log \pi_s(x) = -\sigma_s^{-2} x$ of `ouIsoDensity` for $1 < c$. -/
theorem gradVec_log_ouIsoDensity_ofLp {d : ℕ} {c : ℝ} (hc : 1 < c) (s : ℝ) (x : Fin d → ℝ) :
    (gradVec (fun y ↦ Real.log (ouIsoDensity d c s y)) x).ofLp = -(ouIsoVar c s)⁻¹ • x := by
  rw [gradVec_log_eq_neg_gradVec_neg_log (ouIsoDensity d c) s x, WithLp.ofLp_neg,
    gradVec_neg_log_ouIsoDensity_ofLp hc s x]
  ext i; simp

/-- Isotropic Gaussian reverse-time drift identity
$x + (2 - \lambda)\nabla \log \pi_{T - t}(x) = (1 - (2 - \lambda)\sigma_{T - t}^{-2}) x$. -/
theorem reverseDrift_ouIsoDensity {d : ℕ} {c : ℝ} (hc : 1 < c) (T t lam : ℝ) (x : Fin d → ℝ) :
    reverseDrift (ouIsoDensity d c) T t lam x =
      (1 - (2 - lam) * (ouIsoVar c (T - t))⁻¹) • x := by
  ext i
  have hsc := congr_fun (gradVec_log_ouIsoDensity_ofLp (d := d) hc (T - t) x) i
  rw [reverseDrift_apply, hsc]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Sign-and-inverse discrepancy witness on the literal expression
$-\nabla \log \pi_{\max(T - \alpha(t), 0)}$: for $1 < c$, the negated score equals
$+\sigma_{\max(T - \alpha(t), 0)}^{-2} x$ with strictly positive eigenvalue
$\sigma_{\max(T - \alpha(t), 0)}^{-2} > 0$, and at $s = 0$ its scalar factor $c^{-1}$ differs from
both $-c$ and $c$. -/
theorem neg_gradVec_log_ouIsoDensity_pos_eigenvalue {d : ℕ} {c : ℝ} (hc : 1 < c)
    (T : ℝ) (α : ℝ → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    -(gradVec (fun y ↦ Real.log (ouIsoDensity d c (max (T - α t) 0) y)) x).ofLp =
        (ouIsoVar c (max (T - α t) 0))⁻¹ • x ∧
      0 < (ouIsoVar c (max (T - α t) 0))⁻¹ ∧
      (ouIsoVar c 0)⁻¹ = c⁻¹ ∧ c⁻¹ ≠ -c ∧ c⁻¹ ≠ c := by
  have hc_pos : 0 < c := lt_trans zero_lt_one hc
  refine ⟨?_, inv_pos.mpr (ouIsoVar_pos hc _), by simp, ?_, ?_⟩
  · rw [gradVec_log_ouIsoDensity_ofLp hc _ x]; ext i; simp
  · intro heq; have := mul_pos hc_pos (inv_pos.mpr hc_pos); nlinarith
  · intro heq
    have hmul : c * c⁻¹ = c * c := congrArg (c * ·) heq
    rw [mul_inv_cancel₀ hc_pos.ne'] at hmul; nlinarith

/-- Repaired homotopy-Langevin drift identity: the Langevin score drift
$+\nabla \log \pi_{\max(T - \alpha(t), 0)}(x) = -\nabla v_{\max(T - \alpha(t), 0)}(x)$ equals
$-\sigma_{\max(T - \alpha(t), 0)}^{-2} x$ with eigenvalue uniformly bounded above by $-c^{-1} < 0$
for all $t \in \mathbb{R}$. -/
theorem homotopyLangevin_drift_ouIsoDensity {d : ℕ} {c : ℝ} (hc : 1 < c)
    (T : ℝ) (α : ℝ → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    (gradVec (fun y ↦ Real.log (ouIsoDensity d c (max (T - α t) 0) y)) x).ofLp =
        -(gradVec (fun y ↦ -Real.log (ouIsoDensity d c (max (T - α t) 0) y)) x).ofLp ∧
      (gradVec (fun y ↦ Real.log (ouIsoDensity d c (max (T - α t) 0) y)) x).ofLp =
        -(ouIsoVar c (max (T - α t) 0))⁻¹ • x ∧
      -(ouIsoVar c (max (T - α t) 0))⁻¹ ≤ -c⁻¹ ∧ -c⁻¹ < 0 := by
  have hc_pos : 0 < c := lt_trans zero_lt_one hc
  have hvar_le : ouIsoVar c (max (T - α t) 0) ≤ c := ouIsoVar_le_of_nonneg hc (le_max_right _ _)
  have hinv_ge : c⁻¹ ≤ (ouIsoVar c (max (T - α t) 0))⁻¹ :=
    inv_anti₀ (ouIsoVar_pos hc _) hvar_le
  refine ⟨by rw [gradVec_log_eq_neg_gradVec_neg_log (ouIsoDensity d c), WithLp.ofLp_neg],
    gradVec_log_ouIsoDensity_ofLp hc _ x, neg_le_neg hinv_ge,
    neg_lt_zero.mpr (inv_pos.mpr hc_pos)⟩

/-- Exponential contraction of initial perturbations along trajectories of the repaired isotropic
homotopy-Langevin drift ODE $\dot{y}_s = \nabla \log \pi_{\max(T - \alpha(s), 0)}(y_s)$ on
$[0, T]$ for $1 < c$. -/
theorem homotopyLangevin_perturbation_exp_decay {d : ℕ} {c T t : ℝ} (hc : 1 < c)
    (ht : t ∈ Set.Icc 0 T) (α : ℝ → ℝ) {y₁ y₂ : ℝ → Fin d → ℝ}
    (hy₁ : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt y₁
      ((gradVec (fun y ↦ Real.log (ouIsoDensity d c (max (T - α s) 0) y)) (y₁ s)).ofLp)
      (Set.Icc 0 T) s)
    (hy₂ : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt y₂
      ((gradVec (fun y ↦ Real.log (ouIsoDensity d c (max (T - α s) 0) y)) (y₂ s)).ofLp)
      (Set.Icc 0 T) s) :
    ‖WithLp.toLp 2 (y₁ t - y₂ t)‖ ≤ Real.exp (-c⁻¹ * t) * ‖WithLp.toLp 2 (y₁ 0 - y₂ 0)‖ ∧
      ‖WithLp.toLp 2 (y₁ t - y₂ t)‖ ≤ ‖WithLp.toLp 2 (y₁ 0 - y₂ 0)‖ := by
  let δ : ℝ → Fin d → ℝ := fun s ↦ y₁ s - y₂ s
  have hc_pos : 0 < c := lt_trans zero_lt_one hc
  have hcoord : ∀ i : Fin d, Real.exp (2 * c⁻¹ * t) * (δ t i) ^ 2 ≤ (δ 0 i) ^ 2 := fun i ↦ by
    let gi : ℝ → ℝ := fun s ↦ Real.exp (2 * c⁻¹ * s) * (δ s i) ^ 2
    have hgi_d : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt gi
        (Real.exp (2 * c⁻¹ * s) *
          (2 * (c⁻¹ - (ouIsoVar c (max (T - α s) 0))⁻¹) * (δ s i) ^ 2))
        (Set.Icc 0 T) s := fun s hs ↦ by
      have h1 := hy₁ s hs; have h2 := hy₂ s hs
      rw [gradVec_log_ouIsoDensity_ofLp hc _ (y₁ s)] at h1
      rw [gradVec_log_ouIsoDensity_ofLp hc _ (y₂ s)] at h2
      have hi : HasDerivWithinAt (fun u ↦ δ u i)
          (-(ouIsoVar c (max (T - α s) 0))⁻¹ * δ s i) (Set.Icc 0 T) s := by
        simpa [δ, mul_sub] using hasDerivWithinAt_pi.mp (h1.fun_sub h2) i
      have hexp : HasDerivWithinAt (fun u ↦ Real.exp (2 * c⁻¹ * u))
          (Real.exp (2 * c⁻¹ * s) * (2 * c⁻¹)) (Set.Icc 0 T) s := by
        simpa using ((hasDerivAt_id' s).const_mul (2 * c⁻¹)).exp.hasDerivWithinAt
      convert hexp.fun_mul (hi.pow 2) using 1; simp [pow_one]; ring
    have hgi_np : ∀ s ∈ Set.Icc 0 T, Real.exp (2 * c⁻¹ * s) *
        (2 * (c⁻¹ - (ouIsoVar c (max (T - α s) 0))⁻¹) * (δ s i) ^ 2) ≤ 0 := fun s _ ↦ by
      have hinv_ge : c⁻¹ ≤ (ouIsoVar c (max (T - α s) 0))⁻¹ :=
        inv_anti₀ (ouIsoVar_pos hc _) (ouIsoVar_le_of_nonneg hc (le_max_right _ _))
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun s hs ↦ (hgi_d s hs).continuousWithinAt)
      (fun s hs ↦ (hgi_d s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ hgi_np s (interior_subset hs))
    simpa [gi] using hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hcoord i
  rw [← Finset.mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (Real.exp_pos (-(2 * c⁻¹ * t))).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
  have hsq : ∀ u, (∑ i : Fin d, (δ u i) ^ 2) = ‖WithLp.toLp 2 (δ u)‖ * ‖WithLp.toLp 2 (δ u)‖ :=
    fun u ↦ by rw [← sq, norm_toLp_sq, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ sq _
  have hexp2 : Real.exp (-(2 * c⁻¹ * t)) = Real.exp (-c⁻¹ * t) * Real.exp (-c⁻¹ * t) := by
    rw [← Real.exp_add]; ring_nf
  rw [hsq t, hsq 0, hexp2] at hmul
  have hdec : ‖WithLp.toLp 2 (δ t)‖ ≤ Real.exp (-c⁻¹ * t) * ‖WithLp.toLp 2 (δ 0)‖ :=
    nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (by linarith)
  refine ⟨hdec, hdec.trans ?_⟩
  have hexp_le : Real.exp (-c⁻¹ * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (inv_pos.mpr hc_pos).le) ht.1)
  have hle := mul_le_mul_of_nonneg_right hexp_le (norm_nonneg (WithLp.toLp 2 (δ 0)))
  rwa [one_mul] at hle

end PerturbationSensitivity

end Papers.arxiv_2402_15285
