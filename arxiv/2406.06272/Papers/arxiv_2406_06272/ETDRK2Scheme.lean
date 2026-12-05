module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Li, Zhonghua Qiao, Cheng Wang, Nan
   Zheng, "Global-in-time energy stability analysis for the exponential time differencing
   Runge-Kutta scheme for the phase field crystal equation", arXiv:2406.06272,
   https://arxiv.org/abs/2406.06272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06272.SpectralEstimates

/-!
# ETDRK2 Numerical Scheme, Substage Decompositions, Mass Conservation, and Energy Stability

Formalizes the stabilized second-order exponential time differencing Runge--Kutta (ETDRK2)
scheme from Section 2.2 of Xiao Li, Zhonghua Qiao, Cheng Wang, and Nan Zheng, *Global-in-time
energy stability analysis for the exponential time differencing Runge--Kutta scheme for the phase
field crystal equation* (`arXiv:2406.06272`), together with:

1. The two-substage decompositions (`\eqref{tilde u-H2-1-1}`–`\eqref{tilde u-H2-1-2}` and
   `\eqref{u n+1-H2-1-1}`–`\eqref{u n+1-H2-1-2}`) separating the exact exponential semigroup step
   $u^{n+1,*} = e^{-\tau L_\kappa} u^n$ from the explicit nonlinear/stabilized increments.
2. Discrete mass conservation (`\eqref{mass conserv-1}`):
   $\overline{u^{n+1}} = \overline{\tilde{u}^{n+1}} = \overline{u^n} = \overline{u^0}$.
3. Discrete free energy coercivity (`\eqref{a priori-2}`, `\eqref{a priori-9}`):
   $\|\Delta_h u\|_2 \le \tilde{C}_1 := 2 (\tilde{C}_0 + |\Omega|)^{1/2}$ whenever
   $E_h(u) \le \tilde{C}_0$ and $\varepsilon \le 1$.
4. Single-step discrete energy dissipation (`\label{thm: energy stab-1}`, Lemma 2.3):
   $E_h(u^{n+1}) \le E_h(u^n)$ under $\kappa \ge \frac{3 M_0^2 - \varepsilon}{2}$.

## Main declarations

* `Papers.arxiv_2406_06272.nonlinFKappa`: stabilized nonlinear operator
  $f_\kappa(u) = \Delta_h(u^3) - (\varepsilon + \kappa) \Delta_h u$.
* `Papers.arxiv_2406_06272.etdrk2Stage1`, `Papers.arxiv_2406_06272.etdrk2Step`,
  `Papers.arxiv_2406_06272.etdrk2Seq`: intermediate stage $\tilde{u}^{n+1}$, full ETDRK2 step
  $u^{n+1}$, and discrete trajectory $\{u^n\}_{n \ge 0}$.
* `Papers.arxiv_2406_06272.expNegTauLKappa_sub_self`,
  `Papers.arxiv_2406_06272.etdrk2Stage1_sub_expNeg`,
  `Papers.arxiv_2406_06272.etdrk2Step_sub_expNeg`: two-substage decompositions.
* `Papers.arxiv_2406_06272.meanH_etdrk2Stage1`, `Papers.arxiv_2406_06272.meanH_etdrk2Step`,
  `Papers.arxiv_2406_06272.meanH_etdrk2Seq`: discrete mass conservation.
* `Papers.arxiv_2406_06272.energyH_coercive_lapH`, `Papers.arxiv_2406_06272.energyBoundC1`,
  `Papers.arxiv_2406_06272.lapH_norm2H_le_energyBoundC1`: energy coercivity and $\tilde{C}_1$.
* `Papers.arxiv_2406_06272.lem_energy_stab_1`: single-step energy stability (Lemma 2.3).

## Source correspondence

* `draft1.tex` (Section 2.2, Section 3, Section 3.1, Section 3.2):
  * `\eqref{space-discrete-2}`: `nonlinFKappa`.
  * `\eqref{ETDRK2}`, `\eqref{ETDRK2-1}`, `\eqref{ETDRK2-2}`: `etdrk2Stage1`, `etdrk2Step`,
    `etdrk2Step_eq_expanded`.
  * Lemma 2.3: `lem_energy_stab_1`.
  * `\eqref{a priori-2}`, `\eqref{mass conserv-1}`, `\eqref{a priori-9}`:
    `energyBoundC1`, `lapH_norm2H_le_energyBoundC1`, `meanH_etdrk2Seq`.
  * `\eqref{tilde u-H2-1-1}`–`\eqref{tilde u-H2-1-2}`, `\eqref{u n+1-H2-1-2}`:
    `expNegTauLKappa_sub_self`, `etdrk2Stage1_sub_expNeg`, `etdrk2Step_sub_expNeg`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix ZMod

namespace Papers.arxiv_2406_06272

/-! ### 1. ETDRK2 Scheme Definitions and Two-Substage Decompositions -/

section SchemeDefinitions

/-- Stabilized nonlinear operator $f_\kappa(u) = \Delta_h(u^3) - (\varepsilon + \kappa)\Delta_h u$
from Equation (2.7) (`\eqref{space-discrete-2}`). -/
noncomputable def nonlinFKappa (h ε κ : ℝ) {N : ℕ} (u : GridFun N) : GridFun N :=
  fun p ↦ lapH h (fun q ↦ u q ^ 3) p - (ε + κ) * lapH h u p

lemma nonlinFKappa_def (h ε κ : ℝ) {N : ℕ} (u : GridFun N) :
    nonlinFKappa h ε κ u = fun p ↦ lapH h (fun q ↦ u q ^ 3) p - (ε + κ) * lapH h u p := rfl

/-- First stage of the ETDRK2 scheme (`\eqref{ETDRK2-2}`):
$\tilde{u}^{n+1} = \phi_0(\tau L_\kappa) u^n + \tau \phi_1(\tau L_\kappa) f_\kappa(u^n)$. -/
noncomputable def etdrk2Stage1 (L ε κ τ : ℝ) (N : ℕ) [NeZero N] (u : GridFun N) : GridFun N :=
  expNegTauLKappa L κ τ N u + (τ • opGh L κ τ N (nonlinFKappa (meshSize L N) ε κ u))

/-- Second stage of the ETDRK2 scheme (`\eqref{ETDRK2-1}`):
$u^{n+1} = \tilde{u}^{n+1} +
\tau \phi_2(\tau L_\kappa) (f_\kappa(\tilde{u}^{n+1}) - f_\kappa(u^n))$. -/
noncomputable def etdrk2Step (L ε κ τ : ℝ) (N : ℕ) [NeZero N] (u : GridFun N) : GridFun N :=
  let utilde := etdrk2Stage1 L ε κ τ N u
  utilde +
    (τ • opGh1 L κ τ N (nonlinFKappa (meshSize L N) ε κ utilde - nonlinFKappa (meshSize L N) ε κ u))

/-- Discrete solution sequence $\{u^n\}_{n \ge 0}$ generated by `etdrk2Step` from $u^0$. -/
noncomputable def etdrk2Seq (L ε κ τ : ℝ) (N : ℕ) [NeZero N] (u0 : GridFun N) : ℕ → GridFun N
  | 0 => u0
  | n + 1 => etdrk2Step L ε κ τ N (etdrk2Seq L ε κ τ N u0 n)

variable {N : ℕ} [NeZero N]

@[simp] lemma etdrk2Seq_zero (L ε κ τ : ℝ) (u0 : GridFun N) :
    etdrk2Seq L ε κ τ N u0 0 = u0 := rfl

@[simp] lemma etdrk2Seq_succ (L ε κ τ : ℝ) (u0 : GridFun N) (n : ℕ) :
    etdrk2Seq L ε κ τ N u0 (n + 1) = etdrk2Step L ε κ τ N (etdrk2Seq L ε κ τ N u0 n) := rfl

/-- Equivalence of the two forms of **Equation (2.8a)** (`\eqref{ETDRK2-1}`):
$u^{n+1} = \phi_0(\tau L_\kappa) u^n + \tau((\phi_1(\tau L_\kappa) - \phi_2(\tau L_\kappa))
f_\kappa(u^n) + \phi_2(\tau L_\kappa) f_\kappa(\tilde{u}^{n+1}))$. -/
theorem etdrk2Step_eq_expanded (L ε κ τ : ℝ) (u : GridFun N) :
    etdrk2Step L ε κ τ N u =
      expNegTauLKappa L κ τ N u +
        (τ • ((opGh L κ τ N (nonlinFKappa (meshSize L N) ε κ u) -
            opGh1 L κ τ N (nonlinFKappa (meshSize L N) ε κ u)) +
          opGh1 L κ τ N (nonlinFKappa (meshSize L N) ε κ (etdrk2Stage1 L ε κ τ N u)))) := by
  dsimp [etdrk2Step, etdrk2Stage1]
  rw [opGh1_def, spectralOp3D_sub]
  ext p
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Equations (3.5) and (3.24)** (`\eqref{tilde u-H2-1-1}`, `\eqref{u n+1-H2-1-1}`):
$e^{-\tau L_\kappa} u^n - u^n = -\tau G_h L_\kappa u^n$. -/
theorem expNegTauLKappa_sub_self {L κ τ : ℝ} (hL : 0 < L) (u : GridFun N) :
    expNegTauLKappa L κ τ N u - u = (-τ) • opGh L κ τ N (opLKappa (meshSize L N) κ u) := by
  have hinj : Function.Injective (fun g : GridFun N ↦ dft3D N (fun p ↦ (g p : ℂ))) := by
    intro a b h
    ext p
    have h1 := congrFun (congrArg (idft3D N) h) p
    rw [idft3D_dft3D, idft3D_dft3D] at h1
    exact Complex.ofReal_injective h1
  apply hinj
  ext k
  have heven0 : ∀ k' : GridIdx N,
      phi0 (τ * stabEig3D L κ N (-k')) = phi0 (τ * stabEig3D L κ N k') := fun k' ↦ by
    rw [stabEig3D_neg hL]
  have heven1 : ∀ k' : GridIdx N,
      phi1 (τ * stabEig3D L κ N (-k')) = phi1 (τ * stabEig3D L κ N k') := fun k' ↦ by
    rw [stabEig3D_neg hL]
  have hlhs : (fun p : GridIdx N ↦ ((expNegTauLKappa L κ τ N u - u) p : ℂ)) =
      (fun p ↦ (expNegTauLKappa L κ τ N u p : ℂ)) + (-1 : ℂ) • (fun p ↦ (u p : ℂ)) := by
    ext p; simp [sub_eq_add_neg]
  have hrhs : (fun p : GridIdx N ↦ (((-τ) • opGh L κ τ N (opLKappa (meshSize L N) κ u)) p : ℂ)) =
      ((-τ : ℝ) : ℂ) • (fun p ↦ (opGh L κ τ N (opLKappa (meshSize L N) κ u) p : ℂ)) := by
    ext p; simp
  dsimp only
  rw [hlhs, hrhs, dft3D_add, dft3D_smul, dft3D_smul, expNegTauLKappa_def, dft3D_spectralOp3D heven0,
    opGh_def, dft3D_spectralOp3D heven1, opLKappa_eq_spectralOp3D hL,
    dft3D_spectralOp3D (stabEig3D_neg hL)]
  have hmul : (τ * stabEig3D L κ N k) * phi1 (τ * stabEig3D L κ N k) =
      1 - Real.exp (-(τ * stabEig3D L κ N k)) := mul_phi1 _
  have hphi0 : phi0 (τ * stabEig3D L κ N k) = Real.exp (-(τ * stabEig3D L κ N k)) := rfl
  have hid : phi0 (τ * stabEig3D L κ N k) - 1 =
      (-τ) * (phi1 (τ * stabEig3D L κ N k) * stabEig3D L κ N k) := by
    linarith
  have hidC : (phi0 (τ * stabEig3D L κ N k) : ℂ) - 1 =
      ((-τ : ℝ) : ℂ) * ((phi1 (τ * stabEig3D L κ N k) : ℂ) * (stabEig3D L κ N k : ℂ)) := by
    exact_mod_cast hid
  calc (phi0 (τ * stabEig3D L κ N k) : ℂ) * dft3D N (fun p ↦ (u p : ℂ)) k +
        (-1 : ℂ) * dft3D N (fun p ↦ (u p : ℂ)) k
      = ((phi0 (τ * stabEig3D L κ N k) : ℂ) - 1) * dft3D N (fun p ↦ (u p : ℂ)) k := by ring
    _ = ((-τ : ℝ) : ℂ) * ((phi1 (τ * stabEig3D L κ N k) : ℂ) * (stabEig3D L κ N k : ℂ)) *
          dft3D N (fun p ↦ (u p : ℂ)) k := by rw [hidC]
    _ = ((-τ : ℝ) : ℂ) * ((phi1 (τ * stabEig3D L κ N k) : ℂ) *
          ((stabEig3D L κ N k : ℂ) * dft3D N (fun p ↦ (u p : ℂ)) k)) := by ring

/-- **Equation (3.6)** (`\eqref{tilde u-H2-1-2}`):
$\tilde{u}^{n+1} - u^{n+1,*} = \tau G_h f_\kappa(u^n)$. -/
theorem etdrk2Stage1_sub_expNeg (L ε κ τ : ℝ) (u : GridFun N) :
    etdrk2Stage1 L ε κ τ N u - expNegTauLKappa L κ τ N u =
      τ • opGh L κ τ N (nonlinFKappa (meshSize L N) ε κ u) := by
  ext p
  simp [etdrk2Stage1]

/-- **Equation (3.25)** (`\eqref{u n+1-H2-1-2}`):
$u^{n+1} - u^{n+1,*} = \tau G_h f_\kappa(u^n) +
\tau G^{(1)}_h (f_\kappa(\tilde{u}^{n+1}) - f_\kappa(u^n))$. -/
theorem etdrk2Step_sub_expNeg (L ε κ τ : ℝ) (u : GridFun N) :
    etdrk2Step L ε κ τ N u - expNegTauLKappa L κ τ N u =
      τ • opGh L κ τ N (nonlinFKappa (meshSize L N) ε κ u) +
        τ • opGh1 L κ τ N
          (nonlinFKappa (meshSize L N) ε κ (etdrk2Stage1 L ε κ τ N u) -
            nonlinFKappa (meshSize L N) ε κ u) := by
  ext p
  simp [etdrk2Step, etdrk2Stage1, add_assoc]

end SchemeDefinitions

/-! ### 2. Discrete Mass Conservation (`\eqref{mass conserv-1}`) -/

section MassConservation

variable {N : ℕ} [NeZero N]

private lemma dft3D_nonlinFKappa_zero {L : ℝ} (hL : 0 < L) (ε κ : ℝ) (u : GridFun N) :
    dft3D N (fun p ↦ (nonlinFKappa (meshSize L N) ε κ u p : ℂ)) (0, 0, 0) = 0 := by
  have hfun : (fun p : GridIdx N ↦ (nonlinFKappa (meshSize L N) ε κ u p : ℂ)) =
      (fun p ↦ (lapH (meshSize L N) (fun q ↦ u q ^ 3) p : ℂ)) +
        ((-(ε + κ) : ℝ) : ℂ) • (fun p ↦ (lapH (meshSize L N) u p : ℂ)) := by
    ext p
    simp only [nonlinFKappa, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_neg]
    ring
  rw [hfun, dft3D_add, dft3D_smul, dft3D_lapH hL, dft3D_lapH hL]
  simp

/-- Discrete mass conservation for Stage 1: $\overline{\tilde{u}^{n+1}} = \overline{u^n}$. -/
theorem meanH_etdrk2Stage1 {L : ℝ} (hL : 0 < L) (ε κ τ : ℝ) (u : GridFun N) :
    meanH N (etdrk2Stage1 L ε κ τ N u) = meanH N u := by
  have h1 : (meanH N (etdrk2Stage1 L ε κ τ N u) : ℂ) =
      dft3D N (fun p ↦ (etdrk2Stage1 L ε κ τ N u p : ℂ)) (0, 0, 0) :=
    (dft3D_zero_eq_meanH _).symm
  have h2 : (meanH N u : ℂ) = dft3D N (fun p ↦ (u p : ℂ)) (0, 0, 0) :=
    (dft3D_zero_eq_meanH _).symm
  apply Complex.ofReal_injective
  rw [h1, h2]
  have heven0 : ∀ k' : GridIdx N,
      phi0 (τ * stabEig3D L κ N (-k')) = phi0 (τ * stabEig3D L κ N k') := fun k' ↦ by
    rw [stabEig3D_neg hL]
  have heven1 : ∀ k' : GridIdx N,
      phi1 (τ * stabEig3D L κ N (-k')) = phi1 (τ * stabEig3D L κ N k') := fun k' ↦ by
    rw [stabEig3D_neg hL]
  have hfun : (fun p : GridIdx N ↦ (etdrk2Stage1 L ε κ τ N u p : ℂ)) =
      (fun p ↦ (expNegTauLKappa L κ τ N u p : ℂ)) +
        (τ : ℂ) • (fun p ↦ (opGh L κ τ N (nonlinFKappa (meshSize L N) ε κ u) p : ℂ)) := by
    ext p; simp [etdrk2Stage1]
  rw [hfun, dft3D_add, dft3D_smul, expNegTauLKappa_def, dft3D_spectralOp3D heven0,
    opGh_def, dft3D_spectralOp3D heven1, dft3D_nonlinFKappa_zero hL]
  simp only [stabEig3D_def, lapEig3D_zero_mk, phi0_def, sub_zero, one_pow, mul_zero,
    neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul, add_zero]

/-- Discrete mass conservation for one full ETDRK2 step:
$\overline{u^{n+1}} = \overline{u^n}$. -/
theorem meanH_etdrk2Step {L : ℝ} (hL : 0 < L) (ε κ τ : ℝ) (u : GridFun N) :
    meanH N (etdrk2Step L ε κ τ N u) = meanH N u := by
  have h1 : (meanH N (etdrk2Step L ε κ τ N u) : ℂ) =
      dft3D N (fun p ↦ (etdrk2Step L ε κ τ N u p : ℂ)) (0, 0, 0) :=
    (dft3D_zero_eq_meanH _).symm
  have h2 : (meanH N (etdrk2Stage1 L ε κ τ N u) : ℂ) =
      dft3D N (fun p ↦ (etdrk2Stage1 L ε κ τ N u p : ℂ)) (0, 0, 0) :=
    (dft3D_zero_eq_meanH _).symm
  rw [← meanH_etdrk2Stage1 hL ε κ τ u]
  apply Complex.ofReal_injective
  rw [h1, h2]
  have heven2 : ∀ k' : GridIdx N,
      phi2 (τ * stabEig3D L κ N (-k')) = phi2 (τ * stabEig3D L κ N k') := fun k' ↦ by
    rw [stabEig3D_neg hL]
  let utilde := etdrk2Stage1 L ε κ τ N u
  let diffF := nonlinFKappa (meshSize L N) ε κ utilde - nonlinFKappa (meshSize L N) ε κ u
  have hfun : (fun p : GridIdx N ↦ (etdrk2Step L ε κ τ N u p : ℂ)) =
      (fun p ↦ (utilde p : ℂ)) + (τ : ℂ) • (fun p ↦ (opGh1 L κ τ N diffF p : ℂ)) := by
    ext p; simp [etdrk2Step, utilde, diffF]
  have hdiff0 : dft3D N (fun p ↦ (diffF p : ℂ)) (0, 0, 0) = 0 := by
    have hsub : (fun p : GridIdx N ↦ (diffF p : ℂ)) =
        (fun p ↦ (nonlinFKappa (meshSize L N) ε κ utilde p : ℂ)) +
          (-1 : ℂ) • (fun p ↦ (nonlinFKappa (meshSize L N) ε κ u p : ℂ)) := by
      ext p; simp [diffF, sub_eq_add_neg]
    rw [hsub, dft3D_add, dft3D_smul, dft3D_nonlinFKappa_zero hL, dft3D_nonlinFKappa_zero hL]
    simp
  rw [hfun, dft3D_add, dft3D_smul, opGh1_def, dft3D_spectralOp3D heven2, hdiff0]
  simp [utilde]

/-- **Equation (3.3)** (`\eqref{mass conserv-1}`): global discrete mass conservation
$\overline{u^n} = \overline{u^0}$ for every step $n \ge 0$. -/
theorem meanH_etdrk2Seq {L : ℝ} (hL : 0 < L) (ε κ τ : ℝ) (u0 : GridFun N) (n : ℕ) :
    meanH N (etdrk2Seq L ε κ τ N u0 n) = meanH N u0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [etdrk2Seq_succ, meanH_etdrk2Step hL, ih]

end MassConservation

/-! ### 3. Energy Coercivity (`\eqref{a priori-2}`, `\eqref{a priori-9}`) -/

section EnergyCoercivity

variable {N : ℕ} [NeZero N]

/-- Uniform-in-time $H_h^2$ seminorm bound constant
$\tilde{C}_1 := 2 (\tilde{C}_0 + |\Omega|)^{1/2}$ from Equation (3.2) (`\eqref{a priori-2}`). -/
noncomputable def energyBoundC1 (L C0 : ℝ) : ℝ :=
  2 * Real.sqrt (C0 + L ^ 3)

lemma energyBoundC1_nonneg (L C0 : ℝ) : 0 ≤ energyBoundC1 L C0 := by
  dsimp [energyBoundC1]
  positivity

/-- Coercivity of the discrete phase field crystal energy functional: for $\varepsilon \le 1$ and
$L > 0$, $\|\Delta_h u\|_2^2 \le 4 (E_h(u) + |\Omega|)$ where $|\Omega| = L^3$. -/
theorem energyH_coercive_lapH {L ε : ℝ} (hL : 0 < L) (hε : ε ≤ 1) (u : GridFun N) :
    norm2H (meshSize L N) (lapH (meshSize L N) u) ^ 2 ≤
      4 * (energyH ε (meshSize L N) u + L ^ 3) := by
  have hh : 0 ≤ meshSize L N := meshSize_nonneg N hL.le
  have hgrad_le : gradNorm2H (meshSize L N) u ^ 2 ≤
      norm2H (meshSize L N) u ^ 2 +
        (1 / 4) * norm2H (meshSize L N) (lapH (meshSize L N) u) ^ 2 := by
    have h1 : gradNorm2H (meshSize L N) u ^ 2 =
        -innerH (meshSize L N) u (lapH (meshSize L N) u) := by
      rw [innerH_lapH_self hh, neg_neg]
    have h2 : -innerH (meshSize L N) u (lapH (meshSize L N) u) ≤
        norm2H (meshSize L N) u * norm2H (meshSize L N) (lapH (meshSize L N) u) :=
      (neg_le_abs _).trans (abs_innerH_le_norm2H_mul_norm2H hh _ _)
    nlinarith [sq_nonneg (norm2H (meshSize L N) u -
      (1 / 2) * norm2H (meshSize L N) (lapH (meshSize L N) u))]
  have hpot : -L ^ 3 ≤
      (1 / 4) * innerH (meshSize L N) (fun p ↦ u p ^ 4) (fun _ ↦ 1) +
        ((1 - ε) / 2) * norm2H (meshSize L N) u ^ 2 - norm2H (meshSize L N) u ^ 2 := by
    rw [innerH_def, norm2H_sq hh, innerH_def]
    simp only [mul_one, ← sq]
    have hpt : ∀ p : GridIdx N,
        (-1 : ℝ) ≤ (1 / 4) * u p ^ 4 + ((1 - ε) / 2) * u p ^ 2 - u p ^ 2 := fun p ↦ by
      have hquad : 0 ≤ (u p ^ 2 - 2) ^ 2 := sq_nonneg _
      have heps : 0 ≤ (1 - ε) * u p ^ 2 := mul_nonneg (sub_nonneg.mpr hε) (sq_nonneg _)
      nlinarith
    have hsum : ∑ _p : GridIdx N, (-1 : ℝ) ≤
        ∑ p : GridIdx N, ((1 / 4) * u p ^ 4 + ((1 - ε) / 2) * u p ^ 2 - u p ^ 2) :=
      Finset.sum_le_sum fun p _ ↦ hpt p
    have hcard : ∑ _p : GridIdx N, (-1 : ℝ) = -((N : ℝ) ^ 3) := by
      simp [GridIdx_def, Fintype.card_prod]
      ring
    rw [hcard] at hsum
    have hvol : meshSize L N ^ 3 * (-((N : ℝ) ^ 3)) = -L ^ 3 := by
      calc meshSize L N ^ 3 * (-((N : ℝ) ^ 3))
          = -((N : ℝ) ^ 3 * meshSize L N ^ 3) := by ring
        _ = -L ^ 3 := by rw [natCast_cube_mul_meshSize_cube L N]
    calc -L ^ 3 = meshSize L N ^ 3 * (-((N : ℝ) ^ 3)) := hvol.symm
      _ ≤ meshSize L N ^ 3 *
            ∑ p : GridIdx N, ((1 / 4) * u p ^ 4 + ((1 - ε) / 2) * u p ^ 2 - u p ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (pow_nonneg hh 3)
      _ = (1 / 4) * (meshSize L N ^ 3 * ∑ p : GridIdx N, u p ^ 4) +
            ((1 - ε) / 2) * (meshSize L N ^ 3 * ∑ p : GridIdx N, u p ^ 2) -
            meshSize L N ^ 3 * ∑ p : GridIdx N, u p ^ 2 := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
  rw [energyH_def]
  linarith

/-- **Equations (3.2) and (3.44)** (`\eqref{a priori-2}`, `\eqref{a priori-9}`):
if $E_h(u) \le \tilde{C}_0$, then
$\|\Delta_h u\|_2 \le \tilde{C}_1 = 2(\tilde{C}_0 + |\Omega|)^{1/2}$. -/
theorem lapH_norm2H_le_energyBoundC1 {L ε C0 : ℝ} (hL : 0 < L) (hε : ε ≤ 1) {u : GridFun N}
    (hE : energyH ε (meshSize L N) u ≤ C0) :
    norm2H (meshSize L N) (lapH (meshSize L N) u) ≤ energyBoundC1 L C0 := by
  have hcoerc := energyH_coercive_lapH hL hε u
  have hnonneg : 0 ≤ energyH ε (meshSize L N) u + L ^ 3 := by
    nlinarith [sq_nonneg (norm2H (meshSize L N) (lapH (meshSize L N) u))]
  have hC0_nonneg : 0 ≤ C0 + L ^ 3 := by linarith
  rw [← sq_le_sq₀ (norm2H_nonneg _ _) (energyBoundC1_nonneg L C0)]
  dsimp [energyBoundC1]
  rw [mul_pow, Real.sq_sqrt hC0_nonneg]
  linarith

end EnergyCoercivity

/-! ### 4. Single-Step Energy Stability (Lemma 2.3) -/

section SingleStepEnergyStability

variable {N : ℕ} [NeZero N]

private noncomputable def varChemPot (h ε : ℝ) (u : GridFun N) : GridFun N :=
  fun p ↦ u p ^ 3 - ε * u p + u p + 2 * lapH h u p + lapH2 h u p

private noncomputable def stabNonlinPot (ε κ : ℝ) (u : GridFun N) : GridFun N :=
  fun p ↦ u p ^ 3 - (ε + κ) * u p

omit [NeZero N] in
private lemma lapH_stabNonlinPot_eq (h ε κ : ℝ) (u : GridFun N) :
    lapH h (stabNonlinPot ε κ u) = nonlinFKappa h ε κ u := by
  ext p
  simp only [nonlinFKappa, stabNonlinPot, lapH_apply]
  ring

omit [NeZero N] in
private lemma varChemPot_eq_stab (h ε κ : ℝ) (u : GridFun N) :
    varChemPot h ε u =
      fun p ↦ stabNonlinPot ε κ u p + (1 + κ) * u p + 2 * lapH h u p + lapH2 h u p := by
  ext p
  simp only [varChemPot, stabNonlinPot]
  ring

private lemma quartic_diff_bound {ε κ M0 a b : ℝ}
    (hκ : (3 * M0 ^ 2 - ε) / 2 ≤ κ) (ha : |a| ≤ M0) (hb : |b| ≤ M0) :
    (1 / 4) * b ^ 4 - (1 / 4) * a ^ 4 - (a ^ 3 - ε * a) * (b - a) -
      (ε / 2) * (b ^ 2 - a ^ 2) ≤ κ * (b - a) ^ 2 := by
  have ha2 : a ^ 2 ≤ M0 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  have hb2 : b ^ 2 ≤ M0 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg b]
  have hab : 2 * a * b ≤ 2 * M0 ^ 2 := by
    have h1 : 2 * a * b ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    linarith
  have hpoly : b ^ 2 + 2 * a * b + 3 * a ^ 2 ≤ 6 * M0 ^ 2 := by linarith
  have hquart : (1 / 4) * b ^ 4 - (1 / 4) * a ^ 4 - a ^ 3 * (b - a) =
      (1 / 4) * (b - a) ^ 2 * (b ^ 2 + 2 * a * b + 3 * a ^ 2) := by ring
  have hquart_le : (1 / 4) * b ^ 4 - (1 / 4) * a ^ 4 - a ^ 3 * (b - a) ≤
      (3 * M0 ^ 2 / 2) * (b - a) ^ 2 := by
    rw [hquart]
    nlinarith [sq_nonneg (b - a)]
  have hid : (1 / 4) * b ^ 4 - (1 / 4) * a ^ 4 - (a ^ 3 - ε * a) * (b - a) -
      (ε / 2) * (b ^ 2 - a ^ 2) =
      ((1 / 4) * b ^ 4 - (1 / 4) * a ^ 4 - a ^ 3 * (b - a)) - (ε / 2) * (b - a) ^ 2 := by ring
  rw [hid]
  nlinarith [sq_nonneg (b - a)]

private lemma energyH_sub_le_two_stage {h ε κ M0 : ℝ} (hh : 0 ≤ h)
    (hκ : (3 * M0 ^ 2 - ε) / 2 ≤ κ)
    {u utilde unext : GridFun N}
    (hu : normInfH N u ≤ M0) (hutilde : normInfH N utilde ≤ M0)
    (hunext : normInfH N unext ≤ M0) :
    energyH ε h unext - energyH ε h u ≤
      innerH h (varChemPot h ε u) (utilde - u) +
        innerH h (varChemPot h ε utilde) (unext - utilde) +
        (1 / 2) * norm2H h (utilde - u + lapH h (utilde - u)) ^ 2 +
        κ * norm2H h (utilde - u) ^ 2 +
        (1 / 2) * norm2H h (unext - utilde + lapH h (unext - utilde)) ^ 2 +
        κ * norm2H h (unext - utilde) ^ 2 := by
  have hstep : ∀ a b : GridFun N, normInfH N a ≤ M0 → normInfH N b ≤ M0 →
      energyH ε h b - energyH ε h a ≤
        innerH h (varChemPot h ε a) (b - a) +
          (1 / 2) * norm2H h (b - a + lapH h (b - a)) ^ 2 + κ * norm2H h (b - a) ^ 2 := by
    intro a b ha hb
    have hgrad_a : gradNorm2H h a ^ 2 = -innerH h a (lapH h a) := by
      rw [innerH_lapH_self hh, neg_neg]
    have hgrad_b : gradNorm2H h b ^ 2 = -innerH h b (lapH h b) := by
      rw [innerH_lapH_self hh, neg_neg]
    have hgrad_ab : gradNorm2H h (b - a) ^ 2 = -innerH h (b - a) (lapH h (b - a)) := by
      rw [innerH_lapH_self hh, neg_neg]
    have hquad_norm : norm2H h (b - a + lapH h (b - a)) ^ 2 =
        norm2H h (b - a) ^ 2 - 2 * gradNorm2H h (b - a) ^ 2 + norm2H h (lapH h (b - a)) ^ 2 := by
      rw [norm2H_add_sq hh, hgrad_ab]
      ring
    have hlap_symm : innerH h (lapH h a) (b - a) = innerH h a (lapH h (b - a)) :=
      (innerH_lapH_symm h a (b - a)).symm
    have hlap2_symm : innerH h (lapH2 h a) (b - a) = innerH h (lapH h a) (lapH h (b - a)) :=
      (innerH_comm h (lapH2 h a) (b - a)).trans
        ((innerH_lapH2 h (b - a) a).trans (innerH_comm h _ _))
    have hvar_split : innerH h (varChemPot h ε a) (b - a) =
        innerH h (fun p ↦ a p ^ 3 - ε * a p) (b - a) +
          innerH h a (b - a) + 2 * innerH h (lapH h a) (b - a) +
          innerH h (lapH2 h a) (b - a) := by
      have hdecomp : varChemPot h ε a =
          (fun p ↦ a p ^ 3 - ε * a p) + a + (2 : ℝ) • lapH h a + lapH2 h a := by
        ext p; simp [varChemPot]
      rw [hdecomp, innerH_add_left, innerH_add_left, innerH_add_left, innerH_smul_left]
    have hnorm_b : norm2H h b ^ 2 =
        norm2H h a ^ 2 + 2 * innerH h a (b - a) + norm2H h (b - a) ^ 2 := by
      have hb_eq : b = a + (b - a) := by ext p; simp
      conv_lhs => rw [hb_eq]
      exact norm2H_add_sq hh a (b - a)
    have hnorm_lap_b : norm2H h (lapH h b) ^ 2 =
        norm2H h (lapH h a) ^ 2 + 2 * innerH h (lapH h a) (lapH h (b - a)) +
          norm2H h (lapH h (b - a)) ^ 2 := by
      have hlap_eq : lapH h b = lapH h a + lapH h (b - a) := by
        ext p; simp [lapH_apply]; ring
      conv_lhs => rw [hlap_eq]
      exact norm2H_add_sq hh (lapH h a) (lapH h (b - a))
    have hlap_inner_b : innerH h b (lapH h b) =
        innerH h a (lapH h a) + 2 * innerH h a (lapH h (b - a)) +
          innerH h (b - a) (lapH h (b - a)) := by
      have hb_eq : b = a + (b - a) := by ext p; simp
      have hlb_eq : lapH h b = lapH h a + lapH h (b - a) := by ext p; simp [lapH_apply]; ring
      conv_lhs => rw [hlb_eq, hb_eq]
      rw [innerH_add_left, innerH_add_right, innerH_add_right]
      simp only [add_sub_cancel_left]
      rw [(innerH_lapH_symm h (b - a) a).trans (innerH_comm h _ _)]
      ring
    have hlin : innerH h (varChemPot h ε a) (b - a) +
        (1 / 2) * norm2H h (b - a + lapH h (b - a)) ^ 2 =
        innerH h (fun p ↦ a p ^ 3 - ε * a p) (b - a) +
          ((1 / 2) * norm2H h b ^ 2 - gradNorm2H h b ^ 2 + (1 / 2) * norm2H h (lapH h b) ^ 2) -
          ((1 / 2) * norm2H h a ^ 2 - gradNorm2H h a ^ 2 + (1 / 2) * norm2H h (lapH h a) ^ 2) := by
      rw [hvar_split, hlap_symm, hlap2_symm, hquad_norm, hgrad_a, hgrad_b, hgrad_ab,
        hnorm_b, hnorm_lap_b, hlap_inner_b]
      have hfun_comm : (fun p ↦ -(a p * ε) + a p ^ 3) = (fun p ↦ -(ε * a p) + a p ^ 3) := by
        ext p; ring
      ring_nf
      rw [hfun_comm]
      ring
    have hpt : (1 / 4) * innerH h (fun p ↦ b p ^ 4) (fun _ ↦ 1) -
        (1 / 4) * innerH h (fun p ↦ a p ^ 4) (fun _ ↦ 1) -
        innerH h (fun p ↦ a p ^ 3 - ε * a p) (b - a) -
        (ε / 2) * (norm2H h b ^ 2 - norm2H h a ^ 2) ≤
        κ * norm2H h (b - a) ^ 2 := by
      rw [innerH_def, innerH_def, innerH_def, norm2H_sq hh, norm2H_sq hh, norm2H_sq hh,
        innerH_def, innerH_def, innerH_def]
      simp only [mul_one, Pi.sub_apply, ← sq]
      have hsum_le : ∑ p : GridIdx N,
          ((1 / 4) * b p ^ 4 - (1 / 4) * a p ^ 4 - (a p ^ 3 - ε * a p) * (b p - a p) -
            (ε / 2) * (b p ^ 2 - a p ^ 2)) ≤
          ∑ p : GridIdx N, κ * (b p - a p) ^ 2 :=
        Finset.sum_le_sum fun p _ ↦
          quartic_diff_bound hκ
            ((abs_apply_le_normInfH a p).trans ha)
            ((abs_apply_le_normInfH b p).trans hb)
      have hmul_le := mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hh 3)
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hmul_le ⊢
      linarith
    rw [energyH_def, energyH_def]
    linarith
  have h1 := hstep u utilde hu hutilde
  have h2 := hstep utilde unext hutilde hunext
  linarith

private lemma mode_k_quadratic_nonpos {mu x c2 : ℝ} (hmu_pos : 0 < mu) (hx_pos : 0 < x)
    (hc2_pos : 0 < c2) (hc2_eq : c2 = (x - 1 + Real.exp (-x)) / x)
    (y1 y2 pot_u pot_utilde diff_pot : ℂ)
    (hpot_u : pot_u = ((-(mu / (1 - Real.exp (-x))) : ℝ) : ℂ) * y1)
    (hdiff_pot : diff_pot = ((-(mu / c2) : ℝ) : ℂ) * y2)
    (hpot_utilde : pot_utilde = (Real.exp (-x) : ℂ) * pot_u + diff_pot) :
    (pot_u * star y1).re + (pot_utilde * star y2).re +
      mu * ‖y1‖ ^ 2 + mu * ‖y2‖ ^ 2 ≤ 0 := by
  set e := Real.exp (-x)
  have he_pos : 0 < e := Real.exp_pos (-x)
  have he_lt1 : e < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have h1e_pos : 0 < 1 - e := sub_pos.mpr he_lt1
  have hpot_utilde_rew : pot_utilde =
      ((-(mu * e / (1 - e)) : ℝ) : ℂ) * y1 + ((-(mu / c2) : ℝ) : ℂ) * y2 := by
    rw [hpot_utilde, hpot_u, hdiff_pot, ← mul_assoc]
    congr 2
    push_cast
    ring
  have hre_y1 : (pot_u * star y1).re = -(mu / (1 - e)) * ‖y1‖ ^ 2 := by
    rw [hpot_u, mul_assoc, Complex.re_ofReal_mul]
    have hconj : (y1 * star y1).re = ‖y1‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hconj]
  have hre_y2 : (pot_utilde * star y2).re =
      -(mu * e / (1 - e)) * (y1 * star y2).re - (mu / c2) * ‖y2‖ ^ 2 := by
    rw [hpot_utilde_rew, add_mul, Complex.add_re, mul_assoc, Complex.re_ofReal_mul,
      mul_assoc, Complex.re_ofReal_mul]
    have hconj : (y2 * star y2).re = ‖y2‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hconj]
    ring
  have hcross : -(e / (1 - e)) * (y1 * star y2).re ≤ (e / (1 - e)) * (‖y1‖ * ‖y2‖) := by
    have h1 : |(y1 * star y2).re| ≤ ‖y1‖ * ‖y2‖ := by
      calc |(y1 * star y2).re| ≤ ‖y1 * star y2‖ := Complex.abs_re_le_norm _
        _ = ‖y1‖ * ‖star y2‖ := norm_mul _ _
        _ = ‖y1‖ * ‖y2‖ := by rw [norm_star]
    have h2 : -(‖y1‖ * ‖y2‖) ≤ (y1 * star y2).re := (abs_le.mp h1).1
    have hratio : 0 ≤ e / (1 - e) := div_nonneg he_pos.le h1e_pos.le
    nlinarith
  have hc2x_eq : c2 * x = x - 1 + e := by
    rw [hc2_eq]
    field_simp [hx_pos.ne']
  have hx1e_pos : 0 < x - 1 + e := by
    rw [← hc2x_eq]
    exact mul_pos hc2_pos hx_pos
  have hexp_ge : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have he_le : e ≤ 1 / (1 + x) := by
    dsimp [e]
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) hexp_ge
  have hpoly_nonneg : 0 ≤ 3 * e ^ 2 - (x + 7) * e + 4 := by
    have h1x_pos : 0 < 1 + x := by linarith
    have h1x_le1 : 1 / (1 + x) ≤ 1 := by
      rw [div_le_one h1x_pos]
      linarith
    have hval : 3 * (1 / (1 + x)) ^ 2 - (x + 7) * (1 / (1 + x)) + 4 =
        3 * x ^ 2 / (1 + x) ^ 2 := by
      field_simp [h1x_pos.ne']
      ring
    have hdiff : (3 * e ^ 2 - (x + 7) * e + 4) -
        (3 * (1 / (1 + x)) ^ 2 - (x + 7) * (1 / (1 + x)) + 4) =
        (1 / (1 + x) - e) * ((x + 7) - 3 * (1 / (1 + x) + e)) := by ring
    have hdiff_nonneg : 0 ≤ (1 / (1 + x) - e) * ((x + 7) - 3 * (1 / (1 + x) + e)) :=
      mul_nonneg (by linarith) (by linarith)
    have hval_nonneg : 0 ≤ 3 * x ^ 2 / (1 + x) ^ 2 := by positivity
    linarith
  have hpos_scale : 0 < 4 * (1 - e) * (x - 1 + e) := by positivity
  have hinv_c2 : 1 - 1 / c2 = -(1 - e) / (x - 1 + e) := by
    rw [hc2_eq, one_div_div]
    field_simp [hx1e_pos.ne']
    ring
  have hscale : 4 * (1 - e) * (x - 1 + e) *
      (-(e / (1 - e)) * ‖y1‖ ^ 2 + (e / (1 - e)) * (‖y1‖ * ‖y2‖) +
        (1 - 1 / c2) * ‖y2‖ ^ 2) =
      -4 * e * (x - 1 + e) * (‖y1‖ - (1 / 2) * ‖y2‖) ^ 2 -
        (3 * e ^ 2 - (x + 7) * e + 4) * ‖y2‖ ^ 2 := by
    rw [hinv_c2]
    field_simp [h1e_pos.ne', hx1e_pos.ne']
    ring
  have hterm1 : -4 * e * (x - 1 + e) * (‖y1‖ - (1 / 2) * ‖y2‖) ^ 2 ≤ 0 := by
    have : 0 ≤ 4 * e * (x - 1 + e) * (‖y1‖ - (1 / 2) * ‖y2‖) ^ 2 := by positivity
    linarith
  have hterm2 : -(3 * e ^ 2 - (x + 7) * e + 4) * ‖y2‖ ^ 2 ≤ 0 := by
    have : 0 ≤ (3 * e ^ 2 - (x + 7) * e + 4) * ‖y2‖ ^ 2 := by positivity
    linarith
  have hquad_pos : -(e / (1 - e)) * ‖y1‖ ^ 2 + (e / (1 - e)) * (‖y1‖ * ‖y2‖) +
      (1 - 1 / c2) * ‖y2‖ ^ 2 ≤ 0 := by
    nlinarith
  have hquad : -(e / (1 - e)) * ‖y1‖ ^ 2 - (e / (1 - e)) * (y1 * star y2).re +
      (1 - 1 / c2) * ‖y2‖ ^ 2 ≤ 0 := by
    linarith
  have hmode_eq :
      (pot_u * star y1).re + (pot_utilde * star y2).re +
        mu * ‖y1‖ ^ 2 + mu * ‖y2‖ ^ 2 =
      mu * (-(e / (1 - e)) * ‖y1‖ ^ 2 - (e / (1 - e)) * (y1 * star y2).re +
        (1 - 1 / c2) * ‖y2‖ ^ 2) := by
    rw [hre_y1, hre_y2]
    field_simp [h1e_pos.ne', hc2_pos.ne']
    ring
  rw [hmode_eq]
  exact mul_nonpos_of_nonneg_of_nonpos hmu_pos.le hquad

/-- **Lemma 2.3**: single-step discrete energy dissipation
$E_h(u^{n+1}) \le E_h(u^n)$ for the ETDRK2 scheme under $\kappa \ge \frac{3 M_0^2 - \varepsilon}{2}$
for any time step $\tau > 0$. -/
theorem lem_energy_stab_1 {L ε κ τ : ℝ} (hL : 0 < L) (hκ0 : 0 < κ) (hτ : 0 < τ)
    (u : GridFun N) {M0 : ℝ}
    (hu : normInfH N u ≤ M0)
    (hutilde : normInfH N (etdrk2Stage1 L ε κ τ N u) ≤ M0)
    (hunext : normInfH N (etdrk2Step L ε κ τ N u) ≤ M0)
    (hκ : (3 * M0 ^ 2 - ε) / 2 ≤ κ) :
    energyH ε (meshSize L N) (etdrk2Step L ε κ τ N u) ≤ energyH ε (meshSize L N) u := by
  have hh : 0 ≤ meshSize L N := meshSize_nonneg N hL.le
  set utilde := etdrk2Stage1 L ε κ τ N u
  set unext := etdrk2Step L ε κ τ N u
  have htwo := energyH_sub_le_two_stage hh hκ hu hutilde hunext
  have heven0 : ∀ k : GridIdx N,
      phi0 (τ * stabEig3D L κ N (-k)) = phi0 (τ * stabEig3D L κ N k) := fun k ↦ by
    rw [stabEig3D_neg hL]
  have heven1 : ∀ k : GridIdx N,
      phi1 (τ * stabEig3D L κ N (-k)) = phi1 (τ * stabEig3D L κ N k) := fun k ↦ by
    rw [stabEig3D_neg hL]
  have heven2 : ∀ k : GridIdx N,
      phi2 (τ * stabEig3D L κ N (-k)) = phi2 (τ * stabEig3D L κ N k) := fun k ↦ by
    rw [stabEig3D_neg hL]
  have hdft_pot : ∀ (v : GridFun N) (k : GridIdx N),
      dft3D N (fun p ↦ (varChemPot (meshSize L N) ε v p : ℂ)) k =
        dft3D N (fun p ↦ (stabNonlinPot ε κ v p : ℂ)) k +
          (((1 - lapEig3D L N k) ^ 2 + κ : ℝ) : ℂ) *
            dft3D N (fun p ↦ (v p : ℂ)) k := by
    intro v k
    have hfun : (fun p : GridIdx N ↦ (varChemPot (meshSize L N) ε v p : ℂ)) =
        (fun p ↦ (stabNonlinPot ε κ v p : ℂ)) +
          (((1 + κ : ℝ) : ℂ) • (fun p ↦ (v p : ℂ)) +
            ((2 : ℂ) • (fun p ↦ (lapH (meshSize L N) v p : ℂ)) +
              (fun p ↦ (lapH2 (meshSize L N) v p : ℂ)))) := by
      ext p
      rw [varChemPot_eq_stab (meshSize L N) ε κ v]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
        Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    rw [hfun, dft3D_add, dft3D_add, dft3D_add, dft3D_smul, dft3D_smul, dft3D_lapH hL,
      dft3D_lapH2 hL]
    push_cast
    ring
  have hdft_y1 : ∀ k : GridIdx N,
      dft3D N (fun p ↦ ((utilde - u) p : ℂ)) k =
        (-(τ * lapEig3D L N k * phi1 (τ * stabEig3D L κ N k)) : ℂ) *
          dft3D N (fun p ↦ (varChemPot (meshSize L N) ε u p : ℂ)) k := by
    intro k
    have hy1_eq : utilde - u =
        (-τ) • opGh L κ τ N (opLKappa (meshSize L N) κ u) +
          τ • opGh L κ τ N (nonlinFKappa (meshSize L N) ε κ u) := by
      have h1 := expNegTauLKappa_sub_self (κ := κ) (τ := τ) hL u
      have h2 := etdrk2Stage1_sub_expNeg L ε κ τ u
      ext p
      have hp1 := congrFun h1 p
      have hp2 := congrFun h2 p
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, utilde] at hp1 hp2 ⊢
      linarith
    have hfun : (fun p : GridIdx N ↦ ((utilde - u) p : ℂ)) =
        ((-τ : ℝ) : ℂ) •
            (fun p ↦ (opGh L κ τ N (opLKappa (meshSize L N) κ u) p : ℂ)) +
          (τ : ℂ) • (fun p ↦ (opGh L κ τ N (nonlinFKappa (meshSize L N) ε κ u) p : ℂ)) := by
      rw [hy1_eq]
      ext p
      simp
    rw [hfun, dft3D_add, dft3D_smul, dft3D_smul, opGh_def, dft3D_spectralOp3D heven1,
      dft3D_spectralOp3D heven1, opLKappa_eq_spectralOp3D hL,
      dft3D_spectralOp3D (stabEig3D_neg hL), ← lapH_stabNonlinPot_eq, dft3D_lapH hL,
      hdft_pot u k]
    rw [stabEig3D_def]
    push_cast
    ring
  have hdft_y2 : ∀ k : GridIdx N,
      dft3D N (fun p ↦ ((unext - utilde) p : ℂ)) k =
        (-(τ * lapEig3D L N k * phi2 (τ * stabEig3D L κ N k)) : ℂ) *
          (dft3D N (fun p ↦ (stabNonlinPot ε κ utilde p : ℂ)) k -
            dft3D N (fun p ↦ (stabNonlinPot ε κ u p : ℂ)) k) := by
    intro k
    have hy2_eq : unext - utilde =
        τ • opGh1 L κ τ N
          (lapH (meshSize L N) (stabNonlinPot ε κ utilde) -
            lapH (meshSize L N) (stabNonlinPot ε κ u)) := by
      rw [lapH_stabNonlinPot_eq, lapH_stabNonlinPot_eq]
      ext p
      simp [unext, utilde, etdrk2Step]
    have hfun : (fun p : GridIdx N ↦ ((unext - utilde) p : ℂ)) =
        (τ : ℂ) • (fun p ↦ (opGh1 L κ τ N
          (lapH (meshSize L N) (stabNonlinPot ε κ utilde) -
            lapH (meshSize L N) (stabNonlinPot ε κ u)) p : ℂ)) := by
      rw [hy2_eq]; ext p; simp
    have hsub_fun : (fun p : GridIdx N ↦
        ((lapH (meshSize L N) (stabNonlinPot ε κ utilde) -
          lapH (meshSize L N) (stabNonlinPot ε κ u)) p : ℂ)) =
        (fun p ↦ (lapH (meshSize L N) (stabNonlinPot ε κ utilde) p : ℂ)) +
          (-1 : ℂ) • (fun p ↦ (lapH (meshSize L N) (stabNonlinPot ε κ u) p : ℂ)) := by
      ext p; simp [sub_eq_add_neg]
    rw [hfun, dft3D_smul, opGh1_def, dft3D_spectralOp3D heven2, hsub_fun, dft3D_add, dft3D_smul,
      dft3D_lapH hL, dft3D_lapH hL]
    ring
  have hdft_pot_utilde : ∀ k : GridIdx N,
      dft3D N (fun p ↦ (varChemPot (meshSize L N) ε utilde p : ℂ)) k =
        (phi0 (τ * stabEig3D L κ N k) : ℂ) *
          dft3D N (fun p ↦ (varChemPot (meshSize L N) ε u p : ℂ)) k +
          (dft3D N (fun p ↦ (stabNonlinPot ε κ utilde p : ℂ)) k -
            dft3D N (fun p ↦ (stabNonlinPot ε κ u p : ℂ)) k) := by
    intro k
    have hu_utilde : dft3D N (fun p ↦ (utilde p : ℂ)) k =
        dft3D N (fun p ↦ (u p : ℂ)) k + dft3D N (fun p ↦ ((utilde - u) p : ℂ)) k := by
      have hfun : (fun p : GridIdx N ↦ (utilde p : ℂ)) =
          (fun p ↦ (u p : ℂ)) + (fun p ↦ ((utilde - u) p : ℂ)) := by
        ext p; simp
      rw [hfun, dft3D_add]
    rw [hdft_pot utilde k, hu_utilde, hdft_pot u k, hdft_y1 k, hdft_pot u k]
    have hmul : (τ * stabEig3D L κ N k) * phi1 (τ * stabEig3D L κ N k) =
        1 - Real.exp (-(τ * stabEig3D L κ N k)) := mul_phi1 _
    have hcoeff : 1 - ((1 - lapEig3D L N k) ^ 2 + κ) *
        (τ * lapEig3D L N k * phi1 (τ * stabEig3D L κ N k)) =
        phi0 (τ * stabEig3D L κ N k) := by
      rw [stabEig3D_def] at hmul ⊢
      rw [phi0_def]
      linarith
    have hcoeffC : (1 : ℂ) - (((1 - lapEig3D L N k) ^ 2 + κ : ℝ) : ℂ) *
        ((τ * lapEig3D L N k * phi1 (τ * stabEig3D L κ N k) : ℝ) : ℂ) =
        (phi0 (τ * stabEig3D L κ N k) : ℂ) := by
      exact_mod_cast hcoeff
    calc dft3D N (fun p ↦ (stabNonlinPot ε κ utilde p : ℂ)) k +
          (((1 - lapEig3D L N k) ^ 2 + κ : ℝ) : ℂ) *
            (dft3D N (fun p ↦ (u p : ℂ)) k +
              (-(τ * lapEig3D L N k * phi1 (τ * stabEig3D L κ N k)) : ℂ) *
                (dft3D N (fun p ↦ (stabNonlinPot ε κ u p : ℂ)) k +
                  (((1 - lapEig3D L N k) ^ 2 + κ : ℝ) : ℂ) * dft3D N (fun p ↦ (u p : ℂ)) k))
        = ((1 : ℂ) - (((1 - lapEig3D L N k) ^ 2 + κ : ℝ) : ℂ) *
              ((τ * lapEig3D L N k * phi1 (τ * stabEig3D L κ N k) : ℝ) : ℂ)) *
            (dft3D N (fun p ↦ (stabNonlinPot ε κ u p : ℂ)) k +
              (((1 - lapEig3D L N k) ^ 2 + κ : ℝ) : ℂ) * dft3D N (fun p ↦ (u p : ℂ)) k) +
            (dft3D N (fun p ↦ (stabNonlinPot ε κ utilde p : ℂ)) k -
              dft3D N (fun p ↦ (stabNonlinPot ε κ u p : ℂ)) k) := by
            push_cast
            ring
      _ = (phi0 (τ * stabEig3D L κ N k) : ℂ) *
            (dft3D N (fun p ↦ (stabNonlinPot ε κ u p : ℂ)) k +
              (((1 - lapEig3D L N k) ^ 2 + κ : ℝ) : ℂ) * dft3D N (fun p ↦ (u p : ℂ)) k) +
            (dft3D N (fun p ↦ (stabNonlinPot ε κ utilde p : ℂ)) k -
              dft3D N (fun p ↦ (stabNonlinPot ε κ u p : ℂ)) k) := by rw [hcoeffC]
  have hrhs_le :
      innerH (meshSize L N) (varChemPot (meshSize L N) ε u) (utilde - u) +
        innerH (meshSize L N) (varChemPot (meshSize L N) ε utilde) (unext - utilde) +
        (1 / 2) * norm2H (meshSize L N) (utilde - u + lapH (meshSize L N) (utilde - u)) ^ 2 +
        κ * norm2H (meshSize L N) (utilde - u) ^ 2 +
        (1 / 2) *
          norm2H (meshSize L N) (unext - utilde + lapH (meshSize L N) (unext - utilde)) ^ 2 +
        κ * norm2H (meshSize L N) (unext - utilde) ^ 2 ≤ 0 := by
    have hnorm_shift : ∀ v : GridFun N,
        (1 / 2) * norm2H (meshSize L N) (v + lapH (meshSize L N) v) ^ 2 +
          κ * norm2H (meshSize L N) v ^ 2 ≤
          L ^ 3 * ∑ k : GridIdx N,
            ((1 - lapEig3D L N k) ^ 2 + κ) * ‖dft3D N (fun p ↦ (v p : ℂ)) k‖ ^ 2 := by
      intro v
      rw [norm2H_sq_eq_sum_dft3D hL, norm2H_sq_eq_sum_dft3D hL,
        mul_left_comm (1 / 2 : ℝ) (L ^ 3), mul_left_comm κ (L ^ 3), ← mul_add]
      conv_lhs => rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (pow_nonneg hL.le 3)
      have hfun : (fun p : GridIdx N ↦ ((v + lapH (meshSize L N) v) p : ℂ)) =
          (fun p ↦ (v p : ℂ)) + (fun p ↦ (lapH (meshSize L N) v p : ℂ)) := by
        ext p; simp
      rw [hfun, dft3D_add, dft3D_lapH hL]
      have hfac : dft3D N (fun p ↦ (v p : ℂ)) k +
          (-(lapEig3D L N k : ℂ)) * dft3D N (fun p ↦ (v p : ℂ)) k =
          ((1 - lapEig3D L N k : ℝ) : ℂ) * dft3D N (fun p ↦ (v p : ℂ)) k := by
        push_cast; ring
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      nlinarith [sq_nonneg (1 - lapEig3D L N k), sq_nonneg ‖dft3D N (fun p ↦ (v p : ℂ)) k‖]
    have hsum_bound :
        innerH (meshSize L N) (varChemPot (meshSize L N) ε u) (utilde - u) +
          innerH (meshSize L N) (varChemPot (meshSize L N) ε utilde) (unext - utilde) +
          (1 / 2) * norm2H (meshSize L N) (utilde - u + lapH (meshSize L N) (utilde - u)) ^ 2 +
          κ * norm2H (meshSize L N) (utilde - u) ^ 2 +
          (1 / 2) *
            norm2H (meshSize L N) (unext - utilde + lapH (meshSize L N) (unext - utilde)) ^ 2 +
          κ * norm2H (meshSize L N) (unext - utilde) ^ 2 ≤
        L ^ 3 * ∑ k : GridIdx N,
          ((dft3D N (fun p ↦ (varChemPot (meshSize L N) ε u p : ℂ)) k *
              star (dft3D N (fun p ↦ ((utilde - u) p : ℂ)) k)).re +
            (dft3D N (fun p ↦ (varChemPot (meshSize L N) ε utilde p : ℂ)) k *
              star (dft3D N (fun p ↦ ((unext - utilde) p : ℂ)) k)).re +
            ((1 - lapEig3D L N k) ^ 2 + κ) *
              ‖dft3D N (fun p ↦ ((utilde - u) p : ℂ)) k‖ ^ 2 +
            ((1 - lapEig3D L N k) ^ 2 + κ) *
              ‖dft3D N (fun p ↦ ((unext - utilde) p : ℂ)) k‖ ^ 2) := by
      have hns1 := hnorm_shift (utilde - u)
      have hns2 := hnorm_shift (unext - utilde)
      rw [innerH_eq_sum_dft3D L, innerH_eq_sum_dft3D L]
      have hrhs_eq :
          L ^ 3 * ∑ k : GridIdx N,
              (dft3D N (fun p ↦ (varChemPot (meshSize L N) ε u p : ℂ)) k *
                star (dft3D N (fun p ↦ ((utilde - u) p : ℂ)) k)).re +
            L ^ 3 * ∑ k : GridIdx N,
              (dft3D N (fun p ↦ (varChemPot (meshSize L N) ε utilde p : ℂ)) k *
                star (dft3D N (fun p ↦ ((unext - utilde) p : ℂ)) k)).re +
            L ^ 3 * ∑ k : GridIdx N,
              ((1 - lapEig3D L N k) ^ 2 + κ) *
                ‖dft3D N (fun p ↦ ((utilde - u) p : ℂ)) k‖ ^ 2 +
            L ^ 3 * ∑ k : GridIdx N,
              ((1 - lapEig3D L N k) ^ 2 + κ) *
                ‖dft3D N (fun p ↦ ((unext - utilde) p : ℂ)) k‖ ^ 2 =
          L ^ 3 * ∑ k : GridIdx N,
            ((dft3D N (fun p ↦ (varChemPot (meshSize L N) ε u p : ℂ)) k *
                star (dft3D N (fun p ↦ ((utilde - u) p : ℂ)) k)).re +
              (dft3D N (fun p ↦ (varChemPot (meshSize L N) ε utilde p : ℂ)) k *
                star (dft3D N (fun p ↦ ((unext - utilde) p : ℂ)) k)).re +
              ((1 - lapEig3D L N k) ^ 2 + κ) *
                ‖dft3D N (fun p ↦ ((utilde - u) p : ℂ)) k‖ ^ 2 +
              ((1 - lapEig3D L N k) ^ 2 + κ) *
                ‖dft3D N (fun p ↦ ((unext - utilde) p : ℂ)) k‖ ^ 2) := by
        rw [← mul_add, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
      linarith
    refine hsum_bound.trans (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hL.le 3)
      (Finset.sum_nonpos fun k _ ↦ ?_))
    by_cases hk : k = 0
    · subst hk
      rw [hdft_y1 0, hdft_y2 0]
      simp only [lapEig3D_zero, mul_zero, zero_mul, neg_zero, Complex.ofReal_zero, star_zero,
        Complex.zero_re, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, le_refl]
    · have hlam_pos : 0 < lapEig3D L N k := lapEig3D_pos hL hk
      have hmu_pos : 0 < (1 - lapEig3D L N k) ^ 2 + κ := by positivity
      have hx_pos : 0 < τ * stabEig3D L κ N k := mul_pos hτ (stabEig3D_pos hL hκ0 hk)
      have hx_eq : τ * stabEig3D L κ N k = τ * ((1 - lapEig3D L N k) ^ 2 + κ) * lapEig3D L N k := by
        rw [stabEig3D_def]; ring
      have he_lt1 : Real.exp (-(τ * stabEig3D L κ N k)) < 1 := by
        rw [Real.exp_lt_one_iff]; linarith
      have h1e_pos : 0 < 1 - Real.exp (-(τ * stabEig3D L κ N k)) := sub_pos.mpr he_lt1
      have hmul1 := mul_phi1 (τ * stabEig3D L κ N k)
      have hxphi1 : τ * lapEig3D L N k * phi1 (τ * stabEig3D L κ N k) =
          (1 - Real.exp (-(τ * stabEig3D L κ N k))) / ((1 - lapEig3D L N k) ^ 2 + κ) := by
        rw [eq_div_iff hmu_pos.ne']
        calc τ * lapEig3D L N k * phi1 (τ * stabEig3D L κ N k) * ((1 - lapEig3D L N k) ^ 2 + κ)
            = (τ * ((1 - lapEig3D L N k) ^ 2 + κ) * lapEig3D L N k) *
                phi1 (τ * stabEig3D L κ N k) := by ring
          _ = (τ * stabEig3D L κ N k) * phi1 (τ * stabEig3D L κ N k) := by rw [← hx_eq]
          _ = 1 - Real.exp (-(τ * stabEig3D L κ N k)) := hmul1
      have hmul2 := sq_mul_phi2 (τ * stabEig3D L κ N k)
      have hc2_pos : 0 < (τ * stabEig3D L κ N k) * phi2 (τ * stabEig3D L κ N k) :=
        mul_pos hx_pos (phi2_pos hx_pos.le)
      have hc2_eq : (τ * stabEig3D L κ N k) * phi2 (τ * stabEig3D L κ N k) =
          (τ * stabEig3D L κ N k - 1 + Real.exp (-(τ * stabEig3D L κ N k))) /
            (τ * stabEig3D L κ N k) := by
        rw [eq_div_iff hx_pos.ne']
        linarith [show (τ * stabEig3D L κ N k) *
          ((τ * stabEig3D L κ N k) * phi2 (τ * stabEig3D L κ N k)) =
          (τ * stabEig3D L κ N k) ^ 2 * phi2 (τ * stabEig3D L κ N k) by ring]
      have hxphi2 : τ * lapEig3D L N k * phi2 (τ * stabEig3D L κ N k) =
          ((τ * stabEig3D L κ N k) * phi2 (τ * stabEig3D L κ N k)) /
            ((1 - lapEig3D L N k) ^ 2 + κ) := by
        rw [eq_div_iff hmu_pos.ne']
        calc τ * lapEig3D L N k * phi2 (τ * stabEig3D L κ N k) * ((1 - lapEig3D L N k) ^ 2 + κ)
            = (τ * ((1 - lapEig3D L N k) ^ 2 + κ) * lapEig3D L N k) *
                phi2 (τ * stabEig3D L κ N k) := by ring
          _ = (τ * stabEig3D L κ N k) * phi2 (τ * stabEig3D L κ N k) := by rw [← hx_eq]
      have hpot_u : dft3D N (fun p ↦ (varChemPot (meshSize L N) ε u p : ℂ)) k =
          (((-(((1 - lapEig3D L N k) ^ 2 + κ) /
            (1 - Real.exp (-(τ * stabEig3D L κ N k))))) : ℝ) : ℂ) *
            dft3D N (fun p ↦ ((utilde - u) p : ℂ)) k := by
        have hy1_k := hdft_y1 k
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hxphi1] at hy1_k
        have hinv : (-((((1 - Real.exp (-(τ * stabEig3D L κ N k))) /
            ((1 - lapEig3D L N k) ^ 2 + κ)) : ℝ) : ℂ)) *
            (((-(((1 - lapEig3D L N k) ^ 2 + κ) /
              (1 - Real.exp (-(τ * stabEig3D L κ N k))))) : ℝ) : ℂ) = 1 := by
          have hinvR : (-((1 - Real.exp (-(τ * stabEig3D L κ N k))) /
              ((1 - lapEig3D L N k) ^ 2 + κ))) *
              (-(((1 - lapEig3D L N k) ^ 2 + κ) /
                (1 - Real.exp (-(τ * stabEig3D L κ N k))))) = 1 := by
            field_simp [h1e_pos.ne', hmu_pos.ne']
          exact_mod_cast hinvR
        calc dft3D N (fun p ↦ (varChemPot (meshSize L N) ε u p : ℂ)) k
            = 1 * dft3D N (fun p ↦ (varChemPot (meshSize L N) ε u p : ℂ)) k := by ring
          _ = (((-(((1 - lapEig3D L N k) ^ 2 + κ) /
                (1 - Real.exp (-(τ * stabEig3D L κ N k))))) : ℝ) : ℂ) *
              ((-((((1 - Real.exp (-(τ * stabEig3D L κ N k))) /
                ((1 - lapEig3D L N k) ^ 2 + κ)) : ℝ) : ℂ)) *
                dft3D N (fun p ↦ (varChemPot (meshSize L N) ε u p : ℂ)) k) := by
              rw [← mul_assoc, mul_comm (((-(((1 - lapEig3D L N k) ^ 2 + κ) /
                (1 - Real.exp (-(τ * stabEig3D L κ N k))))) : ℝ) : ℂ), hinv]
          _ = (((-(((1 - lapEig3D L N k) ^ 2 + κ) /
                (1 - Real.exp (-(τ * stabEig3D L κ N k))))) : ℝ) : ℂ) *
              dft3D N (fun p ↦ ((utilde - u) p : ℂ)) k := by rw [← hy1_k]
      have hdiff_pot : dft3D N (fun p ↦ (stabNonlinPot ε κ utilde p : ℂ)) k -
          dft3D N (fun p ↦ (stabNonlinPot ε κ u p : ℂ)) k =
          (((-(((1 - lapEig3D L N k) ^ 2 + κ) /
            ((τ * stabEig3D L κ N k) * phi2 (τ * stabEig3D L κ N k)))) : ℝ) : ℂ) *
            dft3D N (fun p ↦ ((unext - utilde) p : ℂ)) k := by
        have hy2_k := hdft_y2 k
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hxphi2] at hy2_k
        have hinv : (-(((((τ * stabEig3D L κ N k) * phi2 (τ * stabEig3D L κ N k)) /
            ((1 - lapEig3D L N k) ^ 2 + κ)) : ℝ) : ℂ)) *
            (((-(((1 - lapEig3D L N k) ^ 2 + κ) /
              ((τ * stabEig3D L κ N k) * phi2 (τ * stabEig3D L κ N k)))) : ℝ) : ℂ) = 1 := by
          have hinvR : (-(((τ * stabEig3D L κ N k) * phi2 (τ * stabEig3D L κ N k)) /
              ((1 - lapEig3D L N k) ^ 2 + κ))) *
              (-(((1 - lapEig3D L N k) ^ 2 + κ) /
                ((τ * stabEig3D L κ N k) * phi2 (τ * stabEig3D L κ N k)))) = 1 := by
            rw [neg_mul_neg, div_mul_div_comm,
              mul_comm ((τ * stabEig3D L κ N k) * phi2 (τ * stabEig3D L κ N k)),
              div_self (mul_ne_zero hmu_pos.ne' hc2_pos.ne')]
          exact_mod_cast hinvR
        calc dft3D N (fun p ↦ (stabNonlinPot ε κ utilde p : ℂ)) k -
              dft3D N (fun p ↦ (stabNonlinPot ε κ u p : ℂ)) k
            = 1 * (dft3D N (fun p ↦ (stabNonlinPot ε κ utilde p : ℂ)) k -
                dft3D N (fun p ↦ (stabNonlinPot ε κ u p : ℂ)) k) := by ring
          _ = (((-(((1 - lapEig3D L N k) ^ 2 + κ) /
                ((τ * stabEig3D L κ N k) * phi2 (τ * stabEig3D L κ N k)))) : ℝ) : ℂ) *
              ((-(((((τ * stabEig3D L κ N k) * phi2 (τ * stabEig3D L κ N k)) /
                ((1 - lapEig3D L N k) ^ 2 + κ)) : ℝ) : ℂ)) *
                (dft3D N (fun p ↦ (stabNonlinPot ε κ utilde p : ℂ)) k -
                  dft3D N (fun p ↦ (stabNonlinPot ε κ u p : ℂ)) k)) := by
              rw [← mul_assoc, mul_comm (((-(((1 - lapEig3D L N k) ^ 2 + κ) /
                ((τ * stabEig3D L κ N k) * phi2 (τ * stabEig3D L κ N k)))) : ℝ) : ℂ), hinv]
          _ = (((-(((1 - lapEig3D L N k) ^ 2 + κ) /
                ((τ * stabEig3D L κ N k) * phi2 (τ * stabEig3D L κ N k)))) : ℝ) : ℂ) *
              dft3D N (fun p ↦ ((unext - utilde) p : ℂ)) k := by rw [← hy2_k]
      exact mode_k_quadratic_nonpos hmu_pos hx_pos hc2_pos hc2_eq
        _ _ _ _ _ hpot_u hdiff_pot (hdft_pot_utilde k)
  linarith

end SingleStepEnergyStability

end Papers.arxiv_2406_06272
