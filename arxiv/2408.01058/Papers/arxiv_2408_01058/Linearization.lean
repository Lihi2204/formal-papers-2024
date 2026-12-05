module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shantanu Singh, Nikolaos Bekiaris-Liberis,
   "Numerical and Lyapunov-Based Investigation of the Effect of Stenosis on Blood Transport
   Stability Using a Control-Theoretic PDE Model of Cardiovascular Flow", arXiv:2408.01058,
   https://arxiv.org/abs/2408.01058v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2408_01058.Model

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Linearized Riemann Error PDE, Boundary Reflection Coefficients, and Stenosis Percentages

This module formalizes Section IV (`\label{sec5}`, eqs. (18)–(24)) and the clinical
abdominal-aorta stenosis percentages from Section III Fig. 2 of Singh and Bekiaris-Liberis
(`arXiv:2408.01058v1`) under standard Lean axioms.

## Main declarations

- **Linearized flux matrix $\Lambda(x, t)$ (`\label{A}`, eq. (19))**: `linearizedCharSpeed₁`,
  `linearizedCharSpeed₁_def`, `linearizedCharSpeed₂`, `linearizedCharSpeed₂_def`,
  `linearizedFluxMatrix`, `linearizedFluxMatrix_def`,
  `linearizedCharSpeed₂_lt_zero_and_zero_lt_linearizedCharSpeed₁`,
  `abs_linearizedCharSpeed₂_lt_linearizedCharSpeed₁`, `contDiffOn_linearizedCharSpeed₁`,
  `contDiffOn_linearizedCharSpeed₂`.
- **Linearized reaction matrix $\Gamma(x, t)$ (`\label{B}`, eq. (20))**:
  `ArteryParams.linearizedReactionMatrix`, `ArteryParams.linearizedReactionMatrix_def`,
  `ArteryParams.continuousOn_linearizedReactionMatrix_apply`,
  `ArteryParams.hasDerivAt_riemannFrictionTerm_fst`,
  `ArteryParams.hasDerivAt_riemannFrictionTerm_snd`, `ArteryParams.hasDerivAt_riemannResidual_fst`,
  `ArteryParams.hasDerivAt_riemannResidual_snd`.
- **Linearized error PDE (`\label{Linearized_e}`, eq. (18))**:
  `ArteryParams.IsLinearizedErrorSol`, `ArteryParams.isLinearizedErrorSol_def`,
  `ArteryParams.isLinearizedErrorSol_iff_components`.
- **Boundary linearization (`\label{BC1_linear}`–`\label{b_t}`, eqs. (21)–(24))**:
  `ArteryParams.inletFlowRiemannDerivU`, `ArteryParams.inletFlowRiemannDerivV`,
  `ArteryParams.hasDerivAt_inletFlowRiemann_fst`, `ArteryParams.hasDerivAt_inletFlowRiemann_snd`,
  `ArteryParams.inletFlowRiemannDerivU_pos_of_mem_riemannSubcriticalDomain`,
  `inletReflectionCoeff`, `inletReflectionCoeff_eq_neg_div`,
  `inletReflectionCoeff_pos_and_lt_one`, `LinearizedInletBC`,
  `ArteryParams.stenosisBoundaryDerivU`, `ArteryParams.stenosisBoundaryDerivV`,
  `ArteryParams.hasDerivAt_stenosisBoundaryG_fst`, `ArteryParams.hasDerivAt_stenosisBoundaryG_snd`,
  `ArteryParams.stenosisBoundaryDerivU_at_stenosisArea`,
  `ArteryParams.stenosisBoundaryDerivV_at_stenosisArea`, `ArteryParams.outletReflectionCoeff`,
  `ArteryParams.LinearizedOutletBC`.
- **Abdominal-aorta stenosis percentages (Section III Fig. 2)**: `areaStenosisPercent`,
  `stenosisPercent_abdominalAortaParams_eq`, and the six Fig. 2 scenario theorems.

## Source correspondence

Corresponds to `BloodFlow_Lyapunov_Numerical_Analysis.tex`
(`arXiv:2408.01058v1`), Section IV (`\label{sec5}`, eqs. (18)–(24), line 432) and Section III
Fig. 2 (`\label{Flow_SecondOrder_VariableStenosis}`, line 300).

## Formalization Notes

- In Section IV, eq. (22), the prefactor $\rho^2 A_0^2 / (4^{11/2} \beta^2)$
  from eq. (13) cancels between $\partial_v g(u^*, v^*)$ and $\partial_u g(u^*, v^*)$, leaving
  $a(t) = -(3 u^*(0, t) + 5 v^*(0, t)) / (5 u^*(0, t) + 3 v^*(0, t))$ unaffected by the
  denominator typesetting issue in eq. (13).
- In Section III Fig. 2, for $r_L^+ = 0.17\,\mathrm{cm}$ with
  $r_0 = 0.55\,\mathrm{cm}$, $100 \cdot (A_0 - A_{\mathrm{s}}) / A_0$ evaluates to
  $10944 / 121 \approx 90.446\%$, rounded to $90\%$ in the caption; the remaining five radii
  match $0\%, 47.11\%, 70.25\%, 84\%, 92.56\%$ to two decimal places.
-/

public section

namespace Papers.arxiv_2408_01058

private lemma hasDerivAt_const_sub (u v : ℝ) : HasDerivAt (fun w ↦ u - w) (-1) v := by
  simpa [sub_eq_add_neg, add_comm] using (hasDerivAt_id v).neg.add_const u

private lemma hasDerivAt_vec2 {f₀ f₁ : ℝ → ℝ} {d₀ d₁ x : ℝ}
    (h₀ : HasDerivAt f₀ d₀ x) (h₁ : HasDerivAt f₁ d₁ x) :
    HasDerivAt (fun w ↦ ![f₀ w, f₁ w]) ![d₀, d₁] x := by
  let L : Fin 2 → ℝ →L[ℝ] ℝ :=
    ![ContinuousLinearMap.toSpanSingleton ℝ d₀, ContinuousLinearMap.toSpanSingleton ℝ d₁]
  have hp : HasFDerivAt (fun w i ↦ ![f₀ w, f₁ w] i) (ContinuousLinearMap.pi L) x :=
    hasFDerivAt_pi.mpr fun i ↦ by fin_cases i <;> [exact h₀.hasFDerivAt; exact h₁.hasFDerivAt]
  exact hp.hasDerivAt.congr_deriv (by ext i; fin_cases i <;> simp [L])

/-! ### 1. Linearized Characteristic Speeds and Flux Matrix $\Lambda(x, t)$ -/

/-- First linearized wave speed $\Lambda_1(x, t) = (5 u^*(x, t) + 3 v^*(x, t)) / 8$. -/
noncomputable def linearizedCharSpeed₁ (uRef vRef : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  (5 * uRef (x, t) + 3 * vRef (x, t)) / 8
theorem linearizedCharSpeed₁_def (uRef vRef : ℝ × ℝ → ℝ) (x t : ℝ) :
    linearizedCharSpeed₁ uRef vRef x t = (5 * uRef (x, t) + 3 * vRef (x, t)) / 8 := by rfl

/-- Second linearized wave speed $\Lambda_2(x, t) = (3 u^*(x, t) + 5 v^*(x, t)) / 8$. -/
noncomputable def linearizedCharSpeed₂ (uRef vRef : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  (3 * uRef (x, t) + 5 * vRef (x, t)) / 8
theorem linearizedCharSpeed₂_def (uRef vRef : ℝ × ℝ → ℝ) (x t : ℝ) :
    linearizedCharSpeed₂ uRef vRef x t = (3 * uRef (x, t) + 5 * vRef (x, t)) / 8 := by rfl

/-- Diagonal linearized transport matrix
$\Lambda(x, t) = \mathrm{diag}(\Lambda_1(x, t), \Lambda_2(x, t))$ (`\label{A}`, eq. (19)). -/
noncomputable def linearizedFluxMatrix (uRef vRef : ℝ × ℝ → ℝ) (x t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![linearizedCharSpeed₁ uRef vRef x t, linearizedCharSpeed₂ uRef vRef x t]
theorem linearizedFluxMatrix_def (uRef vRef : ℝ × ℝ → ℝ) (x t : ℝ) :
    linearizedFluxMatrix uRef vRef x t =
      Matrix.diagonal ![linearizedCharSpeed₁ uRef vRef x t,
        linearizedCharSpeed₂ uRef vRef x t] := by rfl

@[simp, grind =] theorem linearizedFluxMatrix_zero_zero (uRef vRef : ℝ × ℝ → ℝ) (x t : ℝ) :
    linearizedFluxMatrix uRef vRef x t 0 0 = linearizedCharSpeed₁ uRef vRef x t := by rfl
@[simp, grind =] theorem linearizedFluxMatrix_zero_one (uRef vRef : ℝ × ℝ → ℝ) (x t : ℝ) :
    linearizedFluxMatrix uRef vRef x t 0 1 = 0 := by rfl
@[simp, grind =] theorem linearizedFluxMatrix_one_zero (uRef vRef : ℝ × ℝ → ℝ) (x t : ℝ) :
    linearizedFluxMatrix uRef vRef x t 1 0 = 0 := by rfl
@[simp, grind =] theorem linearizedFluxMatrix_one_one (uRef vRef : ℝ × ℝ → ℝ) (x t : ℝ) :
    linearizedFluxMatrix uRef vRef x t 1 1 = linearizedCharSpeed₂ uRef vRef x t := by rfl

/-- Hetero-directional hyperbolicity $\Lambda_2(x, t) < 0 < \Lambda_1(x, t)$ along any reference
trajectory in `riemannSubcriticalDomain`. -/
theorem linearizedCharSpeed₂_lt_zero_and_zero_lt_linearizedCharSpeed₁
    {uRef vRef : ℝ × ℝ → ℝ} {x t : ℝ}
    (h : (uRef (x, t), vRef (x, t)) ∈ riemannSubcriticalDomain) :
    linearizedCharSpeed₂ uRef vRef x t < 0 ∧ 0 < linearizedCharSpeed₁ uRef vRef x t := by
  have huv := sub_pos_of_mem_riemannSubcriticalDomain h
  rw [mem_riemannSubcriticalDomain] at h
  rw [linearizedCharSpeed₂_def, linearizedCharSpeed₁_def]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Strict forward speed dominance $|\Lambda_2(x, t)| < \Lambda_1(x, t)$ along any reference
trajectory in `riemannSubcriticalDomain` (since $\Lambda_1 - |\Lambda_2| = u^* + v^* > 0$). -/
theorem abs_linearizedCharSpeed₂_lt_linearizedCharSpeed₁
    {uRef vRef : ℝ × ℝ → ℝ} {x t : ℝ}
    (h : (uRef (x, t), vRef (x, t)) ∈ riemannSubcriticalDomain) :
    |linearizedCharSpeed₂ uRef vRef x t| < linearizedCharSpeed₁ uRef vRef x t := by
  have h2 := (linearizedCharSpeed₂_lt_zero_and_zero_lt_linearizedCharSpeed₁ h).1
  rw [mem_riemannSubcriticalDomain] at h
  rw [abs_of_neg h2, linearizedCharSpeed₂_def, linearizedCharSpeed₁_def]
  linarith [h.1]

/-- Smoothness preservation of $\Lambda_1(x, t)$ on any domain $s \subseteq \mathbb{R}^2$. -/
theorem contDiffOn_linearizedCharSpeed₁ {n : WithTop ℕ∞} {s : Set (ℝ × ℝ)}
    {uRef vRef : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ n uRef s) (hv : ContDiffOn ℝ n vRef s) :
    ContDiffOn ℝ n (fun q ↦ linearizedCharSpeed₁ uRef vRef q.1 q.2) s := by
  have hfun : (fun q : ℝ × ℝ ↦ linearizedCharSpeed₁ uRef vRef q.1 q.2) =
      fun q ↦ (5 * uRef q + 3 * vRef q) / 8 := by
    ext q; exact linearizedCharSpeed₁_def uRef vRef q.1 q.2
  rw [hfun]; exact ((contDiffOn_const.mul hu).add (contDiffOn_const.mul hv)).div_const 8

/-- Smoothness preservation of $\Lambda_2(x, t)$ on any domain $s \subseteq \mathbb{R}^2$. -/
theorem contDiffOn_linearizedCharSpeed₂ {n : WithTop ℕ∞} {s : Set (ℝ × ℝ)}
    {uRef vRef : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ n uRef s) (hv : ContDiffOn ℝ n vRef s) :
    ContDiffOn ℝ n (fun q ↦ linearizedCharSpeed₂ uRef vRef q.1 q.2) s := by
  have hfun : (fun q : ℝ × ℝ ↦ linearizedCharSpeed₂ uRef vRef q.1 q.2) =
      fun q ↦ (3 * uRef q + 5 * vRef q) / 8 := by
    ext q; exact linearizedCharSpeed₂_def uRef vRef q.1 q.2
  rw [hfun]; exact ((contDiffOn_const.mul hu).add (contDiffOn_const.mul hv)).div_const 8

/-! ### 2. Linearized Reaction Matrix $\Gamma(x, t)$ and Jacobian Identities -/

namespace ArteryParams

/-- Linearized reaction/coupling matrix $\Gamma(x, t)$ (`\label{B}`, eq. (20)). -/
noncomputable def linearizedReactionMatrix (P : ArteryParams) (uRef vRef : ℝ × ℝ → ℝ)
    (x t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(5 / 8) * partialX P.L uRef x t -
        P.riemannKappa * (3 * uRef (x, t) + 5 * vRef (x, t)) / (uRef (x, t) - vRef (x, t)) ^ 5,
     (3 / 8) * partialX P.L uRef x t +
        P.riemannKappa * (5 * uRef (x, t) + 3 * vRef (x, t)) / (uRef (x, t) - vRef (x, t)) ^ 5;
     (3 / 8) * partialX P.L vRef x t -
        P.riemannKappa * (3 * uRef (x, t) + 5 * vRef (x, t)) / (uRef (x, t) - vRef (x, t)) ^ 5,
     (5 / 8) * partialX P.L vRef x t +
        P.riemannKappa * (5 * uRef (x, t) + 3 * vRef (x, t)) / (uRef (x, t) - vRef (x, t)) ^ 5]
theorem linearizedReactionMatrix_def (P : ArteryParams) (uRef vRef : ℝ × ℝ → ℝ) (x t : ℝ) :
    P.linearizedReactionMatrix uRef vRef x t =
      !![(5 / 8) * partialX P.L uRef x t -
            P.riemannKappa * (3 * uRef (x, t) + 5 * vRef (x, t)) / (uRef (x, t) - vRef (x, t)) ^ 5,
         (3 / 8) * partialX P.L uRef x t +
            P.riemannKappa * (5 * uRef (x, t) + 3 * vRef (x, t)) / (uRef (x, t) - vRef (x, t)) ^ 5;
         (3 / 8) * partialX P.L vRef x t -
            P.riemannKappa * (3 * uRef (x, t) + 5 * vRef (x, t)) / (uRef (x, t) - vRef (x, t)) ^ 5,
         (5 / 8) * partialX P.L vRef x t +
            P.riemannKappa * (5 * uRef (x, t) + 3 * vRef (x, t)) /
              (uRef (x, t) - vRef (x, t)) ^ 5] := by rfl

@[simp, grind =]
theorem linearizedReactionMatrix_zero_zero (P : ArteryParams) (uRef vRef : ℝ × ℝ → ℝ) (x t : ℝ) :
    P.linearizedReactionMatrix uRef vRef x t 0 0 =
      (5 / 8) * partialX P.L uRef x t -
        P.riemannKappa * (3 * uRef (x, t) + 5 * vRef (x, t)) / (uRef (x, t) - vRef (x, t)) ^ 5 := by
  rfl
@[simp, grind =]
theorem linearizedReactionMatrix_zero_one (P : ArteryParams) (uRef vRef : ℝ × ℝ → ℝ) (x t : ℝ) :
    P.linearizedReactionMatrix uRef vRef x t 0 1 =
      (3 / 8) * partialX P.L uRef x t +
        P.riemannKappa * (5 * uRef (x, t) + 3 * vRef (x, t)) / (uRef (x, t) - vRef (x, t)) ^ 5 := by
  rfl
@[simp, grind =]
theorem linearizedReactionMatrix_one_zero (P : ArteryParams) (uRef vRef : ℝ × ℝ → ℝ) (x t : ℝ) :
    P.linearizedReactionMatrix uRef vRef x t 1 0 =
      (3 / 8) * partialX P.L vRef x t -
        P.riemannKappa * (3 * uRef (x, t) + 5 * vRef (x, t)) / (uRef (x, t) - vRef (x, t)) ^ 5 := by
  rfl
@[simp, grind =]
theorem linearizedReactionMatrix_one_one (P : ArteryParams) (uRef vRef : ℝ × ℝ → ℝ) (x t : ℝ) :
    P.linearizedReactionMatrix uRef vRef x t 1 1 =
      (5 / 8) * partialX P.L vRef x t +
        P.riemannKappa * (5 * uRef (x, t) + 3 * vRef (x, t)) / (uRef (x, t) - vRef (x, t)) ^ 5 := by
  rfl

/-- Entrywise continuity of $\Gamma(x, t)$ on `[0, L] × [0, ∞)` for $C^1$ reference fields with
$u^*(x, t) \ne v^*(x, t)$. -/
theorem continuousOn_linearizedReactionMatrix_apply (P : ArteryParams)
    {uRef vRef : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 uRef (spaceTimeDomain P.L))
    (hv : ContDiffOn ℝ 1 vRef (spaceTimeDomain P.L))
    (hne : ∀ q ∈ spaceTimeDomain P.L, uRef q ≠ vRef q) (i j : Fin 2) :
    ContinuousOn (fun q : ℝ × ℝ ↦ P.linearizedReactionMatrix uRef vRef q.1 q.2 i j)
      (spaceTimeDomain P.L) := by
  have hux := continuousOn_partialX_of_contDiffOn P.hL hu
  have hvx := continuousOn_partialX_of_contDiffOn P.hL hv
  have hcu := hu.continuousOn; have hcv := hv.continuousOn
  have hpow_ne : ∀ q ∈ spaceTimeDomain P.L, (uRef q - vRef q) ^ 5 ≠ 0 :=
    fun q hq ↦ pow_ne_zero 5 (sub_ne_zero.mpr (hne q hq))
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, linearizedReactionMatrix_zero_zero,
      linearizedReactionMatrix_zero_one, linearizedReactionMatrix_one_zero,
      linearizedReactionMatrix_one_one] <;>
    fun_prop (disch := assumption)

private lemma riemannFrictionTerm_eq_formula_of_lt (P : ArteryParams) {u v : ℝ} (hvu : v < u) :
    P.riemannFrictionTerm u v = P.riemannKappa * (u + v) / (u - v) ^ 4 := by
  set A : ℝ := P.invRiemannA u v; set V : ℝ := invRiemannV u v
  have hA_pos : 0 < A := by
    rw [show A = P.invRiemannA u v from rfl, P.invRiemannA_eq_fourth_pow]
    exact pow_pos (div_pos (sub_pos.mpr hvu) (mul_pos (by norm_num) P.waveSpeedFactor_pos)) 4
  have hu_eq := P.riemannU_invRiemann hvu.le; have hv_eq := P.riemannV_invRiemann hvu.le
  have hfric : P.riemannFrictionTerm u v = P.Kr * (V / A) := by
    calc P.riemannFrictionTerm u v = P.riemannFrictionTerm (P.riemannU A V) (P.riemannV A V) := by
          rw [hu_eq, hv_eq]
      _ = P.Kr * (V / A) := P.riemannFrictionTerm_riemann hA_pos V
  have hV_eq : 2 * V = u + v := by
    have hu_f := P.riemannU_eq_formula A V; have hv_f := P.riemannV_eq_formula A V
    rw [hu_eq] at hu_f; rw [hv_eq] at hv_f; linarith
  have hw4 : (8 * P.waveSpeedFactor) ^ 4 = 1024 * P.β ^ 2 / (P.ρ ^ 2 * P.A₀ ^ 2) := by
    calc (8 * P.waveSpeedFactor) ^ 4 = (64 : ℝ) ^ 2 * (P.waveSpeedFactor ^ 2) ^ 2 := by ring
      _ = (64 : ℝ) ^ 2 * (P.β / (2 * P.ρ * P.A₀)) ^ 2 := by rw [P.waveSpeedFactor_sq]
      _ = 1024 * P.β ^ 2 / (P.ρ ^ 2 * P.A₀ ^ 2) := by ring
  have hA_eq : A = (P.ρ ^ 2 * P.A₀ ^ 2 / (1024 * P.β ^ 2)) * (u - v) ^ 4 := by
    rw [show A = P.invRiemannA u v from rfl, P.invRiemannA_eq_fourth_pow, div_pow, hw4]
    have hβ := P.hβ.ne'; have hρ := P.hρ.ne'; have hA₀ := P.hA₀.ne'; field_simp
  rw [hfric, P.riemannKappa_eq_512]
  have hA_ne := hA_pos.ne'; have hβ := P.hβ.ne'; have hρ := P.hρ.ne'; have hA₀ := P.hA₀.ne'
  have huv_ne : (u - v) ^ 4 ≠ 0 := pow_ne_zero 4 (sub_ne_zero.mpr hvu.ne')
  rw [hA_eq]; field_simp; linear_combination 512 * P.Kr * hV_eq

/-- Partial derivative $\partial_u f_1(u, v) = -\kappa (3 u + 5 v) / (u - v)^5$ for $v < u$. -/
theorem hasDerivAt_riemannFrictionTerm_fst (P : ArteryParams) {u v : ℝ} (hvu : v < u) :
    HasDerivAt (fun w ↦ P.riemannFrictionTerm w v)
      (-P.riemannKappa * (3 * u + 5 * v) / (u - v) ^ 5) u := by
  have huv_ne : u - v ≠ 0 := sub_ne_zero.mpr hvu.ne'
  have hnum : HasDerivAt (fun w ↦ P.riemannKappa * (w + v)) P.riemannKappa u := by
    simpa using ((hasDerivAt_id u).add_const v).const_mul P.riemannKappa
  have hden : HasDerivAt (fun w ↦ (w - v) ^ 4) (4 * (u - v) ^ 3) u := by
    simpa [Function.comp_def] using
      (hasDerivAt_pow 4 (u - v)).comp u ((hasDerivAt_id u).sub_const v)
  refine ((hnum.div hden (pow_ne_zero 4 huv_ne)).congr_deriv (by field_simp; ring)
    ).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hvu] with w hw
  exact P.riemannFrictionTerm_eq_formula_of_lt hw

/-- Partial derivative $\partial_v f_1(u, v) = \kappa (5 u + 3 v) / (u - v)^5$ for $v < u$. -/
theorem hasDerivAt_riemannFrictionTerm_snd (P : ArteryParams) {u v : ℝ} (hvu : v < u) :
    HasDerivAt (fun w ↦ P.riemannFrictionTerm u w)
      (P.riemannKappa * (5 * u + 3 * v) / (u - v) ^ 5) v := by
  have huv_ne : u - v ≠ 0 := sub_ne_zero.mpr hvu.ne'
  have hnum : HasDerivAt (fun w ↦ P.riemannKappa * (u + w)) P.riemannKappa v := by
    simpa using ((hasDerivAt_id v).const_add u).const_mul P.riemannKappa
  have hden : HasDerivAt (fun w ↦ (u - w) ^ 4) (-4 * (u - v) ^ 3) v := by
    simpa [Function.comp_def] using
      (hasDerivAt_pow 4 (u - v)).comp v (hasDerivAt_const_sub u v)
  refine ((hnum.div hden (pow_ne_zero 4 huv_ne)).congr_deriv (by field_simp; ring)
    ).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hvu] with w hw
  exact P.riemannFrictionTerm_eq_formula_of_lt hw

/-- First column of $\Gamma(x, t)$ equals $\partial_u (\mathcal{F}(u, v) Y^*_x + \mathcal{G}(u, v))$
evaluated at $(u^*(x, t), v^*(x, t))$ when $v^*(x, t) < u^*(x, t)$. -/
theorem hasDerivAt_riemannResidual_fst (P : ArteryParams) (uRef vRef : ℝ × ℝ → ℝ) {x t : ℝ}
    (hvu : vRef (x, t) < uRef (x, t)) :
    HasDerivAt
      (fun w ↦ ![((5 * w + 3 * vRef (x, t)) / 8) * partialX P.L uRef x t +
          P.riemannFrictionTerm w (vRef (x, t)),
        ((3 * w + 5 * vRef (x, t)) / 8) * partialX P.L vRef x t +
          P.riemannFrictionTerm w (vRef (x, t))])
      ![P.linearizedReactionMatrix uRef vRef x t 0 0,
        P.linearizedReactionMatrix uRef vRef x t 1 0]
      (uRef (x, t)) := by
  have hf := P.hasDerivAt_riemannFrictionTerm_fst hvu
  have h0 : HasDerivAt (fun w ↦ ((5 * w + 3 * vRef (x, t)) / 8) * partialX P.L uRef x t +
      P.riemannFrictionTerm w (vRef (x, t)))
      (P.linearizedReactionMatrix uRef vRef x t 0 0) (uRef (x, t)) := by
    have hc : HasDerivAt (fun w ↦ ((5 * w + 3 * vRef (x, t)) / 8) * partialX P.L uRef x t)
        ((5 / 8) * partialX P.L uRef x t) (uRef (x, t)) :=
      (((((hasDerivAt_id (uRef (x, t))).const_mul 5).add_const
        (3 * vRef (x, t))).div_const 8).mul_const (partialX P.L uRef x t)).congr_deriv (by ring)
    exact (hc.add hf).congr_deriv (by simp only [linearizedReactionMatrix_zero_zero]; ring)
  have h1 : HasDerivAt (fun w ↦ ((3 * w + 5 * vRef (x, t)) / 8) * partialX P.L vRef x t +
      P.riemannFrictionTerm w (vRef (x, t)))
      (P.linearizedReactionMatrix uRef vRef x t 1 0) (uRef (x, t)) := by
    have hc : HasDerivAt (fun w ↦ ((3 * w + 5 * vRef (x, t)) / 8) * partialX P.L vRef x t)
        ((3 / 8) * partialX P.L vRef x t) (uRef (x, t)) :=
      (((((hasDerivAt_id (uRef (x, t))).const_mul 3).add_const
        (5 * vRef (x, t))).div_const 8).mul_const (partialX P.L vRef x t)).congr_deriv (by ring)
    exact (hc.add hf).congr_deriv (by simp only [linearizedReactionMatrix_one_zero]; ring)
  exact hasDerivAt_vec2 h0 h1

/-- Second column of $\Gamma(x, t)$ equals
$\partial_v (\mathcal{F}(u, v) Y^*_x + \mathcal{G}(u, v))$ evaluated at $(u^*(x, t), v^*(x, t))$
when $v^*(x, t) < u^*(x, t)$. -/
theorem hasDerivAt_riemannResidual_snd (P : ArteryParams) (uRef vRef : ℝ × ℝ → ℝ) {x t : ℝ}
    (hvu : vRef (x, t) < uRef (x, t)) :
    HasDerivAt
      (fun w ↦ ![((5 * uRef (x, t) + 3 * w) / 8) * partialX P.L uRef x t +
          P.riemannFrictionTerm (uRef (x, t)) w,
        ((3 * uRef (x, t) + 5 * w) / 8) * partialX P.L vRef x t +
          P.riemannFrictionTerm (uRef (x, t)) w])
      ![P.linearizedReactionMatrix uRef vRef x t 0 1,
        P.linearizedReactionMatrix uRef vRef x t 1 1]
      (vRef (x, t)) := by
  have hf := P.hasDerivAt_riemannFrictionTerm_snd hvu
  have h0 : HasDerivAt (fun w ↦ ((5 * uRef (x, t) + 3 * w) / 8) * partialX P.L uRef x t +
      P.riemannFrictionTerm (uRef (x, t)) w)
      (P.linearizedReactionMatrix uRef vRef x t 0 1) (vRef (x, t)) := by
    have hc : HasDerivAt (fun w ↦ ((5 * uRef (x, t) + 3 * w) / 8) * partialX P.L uRef x t)
        ((3 / 8) * partialX P.L uRef x t) (vRef (x, t)) :=
      (((((hasDerivAt_id (vRef (x, t))).const_mul 3).const_add
        (5 * uRef (x, t))).div_const 8).mul_const (partialX P.L uRef x t)).congr_deriv (by ring)
    exact (hc.add hf).congr_deriv (by simp only [linearizedReactionMatrix_zero_one])
  have h1 : HasDerivAt (fun w ↦ ((3 * uRef (x, t) + 5 * w) / 8) * partialX P.L vRef x t +
      P.riemannFrictionTerm (uRef (x, t)) w)
      (P.linearizedReactionMatrix uRef vRef x t 1 1) (vRef (x, t)) := by
    have hc : HasDerivAt (fun w ↦ ((3 * uRef (x, t) + 5 * w) / 8) * partialX P.L vRef x t)
        ((5 / 8) * partialX P.L vRef x t) (vRef (x, t)) :=
      (((((hasDerivAt_id (vRef (x, t))).const_mul 5).const_add
        (3 * uRef (x, t))).div_const 8).mul_const (partialX P.L vRef x t)).congr_deriv (by ring)
    exact (hc.add hf).congr_deriv (by simp only [linearizedReactionMatrix_one_one])
  exact hasDerivAt_vec2 h0 h1

/-! ### 3. Linearized Error Hyperbolic PDE System (`\label{Linearized_e}`, eq. (18)) -/

/-- Classical $C^1$ solution predicate for the linearized error hyperbolic PDE system
$\partial_t e + \Lambda(x, t) \partial_x e + \Gamma(x, t) e = 0$ (`\label{Linearized_e}`,
eq. (18)) about a reference trajectory $(u^*, v^*)$. -/
def IsLinearizedErrorSol (P : ArteryParams) (uRef vRef eU eV : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 eU (spaceTimeDomain P.L) ∧
    ContDiffOn ℝ 1 eV (spaceTimeDomain P.L) ∧
    (∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
      ![partialT eU x t, partialT eV x t] +
        Matrix.mulVec (linearizedFluxMatrix uRef vRef x t)
          ![partialX P.L eU x t, partialX P.L eV x t] +
        Matrix.mulVec (P.linearizedReactionMatrix uRef vRef x t) ![eU (x, t), eV (x, t)] = 0)
theorem isLinearizedErrorSol_def (P : ArteryParams) (uRef vRef eU eV : ℝ × ℝ → ℝ) :
    P.IsLinearizedErrorSol uRef vRef eU eV ↔
      ContDiffOn ℝ 1 eU (spaceTimeDomain P.L) ∧
        ContDiffOn ℝ 1 eV (spaceTimeDomain P.L) ∧
        (∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
          ![partialT eU x t, partialT eV x t] +
            Matrix.mulVec (linearizedFluxMatrix uRef vRef x t)
              ![partialX P.L eU x t, partialX P.L eV x t] +
            Matrix.mulVec (P.linearizedReactionMatrix uRef vRef x t) ![eU (x, t), eV (x, t)] = 0) :=
  Iff.rfl

/-- Component-wise characterization of `IsLinearizedErrorSol`. -/
theorem isLinearizedErrorSol_iff_components (P : ArteryParams) (uRef vRef eU eV : ℝ × ℝ → ℝ) :
    P.IsLinearizedErrorSol uRef vRef eU eV ↔
      ContDiffOn ℝ 1 eU (spaceTimeDomain P.L) ∧
        ContDiffOn ℝ 1 eV (spaceTimeDomain P.L) ∧
        (∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
          partialT eU x t + linearizedCharSpeed₁ uRef vRef x t * partialX P.L eU x t +
            P.linearizedReactionMatrix uRef vRef x t 0 0 * eU (x, t) +
            P.linearizedReactionMatrix uRef vRef x t 0 1 * eV (x, t) = 0) ∧
        (∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
          partialT eV x t + linearizedCharSpeed₂ uRef vRef x t * partialX P.L eV x t +
            P.linearizedReactionMatrix uRef vRef x t 1 0 * eU (x, t) +
            P.linearizedReactionMatrix uRef vRef x t 1 1 * eV (x, t) = 0) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hpde
    refine ⟨fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_⟩
    · have h0 := congr_fun (hpde x hx t ht) 0
      simp only [Pi.add_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.isValue, linearizedFluxMatrix_zero_zero,
        linearizedFluxMatrix_zero_one, zero_mul, add_zero, Matrix.cons_val_one] at h0; linarith
    · have h1 := congr_fun (hpde x hx t ht) 1
      simp only [Pi.add_apply, Pi.zero_apply, Matrix.cons_val_one, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.isValue, linearizedFluxMatrix_one_zero,
        linearizedFluxMatrix_one_one, zero_mul, zero_add, Matrix.cons_val_zero] at h1; linarith
  · rintro ⟨hpdeU, hpdeV⟩ x hx t ht
    ext i; fin_cases i
    · have h0 := hpdeU x hx t ht
      simp only [Pi.add_apply, Pi.zero_apply, Fin.zero_eta, Matrix.cons_val_zero, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Fin.isValue, linearizedFluxMatrix_zero_zero,
        linearizedFluxMatrix_zero_one, zero_mul, add_zero, Matrix.cons_val_one]; linarith
    · have h1 := hpdeV x hx t ht
      simp only [Pi.add_apply, Pi.zero_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Fin.isValue, linearizedFluxMatrix_one_zero,
        linearizedFluxMatrix_one_one, zero_mul, zero_add, Matrix.cons_val_zero]; linarith

/-! ### 4. Inlet Boundary Linearization (`\label{BC1_linear}`, eqs. (21)–(22)) -/

/-- Partial derivative $\partial_u g(u, v) =
\frac{\rho^2 A_0^2}{4^{11/2} \beta^2} (u - v)^3 (5 u + 3 v)$ of the inlet flow map. -/
noncomputable def inletFlowRiemannDerivU (P : ArteryParams) (u v : ℝ) : ℝ :=
  (P.ρ ^ 2 * P.A₀ ^ 2 / ((4 : ℝ) ^ ((11 : ℝ) / 2) * P.β ^ 2)) *
    (u - v) ^ 3 * (5 * u + 3 * v)
theorem inletFlowRiemannDerivU_def (P : ArteryParams) (u v : ℝ) :
    P.inletFlowRiemannDerivU u v =
      (P.ρ ^ 2 * P.A₀ ^ 2 / ((4 : ℝ) ^ ((11 : ℝ) / 2) * P.β ^ 2)) *
        (u - v) ^ 3 * (5 * u + 3 * v) := by rfl

/-- Partial derivative $\partial_v g(u, v) =
-\frac{\rho^2 A_0^2}{4^{11/2} \beta^2} (u - v)^3 (3 u + 5 v)$ of the inlet flow map. -/
noncomputable def inletFlowRiemannDerivV (P : ArteryParams) (u v : ℝ) : ℝ :=
  -(P.ρ ^ 2 * P.A₀ ^ 2 / ((4 : ℝ) ^ ((11 : ℝ) / 2) * P.β ^ 2)) *
    (u - v) ^ 3 * (3 * u + 5 * v)
theorem inletFlowRiemannDerivV_def (P : ArteryParams) (u v : ℝ) :
    P.inletFlowRiemannDerivV u v =
      -(P.ρ ^ 2 * P.A₀ ^ 2 / ((4 : ℝ) ^ ((11 : ℝ) / 2) * P.β ^ 2)) *
        (u - v) ^ 3 * (3 * u + 5 * v) := by rfl

/-- Exact partial derivative of `P.inletFlowRiemann` with respect to $u$. -/
theorem hasDerivAt_inletFlowRiemann_fst (P : ArteryParams) (u v : ℝ) :
    HasDerivAt (fun w ↦ P.inletFlowRiemann w v) (P.inletFlowRiemannDerivU u v) u := by
  have hfun : (fun w ↦ P.inletFlowRiemann w v) =
      fun w ↦ (P.ρ ^ 2 * P.A₀ ^ 2 / ((4 : ℝ) ^ ((11 : ℝ) / 2) * P.β ^ 2)) *
        ((w + v) * (w - v) ^ 4) := by ext w; rw [P.inletFlowRiemann_def]; ring
  rw [hfun]
  have h1 : HasDerivAt (fun w ↦ w + v) 1 u := by simpa using (hasDerivAt_id u).add_const v
  have h2 : HasDerivAt (fun w ↦ (w - v) ^ 4) (4 * (u - v) ^ 3) u := by
    simpa [Function.comp_def] using
      (hasDerivAt_pow 4 (u - v)).comp u ((hasDerivAt_id u).sub_const v)
  refine ((h1.mul h2).const_mul
    (P.ρ ^ 2 * P.A₀ ^ 2 / ((4 : ℝ) ^ ((11 : ℝ) / 2) * P.β ^ 2))).congr_deriv ?_
  rw [inletFlowRiemannDerivU_def]; ring

/-- Exact partial derivative of `P.inletFlowRiemann` with respect to $v$. -/
theorem hasDerivAt_inletFlowRiemann_snd (P : ArteryParams) (u v : ℝ) :
    HasDerivAt (fun w ↦ P.inletFlowRiemann u w) (P.inletFlowRiemannDerivV u v) v := by
  have hfun : (fun w ↦ P.inletFlowRiemann u w) =
      fun w ↦ (P.ρ ^ 2 * P.A₀ ^ 2 / ((4 : ℝ) ^ ((11 : ℝ) / 2) * P.β ^ 2)) *
        ((u + w) * (u - w) ^ 4) := by ext w; rw [P.inletFlowRiemann_def]; ring
  rw [hfun]
  have h1 : HasDerivAt (fun w ↦ u + w) 1 v := by simpa using (hasDerivAt_id v).const_add u
  have h2 : HasDerivAt (fun w ↦ (u - w) ^ 4) (-4 * (u - v) ^ 3) v := by
    simpa [Function.comp_def] using (hasDerivAt_pow 4 (u - v)).comp v (hasDerivAt_const_sub u v)
  refine ((h1.mul h2).const_mul
    (P.ρ ^ 2 * P.A₀ ^ 2 / ((4 : ℝ) ^ ((11 : ℝ) / 2) * P.β ^ 2))).congr_deriv ?_
  rw [inletFlowRiemannDerivV_def]; ring

private lemma inletPrefactor_pos (P : ArteryParams) :
    0 < P.ρ ^ 2 * P.A₀ ^ 2 / ((4 : ℝ) ^ ((11 : ℝ) / 2) * P.β ^ 2) :=
  div_pos (mul_pos (sq_pos_of_pos P.hρ) (sq_pos_of_pos P.hA₀))
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (sq_pos_of_pos P.hβ))

/-- On the subcritical domain $\Omega_{\mathrm{R}}$, $\partial_u g(u, v) > 0$ (paper line 432). -/
theorem inletFlowRiemannDerivU_pos_of_mem_riemannSubcriticalDomain (P : ArteryParams) {u v : ℝ}
    (h : (u, v) ∈ riemannSubcriticalDomain) :
    0 < P.inletFlowRiemannDerivU u v := by
  have huv := sub_pos_of_mem_riemannSubcriticalDomain h
  rw [mem_riemannSubcriticalDomain] at h
  rw [inletFlowRiemannDerivU_def]
  exact mul_pos (mul_pos P.inletPrefactor_pos (pow_pos huv 3)) (by linarith [h.1])

end ArteryParams

/-- Left-boundary reflection coefficient $a(t) = -(3 u^*(0, t) + 5 v^*(0, t)) /
(5 u^*(0, t) + 3 v^*(0, t))$ (`\label{a_t}`, eq. (22)). -/
noncomputable def inletReflectionCoeff (uRef vRef : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  -(3 * uRef (0, t) + 5 * vRef (0, t)) / (5 * uRef (0, t) + 3 * vRef (0, t))
theorem inletReflectionCoeff_def (uRef vRef : ℝ × ℝ → ℝ) (t : ℝ) :
    inletReflectionCoeff uRef vRef t =
      -(3 * uRef (0, t) + 5 * vRef (0, t)) / (5 * uRef (0, t) + 3 * vRef (0, t)) := by rfl

/-- Ratio representation $a(t) = \partial_v g(u^*(0, t), v^*(0, t)) /
\partial_u g(u^*(0, t), v^*(0, t))$. -/
theorem inletReflectionCoeff_eq_deriv_div (P : ArteryParams) {uRef vRef : ℝ × ℝ → ℝ} {t : ℝ}
    (hne : uRef (0, t) ≠ vRef (0, t)) :
    inletReflectionCoeff uRef vRef t =
      P.inletFlowRiemannDerivV (uRef (0, t)) (vRef (0, t)) /
        P.inletFlowRiemannDerivU (uRef (0, t)) (vRef (0, t)) := by
  have hc_ne : P.ρ ^ 2 * P.A₀ ^ 2 / ((4 : ℝ) ^ ((11 : ℝ) / 2) * P.β ^ 2) ≠ 0 :=
    P.inletPrefactor_pos.ne'
  have hsub_ne : (uRef (0, t) - vRef (0, t)) ^ 3 ≠ 0 := pow_ne_zero 3 (sub_ne_zero.mpr hne)
  have hρ := P.hρ.ne'; have hA₀ := P.hA₀.ne'; have hβ := P.hβ.ne'
  rw [inletReflectionCoeff_def, P.inletFlowRiemannDerivV_def, P.inletFlowRiemannDerivU_def]
  field_simp

/-- Characteristic speed ratio identity $a(t) = -\Lambda_2(0, t) / \Lambda_1(0, t)$
(paper line 507). -/
theorem inletReflectionCoeff_eq_neg_div (uRef vRef : ℝ × ℝ → ℝ) (t : ℝ) :
    inletReflectionCoeff uRef vRef t =
      -linearizedCharSpeed₂ uRef vRef 0 t / linearizedCharSpeed₁ uRef vRef 0 t := by
  rw [inletReflectionCoeff_def, linearizedCharSpeed₂_def, linearizedCharSpeed₁_def]; field_simp

/-- Along any reference state in `riemannSubcriticalDomain`, $0 < a(t) < 1$. -/
theorem inletReflectionCoeff_pos_and_lt_one {uRef vRef : ℝ × ℝ → ℝ} {t : ℝ}
    (h : (uRef (0, t), vRef (0, t)) ∈ riemannSubcriticalDomain) :
    0 < inletReflectionCoeff uRef vRef t ∧ inletReflectionCoeff uRef vRef t < 1 := by
  have huv := sub_pos_of_mem_riemannSubcriticalDomain h
  rw [mem_riemannSubcriticalDomain] at h
  have h53 : 0 < 5 * uRef (0, t) + 3 * vRef (0, t) := by linarith [h.1]
  rw [inletReflectionCoeff_def]
  refine ⟨div_pos (by linarith [h.2]) h53, ?_⟩
  rw [div_lt_one h53]; linarith [h.1]

/-- Linearized inlet boundary condition $e_u(0, t) = -a(t) e_v(0, t)$ (`\label{BC1_linear}`,
eq. (21)). -/
def LinearizedInletBC (uRef vRef eU eV : ℝ × ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Ici (0 : ℝ), eU (0, t) = -inletReflectionCoeff uRef vRef t * eV (0, t)
theorem linearizedInletBC_def (uRef vRef eU eV : ℝ × ℝ → ℝ) :
    LinearizedInletBC uRef vRef eU eV ↔
      ∀ t ∈ Set.Ici (0 : ℝ), eU (0, t) = -inletReflectionCoeff uRef vRef t * eV (0, t) := by rfl

/-- Pointwise equivalence between vanishing linearized inlet flow
$\partial_u g(u^*, v^*) e_u + \partial_v g(u^*, v^*) e_v = 0$ and $e_u = -a(t) e_v$ on
`riemannSubcriticalDomain`. -/
theorem linearizedInletBC_pointwise_iff (P : ArteryParams) {uRef vRef eU eV : ℝ × ℝ → ℝ} {t : ℝ}
    (h : (uRef (0, t), vRef (0, t)) ∈ riemannSubcriticalDomain) :
    P.inletFlowRiemannDerivU (uRef (0, t)) (vRef (0, t)) * eU (0, t) +
        P.inletFlowRiemannDerivV (uRef (0, t)) (vRef (0, t)) * eV (0, t) = 0 ↔
      eU (0, t) = -inletReflectionCoeff uRef vRef t * eV (0, t) := by
  have hgu_ne : P.inletFlowRiemannDerivU (uRef (0, t)) (vRef (0, t)) ≠ 0 :=
    (P.inletFlowRiemannDerivU_pos_of_mem_riemannSubcriticalDomain h).ne'
  have huv := sub_pos_of_mem_riemannSubcriticalDomain h
  rw [inletReflectionCoeff_eq_deriv_div P (sub_ne_zero.mp huv.ne')]
  constructor
  · intro hlin; apply mul_left_cancel₀ hgu_ne
    calc P.inletFlowRiemannDerivU (uRef (0, t)) (vRef (0, t)) * eU (0, t) =
          -(P.inletFlowRiemannDerivV (uRef (0, t)) (vRef (0, t)) * eV (0, t)) := by linarith
      _ = P.inletFlowRiemannDerivU (uRef (0, t)) (vRef (0, t)) *
          (-(P.inletFlowRiemannDerivV (uRef (0, t)) (vRef (0, t)) /
            P.inletFlowRiemannDerivU (uRef (0, t)) (vRef (0, t))) * eV (0, t)) := by field_simp
  · intro heq; rw [heq]; field_simp; ring

/-! ### 5. Stenosis Outlet Boundary Linearization (`\label{BC2_linear}`,
eqs. (23)–(24)) -/

namespace ArteryParams

/-- Partial derivative $\partial_u G(u, v)$ of the outlet stenosis boundary map $G(u, v)$. -/
noncomputable def stenosisBoundaryDerivU (P : ArteryParams) (u v : ℝ) : ℝ :=
  2 * P.ρ * (u - v) - P.d₁Coeff * (u - v) ^ 3 * (5 * u + 3 * v) -
    8 * P.Ks * P.ρ * (u + v) * (P.d₂Coeff * (u - v) ^ 4 - 1) *
      (P.d₂Coeff * (u - v) ^ 3 * (5 * u + 3 * v) - 1)
theorem stenosisBoundaryDerivU_def (P : ArteryParams) (u v : ℝ) :
    P.stenosisBoundaryDerivU u v =
      2 * P.ρ * (u - v) - P.d₁Coeff * (u - v) ^ 3 * (5 * u + 3 * v) -
        8 * P.Ks * P.ρ * (u + v) * (P.d₂Coeff * (u - v) ^ 4 - 1) *
          (P.d₂Coeff * (u - v) ^ 3 * (5 * u + 3 * v) - 1) := by rfl

/-- Partial derivative $\partial_v G(u, v)$ of the outlet stenosis boundary map $G(u, v)$. -/
noncomputable def stenosisBoundaryDerivV (P : ArteryParams) (u v : ℝ) : ℝ :=
  -2 * P.ρ * (u - v) + P.d₁Coeff * (u - v) ^ 3 * (3 * u + 5 * v) +
    8 * P.Ks * P.ρ * (u + v) * (P.d₂Coeff * (u - v) ^ 4 - 1) *
      (P.d₂Coeff * (u - v) ^ 3 * (3 * u + 5 * v) + 1)
theorem stenosisBoundaryDerivV_def (P : ArteryParams) (u v : ℝ) :
    P.stenosisBoundaryDerivV u v =
      -2 * P.ρ * (u - v) + P.d₁Coeff * (u - v) ^ 3 * (3 * u + 5 * v) +
        8 * P.Ks * P.ρ * (u + v) * (P.d₂Coeff * (u - v) ^ 4 - 1) *
          (P.d₂Coeff * (u - v) ^ 3 * (3 * u + 5 * v) + 1) := by rfl

/-- Exact partial derivative of `P.stenosisBoundaryG` with respect to $u$. -/
theorem hasDerivAt_stenosisBoundaryG_fst (P : ArteryParams) (u v : ℝ) :
    HasDerivAt (fun w ↦ P.stenosisBoundaryG w v) (P.stenosisBoundaryDerivU u v) u := by
  have hfun : (fun w ↦ P.stenosisBoundaryG w v) =
      fun w ↦ P.ρ * (w - v) ^ 2 - 32 * P.β / Real.sqrt P.A₀ -
        P.d₁Coeff * ((w - v) ^ 4 * (w + v)) -
        4 * P.Ks * P.ρ * ((w + v) ^ 2 * (P.d₂Coeff * (w - v) ^ 4 - 1) ^ 2) := by
    ext w; rw [P.stenosisBoundaryG_def]; ring
  rw [hfun]
  have hsub : HasDerivAt (fun w ↦ w - v) 1 u := by simpa using (hasDerivAt_id u).sub_const v
  have hadd : HasDerivAt (fun w ↦ w + v) 1 u := by simpa using (hasDerivAt_id u).add_const v
  have h2 : HasDerivAt (fun w ↦ (w - v) ^ 2) (2 * (u - v)) u := by
    refine ((hasDerivAt_pow 2 (u - v)).comp u hsub).congr_deriv ?_; norm_num [Function.comp_def]
  have h4 : HasDerivAt (fun w ↦ (w - v) ^ 4) (4 * (u - v) ^ 3) u := by
    simpa [Function.comp_def] using (hasDerivAt_pow 4 (u - v)).comp u hsub
  have hs2 : HasDerivAt (fun w ↦ (w + v) ^ 2) (2 * (u + v)) u := by
    refine ((hasDerivAt_pow 2 (u + v)).comp u hadd).congr_deriv ?_; norm_num [Function.comp_def]
  have hq : HasDerivAt (fun w ↦ (P.d₂Coeff * (w - v) ^ 4 - 1) ^ 2)
      (2 * (P.d₂Coeff * (u - v) ^ 4 - 1) * (P.d₂Coeff * (4 * (u - v) ^ 3))) u := by
    refine ((hasDerivAt_pow 2 (P.d₂Coeff * (u - v) ^ 4 - 1)).comp u
      ((h4.const_mul P.d₂Coeff).sub_const 1)).congr_deriv ?_; norm_num [Function.comp_def]
  have ht1 := (h2.const_mul P.ρ).sub_const (32 * P.β / Real.sqrt P.A₀)
  have ht2 := (h4.mul hadd).const_mul P.d₁Coeff
  have ht3 := (hs2.mul hq).const_mul (4 * P.Ks * P.ρ)
  refine ((ht1.sub ht2).sub ht3).congr_deriv ?_; rw [stenosisBoundaryDerivU_def]; ring

/-- Exact partial derivative of `P.stenosisBoundaryG` with respect to $v$. -/
theorem hasDerivAt_stenosisBoundaryG_snd (P : ArteryParams) (u v : ℝ) :
    HasDerivAt (fun w ↦ P.stenosisBoundaryG u w) (P.stenosisBoundaryDerivV u v) v := by
  have hfun : (fun w ↦ P.stenosisBoundaryG u w) =
      fun w ↦ P.ρ * (u - w) ^ 2 - 32 * P.β / Real.sqrt P.A₀ -
        P.d₁Coeff * ((u - w) ^ 4 * (u + w)) -
        4 * P.Ks * P.ρ * ((u + w) ^ 2 * (P.d₂Coeff * (u - w) ^ 4 - 1) ^ 2) := by
    ext w; rw [P.stenosisBoundaryG_def]; ring
  rw [hfun]
  have hsub := hasDerivAt_const_sub u v
  have hadd : HasDerivAt (fun w ↦ u + w) 1 v := by simpa using (hasDerivAt_id v).const_add u
  have h2 : HasDerivAt (fun w ↦ (u - w) ^ 2) (-2 * (u - v)) v := by
    refine ((hasDerivAt_pow 2 (u - v)).comp v hsub).congr_deriv ?_; norm_num [Function.comp_def]
  have h4 : HasDerivAt (fun w ↦ (u - w) ^ 4) (-4 * (u - v) ^ 3) v := by
    refine ((hasDerivAt_pow 4 (u - v)).comp v hsub).congr_deriv ?_; norm_num [Function.comp_def]
  have hs2 : HasDerivAt (fun w ↦ (u + w) ^ 2) (2 * (u + v)) v := by
    refine ((hasDerivAt_pow 2 (u + v)).comp v hadd).congr_deriv ?_; norm_num [Function.comp_def]
  have hq : HasDerivAt (fun w ↦ (P.d₂Coeff * (u - w) ^ 4 - 1) ^ 2)
      (2 * (P.d₂Coeff * (u - v) ^ 4 - 1) * (P.d₂Coeff * (-4 * (u - v) ^ 3))) v := by
    refine ((hasDerivAt_pow 2 (P.d₂Coeff * (u - v) ^ 4 - 1)).comp v
      ((h4.const_mul P.d₂Coeff).sub_const 1)).congr_deriv ?_; norm_num [Function.comp_def]
  have ht1 := (h2.const_mul P.ρ).sub_const (32 * P.β / Real.sqrt P.A₀)
  have ht2 := (h4.mul hadd).const_mul P.d₁Coeff
  have ht3 := (hs2.mul hq).const_mul (4 * P.Ks * P.ρ)
  refine ((ht1.sub ht2).sub ht3).congr_deriv ?_; rw [stenosisBoundaryDerivV_def]; ring

/-- When $d_2 (u - v)^4 = 1$ (equivalently $A(u, v) = A_{\mathrm{s}}$), the stenosis loss
coefficient $K_s$ drops out of $\partial_u G(u, v)$. -/
theorem stenosisBoundaryDerivU_at_stenosisArea (P : ArteryParams) {u v : ℝ}
    (h : P.d₂Coeff * (u - v) ^ 4 = 1) :
    P.stenosisBoundaryDerivU u v =
      2 * P.ρ * (u - v) - P.d₁Coeff * (u - v) ^ 3 * (5 * u + 3 * v) := by
  rw [stenosisBoundaryDerivU_def, h]; ring

/-- When $d_2 (u - v)^4 = 1$ (equivalently $A(u, v) = A_{\mathrm{s}}$), the stenosis loss
coefficient $K_s$ drops out of $\partial_v G(u, v)$. -/
theorem stenosisBoundaryDerivV_at_stenosisArea (P : ArteryParams) {u v : ℝ}
    (h : P.d₂Coeff * (u - v) ^ 4 = 1) :
    P.stenosisBoundaryDerivV u v =
      -2 * P.ρ * (u - v) + P.d₁Coeff * (u - v) ^ 3 * (3 * u + 5 * v) := by
  rw [stenosisBoundaryDerivV_def, h]; ring

/-- Right-boundary stenosis reflection coefficient
$b(t) = \partial_u G(u^*(L, t), v^*(L, t)) / \partial_v G(u^*(L, t), v^*(L, t))$ (`\label{b_t}`,
eq. (24)). -/
noncomputable def outletReflectionCoeff (P : ArteryParams) (uRef vRef : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  P.stenosisBoundaryDerivU (uRef (P.L, t)) (vRef (P.L, t)) /
    P.stenosisBoundaryDerivV (uRef (P.L, t)) (vRef (P.L, t))
theorem outletReflectionCoeff_def (P : ArteryParams) (uRef vRef : ℝ × ℝ → ℝ) (t : ℝ) :
    P.outletReflectionCoeff uRef vRef t =
      P.stenosisBoundaryDerivU (uRef (P.L, t)) (vRef (P.L, t)) /
        P.stenosisBoundaryDerivV (uRef (P.L, t)) (vRef (P.L, t)) := by rfl

/-- Linearized outlet stenosis boundary condition $e_v(L, t) = -b(t) e_u(L, t)$
(`\label{BC2_linear}`, eq. (23)). -/
def LinearizedOutletBC (P : ArteryParams) (uRef vRef eU eV : ℝ × ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Ici (0 : ℝ), eV (P.L, t) = -P.outletReflectionCoeff uRef vRef t * eU (P.L, t)
theorem linearizedOutletBC_def (P : ArteryParams) (uRef vRef eU eV : ℝ × ℝ → ℝ) :
    P.LinearizedOutletBC uRef vRef eU eV ↔
      ∀ t ∈ Set.Ici (0 : ℝ), eV (P.L, t) = -P.outletReflectionCoeff uRef vRef t * eU (P.L, t) :=
  Iff.rfl

/-- Pointwise equivalence between vanishing linearized outlet residual
$\partial_u G(u^*, v^*) e_u + \partial_v G(u^*, v^*) e_v = 0$ and $e_v = -b(t) e_u$ whenever
$\partial_v G(u^*(L, t), v^*(L, t)) \ne 0$. -/
theorem linearizedOutletBC_pointwise_iff (P : ArteryParams) {uRef vRef eU eV : ℝ × ℝ → ℝ} {t : ℝ}
    (hGv : P.stenosisBoundaryDerivV (uRef (P.L, t)) (vRef (P.L, t)) ≠ 0) :
    P.stenosisBoundaryDerivU (uRef (P.L, t)) (vRef (P.L, t)) * eU (P.L, t) +
        P.stenosisBoundaryDerivV (uRef (P.L, t)) (vRef (P.L, t)) * eV (P.L, t) = 0 ↔
      eV (P.L, t) = -P.outletReflectionCoeff uRef vRef t * eU (P.L, t) := by
  rw [outletReflectionCoeff_def]
  constructor
  · intro hlin; apply mul_left_cancel₀ hGv
    calc P.stenosisBoundaryDerivV (uRef (P.L, t)) (vRef (P.L, t)) * eV (P.L, t) =
          -(P.stenosisBoundaryDerivU (uRef (P.L, t)) (vRef (P.L, t)) * eU (P.L, t)) := by linarith
      _ = P.stenosisBoundaryDerivV (uRef (P.L, t)) (vRef (P.L, t)) *
          (-(P.stenosisBoundaryDerivU (uRef (P.L, t)) (vRef (P.L, t)) /
            P.stenosisBoundaryDerivV (uRef (P.L, t)) (vRef (P.L, t))) * eU (P.L, t)) := by
        field_simp
  · intro heq; rw [heq]; field_simp; ring

end ArteryParams

/-! ### 6. Clinical Abdominal-Aorta Stenosis Percentages (Section III Fig. 2) -/

/-- Cross-sectional area stenosis percentage $100 \cdot (A_0 - A_{\mathrm{s}}) / A_0$. -/
noncomputable def areaStenosisPercent (A₀ As : ℝ) : ℝ := 100 * (A₀ - As) / A₀
theorem areaStenosisPercent_def (A₀ As : ℝ) :
    areaStenosisPercent A₀ As = 100 * (A₀ - As) / A₀ := by rfl

@[simp, grind =] theorem areaStenosisPercent_self (A₀ : ℝ) :
    areaStenosisPercent A₀ A₀ = 0 := by simp [areaStenosisPercent]

/-- For circular abdominal-aorta reference area $A_0 = \pi (0.0055\,\mathrm{m})^2$ and stenosis
area $A_{\mathrm{s}} = \pi r^2$, the factor $\pi$ cancels identically. -/
theorem stenosisPercent_abdominalAortaParams_eq (rLPlus : ℝ) :
    areaStenosisPercent (Real.pi * (55 / 10000) ^ 2) (Real.pi * rLPlus ^ 2) =
      100 * ((55 / 10000) ^ 2 - rLPlus ^ 2) / (55 / 10000) ^ 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [areaStenosisPercent_def]; field_simp

/-- Scenario 1 (Fig. 2, $r_L^+ = 0.55\,\mathrm{cm} = 0.0055\,\mathrm{m}$): $0\%$ stenosis. -/
theorem stenosisPercent_abdominalAorta_r055 :
    areaStenosisPercent (Real.pi * (55 / 10000) ^ 2) (Real.pi * (55 / 10000) ^ 2) = 0 := by
  rw [stenosisPercent_abdominalAortaParams_eq]; norm_num

/-- Scenario 2 (Fig. 2, $r_L^+ = 0.40\,\mathrm{cm} = 0.0040\,\mathrm{m}$): exact value
$5700 / 121\%$, within $0.005$ of $47.11\%$. -/
theorem stenosisPercent_abdominalAorta_r040 :
    areaStenosisPercent (Real.pi * (55 / 10000) ^ 2) (Real.pi * (40 / 10000) ^ 2) = 5700 / 121 ∧
      |areaStenosisPercent (Real.pi * (55 / 10000) ^ 2) (Real.pi * (40 / 10000) ^ 2) -
        4711 / 100| < 1 / 200 := by
  rw [stenosisPercent_abdominalAortaParams_eq]; norm_num

/-- Scenario 3 (Fig. 2, $r_L^+ = 0.30\,\mathrm{cm} = 0.0030\,\mathrm{m}$): exact value
$8500 / 121\%$, within $0.005$ of $70.25\%$. -/
theorem stenosisPercent_abdominalAorta_r030 :
    areaStenosisPercent (Real.pi * (55 / 10000) ^ 2) (Real.pi * (30 / 10000) ^ 2) = 8500 / 121 ∧
      |areaStenosisPercent (Real.pi * (55 / 10000) ^ 2) (Real.pi * (30 / 10000) ^ 2) -
        7025 / 100| < 1 / 200 := by
  rw [stenosisPercent_abdominalAortaParams_eq]; norm_num

/-- Scenario 4 (Fig. 2, $r_L^+ = 0.22\,\mathrm{cm} = 0.0022\,\mathrm{m}$): exact value $84\%$. -/
theorem stenosisPercent_abdominalAorta_r022 :
    areaStenosisPercent (Real.pi * (55 / 10000) ^ 2) (Real.pi * (22 / 10000) ^ 2) = 84 := by
  rw [stenosisPercent_abdominalAortaParams_eq]; norm_num

/-- Scenario 5 (Fig. 2, $r_L^+ = 0.17\,\mathrm{cm} = 0.0017\,\mathrm{m}$): exact value
$10944 / 121\% \in (90, 90.45)$ (reported in Fig. 2 caption rounded to $90\%$). -/
theorem stenosisPercent_abdominalAorta_r017 :
    areaStenosisPercent (Real.pi * (55 / 10000) ^ 2) (Real.pi * (17 / 10000) ^ 2) =
        10944 / 121 ∧
      90 < areaStenosisPercent (Real.pi * (55 / 10000) ^ 2) (Real.pi * (17 / 10000) ^ 2) ∧
      areaStenosisPercent (Real.pi * (55 / 10000) ^ 2) (Real.pi * (17 / 10000) ^ 2) <
        9045 / 100 := by
  rw [stenosisPercent_abdominalAortaParams_eq]; norm_num

/-- Scenario 6 (Fig. 2, $r_L^+ = 0.15\,\mathrm{cm} = 0.0015\,\mathrm{m}$): exact value
$11200 / 121\%$, within $0.005$ of $92.56\%$. -/
theorem stenosisPercent_abdominalAorta_r015 :
    areaStenosisPercent (Real.pi * (55 / 10000) ^ 2) (Real.pi * (15 / 10000) ^ 2) = 11200 / 121 ∧
      |areaStenosisPercent (Real.pi * (55 / 10000) ^ 2) (Real.pi * (15 / 10000) ^ 2) -
        9256 / 100| < 1 / 200 := by
  rw [stenosisPercent_abdominalAortaParams_eq]; norm_num

end Papers.arxiv_2408_01058
