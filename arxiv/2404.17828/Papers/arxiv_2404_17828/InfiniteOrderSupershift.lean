module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Colombo, Elodie Pozzi, Irene
   Sabadini, Brett D. Wick, "Aharonov-Bohm effect and superoscillations", arXiv:2404.17828,
   https://arxiv.org/abs/2404.17828, DOI: https://doi.org/10.1063/5.0276713. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17828.FresnelPropagator
public import Papers.arxiv_2404_17828.Preliminaries

import PaperLib.Analysis.SpecialFunctions.GammaHolder
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Infinite-Order Differential Operators and the Supershift Property in the Aharonov–Bohm Field

Formalizes Section 4 of Fabrizio Colombo, Elodie Pozzi, Irene Sabadini,
and Brett D. Wick, *Aharonov-Bohm effect and superoscillations* (`arXiv:2404.17828`,
`main.tex`). We expand the rotated Fresnel integral solution
`abFresnelSol` as an absolutely convergent power series in `(a, b)` via the moment coefficients
`abMomentCoeff`, lift it to the Aharonov–Bohm infinite-order differential operator `abInfOrderOp`,
prove continuity of `abInfOrderOp` on $A_1$ (`Complex.IsContinuousOnExpType`) and between
weighted Banach spaces `ExpTypeSpace B →L[ℂ] ExpTypeSpace (Real.exp 1 * B)`, establish the
supershift limit theorem for the evolved superoscillating wave function `abSuperoscSol` together
with `AdmitsSupershift`, and provide a joint intended-domain non-vacuity witness.

## Main declarations

All declarations live in `namespace Papers.arxiv_2404_17828`:

* `abMomentCoeff`, `abMomentCoeff_def`, `exists_norm_abMomentCoeff_le`, `hasSum_abFresnelSol`,
  `abFresnelSol_eq_tsum`: Aharonov–Bohm moment coefficients $c_{m,\ell}(r,\phi,t)$, their
  Gamma-function growth estimate, and the power-series expansion of $\psi_{a,b}(r,\phi,t)$ for all
  $a, b \in \mathbb{C}$.
* `abDiffOpG`, `abDiffOpG_def`, `abDiffOpH`, `abDiffOpH_def`, `abInfOrderOp`, `abInfOrderOp_def`,
  `abFresnelSol_eq_abInfOrderOp_eval_zero`: the component operators
  $\mathcal{G}_{m,\ell}(\mathcal{D}_w)$ and $\mathcal{H}_{\ell}(\mathcal{D}_w)$, the Aharonov–Bohm
  infinite-order differential operator $\mathcal{U}(r,\phi,t;\mathcal{D}_w)$, and the
  representation of $\psi_{g(a),h(a)}(r,\phi,t)$.
* `hasFiniteDerivTypeNorm1_abDiffOpGH`, `derivTypeNorm1_abDiffOpGH_le`, `norm_abDiffOpGH_le`,
  `isContinuousOnExpType_abInfOrderOp`, `abInfOrderOpCLM`, `abInfOrderOpCLM_apply`: component
  operator estimates, continuity of $\mathcal{U}(r,\phi,t;\mathcal{D}_w)$ on $A_1$, and its
  bounded linear operator realization $A_{1,B} \to A_{1,eB}$.
* `abSuperoscSol`, `abSuperoscSol_def`, `abSuperoscSol_eq_abInfOrderOp`,
  `tendsto_abSuperoscSol_of_nonneg`, `tendsto_abSuperoscSol`, `continuous_abFresnelSol_params`,
  `admitsSupershift_abFresnelSol`, `exists_nonvacuous_aharonovBohm_supershift`: the evolved
  superoscillating wave function $\Psi_n(r,\phi,t)$, supershift convergence
  $\Psi_n(r,\phi,t) \to \psi_{g(a),h(a)}(r,\phi,t)$, continuity in $(a, b)$, `AdmitsSupershift`,
  and an explicit non-degenerate Aharonov–Bohm non-vacuity witness.

## Source correspondence

In `main.tex`:

* Equation `\eqref{coeffcml}` (`line 764`): `abMomentCoeff`, `abMomentCoeff_def`.
* Lemma `\label{l:Series}` (`lines 755–824`): `hasSum_abFresnelSol`, `abFresnelSol_eq_tsum`.
* Definition `\label{OPER-AHA-BOOOM}`, `\eqref{operG}`–`\eqref{OPERU}` (`lines 847–871`):
  `abDiffOpG`, `abDiffOpH`, `abInfOrderOp`.
* Theorem `\label{INFTYORDESSOLUT}`, `\eqref{e:RepInfDO}`, `\eqref{psigh}` (`lines 875–916`):
  `abFresnelSol_eq_abInfOrderOp_eval_zero`.
* Theorem `\label{CONTI}` (`lines 919–1163`):
  - Step 1 (`\eqref{EstimateIODO}`, `lines 930–1020`): `hasFiniteDerivTypeNorm1_abDiffOpGH`,
    `derivTypeNorm1_abDiffOpGH_le`, `norm_abDiffOpGH_le`.
  - Step 2 (`\eqref{STIMACML}`, `lines 1025–1093`): `exists_norm_abMomentCoeff_le`.
  - Step 3 (`lines 1097–1163`): `isContinuousOnExpType_abInfOrderOp`, `abInfOrderOpCLM`.
* Theorem `\label{MAINRES}` (`lines 1169–1235`): `abSuperoscSol`,
  `abSuperoscSol_eq_abInfOrderOp`, `tendsto_abSuperoscSol_of_nonneg`, `tendsto_abSuperoscSol`,
  `continuous_abFresnelSol_params`, `admitsSupershift_abFresnelSol`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_17828

open Filter MeasureTheory Set
open scoped Interval Topology

/-! ### Moment Coefficients and Series Expansion of the Fresnel Solution -/

section MomentSeries

/-- The Aharonov–Bohm moment coefficient $c_{m,\ell}(r, \phi, t)$ defined by
$$\int_0^{2\pi} \int_0^\infty e^{-\frac{M}{2 \hbar t} u^2}
F_\xi(r, \phi, \theta, t, u e^{i \pi / 4}) \cos^{m-\ell}\theta \sin^\ell\theta \, u^{m+1}
\, du \, d\theta.$$ -/
def abMomentCoeff (M hbar ξ r φ t : ℝ) (m ℓ : ℕ) : ℂ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ∫ u in Ioi (0 : ℝ),
      Complex.exp (-((M / (2 * hbar * t) : ℝ) : ℂ) * (u : ℂ) ^ 2) *
        abSeriesKernel M hbar ξ r φ θ t ((u : ℂ) * Complex.exp (Complex.I * (Real.pi / 4))) *
        (Real.cos θ : ℂ) ^ (m - ℓ) * (Real.sin θ : ℂ) ^ ℓ * (u : ℂ) ^ (m + 1)

/-- Definitional unfolding of `abMomentCoeff`. -/
theorem abMomentCoeff_def (M hbar ξ r φ t : ℝ) (m ℓ : ℕ) :
    abMomentCoeff M hbar ξ r φ t m ℓ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ u in Ioi (0 : ℝ),
          Complex.exp (-((M / (2 * hbar * t) : ℝ) : ℂ) * (u : ℂ) ^ 2) *
            abSeriesKernel M hbar ξ r φ θ t
              ((u : ℂ) * Complex.exp (Complex.I * (Real.pi / 4))) *
            (Real.cos θ : ℂ) ^ (m - ℓ) * (Real.sin θ : ℂ) ^ ℓ * (u : ℂ) ^ (m + 1) := by
  rfl

private lemma norm_exp_I_pi_div_four_self :
    ‖Complex.exp (Complex.I * (Real.pi / 4))‖ = 1 := by
  rw [show Complex.I * ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma re_mul_exp_I_pi_div_four_nonneg_self {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ((u : ℂ) * Complex.exp (Complex.I * (Real.pi / 4))).re := by
  rw [show Complex.I * ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  exact mul_nonneg hu
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)

private lemma norm_exp_neg_ofReal_mul_sq (γ u : ℝ) :
    ‖Complex.exp (-((γ : ℝ) : ℂ) * (u : ℂ) ^ 2)‖ = Real.exp (-γ * u ^ 2) := by
  rw [show -((γ : ℝ) : ℂ) * (u : ℂ) ^ 2 = ((-γ * u ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma exists_gaussian_bound_abSeriesKernel_rotated_no_u {M hbar r t : ℝ} (hM : 0 < M)
    (hhbar : 0 < hbar) (hr : 0 ≤ r) (ht : 0 < t) :
    ∃ K > 0, ∀ (ξ φ θ u : ℝ), 0 ≤ u →
      ‖abSeriesKernel M hbar ξ r φ θ t ((u : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)))‖ *
          Real.exp (-(M / (2 * hbar * t)) * u ^ 2) ≤
        K * Real.exp (-(M / (4 * hbar * t)) * u ^ 2) := by
  let δ : ℝ := M / (2 * hbar * t)
  let α : ℝ := M * r / (2 * hbar * t)
  let C₁ : ℝ := 4 * α
  have hδ : 0 < δ := by positivity
  refine ⟨4 * Real.exp (C₁ ^ 2 / (2 * δ)), by positivity, fun ξ φ θ u hu ↦ ?_⟩
  have hF := norm_abSeriesKernel_le hM hhbar hr ht ξ φ θ
    ((u : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu, norm_exp_I_pi_div_four_self, mul_one,
    show 3 * M * r / (2 * hbar * t) = 3 * α by dsimp [α]; ring] at hF
  have h1α : 1 + α * u ≤ Real.exp (α * u) := by linarith [Real.add_one_le_exp (α * u)]
  have hsq : -δ * u ^ 2 + C₁ * u ≤ -(δ / 2) * u ^ 2 + C₁ ^ 2 / (2 * δ) := by
    have hnn : 0 ≤ (δ * u - C₁) ^ 2 / (2 * δ) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : (δ * u - C₁) ^ 2 / (2 * δ) = (δ / 2) * u ^ 2 - C₁ * u + C₁ ^ 2 / (2 * δ) := by
      field_simp [hδ.ne']; ring
    linarith
  have hδ2 : -(δ / 2) = -(M / (4 * hbar * t)) := by
    dsimp [δ]; field_simp [hhbar.ne', ht.ne']; ring
  calc ‖abSeriesKernel M hbar ξ r φ θ t ((u : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)))‖ *
          Real.exp (-δ * u ^ 2)
      ≤ (4 * (1 + α * u) * Real.exp (3 * α * u)) * Real.exp (-δ * u ^ 2) := by gcongr
    _ ≤ (4 * Real.exp (α * u) * Real.exp (3 * α * u)) * Real.exp (-δ * u ^ 2) := by gcongr
    _ = 4 * Real.exp (-δ * u ^ 2 + C₁ * u) := by
        rw [mul_assoc 4, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2; dsimp [C₁]; ring
    _ ≤ 4 * Real.exp (-(δ / 2) * u ^ 2 + C₁ ^ 2 / (2 * δ)) := by gcongr
    _ = 4 * Real.exp (C₁ ^ 2 / (2 * δ)) * Real.exp (-(M / (4 * hbar * t)) * u ^ 2) := by
        rw [Real.exp_add, hδ2]; ring

private def abMomentIntegrand (M hbar ξ r φ t : ℝ) (m ℓ : ℕ) (θ u : ℝ) : ℂ :=
  Complex.exp (-((M / (2 * hbar * t) : ℝ) : ℂ) * (u : ℂ) ^ 2) *
    abSeriesKernel M hbar ξ r φ θ t ((u : ℂ) * Complex.exp (Complex.I * (Real.pi / 4))) *
    (Real.cos θ : ℂ) ^ (m - ℓ) * (Real.sin θ : ℂ) ^ ℓ * (u : ℂ) ^ (m + 1)

private lemma continuousOn_abSeriesKernel_rotated_prod {M hbar r t : ℝ} (hM : 0 < M)
    (hhbar : 0 < hbar) (hr : 0 ≤ r) (ht : 0 < t) (ξ φ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ abSeriesKernel M hbar ξ r φ p.1 t
        ((p.2 : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)))) (univ ×ˢ Ici (0 : ℝ)) :=
  (continuousOn_abSeriesKernel_prod_re_nonneg hM hhbar hr ht ξ φ).comp
    (Continuous.continuousOn (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      (p.1, (p.2 : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)))))
    fun p hp ↦ ⟨trivial, re_mul_exp_I_pi_div_four_nonneg_self hp.2⟩

private lemma continuousOn_abMomentIntegrand_prod {M hbar r t : ℝ} (hM : 0 < M)
    (hhbar : 0 < hbar) (hr : 0 ≤ r) (ht : 0 < t) (ξ φ : ℝ) (m ℓ : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ abMomentIntegrand M hbar ξ r φ t m ℓ p.1 p.2)
      (univ ×ˢ Ici (0 : ℝ)) := by
  have h1 := continuousOn_abSeriesKernel_rotated_prod hM hhbar hr ht ξ φ
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦
      Complex.exp (-((M / (2 * hbar * t) : ℝ) : ℂ) * (p.2 : ℂ) ^ 2) *
        (Real.cos p.1 : ℂ) ^ (m - ℓ) * (Real.sin p.1 : ℂ) ^ ℓ * (p.2 : ℂ) ^ (m + 1))
      (univ ×ˢ Ici (0 : ℝ)) := Continuous.continuousOn (by fun_prop)
  exact (h1.mul h2).congr fun p _ ↦ by
    dsimp only [Pi.mul_apply, abMomentIntegrand]; ring

private lemma norm_abMomentIntegrand_le {M hbar r t K₁ : ℝ}
    (hK₁ : ∀ (ξ φ θ u : ℝ), 0 ≤ u →
      ‖abSeriesKernel M hbar ξ r φ θ t ((u : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)))‖ *
          Real.exp (-(M / (2 * hbar * t)) * u ^ 2) ≤
        K₁ * Real.exp (-(M / (4 * hbar * t)) * u ^ 2))
    (ξ φ : ℝ) (m ℓ : ℕ) (θ : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    ‖abMomentIntegrand M hbar ξ r φ t m ℓ θ u‖ ≤
      K₁ * (u ^ ((m : ℝ) + 1) * Real.exp (-(M / (4 * hbar * t)) * u ^ 2)) := by
  have hcos : ‖(Real.cos θ : ℂ) ^ (m - ℓ)‖ ≤ 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
  have hsin : ‖(Real.sin θ : ℂ) ^ ℓ‖ ≤ 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ)
  have hu_pow : ‖(u : ℂ) ^ (m + 1)‖ = u ^ ((m : ℝ) + 1) := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hu,
      show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  rw [abMomentIntegrand, norm_mul, norm_mul, norm_mul, norm_mul, norm_exp_neg_ofReal_mul_sq,
    hu_pow]
  have h1 : Real.exp (-(M / (2 * hbar * t)) * u ^ 2) *
      ‖abSeriesKernel M hbar ξ r φ θ t ((u : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)))‖ *
      ‖(Real.cos θ : ℂ) ^ (m - ℓ)‖ * ‖(Real.sin θ : ℂ) ^ ℓ‖ ≤
      K₁ * Real.exp (-(M / (4 * hbar * t)) * u ^ 2) := by
    calc Real.exp (-(M / (2 * hbar * t)) * u ^ 2) *
            ‖abSeriesKernel M hbar ξ r φ θ t
              ((u : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)))‖ *
            ‖(Real.cos θ : ℂ) ^ (m - ℓ)‖ * ‖(Real.sin θ : ℂ) ^ ℓ‖
        ≤ Real.exp (-(M / (2 * hbar * t)) * u ^ 2) *
            ‖abSeriesKernel M hbar ξ r φ θ t
              ((u : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)))‖ * 1 * 1 := by
          gcongr
      _ = ‖abSeriesKernel M hbar ξ r φ θ t ((u : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)))‖ *
            Real.exp (-(M / (2 * hbar * t)) * u ^ 2) := by ring
      _ ≤ K₁ * Real.exp (-(M / (4 * hbar * t)) * u ^ 2) := hK₁ ξ φ θ u hu
  calc Real.exp (-(M / (2 * hbar * t)) * u ^ 2) *
          ‖abSeriesKernel M hbar ξ r φ θ t ((u : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)))‖ *
          ‖(Real.cos θ : ℂ) ^ (m - ℓ)‖ * ‖(Real.sin θ : ℂ) ^ ℓ‖ * u ^ ((m : ℝ) + 1)
      ≤ K₁ * Real.exp (-(M / (4 * hbar * t)) * u ^ 2) * u ^ ((m : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hu _)
    _ = K₁ * (u ^ ((m : ℝ) + 1) * Real.exp (-(M / (4 * hbar * t)) * u ^ 2)) := by ring

private lemma integrable_rpow_mul_exp_neg_const_mul {γ : ℝ} (hγ : 0 < γ) (K : ℝ) (m : ℕ) :
    Integrable (fun u : ℝ ↦ K * (u ^ ((m : ℝ) + 1) * Real.exp (-γ * u ^ 2))) :=
  (integrable_rpow_mul_exp_neg_mul_sq hγ (s := (m : ℝ) + 1)
    (by linarith [Nat.cast_nonneg (α := ℝ) m])).const_mul K

private lemma integrableOn_abMomentIntegrand {M hbar r t : ℝ} (hM : 0 < M) (hhbar : 0 < hbar)
    (hr : 0 ≤ r) (ht : 0 < t) (ξ φ : ℝ) (m ℓ : ℕ) (θ : ℝ) :
    IntegrableOn (abMomentIntegrand M hbar ξ r φ t m ℓ θ) (Ioi (0 : ℝ)) := by
  obtain ⟨K₁, _, hK₁⟩ := exists_gaussian_bound_abSeriesKernel_rotated_no_u hM hhbar hr ht
  let γ : ℝ := M / (4 * hbar * t)
  have hγ : 0 < γ := by positivity
  have hker : ContinuousOn (fun u : ℝ ↦ abSeriesKernel M hbar ξ r φ θ t
      ((u : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)))) (Ioi (0 : ℝ)) :=
    (continuousOn_abSeriesKernel_re_nonneg hM hhbar hr ht ξ φ θ).comp
      (Continuous.continuousOn (by fun_prop))
      fun u (hu : 0 < u) ↦ re_mul_exp_I_pi_div_four_nonneg_self hu.le
  have hcont : ContinuousOn (abMomentIntegrand M hbar ξ r φ t m ℓ θ) (Ioi (0 : ℝ)) := by
    have h1 : ContinuousOn (fun u : ℝ ↦
        Complex.exp (-((M / (2 * hbar * t) : ℝ) : ℂ) * (u : ℂ) ^ 2)) (Ioi (0 : ℝ)) :=
      Continuous.continuousOn (by fun_prop)
    have h2 : ContinuousOn (fun u : ℝ ↦
        (Real.cos θ : ℂ) ^ (m - ℓ) * (Real.sin θ : ℂ) ^ ℓ * (u : ℂ) ^ (m + 1)) (Ioi (0 : ℝ)) :=
      Continuous.continuousOn (by fun_prop)
    exact ((h1.mul hker).mul h2).congr fun u _ ↦ by
      dsimp only [Pi.mul_apply, abMomentIntegrand]; ring
  have hdom : IntegrableOn
      (fun u : ℝ ↦ K₁ * (u ^ ((m : ℝ) + 1) * Real.exp (-γ * u ^ 2))) (Ioi (0 : ℝ)) :=
    (integrable_rpow_mul_exp_neg_const_mul hγ K₁ m).integrableOn
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  simpa only [γ] using norm_abMomentIntegrand_le hK₁ ξ φ m ℓ θ hu.le

private lemma continuous_integral_abMomentIntegrand {M hbar r t : ℝ} (hM : 0 < M)
    (hhbar : 0 < hbar) (hr : 0 ≤ r) (ht : 0 < t) (ξ φ : ℝ) (m ℓ : ℕ) :
    Continuous fun θ : ℝ ↦ ∫ u in Ioi (0 : ℝ), abMomentIntegrand M hbar ξ r φ t m ℓ θ u := by
  obtain ⟨K₁, _, hK₁⟩ := exists_gaussian_bound_abSeriesKernel_rotated_no_u hM hhbar hr ht
  have hprod := continuousOn_abMomentIntegrand_prod hM hhbar hr ht ξ φ m ℓ
  refine continuous_of_dominated
    (bound := fun u : ℝ ↦ K₁ * (u ^ ((m : ℝ) + 1) * Real.exp (-(M / (4 * hbar * t)) * u ^ 2)))
    (fun θ ↦ (integrableOn_abMomentIntegrand hM hhbar hr ht ξ φ m ℓ θ).aestronglyMeasurable)
    (fun θ ↦ ?_)
    ((integrable_rpow_mul_exp_neg_const_mul
      (by positivity : 0 < M / (4 * hbar * t)) K₁ m).integrableOn)
    ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    exact norm_abMomentIntegrand_le hK₁ ξ φ m ℓ θ hu.le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    refine continuous_iff_continuousAt.mpr fun θ ↦ ?_
    have hmem : univ ×ˢ Ici (0 : ℝ) ∈ 𝓝 (θ, u) :=
      Filter.mem_of_superset (prod_mem_nhds univ_mem (Ioi_mem_nhds hu))
        (prod_mono Subset.rfl Ioi_subset_Ici_self)
    exact ContinuousAt.comp (f := fun θ' : ℝ ↦ (θ', u)) (hprod.continuousAt hmem)
      ((by fun_prop : Continuous fun θ' : ℝ ↦ (θ', u)).continuousAt)

/-- **Uniform Gamma-function estimate for the Aharonov–Bohm moment coefficients**: for all `0 < M`,
`0 < hbar`, `0 ≤ r`, `0 < t`, and `ξ, φ : ℝ`, there exists `K > 0` independent of `(m, ℓ)` such
that
$$|c_{m,\ell}(r, \phi, t)| \leq K \frac{\Gamma((m + 2) / 2)}{2 (M / (4 \hbar t))^{(m+2)/2}}$$
for all `m, ℓ : ℕ`. -/
theorem exists_norm_abMomentCoeff_le {M hbar r t : ℝ} (hM : 0 < M) (hhbar : 0 < hbar)
    (hr : 0 ≤ r) (ht : 0 < t) (ξ φ : ℝ) :
    ∃ K > 0, ∀ m ℓ : ℕ,
      ‖abMomentCoeff M hbar ξ r φ t m ℓ‖ ≤
        K * Real.Gamma (((m : ℝ) + 2) / 2) /
          (2 * (M / (4 * hbar * t)) ^ (((m : ℝ) + 2) / 2)) := by
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := exists_gaussian_bound_abSeriesKernel_rotated_no_u hM hhbar hr ht
  let γ : ℝ := M / (4 * hbar * t)
  have hγ : 0 < γ := by positivity
  refine ⟨2 * Real.pi * K₁, by positivity, fun m ℓ ↦ ?_⟩
  have hrad : ∫ u in Ioi (0 : ℝ), u ^ ((m : ℝ) + 1) * Real.exp (-γ * u ^ 2) =
      Real.Gamma (((m : ℝ) + 2) / 2) / (2 * γ ^ (((m : ℝ) + 2) / 2)) := by
    have hgam := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (m : ℝ) + 1) (b := γ)
      two_pos (by linarith [Nat.cast_nonneg (α := ℝ) m]) hγ
    simp_rw [Real.rpow_two] at hgam
    rw [hgam, show (((m : ℝ) + 1) + 1) / 2 = ((m : ℝ) + 2) / 2 by ring,
      show -(((m : ℝ) + 1) + 1) / 2 = -(((m : ℝ) + 2) / 2) by ring, Real.rpow_neg hγ.le]
    ring
  have hinner (θ : ℝ) :
      ‖∫ u in Ioi (0 : ℝ), abMomentIntegrand M hbar ξ r φ t m ℓ θ u‖ ≤
        K₁ * (Real.Gamma (((m : ℝ) + 2) / 2) / (2 * γ ^ (((m : ℝ) + 2) / 2))) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ u in Ioi (0 : ℝ), ‖abMomentIntegrand M hbar ξ r φ t m ℓ θ u‖
        ≤ ∫ u in Ioi (0 : ℝ), K₁ * (u ^ ((m : ℝ) + 1) * Real.exp (-γ * u ^ 2)) := by
          refine integral_mono_ae
            (integrableOn_abMomentIntegrand hM hhbar hr ht ξ φ m ℓ θ).norm
            (integrable_rpow_mul_exp_neg_const_mul hγ K₁ m).integrableOn ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
          exact norm_abMomentIntegrand_le hK₁ ξ φ m ℓ θ hu.le
      _ = K₁ * ∫ u in Ioi (0 : ℝ), u ^ ((m : ℝ) + 1) * Real.exp (-γ * u ^ 2) :=
          integral_const_mul _ _
      _ = K₁ * (Real.Gamma (((m : ℝ) + 2) / 2) / (2 * γ ^ (((m : ℝ) + 2) / 2))) := by
          rw [hrad]
  have hcont_norm : Continuous fun θ : ℝ ↦
      ‖∫ u in Ioi (0 : ℝ), abMomentIntegrand M hbar ξ r φ t m ℓ θ u‖ :=
    (continuous_integral_abMomentIntegrand hM hhbar hr ht ξ φ m ℓ).norm
  have houter := intervalIntegral.integral_mono_on (μ := volume)
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    (hcont_norm.intervalIntegrable _ _) intervalIntegrable_const fun θ _ ↦ hinner θ
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at houter
  calc ‖abMomentCoeff M hbar ξ r φ t m ℓ‖
      = ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ u in Ioi (0 : ℝ), abMomentIntegrand M hbar ξ r φ t m ℓ θ u‖ := by
        rw [abMomentCoeff_def]; rfl
    _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖∫ u in Ioi (0 : ℝ), abMomentIntegrand M hbar ξ r φ t m ℓ θ u‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by positivity)
    _ ≤ (2 * Real.pi) * (K₁ * (Real.Gamma (((m : ℝ) + 2) / 2) / (2 * γ ^ (((m : ℝ) + 2) / 2)))) :=
        houter
    _ = (2 * Real.pi * K₁) * Real.Gamma (((m : ℝ) + 2) / 2) /
          (2 * (M / (4 * hbar * t)) ^ (((m : ℝ) + 2) / 2)) := by
        dsimp [γ]; ring

private lemma integrableOn_gaussian_prod {γ : ℝ} (hγ : 0 < γ) (K : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ K * Real.exp (-γ * p.2 ^ 2))
      (Ioc 0 (2 * Real.pi) ×ˢ Ioi (0 : ℝ)) := by
  have hpm := Integrable.mul_prod
    (integrableOn_const (μ := volume) (s := Ioc 0 (2 * Real.pi)) (C := (1 : ℝ))
      (hs := measure_Ioc_lt_top.ne))
    (((integrable_exp_neg_mul_sq hγ).const_mul K).integrableOn (s := Ioi (0 : ℝ)))
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hpm
  simpa only [IntegrableOn, one_mul] using hpm

private def fresnelSeriesTerm (M hbar ξ r φ t : ℝ) (a b : ℂ) (m : ℕ) (p : ℝ × ℝ) : ℂ :=
  ((Complex.I * Complex.exp (Complex.I * (Real.pi / 4))) ^ m / (m.factorial : ℂ)) *
    (Complex.exp (-((M / (2 * hbar * t) : ℝ) : ℂ) * (p.2 : ℂ) ^ 2) *
      abSeriesKernel M hbar ξ r φ p.1 t ((p.2 : ℂ) * Complex.exp (Complex.I * (Real.pi / 4))) *
      (a * (Real.cos p.1 : ℂ) + b * (Real.sin p.1 : ℂ)) ^ m * (p.2 : ℂ) ^ (m + 1))

private def fresnelSeriesMajorant (M hbar ξ r φ t : ℝ) (a b : ℂ) (m : ℕ) (p : ℝ × ℝ) : ℝ :=
  (‖abSeriesKernel M hbar ξ r φ p.1 t ((p.2 : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)))‖ *
      Real.exp (-(M / (2 * hbar * t)) * p.2 ^ 2) * p.2) *
    (((‖a‖ + ‖b‖) * p.2) ^ m / (m.factorial : ℝ))

private lemma norm_fresnelSeriesTerm_le (M hbar ξ r φ t : ℝ) (a b : ℂ) (m : ℕ) {θ u : ℝ}
    (hu : 0 ≤ u) :
    ‖fresnelSeriesTerm M hbar ξ r φ t a b m (θ, u)‖ ≤
      fresnelSeriesMajorant M hbar ξ r φ t a b m (θ, u) := by
  have hnorm_c :
      ‖(Complex.I * Complex.exp (Complex.I * (Real.pi / 4))) ^ m / (m.factorial : ℂ)‖ =
        1 / (m.factorial : ℝ) := by
    rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, norm_exp_I_pi_div_four_self,
      one_pow, Complex.norm_natCast]
  have hlin : ‖a * (Real.cos θ : ℂ) + b * (Real.sin θ : ℂ)‖ ≤ ‖a‖ + ‖b‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    nlinarith [Real.abs_cos_le_one θ, Real.abs_sin_le_one θ, norm_nonneg a, norm_nonneg b]
  have hu_pow : ‖(u : ℂ) ^ (m + 1)‖ = u * u ^ m := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hu, pow_succ']
  rw [fresnelSeriesTerm, fresnelSeriesMajorant, norm_mul, norm_mul, norm_mul, norm_mul, hnorm_c,
    norm_exp_neg_ofReal_mul_sq, norm_pow, hu_pow]
  calc (1 / (m.factorial : ℝ)) * (Real.exp (-(M / (2 * hbar * t)) * u ^ 2) *
          ‖abSeriesKernel M hbar ξ r φ θ t ((u : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)))‖ *
          ‖a * (Real.cos θ : ℂ) + b * (Real.sin θ : ℂ)‖ ^ m * (u * u ^ m))
      ≤ (1 / (m.factorial : ℝ)) * (Real.exp (-(M / (2 * hbar * t)) * u ^ 2) *
          ‖abSeriesKernel M hbar ξ r φ θ t ((u : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)))‖ *
          (‖a‖ + ‖b‖) ^ m * (u * u ^ m)) := by gcongr
    _ = (‖abSeriesKernel M hbar ξ r φ θ t ((u : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)))‖ *
          Real.exp (-(M / (2 * hbar * t)) * u ^ 2) * u) *
          (((‖a‖ + ‖b‖) * u) ^ m / (m.factorial : ℝ)) := by
        rw [mul_pow]; ring

private lemma hasSum_fresnelSeriesMajorant (M hbar ξ r φ t : ℝ) (a b : ℂ) (p : ℝ × ℝ) :
    HasSum (fun m : ℕ ↦ fresnelSeriesMajorant M hbar ξ r φ t a b m p)
      ((‖abSeriesKernel M hbar ξ r φ p.1 t
          ((p.2 : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)))‖ *
        Real.exp (-(M / (2 * hbar * t)) * p.2 ^ 2) * p.2) * Real.exp ((‖a‖ + ‖b‖) * p.2)) := by
  have hexp := NormedSpace.expSeries_div_hasSum_exp ((‖a‖ + ‖b‖) * p.2)
  rw [← Real.exp_eq_exp_ℝ] at hexp
  exact hexp.mul_left _

private lemma continuousOn_fresnelSeriesTerm {M hbar r t : ℝ} (hM : 0 < M) (hhbar : 0 < hbar)
    (hr : 0 ≤ r) (ht : 0 < t) (ξ φ : ℝ) (a b : ℂ) (m : ℕ) :
    ContinuousOn (fresnelSeriesTerm M hbar ξ r φ t a b m) (univ ×ˢ Ici (0 : ℝ)) := by
  have h1 := continuousOn_abSeriesKernel_rotated_prod hM hhbar hr ht ξ φ
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦
      ((Complex.I * Complex.exp (Complex.I * (Real.pi / 4))) ^ m / (m.factorial : ℂ)) *
        Complex.exp (-((M / (2 * hbar * t) : ℝ) : ℂ) * (p.2 : ℂ) ^ 2) *
        (a * (Real.cos p.1 : ℂ) + b * (Real.sin p.1 : ℂ)) ^ m * (p.2 : ℂ) ^ (m + 1))
      (univ ×ˢ Ici (0 : ℝ)) := Continuous.continuousOn (by fun_prop)
  exact (h1.mul h2).congr fun p _ ↦ by
    dsimp only [Pi.mul_apply, fresnelSeriesTerm]; ring

private lemma abMomentIntegrand_prod_eq_double_integral {M hbar r t K : ℝ} (hM : 0 < M)
    (hhbar : 0 < hbar) (hr : 0 ≤ r) (ht : 0 < t) (a b : ℂ)
    (hK : ∀ (ξ φ θ u : ℝ), 0 ≤ u →
      ‖abSeriesKernel M hbar ξ r φ θ t ((u : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)))‖ *
          Real.exp (-(M / (2 * hbar * t)) * u ^ 2 + (‖a‖ + ‖b‖) * u) * u ≤
        K * Real.exp (-(M / (4 * hbar * t)) * u ^ 2))
    (ξ φ : ℝ) (m : ℕ) :
    ∫ p in Ioc 0 (2 * Real.pi) ×ˢ Ioi (0 : ℝ), fresnelSeriesTerm M hbar ξ r φ t a b m p =
      ((Complex.I * Complex.exp (Complex.I * (Real.pi / 4))) ^ m / (m.factorial : ℂ)) *
        ∑ ℓ ∈ Finset.range (m + 1),
          (Nat.choose m ℓ : ℂ) * a ^ (m - ℓ) * b ^ ℓ * abMomentCoeff M hbar ξ r φ t m ℓ := by
  let cₘ : ℂ := (Complex.I * Complex.exp (Complex.I * (Real.pi / 4))) ^ m / (m.factorial : ℂ)
  have hint : IntegrableOn (fresnelSeriesTerm M hbar ξ r φ t a b m)
      (Ioc 0 (2 * Real.pi) ×ˢ Ioi (0 : ℝ)) := by
    have hcont' := (continuousOn_fresnelSeriesTerm hM hhbar hr ht ξ φ a b m).mono
      (prod_mono (subset_univ (Ioc 0 (2 * Real.pi))) Ioi_subset_Ici_self)
    refine (integrableOn_gaussian_prod (by positivity : 0 < M / (4 * hbar * t)) K).mono'
      (hcont'.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with ⟨θ, u⟩ ⟨_, hu⟩
    have hhas := hasSum_fresnelSeriesMajorant M hbar ξ r φ t a b (θ, u)
    have hle := (norm_fresnelSeriesTerm_le M hbar ξ r φ t a b m hu.le).trans
      ((hhas.summable.le_tsum m (fun k _ ↦ by
        rw [fresnelSeriesMajorant]
        exact mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hu.le)
          (div_nonneg (pow_nonneg (mul_nonneg (by positivity) hu.le) _) (Nat.cast_nonneg _)))
      ).trans_eq hhas.tsum_eq)
    refine hle.trans ((le_of_eq (by rw [Real.exp_add]; ring)).trans (hK ξ φ θ u hu.le))
  rw [IntegrableOn] at hint
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [setIntegral_prod _ hint,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hinner (θ : ℝ) :
      ∫ u in Ioi (0 : ℝ), fresnelSeriesTerm M hbar ξ r φ t a b m (θ, u) =
        cₘ * ∑ ℓ ∈ Finset.range (m + 1),
          ((Nat.choose m ℓ : ℂ) * a ^ (m - ℓ) * b ^ ℓ) *
            ∫ u in Ioi (0 : ℝ), abMomentIntegrand M hbar ξ r φ t m ℓ θ u := by
    have hcongr : (fun u : ℝ ↦ fresnelSeriesTerm M hbar ξ r φ t a b m (θ, u)) =
        fun u : ℝ ↦ cₘ * ∑ ℓ ∈ Finset.range (m + 1),
          ((Nat.choose m ℓ : ℂ) * a ^ (m - ℓ) * b ^ ℓ) *
            abMomentIntegrand M hbar ξ r φ t m ℓ θ u := by
      ext u
      have hpow : (a * (Real.cos θ : ℂ) + b * (Real.sin θ : ℂ)) ^ m =
          ∑ ℓ ∈ Finset.range (m + 1), (Nat.choose m ℓ : ℂ) * a ^ (m - ℓ) * b ^ ℓ *
            (Real.cos θ : ℂ) ^ (m - ℓ) * (Real.sin θ : ℂ) ^ ℓ := by
        rw [add_comm, add_pow]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [mul_pow, mul_pow]; ring
      rw [fresnelSeriesTerm]; congr 1
      rw [hpow, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [abMomentIntegrand]; ring
    rw [hcongr, integral_const_mul, integral_finsetSum]
    · congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ integral_const_mul _ _
    · intro ℓ _
      exact (integrableOn_abMomentIntegrand hM hhbar hr ht ξ φ m ℓ θ).const_mul _
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_finsetSum]
  · congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ by
      rw [intervalIntegral.integral_const_mul, abMomentCoeff_def]; rfl
  · intro ℓ _
    exact (continuous_const.mul
      (continuous_integral_abMomentIntegrand hM hhbar hr ht ξ φ m ℓ)).intervalIntegrable _ _

/-- **Series convergence for the Fresnel solution (`HasSum` form)**: for all `0 < M`, `0 < hbar`,
`0 ≤ r`, `0 < t`, `ξ, φ : ℝ`, and arbitrary complex parameters `a, b : ℂ`, the double series over
`m, ℓ` of the moment coefficients converges unconditionally to `abFresnelSol` divided by its
prefactor. -/
theorem hasSum_abFresnelSol {M hbar r t : ℝ} (hM : 0 < M) (hhbar : 0 < hbar) (hr : 0 ≤ r)
    (ht : 0 < t) (ξ φ : ℝ) (a b : ℂ) :
    HasSum
      (fun m : ℕ ↦
        ((Complex.I * Complex.exp (Complex.I * (Real.pi / 4))) ^ m / (m.factorial : ℂ)) *
          ∑ ℓ ∈ Finset.range (m + 1),
            (Nat.choose m ℓ : ℂ) * a ^ (m - ℓ) * b ^ ℓ * abMomentCoeff M hbar ξ r φ t m ℓ)
      (abFresnelSol M hbar ξ r φ t a b /
        (Complex.I * ((M / (2 * Real.pi * hbar * t) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (r : ℂ) ^ 2))) := by
  obtain ⟨K, _, hK⟩ := exists_gaussian_bound_abSeriesKernel_rotated hM hhbar hr ht (‖a‖ + ‖b‖)
  let μ : Measure (ℝ × ℝ) := volume.restrict (Ioc 0 (2 * Real.pi) ×ˢ Ioi (0 : ℝ))
  have hsum_dom : HasSum
      (fun m : ℕ ↦ ∫ p, fresnelSeriesTerm M hbar ξ r φ t a b m p ∂μ)
      (∫ p, fresnelIntegrand M hbar ξ r φ t a b p.1 p.2 ∂μ) := by
    refine hasSum_integral_of_dominated_convergence (fresnelSeriesMajorant M hbar ξ r φ t a b)
      (fun m ↦ ((continuousOn_fresnelSeriesTerm hM hhbar hr ht ξ φ a b m).mono
        (prod_mono (subset_univ (Ioc 0 (2 * Real.pi))) Ioi_subset_Ici_self)).aestronglyMeasurable
        (measurableSet_Ioc.prod measurableSet_Ioi))
      (fun m ↦ ?_)
      (ae_of_all _ fun p ↦ (hasSum_fresnelSeriesMajorant M hbar ξ r φ t a b p).summable)
      ?_ (ae_of_all _ fun p ↦ ?_)
    · filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with p hp
      exact norm_fresnelSeriesTerm_le M hbar ξ r φ t a b m hp.2.le
    · have htsum_eq :
          (fun p : ℝ × ℝ ↦ ∑' m : ℕ, fresnelSeriesMajorant M hbar ξ r φ t a b m p) =
            fun p : ℝ × ℝ ↦
              (‖abSeriesKernel M hbar ξ r φ p.1 t
                  ((p.2 : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)))‖ *
                Real.exp (-(M / (2 * hbar * t)) * p.2 ^ 2) * p.2) *
                Real.exp ((‖a‖ + ‖b‖) * p.2) :=
        funext fun p ↦ (hasSum_fresnelSeriesMajorant M hbar ξ r φ t a b p).tsum_eq
      rw [htsum_eq]
      have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
          (‖abSeriesKernel M hbar ξ r φ p.1 t
              ((p.2 : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)))‖ *
            Real.exp (-(M / (2 * hbar * t)) * p.2 ^ 2) * p.2) *
            Real.exp ((‖a‖ + ‖b‖) * p.2)) (Ioc 0 (2 * Real.pi) ×ˢ Ioi (0 : ℝ)) := by
        have hker := continuousOn_abSeriesKernel_rotated_prod hM hhbar hr ht ξ φ
        have hmul1 : ContinuousOn (fun p : ℝ × ℝ ↦
            Real.exp (-(M / (2 * hbar * t)) * p.2 ^ 2) * p.2) (univ ×ˢ Ici (0 : ℝ)) :=
          Continuous.continuousOn (by fun_prop)
        have hmul2 : ContinuousOn (fun p : ℝ × ℝ ↦
            Real.exp ((‖a‖ + ‖b‖) * p.2)) (univ ×ˢ Ici (0 : ℝ)) :=
          Continuous.continuousOn (by fun_prop)
        exact (((hker.norm.mul hmul1).mul hmul2).congr fun p _ ↦ by
          dsimp only [Pi.mul_apply]; ring).mono
          (prod_mono (subset_univ (Ioc 0 (2 * Real.pi))) Ioi_subset_Ici_self)
      refine (integrableOn_gaussian_prod (by positivity : 0 < M / (4 * hbar * t)) K).mono'
        (hcont.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioi)) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)]
        with ⟨θ, u⟩ ⟨_, hu⟩
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _)
        (Real.exp_pos _).le) hu.le) (Real.exp_pos _).le)]
      have hbd := hK ξ φ θ u hu.le
      rw [Real.exp_add] at hbd
      exact (le_of_eq (by ring)).trans hbd
    · let w : ℂ := Complex.I * ((p.2 : ℂ) * Complex.exp (Complex.I * (Real.pi / 4))) *
        (a * (Real.cos p.1 : ℂ) + b * (Real.sin p.1 : ℂ))
      have hexp := NormedSpace.expSeries_div_hasSum_exp w
      rw [← Complex.exp_eq_exp_ℂ] at hexp
      have hmul := hexp.mul_left
        (abSeriesKernel M hbar ξ r φ p.1 t ((p.2 : ℂ) * Complex.exp (Complex.I * (Real.pi / 4))) *
          Complex.exp (-((M / (2 * hbar * t) : ℝ) : ℂ) * (p.2 : ℂ) ^ 2) * (p.2 : ℂ))
      have heq_lim :
          (abSeriesKernel M hbar ξ r φ p.1 t ((p.2 : ℂ) * Complex.exp (Complex.I * (Real.pi / 4))) *
            Complex.exp (-((M / (2 * hbar * t) : ℝ) : ℂ) * (p.2 : ℂ) ^ 2) * (p.2 : ℂ)) *
            Complex.exp w =
          fresnelIntegrand M hbar ξ r φ t a b p.1 p.2 := by
        rw [fresnelIntegrand_def]; dsimp only [w]; ring
      rw [← heq_lim]
      exact hmul.congr_fun fun m ↦ by
        dsimp only [w]; rw [fresnelSeriesTerm, mul_pow, mul_pow, pow_succ']; ring
  have hleft : (fun m : ℕ ↦ ∫ p, fresnelSeriesTerm M hbar ξ r φ t a b m p ∂μ) = fun m ↦
      ((Complex.I * Complex.exp (Complex.I * (Real.pi / 4))) ^ m / (m.factorial : ℂ)) *
        ∑ ℓ ∈ Finset.range (m + 1),
          (Nat.choose m ℓ : ℂ) * a ^ (m - ℓ) * b ^ ℓ * abMomentCoeff M hbar ξ r φ t m ℓ :=
    funext fun m ↦ abMomentIntegrand_prod_eq_double_integral hM hhbar hr ht a b hK ξ φ m
  let pref : ℂ := Complex.I * ((M / (2 * Real.pi * hbar * t) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (r : ℂ) ^ 2)
  have hpref_ne : pref ≠ 0 := mul_ne_zero
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)))
    (Complex.exp_ne_zero _)
  have hright : (∫ p, fresnelIntegrand M hbar ξ r φ t a b p.1 p.2 ∂μ) =
      abFresnelSol M hbar ξ r φ t a b / pref := by
    have hint_prod := integrableOn_fresnelIntegrand_prod hM hhbar hr ht ξ φ a b
    rw [IntegrableOn, Measure.volume_eq_prod] at hint_prod
    dsimp only [μ]
    rw [Measure.volume_eq_prod, setIntegral_prod _ hint_prod,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi), abFresnelSol_def]
    exact (mul_div_cancel_left₀ _ hpref_ne).symm
  rw [hleft, hright] at hsum_dom
  exact hsum_dom

/-- **Series expansion of the Fresnel solution**: for all `0 < M`, `0 < hbar`, `0 ≤ r`, `0 < t`,
`ξ, φ : ℝ`, and arbitrary `a, b : ℂ`,
$$\psi_{a,b}(r, \phi, t) = i \frac{M}{2\pi \hbar t} e^{\frac{i M}{2 \hbar t} r^2}
\sum_{m=0}^{\infty} \frac{(i e^{i \pi / 4})^m}{m!} \sum_{\ell=0}^{m} \binom{m}{\ell}
a^{m-\ell} b^{\ell} c_{m,\ell}(r, \phi, t).$$ -/
theorem abFresnelSol_eq_tsum {M hbar r t : ℝ} (hM : 0 < M) (hhbar : 0 < hbar) (hr : 0 ≤ r)
    (ht : 0 < t) (ξ φ : ℝ) (a b : ℂ) :
    abFresnelSol M hbar ξ r φ t a b =
      Complex.I * ((M / (2 * Real.pi * hbar * t) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (r : ℂ) ^ 2) *
        ∑' m : ℕ, ((Complex.I * Complex.exp (Complex.I * (Real.pi / 4))) ^ m / (m.factorial : ℂ)) *
          ∑ ℓ ∈ Finset.range (m + 1),
            (Nat.choose m ℓ : ℂ) * a ^ (m - ℓ) * b ^ ℓ * abMomentCoeff M hbar ξ r φ t m ℓ := by
  have hsum := (hasSum_abFresnelSol hM hhbar hr ht ξ φ a b).tsum_eq
  rw [hsum, mul_div_cancel₀]
  exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)))
    (Complex.exp_ne_zero _)

end MomentSeries

/-! ### Aharonov–Bohm Infinite-Order Differential Operator and Representation Theorem -/

section InfOrderOperator

/-- The component infinite-order differential operator
$\mathcal{G}_{m,\ell}(\mathcal{D}_w) := \bigl(g(-i \mathcal{D}_w)\bigr)^{m - \ell}$. -/
def abDiffOpG (g : ℂ → ℂ) (m ℓ : ℕ) : (ℂ → ℂ) → (ℂ → ℂ) :=
  (Complex.infOrderDiffOp g)^[m - ℓ]

/-- Definitional unfolding of `abDiffOpG`. -/
theorem abDiffOpG_def (g : ℂ → ℂ) (m ℓ : ℕ) :
    abDiffOpG g m ℓ = (Complex.infOrderDiffOp g)^[m - ℓ] := by
  rfl

@[simp, grind =]
theorem abDiffOpG_self (g : ℂ → ℂ) (m : ℕ) (f : ℂ → ℂ) :
    abDiffOpG g m m f = f := by
  rw [abDiffOpG_def, Nat.sub_self, Function.iterate_zero_apply]

/-- The component infinite-order differential operator
$\mathcal{H}_{\ell}(\mathcal{D}_w) := \bigl(h(-i \mathcal{D}_w)\bigr)^{\ell}$. -/
def abDiffOpH (h : ℂ → ℂ) (ℓ : ℕ) : (ℂ → ℂ) → (ℂ → ℂ) :=
  (Complex.infOrderDiffOp h)^[ℓ]

/-- Definitional unfolding of `abDiffOpH`. -/
theorem abDiffOpH_def (h : ℂ → ℂ) (ℓ : ℕ) :
    abDiffOpH h ℓ = (Complex.infOrderDiffOp h)^[ℓ] := by
  rfl

@[simp, grind =]
theorem abDiffOpH_zero (h : ℂ → ℂ) (f : ℂ → ℂ) :
    abDiffOpH h 0 f = f := by
  rw [abDiffOpH_def, Function.iterate_zero_apply]

private lemma iterate_infOrderDiffOp_map_zero (g : ℂ → ℂ) (k : ℕ) :
    (Complex.infOrderDiffOp g)^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simpa using Complex.infOrderDiffOp_smul g 0 0

@[simp, grind =]
theorem abDiffOpG_map_zero (g : ℂ → ℂ) (m ℓ : ℕ) :
    abDiffOpG g m ℓ 0 = 0 := by
  rw [abDiffOpG_def]; exact iterate_infOrderDiffOp_map_zero g (m - ℓ)

@[simp, grind =]
theorem abDiffOpH_map_zero (h : ℂ → ℂ) (ℓ : ℕ) :
    abDiffOpH h ℓ 0 = 0 := by
  rw [abDiffOpH_def]; exact iterate_infOrderDiffOp_map_zero h ℓ

/-- The infinite-order differential operator associated with the Aharonov–Bohm field:
$$\mathcal{U}(r, \phi, t; \mathcal{D}_w) f(w) :=
i \frac{M}{2\pi \hbar t} e^{\frac{i M}{2 \hbar t} r^2}
\sum_{m=0}^{\infty} \frac{(i e^{i \pi / 4})^m}{m!} \sum_{\ell=0}^{m} \binom{m}{\ell}
c_{m,\ell}(r, \phi, t) \,
\mathcal{G}_{m,\ell}(\mathcal{D}_w)\mathcal{H}_{\ell}(\mathcal{D}_w) f(w).$$ -/
def abInfOrderOp (M hbar ξ r φ t : ℝ) (g h : ℂ → ℂ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  Complex.I * ((M / (2 * Real.pi * hbar * t) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (r : ℂ) ^ 2) *
    ∑' m : ℕ, ((Complex.I * Complex.exp (Complex.I * (Real.pi / 4))) ^ m / (m.factorial : ℂ)) *
      ∑ ℓ ∈ Finset.range (m + 1),
        (Nat.choose m ℓ : ℂ) * abMomentCoeff M hbar ξ r φ t m ℓ *
          abDiffOpG g m ℓ (abDiffOpH h ℓ f) w

/-- Definitional unfolding of `abInfOrderOp`. -/
theorem abInfOrderOp_def (M hbar ξ r φ t : ℝ) (g h : ℂ → ℂ) (f : ℂ → ℂ) (w : ℂ) :
    abInfOrderOp M hbar ξ r φ t g h f w =
      Complex.I * ((M / (2 * Real.pi * hbar * t) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (r : ℂ) ^ 2) *
        ∑' m : ℕ, ((Complex.I * Complex.exp (Complex.I * (Real.pi / 4))) ^ m / (m.factorial : ℂ)) *
          ∑ ℓ ∈ Finset.range (m + 1),
            (Nat.choose m ℓ : ℂ) * abMomentCoeff M hbar ξ r φ t m ℓ *
              abDiffOpG g m ℓ (abDiffOpH h ℓ f) w := by
  rfl

@[simp, grind =]
theorem abInfOrderOp_zero (M hbar ξ r φ t : ℝ) (g h : ℂ → ℂ) (w : ℂ) :
    abInfOrderOp M hbar ξ r φ t g h 0 w = 0 := by
  simp [abInfOrderOp_def]

/-- **Infinite-order differential operator representation of the Aharonov–Bohm solution**:
for all `0 < M`, `0 < hbar`, `0 ≤ r`, `0 < t`, `ξ, φ : ℝ`, entire functions `g, h : ℂ → ℂ`,
and any `a : ℂ`,
$$\psi_{g(a),h(a)}(r, \phi, t) = \mathcal{U}(r, \phi, t; \mathcal{D}_w) e^{i a w}\Big|_{w=0}.$$ -/
theorem abFresnelSol_eq_abInfOrderOp_eval_zero {M hbar r t : ℝ} (hM : 0 < M) (hhbar : 0 < hbar)
    (hr : 0 ≤ r) (ht : 0 < t) (ξ φ : ℝ) {g h : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hh : Differentiable ℂ h) (a : ℂ) :
    abFresnelSol M hbar ξ r φ t (g a) (h a) =
      abInfOrderOp M hbar ξ r φ t g h (fun w ↦ Complex.exp (Complex.I * a * w)) 0 := by
  have hexp_A1 : Complex.IsExponentialType1 (fun w : ℂ ↦ Complex.exp (Complex.I * a * w)) :=
    (Complex.hasExpTypeBound_exp_mul (B := max 1 ‖Complex.I * a‖)
      (le_max_right 1 _)).isExponentialType1 (zero_lt_one.trans_le (le_max_left 1 _))
  rw [abFresnelSol_eq_tsum hM hhbar hr ht ξ φ (g a) (h a), abInfOrderOp_def]
  congr 1; refine tsum_congr fun m ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hH : abDiffOpH h ℓ (fun w ↦ Complex.exp (Complex.I * a * w)) =
      (h a ^ ℓ) • fun w ↦ Complex.exp (Complex.I * a * w) := by
    rw [abDiffOpH_def, Complex.iterate_infOrderDiffOp_exp_mul hh ℓ a]; rfl
  have hGH : abDiffOpG g m ℓ (abDiffOpH h ℓ (fun w ↦ Complex.exp (Complex.I * a * w))) 0 =
      h a ^ ℓ * g a ^ (m - ℓ) := by
    rw [hH, abDiffOpG_def, Complex.iterate_infOrderDiffOp_smul hg (m - ℓ) (h a ^ ℓ) hexp_A1,
      Complex.iterate_infOrderDiffOp_exp_mul hg (m - ℓ) a]
    simp
  rw [hGH]; ring

end InfOrderOperator

/-! ### Continuity of the Aharonov–Bohm Infinite-Order Differential Operator on $A_1$ -/

section ContinuityOnA1

/-- **Component derivative-type norm finiteness**: for entire `g, h : ℂ → ℂ`, `0 < b`, and
`f ∈ E_b^{(1)}`, the composition
$\mathcal{G}_{m,\ell}(\mathcal{D}_w) \mathcal{H}_{\ell}(\mathcal{D}_w) f$
remains in $E_b^{(1)}$. -/
theorem hasFiniteDerivTypeNorm1_abDiffOpGH {g h : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hh : Differentiable ℂ h) {b : ℝ} (hb : 0 < b) {f : ℂ → ℂ}
    (hf : Complex.HasFiniteDerivTypeNorm1 b f) (m ℓ : ℕ) :
    Complex.HasFiniteDerivTypeNorm1 b (abDiffOpG g m ℓ (abDiffOpH h ℓ f)) := by
  rw [abDiffOpG_def, abDiffOpH_def]
  exact Complex.hasFiniteDerivTypeNorm1_iterate_infOrderDiffOp hg hb
    (Complex.hasFiniteDerivTypeNorm1_iterate_infOrderDiffOp hh hb hf ℓ) (m - ℓ)

/-- **Component derivative-type norm estimate**: for entire `g, h : ℂ → ℂ`, `0 < b`, and
`f ∈ E_b^{(1)}`, the derivative-type norm satisfies
`derivTypeNorm1 b (abDiffOpG g m ℓ (abDiffOpH h ℓ f)) ≤`
`entireTaylorMajorant g b ^ (m - ℓ) * entireTaylorMajorant h b ^ ℓ * derivTypeNorm1 b f`. -/
theorem derivTypeNorm1_abDiffOpGH_le {g h : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hh : Differentiable ℂ h) {b : ℝ} (hb : 0 < b) {f : ℂ → ℂ}
    (hf : Complex.HasFiniteDerivTypeNorm1 b f) (m ℓ : ℕ) :
    Complex.derivTypeNorm1 b (abDiffOpG g m ℓ (abDiffOpH h ℓ f)) ≤
      Complex.entireTaylorMajorant g b ^ (m - ℓ) * Complex.entireTaylorMajorant h b ^ ℓ *
        Complex.derivTypeNorm1 b f := by
  rw [abDiffOpG_def, abDiffOpH_def]
  have h1 := Complex.derivTypeNorm1_iterate_infOrderDiffOp_le hg hb
    (Complex.hasFiniteDerivTypeNorm1_iterate_infOrderDiffOp hh hb hf ℓ) (m - ℓ)
  have h2 := Complex.derivTypeNorm1_iterate_infOrderDiffOp_le hh hb hf ℓ
  calc Complex.derivTypeNorm1 b ((Complex.infOrderDiffOp g)^[m - ℓ]
          ((Complex.infOrderDiffOp h)^[ℓ] f))
      ≤ Complex.entireTaylorMajorant g b ^ (m - ℓ) *
          Complex.derivTypeNorm1 b ((Complex.infOrderDiffOp h)^[ℓ] f) := h1
    _ ≤ Complex.entireTaylorMajorant g b ^ (m - ℓ) *
          (Complex.entireTaylorMajorant h b ^ ℓ * Complex.derivTypeNorm1 b f) :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (Complex.entireTaylorMajorant_nonneg g hb.le) _)
    _ = Complex.entireTaylorMajorant g b ^ (m - ℓ) * Complex.entireTaylorMajorant h b ^ ℓ *
          Complex.derivTypeNorm1 b f := (mul_assoc _ _ _).symm

/-- **Component pointwise growth estimate**: for entire `g, h : ℂ → ℂ`, `0 < b`, `f ∈ E_b^{(1)}`,
and any `m, ℓ : ℕ` and `w : ℂ`,
$$|\mathcal{G}_{m,\ell}(\mathcal{D}_w) \mathcal{H}_{\ell}(\mathcal{D}_w) f(w)| \leq
q_b(f) \widetilde{g}(b)^{m-\ell} \widetilde{h}(b)^\ell e^{b |w|}.$$ -/
theorem norm_abDiffOpGH_le {g h : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hh : Differentiable ℂ h) {b : ℝ} (hb : 0 < b) {f : ℂ → ℂ}
    (hf : Complex.HasFiniteDerivTypeNorm1 b f) (m ℓ : ℕ) (w : ℂ) :
    ‖abDiffOpG g m ℓ (abDiffOpH h ℓ f) w‖ ≤
      Complex.derivTypeNorm1 b f * Complex.entireTaylorMajorant g b ^ (m - ℓ) *
        Complex.entireTaylorMajorant h b ^ ℓ * Real.exp (b * ‖w‖) := by
  have hfin := hasFiniteDerivTypeNorm1_abDiffOpGH hg hh hb hf m ℓ
  have hbd := Complex.hasExpTypeBound_of_hasFiniteDerivTypeNorm1 hb hfin
  have hpt := Complex.norm_le_expTypeNorm_mul_exp hbd w
  have hexp := Complex.expTypeNorm_le_derivTypeNorm1 hb hfin
  have hderiv := derivTypeNorm1_abDiffOpGH_le hg hh hb hf m ℓ
  calc ‖abDiffOpG g m ℓ (abDiffOpH h ℓ f) w‖
      ≤ Complex.expTypeNorm b (abDiffOpG g m ℓ (abDiffOpH h ℓ f)) * Real.exp (b * ‖w‖) := hpt
    _ ≤ Complex.derivTypeNorm1 b (abDiffOpG g m ℓ (abDiffOpH h ℓ f)) * Real.exp (b * ‖w‖) :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
    _ ≤ (Complex.entireTaylorMajorant g b ^ (m - ℓ) * Complex.entireTaylorMajorant h b ^ ℓ *
          Complex.derivTypeNorm1 b f) * Real.exp (b * ‖w‖) :=
        mul_le_mul_of_nonneg_right hderiv (Real.exp_pos _).le
    _ = Complex.derivTypeNorm1 b f * Complex.entireTaylorMajorant g b ^ (m - ℓ) *
          Complex.entireTaylorMajorant h b ^ ℓ * Real.exp (b * ‖w‖) := by ring

private lemma summable_pow_div_sqrt_factorial (R : ℝ) :
    Summable fun m : ℕ ↦ R ^ m / √(m.factorial : ℝ) := by
  have hexp := (NormedSpace.expSeries_div_hasSum_exp (4 * R ^ 2)).summable
  have htend : Tendsto (fun m : ℕ ↦ (4 * R ^ 2) ^ m / (m.factorial : ℝ)) atTop (𝓝 0) :=
    hexp.tendsto_atTop_zero
  refine Summable.of_norm_bounded_eventually_nat summable_geometric_two ?_
  filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with m hm
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hsqrt_pos : 0 < √(m.factorial : ℝ) := Real.sqrt_pos.mpr hfac_pos
  have hsq_le : ((2 * |R|) ^ m / √(m.factorial : ℝ)) ^ 2 ≤ 1 ^ 2 := by
    rw [div_pow, Real.sq_sqrt hfac_pos.le, ← pow_mul, mul_comm m 2, pow_mul, mul_pow,
      show (2 : ℝ) ^ 2 = 4 by norm_num, sq_abs]
    exact hm.le.trans (by norm_num)
  have hle_one : (2 * |R|) ^ m / √(m.factorial : ℝ) ≤ 1 := by
    nlinarith [show (0 : ℝ) ≤ (2 * |R|) ^ m / √(m.factorial : ℝ) by positivity]
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hsqrt_pos]
  calc |R| ^ m / √(m.factorial : ℝ)
      = ((2 * |R|) ^ m / √(m.factorial : ℝ)) * (1 / 2 : ℝ) ^ m := by
        rw [mul_pow, div_pow, one_pow]; field_simp
    _ ≤ 1 * (1 / 2 : ℝ) ^ m := mul_le_mul_of_nonneg_right hle_one (by positivity)
    _ = (1 / 2 : ℝ) ^ m := one_mul _

private def abInfOrderOpTerm (M hbar ξ r φ t : ℝ) (g h : ℂ → ℂ) (f : ℂ → ℂ) (m : ℕ)
    (w : ℂ) : ℂ :=
  ((Complex.I * Complex.exp (Complex.I * (Real.pi / 4))) ^ m / (m.factorial : ℂ)) *
    ∑ ℓ ∈ Finset.range (m + 1),
      (Nat.choose m ℓ : ℂ) * abMomentCoeff M hbar ξ r φ t m ℓ *
        abDiffOpG g m ℓ (abDiffOpH h ℓ f) w

private lemma norm_abInfOrderOpTerm_le {M hbar r t B K : ℝ} (hM : 0 < M) (hhbar : 0 < hbar)
    (ht : 0 < t) (hB : 0 < B) (hK_pos : 0 < K) (ξ φ : ℝ) {g h f : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hh : Differentiable ℂ h) (hf : Complex.HasExpTypeBound B f)
    (hK : ∀ m ℓ : ℕ, ‖abMomentCoeff M hbar ξ r φ t m ℓ‖ ≤
      K * Real.Gamma (((m : ℝ) + 2) / 2) / (2 * (M / (4 * hbar * t)) ^ (((m : ℝ) + 2) / 2)))
    (m : ℕ) (w : ℂ) :
    ‖abInfOrderOpTerm M hbar ξ r φ t g h f m w‖ ≤
      (K / (2 * (M / (4 * hbar * t))) *
        (((Complex.entireTaylorMajorant g (Real.exp 1 * B) +
            Complex.entireTaylorMajorant h (Real.exp 1 * B)) /
            √(M / (4 * hbar * t))) ^ m / √(m.factorial : ℝ))) *
        Complex.expTypeNorm B f * Real.exp (Real.exp 1 * B * ‖w‖) := by
  let b : ℝ := Real.exp 1 * B
  let γ : ℝ := M / (4 * hbar * t)
  let Mg : ℝ := Complex.entireTaylorMajorant g b
  let Mh : ℝ := Complex.entireTaylorMajorant h b
  have hb : 0 < b := mul_pos (Real.exp_pos 1) hB
  have hγ : 0 < γ := by positivity
  have hMg : 0 ≤ Mg := Complex.entireTaylorMajorant_nonneg g hb.le
  have hMh : 0 ≤ Mh := Complex.entireTaylorMajorant_nonneg h hb.le
  have hf_fin := Complex.hasFiniteDerivTypeNorm1_of_hasExpTypeBound hB hf
  have hnorm_deriv : Complex.derivTypeNorm1 b f ≤ Complex.expTypeNorm B f :=
    Complex.derivTypeNorm1_le_expTypeNorm hB hf
  have hnorm_pref :
      ‖(Complex.I * Complex.exp (Complex.I * (Real.pi / 4))) ^ m / (m.factorial : ℂ)‖ =
        1 / (m.factorial : ℝ) := by
    rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, norm_exp_I_pi_div_four_self,
      one_pow, Complex.norm_natCast]
  have hbinom : ∑ ℓ ∈ Finset.range (m + 1),
      (Nat.choose m ℓ : ℝ) * Mg ^ (m - ℓ) * Mh ^ ℓ = (Mg + Mh) ^ m := by
    rw [add_comm Mg Mh, add_pow]
    refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
  have hsum_bd :
      ‖∑ ℓ ∈ Finset.range (m + 1), (Nat.choose m ℓ : ℂ) * abMomentCoeff M hbar ξ r φ t m ℓ *
          abDiffOpG g m ℓ (abDiffOpH h ℓ f) w‖ ≤
        (K * Real.Gamma (((m : ℝ) + 2) / 2) / (2 * γ ^ (((m : ℝ) + 2) / 2))) *
          Complex.expTypeNorm B f * (Mg + Mh) ^ m * Real.exp (b * ‖w‖) := by
    have hK_nn : 0 ≤ K * Real.Gamma (((m : ℝ) + 2) / 2) / (2 * γ ^ (((m : ℝ) + 2) / 2)) :=
      (norm_nonneg _).trans (hK m 0)
    calc ‖∑ ℓ ∈ Finset.range (m + 1), (Nat.choose m ℓ : ℂ) * abMomentCoeff M hbar ξ r φ t m ℓ *
            abDiffOpG g m ℓ (abDiffOpH h ℓ f) w‖
        ≤ ∑ ℓ ∈ Finset.range (m + 1), ‖(Nat.choose m ℓ : ℂ) * abMomentCoeff M hbar ξ r φ t m ℓ *
            abDiffOpG g m ℓ (abDiffOpH h ℓ f) w‖ := norm_sum_le _ _
      _ ≤ ∑ ℓ ∈ Finset.range (m + 1),
            (Nat.choose m ℓ : ℝ) *
              (K * Real.Gamma (((m : ℝ) + 2) / 2) / (2 * γ ^ (((m : ℝ) + 2) / 2))) *
              (Complex.expTypeNorm B f * Mg ^ (m - ℓ) * Mh ^ ℓ * Real.exp (b * ‖w‖)) := by
          refine Finset.sum_le_sum fun ℓ _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          have hgh : ‖abDiffOpG g m ℓ (abDiffOpH h ℓ f) w‖ ≤
              Complex.expTypeNorm B f * Mg ^ (m - ℓ) * Mh ^ ℓ * Real.exp (b * ‖w‖) :=
            (norm_abDiffOpGH_le hg hh hb hf_fin m ℓ w).trans (by gcongr)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hK m ℓ) (Nat.cast_nonneg _)) hgh
            (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hK_nn)
      _ = (K * Real.Gamma (((m : ℝ) + 2) / 2) / (2 * γ ^ (((m : ℝ) + 2) / 2))) *
            Complex.expTypeNorm B f *
            (∑ ℓ ∈ Finset.range (m + 1), (Nat.choose m ℓ : ℝ) * Mg ^ (m - ℓ) * Mh ^ ℓ) *
            Real.exp (b * ‖w‖) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
      _ = (K * Real.Gamma (((m : ℝ) + 2) / 2) / (2 * γ ^ (((m : ℝ) + 2) / 2))) *
            Complex.expTypeNorm B f * (Mg + Mh) ^ m * Real.exp (b * ‖w‖) := by rw [hbinom]
  have hgam : Real.Gamma (((m : ℝ) + 2) / 2) ≤ √(m.factorial : ℝ) := by
    rw [show ((m : ℝ) + 2) / 2 = (m : ℝ) / 2 + 1 by ring]
    exact Real.Gamma_natCast_div_two_add_one_le m
  have hγ_pow : γ ^ (((m : ℝ) + 2) / 2) = √γ ^ m * γ := by
    rw [show ((m : ℝ) + 2) / 2 = (1 / 2 : ℝ) * (m : ℝ) + 1 by ring, Real.rpow_add hγ,
      Real.rpow_one, Real.rpow_mul hγ.le, ← Real.sqrt_eq_rpow, Real.rpow_natCast]
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hsqrt_fac_pos : 0 < √(m.factorial : ℝ) := Real.sqrt_pos.mpr hfac_pos
  have hsqrt_γ_pos : 0 < √γ := Real.sqrt_pos.mpr hγ
  rw [abInfOrderOpTerm, norm_mul, hnorm_pref]
  calc (1 / (m.factorial : ℝ)) *
          ‖∑ ℓ ∈ Finset.range (m + 1), (Nat.choose m ℓ : ℂ) * abMomentCoeff M hbar ξ r φ t m ℓ *
              abDiffOpG g m ℓ (abDiffOpH h ℓ f) w‖
      ≤ (1 / (m.factorial : ℝ)) *
          ((K * Real.Gamma (((m : ℝ) + 2) / 2) / (2 * γ ^ (((m : ℝ) + 2) / 2))) *
            Complex.expTypeNorm B f * (Mg + Mh) ^ m * Real.exp (b * ‖w‖)) := by gcongr
    _ ≤ (1 / (m.factorial : ℝ)) *
          ((K * √(m.factorial : ℝ) / (2 * γ ^ (((m : ℝ) + 2) / 2))) *
            Complex.expTypeNorm B f * (Mg + Mh) ^ m * Real.exp (b * ‖w‖)) := by
        gcongr; exact Complex.expTypeNorm_nonneg B f
    _ = (K / (2 * γ) * (((Mg + Mh) / √γ) ^ m / √(m.factorial : ℝ))) *
          Complex.expTypeNorm B f * Real.exp (b * ‖w‖) := by
        rw [hγ_pow, div_pow]
        field_simp [hfac_pos.ne', hsqrt_fac_pos.ne', hsqrt_γ_pos.ne', hγ.ne']
        rw [Real.sq_sqrt hfac_pos.le]

private lemma hasExpTypeBound_abInfOrderOp_with_const {M hbar r t B : ℝ} (hM : 0 < M)
    (hhbar : 0 < hbar) (hr : 0 ≤ r) (ht : 0 < t) (hB : 0 < B) (ξ φ : ℝ) {g h : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hh : Differentiable ℂ h) :
    ∃ C > 0, ∀ f : ℂ → ℂ, Complex.HasExpTypeBound B f →
      Complex.HasExpTypeBound (Real.exp 1 * B) (abInfOrderOp M hbar ξ r φ t g h f) ∧
        Complex.expTypeNorm (Real.exp 1 * B) (abInfOrderOp M hbar ξ r φ t g h f) ≤
          C * Complex.expTypeNorm B f := by
  obtain ⟨K, hK_pos, hK⟩ := exists_norm_abMomentCoeff_le hM hhbar hr ht ξ φ
  let b : ℝ := Real.exp 1 * B
  let γ : ℝ := M / (4 * hbar * t)
  let R : ℝ := (Complex.entireTaylorMajorant g b + Complex.entireTaylorMajorant h b) / √γ
  let a : ℕ → ℝ := fun m ↦ K / (2 * γ) * (R ^ m / √(m.factorial : ℝ))
  have hb : 0 < b := mul_pos (Real.exp_pos 1) hB
  have hγ : 0 < γ := by positivity
  have ha_summ : Summable a := (summable_pow_div_sqrt_factorial R).mul_left (K / (2 * γ))
  have ha_nn (m : ℕ) : 0 ≤ a m := by
    dsimp [a, R]
    exact mul_nonneg (by positivity) (div_nonneg (pow_nonneg (div_nonneg (add_nonneg
      (Complex.entireTaylorMajorant_nonneg g hb.le)
      (Complex.entireTaylorMajorant_nonneg h hb.le)) (Real.sqrt_nonneg _)) _) (Real.sqrt_nonneg _))
  let prefNorm : ℝ := M / (2 * Real.pi * hbar * t)
  let C : ℝ := prefNorm * (∑' m : ℕ, a m) + 1
  have hC : 0 < C := by
    have htsum_nn : 0 ≤ ∑' m : ℕ, a m := tsum_nonneg ha_nn
    dsimp [C, prefNorm]; positivity
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  have hf_fin := Complex.hasFiniteDerivTypeNorm1_of_hasExpTypeBound hB hf
  have hterm_diff (m : ℕ) : Differentiable ℂ (abInfOrderOpTerm M hbar ξ r φ t g h f m) := by
    change Differentiable ℂ fun w ↦
      ((Complex.I * Complex.exp (Complex.I * (Real.pi / 4))) ^ m / (m.factorial : ℂ)) *
        ∑ ℓ ∈ Finset.range (m + 1), (Nat.choose m ℓ : ℂ) * abMomentCoeff M hbar ξ r φ t m ℓ *
          abDiffOpG g m ℓ (abDiffOpH h ℓ f) w
    exact (differentiable_const _).mul (Differentiable.fun_sum fun ℓ _ ↦
      (differentiable_const _).mul ((Complex.hasFiniteDerivTypeNorm1_def _ _).mp
        (hasFiniteDerivTypeNorm1_abDiffOpGH hg hh hb hf_fin m ℓ)).1)
  have hterm_bd (m : ℕ) (w : ℂ) :
      ‖abInfOrderOpTerm M hbar ξ r φ t g h f m w‖ ≤
        a m * Complex.expTypeNorm B f * Real.exp (b * ‖w‖) :=
    norm_abInfOrderOpTerm_le hM hhbar ht hB hK_pos ξ φ hg hh hf hK m w
  have hseries_diff :
      Differentiable ℂ (fun w : ℂ ↦ ∑' m : ℕ, abInfOrderOpTerm M hbar ξ r φ t g h f m w) :=
    fun w₀ ↦ by
      let R₀ : ℝ := ‖w₀‖ + 1
      have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
      have hsumm_R₀ : Summable fun m : ℕ ↦ a m * Complex.expTypeNorm B f * Real.exp (b * R₀) :=
        (ha_summ.mul_right (Complex.expTypeNorm B f)).mul_right (Real.exp (b * R₀))
      have hdiffOn : DifferentiableOn ℂ
          (fun w : ℂ ↦ ∑' m : ℕ, abInfOrderOpTerm M hbar ξ r φ t g h f m w)
          (Metric.ball 0 R₀) :=
        Complex.differentiableOn_tsum_of_summable_norm hsumm_R₀
          (fun m ↦ (hterm_diff m).differentiableOn) Metric.isOpen_ball fun m w hw ↦ by
            have hw_le : ‖w‖ ≤ R₀ := le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
            exact (hterm_bd m w).trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw_le hb.le))
              (mul_nonneg (ha_nn m) (Complex.expTypeNorm_nonneg B f)))
      exact hdiffOn.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [R₀, Metric.mem_ball]))
  have hU_diff : Differentiable ℂ (abInfOrderOp M hbar ξ r φ t g h f) := by
    have heq : abInfOrderOp M hbar ξ r φ t g h f = fun w ↦
        (Complex.I * ((M / (2 * Real.pi * hbar * t) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (r : ℂ) ^ 2)) *
          ∑' m : ℕ, abInfOrderOpTerm M hbar ξ r φ t g h f m w := by
      ext w; rw [abInfOrderOp_def]; rfl
    rw [heq]; exact hseries_diff.const_mul _
  have hnorm_pref :
      ‖Complex.I * ((M / (2 * Real.pi * hbar * t) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (r : ℂ) ^ 2)‖ =
        prefNorm := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity),
      show Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (r : ℂ) ^ 2 =
        (((M / (2 * hbar * t)) * r ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hpt_bound (w : ℂ) :
      ‖abInfOrderOp M hbar ξ r φ t g h f w‖ * Real.exp (-b * ‖w‖) ≤
        C * Complex.expTypeNorm B f := by
    have hsumm_w : Summable fun m : ℕ ↦ ‖abInfOrderOpTerm M hbar ξ r φ t g h f m w‖ :=
      ((ha_summ.mul_right (Complex.expTypeNorm B f)).mul_right (Real.exp (b * ‖w‖))).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) (fun m ↦ hterm_bd m w)
    have hmaj_w := (ha_summ.mul_right (Complex.expTypeNorm B f)).mul_right (Real.exp (b * ‖w‖))
    have htsum_bd : ‖∑' m : ℕ, abInfOrderOpTerm M hbar ξ r φ t g h f m w‖ ≤
        (∑' m : ℕ, a m) * Complex.expTypeNorm B f * Real.exp (b * ‖w‖) := by
      calc ‖∑' m : ℕ, abInfOrderOpTerm M hbar ξ r φ t g h f m w‖
          ≤ ∑' m : ℕ, ‖abInfOrderOpTerm M hbar ξ r φ t g h f m w‖ :=
            norm_tsum_le_tsum_norm hsumm_w
        _ ≤ ∑' m : ℕ, a m * Complex.expTypeNorm B f * Real.exp (b * ‖w‖) :=
            hsumm_w.tsum_le_tsum (fun m ↦ hterm_bd m w) hmaj_w
        _ = (∑' m : ℕ, a m) * Complex.expTypeNorm B f * Real.exp (b * ‖w‖) := by
            rw [tsum_mul_right, tsum_mul_right]
    rw [abInfOrderOp_def]
    change ‖Complex.I * ((M / (2 * Real.pi * hbar * t) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (r : ℂ) ^ 2) *
        ∑' m : ℕ, abInfOrderOpTerm M hbar ξ r φ t g h f m w‖ * Real.exp (-b * ‖w‖) ≤
      C * Complex.expTypeNorm B f
    rw [norm_mul, hnorm_pref]
    calc prefNorm * ‖∑' m : ℕ, abInfOrderOpTerm M hbar ξ r φ t g h f m w‖ * Real.exp (-b * ‖w‖)
        ≤ prefNorm * ((∑' m : ℕ, a m) * Complex.expTypeNorm B f * Real.exp (b * ‖w‖)) *
            Real.exp (-b * ‖w‖) := by gcongr
      _ = prefNorm * (∑' m : ℕ, a m) * Complex.expTypeNorm B f *
            (Real.exp (b * ‖w‖) * Real.exp (-b * ‖w‖)) := by ring
      _ = prefNorm * (∑' m : ℕ, a m) * Complex.expTypeNorm B f := by
          rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ C * Complex.expTypeNorm B f := by
          gcongr
          · exact Complex.expTypeNorm_nonneg B f
          · dsimp [C]; linarith
  refine ⟨(Complex.hasExpTypeBound_def _ _).mpr ⟨hU_diff, ⟨C * Complex.expTypeNorm B f, ?_⟩⟩,
    Complex.expTypeNorm_le_of_forall hpt_bound⟩
  rintro _ ⟨w, rfl⟩; exact hpt_bound w

private lemma summable_abInfOrderOpTerm {M hbar r t : ℝ} (hM : 0 < M) (hhbar : 0 < hbar)
    (hr : 0 ≤ r) (ht : 0 < t) (ξ φ : ℝ) {g h f : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hh : Differentiable ℂ h) (hf : Complex.IsExponentialType1 f) (w : ℂ) :
    Summable fun m : ℕ ↦ abInfOrderOpTerm M hbar ξ r φ t g h f m w := by
  obtain ⟨B, hB, hfB⟩ := (Complex.isExponentialType1_iff_exists_hasExpTypeBound f).mp hf
  obtain ⟨K, hK_pos, hK⟩ := exists_norm_abMomentCoeff_le hM hhbar hr ht ξ φ
  let γ : ℝ := M / (4 * hbar * t)
  let R : ℝ := (Complex.entireTaylorMajorant g (Real.exp 1 * B) +
    Complex.entireTaylorMajorant h (Real.exp 1 * B)) / √γ
  have hmaj : Summable fun m : ℕ ↦
      (K / (2 * γ) * (R ^ m / √(m.factorial : ℝ))) *
        Complex.expTypeNorm B f * Real.exp (Real.exp 1 * B * ‖w‖) :=
    (((summable_pow_div_sqrt_factorial R).mul_left (K / (2 * γ))).mul_right
      (Complex.expTypeNorm B f)).mul_right (Real.exp (Real.exp 1 * B * ‖w‖))
  exact hmaj.of_norm_bounded fun m ↦
    norm_abInfOrderOpTerm_le hM hhbar ht hB hK_pos ξ φ hg hh hfB hK m w

private lemma abInfOrderOp_add {M hbar r t : ℝ} (hM : 0 < M) (hhbar : 0 < hbar) (hr : 0 ≤ r)
    (ht : 0 < t) (ξ φ : ℝ) {g h f₁ f₂ : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hh : Differentiable ℂ h) (hf₁ : Complex.IsExponentialType1 f₁)
    (hf₂ : Complex.IsExponentialType1 f₂) :
    abInfOrderOp M hbar ξ r φ t g h (f₁ + f₂) =
      abInfOrderOp M hbar ξ r φ t g h f₁ + abInfOrderOp M hbar ξ r φ t g h f₂ := by
  have hcont_h := Complex.isContinuousOnExpType_infOrderDiffOp hh
  ext w; simp only [abInfOrderOp_def, Pi.add_apply]
  rw [← mul_add]; congr 1
  change (∑' m : ℕ, abInfOrderOpTerm M hbar ξ r φ t g h (f₁ + f₂) m w) =
    (∑' m : ℕ, abInfOrderOpTerm M hbar ξ r φ t g h f₁ m w) +
      (∑' m : ℕ, abInfOrderOpTerm M hbar ξ r φ t g h f₂ m w)
  rw [← (summable_abInfOrderOpTerm hM hhbar hr ht ξ φ hg hh hf₁ w).tsum_add
      (summable_abInfOrderOpTerm hM hhbar hr ht ξ φ hg hh hf₂ w)]
  refine tsum_congr fun m ↦ ?_
  dsimp only [abInfOrderOpTerm]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hH_add : abDiffOpH h ℓ (f₁ + f₂) = abDiffOpH h ℓ f₁ + abDiffOpH h ℓ f₂ := by
    rw [abDiffOpH_def]; exact Complex.iterate_infOrderDiffOp_add hh ℓ hf₁ hf₂
  have hH1 : Complex.IsExponentialType1 (abDiffOpH h ℓ f₁) := by
    rw [abDiffOpH_def]; exact (hcont_h.iterate ℓ).map_isExponentialType1 hf₁
  have hH2 : Complex.IsExponentialType1 (abDiffOpH h ℓ f₂) := by
    rw [abDiffOpH_def]; exact (hcont_h.iterate ℓ).map_isExponentialType1 hf₂
  have hG_add : abDiffOpG g m ℓ (abDiffOpH h ℓ (f₁ + f₂)) =
      abDiffOpG g m ℓ (abDiffOpH h ℓ f₁) + abDiffOpG g m ℓ (abDiffOpH h ℓ f₂) := by
    rw [hH_add, abDiffOpG_def]; exact Complex.iterate_infOrderDiffOp_add hg (m - ℓ) hH1 hH2
  rw [hG_add, Pi.add_apply, mul_add]

private lemma abInfOrderOp_smul (M hbar r t ξ φ : ℝ) {g h : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hh : Differentiable ℂ h) (c : ℂ) {f : ℂ → ℂ} (hf : Complex.IsExponentialType1 f) :
    abInfOrderOp M hbar ξ r φ t g h (c • f) = c • abInfOrderOp M hbar ξ r φ t g h f := by
  have hcont_h := Complex.isContinuousOnExpType_infOrderDiffOp hh
  let pref : ℂ := Complex.I * ((M / (2 * Real.pi * hbar * t) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (r : ℂ) ^ 2)
  ext w; simp only [abInfOrderOp_def, Pi.smul_apply, smul_eq_mul]
  change pref * (∑' m : ℕ, abInfOrderOpTerm M hbar ξ r φ t g h (c • f) m w) =
    c * (pref * ∑' m : ℕ, abInfOrderOpTerm M hbar ξ r φ t g h f m w)
  rw [mul_left_comm c pref]; congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  dsimp only [abInfOrderOpTerm]
  rw [mul_left_comm c _ (∑ ℓ ∈ Finset.range (m + 1), _)]; congr 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hH_smul : abDiffOpH h ℓ (c • f) = c • abDiffOpH h ℓ f := by
    rw [abDiffOpH_def]; exact Complex.iterate_infOrderDiffOp_smul hh ℓ c hf
  have hH1 : Complex.IsExponentialType1 (abDiffOpH h ℓ f) := by
    rw [abDiffOpH_def]; exact (hcont_h.iterate ℓ).map_isExponentialType1 hf
  have hG_smul : abDiffOpG g m ℓ (abDiffOpH h ℓ (c • f)) =
      c • abDiffOpG g m ℓ (abDiffOpH h ℓ f) := by
    rw [hH_smul, abDiffOpG_def]; exact Complex.iterate_infOrderDiffOp_smul hg (m - ℓ) c hH1
  rw [hG_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- **Continuity of the Aharonov–Bohm infinite-order differential operator on $A_1$**: for all
`0 < M`, `0 < hbar`, `0 ≤ r`, `0 < t`, `ξ, φ : ℝ`, and entire functions `g, h : ℂ → ℂ`,
`abInfOrderOp M hbar ξ r φ t g h` is a continuous linear operator on $A_1$. -/
theorem isContinuousOnExpType_abInfOrderOp {M hbar r t : ℝ} (hM : 0 < M) (hhbar : 0 < hbar)
    (hr : 0 ≤ r) (ht : 0 < t) (ξ φ : ℝ) {g h : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hh : Differentiable ℂ h) :
    Complex.IsContinuousOnExpType (abInfOrderOp M hbar ξ r φ t g h) := by
  rw [Complex.isContinuousOnExpType_def]
  refine ⟨fun f₁ f₂ hf₁ hf₂ ↦ abInfOrderOp_add hM hhbar hr ht ξ φ hg hh hf₁ hf₂,
    fun c f hf ↦ abInfOrderOp_smul M hbar r t ξ φ hg hh c hf, fun B hB ↦ ?_⟩
  obtain ⟨C, hC, hbd⟩ := hasExpTypeBound_abInfOrderOp_with_const hM hhbar hr ht hB ξ φ hg hh
  exact ⟨Real.exp 1 * B, mul_pos (Real.exp_pos 1) hB, C, hC, hbd⟩

/-- **Continuous linear map realization on weighted Banach spaces**: for `0 < B`,
`abInfOrderOp M hbar ξ r φ t g h` restricts to a bounded `ℂ`-linear operator
`Complex.ExpTypeSpace B →L[ℂ] Complex.ExpTypeSpace (Real.exp 1 * B)`. -/
def abInfOrderOpCLM {M hbar r t B : ℝ} (hM : 0 < M) (hhbar : 0 < hbar) (hr : 0 ≤ r)
    (ht : 0 < t) (hB : 0 < B) (ξ φ : ℝ) {g h : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hh : Differentiable ℂ h) :
    Complex.ExpTypeSpace B →L[ℂ] Complex.ExpTypeSpace (Real.exp 1 * B) :=
  let hbd := hasExpTypeBound_abInfOrderOp_with_const hM hhbar hr ht hB ξ φ hg hh
  let C : ℝ := Classical.choose hbd
  let hC : ∀ f : ℂ → ℂ, Complex.HasExpTypeBound B f →
      Complex.HasExpTypeBound (Real.exp 1 * B) (abInfOrderOp M hbar ξ r φ t g h f) ∧
        Complex.expTypeNorm (Real.exp 1 * B) (abInfOrderOp M hbar ξ r φ t g h f) ≤
          C * Complex.expTypeNorm B f :=
    (Classical.choose_spec hbd).2
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun f ↦ ⟨abInfOrderOp M hbar ξ r φ t g h f, (hC f f.hasExpTypeBound).1⟩
      map_add' := fun f₁ f₂ ↦ Complex.ExpTypeSpace.ext fun w ↦ by
        exact congr_fun (abInfOrderOp_add hM hhbar hr ht ξ φ hg hh
          (f₁.hasExpTypeBound.isExponentialType1 hB)
          (f₂.hasExpTypeBound.isExponentialType1 hB)) w
      map_smul' := fun c f ↦ Complex.ExpTypeSpace.ext fun w ↦ by
        exact congr_fun (abInfOrderOp_smul M hbar r t ξ φ hg hh c
          (f.hasExpTypeBound.isExponentialType1 hB)) w }
    ⟨C, fun f ↦ by
      rw [Complex.ExpTypeSpace.norm_eq, Complex.ExpTypeSpace.norm_eq]
      exact (hC f f.hasExpTypeBound).2⟩

@[simp, grind =]
theorem abInfOrderOpCLM_apply {M hbar r t B : ℝ} (hM : 0 < M) (hhbar : 0 < hbar) (hr : 0 ≤ r)
    (ht : 0 < t) (hB : 0 < B) (ξ φ : ℝ) {g h : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hh : Differentiable ℂ h) (f : Complex.ExpTypeSpace B) (w : ℂ) :
    (abInfOrderOpCLM hM hhbar hr ht hB ξ φ hg hh f) w =
      abInfOrderOp M hbar ξ r φ t g h f w := by
  rw [abInfOrderOpCLM, LinearMap.mkContinuousOfExistsBound_apply]; rfl

end ContinuityOnA1

/-! ### Evolved Superoscillating Solution, Supershift Theorem, and Non-Vacuity Witness -/

section SupershiftMain

/-- The Schrödinger evolution $\Psi_n(r, \phi, t)$ of the 2D superoscillatory initial datum in
the Aharonov–Bohm field:
$$\Psi_n(r, \phi, t) := \sum_{j=0}^{n} C_j(n, a) \,
\psi_{g(1 - 2j/n), h(1 - 2j/n)}(r, \phi, t).$$ -/
def abSuperoscSol (M hbar ξ : ℝ) (g h : ℂ → ℂ) (n : ℕ) (a r φ t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1),
    Complex.superoscCoeff n j (a : ℂ) *
      abFresnelSol M hbar ξ r φ t
        (g ((1 - 2 * (j : ℝ) / (n : ℝ) : ℝ) : ℂ))
        (h ((1 - 2 * (j : ℝ) / (n : ℝ) : ℝ) : ℂ))

/-- Definitional unfolding of `abSuperoscSol`. -/
theorem abSuperoscSol_def (M hbar ξ : ℝ) (g h : ℂ → ℂ) (n : ℕ) (a r φ t : ℝ) :
    abSuperoscSol M hbar ξ g h n a r φ t =
      ∑ j ∈ Finset.range (n + 1),
        Complex.superoscCoeff n j (a : ℂ) *
          abFresnelSol M hbar ξ r φ t
            (g ((1 - 2 * (j : ℝ) / (n : ℝ) : ℝ) : ℂ))
            (h ((1 - 2 * (j : ℝ) / (n : ℝ) : ℝ) : ℂ)) := by
  rfl

@[simp, grind =]
theorem abSuperoscSol_zero (M hbar ξ : ℝ) (g h : ℂ → ℂ) (a r φ t : ℝ) :
    abSuperoscSol M hbar ξ g h 0 a r φ t = abFresnelSol M hbar ξ r φ t (g 1) (h 1) := by
  simp [abSuperoscSol_def, Complex.superoscCoeff_def]

/-- **Operator representation of the evolved superoscillating solution**:
$$\Psi_n(r, \phi, t) = \mathcal{U}(r, \phi, t; \mathcal{D}_w) F_n(w, a)\Big|_{w=0}.$$ -/
theorem abSuperoscSol_eq_abInfOrderOp {M hbar r t : ℝ} (hM : 0 < M) (hhbar : 0 < hbar)
    (hr : 0 ≤ r) (ht : 0 < t) (ξ φ a : ℝ) {g h : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hh : Differentiable ℂ h) (n : ℕ) :
    abSuperoscSol M hbar ξ g h n a r φ t =
      abInfOrderOp M hbar ξ r φ t g h (Complex.superoscFn n (a : ℂ)) 0 := by
  have hcont := isContinuousOnExpType_abInfOrderOp hM hhbar hr ht ξ φ hg hh
  have hexp (j : ℕ) : Complex.IsExponentialType1
      (fun w : ℂ ↦ Complex.exp (Complex.I * (1 - 2 * (j : ℂ) / (n : ℂ)) * w)) :=
    (Complex.hasExpTypeBound_exp_mul
      (B := max 1 ‖Complex.I * (1 - 2 * (j : ℂ) / (n : ℂ))‖)
      (le_max_right 1 _)).isExponentialType1 (zero_lt_one.trans_le (le_max_left 1 _))
  rw [Complex.superoscFn_def, isContinuousOnExpType_map_sum hcont (Finset.range (n + 1))
    (fun j ↦ Complex.superoscCoeff n j (a : ℂ))
    (fun j w ↦ Complex.exp (Complex.I * (1 - 2 * (j : ℂ) / (n : ℂ)) * w))
    (fun j _ ↦ hexp j), abSuperoscSol_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcast : (1 - 2 * (j : ℂ) / (n : ℂ)) = ((1 - 2 * (j : ℝ) / (n : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, abFresnelSol_eq_abInfOrderOp_eval_zero hM hhbar hr ht ξ φ hg hh _]

/-- **Supershift convergence theorem (general radius and angle)**: for all `0 < M`, `0 < hbar`,
`0 ≤ r`, `0 < t`, `ξ, φ, a : ℝ`, and entire functions `g, h : ℂ → ℂ`,
$$\lim_{n \to \infty} \Psi_n(r, \phi, t) = \psi_{g(a),h(a)}(r, \phi, t).$$ -/
theorem tendsto_abSuperoscSol_of_nonneg {M hbar r t : ℝ} (hM : 0 < M) (hhbar : 0 < hbar)
    (hr : 0 ≤ r) (ht : 0 < t) (ξ a φ : ℝ) {g h : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hh : Differentiable ℂ h) :
    Tendsto (fun n : ℕ ↦ abSuperoscSol M hbar ξ g h n a r φ t)
      atTop (nhds (abFresnelSol M hbar ξ r φ t (g (a : ℂ)) (h (a : ℂ)))) := by
  have htend := ((isContinuousOnExpType_abInfOrderOp hM hhbar hr ht ξ φ hg hh).tendstoInExpType
    (Complex.tendstoInExpType_superoscFn (a : ℂ))).tendsto_eval 0
  rw [← abFresnelSol_eq_abInfOrderOp_eval_zero hM hhbar hr ht ξ φ hg hh (a : ℂ)] at htend
  exact htend.congr fun n ↦ (abSuperoscSol_eq_abInfOrderOp hM hhbar hr ht ξ φ a hg hh n).symm

/-- **Supershift theorem for the Aharonov–Bohm Schrödinger evolution**: for all `0 < M`,
`0 < hbar`, `r ∈ (0, ∞)`, `φ ∈ [0, 2π]`, `t ∈ (0, ∞)`, `ξ, a : ℝ`, and entire `g, h : ℂ → ℂ`,
$$\lim_{n \to \infty} \sum_{j=0}^{n} C_j(n, a) \psi_{g(1 - 2j/n), h(1 - 2j/n)}(r, \phi, t) =
\psi_{g(a), h(a)}(r, \phi, t).$$ -/
theorem tendsto_abSuperoscSol {M hbar : ℝ} (hM : 0 < M) (hhbar : 0 < hbar)
    (r : Ioi (0 : ℝ)) (φ : Icc (0 : ℝ) (2 * Real.pi)) (t : Ioi (0 : ℝ))
    (ξ a : ℝ) {g h : ℂ → ℂ} (hg : Differentiable ℂ g) (hh : Differentiable ℂ h) :
    Tendsto (fun n : ℕ ↦ abSuperoscSol M hbar ξ g h n a r.1 φ.1 t.1)
      atTop (nhds (abFresnelSol M hbar ξ r.1 φ.1 t.1 (g (a : ℂ)) (h (a : ℂ)))) :=
  tendsto_abSuperoscSol_of_nonneg hM hhbar r.2.le t.2 ξ a φ.1 hg hh

/-- **Parameter continuity of the Fresnel solution**: for fixed `0 < M`, `0 < hbar`, `0 ≤ r`,
`0 < t`, and `ξ, φ : ℝ`, `(a, b) ↦ abFresnelSol M hbar ξ r φ t a b` is jointly continuous on
`ℂ × ℂ`. -/
theorem continuous_abFresnelSol_params {M hbar r t : ℝ} (hM : 0 < M) (hhbar : 0 < hbar)
    (hr : 0 ≤ r) (ht : 0 < t) (ξ φ : ℝ) :
    Continuous fun p : ℂ × ℂ ↦ abFresnelSol M hbar ξ r φ t p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a₀, b₀⟩
  let c : ℝ := ‖a₀‖ + ‖b₀‖ + 2
  obtain ⟨K, _, hK⟩ := exists_gaussian_bound_abSeriesKernel_rotated hM hhbar hr ht c
  let μ : Measure (ℝ × ℝ) := volume.restrict (Ioc 0 (2 * Real.pi) ×ˢ Ioi (0 : ℝ))
  let pref : ℂ := Complex.I * ((M / (2 * Real.pi * hbar * t) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((M / (2 * hbar * t) : ℝ) : ℂ) * (r : ℂ) ^ 2)
  have hsol (p : ℂ × ℂ) :
      abFresnelSol M hbar ξ r φ t p.1 p.2 =
        pref * ∫ q, fresnelIntegrand M hbar ξ r φ t p.1 p.2 q.1 q.2 ∂μ := by
    have hint_prod := integrableOn_fresnelIntegrand_prod hM hhbar hr ht ξ φ p.1 p.2
    rw [IntegrableOn, Measure.volume_eq_prod] at hint_prod
    dsimp only [μ, pref]
    rw [abFresnelSol_def, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      Measure.volume_eq_prod, setIntegral_prod _ hint_prod]
  simp_rw [hsol]
  refine continuousAt_const.mul (tendsto_integral_filter_of_dominated_convergence
    (bound := fun q : ℝ × ℝ ↦ K * Real.exp (-(M / (4 * hbar * t)) * q.2 ^ 2))
    (Eventually.of_forall fun p ↦
      (integrableOn_fresnelIntegrand_prod hM hhbar hr ht ξ φ p.1 p.2).aestronglyMeasurable)
    ?_ (integrableOn_gaussian_prod (by positivity : 0 < M / (4 * hbar * t)) K) ?_)
  · filter_upwards [Metric.ball_mem_nhds (a₀, b₀) zero_lt_one] with p hp
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with ⟨θ, u⟩ ⟨_, hu⟩
    have hdist : ‖p - (a₀, b₀)‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hp
    have hp1 : ‖p.1‖ ≤ ‖a₀‖ + 1 := by
      have h1 : ‖p.1 - a₀‖ < 1 := (norm_fst_le (p - (a₀, b₀))).trans_lt hdist
      calc ‖p.1‖ = ‖(p.1 - a₀) + a₀‖ := by ring_nf
        _ ≤ ‖p.1 - a₀‖ + ‖a₀‖ := norm_add_le _ _
        _ ≤ ‖a₀‖ + 1 := by linarith
    have hp2 : ‖p.2‖ ≤ ‖b₀‖ + 1 := by
      have h2 : ‖p.2 - b₀‖ < 1 := (norm_snd_le (p - (a₀, b₀))).trans_lt hdist
      calc ‖p.2‖ = ‖(p.2 - b₀) + b₀‖ := by ring_nf
        _ ≤ ‖p.2 - b₀‖ + ‖b₀‖ := norm_add_le _ _
        _ ≤ ‖b₀‖ + 1 := by linarith
    have hnorm_lin : ‖p.1 * (Real.cos θ : ℂ) + p.2 * (Real.sin θ : ℂ)‖ ≤ c := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      have hcos := Real.abs_cos_le_one θ
      have hsin := Real.abs_sin_le_one θ
      nlinarith [norm_nonneg p.1, norm_nonneg p.2]
    let z : ℂ := (u : ℂ) * Complex.exp (Complex.I * (Real.pi / 4))
    have hz_norm : ‖z‖ = u := by
      dsimp only [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le,
        norm_exp_I_pi_div_four_self, mul_one]
    have hlin_exp : ‖Complex.exp (Complex.I * z *
        (p.1 * (Real.cos θ : ℂ) + p.2 * (Real.sin θ : ℂ)))‖ ≤ Real.exp (c * u) := by
      rw [Complex.norm_exp, Real.exp_le_exp]
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, hz_norm, mul_comm u]
      exact mul_le_mul_of_nonneg_right hnorm_lin hu.le
    rw [fresnelIntegrand_def, norm_mul, norm_mul, norm_mul, norm_exp_neg_ofReal_mul_sq,
      Complex.norm_real, Real.norm_of_nonneg hu.le]
    calc ‖abSeriesKernel M hbar ξ r φ θ t z‖ * Real.exp (-(M / (2 * hbar * t)) * u ^ 2) *
            ‖Complex.exp (Complex.I * z * (p.1 * (Real.cos θ : ℂ) + p.2 * (Real.sin θ : ℂ)))‖ * u
        ≤ ‖abSeriesKernel M hbar ξ r φ θ t z‖ * Real.exp (-(M / (2 * hbar * t)) * u ^ 2) *
            Real.exp (c * u) * u := by gcongr; exact hu.le
      _ = ‖abSeriesKernel M hbar ξ r φ θ t z‖ *
            Real.exp (-(M / (2 * hbar * t)) * u ^ 2 + c * u) * u := by
          rw [Real.exp_add]; ring
      _ ≤ K * Real.exp (-(M / (4 * hbar * t)) * u ^ 2) := hK ξ φ θ u hu.le
  · refine Eventually.of_forall fun q ↦ Continuous.continuousAt ?_
    simp_rw [fresnelIntegrand_def]; fun_prop

/-- **Evolved Aharonov–Bohm solutions admit a supershift**: for all `0 < M`, `0 < hbar`, `ξ : ℝ`,
entire `g, h : ℂ → ℂ`, and any superoscillating parameter `a : ℝ` with `1 < |a|`, the parameter
family `s ↦ abFresnelSol M hbar ξ r φ t (g s) (h s)` over
`(r, φ, t) ∈ (0, ∞) × [0, 2π] × (0, ∞)` satisfies `AdmitsSupershift Set.univ`. -/
theorem admitsSupershift_abFresnelSol {M hbar : ℝ} (hM : 0 < M) (hhbar : 0 < hbar) (ξ : ℝ)
    {g h : ℂ → ℂ} (hg : Differentiable ℂ g) (hh : Differentiable ℂ h) {a : ℝ} (ha : 1 < |a|) :
    AdmitsSupershift Set.univ
      (fun (s : ℝ)
        (p : Set.Ioi (0 : ℝ) × Set.Icc (0 : ℝ) (2 * Real.pi) × Set.Ioi (0 : ℝ)) ↦
        abFresnelSol M hbar ξ p.1.1 p.2.1.1 p.2.2.1 (g (s : ℂ)) (h (s : ℂ)))
      (fun n j ↦ Complex.superoscCoeff n j (a : ℂ))
      (fun n j ↦ 1 - 2 * (j : ℝ) / (n : ℝ)) := by
  refine admitsSupershift_of_isContinuousOnExpType (Set.subset_univ _) (Set.mem_univ a) ha
    (fun p ↦ ?_)
    (fun p ↦ isContinuousOnExpType_abInfOrderOp hM hhbar p.1.2.le p.2.2.2 ξ p.2.1.1 hg hh)
    (fun s p ↦ (abFresnelSol_eq_abInfOrderOp_eval_zero hM hhbar p.1.2.le p.2.2.2 ξ p.2.1.1
      hg hh (s : ℂ)).symm)
  exact ((continuous_abFresnelSol_params hM hhbar p.1.2.le p.2.2.2 ξ p.2.1.1).comp
    ((hg.continuous.comp Complex.continuous_ofReal).prodMk
      (hh.continuous.comp Complex.continuous_ofReal))).continuousOn

/-- **Intended-domain joint non-vacuity witness**: exhibits a genuine non-degenerate
Aharonov–Bohm configuration (`M = 1`, `ℏ = 1`, non-integer solenoid flux `ξ = 1 / 2 ∉ ℤ`,
`r = 1 ∈ (0, ∞)`, `φ = 0 ∈ [0, 2π]`, `t = 1 ∈ (0, ∞)`, superoscillating parameter `a = 2`,
and non-constant entire frequency maps `g = id`, `h = id`) jointly satisfying initial
superoscillation, operator continuity on $A_1$, the differential-operator representation,
`AdmitsSupershift`, and supershift convergence, together with the nonzero resonant zero-flux
closed-form witness `i exp(i / 2) ≠ 0` at `ξ = 0`, `g z = z / 2`, `h z = 0`. -/
theorem exists_nonvacuous_aharonovBohm_supershift :
    ∃ (M hbar ξ r φ t a : ℝ) (g h : ℂ → ℂ),
      0 < M ∧ 0 < hbar ∧ r ∈ Ioi (0 : ℝ) ∧ φ ∈ Icc (0 : ℝ) (2 * Real.pi) ∧
      t ∈ Ioi (0 : ℝ) ∧ 1 < |a| ∧ (∀ k : ℤ, (k : ℝ) ≠ ξ) ∧
      Differentiable ℂ g ∧ Differentiable ℂ h ∧ g 0 ≠ g 1 ∧ h 0 ≠ h 1 ∧
      IsSuperoscillatingSeq (fun n a j ↦ Complex.superoscCoeff n j (a : ℂ))
        (fun n j ↦ 1 - 2 * (j : ℝ) / (n : ℝ)) a ∧
      Complex.IsContinuousOnExpType (abInfOrderOp M hbar ξ r φ t g h) ∧
      abFresnelSol M hbar ξ r φ t (g (a : ℂ)) (h (a : ℂ)) =
        abInfOrderOp M hbar ξ r φ t g h (fun w ↦ Complex.exp (Complex.I * (a : ℂ) * w)) 0 ∧
      AdmitsSupershift Set.univ
        (fun (s : ℝ)
          (p : Set.Ioi (0 : ℝ) × Set.Icc (0 : ℝ) (2 * Real.pi) × Set.Ioi (0 : ℝ)) ↦
          abFresnelSol M hbar ξ p.1.1 p.2.1.1 p.2.2.1 (g (s : ℂ)) (h (s : ℂ)))
        (fun n j ↦ Complex.superoscCoeff n j (a : ℂ))
        (fun n j ↦ 1 - 2 * (j : ℝ) / (n : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ abSuperoscSol M hbar ξ g h n a r φ t)
        atTop (nhds (abFresnelSol M hbar ξ r φ t (g (a : ℂ)) (h (a : ℂ)))) ∧
      (abFresnelSol 1 1 0 1 0 1 ((fun z : ℂ ↦ z / 2) (2 : ℂ)) ((fun _ : ℂ ↦ (0 : ℂ)) (2 : ℂ)) =
          Complex.I * Complex.exp (Complex.I / 2) ∧
        abFresnelSol 1 1 0 1 0 1 ((fun z : ℂ ↦ z / 2) (2 : ℂ)) ((fun _ : ℂ ↦ (0 : ℂ)) (2 : ℂ)) ≠ 0 ∧
        Tendsto
          (fun n : ℕ ↦ abSuperoscSol 1 1 0 (fun z ↦ z / 2) (fun _ ↦ 0) n 2 1 0 1)
          atTop (nhds (Complex.I * Complex.exp (Complex.I / 2)))) := by
  refine ⟨1, 1, 1 / 2, 1, 0, 1, 2, id, id,
    zero_lt_one, zero_lt_one, zero_lt_one, ⟨le_rfl, by positivity⟩, zero_lt_one,
    by norm_num, fun k hk ↦ ?_, differentiable_id, differentiable_id,
    zero_ne_one, zero_ne_one,
    isSuperoscillatingSeq_superoscCoeff (by norm_num : 1 < |(2 : ℝ)|),
    isContinuousOnExpType_abInfOrderOp zero_lt_one zero_lt_one zero_le_one zero_lt_one (1 / 2) 0
      differentiable_id differentiable_id,
    abFresnelSol_eq_abInfOrderOp_eval_zero zero_lt_one zero_lt_one zero_le_one zero_lt_one (1 / 2) 0
      differentiable_id differentiable_id (2 : ℂ),
    admitsSupershift_abFresnelSol zero_lt_one zero_lt_one (1 / 2)
      differentiable_id differentiable_id (by norm_num : 1 < |(2 : ℝ)|),
    tendsto_abSuperoscSol zero_lt_one zero_lt_one ⟨1, zero_lt_one⟩ ⟨0, le_rfl, by positivity⟩
      ⟨1, zero_lt_one⟩ (1 / 2) 2 differentiable_id differentiable_id,
    ?_⟩
  · have h2k : (2 * k : ℤ) = 1 := by exact_mod_cast (by linarith : 2 * (k : ℝ) = 1)
    omega
  · have hres := abFresnelSol_zero_flux_resonant zero_lt_one zero_lt_one zero_lt_one 1 0
    have hval : abFresnelSol 1 1 0 1 0 1 ((fun z : ℂ ↦ z / 2) (2 : ℂ))
        ((fun _ : ℂ ↦ (0 : ℂ)) (2 : ℂ)) = Complex.I * Complex.exp (Complex.I / 2) := by
      simpa [div_eq_mul_inv] using hres
    refine ⟨hval, ?_, ?_⟩
    · rw [hval]
      exact mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
    · rw [← hval]
      exact tendsto_abSuperoscSol zero_lt_one zero_lt_one ⟨1, zero_lt_one⟩
        ⟨0, le_rfl, by positivity⟩ ⟨1, zero_lt_one⟩ 0 2
        (differentiable_id.div_const 2) (differentiable_const 0)

end SupershiftMain

end Papers.arxiv_2404_17828

end
