module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. C. García-Naranjo, R. Ortega, A. J.
   Ureña, "Invariant measures as obstructions to attractors in dynamical systems and their role
   in nonholonomic mechanics", arXiv:2404.14156, https://arxiv.org/abs/2404.14156, DOI:
   https://doi.org/10.1134/s156035472456003x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2404_14156.AttractorObstruction
public import Papers.arxiv_2404_14156.LiouvilleDivergence
public import Papers.arxiv_2404_14156.SinkSegmentAttraction
public import Papers.arxiv_2404_14156.SuslovSystem
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Existence of Invariant Measures for the Generalized Suslov System

This module formalizes Section 3.4 of García-Naranjo, Ortega, and
Ureña (`arXiv:2404.14156`), establishing the sharp dichotomy between smooth strictly positive
invariant densities (`\ref{prop:kozlov}`) and invariant measures of class $\mathcal{A}$
(`\ref{th:main-example}`) for the reduced carrier-rotor Suslov system `\eqref{eq:motionB}`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2404_14156.vecFieldDiv_suslovField` and
  `Papers.arxiv_2404_14156.vecFieldDiv_suslovField_eq_zero_iff`: explicit Euclidean divergence of
  the reduced Suslov vector field and its vanishing criterion $a_1 = a_2 = 0$.
* `Papers.arxiv_2404_14156.proposition_kozlov`: Proposition `\ref{prop:kozlov}` — an invariant
  measure $f(\Omega)\,d\Omega_1 d\Omega_2 d\Omega_3$ with strictly positive $C^1$ density $f$
  exists if and only if $a_1 = a_2 = 0$.
* `Papers.arxiv_2404_14156.remark_euler_limit`: Remark `\ref{rmk:Euler}` — when $a_1 = a_2 = 0$,
  $\mathbb{K}_a = \mathbb{B}_a = \tilde{\mathbb{I}}$ and the system reduces to the Euler
  equations for a free rigid body.
* `Papers.arxiv_2404_14156.suslovInvariantDensity`,
  `Papers.arxiv_2404_14156.inClassA_suslovInvariantMeasure`, and
  `Papers.arxiv_2404_14156.vecFieldDiv_smul_suslovInvariantDensity`: explicit $C^1$
  invariant density `\eqref{eq:den}` of class $\mathcal{A}$ when $a_2 = 0$.
* `Papers.arxiv_2404_14156.theorem_main_example`: Theorem `\ref{th:main-example}` — the reduced
  Suslov system admits an invariant measure of class $\mathcal{A}$ on $\mathbb{R}^3$ if and only
  if $a_2 = 0$.
* `Papers.arxiv_2404_14156.suslovInvariantPlanePlus`,
  `Papers.arxiv_2404_14156.suslovInvariantPlaneMinus`, and
  `Papers.arxiv_2404_14156.suslovInvariantPlanes_inter_ellipsoid_equilibria`: flow-invariance
  of the planes $\pi_\pm$ when $a_2 = 0$ and identification of their equilibria on
  $\mathcal{E}_\eta$ with $\pm v_2$ (Observation 1).
* `Papers.arxiv_2404_14156.suslovFirstIntegral` and
  `Papers.arxiv_2404_14156.suslovFirstIntegral_suslovFlow`: conservation of the first integral
  $F(\Omega) = (\Omega_1 - \xi_+ \Omega_3)|\Omega_1 - \xi_- \Omega_3|^\gamma$ when $a_2 = 0$
  (Observation 2).

## Source correspondence

* Divergence formula (line 781): `vecFieldDiv_suslovField`, `vecFieldDiv_suslovField_eq_zero_iff`.
* Proposition `\ref{prop:kozlov}` (lines 786–790): `proposition_kozlov`.
* Remark `\ref{rmk:Euler}` (lines 796–802): `remark_euler_limit`.
* Theorem `\ref{th:main-example}` and `\eqref{eq:den}` (lines 810–846): `suslovDiscriminantR`,
  `suslovXiPlus`, `suslovXiMinus`, `suslovGamma`, `suslovInvariantExponent`,
  `suslovInvariantDensity`, `contDiff_suslovInvariantDensity`, `inClassA_suslovInvariantMeasure`,
  `vecFieldDiv_smul_suslovInvariantDensity`, `theorem_main_example`.
* Observations 1 & 2 (lines 849–860): `suslovInvariantPlanePlus`, `suslovInvariantPlaneMinus`,
  `suslovInvariantPlanes_inter_ellipsoid_equilibria`, `suslovFirstIntegral`,
  `suslovFirstIntegral_suslovFlow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_14156

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

section FlowProperties

private theorem contDiff_suslovFlow_two (p : CarrierRotorBody) :
    ContDiff ℝ 2 (fun q : (Fin 3 → ℝ) × ℝ ↦ suslovFlow p q.2 q.1) :=
  (contDiff_suslovFlow p).of_le (WithTop.coe_le_coe.mpr le_top)

private theorem continuous_suslovFlow (p : CarrierRotorBody) (t : ℝ) :
    Continuous (suslovFlow p t) :=
  (contDiff_suslovFlow p).continuous.comp (continuous_id.prodMk continuous_const)

private theorem completeFlow_suslovFlow (p : CarrierRotorBody) :
    CompleteFlow (Fin 3 → ℝ) (suslovFlow p) where
  map_zero := suslovFlow_zero p
  map_add t s Ω := by
    rw [add_comm t s]
    exact suslovFlow_add p s t Ω
  continuous_apply := continuous_suslovFlow p

end FlowProperties

section KozlovAndEuler

private theorem fderiv_suslovField_coord {p : CarrierRotorBody} (i : Fin 3) (Ω : Fin 3 → ℝ)
    {d : ℝ} (hd : HasDerivAt (fun s : ℝ ↦ suslovField p (Ω + s • Pi.single i 1) i) d 0) :
    fderiv ℝ (fun y ↦ suslovField p y i) Ω (Pi.single i 1) = d := by
  have hdiff_i : Differentiable ℝ (fun y : Fin 3 → ℝ ↦ suslovField p y i) :=
    (differentiable_pi.mp ((contDiff_suslovField p).differentiable (by decide))) i
  have hline : HasDerivAt (fun s : ℝ ↦ Ω + s • Pi.single i (1 : ℝ)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add Ω
  have h0_pt : Ω + (0 : ℝ) • Pi.single i (1 : ℝ) = Ω := by simp
  have hcomp := (h0_pt ▸ (hdiff_i Ω).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hline
  simp only [zero_smul, add_zero] at hcomp
  exact hcomp.unique hd

/-- Explicit Euclidean divergence of the reduced Suslov vector field (line 781). -/
theorem vecFieldDiv_suslovField (p : CarrierRotorBody) (Ω : Fin 3 → ℝ) :
    vecFieldDiv (suslovField p) Ω =
      (p.«λ₃» * p.K₃ / p.matrixKa.det) *
        (-p.a₂ * p.«λ₁» * Ω 0 + p.a₁ * p.«λ₂» * Ω 1 +
          p.a₁ * p.a₂ * (p.«λ₁» - p.«λ₂») * Ω 2) := by
  let D : ℝ := p.«λ₁» * p.«λ₂» + p.K₃ * (p.a₁ ^ 2 * p.«λ₂» + p.a₂ ^ 2 * p.«λ₁»)
  have hD_pos : 0 < D := by
    dsimp [D]
    have h1 : 0 < p.«λ₁» * p.«λ₂» := mul_pos p.«λ₁_pos» p.«λ₂_pos»
    have h2 : 0 ≤ p.K₃ * (p.a₁ ^ 2 * p.«λ₂» + p.a₂ ^ 2 * p.«λ₁») :=
      mul_nonneg p.hK₃.le (add_nonneg (mul_nonneg (sq_nonneg _) p.«λ₂_pos».le)
        (mul_nonneg (sq_nonneg _) p.«λ₁_pos».le))
    linarith
  have hd0 : fderiv ℝ (fun y ↦ suslovField p y 0) Ω (Pi.single 0 1) =
      ((p.«λ₂» + p.a₂ ^ 2 * p.K₃) * (p.a₁ * p.K₃ * Ω 1) -
        (p.a₁ * p.a₂ * p.K₃) *
          ((p.«λ₃» - p.«λ₁») * Ω 2 - p.a₁ * p.K₃ * (2 * Ω 0) - p.a₂ * p.K₃ * Ω 1)) / D := by
    refine fderiv_suslovField_coord 0 Ω ?_
    have hfun : (fun s : ℝ ↦ suslovField p (Ω + s • Pi.single (0 : Fin 3) 1) 0) =
        fun s : ℝ ↦
          ((p.«λ₂» + p.a₂ ^ 2 * p.K₃) *
              ((p.«λ₂» - p.«λ₃») * Ω 1 * Ω 2 + p.a₁ * p.K₃ * (Ω 0 + s) * Ω 1 +
                p.a₂ * p.K₃ * Ω 1 ^ 2) -
            (p.a₁ * p.a₂ * p.K₃) *
              ((p.«λ₃» - p.«λ₁») * (Ω 0 + s) * Ω 2 - p.a₁ * p.K₃ * (Ω 0 + s) ^ 2 -
                p.a₂ * p.K₃ * (Ω 0 + s) * Ω 1)) / D := by
      ext s
      simp [suslovField_apply_zero, D]
    rw [hfun]
    have h0 : HasDerivAt (fun s : ℝ ↦ Ω 0 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (Ω 0)
    have h0_sq : HasDerivAt (fun s : ℝ ↦ (Ω 0 + s) ^ 2) (2 * Ω 0) 0 := by
      simp only [sq]
      exact (h0.mul h0).congr_deriv (by ring)
    have hnum1 : HasDerivAt
        (fun s : ℝ ↦ (p.«λ₂» + p.a₂ ^ 2 * p.K₃) *
          ((p.«λ₂» - p.«λ₃») * Ω 1 * Ω 2 + p.a₁ * p.K₃ * (Ω 0 + s) * Ω 1 +
            p.a₂ * p.K₃ * Ω 1 ^ 2))
        ((p.«λ₂» + p.a₂ ^ 2 * p.K₃) * (p.a₁ * p.K₃ * Ω 1)) 0 := by
      have ha : HasDerivAt (fun s : ℝ ↦ p.a₁ * p.K₃ * (Ω 0 + s) * Ω 1)
          (p.a₁ * p.K₃ * 1 * Ω 1) 0 :=
        ((h0.const_mul (p.a₁ * p.K₃)).mul_const (Ω 1))
      have hb := (ha.const_add ((p.«λ₂» - p.«λ₃») * Ω 1 * Ω 2)).add_const (p.a₂ * p.K₃ * Ω 1 ^ 2)
      refine (hb.const_mul (p.«λ₂» + p.a₂ ^ 2 * p.K₃)).congr_deriv ?_
      ring
    have hnum2 : HasDerivAt
        (fun s : ℝ ↦ (p.a₁ * p.a₂ * p.K₃) *
          ((p.«λ₃» - p.«λ₁») * (Ω 0 + s) * Ω 2 - p.a₁ * p.K₃ * (Ω 0 + s) ^ 2 -
            p.a₂ * p.K₃ * (Ω 0 + s) * Ω 1))
        ((p.a₁ * p.a₂ * p.K₃) *
          ((p.«λ₃» - p.«λ₁») * Ω 2 - p.a₁ * p.K₃ * (2 * Ω 0) - p.a₂ * p.K₃ * Ω 1)) 0 := by
      have ha : HasDerivAt (fun s : ℝ ↦ (p.«λ₃» - p.«λ₁») * (Ω 0 + s) * Ω 2)
          ((p.«λ₃» - p.«λ₁») * 1 * Ω 2) 0 :=
        ((h0.const_mul (p.«λ₃» - p.«λ₁»)).mul_const (Ω 2))
      have hb : HasDerivAt (fun s : ℝ ↦ p.a₁ * p.K₃ * (Ω 0 + s) ^ 2)
          (p.a₁ * p.K₃ * (2 * Ω 0)) 0 := h0_sq.const_mul (p.a₁ * p.K₃)
      have hc : HasDerivAt (fun s : ℝ ↦ p.a₂ * p.K₃ * (Ω 0 + s) * Ω 1)
          (p.a₂ * p.K₃ * 1 * Ω 1) 0 :=
        ((h0.const_mul (p.a₂ * p.K₃)).mul_const (Ω 1))
      refine (((ha.sub hb).sub hc).const_mul (p.a₁ * p.a₂ * p.K₃)).congr_deriv ?_
      ring
    exact (hnum1.sub hnum2).div_const D
  have hd1 : fderiv ℝ (fun y ↦ suslovField p y 1) Ω (Pi.single 1 1) =
      (-(p.a₁ * p.a₂ * p.K₃) *
          ((p.«λ₂» - p.«λ₃») * Ω 2 + p.a₁ * p.K₃ * Ω 0 + p.a₂ * p.K₃ * (2 * Ω 1)) +
        (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (-p.a₂ * p.K₃ * Ω 0)) / D := by
    refine fderiv_suslovField_coord 1 Ω ?_
    have hfun : (fun s : ℝ ↦ suslovField p (Ω + s • Pi.single (1 : Fin 3) 1) 1) =
        fun s : ℝ ↦
          (-(p.a₁ * p.a₂ * p.K₃) *
              ((p.«λ₂» - p.«λ₃») * (Ω 1 + s) * Ω 2 + p.a₁ * p.K₃ * Ω 0 * (Ω 1 + s) +
                p.a₂ * p.K₃ * (Ω 1 + s) ^ 2) +
            (p.«λ₁» + p.a₁ ^ 2 * p.K₃) *
              ((p.«λ₃» - p.«λ₁») * Ω 0 * Ω 2 - p.a₁ * p.K₃ * Ω 0 ^ 2 -
                p.a₂ * p.K₃ * Ω 0 * (Ω 1 + s))) / D := by
      ext s
      simp [suslovField_apply_one, D]
    rw [hfun]
    have h1 : HasDerivAt (fun s : ℝ ↦ Ω 1 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (Ω 1)
    have h1_sq : HasDerivAt (fun s : ℝ ↦ (Ω 1 + s) ^ 2) (2 * Ω 1) 0 := by
      simp only [sq]
      exact (h1.mul h1).congr_deriv (by ring)
    have hnum1 : HasDerivAt
        (fun s : ℝ ↦ -(p.a₁ * p.a₂ * p.K₃) *
          ((p.«λ₂» - p.«λ₃») * (Ω 1 + s) * Ω 2 + p.a₁ * p.K₃ * Ω 0 * (Ω 1 + s) +
            p.a₂ * p.K₃ * (Ω 1 + s) ^ 2))
        (-(p.a₁ * p.a₂ * p.K₃) *
          ((p.«λ₂» - p.«λ₃») * Ω 2 + p.a₁ * p.K₃ * Ω 0 + p.a₂ * p.K₃ * (2 * Ω 1))) 0 := by
      have ha : HasDerivAt (fun s : ℝ ↦ (p.«λ₂» - p.«λ₃») * (Ω 1 + s) * Ω 2)
          ((p.«λ₂» - p.«λ₃») * 1 * Ω 2) 0 :=
        ((h1.const_mul (p.«λ₂» - p.«λ₃»)).mul_const (Ω 2))
      have hb : HasDerivAt (fun s : ℝ ↦ p.a₁ * p.K₃ * Ω 0 * (Ω 1 + s))
          (p.a₁ * p.K₃ * Ω 0 * 1) 0 := h1.const_mul (p.a₁ * p.K₃ * Ω 0)
      have hc : HasDerivAt (fun s : ℝ ↦ p.a₂ * p.K₃ * (Ω 1 + s) ^ 2)
          (p.a₂ * p.K₃ * (2 * Ω 1)) 0 := h1_sq.const_mul (p.a₂ * p.K₃)
      refine (((ha.add hb).add hc).const_mul (-(p.a₁ * p.a₂ * p.K₃))).congr_deriv ?_
      ring
    have hnum2 : HasDerivAt
        (fun s : ℝ ↦ (p.«λ₁» + p.a₁ ^ 2 * p.K₃) *
          ((p.«λ₃» - p.«λ₁») * Ω 0 * Ω 2 - p.a₁ * p.K₃ * Ω 0 ^ 2 -
            p.a₂ * p.K₃ * Ω 0 * (Ω 1 + s)))
        ((p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (-p.a₂ * p.K₃ * Ω 0)) 0 := by
      have ha : HasDerivAt (fun s : ℝ ↦ p.a₂ * p.K₃ * Ω 0 * (Ω 1 + s))
          (p.a₂ * p.K₃ * Ω 0 * 1) 0 := h1.const_mul (p.a₂ * p.K₃ * Ω 0)
      have hb := ha.const_sub ((p.«λ₃» - p.«λ₁») * Ω 0 * Ω 2 - p.a₁ * p.K₃ * Ω 0 ^ 2)
      refine (hb.const_mul (p.«λ₁» + p.a₁ ^ 2 * p.K₃)).congr_deriv ?_
      ring
    exact (hnum1.add hnum2).div_const D
  have hd2 : fderiv ℝ (fun y ↦ suslovField p y 2) Ω (Pi.single 2 1) = 0 := by
    refine fderiv_suslovField_coord 2 Ω ?_
    have hfun : (fun s : ℝ ↦ suslovField p (Ω + s • Pi.single (2 : Fin 3) 1) 2) =
        fun _ : ℝ ↦ ((p.«λ₁» - p.«λ₂») * Ω 0 * Ω 1) / p.«λ₃» := by
      ext s
      simp [suslovField_apply_two]
    rw [hfun]
    exact hasDerivAt_const 0 _
  rw [vecFieldDiv_def, Fin.sum_univ_three, hd0, hd1, hd2, p.det_matrixKa]
  change _ = (p.«λ₃» * p.K₃ / (p.«λ₃» * D)) * _
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have h3_ne : p.«λ₃» ≠ 0 := p.«λ₃_pos».ne'
  field_simp [hD_ne, h3_ne]
  ring

/-- Vanishing characterization of the divergence of `suslovField` (line 783):
$\mathrm{div}(X)(\Omega) = 0$ for all $\Omega \in \mathbb{R}^3$ if and only if $a_1 = a_2 = 0$. -/
theorem vecFieldDiv_suslovField_eq_zero_iff (p : CarrierRotorBody) :
    (∀ Ω : Fin 3 → ℝ, vecFieldDiv (suslovField p) Ω = 0) ↔ p.a₁ = 0 ∧ p.a₂ = 0 := by
  constructor
  · intro hdiv
    have hfac_ne : p.«λ₃» * p.K₃ / p.matrixKa.det ≠ 0 :=
      div_ne_zero (mul_ne_zero p.«λ₃_pos».ne' p.hK₃.ne') p.det_matrixKa_pos.ne'
    have h0 := hdiv ![1, 0, 0]
    rw [vecFieldDiv_suslovField] at h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, mul_one, mul_zero, add_zero] at h0
    have ha2_prod : -p.a₂ * p.«λ₁» = 0 := (mul_eq_zero.mp h0).resolve_left hfac_ne
    have ha2 : p.a₂ = 0 := by
      have h' : p.a₂ * p.«λ₁» = 0 := by linarith
      exact (mul_eq_zero.mp h').resolve_right p.«λ₁_pos».ne'
    have h1 := hdiv ![0, 1, 0]
    rw [vecFieldDiv_suslovField] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, mul_zero, zero_add, mul_one, add_zero] at h1
    have ha1_prod : p.a₁ * p.«λ₂» = 0 := (mul_eq_zero.mp h1).resolve_left hfac_ne
    have ha1 : p.a₁ = 0 := (mul_eq_zero.mp ha1_prod).resolve_right p.«λ₂_pos».ne'
    exact ⟨ha1, ha2⟩
  · rintro ⟨ha1, ha2⟩ Ω
    rw [vecFieldDiv_suslovField, ha1, ha2]
    ring

/-- **Proposition `\ref{prop:kozlov}`** (lines 786–790): the reduced equations of motion
`\eqref{eq:motionB}` possess an invariant volume form $f(\Omega)\,d\Omega_1 d\Omega_2 d\Omega_3$
with a strictly positive $C^1$ density $f : \mathbb{R}^3 \to \mathbb{R}$ if and only if
$a_1 = a_2 = 0$. -/
theorem proposition_kozlov (p : CarrierRotorBody) :
    (∃ f : (Fin 3 → ℝ) → ℝ,
      ContDiff ℝ 1 f ∧ (∀ Ω, 0 < f Ω) ∧
        IsFlowInvariantMeasure (suslovFlow p) (densityMeasure MeasureTheory.volume f)) ↔
      p.a₁ = 0 ∧ p.a₂ = 0 := by
  constructor
  · rintro ⟨f, hf_cd, hf_pos, hinv⟩
    have hflow := completeFlow_suslovFlow p
    have hpde : ∀ Ω : Fin 3 → ℝ,
        fderiv ℝ f Ω (suslovField p Ω) + f Ω * vecFieldDiv (suslovField p) Ω = 0 := by
      intro Ω
      have hdiv := liouville_div_eq_zero_of_measurePreserving
        (fun t x ↦ hasDerivAt_suslovFlow p x t) (contDiff_suslovFlow_two p)
        (suslovFlow_zero p) hflow.map_add hf_cd (fun x ↦ (hf_pos x).le)
        (fun t ↦ by simpa only [densityMeasure_def] using hinv t) Ω
      rw [vecFieldDiv_smul ((hf_cd.differentiable one_ne_zero) Ω)
        (((contDiff_suslovField p).differentiable (by decide)) Ω)] at hdiv
      exact hdiv
    rw [← vecFieldDiv_suslovField_eq_zero_iff]
    intro Ω
    have hdiv_smul : ∀ c : ℝ,
        vecFieldDiv (suslovField p) (c • Ω) = c * vecFieldDiv (suslovField p) Ω := by
      intro c
      simp only [vecFieldDiv_suslovField, Pi.smul_apply, smul_eq_mul]
      ring
    have hzero_ne : ∀ c : ℝ, c ≠ 0 →
        c * fderiv ℝ f (c • Ω) (suslovField p Ω) +
          f (c • Ω) * vecFieldDiv (suslovField p) Ω = 0 := by
      intro c hc
      have h1 := hpde (c • Ω)
      rw [suslovField_smul, hdiv_smul, map_smul, smul_eq_mul] at h1
      have h2 : c * (c * fderiv ℝ f (c • Ω) (suslovField p Ω) +
          f (c • Ω) * vecFieldDiv (suslovField p) Ω) = 0 := by linarith
      exact (mul_eq_zero.mp h2).resolve_left hc
    have hcont_fn : Continuous (fun c : ℝ ↦
        c * fderiv ℝ f (c • Ω) (suslovField p Ω) + f (c • Ω) * vecFieldDiv (suslovField p) Ω) := by
      have hscale : Continuous (fun c : ℝ ↦ c • Ω) := continuous_id.smul continuous_const
      have hdf : Continuous (fun c : ℝ ↦ fderiv ℝ f (c • Ω) (suslovField p Ω)) :=
        ((hf_cd.continuous_fderiv one_ne_zero).comp hscale).clm_apply continuous_const
      exact (continuous_id.mul hdf).add ((hf_cd.continuous.comp hscale).mul continuous_const)
    have hlim_val : Tendsto (fun c : ℝ ↦
        c * fderiv ℝ f (c • Ω) (suslovField p Ω) + f (c • Ω) * vecFieldDiv (suslovField p) Ω)
        (𝓝[≠] (0 : ℝ)) (𝓝 (f 0 * vecFieldDiv (suslovField p) Ω)) := by
      have h0 : Tendsto (fun c : ℝ ↦
          c * fderiv ℝ f (c • Ω) (suslovField p Ω) + f (c • Ω) * vecFieldDiv (suslovField p) Ω)
          (𝓝 (0 : ℝ)) (𝓝 (f 0 * vecFieldDiv (suslovField p) Ω)) := by
        simpa using hcont_fn.tendsto (0 : ℝ)
      exact h0.mono_left nhdsWithin_le_nhds
    have hlim_zero : Tendsto (fun c : ℝ ↦
        c * fderiv ℝ f (c • Ω) (suslovField p Ω) + f (c • Ω) * vecFieldDiv (suslovField p) Ω)
        (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with c (hc : c ≠ 0)
        exact (hzero_ne c hc).symm)
    have heq0 : f 0 * vecFieldDiv (suslovField p) Ω = 0 :=
      tendsto_nhds_unique hlim_val hlim_zero
    exact (mul_eq_zero.mp heq0).resolve_left (hf_pos 0).ne'
  · rintro ⟨ha1, ha2⟩
    refine ⟨fun _ ↦ 1, contDiff_const, fun _ ↦ zero_lt_one, fun t ↦ ?_⟩
    rw [densityMeasure_def]
    have hflow := completeFlow_suslovFlow p
    have hdiv0 := (vecFieldDiv_suslovField_eq_zero_iff p).mpr ⟨ha1, ha2⟩
    exact liouville_measurePreserving_of_div_eq_zero
      (fun s x ↦ hasDerivAt_suslovFlow p x s) (contDiff_suslovFlow_two p)
      (suslovFlow_zero p) hflow.map_add contDiff_const (fun _ ↦ zero_le_one)
      (fun x ↦ by simpa only [one_smul] using hdiv0 x) t

/-- **Remark `\ref{rmk:Euler}`** (lines 796–802): when $a_1 = a_2 = 0$, the reduced inertia and
gyroscopic matrices both coincide with $\tilde{\mathbb{I}} = \mathrm{diag}(\lambda_1, \lambda_2,
\lambda_3)$ and the reduced system `\eqref{eq:motionB}` becomes Euler's equations
$\mathbb{K}_a \dot\Omega = (\mathbb{K}_a \Omega) \times \Omega$ for a free rigid body. -/
theorem remark_euler_limit (p : CarrierRotorBody) (ha₁ : p.a₁ = 0) (ha₂ : p.a₂ = 0) :
    p.matrixKa = Matrix.diagonal ![p.«λ₁», p.«λ₂», p.«λ₃»] ∧
    p.matrixBa = Matrix.diagonal ![p.«λ₁», p.«λ₂», p.«λ₃»] ∧
    ∀ Ω : Fin 3 → ℝ,
      p.matrixKa.mulVec (suslovField p Ω) = crossProduct (p.matrixKa.mulVec Ω) Ω := by
  have hKa : p.matrixKa = Matrix.diagonal ![p.«λ₁», p.«λ₂», p.«λ₃»] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [CarrierRotorBody.matrixKa_def, ha₁, ha₂]
  have hBa : p.matrixBa = Matrix.diagonal ![p.«λ₁», p.«λ₂», p.«λ₃»] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [CarrierRotorBody.matrixBa_def, ha₁, ha₂]
  refine ⟨hKa, hBa, fun Ω ↦ ?_⟩
  rw [matrixKa_mulVec_suslovField, hBa, ← hKa]

end KozlovAndEuler

section ExplicitDensityWhenA2Zero

/-- Discriminant $R = \sqrt{a_1^2 K_3^2 \lambda_3^2 + 4(\lambda_1 + a_1^2 K_3)\lambda_3
(\lambda_1 - \lambda_2)(\lambda_2 - \lambda_3)}$ in `\eqref{eq:den}` (line 827). -/
noncomputable def suslovDiscriminantR (p : CarrierRotorBody) : ℝ :=
  Real.sqrt (p.a₁ ^ 2 * p.K₃ ^ 2 * p.«λ₃» ^ 2 +
    4 * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * p.«λ₃» * (p.«λ₁» - p.«λ₂») * (p.«λ₂» - p.«λ₃»))

/-- Positive characteristic slope $\xi_+$ in `\eqref{eq:den}` (line 828). -/
noncomputable def suslovXiPlus (p : CarrierRotorBody) : ℝ :=
  (p.a₁ * p.K₃ * p.«λ₃» + suslovDiscriminantR p) /
    (2 * (p.«λ₁» - p.«λ₂») * (p.«λ₁» + p.a₁ ^ 2 * p.K₃))

/-- Negative characteristic slope $\xi_-$ in `\eqref{eq:den}` (line 828). -/
noncomputable def suslovXiMinus (p : CarrierRotorBody) : ℝ :=
  (p.a₁ * p.K₃ * p.«λ₃» - suslovDiscriminantR p) /
    (2 * (p.«λ₁» - p.«λ₂») * (p.«λ₁» + p.a₁ ^ 2 * p.K₃))

/-- Characteristic exponent ratio $\gamma = \frac{R - a_1 K_3 \lambda_3}{R + a_1 K_3 \lambda_3}$
in `\eqref{eq:den}` (line 829). -/
noncomputable def suslovGamma (p : CarrierRotorBody) : ℝ :=
  (suslovDiscriminantR p - p.a₁ * p.K₃ * p.«λ₃») /
    (suslovDiscriminantR p + p.a₁ * p.K₃ * p.«λ₃»)

private theorem suslovDiscriminant_radicand_gt (p : CarrierRotorBody) :
    (p.a₁ * p.K₃ * p.«λ₃») ^ 2 <
      p.a₁ ^ 2 * p.K₃ ^ 2 * p.«λ₃» ^ 2 +
        4 * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * p.«λ₃» * (p.«λ₁» - p.«λ₂») * (p.«λ₂» - p.«λ₃») := by
  have h1 : 0 < p.«λ₁» + p.a₁ ^ 2 * p.K₃ := by
    linarith [p.«λ₁_pos», mul_nonneg (sq_nonneg p.a₁) p.hK₃.le]
  have h12 : 0 < p.«λ₁» - p.«λ₂» := sub_pos.mpr p.«λ₂_lt_λ₁»
  have h23 : 0 < p.«λ₂» - p.«λ₃» := sub_pos.mpr p.«λ₃_lt_λ₂»
  have hpos : 0 < 4 * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * p.«λ₃» * (p.«λ₁» - p.«λ₂») * (p.«λ₂» - p.«λ₃») :=
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) h1) p.«λ₃_pos») h12) h23
  have hsq : (p.a₁ * p.K₃ * p.«λ₃») ^ 2 = p.a₁ ^ 2 * p.K₃ ^ 2 * p.«λ₃» ^ 2 := by ring
  linarith

private theorem sq_suslovDiscriminantR (p : CarrierRotorBody) :
    (suslovDiscriminantR p) ^ 2 =
      p.a₁ ^ 2 * p.K₃ ^ 2 * p.«λ₃» ^ 2 +
        4 * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * p.«λ₃» * (p.«λ₁» - p.«λ₂») * (p.«λ₂» - p.«λ₃») :=
  Real.sq_sqrt ((sq_nonneg _).trans (suslovDiscriminant_radicand_gt p).le)

/-- Strict inequality $|a_1 K_3 \lambda_3| < R$ (line 832). -/
theorem abs_lt_suslovDiscriminantR (p : CarrierRotorBody) :
    |p.a₁ * p.K₃ * p.«λ₃»| < suslovDiscriminantR p := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (suslovDiscriminant_radicand_gt p)

theorem suslovDiscriminantR_pos (p : CarrierRotorBody) : 0 < suslovDiscriminantR p :=
  (abs_nonneg _).trans_lt (abs_lt_suslovDiscriminantR p)

/-- Positivity $\gamma > 0$ (line 832). -/
theorem suslovGamma_pos (p : CarrierRotorBody) : 0 < suslovGamma p := by
  have habs := abs_lt_suslovDiscriminantR p
  rw [abs_lt] at habs
  unfold suslovGamma
  exact div_pos (by linarith) (by linarith)

private theorem suslovXiDenom_pos (p : CarrierRotorBody) :
    0 < 2 * (p.«λ₁» - p.«λ₂») * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) := by
  have h1 : 0 < p.«λ₁» + p.a₁ ^ 2 * p.K₃ := by
    linarith [p.«λ₁_pos», mul_nonneg (sq_nonneg p.a₁) p.hK₃.le]
  exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr p.«λ₂_lt_λ₁»)) h1

/-- Positivity $\xi_+ > 0$. -/
theorem suslovXiPlus_pos (p : CarrierRotorBody) : 0 < suslovXiPlus p := by
  have habs := abs_lt_suslovDiscriminantR p
  rw [abs_lt] at habs
  unfold suslovXiPlus
  exact div_pos (by linarith) (suslovXiDenom_pos p)

/-- Negativity $\xi_- < 0$. -/
theorem suslovXiMinus_neg (p : CarrierRotorBody) : suslovXiMinus p < 0 := by
  have habs := abs_lt_suslovDiscriminantR p
  rw [abs_lt] at habs
  unfold suslovXiMinus
  exact div_neg_of_neg_of_pos (by linarith) (suslovXiDenom_pos p)

/-- Identity $\gamma = -\xi_- / \xi_+$. -/
theorem suslovGamma_eq_neg_div (p : CarrierRotorBody) :
    suslovGamma p = -suslovXiMinus p / suslovXiPlus p := by
  have hden := (suslovXiDenom_pos p).ne'
  have h1 : -suslovXiMinus p / suslovXiPlus p =
      ((suslovDiscriminantR p - p.a₁ * p.K₃ * p.«λ₃») /
        (2 * (p.«λ₁» - p.«λ₂») * (p.«λ₁» + p.a₁ ^ 2 * p.K₃))) /
      ((suslovDiscriminantR p + p.a₁ * p.K₃ * p.«λ₃») /
        (2 * (p.«λ₁» - p.«λ₂») * (p.«λ₁» + p.a₁ ^ 2 * p.K₃))) := by
    unfold suslovXiMinus suslovXiPlus
    congr 1 <;> ring
  rw [h1, div_div_div_cancel_right₀ hden]
  rfl

/-- Quadratic root equation satisfied by $\xi_+$. -/
theorem suslovXiPlus_quadratic (p : CarrierRotorBody) :
    (p.«λ₁» - p.«λ₂») * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (suslovXiPlus p) ^ 2 -
      p.a₁ * p.K₃ * p.«λ₃» * suslovXiPlus p - p.«λ₃» * (p.«λ₂» - p.«λ₃») = 0 := by
  have h12 : p.«λ₁» - p.«λ₂» ≠ 0 := sub_ne_zero.mpr p.«λ₂_lt_λ₁».ne'
  have hA : p.«λ₁» + p.a₁ ^ 2 * p.K₃ ≠ 0 := by
    linarith [p.«λ₁_pos», mul_nonneg (sq_nonneg p.a₁) p.hK₃.le]
  have hR2 := sq_suslovDiscriminantR p
  unfold suslovXiPlus
  have h1 : (p.«λ₁» - p.«λ₂») * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) *
      ((p.a₁ * p.K₃ * p.«λ₃» + suslovDiscriminantR p) /
        (2 * (p.«λ₁» - p.«λ₂») * (p.«λ₁» + p.a₁ ^ 2 * p.K₃))) ^ 2 -
      p.a₁ * p.K₃ * p.«λ₃» *
        ((p.a₁ * p.K₃ * p.«λ₃» + suslovDiscriminantR p) /
          (2 * (p.«λ₁» - p.«λ₂») * (p.«λ₁» + p.a₁ ^ 2 * p.K₃))) -
      p.«λ₃» * (p.«λ₂» - p.«λ₃») =
      ((suslovDiscriminantR p) ^ 2 - (p.a₁ ^ 2 * p.K₃ ^ 2 * p.«λ₃» ^ 2 +
        4 * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * p.«λ₃» * (p.«λ₁» - p.«λ₂») * (p.«λ₂» - p.«λ₃»))) /
      (4 * (p.«λ₁» - p.«λ₂») * (p.«λ₁» + p.a₁ ^ 2 * p.K₃)) := by
    field_simp [h12, hA]
    ring
  rw [h1, hR2, sub_self, zero_div]

/-- Quadratic root equation satisfied by $\xi_-$. -/
theorem suslovXiMinus_quadratic (p : CarrierRotorBody) :
    (p.«λ₁» - p.«λ₂») * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (suslovXiMinus p) ^ 2 -
      p.a₁ * p.K₃ * p.«λ₃» * suslovXiMinus p - p.«λ₃» * (p.«λ₂» - p.«λ₃») = 0 := by
  have h12 : p.«λ₁» - p.«λ₂» ≠ 0 := sub_ne_zero.mpr p.«λ₂_lt_λ₁».ne'
  have hA : p.«λ₁» + p.a₁ ^ 2 * p.K₃ ≠ 0 := by
    linarith [p.«λ₁_pos», mul_nonneg (sq_nonneg p.a₁) p.hK₃.le]
  have hR2 := sq_suslovDiscriminantR p
  unfold suslovXiMinus
  have h1 : (p.«λ₁» - p.«λ₂») * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) *
      ((p.a₁ * p.K₃ * p.«λ₃» - suslovDiscriminantR p) /
        (2 * (p.«λ₁» - p.«λ₂») * (p.«λ₁» + p.a₁ ^ 2 * p.K₃))) ^ 2 -
      p.a₁ * p.K₃ * p.«λ₃» *
        ((p.a₁ * p.K₃ * p.«λ₃» - suslovDiscriminantR p) /
          (2 * (p.«λ₁» - p.«λ₂») * (p.«λ₁» + p.a₁ ^ 2 * p.K₃))) -
      p.«λ₃» * (p.«λ₂» - p.«λ₃») =
      ((suslovDiscriminantR p) ^ 2 - (p.a₁ ^ 2 * p.K₃ ^ 2 * p.«λ₃» ^ 2 +
        4 * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * p.«λ₃» * (p.«λ₁» - p.«λ₂») * (p.«λ₂» - p.«λ₃»))) /
      (4 * (p.«λ₁» - p.«λ₂») * (p.«λ₁» + p.a₁ ^ 2 * p.K₃)) := by
    field_simp [h12, hA]
    ring
  rw [h1, hR2, sub_self, zero_div]

/-- Odd natural exponent $n \ge 3$ chosen large enough so that $n\gamma - 1 \ge 2$ (line 832). -/
noncomputable def suslovInvariantExponent (p : CarrierRotorBody) : ℕ :=
  2 * (Nat.find (exists_nat_gt (3 / suslovGamma p)) + 1) + 1

theorem odd_suslovInvariantExponent (p : CarrierRotorBody) :
    Odd (suslovInvariantExponent p) :=
  ⟨Nat.find (exists_nat_gt (3 / suslovGamma p)) + 1, rfl⟩

theorem three_le_suslovInvariantExponent (p : CarrierRotorBody) :
    3 ≤ suslovInvariantExponent p := by
  unfold suslovInvariantExponent
  omega

theorem two_le_suslovInvariantExponent_mul_gamma_sub_one (p : CarrierRotorBody) :
    2 ≤ (suslovInvariantExponent p : ℝ) * suslovGamma p - 1 := by
  let m : ℕ := Nat.find (exists_nat_gt (3 / suslovGamma p))
  have hm : 3 / suslovGamma p < (m : ℝ) := Nat.find_spec (exists_nat_gt (3 / suslovGamma p))
  have h3_lt : 3 < (m : ℝ) * suslovGamma p := (div_lt_iff₀ (suslovGamma_pos p)).mp hm
  have hm_le : (m : ℝ) ≤ (suslovInvariantExponent p : ℝ) := by
    have hnat : m ≤ suslovInvariantExponent p := by
      unfold suslovInvariantExponent
      omega
    exact_mod_cast hnat
  nlinarith [suslovGamma_pos p]

/-- Explicit invariant density $M(\Omega) = (\Omega_1 - \xi_+ \Omega_3)^{n-1}
|\Omega_1 - \xi_- \Omega_3|^{n\gamma - 1}$ for the case $a_2 = 0$ (`\eqref{eq:den}`, line 835). -/
noncomputable def suslovInvariantDensity (p : CarrierRotorBody) (Ω : Fin 3 → ℝ) : ℝ :=
  (Ω 0 - suslovXiPlus p * Ω 2) ^ (suslovInvariantExponent p - 1) *
    |Ω 0 - suslovXiMinus p * Ω 2| ^ ((suslovInvariantExponent p : ℝ) * suslovGamma p - 1)

private theorem hasDerivAt_abs_rpow_of_two_le {r : ℝ} (hr : 2 ≤ r) (u : ℝ) :
    HasDerivAt (fun y : ℝ ↦ |y| ^ r) (r * |u| ^ (r - 2) * u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hev : (fun y : ℝ ↦ |y| ^ r) =ᶠ[𝓝 u] fun y : ℝ ↦ (-y) ^ r := by
      filter_upwards [eventually_lt_nhds hu] with y hy
      rw [abs_of_neg hy]
    have hd : HasDerivAt (fun y : ℝ ↦ (-y) ^ r) (r * (-u) ^ (r - 1) * (-1)) u := by
      have hcomp := (Real.hasDerivAt_rpow_const (p := r) (Or.inl (neg_pos.mpr hu).ne')).comp u
        (hasDerivAt_neg u)
      exact hcomp.congr_deriv (by ring)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg hu]
    have hpow : (-u) ^ (r - 1) = (-u) ^ (r - 2) * (-u) := by
      have h1 : (-u) ^ (r - 2 + 1) = (-u) ^ (r - 2) * (-u) ^ (1 : ℝ) :=
        Real.rpow_add (neg_pos.mpr hu) (r - 2) 1
      have hexp : r - 2 + 1 = r - 1 := by ring
      rw [hexp, Real.rpow_one] at h1
      exact h1
    rw [hpow]
    ring
  · have hr_pos : 0 < r := by linarith
    have hr1_pos : 0 < r - 1 := by linarith
    simp only [abs_zero, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hev : (fun t : ℝ ↦ ‖t⁻¹ • (|0 + t| ^ r - |0| ^ r)‖) =ᶠ[𝓝[≠] 0]
        fun t : ℝ ↦ |t| ^ (r - 1) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      have tabs : 0 < |t| := abs_pos.mpr ht
      rw [zero_add, abs_zero, Real.zero_rpow hr_pos.ne', sub_zero, smul_eq_mul, Real.norm_eq_abs,
        abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) r)]
      have hpow : |t| ^ r = |t| ^ (r - 1) * |t| := by
        have h1 : |t| ^ (r - 1 + 1) = |t| ^ (r - 1) * |t| ^ (1 : ℝ) :=
          Real.rpow_add tabs (r - 1) 1
        rw [sub_add_cancel, Real.rpow_one] at h1
        exact h1
      rw [hpow, inv_mul_eq_div, mul_div_cancel_right₀ _ tabs.ne']
    refine Tendsto.congr' hev.symm ?_
    have hcont : Continuous (fun t : ℝ ↦ |t| ^ (r - 1)) :=
      continuous_abs.rpow_const (fun _ ↦ Or.inr hr1_pos.le)
    have h0 : Tendsto (fun t : ℝ ↦ |t| ^ (r - 1)) (𝓝 0) (𝓝 0) := by
      simpa [abs_zero, Real.zero_rpow hr1_pos.ne'] using hcont.tendsto 0
    exact h0.mono_left nhdsWithin_le_nhds
  · have hev : (fun y : ℝ ↦ |y| ^ r) =ᶠ[𝓝 u] fun y : ℝ ↦ y ^ r := by
      filter_upwards [eventually_gt_nhds hu] with y hy
      rw [abs_of_pos hy]
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ r) (r * u ^ (r - 1)) u :=
      Real.hasDerivAt_rpow_const (p := r) (Or.inl hu.ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hu]
    have hpow : u ^ (r - 1) = u ^ (r - 2) * u := by
      have h1 : u ^ (r - 2 + 1) = u ^ (r - 2) * u ^ (1 : ℝ) := Real.rpow_add hu (r - 2) 1
      have hexp : r - 2 + 1 = r - 1 := by ring
      rw [hexp, Real.rpow_one] at h1
      exact h1
    rw [hpow]
    ring

private theorem contDiff_abs_rpow_of_two_le {r : ℝ} (hr : 2 ≤ r) :
    ContDiff ℝ 1 (fun u : ℝ ↦ |u| ^ r) := by
  have hdiff : Differentiable ℝ (fun u : ℝ ↦ |u| ^ r) :=
    fun u ↦ (hasDerivAt_abs_rpow_of_two_le hr u).differentiableAt
  have hderiv : deriv (fun u : ℝ ↦ |u| ^ r) = fun u : ℝ ↦ r * |u| ^ (r - 2) * u :=
    funext fun u ↦ (hasDerivAt_abs_rpow_of_two_le hr u).deriv
  have hcont : Continuous (fun u : ℝ ↦ r * |u| ^ (r - 2) * u) :=
    (continuous_const.mul (continuous_abs.rpow_const (fun _ ↦ Or.inr (by linarith)))).mul
      continuous_id
  exact contDiff_one_iff_deriv.mpr ⟨hdiff, hderiv ▸ hcont⟩

/-- The invariant density `suslovInvariantDensity p` is of class $C^1$ on $\mathbb{R}^3$
(line 836). -/
theorem contDiff_suslovInvariantDensity (p : CarrierRotorBody) :
    ContDiff ℝ 1 (suslovInvariantDensity p) := by
  have hlin1 : ContDiff ℝ 1 (fun Ω : Fin 3 → ℝ ↦ Ω 0 - suslovXiPlus p * Ω 2) :=
    (contDiff_pi.mp contDiff_id 0).sub (contDiff_const.mul (contDiff_pi.mp contDiff_id 2))
  have hlin2 : ContDiff ℝ 1 (fun Ω : Fin 3 → ℝ ↦ Ω 0 - suslovXiMinus p * Ω 2) :=
    (contDiff_pi.mp contDiff_id 0).sub (contDiff_const.mul (contDiff_pi.mp contDiff_id 2))
  have hpow1 : ContDiff ℝ 1
      (fun Ω : Fin 3 → ℝ ↦ (Ω 0 - suslovXiPlus p * Ω 2) ^ (suslovInvariantExponent p - 1)) :=
    hlin1.pow _
  have hpow2 : ContDiff ℝ 1 (fun Ω : Fin 3 → ℝ ↦
      |Ω 0 - suslovXiMinus p * Ω 2| ^ ((suslovInvariantExponent p : ℝ) * suslovGamma p - 1)) :=
    (contDiff_abs_rpow_of_two_le (two_le_suslovInvariantExponent_mul_gamma_sub_one p)).comp hlin2
  exact hpow1.mul hpow2

/-- Nonnegativity $M(\Omega) \ge 0$ everywhere on $\mathbb{R}^3$ (line 841). -/
theorem suslovInvariantDensity_nonneg (p : CarrierRotorBody) (Ω : Fin 3 → ℝ) :
    0 ≤ suslovInvariantDensity p Ω := by
  unfold suslovInvariantDensity
  have heven : Even (suslovInvariantExponent p - 1) := by
    rcases odd_suslovInvariantExponent p with ⟨k, hk⟩
    rw [hk]
    exact ⟨k, by omega⟩
  exact mul_nonneg (heven.pow_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)

private theorem volume_plane_eq_zero (ξ : ℝ) :
    MeasureTheory.volume {Ω : Fin 3 → ℝ | Ω 0 - ξ * Ω 2 = 0} = 0 := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 -
      ξ • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  let S : Submodule ℝ (Fin 3 → ℝ) := LinearMap.ker L
  have hne : S ≠ ⊤ := by
    intro htop
    have hmem : Pi.single (0 : Fin 3) (1 : ℝ) ∈ S := htop ▸ Submodule.mem_top
    simp [S, L] at hmem
  have hset : {Ω : Fin 3 → ℝ | Ω 0 - ξ * Ω 2 = 0} = (S : Set (Fin 3 → ℝ)) := by
    ext Ω
    simp [S, L, sub_eq_zero]
  rw [hset]
  exact Measure.addHaar_submodule MeasureTheory.volume S hne

/-- Strict positivity $M(\Omega) > 0$ Lebesgue-almost everywhere on $\mathbb{R}^3$, as $M$
vanishes only on the two planes $\pi_\pm$ (lines 841–845). -/
theorem suslovInvariantDensity_ae_pos (p : CarrierRotorBody) :
    ∀ᵐ Ω : Fin 3 → ℝ ∂MeasureTheory.volume, 0 < suslovInvariantDensity p Ω := by
  have hsub : {Ω : Fin 3 → ℝ | ¬ 0 < suslovInvariantDensity p Ω} ⊆
      {Ω : Fin 3 → ℝ | Ω 0 - suslovXiPlus p * Ω 2 = 0} ∪
        {Ω : Fin 3 → ℝ | Ω 0 - suslovXiMinus p * Ω 2 = 0} := by
    intro Ω hΩ
    simp only [mem_ofPred_eq, not_lt] at hΩ
    by_cases hplus : Ω 0 - suslovXiPlus p * Ω 2 = 0
    · exact Or.inl hplus
    · right
      by_contra hminus
      have heven : Even (suslovInvariantExponent p - 1) := by
        rcases odd_suslovInvariantExponent p with ⟨k, hk⟩
        rw [hk]
        exact ⟨k, by omega⟩
      rcases heven with ⟨m, hm⟩
      have hp1 : 0 < (Ω 0 - suslovXiPlus p * Ω 2) ^ (suslovInvariantExponent p - 1) := by
        rw [hm, pow_add]
        exact mul_self_pos.mpr (pow_ne_zero m hplus)
      have hp2 : 0 < |Ω 0 - suslovXiMinus p * Ω 2| ^
          ((suslovInvariantExponent p : ℝ) * suslovGamma p - 1) :=
        Real.rpow_pos_of_pos (abs_pos.mpr hminus) _
      have hp : 0 < suslovInvariantDensity p Ω := mul_pos hp1 hp2
      linarith
  rw [ae_iff]
  exact measure_mono_null hsub
    (measure_union_null (volume_plane_eq_zero _) (volume_plane_eq_zero _))

/-- The measure $M(\Omega)\,d\Omega_1 d\Omega_2 d\Omega_3$ belongs to class $\mathcal{A}$
(line 845). -/
theorem inClassA_suslovInvariantMeasure (p : CarrierRotorBody) :
    InClassA MeasureTheory.volume
      (densityMeasure MeasureTheory.volume (suslovInvariantDensity p)) := by
  have hcont := (contDiff_suslovInvariantDensity p).continuous
  exact ⟨suslovInvariantDensity p, hcont.measurable, hcont.locallyIntegrable,
    suslovInvariantDensity_ae_pos p, rfl⟩

private theorem suslovField_plane_dir_of_quadratic (p : CarrierRotorBody) (ha₂ : p.a₂ = 0)
    {ξ : ℝ}
    (hquad : (p.«λ₁» - p.«λ₂») * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * ξ ^ 2 -
      p.a₁ * p.K₃ * p.«λ₃» * ξ - p.«λ₃» * (p.«λ₂» - p.«λ₃») = 0)
    (Ω : Fin 3 → ℝ) :
    suslovField p Ω 0 - ξ * suslovField p Ω 2 =
      ((p.a₁ * p.K₃ * p.«λ₃» - ξ * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₁» - p.«λ₂»)) /
        ((p.«λ₁» + p.a₁ ^ 2 * p.K₃) * p.«λ₃»)) *
        Ω 1 * (Ω 0 - ξ * Ω 2) := by
  have hA_pos : 0 < p.«λ₁» + p.a₁ ^ 2 * p.K₃ := by
    linarith [p.«λ₁_pos», mul_nonneg (sq_nonneg p.a₁) p.hK₃.le]
  have hA_ne : p.«λ₁» + p.a₁ ^ 2 * p.K₃ ≠ 0 := hA_pos.ne'
  have h2_ne : p.«λ₂» ≠ 0 := p.«λ₂_pos».ne'
  have h3_ne : p.«λ₃» ≠ 0 := p.«λ₃_pos».ne'
  have hX0 : suslovField p Ω 0 =
      ((p.«λ₂» - p.«λ₃») * Ω 1 * Ω 2 + p.a₁ * p.K₃ * Ω 0 * Ω 1) /
        (p.«λ₁» + p.a₁ ^ 2 * p.K₃) := by
    have hden_eq : p.«λ₁» * p.«λ₂» + p.K₃ * (p.a₁ ^ 2 * p.«λ₂» + 0 ^ 2 * p.«λ₁») =
        p.«λ₂» * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) := by ring
    rw [suslovField_apply_zero, ha₂, hden_eq]
    field_simp [hA_ne, h2_ne]
    ring
  rw [hX0, suslovField_apply_two]
  have hcoeff : p.«λ₃» * (p.«λ₂» - p.«λ₃») =
      (p.«λ₁» - p.«λ₂») * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * ξ ^ 2 - p.a₁ * p.K₃ * p.«λ₃» * ξ := by
    linarith
  have hnum_eq : ((p.«λ₂» - p.«λ₃») * Ω 1 * Ω 2 + p.a₁ * p.K₃ * Ω 0 * Ω 1) * p.«λ₃» -
      ξ * ((p.«λ₁» - p.«λ₂») * Ω 0 * Ω 1 * (p.«λ₁» + p.a₁ ^ 2 * p.K₃)) =
      (p.a₁ * p.K₃ * p.«λ₃» - ξ * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₁» - p.«λ₂»)) *
        Ω 1 * (Ω 0 - ξ * Ω 2) := by
    calc
      ((p.«λ₂» - p.«λ₃») * Ω 1 * Ω 2 + p.a₁ * p.K₃ * Ω 0 * Ω 1) * p.«λ₃» -
          ξ * ((p.«λ₁» - p.«λ₂») * Ω 0 * Ω 1 * (p.«λ₁» + p.a₁ ^ 2 * p.K₃))
          = Ω 1 * (p.«λ₃» * (p.«λ₂» - p.«λ₃») * Ω 2 +
              (p.a₁ * p.K₃ * p.«λ₃» -
                ξ * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₁» - p.«λ₂»)) * Ω 0) := by
            ring
      _ = Ω 1 * (((p.«λ₁» - p.«λ₂») * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * ξ ^ 2 -
              p.a₁ * p.K₃ * p.«λ₃» * ξ) * Ω 2 +
              (p.a₁ * p.K₃ * p.«λ₃» -
                ξ * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₁» - p.«λ₂»)) * Ω 0) := by
            rw [hcoeff]
      _ = (p.a₁ * p.K₃ * p.«λ₃» - ξ * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₁» - p.«λ₂»)) *
            Ω 1 * (Ω 0 - ξ * Ω 2) := by
            ring
  have hdiv_eq : (((p.«λ₂» - p.«λ₃») * Ω 1 * Ω 2 + p.a₁ * p.K₃ * Ω 0 * Ω 1) * p.«λ₃» -
      ξ * ((p.«λ₁» - p.«λ₂») * Ω 0 * Ω 1 * (p.«λ₁» + p.a₁ ^ 2 * p.K₃))) /
      ((p.«λ₁» + p.a₁ ^ 2 * p.K₃) * p.«λ₃») =
      ((p.a₁ * p.K₃ * p.«λ₃» - ξ * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₁» - p.«λ₂»)) /
        ((p.«λ₁» + p.a₁ ^ 2 * p.K₃) * p.«λ₃»)) *
        Ω 1 * (Ω 0 - ξ * Ω 2) := by
    rw [hnum_eq]
    ring
  convert hdiv_eq using 1
  field_simp [hA_ne, h3_ne]

/-- Liouville continuity PDE $\mathrm{div}(M X)(\Omega) = 0$ everywhere on $\mathbb{R}^3$ when
$a_2 = 0$ (lines 837–840). -/
theorem vecFieldDiv_smul_suslovInvariantDensity (p : CarrierRotorBody) (ha₂ : p.a₂ = 0)
    (Ω : Fin 3 → ℝ) :
    vecFieldDiv (fun x ↦ suslovInvariantDensity p x • suslovField p x) Ω = 0 := by
  let n : ℕ := suslovInvariantExponent p
  let m : ℕ := n - 1
  let r : ℝ := (n : ℝ) * suslovGamma p - 1
  let u₁ : ℝ := Ω 0 - suslovXiPlus p * Ω 2
  let u₂ : ℝ := Ω 0 - suslovXiMinus p * Ω 2
  have hn3 : 3 ≤ n := three_le_suslovInvariantExponent p
  have hn1 : 1 ≤ n := by omega
  have hr2 : 2 ≤ r := two_le_suslovInvariantExponent_mul_gamma_sub_one p
  have hm_cast : (m : ℝ) = (n : ℝ) - 1 := by simp [m, Nat.cast_sub hn1]
  let L₁ : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 -
      suslovXiPlus p • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  let L₂ : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 -
      suslovXiMinus p • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  have hL₁_apply : ∀ x : Fin 3 → ℝ, L₁ x = x 0 - suslovXiPlus p * x 2 := fun x ↦ by
    simp [L₁]
  have hL₂_apply : ∀ x : Fin 3 → ℝ, L₂ x = x 0 - suslovXiMinus p * x 2 := fun x ↦ by
    simp [L₂]
  have hf₁ : HasFDerivAt (fun x : Fin 3 → ℝ ↦ (L₁ x) ^ m)
      (((m : ℝ) * u₁ ^ (m - 1)) • L₁) Ω := by
    have hp : HasDerivAt (fun y : ℝ ↦ y ^ m) ((m : ℝ) * (L₁ Ω) ^ (m - 1)) (L₁ Ω) :=
      hasDerivAt_pow m (L₁ Ω)
    have h := hp.comp_hasFDerivAt Ω L₁.hasFDerivAt
    rw [hL₁_apply] at h
    exact h
  have hf₂ : HasFDerivAt (fun x : Fin 3 → ℝ ↦ |L₂ x| ^ r)
      ((r * |u₂| ^ (r - 2) * u₂) • L₂) Ω := by
    have hp := hasDerivAt_abs_rpow_of_two_le hr2 (L₂ Ω)
    have h := hp.comp_hasFDerivAt Ω L₂.hasFDerivAt
    rw [hL₂_apply] at h
    exact h
  have hprod_fd := hf₁.mul hf₂
  have hM_eq : suslovInvariantDensity p =
      fun x : Fin 3 → ℝ ↦ (L₁ x) ^ m * |L₂ x| ^ r := by
    ext x
    simp [suslovInvariantDensity, hL₁_apply, hL₂_apply, m, r, n]
  have hdM : fderiv ℝ (suslovInvariantDensity p) Ω (suslovField p Ω) =
      ((m : ℝ) * u₁ ^ (m - 1)) * (L₁ (suslovField p Ω)) * |u₂| ^ r +
        u₁ ^ m * ((r * |u₂| ^ (r - 2) * u₂) * (L₂ (suslovField p Ω))) := by
    have hfd : fderiv ℝ (fun x : Fin 3 → ℝ ↦ (L₁ x) ^ m * |L₂ x| ^ r) Ω =
        (L₁ Ω) ^ m • ((r * |u₂| ^ (r - 2) * u₂) • L₂) +
          |L₂ Ω| ^ r • (((m : ℝ) * u₁ ^ (m - 1)) • L₁) := hprod_fd.fderiv
    rw [hM_eq, hfd]
    simp [u₁, u₂, hL₁_apply, hL₂_apply, mul_comm, mul_left_comm, add_comm]
  have hdivX : vecFieldDiv (suslovField p) Ω =
      (p.a₁ * p.K₃ * Ω 1) / (p.«λ₁» + p.a₁ ^ 2 * p.K₃) := by
    rw [vecFieldDiv_suslovField, p.det_matrixKa, ha₂]
    have hA_ne : p.«λ₁» + p.a₁ ^ 2 * p.K₃ ≠ 0 := by
      linarith [p.«λ₁_pos», mul_nonneg (sq_nonneg p.a₁) p.hK₃.le]
    have h2_ne : p.«λ₂» ≠ 0 := p.«λ₂_pos».ne'
    have h3_ne : p.«λ₃» ≠ 0 := p.«λ₃_pos».ne'
    have hden_eq : p.«λ₃» * (p.«λ₁» * p.«λ₂» + p.K₃ * (p.a₁ ^ 2 * p.«λ₂» + 0 ^ 2 * p.«λ₁»)) =
        p.«λ₃» * p.«λ₂» * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) := by ring
    rw [hden_eq]
    field_simp [hA_ne, h2_ne, h3_ne]
    ring
  rw [vecFieldDiv_smul (((contDiff_suslovInvariantDensity p).differentiable one_ne_zero) Ω)
    (((contDiff_suslovField p).differentiable (by decide)) Ω), hdM, hdivX]
  have hL₁_X : L₁ (suslovField p Ω) =
      ((p.a₁ * p.K₃ * p.«λ₃» - suslovXiPlus p * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₁» - p.«λ₂»)) /
        ((p.«λ₁» + p.a₁ ^ 2 * p.K₃) * p.«λ₃»)) * Ω 1 * u₁ := by
    rw [hL₁_apply]
    exact suslovField_plane_dir_of_quadratic p ha₂ (suslovXiPlus_quadratic p) Ω
  have hL₂_X : L₂ (suslovField p Ω) =
      ((p.a₁ * p.K₃ * p.«λ₃» -
          suslovXiMinus p * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₁» - p.«λ₂»)) /
        ((p.«λ₁» + p.a₁ ^ 2 * p.K₃) * p.«λ₃»)) * Ω 1 * u₂ := by
    rw [hL₂_apply]
    exact suslovField_plane_dir_of_quadratic p ha₂ (suslovXiMinus_quadratic p) Ω
  rw [hL₁_X, hL₂_X]
  have hu₁_pow : u₁ ^ (m - 1) * u₁ = u₁ ^ m := by
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
    conv_rhs => rw [← hm1, pow_succ]
  have hu₂_pow : |u₂| ^ (r - 2) * (u₂ * u₂) = |u₂| ^ r := by
    have hsq : u₂ * u₂ = |u₂| ^ (2 : ℝ) := by
      have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
      rw [h2, Real.rpow_natCast, sq_abs, sq]
    rw [hsq, ← Real.rpow_add_of_nonneg (abs_nonneg u₂) (by linarith) (by norm_num),
      sub_add_cancel]
  have hM_val : suslovInvariantDensity p Ω = u₁ ^ m * |u₂| ^ r := by
    simp [suslovInvariantDensity, u₁, u₂, m, r, n]
  rw [hM_val]
  have hterm1 : ((m : ℝ) * u₁ ^ (m - 1)) *
      (((p.a₁ * p.K₃ * p.«λ₃» -
          suslovXiPlus p * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₁» - p.«λ₂»)) /
        ((p.«λ₁» + p.a₁ ^ 2 * p.K₃) * p.«λ₃»)) * Ω 1 * u₁) * |u₂| ^ r =
      (m : ℝ) * ((p.a₁ * p.K₃ * p.«λ₃» -
          suslovXiPlus p * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₁» - p.«λ₂»)) /
        ((p.«λ₁» + p.a₁ ^ 2 * p.K₃) * p.«λ₃»)) * Ω 1 * (u₁ ^ m * |u₂| ^ r) := by
    calc
      ((m : ℝ) * u₁ ^ (m - 1)) *
          (((p.a₁ * p.K₃ * p.«λ₃» -
              suslovXiPlus p * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₁» - p.«λ₂»)) /
            ((p.«λ₁» + p.a₁ ^ 2 * p.K₃) * p.«λ₃»)) * Ω 1 * u₁) * |u₂| ^ r
          = (m : ℝ) * ((p.a₁ * p.K₃ * p.«λ₃» -
              suslovXiPlus p * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₁» - p.«λ₂»)) /
            ((p.«λ₁» + p.a₁ ^ 2 * p.K₃) * p.«λ₃»)) * Ω 1 * ((u₁ ^ (m - 1) * u₁) * |u₂| ^ r) := by
          ring
      _ = _ := by rw [hu₁_pow]
  have hterm2 : u₁ ^ m * ((r * |u₂| ^ (r - 2) * u₂) *
      (((p.a₁ * p.K₃ * p.«λ₃» -
          suslovXiMinus p * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₁» - p.«λ₂»)) /
        ((p.«λ₁» + p.a₁ ^ 2 * p.K₃) * p.«λ₃»)) * Ω 1 * u₂)) =
      r * ((p.a₁ * p.K₃ * p.«λ₃» -
          suslovXiMinus p * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₁» - p.«λ₂»)) /
        ((p.«λ₁» + p.a₁ ^ 2 * p.K₃) * p.«λ₃»)) * Ω 1 * (u₁ ^ m * |u₂| ^ r) := by
    calc
      u₁ ^ m * ((r * |u₂| ^ (r - 2) * u₂) *
          (((p.a₁ * p.K₃ * p.«λ₃» -
              suslovXiMinus p * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₁» - p.«λ₂»)) /
            ((p.«λ₁» + p.a₁ ^ 2 * p.K₃) * p.«λ₃»)) * Ω 1 * u₂))
          = r * ((p.a₁ * p.K₃ * p.«λ₃» -
              suslovXiMinus p * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₁» - p.«λ₂»)) /
            ((p.«λ₁» + p.a₁ ^ 2 * p.K₃) * p.«λ₃»)) * Ω 1 *
              (u₁ ^ m * (|u₂| ^ (r - 2) * (u₂ * u₂))) := by
          ring
      _ = _ := by rw [hu₂_pow]
  rw [hterm1, hterm2]
  suffices hbal :
      (m : ℝ) * ((p.a₁ * p.K₃ * p.«λ₃» -
          suslovXiPlus p * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₁» - p.«λ₂»)) /
        ((p.«λ₁» + p.a₁ ^ 2 * p.K₃) * p.«λ₃»)) +
      r * ((p.a₁ * p.K₃ * p.«λ₃» -
          suslovXiMinus p * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₁» - p.«λ₂»)) /
        ((p.«λ₁» + p.a₁ ^ 2 * p.K₃) * p.«λ₃»)) +
      (p.a₁ * p.K₃) / (p.«λ₁» + p.a₁ ^ 2 * p.K₃) = 0 by
    linear_combination (Ω 1 * (u₁ ^ m * |u₂| ^ r)) * hbal
  have h12_ne : p.«λ₁» - p.«λ₂» ≠ 0 := sub_ne_zero.mpr p.«λ₂_lt_λ₁».ne'
  have hA_ne : p.«λ₁» + p.a₁ ^ 2 * p.K₃ ≠ 0 := by
    linarith [p.«λ₁_pos», mul_nonneg (sq_nonneg p.a₁) p.hK₃.le]
  have h3_ne : p.«λ₃» ≠ 0 := p.«λ₃_pos».ne'
  have habs := abs_lt_suslovDiscriminantR p
  rw [abs_lt] at habs
  have hR_pos_ne : suslovDiscriminantR p + p.a₁ * p.K₃ * p.«λ₃» ≠ 0 := by linarith
  dsimp [r]
  rw [hm_cast]
  unfold suslovXiPlus suslovXiMinus suslovGamma
  field_simp [h12_ne, hA_ne, h3_ne, hR_pos_ne]
  ring

/-- **Theorem `\ref{th:main-example}`** (lines 810–846): the reduced equations of motion
`\eqref{eq:motionB}` possess an invariant measure of class $\mathcal{A}$ on $\mathbb{R}^3$ if and
only if $a_2 = 0$. -/
theorem theorem_main_example (p : CarrierRotorBody) :
    (∃ μ : MeasureTheory.Measure (Fin 3 → ℝ),
      InClassA MeasureTheory.volume μ ∧ IsFlowInvariantMeasure (suslovFlow p) μ) ↔
      p.a₂ = 0 := by
  constructor
  · rintro ⟨μ, hμA, hinv⟩
    by_contra ha₂
    obtain ⟨K, W, hK_ne, hK_comp, hK_null, hW_open, hW_ne, _, hatt⟩ :=
      exists_zero_volume_attractor_of_a₂_ne_zero p ha₂
    exact not_inClassA_invariant_of_partial_attractor (completeFlow_suslovFlow p)
      hK_ne hK_comp hK_null hW_open hW_ne hatt ⟨μ, hμA, hinv⟩
  · intro ha₂
    refine ⟨densityMeasure MeasureTheory.volume (suslovInvariantDensity p),
      inClassA_suslovInvariantMeasure p, fun t ↦ ?_⟩
    rw [densityMeasure_def]
    have hflow := completeFlow_suslovFlow p
    exact liouville_measurePreserving_of_div_eq_zero
      (fun s x ↦ hasDerivAt_suslovFlow p x s) (contDiff_suslovFlow_two p)
      (suslovFlow_zero p) hflow.map_add (contDiff_suslovInvariantDensity p)
      (suslovInvariantDensity_nonneg p) (vecFieldDiv_smul_suslovInvariantDensity p ha₂) t

end ExplicitDensityWhenA2Zero

section ObservationsWhenA2Zero

/-- Invariant plane $\pi_+ = \{\Omega \in \mathbb{R}^3 : \Omega_1 - \xi_+ \Omega_3 = 0\}$
(line 843). -/
def suslovInvariantPlanePlus (p : CarrierRotorBody) : Set (Fin 3 → ℝ) :=
  {Ω | Ω 0 - suslovXiPlus p * Ω 2 = 0}

/-- Invariant plane $\pi_- = \{\Omega \in \mathbb{R}^3 : \Omega_1 - \xi_- \Omega_3 = 0\}$
(line 843). -/
def suslovInvariantPlaneMinus (p : CarrierRotorBody) : Set (Fin 3 → ℝ) :=
  {Ω | Ω 0 - suslovXiMinus p * Ω 2 = 0}

private theorem hasDerivAt_suslovFlow_plane (p : CarrierRotorBody) (ha₂ : p.a₂ = 0)
    {ξ : ℝ}
    (hquad : (p.«λ₁» - p.«λ₂») * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * ξ ^ 2 -
      p.a₁ * p.K₃ * p.«λ₃» * ξ - p.«λ₃» * (p.«λ₂» - p.«λ₃») = 0)
    (Ω : Fin 3 → ℝ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ suslovFlow p r Ω 0 - ξ * suslovFlow p r Ω 2)
      (((p.a₁ * p.K₃ * p.«λ₃» - ξ * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₁» - p.«λ₂»)) /
        ((p.«λ₁» + p.a₁ ^ 2 * p.K₃) * p.«λ₃»)) * suslovFlow p s Ω 1 *
        (suslovFlow p s Ω 0 - ξ * suslovFlow p s Ω 2)) s := by
  have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt
    |>.comp_hasDerivAt s (hasDerivAt_suslovFlow p Ω s)
  have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt
    |>.comp_hasDerivAt s (hasDerivAt_suslovFlow p Ω s)
  have hd := h0.sub (h2.const_mul ξ)
  refine hd.congr_deriv ?_
  exact suslovField_plane_dir_of_quadratic p ha₂ hquad (suslovFlow p s Ω)

private theorem suslovFlow_plane_zero_of_nonneg (p : CarrierRotorBody) (ha₂ : p.a₂ = 0)
    {ξ : ℝ}
    (hquad : (p.«λ₁» - p.«λ₂») * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * ξ ^ 2 -
      p.a₁ * p.K₃ * p.«λ₃» * ξ - p.«λ₃» * (p.«λ₂» - p.«λ₃») = 0)
    {Ω : Fin 3 → ℝ} (hΩ : Ω 0 - ξ * Ω 2 = 0) {t : ℝ} (ht : 0 ≤ t) :
    suslovFlow p t Ω 0 - ξ * suslovFlow p t Ω 2 = 0 := by
  let c : ℝ := (p.a₁ * p.K₃ * p.«λ₃» - ξ * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₁» - p.«λ₂»)) /
    ((p.«λ₁» + p.a₁ ^ 2 * p.K₃) * p.«λ₃»)
  let h : ℝ → ℝ := fun s ↦ suslovFlow p s Ω 0 - ξ * suslovFlow p s Ω 2
  have hcont_coeff : Continuous (fun s : ℝ ↦ c * suslovFlow p s Ω 1) :=
    continuous_const.mul ((continuous_pi_iff.mp
      ((contDiff_suslovFlow p).continuous.comp (continuous_const.prodMk continuous_id))) 1)
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont_coeff.continuousOn (s := Icc 0 t))
  let B : ℝ := max B₀ 0
  let ψ : ℝ → ℝ := fun s ↦ (h s) ^ 2 * Real.exp (-2 * B * s)
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ
      (2 * (c * suslovFlow p s Ω 1 - B) * (h s) ^ 2 * Real.exp (-2 * B * s)) s := by
    intro s
    have hh := hasDerivAt_suslovFlow_plane p ha₂ hquad Ω s
    have hh_sq : HasDerivAt (fun r : ℝ ↦ (h r) ^ 2)
        (2 * (h s) ^ 1 * (c * suslovFlow p s Ω 1 * h s)) s := hh.pow 2
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * B * r))
        (Real.exp (-2 * B * s) * (-2 * B)) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ -2 * B * r) (-2 * B) s := by
        simpa using (hasDerivAt_id s).const_mul (-2 * B)
      exact hlin.exp
    refine (hh_sq.mul hexp).congr_deriv ?_
    ring
  have hψ_anti : AntitoneOn ψ (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun s _ ↦ (hψ_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hψ_deriv s).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    rw [(hψ_deriv s).deriv]
    have hs_mem : s ∈ Icc 0 t := interior_subset hs
    have hbound : c * suslovFlow p s Ω 1 ≤ B :=
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hB₀ s hs_mem).trans (le_max_left B₀ 0))
    have hnonpos : 2 * (c * suslovFlow p s Ω 1 - B) * (h s) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    exact mul_nonpos_of_nonpos_of_nonneg hnonpos (Real.exp_nonneg _)
  have hψ_le : ψ t ≤ ψ 0 := hψ_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hψ0 : ψ 0 = 0 := by
    simp [ψ, h, suslovFlow_zero, hΩ]
  rw [hψ0] at hψ_le
  have hψ_nonneg : 0 ≤ ψ t := mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  have hψt : ψ t = 0 := le_antisymm hψ_le hψ_nonneg
  have hsq0 : (h t) ^ 2 = 0 :=
    (mul_eq_zero.mp hψt).resolve_right (Real.exp_pos _).ne'
  exact sq_eq_zero_iff.mp hsq0

private theorem suslovFlow_plane_zero (p : CarrierRotorBody) (ha₂ : p.a₂ = 0)
    {ξ : ℝ}
    (hquad : (p.«λ₁» - p.«λ₂») * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * ξ ^ 2 -
      p.a₁ * p.K₃ * p.«λ₃» * ξ - p.«λ₃» * (p.«λ₂» - p.«λ₃») = 0)
    {Ω : Fin 3 → ℝ} (hΩ : Ω 0 - ξ * Ω 2 = 0) (t : ℝ) :
    suslovFlow p t Ω 0 - ξ * suslovFlow p t Ω 2 = 0 := by
  rcases le_total 0 t with ht | ht
  · exact suslovFlow_plane_zero_of_nonneg p ha₂ hquad hΩ ht
  · have hnegΩ : (-Ω) 0 - ξ * (-Ω) 2 = 0 := by
      simp only [Pi.neg_apply]
      linarith
    have hrev := suslovFlow_plane_zero_of_nonneg p ha₂ hquad hnegΩ (neg_nonneg.mpr ht)
    rw [← suslovFlow_neg_rev p t Ω]
    simp only [Pi.neg_apply]
    linarith

/-- Forward and backward invariance of the plane $\pi_+$ when $a_2 = 0$ (Observation 1,
line 852). -/
theorem suslovInvariantPlanePlus_invariant (p : CarrierRotorBody) (ha₂ : p.a₂ = 0)
    (t : ℝ) {Ω : Fin 3 → ℝ} (hΩ : Ω ∈ suslovInvariantPlanePlus p) :
    suslovFlow p t Ω ∈ suslovInvariantPlanePlus p :=
  suslovFlow_plane_zero p ha₂ (suslovXiPlus_quadratic p) hΩ t

/-- Forward and backward invariance of the plane $\pi_-$ when $a_2 = 0$ (Observation 1,
line 852). -/
theorem suslovInvariantPlaneMinus_invariant (p : CarrierRotorBody) (ha₂ : p.a₂ = 0)
    (t : ℝ) {Ω : Fin 3 → ℝ} (hΩ : Ω ∈ suslovInvariantPlaneMinus p) :
    suslovFlow p t Ω ∈ suslovInvariantPlaneMinus p :=
  suslovFlow_plane_zero p ha₂ (suslovXiMinus_quadratic p) hΩ t

private theorem eqVec1_notMem_plane_of_quadratic (p : CarrierRotorBody) {ξ : ℝ}
    (hquad : (p.«λ₁» - p.«λ₂») * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * ξ ^ 2 -
      p.a₁ * p.K₃ * p.«λ₃» * ξ - p.«λ₃» * (p.«λ₂» - p.«λ₃») = 0)
    {c : ℝ} (hc : c ≠ 0) :
    (c • eqVec1 p) 0 - ξ * (c • eqVec1 p) 2 ≠ 0 := by
  intro heq
  rw [eqVec1_def] at heq
  simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, smul_eq_mul] at heq
  have hlin : p.«λ₃» - p.«λ₁» = ξ * (p.a₁ * p.K₃) := by
    have h1 : c * ((p.«λ₃» - p.«λ₁») - ξ * (p.a₁ * p.K₃)) = 0 := by linear_combination heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hc)
  have h13 : p.«λ₃» - p.«λ₁» ≠ 0 :=
    sub_ne_zero.mpr (p.«λ₃_lt_λ₂».trans p.«λ₂_lt_λ₁»).ne
  have haK_ne : p.a₁ * p.K₃ ≠ 0 := by
    intro h0'
    rw [h0', mul_zero] at hlin
    exact h13 hlin
  have hξ : ξ = (p.«λ₃» - p.«λ₁») / (p.a₁ * p.K₃) := eq_div_of_mul_eq haK_ne hlin.symm
  have ha1_ne : p.a₁ ≠ 0 := left_ne_zero_of_mul haK_ne
  have hK3_ne : p.K₃ ≠ 0 := right_ne_zero_of_mul haK_ne
  rw [hξ] at hquad
  field_simp [ha1_ne, hK3_ne] at hquad
  have h12 : 0 < p.«λ₁» - p.«λ₂» := sub_pos.mpr p.«λ₂_lt_λ₁»
  have hA : 0 < p.«λ₁» + p.a₁ ^ 2 * p.K₃ := by
    linarith [p.«λ₁_pos», mul_nonneg (sq_nonneg p.a₁) p.hK₃.le]
  have hpos : 0 < (p.«λ₁» - p.«λ₂») *
      ((p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₃» - p.«λ₁») ^ 2 +
        p.a₁ ^ 2 * p.K₃ ^ 2 * p.«λ₃») := by
    have hsq13 : 0 < (p.«λ₃» - p.«λ₁») ^ 2 := sq_pos_of_ne_zero h13
    have hterm1 : 0 < (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₃» - p.«λ₁») ^ 2 := mul_pos hA hsq13
    have hterm2 : 0 ≤ p.a₁ ^ 2 * p.K₃ ^ 2 * p.«λ₃» :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) p.«λ₃_pos».le
    exact mul_pos h12 (by linarith only [hterm1, hterm2])
  have hident : (p.«λ₁» - p.«λ₂») * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₃» - p.«λ₁») ^ 2 -
      p.a₁ * p.K₃ * p.«λ₃» * (p.«λ₃» - p.«λ₁») * (p.a₁ * p.K₃) -
      p.«λ₃» * (p.«λ₂» - p.«λ₃») * (p.a₁ * p.K₃) ^ 2 =
      (p.«λ₁» - p.«λ₂») *
        ((p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₃» - p.«λ₁») ^ 2 +
          p.a₁ ^ 2 * p.K₃ ^ 2 * p.«λ₃») := by
    ring
  linarith only [hquad, hpos, hident]

private theorem eqVec3_notMem_plane (p : CarrierRotorBody) {ξ : ℝ} (hξ : ξ ≠ 0)
    {c : ℝ} (hc : c ≠ 0) :
    (c • eqVec3 p) 0 - ξ * (c • eqVec3 p) 2 ≠ 0 := by
  rw [eqVec3_def]
  simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, smul_eq_mul, mul_zero, mul_one, zero_sub]
  exact neg_ne_zero.mpr (mul_ne_zero hξ hc)

/-- When $a_2 = 0$, the only equilibria on a positive energy ellipsoid $\mathcal{E}_\eta$
($\eta > 0$) lying in $\pi_+ \cup \pi_-$ are the two saddle points $\pm v_2$ (Observation 1,
lines 853–854). -/
theorem suslovInvariantPlanes_inter_ellipsoid_equilibria (p : CarrierRotorBody) (ha₂ : p.a₂ = 0)
    {η : ℝ} (hη : 0 < η) :
    {Ω | (Ω ∈ suslovInvariantPlanePlus p ∪ suslovInvariantPlaneMinus p) ∧
      Ω ∈ energyEllipsoid p η ∧ suslovField p Ω = 0} =
      {Real.sqrt (η / suslovEnergy p (eqVec2 p)) • eqVec2 p,
       -(Real.sqrt (η / suslovEnergy p (eqVec2 p)) • eqVec2 p)} := by
  ext Ω
  simp only [mem_ofPred_eq, mem_union, mem_insert_iff, mem_singleton_iff]
  rw [energyEllipsoid_inter_equilibria p hη Ω]
  have hr₁ : Real.sqrt (η / suslovEnergy p (eqVec1 p)) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos hη (suslovEnergy_eqVec1_pos p))).ne'
  have hr₃ : Real.sqrt (η / suslovEnergy p (eqVec3 p)) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos hη (suslovEnergy_eqVec3_pos p))).ne'
  constructor
  · rintro ⟨hplane, h6⟩
    rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      rcases hplane with hp | hm
      · exact eqVec1_notMem_plane_of_quadratic p (suslovXiPlus_quadratic p) hr₁ hp
      · exact eqVec1_notMem_plane_of_quadratic p (suslovXiMinus_quadratic p) hr₁ hm
    · exfalso
      rw [← neg_smul] at hplane
      rcases hplane with hp | hm
      · exact eqVec1_notMem_plane_of_quadratic p (suslovXiPlus_quadratic p) (neg_ne_zero.mpr hr₁) hp
      · exact eqVec1_notMem_plane_of_quadratic p (suslovXiMinus_quadratic p)
          (neg_ne_zero.mpr hr₁) hm
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso
      rcases hplane with hp | hm
      · exact eqVec3_notMem_plane p (suslovXiPlus_pos p).ne' hr₃ hp
      · exact eqVec3_notMem_plane p (suslovXiMinus_neg p).ne hr₃ hm
    · exfalso
      rw [← neg_smul] at hplane
      rcases hplane with hp | hm
      · exact eqVec3_notMem_plane p (suslovXiPlus_pos p).ne' (neg_ne_zero.mpr hr₃) hp
      · exact eqVec3_notMem_plane p (suslovXiMinus_neg p).ne (neg_ne_zero.mpr hr₃) hm
  · rintro (rfl | rfl)
    · refine ⟨Or.inl ?_, Or.inr (Or.inr (Or.inl rfl))⟩
      simp [suslovInvariantPlanePlus, eqVec2_def, ha₂]
    · refine ⟨Or.inl ?_, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      simp [suslovInvariantPlanePlus, eqVec2_def, ha₂]

/-- First integral $F(\Omega) = (\Omega_1 - \xi_+ \Omega_3)|\Omega_1 - \xi_- \Omega_3|^\gamma$
for the case $a_2 = 0$ (Observation 2, line 858). -/
noncomputable def suslovFirstIntegral (p : CarrierRotorBody) (Ω : Fin 3 → ℝ) : ℝ :=
  (Ω 0 - suslovXiPlus p * Ω 2) * |Ω 0 - suslovXiMinus p * Ω 2| ^ suslovGamma p

/-- Conservation of the first integral $F(\Omega)$ along the Suslov flow when $a_2 = 0$
(Observation 2, lines 858–859). -/
theorem suslovFirstIntegral_suslovFlow (p : CarrierRotorBody) (ha₂ : p.a₂ = 0)
    (t : ℝ) (Ω : Fin 3 → ℝ) :
    suslovFirstIntegral p (suslovFlow p t Ω) = suslovFirstIntegral p Ω := by
  by_cases hplus : Ω ∈ suslovInvariantPlanePlus p
  · have hplus_t := suslovInvariantPlanePlus_invariant p ha₂ t hplus
    change suslovFlow p t Ω 0 - suslovXiPlus p * suslovFlow p t Ω 2 = 0 at hplus_t
    change Ω 0 - suslovXiPlus p * Ω 2 = 0 at hplus
    simp [suslovFirstIntegral, hplus_t, hplus]
  · by_cases hminus : Ω ∈ suslovInvariantPlaneMinus p
    · have hminus_t := suslovInvariantPlaneMinus_invariant p ha₂ t hminus
      change suslovFlow p t Ω 0 - suslovXiMinus p * suslovFlow p t Ω 2 = 0 at hminus_t
      change Ω 0 - suslovXiMinus p * Ω 2 = 0 at hminus
      have hγ_ne : suslovGamma p ≠ 0 := (suslovGamma_pos p).ne'
      simp [suslovFirstIntegral, hminus_t, hminus, Real.zero_rpow hγ_ne]
    · let u₁ : ℝ → ℝ := fun s ↦ suslovFlow p s Ω 0 - suslovXiPlus p * suslovFlow p s Ω 2
      let u₂ : ℝ → ℝ := fun s ↦ suslovFlow p s Ω 0 - suslovXiMinus p * suslovFlow p s Ω 2
      have hu₂_ne : ∀ s : ℝ, u₂ s ≠ 0 := by
        intro s hs
        have hback := suslovInvariantPlaneMinus_invariant p ha₂ (-s) hs
        rw [← (completeFlow_suslovFlow p).map_add (-s) s Ω, neg_add_cancel,
          suslovFlow_zero] at hback
        exact hminus hback
      let c₁ : ℝ := (p.a₁ * p.K₃ * p.«λ₃» -
          suslovXiPlus p * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₁» - p.«λ₂»)) /
        ((p.«λ₁» + p.a₁ ^ 2 * p.K₃) * p.«λ₃»)
      let c₂ : ℝ := (p.a₁ * p.K₃ * p.«λ₃» -
          suslovXiMinus p * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₁» - p.«λ₂»)) /
        ((p.«λ₁» + p.a₁ ^ 2 * p.K₃) * p.«λ₃»)
      have hbal : c₁ + suslovGamma p * c₂ = 0 := by
        have hA_ne : p.«λ₁» + p.a₁ ^ 2 * p.K₃ ≠ 0 := by
          linarith [p.«λ₁_pos», mul_nonneg (sq_nonneg p.a₁) p.hK₃.le]
        have h3_ne : p.«λ₃» ≠ 0 := p.«λ₃_pos».ne'
        have hden_ne : 2 * (p.«λ₁» - p.«λ₂») * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) ≠ 0 :=
          (suslovXiDenom_pos p).ne'
        have habs := abs_lt_suslovDiscriminantR p
        rw [abs_lt] at habs
        have hR_pos_ne : suslovDiscriminantR p + p.a₁ * p.K₃ * p.«λ₃» ≠ 0 := by linarith
        have h12_ne : p.«λ₁» - p.«λ₂» ≠ 0 := sub_ne_zero.mpr p.«λ₂_lt_λ₁».ne'
        have hc₁ : c₁ = ((p.a₁ * p.K₃ * p.«λ₃» - suslovDiscriminantR p) / 2) /
            ((p.«λ₁» + p.a₁ ^ 2 * p.K₃) * p.«λ₃») := by
          dsimp [c₁]
          unfold suslovXiPlus
          field_simp [h12_ne, hA_ne, h3_ne]
          ring
        have hc₂ : c₂ = ((p.a₁ * p.K₃ * p.«λ₃» + suslovDiscriminantR p) / 2) /
            ((p.«λ₁» + p.a₁ ^ 2 * p.K₃) * p.«λ₃») := by
          dsimp [c₂]
          unfold suslovXiMinus
          field_simp [h12_ne, hA_ne, h3_ne]
          ring
        rw [hc₁, hc₂]
        unfold suslovGamma
        field_simp [hA_ne, h3_ne, hR_pos_ne]
        ring
      have hderiv : ∀ s : ℝ,
          HasDerivAt (fun r : ℝ ↦ suslovFirstIntegral p (suslovFlow p r Ω)) 0 s := by
        intro s
        have hd₁ : HasDerivAt u₁ (c₁ * suslovFlow p s Ω 1 * u₁ s) s :=
          hasDerivAt_suslovFlow_plane p ha₂ (suslovXiPlus_quadratic p) Ω s
        have hd₂ : HasDerivAt u₂ (c₂ * suslovFlow p s Ω 1 * u₂ s) s :=
          hasDerivAt_suslovFlow_plane p ha₂ (suslovXiMinus_quadratic p) Ω s
        have hd_abs : HasDerivAt (fun r : ℝ ↦ |u₂ r| ^ suslovGamma p)
            (suslovGamma p * c₂ * suslovFlow p s Ω 1 * |u₂ s| ^ suslovGamma p) s := by
          rcases (hu₂_ne s).lt_or_gt with hneg | hpos
          · have hev : (fun r : ℝ ↦ |u₂ r| ^ suslovGamma p) =ᶠ[𝓝 s]
                fun r : ℝ ↦ (-u₂ r) ^ suslovGamma p := by
              filter_upwards [(hd₂.continuousAt.eventually (Iio_mem_nhds hneg))] with r hr
              rw [abs_of_neg hr]
            have hcomp := (Real.hasDerivAt_rpow_const (p := suslovGamma p)
              (Or.inl (neg_pos.mpr hneg).ne')).comp s hd₂.neg
            refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
            rw [abs_of_neg hneg]
            have hpow : (-u₂ s) ^ (suslovGamma p - 1) * (-u₂ s) = (-u₂ s) ^ suslovGamma p := by
              have h1 : (-u₂ s) ^ (suslovGamma p - 1 + 1) =
                  (-u₂ s) ^ (suslovGamma p - 1) * (-u₂ s) ^ (1 : ℝ) :=
                Real.rpow_add (neg_pos.mpr hneg) (suslovGamma p - 1) 1
              simpa [sub_add_cancel] using h1.symm
            calc
              suslovGamma p * (-u₂ s) ^ (suslovGamma p - 1) * -(c₂ * suslovFlow p s Ω 1 * u₂ s)
                  = suslovGamma p * c₂ * suslovFlow p s Ω 1 *
                      ((-u₂ s) ^ (suslovGamma p - 1) * (-u₂ s)) := by
                    ring
              _ = suslovGamma p * c₂ * suslovFlow p s Ω 1 * (-u₂ s) ^ suslovGamma p := by
                    rw [hpow]
          · have hev : (fun r : ℝ ↦ |u₂ r| ^ suslovGamma p) =ᶠ[𝓝 s]
                fun r : ℝ ↦ (u₂ r) ^ suslovGamma p := by
              filter_upwards [(hd₂.continuousAt.eventually (Ioi_mem_nhds hpos))] with r hr
              rw [abs_of_pos hr]
            have hcomp := (Real.hasDerivAt_rpow_const (p := suslovGamma p)
              (Or.inl hpos.ne')).comp s hd₂
            refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
            rw [abs_of_pos hpos]
            have hpow : (u₂ s) ^ (suslovGamma p - 1) * (u₂ s) = (u₂ s) ^ suslovGamma p := by
              have h1 : (u₂ s) ^ (suslovGamma p - 1 + 1) =
                  (u₂ s) ^ (suslovGamma p - 1) * (u₂ s) ^ (1 : ℝ) :=
                Real.rpow_add hpos (suslovGamma p - 1) 1
              simpa [sub_add_cancel] using h1.symm
            calc
              suslovGamma p * (u₂ s) ^ (suslovGamma p - 1) * (c₂ * suslovFlow p s Ω 1 * u₂ s)
                  = suslovGamma p * c₂ * suslovFlow p s Ω 1 *
                      ((u₂ s) ^ (suslovGamma p - 1) * (u₂ s)) := by
                    ring
              _ = suslovGamma p * c₂ * suslovFlow p s Ω 1 * (u₂ s) ^ suslovGamma p := by
                    rw [hpow]
        have hmul := hd₁.mul hd_abs
        refine hmul.congr_deriv ?_
        calc
          c₁ * suslovFlow p s Ω 1 * u₁ s * |u₂ s| ^ suslovGamma p +
              u₁ s * (suslovGamma p * c₂ * suslovFlow p s Ω 1 * |u₂ s| ^ suslovGamma p)
              = (c₁ + suslovGamma p * c₂) * suslovFlow p s Ω 1 * u₁ s * |u₂ s| ^ suslovGamma p := by
                ring
          _ = 0 := by rw [hbal, zero_mul, zero_mul, zero_mul]
      have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
        (fun s ↦ (hderiv s).deriv) t 0
      simpa [suslovFlow_zero] using hconst

end ObservationsWhenA2Zero

end Papers.arxiv_2404_14156
