module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: E. Martínez, J. Vidarte, and J. L. Zapata,
"Modeling and dynamics near irregular elongated asteroids", arXiv:2411.14240 (v1),
https://arxiv.org/abs/2411.14240. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2411_14240.BipolarCoordinates
public import Papers.arxiv_2411_14240.Potential

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Hamiltonian Formulation, Scaling, Symmetries, and Cylindrical Reduction

This module formalizes Section 3 (Equations of motion and Hamiltonian formalism, lines 185–309) of
E. Martínez, J. Vidarte, and J. L. Zapata, *Modeling and dynamics near irregular elongated
asteroids*, `arXiv:2411.14240v1`.

## Main declarations

* **Unscaled and scaled Hamiltonians & parameter scaling**:
  - `unscaledHamiltonian`, `scaledHamiltonian`, `unscalePosition`, `unscaleMomentum`,
    `unscaleSlope`, `unscaleDensity`, `unscaleCenterOfMass`, `trueTimeScale`, `paperTimeScale`
  - `segmentClosedFormPotential_unscalePosition`, `unscaledHamiltonian_unscale`,
    `scale_slope_bounds_iff`, `isUnscaledCartesianHamSolution_of_scaled`,
    `exists_paperTimeScaling_ne_scaledDeriv`
* **Cartesian equations of motion, conservation laws, and symmetries**:
  - `IsCartesianHamSolution`, `scaledHamiltonian_const_of_isCartesianHamSolution`
  - `rotateAboutXiAxis`, `scaledSegmentPotential_rotateAboutXiAxis`,
    `scaledHamiltonian_rotateAboutXiAxis`, `isCartesianHamSolution_rotateAboutXiAxis`,
    `meridionalPlane_second_deriv`
* **Cylindrical transformation, reduced ODEs, and non-existence of equilibria**:
  - `cylindricalPosToCart`, `cylindricalMomToCart`, `paperCylindricalMomToCart`,
    `cylindricalHamiltonian`, `scaledHamiltonian_cylindrical`,
    `exists_paperCylindricalMomentum_ne_deriv`
  - `IsCylindricalHamSolution`, `isCartesianHamSolution_of_isCylindricalHamSolution`,
    `cylindrical_angMom_const`, `cylindricalHamiltonian_const`
  - `not_isCylindricalEquilibrium` (Proposition 3.2)

## Source correspondence

* Unscaled and scaled Hamiltonians and scaling (Section 3, eqs. (5)–(7),
  lines 191–218): `unscaledHamiltonian`, `scaledHamiltonian`, `unscaledHamiltonian_unscale`,
  `isUnscaledCartesianHamSolution_of_scaled`.
* Cartesian equations of motion & axial symmetry (Section 3, eq. (10), lines 266–276):
  `IsCartesianHamSolution`, `scaledHamiltonian_const_of_isCartesianHamSolution`,
  `rotateAboutXiAxis`, `isCartesianHamSolution_rotateAboutXiAxis`, `meridionalPlane_second_deriv`.
* Cylindrical transformation and equations of motion (Section 3, eqs. (11)–(12), lines 279–299):
  `cylindricalPosToCart`, `cylindricalMomToCart`, `cylindricalHamiltonian`,
  `scaledHamiltonian_cylindrical`, `IsCylindricalHamSolution`,
  `isCartesianHamSolution_of_isCylindricalHamSolution`.
* Proposition 3.2 (Section 3, lines 301–309): `not_isCylindricalEquilibrium`.

## Formalization notes

* **Time rescaling in eq. (6) (`arXiv:2411.14240v1`, line 204)**: the printed time
  relation $t = \frac{2 L}{G M} \tau$ omits the square root and $L^3$ factor required to match
  $\dot{q} = p, \dot{p} = -\nabla_q V(q)$ with $\dot{Q} = P, \dot{P} = -\nabla_Q U(Q; A)$; the
  dimensionally consistent time rescaling is $t = \sqrt{\frac{2 L^3}{G M}} \tau$
  (`isUnscaledCartesianHamSolution_of_scaled`), and `exists_paperTimeScaling_ne_scaledDeriv`
  exhibits a concrete counterexample for the printed factor.
* **Momentum formulas in eq. (11) (`arXiv:2411.14240v1`,
  lines 283–284)**: $\sin\theta$ and $\cos\theta$ are swapped in $p_\eta$ and $p_\zeta$, which
  preserves $p_\eta^2 + p_\zeta^2 = P_r^2 + P_\theta^2 / r^2$ (`norm_sq_paperCylindricalMomToCart`)
  but yields $\dot{\eta} = p_\zeta$ and $\dot{\zeta} = p_\eta$ rather than $\dot{\eta} = p_\eta$
  (`exists_paperCylindricalMomentum_ne_deriv`). The canonical symplectic cylindrical momentum map
  `cylindricalMomToCart` satisfies `isCartesianHamSolution_of_isCylindricalHamSolution`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2411_14240

/-! ### Auxiliary Calculus Helpers -/

/-- Any everywhere-differentiable function `f : ℝ → ℝ` with zero derivative is constant. -/
theorem eq_zero_val_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ s : ℝ, HasDerivAt f 0 s) (t : ℝ) :
    f t = f 0 := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope f hlt
      (fun s _ ↦ (hf s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hf s).differentiableAt.differentiableWithinAt)
    rw [(hf c).deriv] at hc
    have h0 : 0 - t ≠ 0 := by linarith
    have hsub : f 0 - f t = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right h0
    linarith
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope f hgt
      (fun s _ ↦ (hf s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hf s).differentiableAt.differentiableWithinAt)
    rw [(hf c).deriv] at hc
    have ht0 : t - 0 ≠ 0 := by linarith
    have hsub : f t - f 0 = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right ht0
    linarith

/-- Componentwise derivative builder for curves in `EuclideanSpace ℝ (Fin 3)`. -/
theorem hasDerivAt_vec3 {f0 f1 f2 : ℝ → ℝ} {d0 d1 d2 t : ℝ}
    (h0 : HasDerivAt f0 d0 t) (h1 : HasDerivAt f1 d1 t) (h2 : HasDerivAt f2 d2 t) :
    HasDerivAt (fun τ : ℝ ↦ (!₂[f0 τ, f1 τ, f2 τ] : EuclideanSpace ℝ (Fin 3)))
      !₂[d0, d1, d2] t := by
  have hpi : HasFDerivAt (fun τ : ℝ ↦ (![f0 τ, f1 τ, f2 τ] : Fin 3 → ℝ))
      (ContinuousLinearMap.pi fun i : Fin 3 ↦
        match i with
        | 0 => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d0
        | 1 => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d1
        | 2 => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d2) t := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · exact h0.hasFDerivAt
    · exact h1.hasFDerivAt
    · exact h2.hasFDerivAt
  have hcomp := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 ![f0 t, f1 t, f2 t]).comp t hpi
  refine hcomp.hasDerivAt.congr_deriv ?_
  ext i; fin_cases i <;> simp

/-! ### 1. Unscaled and Scaled Hamiltonians and Parameter Rescaling -/

/-- Unscaled Hamiltonian $H(q, p) = \frac{1}{2}\|p\|^2 + V(q)$ in the center-of-mass frame
`{O; u, v, w}` on $(\mathbb{R}^3 \setminus \mathcal{S}) \times \mathbb{R}^3$. -/
noncomputable def unscaledHamiltonian (G α β L cBar : ℝ)
    (q p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2) * ‖p‖ ^ 2 + segmentClosedFormPotential G α β L cBar q

/-- Definitional unfolding of `unscaledHamiltonian`. -/
theorem unscaledHamiltonian_def (G α β L cBar : ℝ) (q p : EuclideanSpace ℝ (Fin 3)) :
    unscaledHamiltonian G α β L cBar q p =
      (1 / 2) * ‖p‖ ^ 2 + segmentClosedFormPotential G α β L cBar q :=
  rfl

/-- Dimensionless scaled Hamiltonian $\mathcal{H}(Q, P; A) = \frac{1}{2}\|P\|^2 + U(Q; A)$ on
$(\mathbb{R}^3 \setminus \mathcal{S}) \times \mathbb{R}^3$. -/
noncomputable def scaledHamiltonian (A : ℝ) (Q P : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2) * ‖P‖ ^ 2 + scaledSegmentPotential A Q

/-- Definitional unfolding of `scaledHamiltonian`. -/
theorem scaledHamiltonian_def (A : ℝ) (Q P : EuclideanSpace ℝ (Fin 3)) :
    scaledHamiltonian A Q P = (1 / 2) * ‖P‖ ^ 2 + scaledSegmentPotential A Q :=
  rfl

/-- Position scaling $q = L Q$ mapping dimensionless coordinates $Q$ to physical center-of-mass
coordinates $q$. -/
noncomputable def unscalePosition (L : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  L • Q

/-- Momentum scaling $p = \sqrt{\frac{G M}{2 L}} P$ mapping dimensionless momenta $P$ to physical
momenta $p$. -/
noncomputable def unscaleMomentum (G M L : ℝ) (P : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  √(G * M / (2 * L)) • P

/-- Physical density slope $\alpha = A \frac{3 M}{2 L^2}$ corresponding to dimensionless parameter
$A$. -/
noncomputable def unscaleSlope (M L A : ℝ) : ℝ :=
  A * (3 * M) / (2 * L ^ 2)

/-- Physical mean density $\beta = \frac{M}{2 L}$ of a segment of length $2 L$ and total mass
$M$. -/
noncomputable def unscaleDensity (M L : ℝ) : ℝ :=
  M / (2 * L)

/-- Physical center-of-mass offset $\bar{c} = A L$ corresponding to
$\alpha = A \frac{3 M}{2 L^2}$. -/
noncomputable def unscaleCenterOfMass (L A : ℝ) : ℝ :=
  A * L

/-- Correct physical time $t = \sqrt{\frac{2 L^3}{G M}} \tau$ corresponding to dimensionless
time $\tau$ so that $\dot{q} = p, \dot{p} = -\nabla_q V(q)$ matches
$\dot{Q} = P, \dot{P} = -\nabla_Q U$. -/
noncomputable def trueTimeScale (G M L τ : ℝ) : ℝ :=
  √(2 * L ^ 3 / (G * M)) * τ

/-- Time relation $t = \frac{2 L}{G M} \tau$ printed in eq. (6) of the preprint. -/
noncomputable def paperTimeScale (G M L τ : ℝ) : ℝ :=
  (2 * L / (G * M)) * τ

/-- For $0 < L$, the unscaled center-of-mass position `unscaleCenterOfMass L A` matches
`segmentCenterOfMassX` at $\alpha = \mathrm{unscaleSlope}\;M\;L\;A$ and
$\beta = \mathrm{unscaleDensity}\;M\;L$. -/
theorem segmentCenterOfMassX_unscale {M L A : ℝ} (hM : M ≠ 0) (hL : L ≠ 0) :
    segmentCenterOfMassX (unscaleSlope M L A) (unscaleDensity M L) L M =
      unscaleCenterOfMass L A := by
  rw [segmentCenterOfMassX_eq hM, unscaleSlope, unscaleCenterOfMass]
  field_simp [hM, hL]

/-- For $0 < L$ and $0 < M$, the strict density-positivity slope bound
$-M / (2 L^2) < \alpha < M / (2 L^2)$ holds if and only if $A \in (-1/3, 1/3)$. -/
theorem scale_slope_bounds_iff {M L A : ℝ} (hM : 0 < M) (hL : 0 < L) :
    (-(M / (2 * L ^ 2)) < unscaleSlope M L A ∧ unscaleSlope M L A < M / (2 * L ^ 2)) ↔
      A ∈ Set.Ioo (-(1 / 3)) (1 / 3) := by
  rw [unscaleSlope, Set.mem_Ioo]
  have h2L2 : 0 < 2 * L ^ 2 := by positivity
  constructor
  · rintro ⟨hlo, hhi⟩
    rw [← neg_div, div_lt_div_iff_of_pos_right h2L2] at hlo
    rw [div_lt_div_iff_of_pos_right h2L2] at hhi
    constructor <;> nlinarith
  · rintro ⟨hlo, hhi⟩
    constructor
    · rw [← neg_div, div_lt_div_iff_of_pos_right h2L2]
      nlinarith
    · rw [div_lt_div_iff_of_pos_right h2L2]
      nlinarith

/-- For $0 < L$, the scaled position $L \cdot Q$ lies on the physical center-of-mass segment
`comSegment L (A * L)` if and only if $Q$ lies on the dimensionless segment `scaledSegment A`. -/
theorem mem_comSegment_unscalePosition_iff {L A : ℝ} (hL : 0 < L)
    (Q : EuclideanSpace ℝ (Fin 3)) :
    unscalePosition L Q ∈ comSegment L (unscaleCenterOfMass L A) ↔ Q ∈ scaledSegment A := by
  simp only [mem_comSegment_iff, mem_scaledSegment_iff, unscalePosition, unscaleCenterOfMass,
    PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, h1, h2⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · exact (mul_eq_zero.mp h1).resolve_left hL.ne'
    · exact (mul_eq_zero.mp h2).resolve_left hL.ne'
  · rintro ⟨⟨hlo, hhi⟩, h1, h2⟩
    refine ⟨⟨by nlinarith, by nlinarith⟩, by simp [h1], by simp [h2]⟩

/-- Endpoint distance rescaling $r_1(L Q) = L R_1(Q)$ and $r_2(L Q) = L R_2(Q)$ for $0 < L$. -/
theorem comDist_unscalePosition {L A : ℝ} (hL : 0 < L) (Q : EuclideanSpace ℝ (Fin 3)) :
    comDistRight L (unscaleCenterOfMass L A) (unscalePosition L Q) =
        L * scaledDistRight A Q ∧
      comDistLeft L (unscaleCenterOfMass L A) (unscalePosition L Q) =
        L * scaledDistLeft A Q := by
  have hL_abs : √(L ^ 2) = L := Real.sqrt_sq hL.le
  constructor
  · rw [comDistRight_def, scaledDistRight_def, unscalePosition, unscaleCenterOfMass]
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hrad : (-L + L * Q 0 + A * L) ^ 2 + (L * Q 1) ^ 2 + (L * Q 2) ^ 2 =
        L ^ 2 * ((-1 + A + Q 0) ^ 2 + Q 1 ^ 2 + Q 2 ^ 2) := by ring
    rw [hrad, Real.sqrt_mul (by positivity), hL_abs]
  · rw [comDistLeft_def, scaledDistLeft_def, unscalePosition, unscaleCenterOfMass]
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hrad : (L + L * Q 0 + A * L) ^ 2 + (L * Q 1) ^ 2 + (L * Q 2) ^ 2 =
        L ^ 2 * ((1 + A + Q 0) ^ 2 + Q 1 ^ 2 + Q 2 ^ 2) := by ring
    rw [hrad, Real.sqrt_mul (by positivity), hL_abs]

/-- Potential rescaling identity $V(L Q) = \frac{G M}{2 L} U(Q; A)$ for $0 < L$. -/
theorem segmentClosedFormPotential_unscalePosition {G M L A : ℝ} (hL : 0 < L)
    (Q : EuclideanSpace ℝ (Fin 3)) :
    segmentClosedFormPotential G (unscaleSlope M L A) (unscaleDensity M L) L
        (unscaleCenterOfMass L A) (unscalePosition L Q) =
      (G * M / (2 * L)) * scaledSegmentPotential A Q := by
  obtain ⟨hr1, hr2⟩ := comDist_unscalePosition hL Q
  rw [segmentClosedFormPotential_def, segmentEndpointPotential_def,
    scaledSegmentPotential_def, bipolarPotentialFormula_def, hr1, hr2,
    unscaleSlope, unscaleDensity, scaledDistSum_def, scaledDistDiff_def]
  have hL_ne : L ≠ 0 := hL.ne'
  have hratio :
      (2 * L + L * scaledDistRight A Q + L * scaledDistLeft A Q) /
        (-2 * L + L * scaledDistRight A Q + L * scaledDistLeft A Q) =
      (scaledDistRight A Q + scaledDistLeft A Q + 2) /
        (scaledDistRight A Q + scaledDistLeft A Q - 2) := by
    have hnum : 2 * L + L * scaledDistRight A Q + L * scaledDistLeft A Q =
        L * (scaledDistRight A Q + scaledDistLeft A Q + 2) := by ring
    have hden : -2 * L + L * scaledDistRight A Q + L * scaledDistLeft A Q =
        L * (scaledDistRight A Q + scaledDistLeft A Q - 2) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ hL_ne]
  rw [hratio]
  field_simp [hL_ne]
  ring

/-- Hamiltonian rescaling identity
$H\left(L Q, \sqrt{\frac{G M}{2 L}} P\right) = \frac{G M}{2 L} \mathcal{H}(Q, P; A)$
for $0 < G, 0 < M, 0 < L$. -/
theorem unscaledHamiltonian_unscale {G M L A : ℝ} (hG : 0 < G) (hM : 0 < M) (hL : 0 < L)
    (Q P : EuclideanSpace ℝ (Fin 3)) :
    unscaledHamiltonian G (unscaleSlope M L A) (unscaleDensity M L) L
        (unscaleCenterOfMass L A) (unscalePosition L Q) (unscaleMomentum G M L P) =
      (G * M / (2 * L)) * scaledHamiltonian A Q P := by
  rw [unscaledHamiltonian_def, scaledHamiltonian_def,
    segmentClosedFormPotential_unscalePosition hL Q, unscaleMomentum, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
  ring

/-! ### 2. Cartesian Equations of Motion, Conservation, and Axial/Planar Symmetries -/

/-- A smooth trajectory $t \mapsto (Q(t), P(t))$ in $(\mathbb{R}^3 \setminus \mathcal{S}) \times
\mathbb{R}^3$ solves the scaled Cartesian Hamiltonian equations of motion
(Section 3, eq. (10)): $\dot{Q} = P$ and $\dot{P} = -\nabla_Q U(Q; A)$. -/
def IsCartesianHamSolution (A : ℝ)
    (Q P : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t : ℝ,
    Q t ∉ scaledSegment A ∧
      HasDerivAt Q (P t) t ∧
      HasDerivAt P (-scaledSegmentPotentialGrad A (Q t)) t

/-- Under the physical rescaling $q(t) = L Q(\tau)$, $p(t) = \sqrt{\frac{G M}{2 L}} P(\tau)$
with $t = \sqrt{\frac{2 L^3}{G M}} \tau$, any solution $(Q, P)$ of the scaled Cartesian
Hamiltonian system yields a trajectory $(q, p)$ satisfying $\dot{q}(t) = p(t)$ and
$\dot{p}(t) = -\frac{G M}{2 L^2} \nabla_Q U(Q(\tau); A) = -\nabla_q V(q(t))$. -/
theorem isUnscaledCartesianHamSolution_of_scaled {G M L A : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hL : 0 < L)
    {Q P : ℝ → EuclideanSpace ℝ (Fin 3)} (hsol : IsCartesianHamSolution A Q P) :
    let ω : ℝ := √(G * M / (2 * L ^ 3))
    let q : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ unscalePosition L (Q (ω * t))
    let p : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ unscaleMomentum G M L (P (ω * t))
    ∀ t : ℝ,
      q t ∉ comSegment L (unscaleCenterOfMass L A) ∧
        HasDerivAt q (p t) t ∧
        HasDerivAt p (-(G * M / (2 * L ^ 2)) • scaledSegmentPotentialGrad A (Q (ω * t))) t ∧
        HasFDerivAt
          (segmentClosedFormPotential G (unscaleSlope M L A) (unscaleDensity M L) L
            (unscaleCenterOfMass L A))
          (innerSL ℝ ((G * M / (2 * L ^ 2)) • scaledSegmentPotentialGrad A (Q (ω * t))))
          (q t) := by
  dsimp only
  set ω : ℝ := √(G * M / (2 * L ^ 3))
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by positivity)
  have hω_sq : ω ^ 2 = G * M / (2 * L ^ 3) := Real.sq_sqrt (by positivity)
  intro t
  obtain ⟨hQ_notMem, hQ_deriv, hP_deriv⟩ := hsol (ω * t)
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hLω : L * ω = √(G * M / (2 * L)) := by
    have h1 : (L * ω) ^ 2 = G * M / (2 * L) := by
      rw [mul_pow, hω_sq]
      field_simp [hL.ne']
    rw [← Real.sqrt_sq (by positivity : 0 ≤ L * ω), h1]
  have hmω : √(G * M / (2 * L)) * ω = G * M / (2 * L ^ 2) := by
    have h1 : (√(G * M / (2 * L)) * ω) ^ 2 = (G * M / (2 * L ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hω_sq]
      field_simp [hL.ne']
    have hpos1 : 0 ≤ √(G * M / (2 * L)) * ω := by positivity
    have hpos2 : 0 ≤ G * M / (2 * L ^ 2) := by positivity
    nlinarith
  refine ⟨fun hmem ↦ hQ_notMem ((mem_comSegment_unscalePosition_iff hL _).mp hmem), ?_, ?_, ?_⟩
  · have hcomp : HasDerivAt (fun s ↦ Q (ω * s)) (ω • P (ω * t)) t :=
      hQ_deriv.scomp t hlin
    refine (hcomp.const_smul L).congr_deriv ?_
    rw [unscaleMomentum, smul_smul]
    congr 1
  · have hcomp : HasDerivAt (fun s ↦ P (ω * s))
        (ω • (-scaledSegmentPotentialGrad A (Q (ω * t)))) t :=
      hP_deriv.scomp t hlin
    refine (hcomp.const_smul √(G * M / (2 * L))).congr_deriv ?_
    rw [smul_neg, smul_neg, ← neg_smul, smul_smul]
    congr 1
    linarith
  · have hV_eq :
        segmentClosedFormPotential G (unscaleSlope M L A) (unscaleDensity M L) L
          (unscaleCenterOfMass L A) =
        fun x : EuclideanSpace ℝ (Fin 3) ↦
          (G * M / (2 * L)) * scaledSegmentPotential A (L⁻¹ • x) := by
      ext x
      have hx : unscalePosition L (L⁻¹ • x) = x := by
        rw [unscalePosition, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
      rw [← hx, segmentClosedFormPotential_unscalePosition hL]
      rw [hx]
    rw [hV_eq]
    have hscale_fderiv :
        HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ L⁻¹ • x)
          (L⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
          (unscalePosition L (Q (ω * t))) :=
      (hasFDerivAt_id _).const_smul L⁻¹
    have harg : L⁻¹ • unscalePosition L (Q (ω * t)) = Q (ω * t) := by
      rw [unscalePosition, smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
    have hU := hasFDerivAt_scaledSegmentPotential (A := A) hQ_notMem
    rw [← harg] at hU
    have hcomp := (hU.comp (unscalePosition L (Q (ω * t))) hscale_fderiv).const_mul
      (G * M / (2 * L))
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul]
    have hcoeff : (G * M / (2 * L)) * L⁻¹ = G * M / (2 * L ^ 2) := by
      field_simp [hL.ne']
    rw [harg, inner_smul_right, ← mul_assoc, hcoeff, real_inner_smul_left]

/-- Counterexample to the time scaling $t = \frac{2 L}{G M} \tau$ printed in eq. (6):
for $G = 1, M = 1, L = 8$, differentiating $q(t) = L Q(\frac{G M}{2 L} t)$ along a trajectory
with $\dot{Q}(0) = (1, 0, 0)$ gives $\dot{q}(0) = (1/2, 0, 0)$, whereas
$\sqrt{\frac{G M}{2 L}} P(0) = (1/4, 0, 0)$. -/
theorem exists_paperTimeScaling_ne_scaledDeriv :
    ∃ (G M L : ℝ) (Q P : ℝ → EuclideanSpace ℝ (Fin 3)),
      0 < G ∧ 0 < M ∧ 0 < L ∧
      HasDerivAt Q (P 0) 0 ∧
      deriv (fun t ↦ unscalePosition L (Q ((G * M / (2 * L)) * t))) 0 ≠
        unscaleMomentum G M L (P 0) := by
  refine ⟨1, 1, 8, fun τ ↦ !₂[τ, 0, 0], fun _ ↦ !₂[1, 0, 0],
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · exact hasDerivAt_vec3 (hasDerivAt_id 0) (hasDerivAt_const 0 0) (hasDerivAt_const 0 0)
  · have hlin : HasDerivAt (fun t : ℝ ↦ ((1 * 1 / (2 * 8 : ℝ)) * t))
        (1 * 1 / (2 * 8 : ℝ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (1 * 1 / (2 * 8 : ℝ))
    have hcomp1 : HasDerivAt (fun t : ℝ ↦ (!₂[(1 * 1 / (2 * 8 : ℝ)) * t, 0, 0] :
        EuclideanSpace ℝ (Fin 3))) !₂[1 * 1 / (2 * 8 : ℝ), 0, 0] 0 :=
      hasDerivAt_vec3 hlin (hasDerivAt_const 0 0) (hasDerivAt_const 0 0)
    have hcomp : HasDerivAt (fun t : ℝ ↦ unscalePosition 8 !₂[(1 * 1 / (2 * 8 : ℝ)) * t, 0, 0])
        ((8 : ℝ) • !₂[1 * 1 / (2 * 8 : ℝ), 0, 0]) 0 := by
      have hc := hcomp1.const_smul (8 : ℝ)
      exact hc
    rw [hcomp.deriv]
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
    simp only [unscaleMomentum, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one] at h0
    have h1 : √(1 / (2 * 8 : ℝ)) = 1 / 4 := by
      rw [show (1 / (2 * 8 : ℝ)) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h1] at h0
    norm_num at h0

/-- Energy conservation along any Cartesian Hamiltonian solution: $\mathcal{H}(Q(t), P(t); A)$
has zero time derivative everywhere and is therefore constant in time. -/
theorem scaledHamiltonian_const_of_isCartesianHamSolution {A : ℝ}
    {Q P : ℝ → EuclideanSpace ℝ (Fin 3)} (hsol : IsCartesianHamSolution A Q P) (t : ℝ) :
    scaledHamiltonian A (Q t) (P t) = scaledHamiltonian A (Q 0) (P 0) := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun τ ↦ scaledHamiltonian A (Q τ) (P τ)) 0 s := by
    intro s
    obtain ⟨hQ_notMem, hQ_d, hP_d⟩ := hsol s
    have hp0 : HasDerivAt (fun τ ↦ P τ 0) ((-scaledSegmentPotentialGrad A (Q s)) 0) s :=
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (P s) 0).comp_hasDerivAt s hP_d
    have hp1 : HasDerivAt (fun τ ↦ P τ 1) ((-scaledSegmentPotentialGrad A (Q s)) 1) s :=
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (P s) 1).comp_hasDerivAt s hP_d
    have hp2 : HasDerivAt (fun τ ↦ P τ 2) ((-scaledSegmentPotentialGrad A (Q s)) 2) s :=
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (P s) 2).comp_hasDerivAt s hP_d
    have hnorm_eq : (fun τ ↦ ‖P τ‖ ^ 2) = fun τ ↦ P τ 0 ^ 2 + P τ 1 ^ 2 + P τ 2 ^ 2 := by
      ext τ
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
    have hnorm : HasDerivAt (fun τ ↦ ‖P τ‖ ^ 2)
        (2 * P s 0 ^ 1 * ((-scaledSegmentPotentialGrad A (Q s)) 0) +
          2 * P s 1 ^ 1 * ((-scaledSegmentPotentialGrad A (Q s)) 1) +
          2 * P s 2 ^ 1 * ((-scaledSegmentPotentialGrad A (Q s)) 2)) s := by
      rw [hnorm_eq]
      exact (((hp0.pow 2).add (hp1.pow 2)).add (hp2.pow 2))
    have hkin := hnorm.const_mul (1 / 2 : ℝ)
    have hpot : HasDerivAt (fun τ ↦ scaledSegmentPotential A (Q τ))
        (innerSL ℝ (scaledSegmentPotentialGrad A (Q s)) (P s)) s :=
      (hasFDerivAt_scaledSegmentPotential (A := A) hQ_notMem).comp_hasDerivAt s hQ_d
    refine (hkin.add hpot).congr_deriv ?_
    rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.neg_apply, pow_one]
    ring
  exact eq_zero_val_of_hasDerivAt_zero hderiv t

/-- Rotation by angle $\phi$ about the $\xi$-axis in $\mathbb{R}^3$. -/
noncomputable def rotateAboutXiAxis (φ : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[Q 0, Q 1 * Real.cos φ - Q 2 * Real.sin φ, Q 1 * Real.sin φ + Q 2 * Real.cos φ]

@[simp, grind =]
theorem rotateAboutXiAxis_apply_zero (φ : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) :
    rotateAboutXiAxis φ Q 0 = Q 0 :=
  rfl

@[simp, grind =]
theorem rotateAboutXiAxis_apply_one (φ : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) :
    rotateAboutXiAxis φ Q 1 = Q 1 * Real.cos φ - Q 2 * Real.sin φ :=
  rfl

@[simp, grind =]
theorem rotateAboutXiAxis_apply_two (φ : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) :
    rotateAboutXiAxis φ Q 2 = Q 1 * Real.sin φ + Q 2 * Real.cos φ :=
  rfl

/-- Rotation about the $\xi$-axis preserves the scaled segment $\mathcal{S}$. -/
theorem rotateAboutXiAxis_mem_scaledSegment_iff (A φ : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) :
    rotateAboutXiAxis φ Q ∈ scaledSegment A ↔ Q ∈ scaledSegment A := by
  simp only [mem_scaledSegment_iff, rotateAboutXiAxis_apply_zero,
    rotateAboutXiAxis_apply_one, rotateAboutXiAxis_apply_two]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, ?_, ?_⟩
    · have hid : (Q 1 * Real.cos φ - Q 2 * Real.sin φ) * Real.cos φ +
          (Q 1 * Real.sin φ + Q 2 * Real.cos φ) * Real.sin φ = Q 1 := by
        calc
          (Q 1 * Real.cos φ - Q 2 * Real.sin φ) * Real.cos φ +
              (Q 1 * Real.sin φ + Q 2 * Real.cos φ) * Real.sin φ =
              Q 1 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
          _ = Q 1 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [h1, h2] at hid
      linarith
    · have hid : -(Q 1 * Real.cos φ - Q 2 * Real.sin φ) * Real.sin φ +
          (Q 1 * Real.sin φ + Q 2 * Real.cos φ) * Real.cos φ = Q 2 := by
        calc
          -(Q 1 * Real.cos φ - Q 2 * Real.sin φ) * Real.sin φ +
              (Q 1 * Real.sin φ + Q 2 * Real.cos φ) * Real.cos φ =
              Q 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
          _ = Q 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
      rw [h1, h2] at hid
      linarith
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, by simp [h1, h2], by simp [h1, h2]⟩

/-- Rotation about the $\xi$-axis preserves the bipolar distances $s$ and $d$ and the scaled
gravitational potential $U(Q; A)$. -/
theorem scaledSegmentPotential_rotateAboutXiAxis (A φ : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) :
    scaledSegmentPotential A (rotateAboutXiAxis φ Q) = scaledSegmentPotential A Q := by
  have hsq_perp :
      rotateAboutXiAxis φ Q 1 ^ 2 + rotateAboutXiAxis φ Q 2 ^ 2 = Q 1 ^ 2 + Q 2 ^ 2 := by
    simp only [rotateAboutXiAxis_apply_one, rotateAboutXiAxis_apply_two]
    calc
      (Q 1 * Real.cos φ - Q 2 * Real.sin φ) ^ 2 + (Q 1 * Real.sin φ + Q 2 * Real.cos φ) ^ 2 =
          (Q 1 ^ 2 + Q 2 ^ 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = Q 1 ^ 2 + Q 2 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hs : scaledDistSum A (rotateAboutXiAxis φ Q) = scaledDistSum A Q := by
    rw [scaledDistSum_def, scaledDistSum_def, scaledDistRight_def, scaledDistRight_def,
      scaledDistLeft_def, scaledDistLeft_def, rotateAboutXiAxis_apply_zero]
    have h1 : (-1 + A + Q 0) ^ 2 + rotateAboutXiAxis φ Q 1 ^ 2 + rotateAboutXiAxis φ Q 2 ^ 2 =
        (-1 + A + Q 0) ^ 2 + Q 1 ^ 2 + Q 2 ^ 2 := by linarith
    have h2 : (1 + A + Q 0) ^ 2 + rotateAboutXiAxis φ Q 1 ^ 2 + rotateAboutXiAxis φ Q 2 ^ 2 =
        (1 + A + Q 0) ^ 2 + Q 1 ^ 2 + Q 2 ^ 2 := by linarith
    rw [h1, h2]
  have hd : scaledDistDiff A (rotateAboutXiAxis φ Q) = scaledDistDiff A Q := by
    rw [scaledDistDiff_def, scaledDistDiff_def, scaledDistRight_def, scaledDistRight_def,
      scaledDistLeft_def, scaledDistLeft_def, rotateAboutXiAxis_apply_zero]
    have h1 : (-1 + A + Q 0) ^ 2 + rotateAboutXiAxis φ Q 1 ^ 2 + rotateAboutXiAxis φ Q 2 ^ 2 =
        (-1 + A + Q 0) ^ 2 + Q 1 ^ 2 + Q 2 ^ 2 := by linarith
    have h2 : (1 + A + Q 0) ^ 2 + rotateAboutXiAxis φ Q 1 ^ 2 + rotateAboutXiAxis φ Q 2 ^ 2 =
        (1 + A + Q 0) ^ 2 + Q 1 ^ 2 + Q 2 ^ 2 := by linarith
    rw [h1, h2]
  rw [scaledSegmentPotential_def, scaledSegmentPotential_def, hs, hd]

/-- Rotational invariance of the scaled Hamiltonian $\mathcal{H}$ about the $\xi$-axis. -/
theorem scaledHamiltonian_rotateAboutXiAxis (A φ : ℝ) (Q P : EuclideanSpace ℝ (Fin 3)) :
    scaledHamiltonian A (rotateAboutXiAxis φ Q) (rotateAboutXiAxis φ P) =
      scaledHamiltonian A Q P := by
  rw [scaledHamiltonian_def, scaledHamiltonian_def, scaledSegmentPotential_rotateAboutXiAxis]
  have hnorm : ‖rotateAboutXiAxis φ P‖ ^ 2 = ‖P‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, rotateAboutXiAxis_apply_zero,
      rotateAboutXiAxis_apply_one, rotateAboutXiAxis_apply_two]
    calc
      P 0 ^ 2 + (P 1 * Real.cos φ - P 2 * Real.sin φ) ^ 2 +
          (P 1 * Real.sin φ + P 2 * Real.cos φ) ^ 2 =
          P 0 ^ 2 + (P 1 ^ 2 + P 2 ^ 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = P 0 ^ 2 + P 1 ^ 2 + P 2 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]; ring
  rw [hnorm]

/-- Rotational equivariance of the Cartesian equations of motion about the $\xi$-axis: if
$(Q, P)$ solves eq. (10), then $(R_\phi Q, R_\phi P)$ also solves it. -/
theorem isCartesianHamSolution_rotateAboutXiAxis {A : ℝ} (φ : ℝ)
    {Q P : ℝ → EuclideanSpace ℝ (Fin 3)} (hsol : IsCartesianHamSolution A Q P) :
    IsCartesianHamSolution A (fun t ↦ rotateAboutXiAxis φ (Q t))
      (fun t ↦ rotateAboutXiAxis φ (P t)) := by
  let rotLM : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := rotateAboutXiAxis φ
      map_add' := fun x y ↦ by
        ext i; fin_cases i
        · simp [rotateAboutXiAxis]
        · simp [rotateAboutXiAxis]; ring
        · simp [rotateAboutXiAxis]; ring
      map_smul' := fun c x ↦ by
        ext i; fin_cases i
        · simp [rotateAboutXiAxis]
        · simp [rotateAboutXiAxis]; ring
        · simp [rotateAboutXiAxis]; ring }
  let rotCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ⟨rotLM, rotLM.continuous_of_finiteDimensional⟩
  intro t
  obtain ⟨hQ_notMem, hQ_d, hP_d⟩ := hsol t
  have hrot_notMem : rotateAboutXiAxis φ (Q t) ∉ scaledSegment A := fun hmem ↦
    hQ_notMem ((rotateAboutXiAxis_mem_scaledSegment_iff A φ (Q t)).mp hmem)
  refine ⟨hrot_notMem, ?_, ?_⟩
  · exact (rotCLM.hasFDerivAt (x := Q t)).comp_hasDerivAt t hQ_d
  · refine ((rotCLM.hasFDerivAt (x := P t)).comp_hasDerivAt t hP_d).congr_deriv ?_
    have hsq_perp :
        rotateAboutXiAxis φ (Q t) 1 ^ 2 + rotateAboutXiAxis φ (Q t) 2 ^ 2 =
          Q t 1 ^ 2 + Q t 2 ^ 2 := by
      simp only [rotateAboutXiAxis_apply_one, rotateAboutXiAxis_apply_two]
      calc
        (Q t 1 * Real.cos φ - Q t 2 * Real.sin φ) ^ 2 +
            (Q t 1 * Real.sin φ + Q t 2 * Real.cos φ) ^ 2 =
            (Q t 1 ^ 2 + Q t 2 ^ 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
        _ = Q t 1 ^ 2 + Q t 2 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hs : scaledDistSum A (rotateAboutXiAxis φ (Q t)) = scaledDistSum A (Q t) := by
      rw [scaledDistSum_def, scaledDistSum_def, scaledDistRight_def, scaledDistRight_def,
        scaledDistLeft_def, scaledDistLeft_def, rotateAboutXiAxis_apply_zero]
      have h1 : (-1 + A + Q t 0) ^ 2 + rotateAboutXiAxis φ (Q t) 1 ^ 2 +
          rotateAboutXiAxis φ (Q t) 2 ^ 2 = (-1 + A + Q t 0) ^ 2 + Q t 1 ^ 2 + Q t 2 ^ 2 := by
        linarith
      have h2 : (1 + A + Q t 0) ^ 2 + rotateAboutXiAxis φ (Q t) 1 ^ 2 +
          rotateAboutXiAxis φ (Q t) 2 ^ 2 = (1 + A + Q t 0) ^ 2 + Q t 1 ^ 2 + Q t 2 ^ 2 := by
        linarith
      rw [h1, h2]
    have hd : scaledDistDiff A (rotateAboutXiAxis φ (Q t)) = scaledDistDiff A (Q t) := by
      rw [scaledDistDiff_def, scaledDistDiff_def, scaledDistRight_def, scaledDistRight_def,
        scaledDistLeft_def, scaledDistLeft_def, rotateAboutXiAxis_apply_zero]
      have h1 : (-1 + A + Q t 0) ^ 2 + rotateAboutXiAxis φ (Q t) 1 ^ 2 +
          rotateAboutXiAxis φ (Q t) 2 ^ 2 = (-1 + A + Q t 0) ^ 2 + Q t 1 ^ 2 + Q t 2 ^ 2 := by
        linarith
      have h2 : (1 + A + Q t 0) ^ 2 + rotateAboutXiAxis φ (Q t) 1 ^ 2 +
          rotateAboutXiAxis φ (Q t) 2 ^ 2 = (1 + A + Q t 0) ^ 2 + Q t 1 ^ 2 + Q t 2 ^ 2 := by
        linarith
      rw [h1, h2]
    ext i; fin_cases i
    · change rotateAboutXiAxis φ (-scaledSegmentPotentialGrad A (Q t)) 0 =
        -(scaledSegmentPotentialGrad A (rotateAboutXiAxis φ (Q t)) 0)
      rw [rotateAboutXiAxis_apply_zero, PiLp.neg_apply, scaledSegmentPotentialGrad_apply_zero,
        scaledSegmentPotentialGrad_apply_zero, hs, hd]
    · change rotateAboutXiAxis φ (-scaledSegmentPotentialGrad A (Q t)) 1 =
        -(scaledSegmentPotentialGrad A (rotateAboutXiAxis φ (Q t)) 1)
      rw [rotateAboutXiAxis_apply_one, PiLp.neg_apply, PiLp.neg_apply,
        scaledSegmentPotentialGrad_apply_one, scaledSegmentPotentialGrad_apply_two,
        scaledSegmentPotentialGrad_apply_one, rotateAboutXiAxis_apply_one, hs, hd]
      ring
    · change rotateAboutXiAxis φ (-scaledSegmentPotentialGrad A (Q t)) 2 =
        -(scaledSegmentPotentialGrad A (rotateAboutXiAxis φ (Q t)) 2)
      rw [rotateAboutXiAxis_apply_two, PiLp.neg_apply, PiLp.neg_apply,
        scaledSegmentPotentialGrad_apply_one, scaledSegmentPotentialGrad_apply_two,
        scaledSegmentPotentialGrad_apply_two, rotateAboutXiAxis_apply_two, hs, hd]
      ring

/-- Along any Cartesian solution, every linear combination $w(t) = a \eta(t) + b \zeta(t)$
satisfies the homogeneous linear second-order ODE
$\ddot{w}(t) = -\frac{16 (3 A d(t) + s(t))}{(s(t)^2 - 4)(s(t)^2 - d(t)^2)} w(t)$, explaining why
every plane containing the $\xi$-axis (and in particular the $\xi$-axis itself) is invariant. -/
theorem meridionalPlane_second_deriv {A : ℝ} {Q P : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsCartesianHamSolution A Q P) (a b t : ℝ) :
    HasDerivAt (fun τ ↦ a * P τ 1 + b * P τ 2)
      (-(16 * (3 * A * scaledDistDiff A (Q t) + scaledDistSum A (Q t)) /
          ((scaledDistSum A (Q t) ^ 2 - 4) *
            (scaledDistSum A (Q t) ^ 2 - scaledDistDiff A (Q t) ^ 2))) *
        (a * Q t 1 + b * Q t 2)) t := by
  obtain ⟨_, _, hP_d⟩ := hsol t
  have h1 : HasDerivAt (fun τ ↦ P τ 1) ((-scaledSegmentPotentialGrad A (Q t)) 1) t :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (P t) 1).comp_hasDerivAt t hP_d
  have h2 : HasDerivAt (fun τ ↦ P τ 2) ((-scaledSegmentPotentialGrad A (Q t)) 2) t :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (P t) 2).comp_hasDerivAt t hP_d
  refine ((h1.const_mul a).add (h2.const_mul b)).congr_deriv ?_
  simp only [PiLp.neg_apply, scaledSegmentPotentialGrad_apply_one,
    scaledSegmentPotentialGrad_apply_two]
  ring

/-! ### 3. Cylindrical Transformation, Cylindrical ODEs, and Non-Existence of Equilibria -/

/-- Cylindrical-to-Cartesian position map $(r, \theta, x) \mapsto (x, r \cos\theta, r \sin\theta)$
from eq. (11). -/
noncomputable def cylindricalPosToCart (r θ x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x, r * Real.cos θ, r * Real.sin θ]

@[simp, grind =]
theorem cylindricalPosToCart_apply_zero (r θ x : ℝ) :
    cylindricalPosToCart r θ x 0 = x :=
  rfl

@[simp, grind =]
theorem cylindricalPosToCart_apply_one (r θ x : ℝ) :
    cylindricalPosToCart r θ x 1 = r * Real.cos θ :=
  rfl

@[simp, grind =]
theorem cylindricalPosToCart_apply_two (r θ x : ℝ) :
    cylindricalPosToCart r θ x 2 = r * Real.sin θ :=
  rfl

/-- Canonical symplectic cylindrical-to-Cartesian momentum map
$(r, \theta, P_r, P_\theta, P_x) \mapsto
(P_x, P_r \cos\theta - (P_\theta / r) \sin\theta, P_r \sin\theta + (P_\theta / r) \cos\theta)$. -/
noncomputable def cylindricalMomToCart (r θ Pr Pθ Px : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Px, Pr * Real.cos θ - (Pθ / r) * Real.sin θ, Pr * Real.sin θ + (Pθ / r) * Real.cos θ]

@[simp, grind =]
theorem cylindricalMomToCart_apply_zero (r θ Pr Pθ Px : ℝ) :
    cylindricalMomToCart r θ Pr Pθ Px 0 = Px :=
  rfl

@[simp, grind =]
theorem cylindricalMomToCart_apply_one (r θ Pr Pθ Px : ℝ) :
    cylindricalMomToCart r θ Pr Pθ Px 1 = Pr * Real.cos θ - (Pθ / r) * Real.sin θ :=
  rfl

@[simp, grind =]
theorem cylindricalMomToCart_apply_two (r θ Pr Pθ Px : ℝ) :
    cylindricalMomToCart r θ Pr Pθ Px 2 = Pr * Real.sin θ + (Pθ / r) * Real.cos θ :=
  rfl

/-- Momentum formula printed in eq. (11) (lines 283–284) of the
preprint, with $\sin\theta$ and $\cos\theta$ swapped in $(p_\eta, p_\zeta)$. -/
noncomputable def paperCylindricalMomToCart (r θ Pr Pθ Px : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Px, (r * Pr * Real.sin θ + Pθ * Real.cos θ) / r,
    (r * Pr * Real.cos θ - Pθ * Real.sin θ) / r]

/-- Both `cylindricalMomToCart` and `paperCylindricalMomToCart` preserve the kinetic energy norm
squared $P_x^2 + P_r^2 + P_\theta^2 / r^2$. -/
theorem norm_sq_cylindricalMomToCart (r θ Pr Pθ Px : ℝ) :
    ‖cylindricalMomToCart r θ Pr Pθ Px‖ ^ 2 = Px ^ 2 + Pr ^ 2 + Pθ ^ 2 / r ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, cylindricalMomToCart_apply_zero,
    cylindricalMomToCart_apply_one, cylindricalMomToCart_apply_two]
  calc
    Px ^ 2 + (Pr * Real.cos θ - Pθ / r * Real.sin θ) ^ 2 +
        (Pr * Real.sin θ + Pθ / r * Real.cos θ) ^ 2 =
        Px ^ 2 + (Pr ^ 2 + (Pθ / r) ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = Px ^ 2 + Pr ^ 2 + Pθ ^ 2 / r ^ 2 := by
        rw [Real.cos_sq_add_sin_sq, mul_one, div_pow, add_assoc]

/-- The printed momentum formula `paperCylindricalMomToCart` gives the same squared norm. -/
theorem norm_sq_paperCylindricalMomToCart {r : ℝ} (hr : r ≠ 0) (θ Pr Pθ Px : ℝ) :
    ‖paperCylindricalMomToCart r θ Pr Pθ Px‖ ^ 2 = Px ^ 2 + Pr ^ 2 + Pθ ^ 2 / r ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [paperCylindricalMomToCart, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have h1 : (r * Pr * Real.sin θ + Pθ * Real.cos θ) / r =
      Pr * Real.sin θ + (Pθ / r) * Real.cos θ := by field_simp [hr]
  have h2 : (r * Pr * Real.cos θ - Pθ * Real.sin θ) / r =
      Pr * Real.cos θ - (Pθ / r) * Real.sin θ := by field_simp [hr]
  rw [h1, h2]
  calc
    Px ^ 2 + (Pr * Real.sin θ + Pθ / r * Real.cos θ) ^ 2 +
        (Pr * Real.cos θ - Pθ / r * Real.sin θ) ^ 2 =
        Px ^ 2 + (Pr ^ 2 + (Pθ / r) ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = Px ^ 2 + Pr ^ 2 + Pθ ^ 2 / r ^ 2 := by
        rw [Real.sin_sq_add_cos_sq, mul_one, div_pow, add_assoc]

/-- Counterexample showing that `paperCylindricalMomToCart` does not match $\dot{\eta}$ along
cylindrical trajectories: at $r = 1, \theta = 0, P_r = 1, P_\theta = 0$, $\dot{\eta} = 1$ whereas
`(paperCylindricalMomToCart 1 0 1 0 0) 1 = 0`. -/
theorem exists_paperCylindricalMomentum_ne_deriv :
    deriv (fun t : ℝ ↦ cylindricalPosToCart (1 + t) 0 0 1) 0 ≠
      paperCylindricalMomToCart 1 0 1 0 0 1 := by
  have hd : HasDerivAt (fun t : ℝ ↦ cylindricalPosToCart (1 + t) 0 0 1) 1 0 := by
    have hfun : (fun t : ℝ ↦ cylindricalPosToCart (1 + t) 0 0 1) = fun t : ℝ ↦ 1 + t := by
      ext t; simp [cylindricalPosToCart]
    rw [hfun]
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
  rw [hd.deriv]
  simp [paperCylindricalMomToCart]

/-- Cylindrical Hamiltonian function
$\mathcal{H}_{\mathrm{cyl}}(r, x, P_r, P_\theta, P_x; A) =
\frac{1}{2}(P_r^2 + P_x^2 + P_\theta^2 / r^2) + U(r, x; A)$
from Section 3 (lines 288–289). -/
noncomputable def cylindricalHamiltonian (A r x Pr Pθ Px : ℝ) : ℝ :=
  (1 / 2) * (Pr ^ 2 + Px ^ 2 + Pθ ^ 2 / r ^ 2) + cylindricalPotential A r x

/-- Definitional unfolding of `cylindricalHamiltonian`. -/
theorem cylindricalHamiltonian_def (A r x Pr Pθ Px : ℝ) :
    cylindricalHamiltonian A r x Pr Pθ Px =
      (1 / 2) * (Pr ^ 2 + Px ^ 2 + Pθ ^ 2 / r ^ 2) + cylindricalPotential A r x :=
  rfl

/-- Pullback identity $\mathcal{H}(Q(r, \theta, x), P(r, \theta, P_r, P_\theta, P_x); A) =
\mathcal{H}_{\mathrm{cyl}}(r, x, P_r, P_\theta, P_x; A)$. -/
theorem scaledHamiltonian_cylindrical (A r θ x Pr Pθ Px : ℝ) :
    scaledHamiltonian A (cylindricalPosToCart r θ x) (cylindricalMomToCart r θ Pr Pθ Px) =
      cylindricalHamiltonian A r x Pr Pθ Px := by
  rw [scaledHamiltonian_def, cylindricalHamiltonian_def,
    norm_sq_cylindricalMomToCart, cylindricalPosToCart, scaledSegmentPotential_cylindrical]
  ring

/-- A smooth trajectory $t \mapsto (r(t), \theta(t), x(t), P_r(t), P_\theta(t), P_x(t))$ with
$r(t) > 0$ solves the full 6D cylindrical Hamiltonian system
(Section 3, eq. (12)). -/
def IsCylindricalHamSolution (A : ℝ) (r θ x Pr Pθ Px : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    let s := cylindricalDistSum A (r t) (x t)
    let d := cylindricalDistDiff A (r t) (x t)
    0 < r t ∧
      HasDerivAt r (Pr t) t ∧
      HasDerivAt θ (Pθ t / r t ^ 2) t ∧
      HasDerivAt x (Px t) t ∧
      HasDerivAt Pr
        (Pθ t ^ 2 / r t ^ 3 - 16 * r t * (3 * A * d + s) / ((s ^ 2 - 4) * (s ^ 2 - d ^ 2))) t ∧
      HasDerivAt Pθ 0 t ∧
      HasDerivAt Px
        (4 * (d + 3 * A * s) / (s ^ 2 - d ^ 2) - 3 * A * Real.log ((s + 2) / (s - 2))) t

/-- Every solution of the cylindrical Hamiltonian system
(Section 3, eq. (12)) maps under the canonical cylindrical
transformation to a solution of the Cartesian Hamiltonian system (Section 3, eq. (10)). -/
theorem isCartesianHamSolution_of_isCylindricalHamSolution {A : ℝ}
    {r θ x Pr Pθ Px : ℝ → ℝ} (hsol : IsCylindricalHamSolution A r θ x Pr Pθ Px) :
    IsCartesianHamSolution A
      (fun t ↦ cylindricalPosToCart (r t) (θ t) (x t))
      (fun t ↦ cylindricalMomToCart (r t) (θ t) (Pr t) (Pθ t) (Px t)) := by
  intro t
  obtain ⟨hr_pos, hr_d, hθ_d, hx_d, hPr_d, hPθ_d, hPx_d⟩ := hsol t
  have hr_ne : r t ≠ 0 := hr_pos.ne'
  have hQ_notMem : cylindricalPosToCart (r t) (θ t) (x t) ∉ scaledSegment A := by
    intro hmem
    have h1 := hmem.2.1
    have h2 := hmem.2.2
    simp only [cylindricalPosToCart_apply_one, cylindricalPosToCart_apply_two, mul_eq_zero,
      hr_ne, false_or] at h1 h2
    have hcs := Real.cos_sq_add_sin_sq (θ t)
    rw [h1, h2] at hcs
    norm_num at hcs
  have hcos_d : HasDerivAt (fun τ ↦ Real.cos (θ τ)) (-Real.sin (θ t) * (Pθ t / r t ^ 2)) t :=
    (Real.hasDerivAt_cos (θ t)).comp t hθ_d
  have hsin_d : HasDerivAt (fun τ ↦ Real.sin (θ τ)) (Real.cos (θ t) * (Pθ t / r t ^ 2)) t :=
    (Real.hasDerivAt_sin (θ t)).comp t hθ_d
  refine ⟨hQ_notMem, ?_, ?_⟩
  · have h1 : HasDerivAt (fun τ ↦ r τ * Real.cos (θ τ))
        (Pr t * Real.cos (θ t) - (Pθ t / r t) * Real.sin (θ t)) t := by
      refine (hr_d.mul hcos_d).congr_deriv ?_
      field_simp [hr_ne]
      ring
    have h2 : HasDerivAt (fun τ ↦ r τ * Real.sin (θ τ))
        (Pr t * Real.sin (θ t) + (Pθ t / r t) * Real.cos (θ t)) t := by
      refine (hr_d.mul hsin_d).congr_deriv ?_
      field_simp [hr_ne]
    exact hasDerivAt_vec3 hx_d h1 h2
  · have hq_d : HasDerivAt (fun τ ↦ Pθ τ / r τ)
        ((0 * r t - Pθ t * Pr t) / r t ^ 2) t := hPθ_d.div hr_d hr_ne
    have hs_eq : scaledDistSum A (cylindricalPosToCart (r t) (θ t) (x t)) =
        cylindricalDistSum A (r t) (x t) :=
      scaledDistSum_cylindrical A (r t) (θ t) (x t)
    have hd_eq : scaledDistDiff A (cylindricalPosToCart (r t) (θ t) (x t)) =
        cylindricalDistDiff A (r t) (x t) :=
      scaledDistDiff_cylindrical A (r t) (θ t) (x t)
    set s := cylindricalDistSum A (r t) (x t)
    set d := cylindricalDistDiff A (r t) (x t)
    set F_r : ℝ := 16 * r t * (3 * A * d + s) / ((s ^ 2 - 4) * (s ^ 2 - d ^ 2))
    have h1 : HasDerivAt (fun τ ↦ Pr τ * Real.cos (θ τ) - (Pθ τ / r τ) * Real.sin (θ τ))
        (-F_r * Real.cos (θ t)) t := by
      refine ((hPr_d.mul hcos_d).sub (hq_d.mul hsin_d)).congr_deriv ?_
      dsimp only [F_r]
      field_simp [hr_ne]
      ring
    have h2 : HasDerivAt (fun τ ↦ Pr τ * Real.sin (θ τ) + (Pθ τ / r τ) * Real.cos (θ τ))
        (-F_r * Real.sin (θ t)) t := by
      refine ((hPr_d.mul hsin_d).add (hq_d.mul hcos_d)).congr_deriv ?_
      dsimp only [F_r]
      field_simp [hr_ne]
      ring
    refine (hasDerivAt_vec3 hPx_d h1 h2).congr_deriv ?_
    ext i; fin_cases i
    · change 4 * (d + 3 * A * s) / (s ^ 2 - d ^ 2) - 3 * A * Real.log ((s + 2) / (s - 2)) =
        -(scaledSegmentPotentialGrad A (cylindricalPosToCart (r t) (θ t) (x t)) 0)
      rw [scaledSegmentPotentialGrad_apply_zero, hs_eq, hd_eq]
      ring
    · change -F_r * Real.cos (θ t) =
        -(scaledSegmentPotentialGrad A (cylindricalPosToCart (r t) (θ t) (x t)) 1)
      rw [scaledSegmentPotentialGrad_apply_one, cylindricalPosToCart_apply_one, hs_eq, hd_eq]
      dsimp only [F_r]
      ring
    · change -F_r * Real.sin (θ t) =
        -(scaledSegmentPotentialGrad A (cylindricalPosToCart (r t) (θ t) (x t)) 2)
      rw [scaledSegmentPotentialGrad_apply_two, cylindricalPosToCart_apply_two, hs_eq, hd_eq]
      dsimp only [F_r]
      ring

/-- Conservation of polar angular momentum $P_\theta$ along every cylindrical solution. -/
theorem cylindrical_angMom_const {A : ℝ} {r θ x Pr Pθ Px : ℝ → ℝ}
    (hsol : IsCylindricalHamSolution A r θ x Pr Pθ Px) (t : ℝ) :
    Pθ t = Pθ 0 :=
  eq_zero_val_of_hasDerivAt_zero (fun s ↦ (hsol s).2.2.2.2.2.1) t

/-- Conservation of the cylindrical Hamiltonian $\mathcal{H}_{\mathrm{cyl}}$ along every
cylindrical solution. -/
theorem cylindricalHamiltonian_const {A : ℝ} {r θ x Pr Pθ Px : ℝ → ℝ}
    (hsol : IsCylindricalHamSolution A r θ x Pr Pθ Px) (t : ℝ) :
    cylindricalHamiltonian A (r t) (x t) (Pr t) (Pθ t) (Px t) =
      cylindricalHamiltonian A (r 0) (x 0) (Pr 0) (Pθ 0) (Px 0) := by
  have hcart := isCartesianHamSolution_of_isCylindricalHamSolution hsol
  rw [← scaledHamiltonian_cylindrical, ← scaledHamiltonian_cylindrical]
  exact scaledHamiltonian_const_of_isCartesianHamSolution hcart t

/-- **Proposition 3.2**: For every linear density parameter
$A \in [-1/3, 1/3]$, the full cylindrical Hamiltonian system
(Section 3, eq. (12)) has no equilibria on $r > 0$. -/
theorem not_isCylindricalEquilibrium {A r x Pr Pθ Px : ℝ}
    (hA : A ∈ Set.Icc (-(1 / 3)) (1 / 3)) (hr : 0 < r) :
    let s := cylindricalDistSum A r x
    let d := cylindricalDistDiff A r x
    ¬ (Pr = 0 ∧ Pθ / r ^ 2 = 0 ∧ Px = 0 ∧
      Pθ ^ 2 / r ^ 3 - 16 * r * (3 * A * d + s) / ((s ^ 2 - 4) * (s ^ 2 - d ^ 2)) = 0 ∧
      (4 * (d + 3 * A * s) / (s ^ 2 - d ^ 2) - 3 * A * Real.log ((s + 2) / (s - 2)) = 0)) := by
  dsimp only
  set s := cylindricalDistSum A r x
  set d := cylindricalDistDiff A r x
  rintro ⟨_, hθ_eq, _, hPr_eq, _⟩
  have hPθ : Pθ = 0 := (div_eq_zero_iff.mp hθ_eq).resolve_right (pow_ne_zero 2 hr.ne')
  have hs_gt : 2 < s := two_lt_cylindricalDistSum_of_pos hr
  have hd_mem : d ∈ Set.Ioo (-2) 2 := cylindricalDistDiff_mem_Ioo_of_pos hr
  have h3Ad_s_pos : 0 < 3 * A * d + s := by
    have hAd : -2 ≤ 3 * A * d := by nlinarith [hA.1, hA.2, hd_mem.1, hd_mem.2]
    linarith
  have hs2_pos : 0 < s ^ 2 - 4 := by nlinarith
  have hsd_pos : 0 < s ^ 2 - d ^ 2 := cylindricalDistSum_sq_sub_cylindricalDistDiff_sq_pos hr.ne'
  have hnum_pos : 0 < 16 * r * (3 * A * d + s) := by positivity
  have hden_pos : 0 < (s ^ 2 - 4) * (s ^ 2 - d ^ 2) := by positivity
  rw [hPθ, zero_pow (by norm_num), zero_div, zero_sub, neg_eq_zero] at hPr_eq
  exact (div_ne_zero hnum_pos.ne' hden_pos.ne') hPr_eq

end Papers.arxiv_2411_14240

end
