module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiaki Fujiwara, Ernesto Pérez-Chavela,
   Shuqiang Zhu, "Equivalence of Rigid Motions and Relative Equilibria in the N-Body Problem on
   the Two-Sphere", arXiv:2409.16545v2, https://arxiv.org/abs/2409.16545. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16545.Setting

import PaperLib.Dynamics.RigidBody.EulerAngles

/-!
# Asymmetric Case for Rigid Motions on $\mathbb{S}^2$

Formalization of Section 5 of T. Fujiwara, E. Pérez-Chavela, and S. Q. Zhu,
*Equivalence of Rigid Motions and Relative Equilibria in the $N$-Body Problem on the
Two-Sphere* (`20250309Rigid-motion-revisionEPCTF.tex`):

1. **Boundary and middle-axis stationary cases (Proposition 5)**: for strictly increasing positive
   principal moments $0 < I_0 < I_1 < I_2$, any principal-axis Euler solution satisfying
   $|C(\Omega(0))|^2 = I_0 (2K(\Omega(0)))$, $|C(\Omega(0))|^2 = I_2 (2K(\Omega(0)))$, or both
   $|C(\Omega(0))|^2 = I_1 (2K(\Omega(0)))$ and $I_1 \Omega_1(0)^2 = 2K(\Omega(0))$ has constant
   angular velocity $\Omega(t) = \Omega(0)$.
2. **Modulus monotonicity (Eq. (25))**: strict anti-monotonicity `strictAntiOn_ellipticModulusSq`
   of $k^2 = \mathrm{ellipticModulusSq}(I, 2K, |C|^2)$ on $(I_0 (2K), \infty)$ (complementing
   `Dynamics.ellipticModulusSq_lt_one_iff`, `Dynamics.ellipticModulusSq_eq_one_iff`, and
   `Dynamics.one_lt_ellipticModulusSq_iff`).
3. **Non-separatrix impossible case (Proposition 6, Lemma 1)**: under $0 < I_0 < I_1 < I_2$, the
   non-separatrix interior regime $I_0 (2K) < |C|^2 < I_2 (2K)$ with $|C|^2 \ne I_1 (2K)$ cannot
   satisfy time-independent single-particle torque equations
   (`not_nonseparatrix_of_asymmetric_body`) and therefore cannot arise from any positive-mass
   spherical rigid motion with $\mathrm{SO}(3)$-invariant potential $U$ on an open domain $D$
   (`not_nonseparatrix_of_asymmetric_spherical`, without assuming `Q ∈ D`).
4. **Separatrix impossible case (Proposition 7, Lemma 2)**: the non-stationary separatrix regime
   $|C|^2 = I_1 (2K)$ with $I_1 \Omega_1(0)^2 \ne 2K$ likewise cannot satisfy time-independent
   single-particle torque equations (`not_separatrix_of_asymmetric_body`) and cannot arise from any
   positive-mass spherical rigid motion (`not_separatrix_of_asymmetric_spherical`, without assuming
   `Q ∈ D`).
5. **Combined asymmetric rigidity**: combining
   `Dynamics.kineticEnergy_mul_le_normSq_angularMomentum` with the boundary and impossibility
   results proves that every asymmetric spherical rigid motion has constant body angular velocity
   (`const_of_isPrincipalEulerSolution_asymmetric_body`,
   `const_bodyAngularVel_of_asymmetric_spherical`) and is a relative equilibrium.
6. **Nontrivial witnesses**: an active planar asymmetric relative equilibrium about the $z$-axis
   with $0 < I_0 < I_1 < I_2$, together with negative witnesses showing that neither the
   $k^2 = 25 / 39$ non-separatrix curve nor the $k^2 = 1$ separatrix curve can arise from any
   positive-mass spherical rigid motion.

## Main declarations

- **Boundary cases & modulus monotonicity**: `const_bodyAngularVel_of_asymmetric_low`,
  `const_bodyAngularVel_of_asymmetric_high`, `const_bodyAngularVel_of_asymmetric_mid_stationary`,
  `const_bodyAngularVel_of_asymmetric_boundary`, `strictAntiOn_ellipticModulusSq`
  (in `Papers.arxiv_2409_16545`).
- **Body-frame & spherical impossibility & combined rigidity**:
  `not_nonseparatrix_of_asymmetric_body`, `not_separatrix_of_asymmetric_body`,
  `const_of_isPrincipalEulerSolution_asymmetric_body`,
  `not_nonseparatrix_of_asymmetric_spherical`, `not_separatrix_of_asymmetric_spherical`,
  `const_bodyAngularVel_of_asymmetric_spherical`.
- **Witnesses**: `exists_asymmetric_stationary_relativeEquilibrium`,
  `not_sphericalNBodySolution_nonseparatrix_witness`,
  `not_sphericalNBodySolution_separatrix_witness`.

## Source correspondence

From `20250309Rigid-motion-revisionEPCTF.tex` (lines 706–977):
- Section 5, Proposition 5:
  `const_bodyAngularVel_of_asymmetric_low`, `const_bodyAngularVel_of_asymmetric_high`,
  `const_bodyAngularVel_of_asymmetric_mid_stationary`,
  `const_bodyAngularVel_of_asymmetric_boundary`.
- Eq. (25): `strictAntiOn_ellipticModulusSq`.
- Section 5.1, Proposition 6, Lemma 1:
  `not_nonseparatrix_of_asymmetric_body`, `not_nonseparatrix_of_asymmetric_spherical`.
- Section 5.2, Proposition 7, Lemma 2:
  `not_separatrix_of_asymmetric_body`, `not_separatrix_of_asymmetric_spherical`.
- Combined section conclusion for $0 < I_0 < I_1 < I_2$:
  `const_of_isPrincipalEulerSolution_asymmetric_body`,
  `const_bodyAngularVel_of_asymmetric_spherical`.

## Formalization notes

- In the proof of Proposition 7 (lines 904–957), the source takes positive square roots in Eqs.
  (28)–(29) and the $2 \times 2$ separatrix linear system without the sign factor
  $\sigma = \mathrm{sgn}(\Omega_0(0)\,\Omega_2(0)) \in \{-1, 1\}$. Here
  `Dynamics.separatrix_mul_zero_one`, `Dynamics.separatrix_mul_two_zero`, and
  `Dynamics.eulerSeparatrixMatrix` retain $\sigma$ explicitly, and the determinant identity
  $\det M(I, \sigma) = \frac{2 I_1 (I_0 - I_2)^2 (I_0 - I_1 + I_2)}{I_0 I_2} > 0$ depends only on
  $\sigma^2 = 1$, so the proposition holds across both sign branches.
-/

public section

namespace Papers.arxiv_2409_16545

open Dynamics Matrix
open scoped Matrix

/-! ### 1. Boundary cases and modulus monotonicity -/

section BoundaryCases

/-- Lower-endpoint asymmetric rigidity: for $0 < I_0 < I_1 < I_2$, any principal-axis Euler
solution with $|C(\Omega(0))|^2 = I_0 (2K(\Omega(0)))$ has constant angular velocity. -/
theorem const_bodyAngularVel_of_asymmetric_low {I : Fin 3 → ℝ} {Ω : ℝ → Fin 3 → ℝ}
    (hsol : IsPrincipalEulerSolution I Ω) (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (heq : angularMomentumNormSq I (Ω 0) = I 0 * rotKineticEnergyTwo I (Ω 0)) :
    ∀ t : ℝ, Ω t = Ω 0 := fun t ↦
  (eq_const_zero_of_normSq_eq_mul_zero hsol h0 h01 h12 heq t).trans
    (eq_const_zero_of_normSq_eq_mul_zero hsol h0 h01 h12 heq 0).symm

/-- Upper-endpoint asymmetric rigidity: for $0 < I_0 < I_1 < I_2$, any principal-axis Euler
solution with $|C(\Omega(0))|^2 = I_2 (2K(\Omega(0)))$ has constant angular velocity. -/
theorem const_bodyAngularVel_of_asymmetric_high {I : Fin 3 → ℝ} {Ω : ℝ → Fin 3 → ℝ}
    (hsol : IsPrincipalEulerSolution I Ω) (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (heq : angularMomentumNormSq I (Ω 0) = I 2 * rotKineticEnergyTwo I (Ω 0)) :
    ∀ t : ℝ, Ω t = Ω 0 := fun t ↦
  (eq_const_two_of_normSq_eq_mul_two hsol h0 h01 h12 heq t).trans
    (eq_const_two_of_normSq_eq_mul_two hsol h0 h01 h12 heq 0).symm

/-- Middle-axis stationary asymmetric rigidity: for $0 < I_0 < I_1 < I_2$, any principal-axis
Euler solution with $|C(\Omega(0))|^2 = I_1 (2K(\Omega(0)))$ and
$I_1 \Omega_1(0)^2 = 2K(\Omega(0))$ has constant angular velocity. -/
theorem const_bodyAngularVel_of_asymmetric_mid_stationary {I : Fin 3 → ℝ} {Ω : ℝ → Fin 3 → ℝ}
    (hsol : IsPrincipalEulerSolution I Ω) (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (heqC : angularMomentumNormSq I (Ω 0) = I 1 * rotKineticEnergyTwo I (Ω 0))
    (heqK : I 1 * Ω 0 1 ^ 2 = rotKineticEnergyTwo I (Ω 0)) :
    ∀ t : ℝ, Ω t = Ω 0 := by
  have h2 : 0 < I 2 := h0.trans (h01.trans h12)
  have hC' := heqC
  rw [angularMomentumNormSq_apply, rotKineticEnergyTwo_apply] at hC'
  have hK' := heqK.symm
  rw [rotKineticEnergyTwo_apply] at hK'
  obtain ⟨hΩ0, hΩ2⟩ := eq_zero_of_normSq_angularMomentum_eq_mul_one h0.ne' h2.ne' hC' hK'
  have hc : IsPrincipalEulerSolution I (fun _ ↦ Ω 0) := fun s ↦ by
    have hf : eulerField I (Ω 0) = 0 := by ext i; fin_cases i <;> simp [hΩ0, hΩ2]
    dsimp only
    rw [hf]
    exact hasDerivAt_const s (Ω 0)
  exact fun t ↦ eq_of_isPrincipalEulerSolution_eq_at hsol hc (t₀ := 0) rfl t

/-- Combined boundary and middle-axis stationary asymmetric rigidity for
$0 < I_0 < I_1 < I_2$. -/
theorem const_bodyAngularVel_of_asymmetric_boundary {I : Fin 3 → ℝ} {Ω : ℝ → Fin 3 → ℝ}
    (hsol : IsPrincipalEulerSolution I Ω) (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hcase :
      angularMomentumNormSq I (Ω 0) = I 0 * rotKineticEnergyTwo I (Ω 0) ∨
      angularMomentumNormSq I (Ω 0) = I 2 * rotKineticEnergyTwo I (Ω 0) ∨
      (angularMomentumNormSq I (Ω 0) = I 1 * rotKineticEnergyTwo I (Ω 0) ∧
        I 1 * Ω 0 1 ^ 2 = rotKineticEnergyTwo I (Ω 0))) :
    ∀ t : ℝ, Ω t = Ω 0 := by
  rcases hcase with hlow | hhigh | ⟨hmidC, hmidK⟩
  · exact const_bodyAngularVel_of_asymmetric_low hsol h0 h01 h12 hlow
  · exact const_bodyAngularVel_of_asymmetric_high hsol h0 h01 h12 hhigh
  · exact const_bodyAngularVel_of_asymmetric_mid_stationary hsol h0 h01 h12 hmidC hmidK

/-- Strict anti-monotonicity of $k^2 = \mathrm{ellipticModulusSq}(I, 2K, \cdot)$ as a function
of $|C|^2 > I_0 (2K)$ for $I_0 < I_1 < I_2$ and $2K > 0$. -/
theorem strictAntiOn_ellipticModulusSq {I : Fin 3 → ℝ} {twoK : ℝ}
    (h01 : I 0 < I 1) (h12 : I 1 < I 2) (hK : 0 < twoK) :
    StrictAntiOn (ellipticModulusSq I twoK) (Set.Ioi (I 0 * twoK)) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hs₁' : 0 < s₁ - I 0 * twoK := sub_pos.mpr hs₁
  have hs₂' : 0 < s₂ - I 0 * twoK := sub_pos.mpr hs₂
  have hsub_lt : s₁ - I 0 * twoK < s₂ - I 0 * twoK := sub_lt_sub_right hlt _
  have hid : ∀ s : ℝ, s ≠ I 0 * twoK →
      ellipticModulusSq I twoK s =
        ((I 1 - I 0) / (I 2 - I 1)) * (((I 2 - I 0) * twoK) / (s - I 0 * twoK) - 1) :=
    fun s hs ↦ by
      rw [ellipticModulusSq_apply]
      have hne : s - I 0 * twoK ≠ 0 := sub_ne_zero.mpr hs
      have h12ne : I 2 - I 1 ≠ 0 := (sub_pos.mpr h12).ne'
      field_simp [hne, h12ne]
      ring
  rw [hid s₁ hs₁.ne', hid s₂ hs₂.ne']
  have hpref_pos : 0 < (I 1 - I 0) / (I 2 - I 1) := div_pos (sub_pos.mpr h01) (sub_pos.mpr h12)
  have hnum_pos : 0 < (I 2 - I 0) * twoK := mul_pos (sub_pos.mpr (h01.trans h12)) hK
  have hdiv_lt : ((I 2 - I 0) * twoK) / (s₂ - I 0 * twoK) <
      ((I 2 - I 0) * twoK) / (s₁ - I 0 * twoK) :=
    div_lt_div_of_pos_left hnum_pos hs₁' hsub_lt
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hdiv_lt 1) hpref_pos

end BoundaryCases

/-! ### 2. Impossibility of non-separatrix and separatrix regimes -/

section ImpossibleRegimes

private lemma bodyParticle_eulerSubst_coord_eq_zero {Q v : Fin 3 → ℝ} {I : Fin 3 → ℝ}
    {Ω : ℝ → Fin 3 → ℝ} (hPrinc : IsPrincipalEulerSolution I Ω)
    (h0 : I 0 ≠ 0) (h1 : I 1 ≠ 0) (h2 : I 2 ≠ 0) (h02 : I 0 ≠ I 2)
    (hv : ∀ t : ℝ, Q ⨯₃ (eulerField I (Ω t) ⨯₃ Q) + Ω t ⨯₃ (Q ⨯₃ (Ω t ⨯₃ Q)) = v)
    (a : Fin 3) (t : ℝ) :
    coefXY I Q a * (Ω t 0 * Ω t 1) +
      coefYZ I Q a * (Ω t 1 * Ω t 2) +
      coefZX I Q a * (Ω t 2 * Ω t 0) +
      coefYY I Q a * Ω t 1 ^ 2 +
      (coefConst I (rotKineticEnergyTwo I (Ω 0)) (angularMomentumNormSq I (Ω 0)) Q a -
        v a) = 0 := by
  have hK := hPrinc.rotKineticEnergyTwo_const h0 h1 h2 t 0
  have hC := hPrinc.angularMomentumNormSq_const h0 h1 h2 t 0
  have hcomb := bodyParticle_eulerSubst_eq_coef_linearComb h0 h1 h2 h02 hK hC (Q := Q)
  have htorque := hv t
  rw [hcomb] at htorque
  have ha := congrFun htorque a
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha
  linarith

private lemma eq_zero_of_coefXY_two_eq_zero_of_coefYY_two_eq_zero {I Q : Fin 3 → ℝ}
    (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hxy : coefXY I Q 2 = 0) (hyy : coefYY I Q 2 = 0) :
    Q 0 = 0 ∧ Q 1 = 0 := by
  have h1 : 0 < I 1 := h0.trans h01
  have h2 : 0 < I 2 := h1.trans h12
  have h02_neg : I 0 - I 2 < 0 := sub_neg.mpr (h01.trans h12)
  have h12_neg : I 1 - I 2 < 0 := sub_neg.mpr h12
  have hden_neg : I 0 * (I 0 - I 2) < 0 := mul_neg_of_pos_of_neg h0 h02_neg
  have hnum_neg : I 1 * (I 1 - I 2) < 0 := mul_neg_of_pos_of_neg h1 h12_neg
  have hpref_pos : 0 < 1 + (I 1 * (I 1 - I 2)) / (I 0 * (I 0 - I 2)) :=
    add_pos one_pos (div_pos_of_neg_of_neg hnum_neg hden_neg)
  have hyy' : (1 + (I 1 * (I 1 - I 2)) / (I 0 * (I 0 - I 2))) * (Q 0 * Q 1) = 0 := by
    simpa only [coefYY_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using hyy
  have hprod : Q 0 * Q 1 = 0 := (mul_eq_zero.mp hyy').resolve_left hpref_pos.ne'
  rcases mul_eq_zero.mp hprod with hq0 | hq1
  · refine ⟨hq0, ?_⟩
    have hxy' : ((I 0 - I 1 - I 2) / I 2) * Q 1 ^ 2 = 0 := by
      have hx : (Q 0 ^ 2 - Q 1 ^ 2) + ((I 0 - I 1) / I 2) * (Q 0 ^ 2 + Q 1 ^ 2) = 0 := by
        simpa only [coefXY_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using hxy
      rw [hq0] at hx
      have heq : (0 ^ 2 - Q 1 ^ 2) + ((I 0 - I 1) / I 2) * (0 ^ 2 + Q 1 ^ 2) =
          ((I 0 - I 1 - I 2) / I 2) * Q 1 ^ 2 := by
        field_simp [h2.ne']; ring
      rwa [← heq]
    have hcoeff_ne : (I 0 - I 1 - I 2) / I 2 ≠ 0 :=
      (div_neg_of_neg_of_pos (by linarith) h2).ne
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hxy').resolve_left hcoeff_ne)
  · refine ⟨?_, hq1⟩
    have hxy' : ((I 0 - I 1 + I 2) / I 2) * Q 0 ^ 2 = 0 := by
      have hx : (Q 0 ^ 2 - Q 1 ^ 2) + ((I 0 - I 1) / I 2) * (Q 0 ^ 2 + Q 1 ^ 2) = 0 := by
        simpa only [coefXY_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using hxy
      rw [hq1] at hx
      have heq : (Q 0 ^ 2 - 0 ^ 2) + ((I 0 - I 1) / I 2) * (Q 0 ^ 2 + 0 ^ 2) =
          ((I 0 - I 1 + I 2) / I 2) * Q 0 ^ 2 := by
        field_simp [h2.ne']; ring
      rwa [← heq]
    have hcoeff_ne : (I 0 - I 1 + I 2) / I 2 ≠ 0 :=
      (div_pos (by linarith) h2).ne'
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hxy').resolve_left hcoeff_ne)

/-- Body-frame impossibility of the asymmetric non-separatrix regime: for
$0 < I_0 < I_1 < I_2$, $I_0 (2K) < |C|^2 < I_2 (2K)$, and $|C|^2 \ne I_1 (2K)$, no principal-axis
Euler solution with `inertiaTensor m Q = diagonal I` can satisfy time-independent single-particle
torque equations. -/
theorem not_nonseparatrix_of_asymmetric_body {ι : Type*} [Fintype ι]
    {m : ι → ℝ} {Q : ι → Fin 3 → ℝ} {I : Fin 3 → ℝ} {Ω : ℝ → Fin 3 → ℝ}
    {v : ι → Fin 3 → ℝ} (hdiag : inertiaTensor m Q = Matrix.diagonal I)
    (hPrinc : IsPrincipalEulerSolution I Ω)
    (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hlow : I 0 * rotKineticEnergyTwo I (Ω 0) < angularMomentumNormSq I (Ω 0))
    (hhigh : angularMomentumNormSq I (Ω 0) < I 2 * rotKineticEnergyTwo I (Ω 0))
    (hneC : angularMomentumNormSq I (Ω 0) ≠ I 1 * rotKineticEnergyTwo I (Ω 0))
    (hv : ∀ t i, Q i ⨯₃ (eulerField I (Ω t) ⨯₃ Q i) + Ω t ⨯₃ (Q i ⨯₃ (Ω t ⨯₃ Q i)) = v i) :
    False := by
  have h1 : 0 < I 1 := h0.trans h01
  have h2 : 0 < I 2 := h1.trans h12
  have h02 : I 0 ≠ I 2 := (h01.trans h12).ne
  obtain ⟨i, hi_nz⟩ := exists_coord_zero_or_one_ne_zero_of_two_pos hdiag h2
  have hlin : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      coefXY I (Q i) 2 * (Ω t 0 * Ω t 1) +
        coefYZ I (Q i) 2 * (Ω t 1 * Ω t 2) +
        coefZX I (Q i) 2 * (Ω t 2 * Ω t 0) +
        coefYY I (Q i) 2 * Ω t 1 ^ 2 +
        (coefConst I (rotKineticEnergyTwo I (Ω 0)) (angularMomentumNormSq I (Ω 0)) (Q i) 2 -
          v i 2) = 0 :=
    fun t _ ↦ bodyParticle_eulerSubst_coord_eq_zero hPrinc h0.ne' h1.ne' h2.ne' h02
      (fun s ↦ hv s i) 2 t
  obtain ⟨hxy, _, _, hyy, _⟩ :=
    linearIndependent_asymmetric_euler_modes hPrinc h0 h01 h12 hlow hhigh hneC zero_lt_one hlin
  obtain ⟨hi0, hi1⟩ := eq_zero_of_coefXY_two_eq_zero_of_coefYY_two_eq_zero h0 h01 h12 hxy hyy
  exact hi_nz.elim (fun h ↦ h hi0) (fun h ↦ h hi1)

/-- Impossibility of the asymmetric non-separatrix regime: for $0 < I_0 < I_1 < I_2$,
$I_0 (2K) < |C|^2 < I_2 (2K)$, and $|C|^2 \ne I_1 (2K)$, no positive-mass spherical rigid motion
with $\mathrm{SO}(3)$-invariant potential $U$ on open $D$ can realize the Euler solution. -/
theorem not_nonseparatrix_of_asymmetric_spherical {ι : Type*} [Fintype ι]
    {m r : ι → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRd : ∀ t a b, HasDerivAt (fun s ↦ R s a b) (R' t a b) t)
    {Ω : ℝ → Fin 3 → ℝ} (hΩ : ∀ t, Ω t = bodyAngularVel (R t) (R' t))
    {Q : ι → Fin 3 → ℝ}
    (hq_sol : IsSphericalNBodySolution m r D U (fun t i ↦ R t *ᵥ Q i))
    {I : Fin 3 → ℝ} (hdiag : inertiaTensor m Q = Matrix.diagonal I)
    (hPrinc : IsPrincipalEulerSolution I Ω)
    (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hlow : I 0 * rotKineticEnergyTwo I (Ω 0) < angularMomentumNormSq I (Ω 0))
    (hhigh : angularMomentumNormSq I (Ω 0) < I 2 * rotKineticEnergyTwo I (Ω 0))
    (hneC : angularMomentumNormSq I (Ω 0) ≠ I 1 * rotKineticEnergyTwo I (Ω 0)) :
    False := by
  obtain ⟨v, hv⟩ := exists_bodyParticle_const_torque_of_frame hm hD hinv hSO hRd hΩ hPrinc hq_sol
  exact not_nonseparatrix_of_asymmetric_body hdiag hPrinc h0 h01 h12 hlow hhigh hneC hv

private lemma separatrix_coord_coeff_eq_zero {Q v : Fin 3 → ℝ} {I : Fin 3 → ℝ}
    {Ω : ℝ → Fin 3 → ℝ} (hPrinc : IsPrincipalEulerSolution I Ω)
    (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (heqC : angularMomentumNormSq I (Ω 0) = I 1 * rotKineticEnergyTwo I (Ω 0))
    (hneK : I 1 * Ω 0 1 ^ 2 ≠ rotKineticEnergyTwo I (Ω 0))
    (hv : ∀ t : ℝ, Q ⨯₃ (eulerField I (Ω t) ⨯₃ Q) + Ω t ⨯₃ (Q ⨯₃ (Ω t ⨯₃ Q)) = v)
    (a : Fin 3) :
    let σ : ℝ := if 0 ≤ Ω 0 0 * Ω 0 2 then 1 else -1
    σ ^ 2 = 1 ∧
      σ * Real.sqrt ((I 2 * (I 2 - I 1)) / (I 0 * (I 1 - I 0))) * coefXY I Q a +
        coefYZ I Q a = 0 ∧
      coefYY I Q a -
        σ * (eulerSeparatrixAlpha I / (I 2 - I 0)) * I 1 * coefZX I Q a = 0 := by
  intro σ
  have h1 : 0 < I 1 := h0.trans h01
  have h2 : 0 < I 2 := h1.trans h12
  have h02 : I 0 ≠ I 2 := (h01.trans h12).ne
  have hσ : σ ^ 2 = 1 := (separatrix_mul_zero_one hPrinc h0 h01 h12 heqC hneK 0).1
  have hlin : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (σ * Real.sqrt ((I 2 * (I 2 - I 1)) / (I 0 * (I 1 - I 0))) * coefXY I Q a +
          coefYZ I Q a) * (Ω t 1 * Ω t 2) +
        (coefYY I Q a -
          σ * (eulerSeparatrixAlpha I / (I 2 - I 0)) * I 1 * coefZX I Q a) * Ω t 1 ^ 2 +
        (σ * (eulerSeparatrixAlpha I / (I 2 - I 0)) * rotKineticEnergyTwo I (Ω 0) *
            coefZX I Q a +
          coefConst I (rotKineticEnergyTwo I (Ω 0)) (angularMomentumNormSq I (Ω 0)) Q a -
          v a) = 0 := by
    intro t _
    have hbase := bodyParticle_eulerSubst_coord_eq_zero hPrinc h0.ne' h1.ne' h2.ne' h02 hv a t
    have hp01 := (separatrix_mul_zero_one hPrinc h0 h01 h12 heqC hneK t).2
    have hp20 := (separatrix_mul_two_zero hPrinc h0 h01 h12 heqC hneK t).2
    rw [hp01, hp20] at hbase
    linarith
  obtain ⟨hc1, hc2, _⟩ :=
    linearIndependent_separatrix_euler_modes hPrinc h0 h01 h12 heqC hneK zero_lt_one hlin
  exact ⟨hσ, hc1, hc2⟩

/-- Body-frame impossibility of the asymmetric non-stationary separatrix regime: for
$0 < I_0 < I_1 < I_2$, $|C|^2 = I_1 (2K)$, and $I_1 \Omega_1(0)^2 \ne 2K$, no principal-axis
Euler solution with `inertiaTensor m Q = diagonal I` (`∀ i, 0 ≤ m i`) can satisfy time-independent
single-particle torque equations. -/
theorem not_separatrix_of_asymmetric_body {ι : Type*} [Fintype ι]
    {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) {Q : ι → Fin 3 → ℝ} {I : Fin 3 → ℝ}
    {Ω : ℝ → Fin 3 → ℝ} {v : ι → Fin 3 → ℝ}
    (hdiag : inertiaTensor m Q = Matrix.diagonal I)
    (hPrinc : IsPrincipalEulerSolution I Ω)
    (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (heqC : angularMomentumNormSq I (Ω 0) = I 1 * rotKineticEnergyTwo I (Ω 0))
    (hneK : I 1 * Ω 0 1 ^ 2 ≠ rotKineticEnergyTwo I (Ω 0))
    (hv : ∀ t i, Q i ⨯₃ (eulerField I (Ω t) ⨯₃ Q i) + Ω t ⨯₃ (Q i ⨯₃ (Ω t ⨯₃ Q i)) = v i) :
    False := by
  have h1 : 0 < I 1 := h0.trans h01
  have h2 : 0 < I 2 := h1.trans h12
  have h20_ne : I 2 - I 0 ≠ 0 := (sub_pos.mpr (h01.trans h12)).ne'
  have h02_ne : I 0 - I 2 ≠ 0 := (sub_neg.mpr (h01.trans h12)).ne
  obtain ⟨i, hi1⟩ := exists_coord_one_ne_zero_of_lt hm hdiag h12
  let σ : ℝ := if 0 ≤ Ω 0 0 * Ω 0 2 then 1 else -1
  obtain ⟨hσ, _, hc0_yy⟩ := separatrix_coord_coeff_eq_zero hPrinc h0 h01 h12 heqC hneK
    (fun s ↦ hv s i) 0
  obtain ⟨_, hc2_yz, hc2_yy⟩ := separatrix_coord_coeff_eq_zero hPrinc h0 h01 h12 heqC hneK
    (fun s ↦ hv s i) 2
  have hrow0 : (eulerSeparatrixMatrix I σ *ᵥ ![Q i 0 * Q i 1, Q i 1 * Q i 2]) 0 = 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, eulerSeparatrixMatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0' : coefYY I (Q i) 0 -
        σ * (eulerSeparatrixAlpha I / (I 2 - I 0)) * I 1 * coefZX I (Q i) 0 = 0 := hc0_yy
    have heq : coefYY I (Q i) 0 -
        σ * (eulerSeparatrixAlpha I / (I 2 - I 0)) * I 1 * coefZX I (Q i) 0 =
        -(1 / (I 2 - I 0)) *
          ((σ * eulerSeparatrixAlpha I * (I 0 + I 1 - I 2)) * (Q i 0 * Q i 1) +
            (I 2 - I 0 + I 1 * (I 1 - I 0) / I 2) * (Q i 1 * Q i 2)) := by
      simp only [coefYY_apply, coefZX_apply, Matrix.cons_val_zero]
      field_simp [h1.ne', h2.ne', h20_ne]; ring
    rw [heq] at h0'
    exact (mul_eq_zero.mp h0').resolve_left (neg_ne_zero.mpr (one_div_ne_zero h20_ne))
  have hrow1 : (eulerSeparatrixMatrix I σ *ᵥ ![Q i 0 * Q i 1, Q i 1 * Q i 2]) 1 = 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, eulerSeparatrixMatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2' : coefYY I (Q i) 2 -
        σ * (eulerSeparatrixAlpha I / (I 2 - I 0)) * I 1 * coefZX I (Q i) 2 = 0 := hc2_yy
    have heq : coefYY I (Q i) 2 -
        σ * (eulerSeparatrixAlpha I / (I 2 - I 0)) * I 1 * coefZX I (Q i) 2 =
        -(1 / (I 2 - I 0)) *
          ((I 0 - I 2 + I 1 * (I 1 - I 2) / I 0) * (Q i 0 * Q i 1) +
            (σ * eulerSeparatrixAlpha I * (I 0 - I 1 - I 2)) * (Q i 1 * Q i 2)) := by
      simp only [coefYY_apply, coefZX_apply, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      field_simp [h0.ne', h1.ne', h20_ne, h02_ne]; ring
    rw [heq] at h2'
    exact (mul_eq_zero.mp h2').resolve_left (neg_ne_zero.mpr (one_div_ne_zero h20_ne))
  have hmat : eulerSeparatrixMatrix I σ *ᵥ ![Q i 0 * Q i 1, Q i 1 * Q i 2] = 0 := by
    ext k; fin_cases k
    · exact hrow0
    · exact hrow1
  have hv0 := eq_zero_of_eulerSeparatrixMatrix_mulVec_eq_zero h0 h01 h12 hσ hmat
  have hi01 : Q i 0 * Q i 1 = 0 := by simpa using congrFun hv0 0
  have hi12 : Q i 1 * Q i 2 = 0 := by simpa using congrFun hv0 1
  have hi0 : Q i 0 = 0 := (mul_eq_zero.mp hi01).resolve_right hi1
  have hi2 : Q i 2 = 0 := (mul_eq_zero.mp hi12).resolve_left hi1
  have hc2' : σ * Real.sqrt ((I 2 * (I 2 - I 1)) / (I 0 * (I 1 - I 0))) *
      ((I 0 - I 1 - I 2) / I 2) * Q i 1 ^ 2 = 0 := by
    have hz : σ * Real.sqrt ((I 2 * (I 2 - I 1)) / (I 0 * (I 1 - I 0))) * coefXY I (Q i) 2 +
        coefYZ I (Q i) 2 = 0 := hc2_yz
    simp only [coefXY_apply, coefYZ_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      hi0, hi2] at hz
    have hsimp : σ * Real.sqrt ((I 2 * (I 2 - I 1)) / (I 0 * (I 1 - I 0))) *
        ((0 ^ 2 - Q i 1 ^ 2) + ((I 0 - I 1) / I 2) * (0 ^ 2 + Q i 1 ^ 2)) +
        ((I 0 - I 1 + I 2) / I 0) * (0 * 0) =
        σ * Real.sqrt ((I 2 * (I 2 - I 1)) / (I 0 * (I 1 - I 0))) *
          ((I 0 - I 1 - I 2) / I 2) * Q i 1 ^ 2 := by
      field_simp [h2.ne']; ring
    rwa [← hsimp]
  have hσ_ne : σ ≠ 0 := fun h ↦ by
    have hsq : σ ^ 2 = 1 := hσ
    rw [h, zero_pow two_ne_zero] at hsq
    norm_num at hsq
  have hrad_pos : 0 < Real.sqrt ((I 2 * (I 2 - I 1)) / (I 0 * (I 1 - I 0))) :=
    Real.sqrt_pos.mpr (div_pos (mul_pos h2 (sub_pos.mpr h12)) (mul_pos h0 (sub_pos.mpr h01)))
  have hfac_ne : (I 0 - I 1 - I 2) / I 2 ≠ 0 :=
    (div_neg_of_neg_of_pos (by linarith) h2).ne
  have hprod_ne : σ * Real.sqrt ((I 2 * (I 2 - I 1)) / (I 0 * (I 1 - I 0))) *
      ((I 0 - I 1 - I 2) / I 2) * Q i 1 ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hσ_ne hrad_pos.ne') hfac_ne) (pow_ne_zero 2 hi1)
  exact hprod_ne hc2'

/-- Impossibility of the asymmetric non-stationary separatrix regime: for $0 < I_0 < I_1 < I_2$,
$|C|^2 = I_1 (2K)$, and $I_1 \Omega_1(0)^2 \ne 2K$, no positive-mass spherical rigid motion with
$\mathrm{SO}(3)$-invariant potential $U$ on open $D$ can realize the Euler solution. -/
theorem not_separatrix_of_asymmetric_spherical {ι : Type*} [Fintype ι]
    {m r : ι → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRd : ∀ t a b, HasDerivAt (fun s ↦ R s a b) (R' t a b) t)
    {Ω : ℝ → Fin 3 → ℝ} (hΩ : ∀ t, Ω t = bodyAngularVel (R t) (R' t))
    {Q : ι → Fin 3 → ℝ}
    (hq_sol : IsSphericalNBodySolution m r D U (fun t i ↦ R t *ᵥ Q i))
    {I : Fin 3 → ℝ} (hdiag : inertiaTensor m Q = Matrix.diagonal I)
    (hPrinc : IsPrincipalEulerSolution I Ω)
    (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (heqC : angularMomentumNormSq I (Ω 0) = I 1 * rotKineticEnergyTwo I (Ω 0))
    (hneK : I 1 * Ω 0 1 ^ 2 ≠ rotKineticEnergyTwo I (Ω 0)) :
    False := by
  obtain ⟨v, hv⟩ := exists_bodyParticle_const_torque_of_frame hm hD hinv hSO hRd hΩ hPrinc hq_sol
  exact not_separatrix_of_asymmetric_body (fun i ↦ (hm i).le) hdiag hPrinc h0 h01 h12 heqC hneK hv

end ImpossibleRegimes

/-! ### 3. Combined asymmetric rigidity theorem -/

section CombinedAsymmetric

/-- Core body-frame asymmetric rigidity: any principal-axis Euler solution `Ω` with nonnegative
masses, `inertiaTensor m Q = Matrix.diagonal I`, strictly increasing principal moments
$I_0 < I_1 < I_2$, and time-independent single-particle torque equations must be constant in
time. -/
theorem const_of_isPrincipalEulerSolution_asymmetric_body {ι : Type*} [Fintype ι]
    {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) {Q : ι → Fin 3 → ℝ} {I : Fin 3 → ℝ}
    {Ω : ℝ → Fin 3 → ℝ} {v : ι → Fin 3 → ℝ}
    (hdiag : inertiaTensor m Q = Matrix.diagonal I)
    (hPrinc : IsPrincipalEulerSolution I Ω) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hv : ∀ t i, Q i ⨯₃ (eulerField I (Ω t) ⨯₃ Q i) + Ω t ⨯₃ (Q i ⨯₃ (Ω t ⨯₃ Q i)) = v i) :
    ∀ t : ℝ, Ω t = Ω 0 := by
  obtain ⟨h0, _, _⟩ := principalMoment_pos_of_strictMono hm hdiag h01 h12
  have hbounds := kineticEnergy_mul_le_normSq_angularMomentum h0.le h01.le h12.le (Ω 0)
  rw [← rotKineticEnergyTwo_apply, ← angularMomentumNormSq_apply] at hbounds
  rcases eq_or_lt_of_le hbounds.1 with hlow_eq | hlow_lt
  · exact const_bodyAngularVel_of_asymmetric_low hPrinc h0 h01 h12 hlow_eq.symm
  · rcases eq_or_lt_of_le hbounds.2 with hhigh_eq | hhigh_lt
    · exact const_bodyAngularVel_of_asymmetric_high hPrinc h0 h01 h12 hhigh_eq
    · by_cases hmidC : angularMomentumNormSq I (Ω 0) = I 1 * rotKineticEnergyTwo I (Ω 0)
      · by_cases hmidK : I 1 * Ω 0 1 ^ 2 = rotKineticEnergyTwo I (Ω 0)
        · exact const_bodyAngularVel_of_asymmetric_mid_stationary hPrinc h0 h01 h12 hmidC hmidK
        · exact False.elim (not_separatrix_of_asymmetric_body hm hdiag hPrinc h0 h01 h12 hmidC
            hmidK hv)
      · exact False.elim (not_nonseparatrix_of_asymmetric_body hdiag hPrinc h0 h01 h12 hlow_lt
          hhigh_lt hmidC hv)

/-- Complete asymmetric rigidity: for positive masses `m i > 0` and a rotating `SO(3)` frame
`q t i = R t *ᵥ Q i` solving `IsSphericalNBodySolution` with $\mathrm{SO}(3)$-invariant potential
`U` on open `D` and strictly ordered principal moments $I_0 < I_1 < I_2$, the body angular velocity
`Ω` is constant in time and `q` is a relative equilibrium (without assuming `Q ∈ D`). -/
theorem const_bodyAngularVel_of_asymmetric_spherical {ι : Type*} [Fintype ι]
    {m r : ι → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRd : ∀ t a b, HasDerivAt (fun s ↦ R s a b) (R' t a b) t)
    {Ω : ℝ → Fin 3 → ℝ} (hΩ : ∀ t, Ω t = bodyAngularVel (R t) (R' t))
    {Q : ι → Fin 3 → ℝ}
    (hq_sol : IsSphericalNBodySolution m r D U (fun t i ↦ R t *ᵥ Q i))
    {I : Fin 3 → ℝ} (hdiag : inertiaTensor m Q = Matrix.diagonal I)
    (h01 : I 0 < I 1) (h12 : I 1 < I 2) :
    (∀ t : ℝ, Ω t = Ω 0) ∧ IsRelativeEquilibrium (fun t i ↦ R t *ᵥ Q i) := by
  obtain ⟨h0, h1, h2⟩ := principalMoment_pos_of_strictMono (fun i ↦ (hm i).le) hdiag h01 h12
  have hEuler : IsMatrixEulerSolution (Matrix.diagonal I) Ω := by
    rw [← hdiag]
    exact isMatrixEulerSolution_of_sphericalNBodySolution_frame hD hinv hSO hRd hΩ hq_sol
  have hPrinc : IsPrincipalEulerSolution I Ω :=
    (isMatrixEulerSolution_diagonal_iff h0.ne' h1.ne' h2.ne' Ω).mp hEuler
  obtain ⟨v, hv⟩ := exists_bodyParticle_const_torque_of_frame hm hD hinv hSO hRd hΩ hPrinc hq_sol
  have hconst : ∀ t : ℝ, Ω t = Ω 0 :=
    const_of_isPrincipalEulerSolution_asymmetric_body (fun i ↦ (hm i).le) hdiag hPrinc h01 h12 hv
  exact ⟨hconst, isRelativeEquilibrium_of_const_bodyAngularVel_frame hSO hRd hΩ (fun _ _ ↦ rfl)
    hconst⟩

end CombinedAsymmetric

/-! ### 4. Positive and negative nontrivial witnesses -/

section Witnesses

/-- Positive active witness: a two-body planar asymmetric relative equilibrium about the $z$-axis
with masses `![2, 1]`, unit-sphere positions `![ ![1, 0, 0], ![0, 1, 0] ]`, diagonal inertia tensor
`Matrix.diagonal ![1, 2, 3]` ($0 < I_0 < I_1 < I_2$), constant body angular velocity
$\Omega \equiv (0, 0, 1)^\top$, and non-constant inertial trajectory. -/
theorem exists_asymmetric_stationary_relativeEquilibrium :
    let m : Fin 2 → ℝ := ![2, 1]
    let r : Fin 2 → ℝ := ![1, 1]
    let Q : Fin 2 → Fin 3 → ℝ := ![ ![1, 0, 0], ![0, 1, 0] ]
    let I : Fin 3 → ℝ := ![1, 2, 3]
    let Ω : ℝ → Fin 3 → ℝ := fun _ ↦ ![0, 0, 1]
    ∃ (R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ i, 0 < m i) ∧ IsOpen (Set.univ : Set (Fin 2 → Fin 3 → ℝ)) ∧
      IsSO3InvariantOn (Set.univ : Set (Fin 2 → Fin 3 → ℝ)) (fun _ ↦ (0 : ℝ)) ∧
      (∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      (∀ t a b, HasDerivAt (fun s ↦ R s a b) (R' t a b) t) ∧
      (∀ t, Ω t = bodyAngularVel (R t) (R' t)) ∧
      inertiaTensor m Q = Matrix.diagonal I ∧ 0 < I 0 ∧ I 0 < I 1 ∧ I 1 < I 2 ∧
      IsSphericalNBodySolution m r Set.univ (fun _ ↦ 0) (fun t i ↦ R t *ᵥ Q i) ∧
      (∀ t, Ω t = Ω 0) ∧ IsRelativeEquilibrium (fun t i ↦ R t *ᵥ Q i) ∧
      R (Real.pi / 2) *ᵥ Q 0 ≠ R 0 *ᵥ Q 0 := by
  intro m r Q I Ω
  let R : ℝ → Matrix (Fin 3) (Fin 3) ℝ := rotMatZ
  let R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun t ↦ rotMatZ t * TauCeti.crossProductMatrix ℝ ![0, 0, 1]
  have hm : ∀ i, 0 < m i := fun i ↦ by fin_cases i <;> norm_num [m]
  have hinv : IsSO3InvariantOn (Set.univ : Set (Fin 2 → Fin 3 → ℝ)) (fun _ ↦ (0 : ℝ)) :=
    isSO3InvariantOn_iff.mpr fun _ _ _ _ _ ↦ rfl
  have hΩ_eq : ∀ t, Ω t = bodyAngularVel (R t) (R' t) := fun t ↦
    (bodyAngularVel_of_eq_mul_crossProductMatrix (rotMatZ_mem_specialOrthogonalGroup t).1 rfl).symm
  have hdiag : inertiaTensor m Q = Matrix.diagonal I := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [m, Q, I, inertiaTensor_apply, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
        Matrix.diagonal_apply]
  have h01 : I 0 < I 1 := by norm_num [I]
  have h12 : I 1 < I 2 := by norm_num [I]
  have hq_sol :
      IsSphericalNBodySolution m r Set.univ (fun _ ↦ 0) (fun t i ↦ R t *ᵥ Q i) := by
    refine isSphericalNBodySolution_iff.mpr
      ⟨fun _ i ↦ -(m i / 2), fun t ↦ ⟨trivial, differentiableAt_const (0 : ℝ), fun i ↦ ?_⟩⟩
    have hvel : ∀ s : ℝ, HasDerivAt (fun u ↦ R u *ᵥ Q i)
        (R s *ᵥ (![0, 0, 1] ⨯₃ Q i)) s := fun s ↦ by
      have hv := (hasDerivAt_rigidBody_vel (Q₀ := Q i)
        (Filter.Eventually.of_forall rotMatZ_mem_specialOrthogonalGroup)
        (hasDerivAt_rotMatZ s)).1
      have hωs : bodyAngularVel (rotMatZ s)
          (rotMatZ s * TauCeti.crossProductMatrix ℝ ![0, 0, 1]) = ![0, 0, 1] :=
        (hΩ_eq s).symm
      rwa [hωs] at hv
    have haccel : HasDerivAt (fun s ↦ deriv (fun u ↦ R u *ᵥ Q i) s)
        (R t *ᵥ (![0, 0, 1] ⨯₃ (![0, 0, 1] ⨯₃ Q i))) t := by
      have hfn : (fun s ↦ deriv (fun u ↦ R u *ᵥ Q i) s) =
          fun s ↦ R s *ᵥ (![0, 0, 1] ⨯₃ Q i) := funext fun s ↦ (hvel s).deriv
      rw [hfn]
      have hSkew : (R t)ᵀ * R' t = TauCeti.crossProductMatrix ℝ ![0, 0, 1] := by
        simp only [R, R', ← Matrix.mul_assoc, transpose_mul_rotMatZ, Matrix.one_mul]
      simpa only [map_zero, LinearMap.zero_apply, zero_add] using
        hasDerivAt_rigidBody_accel (Q₀ := Q i) ((Matrix.mem_orthogonalGroup_iff _ _).mp
          (rotMatZ_mem_specialOrthogonalGroup t).1) hSkew (hasDerivAt_rotMatZ t)
          (hasDerivAt_const t (![0, 0, 1] : Fin 3 → ℝ))
    have hsph : (R t *ᵥ Q i) ⬝ᵥ (R t *ᵥ Q i) = r i ^ 2 := by
      have hRtR : (R t)ᵀ * R t = 1 :=
        (Matrix.mem_orthogonalGroup_iff' _ _).mp (rotMatZ_mem_specialOrthogonalGroup t).1
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hRtR,
        Matrix.one_mulVec]
      fin_cases i <;> simp [Q, r, dotProduct, Fin.sum_univ_three]
    refine ⟨hsph, (hvel t).differentiableAt, haccel.differentiableAt, ?_⟩
    rw [haccel.deriv]
    have hpgrad : partialGrad (fun _ : Fin 2 → Fin 3 → ℝ ↦ (0 : ℝ)) (fun j ↦ R t *ᵥ Q j) i = 0 := by
      ext a
      simp [partialGrad_apply]
    have hcc : ![0, 0, 1] ⨯₃ (![0, 0, 1] ⨯₃ Q i) = -Q i := by
      fin_cases i <;> ext a <;> fin_cases a <;> simp [Q]
    rw [hpgrad, add_zero, hcc, Matrix.mulVec_neg, smul_neg]
    dsimp only
    rw [show 2 * -(m i / 2) = -m i by ring, neg_smul]
  obtain ⟨hconst, hre⟩ := const_bodyAngularVel_of_asymmetric_spherical hm isOpen_univ hinv
    rotMatZ_mem_specialOrthogonalGroup hasDerivAt_rotMatZ hΩ_eq hq_sol hdiag h01 h12
  have hnonconst : R (Real.pi / 2) *ᵥ Q 0 ≠ R 0 *ᵥ Q 0 := by
    intro heq
    have h0 := congrFun heq 0
    simp [R, Q, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
  exact ⟨R, R', hm, isOpen_univ, hinv, rotMatZ_mem_specialOrthogonalGroup,
    hasDerivAt_rotMatZ, hΩ_eq, hdiag, by norm_num [I], h01, h12, hq_sol, hconst, hre, hnonconst⟩

/-- Negative witness: the active non-separatrix asymmetric Euler curve (`k^2 = 25 / 39`,
`I = ![5, 10, 13]`, `2K = 18`, `|C|^2 = 194`) cannot arise from any positive-mass spherical
rigid motion with `inertiaTensor m Q = Matrix.diagonal I` and $\mathrm{SO}(3)$-invariant potential
`U` on open `D` (without assuming `Q ∈ D`). -/
theorem not_sphericalNBodySolution_nonseparatrix_witness :
    let I : Fin 3 → ℝ := ![5, 10, 13]
    let Ω := eulerJacobiCurve I 18 194 1 1 0
    IsPrincipalEulerSolution I Ω ∧ ellipticModulusSq I 18 194 = 25 / 39 ∧
      ¬ ∃ (ι : Type) (_ : Fintype ι) (m r : ι → ℝ) (D : Set (ι → Fin 3 → ℝ))
        (U : (ι → Fin 3 → ℝ) → ℝ) (R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (Q : ι → Fin 3 → ℝ),
        (∀ i, 0 < m i) ∧ IsOpen D ∧ IsSO3InvariantOn D U ∧
        (∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
        (∀ t a b, HasDerivAt (fun s ↦ R s a b) (R' t a b) t) ∧
        (∀ t, Ω t = bodyAngularVel (R t) (R' t)) ∧
        inertiaTensor m Q = Matrix.diagonal I ∧
        IsSphericalNBodySolution m r D U (fun t i ↦ R t *ᵥ Q i) := by
  intro I Ω
  obtain ⟨hPrinc, hk2, hK, hC⟩ := isPrincipalEulerSolution_nonseparatrix_witness
  refine ⟨hPrinc, hk2, ?_⟩
  rintro ⟨ι, _, m, r, D, U, R, R', Q, hm, hD, hinv, hSO, hRd, hΩ, hdiag, hq_sol⟩
  exact not_nonseparatrix_of_asymmetric_spherical hm hD hinv hSO hRd hΩ
    hq_sol hdiag hPrinc (by norm_num [I]) (by norm_num [I]) (by norm_num [I])
    (by rw [hK, hC]; norm_num [I]) (by rw [hK, hC]; norm_num [I]) (by rw [hK, hC]; norm_num [I])

/-- Negative witness: the active separatrix asymmetric Euler curve (`k^2 = 1`, `I = ![1, 2, 3]`,
`2K = 2`, `|C|^2 = 4`) cannot arise from any positive-mass spherical rigid motion with
`inertiaTensor m Q = Matrix.diagonal I` and $\mathrm{SO}(3)$-invariant potential `U` on open `D`
(without assuming `Q ∈ D`). -/
theorem not_sphericalNBodySolution_separatrix_witness :
    let I : Fin 3 → ℝ := ![1, 2, 3]
    let Ω := eulerJacobiCurve I 2 4 1 1 0
    IsPrincipalEulerSolution I Ω ∧ ellipticModulus I 2 4 = 1 ∧
      ¬ ∃ (ι : Type) (_ : Fintype ι) (m r : ι → ℝ) (D : Set (ι → Fin 3 → ℝ))
        (U : (ι → Fin 3 → ℝ) → ℝ) (R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (Q : ι → Fin 3 → ℝ),
        (∀ i, 0 < m i) ∧ IsOpen D ∧ IsSO3InvariantOn D U ∧
        (∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
        (∀ t a b, HasDerivAt (fun s ↦ R s a b) (R' t a b) t) ∧
        (∀ t, Ω t = bodyAngularVel (R t) (R' t)) ∧
        inertiaTensor m Q = Matrix.diagonal I ∧
        IsSphericalNBodySolution m r D U (fun t i ↦ R t *ᵥ Q i) := by
  intro I Ω
  obtain ⟨hPrinc, hk, hK, hC, hne, _⟩ := isPrincipalEulerSolution_separatrix_witness
  refine ⟨hPrinc, hk, ?_⟩
  rintro ⟨ι, _, m, r, D, U, R, R', Q, hm, hD, hinv, hSO, hRd, hΩ, hdiag, hq_sol⟩
  exact not_separatrix_of_asymmetric_spherical hm hD hinv hSO hRd hΩ
    hq_sol hdiag hPrinc (by norm_num [I]) (by norm_num [I]) (by norm_num [I])
    (by rw [hK, hC]; norm_num [I]) (by rw [hK]; exact hne)

end Witnesses

end Papers.arxiv_2409_16545
