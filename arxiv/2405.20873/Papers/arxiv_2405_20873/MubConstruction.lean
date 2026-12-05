module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail G. Katz, "Mutually unbiased bases
   via complex projective trigonometry", arXiv:2405.20873, https://arxiv.org/abs/2405.20873,
   DOI: https://doi.org/10.1515/math-2024-0019. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20873.TrigonometryAndAngles

/-!
# Synthetic Construction of Four Mutually Unbiased Bases in `ℂℙ²`

Formalization of Sections 3 and 4 of Mikhail G. Katz, *"Mutually unbiased bases via complex
projective trigonometry"* (`arXiv:2405.20873`, `2024-05-31`):

1. Equilateral triangle `E, E', E''` on the equator `S¹ ⊆ m` at pairwise distance `2 π / 3` and
   initial geodesic directions `w₀ = v₁`, `w₁ = -(1/2) v₁ - (√3/2) v₂`,
   `w₂ = -(1/2) v₁ + (√3/2) v₂` from `A` with `θ = π / 3`, `ψ = π`, `α = 2 π / 3`.
2. Construction of the four projective bases `A_k`, `B_k`, `C_k`, `D_k` (`a : Fin 4`), their
   membership in the common real projective planes `ℝℙ²_B`, `ℝℙ²_C`, `ℝℙ²_D`, and identification
   of `{A, B₀, C₀, D₀} ⊆ ℓ` with the regular spherical tetrahedron `regularTetrahedronPoints`.
3. Proof that each `{B, B', B''}`, `{C, C', C''}`, `{D, D', D''}` is an `IsProjectiveBasis` via
   Shirokov's law of cosines `\eqref{e22}` (`\cos d(B_j, B_k) = -1`).
4. Proof that all `6` pairs among the four bases satisfy `IsProjectiveMUBPair` via the right
   triangle `\eqref{e23}` (`A`-basis vs `B, C, D`) and Shirokov's law `\eqref{e22}` (`B, C, D`
   with `θ = 0, ψ = 2 π / 3` on `j = k` and `θ = π / 3, ψ = π / 3` on `j ≠ k`).

## Source correspondence

From `main.tex`:
* Section 3 (`\label{s3}`, lines 278–335): `equatorTrianglePoint`, `dist_equatorTrianglePoint`,
  `equatorDir`, `equatorDir_angles_at_base`, `mubPhase`, `mubSystemVec`, `mubProjectiveSystem`,
  `mubBasis_and_geodesics_mem_rp2Subspace`, `isProjectiveMUBPair_first_phased`,
  `isProjectiveBasis_phased`.
* Section 4 (lines 337–362): `mubProjectiveSystem_tetrahedron_on_line`,
  `phased_cross_angles_at_base`, `isProjectiveMUBPair_phased_phased`,
  `mubProjectiveSystem_complete`.
-/

public section

namespace Papers.arxiv_2405_20873

noncomputable section

open Bundle ComplexProjective CovariantDerivative InnerProductGeometry Metric Module
open Projectivization Set TauCeti TauCeti.Manifold
open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization
open scoped Manifold Matrix MatrixGroups Real RealInnerProductSpace TauCeti.ComplexManifold

private abbrev instFinDimRealFinComplexMub (d : ℕ) : FiniteDimensional ℝ (Fin d → ℂ) :=
  FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)

attribute [local instance] instFinDimRealFinComplexMub

/-! ### 3.1 Equilateral Triangle `E E' E''` on `S¹` and Geodesic Directions `w₀, w₁, w₂` -/

/-- Angles `0, -2π/3, 2π/3` parameterizing the unit directions `w₀, w₁, w₂` so that
`[w₀] = E = equatorCircle 0`, `[w₁] = E' = equatorCircle (2π/3)`, and
`[w₂] = E'' = equatorCircle (4π/3)` with `⟪w_j, w_k⟫_ℂ = -1 / 2` (`ψ = π`). -/
def equatorDirAngle : Fin 3 → ℝ :=
  ![0, -(2 * Real.pi / 3), 2 * Real.pi / 3]

/-- Equilateral triangle vertices `E = equatorCircle 0`, `E' = equatorCircle (2π/3)`,
`E'' = equatorCircle (4π/3)` on `S¹ ⊆ m`. -/
def equatorTrianglePoint {d : ℕ} {v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (h12 : ⟪v₁, v₂⟫_ℂ = 0) :
    Fin 3 → UnitCurvatureCP d :=
  ![equatorCircle hv₁ hv₂ h12 0,
    equatorCircle hv₁ hv₂ h12 (2 * Real.pi / 3),
    equatorCircle hv₁ hv₂ h12 (4 * Real.pi / 3)]

theorem equatorTrianglePoint_def {d : ℕ} {v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (h12 : ⟪v₁, v₂⟫_ℂ = 0) :
    equatorTrianglePoint hv₁ hv₂ h12 =
      ![equatorCircle hv₁ hv₂ h12 0,
        equatorCircle hv₁ hv₂ h12 (2 * Real.pi / 3),
        equatorCircle hv₁ hv₂ h12 (4 * Real.pi / 3)] := (rfl)

theorem equatorTrianglePoint_mem_equatorSet {d : ℕ} {v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (h12 : ⟪v₁, v₂⟫_ℂ = 0) (k : Fin 3) :
    equatorTrianglePoint hv₁ hv₂ h12 k ∈ equatorSet hv₁ hv₂ h12 := by
  rw [mem_equatorSet_iff]
  fin_cases k <;> exact ⟨_, rfl⟩

/-- Unit geodesic direction vectors
`w_k = cos(equatorDirAngle k) • v₁ + sin(equatorDirAngle k) • v₂` pointing from `A = [u₀]` toward
`E, E', E''` with pairwise angle `ψ = π`. -/
def equatorDir {d : ℕ} (v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))) (k : Fin 3) :
    EuclideanSpace ℂ (Fin (d + 1)) :=
  (Real.cos (equatorDirAngle k) : ℂ) • v₁ + (Real.sin (equatorDirAngle k) : ℂ) • v₂

theorem equatorDir_eq_unitCPGeodesicVec {d : ℕ} (v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1)))
    (k : Fin 3) :
    equatorDir v₁ v₂ k = unitCPGeodesicVec v₁ v₂ (2 * equatorDirAngle k) := by
  rw [equatorDir, unitCPGeodesicVec_def, mul_div_cancel_left₀ _ two_ne_zero]

theorem norm_equatorDir {d : ℕ} {v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (h12 : ⟪v₁, v₂⟫_ℂ = 0) (k : Fin 3) :
    ‖equatorDir v₁ v₂ k‖ = 1 := by
  rw [equatorDir_eq_unitCPGeodesicVec]
  exact norm_unitCPGeodesicVec hv₁ hv₂ h12 _

theorem inner_base_equatorDir {d : ℕ} {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (k : Fin 3) :
    ⟪u₀, equatorDir v₁ v₂ k⟫_ℂ = 0 := by
  rw [equatorDir, inner_add_right, inner_smul_right, inner_smul_right, h01, h02, mul_zero,
    mul_zero, add_zero]

/-- Explicit inner product `⟪equatorDir j, equatorDir k⟫_ℂ = -1 / 2` for `j ≠ k`. -/
theorem inner_equatorDir_of_ne {d : ℕ} {v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (h12 : ⟪v₁, v₂⟫_ℂ = 0)
    {j k : Fin 3} (hjk : j ≠ k) :
    ⟪equatorDir v₁ v₂ j, equatorDir v₁ v₂ k⟫_ℂ = (-1 / 2 : ℂ) := by
  have h21 : ⟪v₂, v₁⟫_ℂ = 0 := by rw [← inner_conj_symm, h12, map_zero]
  rw [equatorDir, equatorDir, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
    h12, h21, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hv₁, hv₂,
    Complex.conj_ofReal, Complex.conj_ofReal, RCLike.ofReal_one, one_pow]
  simp only [mul_one, mul_zero, add_zero, zero_add]
  have hcos_sub : Real.cos (equatorDirAngle j - equatorDirAngle k) = -1 / 2 := by
    have hc23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]; ring
    have hc43 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
      rw [show (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_three]; ring
    fin_cases j <;> fin_cases k <;> (try exact absurd rfl hjk)
    · change Real.cos (0 - -(2 * Real.pi / 3)) = -1 / 2
      rw [zero_sub, neg_neg, hc23]
    · change Real.cos (0 - 2 * Real.pi / 3) = -1 / 2
      rw [zero_sub, Real.cos_neg, hc23]
    · change Real.cos (-(2 * Real.pi / 3) - 0) = -1 / 2
      rw [sub_zero, Real.cos_neg, hc23]
    · change Real.cos (-(2 * Real.pi / 3) - 2 * Real.pi / 3) = -1 / 2
      rw [show -(2 * Real.pi / 3) - 2 * Real.pi / 3 = -(4 * Real.pi / 3) by ring,
        Real.cos_neg, hc43]
    · change Real.cos (2 * Real.pi / 3 - 0) = -1 / 2
      rw [sub_zero, hc23]
    · change Real.cos (2 * Real.pi / 3 - -(2 * Real.pi / 3)) = -1 / 2
      rw [show 2 * Real.pi / 3 - -(2 * Real.pi / 3) = 4 * Real.pi / 3 by ring, hc43]
  have htrig : Real.cos (equatorDirAngle j) * Real.cos (equatorDirAngle k) +
      Real.sin (equatorDirAngle j) * Real.sin (equatorDirAngle k) = -1 / 2 := by
    rw [← Real.cos_sub, hcos_sub]
  calc (Real.cos (equatorDirAngle j) : ℂ) * (Real.cos (equatorDirAngle k) : ℂ) +
        (Real.sin (equatorDirAngle j) : ℂ) * (Real.sin (equatorDirAngle k) : ℂ)
      = ((Real.cos (equatorDirAngle j) * Real.cos (equatorDirAngle k) +
          Real.sin (equatorDirAngle j) * Real.sin (equatorDirAngle k) : ℝ) : ℂ) := by
            push_cast; ring
    _ = (-1 / 2 : ℂ) := by rw [htrig]; norm_num

/-- `[equatorDir v₁ v₂ k]` equals the `k`-th equilateral vertex `equatorTrianglePoint`
(`E, E', E''`), so `γ_{A, w_k}(π) = equatorTrianglePoint k`. -/
theorem unitCPMk_equatorDir_eq_equatorTrianglePoint {d : ℕ}
    {v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (h12 : ⟪v₁, v₂⟫_ℂ = 0) (k : Fin 3) :
    unitCPMk (equatorDir v₁ v₂ k) (ne_zero_of_norm_one (norm_equatorDir hv₁ hv₂ h12 k)) =
      equatorTrianglePoint hv₁ hv₂ h12 k := by
  fin_cases k
  · change unitCPMk (equatorDir v₁ v₂ 0) _ = equatorCircle hv₁ hv₂ h12 0
    rw [equatorCircle_apply, unitCPGeodesic_zero, unitCPMk_eq_iff]
    refine ⟨1, one_ne_zero, ?_⟩
    simp [equatorDir, equatorDirAngle]
  · change unitCPMk (equatorDir v₁ v₂ 1) _ = equatorCircle hv₁ hv₂ h12 (2 * Real.pi / 3)
    rw [equatorCircle_apply, unitCPGeodesic_def, unitCPMk_eq_iff]
    refine ⟨-1, by norm_num, ?_⟩
    rw [equatorDir, unitCPGeodesicVec_def, show (2 * Real.pi / 3) / 2 = Real.pi / 3 by ring,
      show equatorDirAngle 1 = -(Real.pi - Real.pi / 3) by simp [equatorDirAngle]; ring,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_sub, Real.sin_pi_sub]
    ext r; simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Complex.ofReal_neg]; ring
  · change unitCPMk (equatorDir v₁ v₂ 2) _ = equatorCircle hv₁ hv₂ h12 (4 * Real.pi / 3)
    rw [equatorCircle_apply, unitCPGeodesic_def, unitCPMk_eq_iff]
    refine ⟨1, one_ne_zero, ?_⟩
    rw [equatorDir, unitCPGeodesicVec_def,
      show (4 * Real.pi / 3) / 2 = Real.pi - Real.pi / 3 by ring,
      show equatorDirAngle 2 = Real.pi - Real.pi / 3 by simp [equatorDirAngle]; ring,
      Real.cos_pi_sub, Real.sin_pi_sub]
    ext r; simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Complex.ofReal_neg]; ring

/-- Pairwise distance `2 π / 3` between `E, E', E''` on `S¹` (Section 3, lines 290–292). -/
theorem dist_equatorTrianglePoint {d : ℕ} {v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (h12 : ⟪v₁, v₂⟫_ℂ = 0) :
    Pairwise fun j k ↦
      dist (equatorTrianglePoint hv₁ hv₂ h12 j) (equatorTrianglePoint hv₁ hv₂ h12 k) =
        2 * Real.pi / 3 := by
  intro j k hjk
  rw [← unitCPMk_equatorDir_eq_equatorTrianglePoint hv₁ hv₂ h12 j,
    ← unitCPMk_equatorDir_eq_equatorTrianglePoint hv₁ hv₂ h12 k,
    dist_unitCP_eq (norm_equatorDir hv₁ hv₂ h12 j) (norm_equatorDir hv₁ hv₂ h12 k),
    inner_equatorDir_of_ne hv₁ hv₂ h12 hjk]
  have hn : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have harc : Real.arccos (1 / 2) = Real.pi / 3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  rw [hn, harc]; ring

/-- At `A = [u₀]`, any two distinct geodesics `γ_{AE_j}` and `γ_{AE_k}` (`j ≠ k`) meet at exact
angles `θ = π / 3`, `ψ = π`, and `α = 2 π / 3` (Section 3, lines 298–308). -/
theorem equatorDir_angles_at_base {d : ℕ}
    {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (h12 : ⟪v₁, v₂⟫_ℂ = 0)
    {j k : Fin 3} (hjk : j ≠ k) :
    let A := unitCPMk u₀ (ne_zero_of_norm_one hu₀)
    let γ_j :=
      unitCPGeodesic hu₀ (norm_equatorDir hv₁ hv₂ h12 j) (inner_base_equatorDir h01 h02 j)
    let γ_k :=
      unitCPGeodesic hu₀ (norm_equatorDir hv₁ hv₂ h12 k) (inner_base_equatorDir h01 h02 k)
    let u_j : TangentSpace 𝓘(ℝ, Fin d → ℂ) A :=
      tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ_j 0) A (curveVelocity 𝓘(ℝ, Fin d → ℂ) γ_j 0)
    let u_k : TangentSpace 𝓘(ℝ, Fin d → ℂ) A :=
      tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ_k 0) A (curveVelocity 𝓘(ℝ, Fin d → ℂ) γ_k 0)
    unitCPAngleTheta A u_j u_k = Real.pi / 3 ∧
      unitCPAnglePsi A u_j u_k = Real.pi ∧
      unitCPAngleAlpha A u_j u_k = 2 * Real.pi / 3 := by
  intro A γ_j γ_k u_j u_k
  have hwj := norm_equatorDir hv₁ hv₂ h12 j
  have hwk := norm_equatorDir hv₁ hv₂ h12 k
  have h0j := inner_base_equatorDir h01 h02 j
  have h0k := inner_base_equatorDir h01 h02 k
  obtain ⟨hα_eq, hθ_eq, hψ_eq, _⟩ := geodesic_tangent_angles_cos_eq hu₀ hwj hwk h0j h0k
  have hin := inner_equatorDir_of_ne hv₁ hv₂ h12 hjk
  have hn : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hre : (-1 / 2 : ℂ).re = -1 / 2 := by norm_num
  have hne0 : ⟪equatorDir v₁ v₂ j, equatorDir v₁ v₂ k⟫_ℂ ≠ 0 := by rw [hin]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hθ_eq]
    apply Real.injOn_cos ⟨(hermitianAngle_mem_Icc _ _).1,
        le_trans (hermitianAngle_mem_Icc _ _).2 (by linarith [Real.pi_pos])⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    rw [cos_hermitianAngle hwj hwk, hin, hn, Real.cos_pi_div_three]
  · rw [hψ_eq]
    apply Real.injOn_cos (hermitianPhaseAngle_mem_Icc _ _) ⟨by positivity, le_rfl⟩
    rw [cos_hermitianPhaseAngle (ne_zero_of_norm_one hwj) hne0, hin, hre, hn, Real.cos_pi]
    norm_num
  · rw [hα_eq]
    apply Real.injOn_cos (hermitianRealAngle_mem_Icc _ _)
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    rw [cos_hermitianRealAngle hwj hwk, hin, hre,
      show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    ring

/-! ### 3.2 Definition of the Complete System `A, B, C, D` and Real-Plane Containment -/

/-- Phase factors `1, ω, ω²` indexing the three unbiased bases `B, C, D` (`i : Fin 3`). -/
def mubPhase : Fin 3 → ℂ :=
  ![1, omegaCubeRoot, omegaCubeRoot ^ 2]

theorem norm_mubPhase (i : Fin 3) : ‖mubPhase i‖ = 1 := by
  fin_cases i <;> simp [mubPhase, norm_omegaCubeRoot]

theorem conj_mubPhase_mul_of_ne {i₁ i₂ : Fin 3} (hne : i₁ ≠ i₂) :
    (conj (mubPhase i₁) * mubPhase i₂).re = -1 / 2 := by
  have hω3 : conj omegaCubeRoot * omegaCubeRoot ^ 2 = omegaCubeRoot := by
    rw [conj_omegaCubeRoot, ← pow_add, show (2 : ℕ) + 2 = 3 + 1 by norm_num, pow_add,
      omegaCubeRoot_pow_three, pow_one, one_mul]
  have hω3' : conj (omegaCubeRoot ^ 2) * omegaCubeRoot = omegaCubeRoot ^ 2 := by
    rw [map_pow, conj_omegaCubeRoot, ← pow_mul, ← pow_succ,
      show (2 : ℕ) * 2 + 1 = 3 + 2 by norm_num, pow_add, omegaCubeRoot_pow_three, one_mul]
  have hω4 : conj (omegaCubeRoot ^ 2) * 1 = omegaCubeRoot := by
    rw [mul_one, map_pow, conj_omegaCubeRoot, ← pow_mul,
      show (2 : ℕ) * 2 = 3 + 1 by norm_num, pow_add, omegaCubeRoot_pow_three, pow_one, one_mul]
  have hsq_re : (omegaCubeRoot ^ 2).re = -1 / 2 := by
    rw [← conj_omegaCubeRoot, Complex.conj_re, omegaCubeRoot_re]
  fin_cases i₁ <;> fin_cases i₂ <;> (try exact absurd rfl hne)
  · change (conj (1 : ℂ) * omegaCubeRoot).re = -1 / 2
    rw [map_one, one_mul, omegaCubeRoot_re]
  · change (conj (1 : ℂ) * omegaCubeRoot ^ 2).re = -1 / 2
    rw [map_one, one_mul, hsq_re]
  · change (conj omegaCubeRoot * 1).re = -1 / 2
    rw [mul_one, conj_omegaCubeRoot, hsq_re]
  · change (conj omegaCubeRoot * omegaCubeRoot ^ 2).re = -1 / 2
    rw [hω3, omegaCubeRoot_re]
  · change (conj (omegaCubeRoot ^ 2) * 1).re = -1 / 2
    rw [hω4, omegaCubeRoot_re]
  · change (conj (omegaCubeRoot ^ 2) * omegaCubeRoot).re = -1 / 2
    rw [hω3', hsq_re]

/-- Unit representative vectors in `ℂ³` for the four MUBs (`a : Fin 4`, `k : Fin 3`):
* `a = 0`: `{u₀, equatorPolePlus v₁ v₂, equatorPoleMinus v₁ v₂}` (`{A, A', A''}`),
* `a = 1`: `{B, B', B''}` (`ζ = 1`),
* `a = 2`: `{C, C', C''}` (`ζ = ω`),
* `a = 3`: `{D, D', D''}` (`ζ = ω²`). -/
def mubSystemVec (u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3)) :
    Fin 4 → Fin 3 → EuclideanSpace ℂ (Fin 3) :=
  ![![u₀, equatorPolePlus v₁ v₂, equatorPoleMinus v₁ v₂],
    fun k ↦ unitCPGeodesicVec u₀ (mubPhase 0 • equatorDir v₁ v₂ k) mubDist,
    fun k ↦ unitCPGeodesicVec u₀ (mubPhase 1 • equatorDir v₁ v₂ k) mubDist,
    fun k ↦ unitCPGeodesicVec u₀ (mubPhase 2 • equatorDir v₁ v₂ k) mubDist]

theorem norm_phased_equatorDir {v₁ v₂ : EuclideanSpace ℂ (Fin 3)}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (h12 : ⟪v₁, v₂⟫_ℂ = 0) (i k : Fin 3) :
    ‖mubPhase i • equatorDir v₁ v₂ k‖ = 1 := by
  rw [norm_smul, norm_mubPhase, one_mul, norm_equatorDir hv₁ hv₂ h12 k]

theorem inner_base_phased_equatorDir {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3)}
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (i k : Fin 3) :
    ⟪u₀, mubPhase i • equatorDir v₁ v₂ k⟫_ℂ = 0 := by
  rw [inner_smul_right, inner_base_equatorDir h01 h02 k, mul_zero]

theorem norm_mubSystemVec {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3)}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (h12 : ⟪v₁, v₂⟫_ℂ = 0)
    (a : Fin 4) (k : Fin 3) :
    ‖mubSystemVec u₀ v₁ v₂ a k‖ = 1 := by
  fin_cases a <;> dsimp only [mubSystemVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
  · fin_cases k
    · exact hu₀
    · exact norm_equatorPolePlus hv₁ hv₂ h12
    · exact norm_equatorPoleMinus hv₁ hv₂ h12
  · exact norm_unitCPGeodesicVec hu₀ (norm_phased_equatorDir hv₁ hv₂ h12 0 k)
      (inner_base_phased_equatorDir h01 h02 0 k) mubDist
  · exact norm_unitCPGeodesicVec hu₀ (norm_phased_equatorDir hv₁ hv₂ h12 1 k)
      (inner_base_phased_equatorDir h01 h02 1 k) mubDist
  · exact norm_unitCPGeodesicVec hu₀ (norm_phased_equatorDir hv₁ hv₂ h12 2 k)
      (inner_base_phased_equatorDir h01 h02 2 k) mubDist

/-- Katz's synthetic system of `4` projective triples in `UnitCurvatureCP 2`:
`0 ↦ {A, A', A''}`, `1 ↦ {B, B', B''}`, `2 ↦ {C, C', C''}`, `3 ↦ {D, D', D''}`. -/
def mubProjectiveSystem {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3)}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (h12 : ⟪v₁, v₂⟫_ℂ = 0) :
    Fin 4 → Fin 3 → UnitCurvatureCP 2 :=
  fun a k ↦ unitCPMk (mubSystemVec u₀ v₁ v₂ a k)
    (ne_zero_of_norm_one (norm_mubSystemVec hu₀ hv₁ hv₂ h01 h02 h12 a k))

theorem mubProjectiveSystem_apply {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3)}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (h12 : ⟪v₁, v₂⟫_ℂ = 0)
    (a : Fin 4) (k : Fin 3) :
    mubProjectiveSystem hu₀ hv₁ hv₂ h01 h02 h12 a k =
      unitCPMk (mubSystemVec u₀ v₁ v₂ a k)
        (ne_zero_of_norm_one (norm_mubSystemVec hu₀ hv₁ hv₂ h01 h02 h12 a k)) := (rfl)

theorem mubSystemVec_def (u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3)) :
    mubSystemVec u₀ v₁ v₂ =
      ![![u₀, equatorPolePlus v₁ v₂, equatorPoleMinus v₁ v₂],
        fun k ↦ unitCPGeodesicVec u₀ (mubPhase 0 • equatorDir v₁ v₂ k) mubDist,
        fun k ↦ unitCPGeodesicVec u₀ (mubPhase 1 • equatorDir v₁ v₂ k) mubDist,
        fun k ↦ unitCPGeodesicVec u₀ (mubPhase 2 • equatorDir v₁ v₂ k) mubDist] := (rfl)

theorem mubProjectiveSystem_phased_eq_geodesic {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3)}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (h12 : ⟪v₁, v₂⟫_ℂ = 0)
    (i : Fin 3) (k : Fin 3) :
    mubProjectiveSystem hu₀ hv₁ hv₂ h01 h02 h12 i.succ k =
      unitCPGeodesic hu₀ (norm_phased_equatorDir hv₁ hv₂ h12 i k)
        (inner_base_phased_equatorDir h01 h02 i k) mubDist := by
  fin_cases i <;> rfl

/-- For each `i : Fin 3` (`B, C, D`), the real projective plane `ℝℙ²_i` spanned by
`(u₀, mubPhase i • v₁, mubPhase i • v₂)` simultaneously contains the entire equator `S¹`, all
three geodesic arcs `γ_{AE_k}` (`k : Fin 3`), and all three basis points `{X, X', X''}`. -/
theorem mubBasis_and_geodesics_mem_rp2Subspace {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3)}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (h12 : ⟪v₁, v₂⟫_ℂ = 0) (i : Fin 3) :
    have hv₁' : ‖mubPhase i • v₁‖ = 1 := by rw [norm_smul, norm_mubPhase, one_mul, hv₁]
    have hv₂' : ‖mubPhase i • v₂‖ = 1 := by rw [norm_smul, norm_mubPhase, one_mul, hv₂]
    have h01' : ⟪u₀, mubPhase i • v₁⟫_ℂ = 0 := by rw [inner_smul_right, h01, mul_zero]
    have h02' : ⟪u₀, mubPhase i • v₂⟫_ℂ = 0 := by rw [inner_smul_right, h02, mul_zero]
    have h12' : ⟪mubPhase i • v₁, mubPhase i • v₂⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, h12, mul_zero, mul_zero]
    let Ui := unitaryOfOrthonormalTriple hu₀ hv₁' hv₂' h01' h02' h12'
    equatorSet hv₁ hv₂ h12 ⊆ rp2Subspace Ui ∧
      (∀ k : Fin 3,
        Set.range (unitCPGeodesic hu₀ (norm_phased_equatorDir hv₁ hv₂ h12 i k)
          (inner_base_phased_equatorDir h01 h02 i k)) ⊆ rp2Subspace Ui) ∧
      (∀ k : Fin 3, mubProjectiveSystem hu₀ hv₁ hv₂ h01 h02 h12 i.succ k ∈ rp2Subspace Ui) := by
  intro hv₁' hv₂' h01' h02' h12' Ui
  have heq_sub := (geodesic_and_equator_subset_rp2Subspace hu₀ hv₁ hv₂ h01 h02 h12 (mubPhase i)
    (norm_mubPhase i)).2
  have hgeod_sub : ∀ k : Fin 3,
      Set.range (unitCPGeodesic hu₀ (norm_phased_equatorDir hv₁ hv₂ h12 i k)
        (inner_base_phased_equatorDir h01 h02 i k)) ⊆ rp2Subspace Ui := by
    rintro k _ ⟨t, rfl⟩
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let yk : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![0, Real.cos (equatorDirAngle k), Real.sin (equatorDirAngle k)]
    have hx₀ : ‖x₀‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [x₀]
    have hyk : ‖yk‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [yk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
      nlinarith [Real.cos_sq_add_sin_sq (equatorDirAngle k)]
    have hxy : ⟪x₀, yk⟫_ℝ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [x₀, yk]
    have hUx : WithLp.toLp 2 ((Ui : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ
        WithLp.ofLp (realVecInComplex x₀)) = u₀ := by
      rw [unitaryOfOrthonormalTriple_mulVec]; simp [x₀]
    have hUy : WithLp.toLp 2 ((Ui : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ
        WithLp.ofLp (realVecInComplex yk)) = mubPhase i • equatorDir v₁ v₂ k := by
      rw [unitaryOfOrthonormalTriple_mulVec]
      simp [yk, equatorDir, smul_add, smul_smul, mul_comm (mubPhase i)]
    have hmem := unitCPGeodesic_mem_rp2Subspace Ui hx₀ hyk hxy t
    dsimp only at hmem
    convert hmem using 1
    rw [unitCPGeodesic_def, unitCPGeodesic_def]; congr 1
    simp only [unitCPGeodesicVec_def, hUx, hUy]
  refine ⟨heq_sub, hgeod_sub, fun k ↦ ?_⟩
  rw [mubProjectiveSystem_phased_eq_geodesic]
  exact hgeod_sub k ⟨mubDist, rfl⟩

/-- The `0`-th points `A, B, C, D` (`fun a ↦ mubProjectiveSystem ... a 0`) coincide with
`regularTetrahedronPoints hu₀ hv₁ h01`, hence lie on `ℓ = cpLineSpan u₀ v₁` and form a regular
inscribed spherical tetrahedron (`IsRegularSphericalTetrahedron`). -/
theorem mubProjectiveSystem_tetrahedron_on_line {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3)}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (h12 : ⟪v₁, v₂⟫_ℂ = 0) :
    (fun a : Fin 4 ↦ mubProjectiveSystem hu₀ hv₁ hv₂ h01 h02 h12 a 0) =
      regularTetrahedronPoints hu₀ hv₁ h01 ∧
    (∀ a : Fin 4, mubProjectiveSystem hu₀ hv₁ hv₂ h01 h02 h12 a 0 ∈ cpLineSpan u₀ v₁) ∧
    IsRegularSphericalTetrahedron
      (fun a : Fin 4 ↦ mubProjectiveSystem hu₀ hv₁ hv₂ h01 h02 h12 a 0) := by
  have heq : (fun a : Fin 4 ↦ mubProjectiveSystem hu₀ hv₁ hv₂ h01 h02 h12 a 0) =
      regularTetrahedronPoints hu₀ hv₁ h01 := by
    funext a
    have hw0 : equatorDir v₁ v₂ 0 = v₁ := by simp [equatorDir, equatorDirAngle]
    rw [mubProjectiveSystem_apply, regularTetrahedronPoints_apply]
    congr 1
    fin_cases a <;> rw [mubSystemVec_def, regularTetrahedronVec_def]
    · rfl
    · simp [unitCPGeodesicVec_def, cos_mubDist_div_two, sin_mubDist_div_two, mubPhase, hw0]
    · simp [unitCPGeodesicVec_def, cos_mubDist_div_two, sin_mubDist_div_two, mubPhase, hw0,
        smul_smul]
    · simp [unitCPGeodesicVec_def, cos_mubDist_div_two, sin_mubDist_div_two, mubPhase, hw0,
        smul_smul]
  refine ⟨heq, fun a ↦ ?_, ?_⟩
  · rw [congrFun heq a]; exact regularTetrahedronPoints_mem_cpLineSpan hu₀ hv₁ h01 a
  · rw [heq]; exact isRegularSphericalTetrahedron_regularTetrahedronPoints hu₀ hv₁ h01

/-! ### 3.3 Orthonormality and Pairwise Unbiasedness via `\eqref{e22}` and `\eqref{e23}` -/

/-- **Section 3 (lines 310–323)**: each phased triple `{B, B', B''}`, `{C, C', C''}`,
`{D, D', D''}` is unbiased with respect to `{A, A', A''}` (`IsProjectiveMUBPair`). -/
theorem isProjectiveMUBPair_first_phased {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3)}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (h12 : ⟪v₁, v₂⟫_ℂ = 0) (i : Fin 3) :
    IsProjectiveMUBPair
      (mubProjectiveSystem hu₀ hv₁ hv₂ h01 h02 h12 0)
      (mubProjectiveSystem hu₀ hv₁ hv₂ h01 h02 h12 i.succ) := by
  rw [isProjectiveMUBPair_def]
  intro r k
  rw [mubProjectiveSystem_phased_eq_geodesic]
  have ⟨hp, hm⟩ := dist_poles_mubGeodesicPoint hu₀ hv₁ hv₂ h01 h02 h12 (equatorDirAngle k)
    (mubPhase i) (norm_mubPhase i)
  fin_cases r
  · have h0 : mubProjectiveSystem hu₀ hv₁ hv₂ h01 h02 h12 0 0 =
        unitCPGeodesic hu₀ (norm_phased_equatorDir hv₁ hv₂ h12 i k)
          (inner_base_phased_equatorDir h01 h02 i k) 0 := by
      rw [unitCPGeodesic_zero]; rfl
    change dist (mubProjectiveSystem hu₀ hv₁ hv₂ h01 h02 h12 0 0) _ = mubDist
    rw [h0]
    exact dist_unitCPGeodesic_zero hu₀ (norm_phased_equatorDir hv₁ hv₂ h12 i k)
      (inner_base_phased_equatorDir h01 h02 i k) (le_of_lt mubDist_mem_Ioo.1)
      (le_of_lt mubDist_mem_Ioo.2)
  · exact hp
  · exact hm

/-- **Section 3 (lines 323–335)**: each phased triple `{B, B', B''}`, `{C, C', C''}`,
`{D, D', D''}` satisfies `IsProjectiveBasis` via Shirokov's law of cosines `\eqref{e22}` at `A`
(`\cos d(X_j, X_k) = 1/9 + (8/9)(-1/2) - 2(4/9)(3/4) = -1`, so `d(X_j, X_k) = π`). -/
theorem isProjectiveBasis_phased {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3)}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (h12 : ⟪v₁, v₂⟫_ℂ = 0) (i : Fin 3) :
    IsProjectiveBasis (mubProjectiveSystem hu₀ hv₁ hv₂ h01 h02 h12 i.succ) := by
  rw [isProjectiveBasis_def]
  intro j k hjk
  rw [mubProjectiveSystem_phased_eq_geodesic, mubProjectiveSystem_phased_eq_geodesic]
  set wj := mubPhase i • equatorDir v₁ v₂ j
  set wk := mubPhase i • equatorDir v₁ v₂ k
  have hwj := norm_phased_equatorDir hv₁ hv₂ h12 i j
  have hwk := norm_phased_equatorDir hv₁ hv₂ h12 i k
  have h0j := inner_base_phased_equatorDir h01 h02 i j
  have h0k := inner_base_phased_equatorDir h01 h02 i k
  have hin : ⟪wj, wk⟫_ℂ = (-1 / 2 : ℂ) := by
    dsimp only [wj, wk]
    rw [inner_smul_left, inner_smul_right, inner_equatorDir_of_ne hv₁ hv₂ h12 hjk, ← mul_assoc,
      Complex.conj_mul', norm_mubPhase i, Complex.ofReal_one, one_pow, one_mul]
  have hcos_α : Real.cos (hermitianRealAngle wj wk) = -1 / 2 := by
    rw [cos_hermitianRealAngle hwj hwk, hin]; norm_num
  have hsin_θ_sq : Real.sin (hermitianAngle wj wk) ^ 2 = 3 / 4 := by
    have hc : Real.cos (hermitianAngle wj wk) = 1 / 2 := by
      rw [cos_hermitianAngle hwj hwk, hin]; norm_num
    have hcs := Real.cos_sq_add_sin_sq (hermitianAngle wj wk)
    rw [hc] at hcs; linarith
  have hsin_d_sq : Real.sin mubDist ^ 2 = 8 / 9 := by
    have hcs := Real.cos_sq_add_sin_sq mubDist
    rw [cos_mubDist] at hcs; linarith
  have hsin_half_sq : Real.sin (mubDist / 2) ^ 2 = 2 / 3 := by
    rw [sin_mubDist_div_two, Real.sq_sqrt (by norm_num)]
  have hsh := cos_dist_unitCPGeodesic_shirokov_vec hu₀ hwj hwk h0j h0k mubDist mubDist
  rw [← sq (Real.cos mubDist), ← sq (Real.sin mubDist), cos_mubDist, hsin_d_sq, hcos_α,
    hsin_half_sq, hsin_θ_sq] at hsh
  have hcos_neg1 : Real.cos (dist (unitCPGeodesic hu₀ hwj h0j mubDist)
      (unitCPGeodesic hu₀ hwk h0k mubDist)) = Real.cos Real.pi := by
    rw [hsh, Real.cos_pi]; norm_num
  exact Real.injOn_cos ⟨dist_nonneg, dist_unitCP_le_pi _ _⟩ ⟨Real.pi_pos.le, le_rfl⟩ hcos_neg1

/-- **Section 4 (lines 346–352)**: cross-basis angles at `A` between `mubPhase i₁ • equatorDir j`
and `mubPhase i₂ • equatorDir k` for `i₁ ≠ i₂`:
* when `j = k` (same complex line): `θ = 0`, `ψ = 2 π / 3`, `α = 2 π / 3`;
* when `j ≠ k` (distinct equator points): `θ = π / 3`, `ψ = π / 3`, `\cos α = 1 / 4`. -/
theorem phased_cross_angles_at_base {v₁ v₂ : EuclideanSpace ℂ (Fin 3)}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (h12 : ⟪v₁, v₂⟫_ℂ = 0)
    {i₁ i₂ : Fin 3} (hi : i₁ ≠ i₂) (j k : Fin 3) :
    let w₁ := mubPhase i₁ • equatorDir v₁ v₂ j
    let w₂ := mubPhase i₂ • equatorDir v₁ v₂ k
    (j = k →
      hermitianAngle w₁ w₂ = 0 ∧
      hermitianPhaseAngle w₁ w₂ = 2 * Real.pi / 3 ∧
      hermitianRealAngle w₁ w₂ = 2 * Real.pi / 3) ∧
    (j ≠ k →
      hermitianAngle w₁ w₂ = Real.pi / 3 ∧
      hermitianPhaseAngle w₁ w₂ = Real.pi / 3 ∧
      Real.cos (hermitianRealAngle w₁ w₂) = 1 / 4) := by
  intro w₁ w₂
  have hw₁ := norm_phased_equatorDir hv₁ hv₂ h12 i₁ j
  have hw₂ := norm_phased_equatorDir hv₁ hv₂ h12 i₂ k
  have hph_norm : ‖conj (mubPhase i₁) * mubPhase i₂‖ = 1 := by
    rw [norm_mul, Complex.norm_conj, norm_mubPhase, norm_mubPhase, mul_one]
  have hph_re := conj_mubPhase_mul_of_ne hi
  refine ⟨fun hjk ↦ ?_, fun hjk ↦ ?_⟩
  · subst hjk
    have hin : ⟪w₁, w₂⟫_ℂ = conj (mubPhase i₁) * mubPhase i₂ := by
      dsimp only [w₁, w₂]
      rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
        norm_equatorDir hv₁ hv₂ h12 j, RCLike.ofReal_one, one_pow, mul_one]
    have hne0 : ⟪w₁, w₂⟫_ℂ ≠ 0 := by
      intro h0; rw [hin] at h0; rw [h0, norm_zero] at hph_norm; norm_num at hph_norm
    refine ⟨?_, ?_, ?_⟩
    · apply Real.injOn_cos ⟨(hermitianAngle_mem_Icc _ _).1,
        le_trans (hermitianAngle_mem_Icc _ _).2 (by linarith [Real.pi_pos])⟩
        ⟨le_rfl, Real.pi_pos.le⟩
      rw [cos_hermitianAngle hw₁ hw₂, hin, hph_norm, Real.cos_zero]
    · apply Real.injOn_cos (hermitianPhaseAngle_mem_Icc _ _)
        ⟨by positivity, by linarith [Real.pi_pos]⟩
      rw [cos_hermitianPhaseAngle (ne_zero_of_norm_one hw₁) hne0, hin, hph_norm, div_one, hph_re,
        show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]; ring
    · apply Real.injOn_cos (hermitianRealAngle_mem_Icc _ _)
        ⟨by positivity, by linarith [Real.pi_pos]⟩
      rw [cos_hermitianRealAngle hw₁ hw₂, hin, hph_re,
        show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]; ring
  · have hin : ⟪w₁, w₂⟫_ℂ = (conj (mubPhase i₁) * mubPhase i₂) * (-1 / 2 : ℂ) := by
      dsimp only [w₁, w₂]
      rw [inner_smul_left, inner_smul_right, inner_equatorDir_of_ne hv₁ hv₂ h12 hjk, mul_assoc]
    have hnorm_in : ‖⟪w₁, w₂⟫_ℂ‖ = 1 / 2 := by
      rw [hin, norm_mul, hph_norm, one_mul]; norm_num
    have hre_in : (⟪w₁, w₂⟫_ℂ).re = 1 / 4 := by
      rw [hin, Complex.mul_re, hph_re]
      norm_num
    have hne0 : ⟪w₁, w₂⟫_ℂ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hnorm_in; norm_num at hnorm_in
    refine ⟨?_, ?_, ?_⟩
    · apply Real.injOn_cos ⟨(hermitianAngle_mem_Icc _ _).1,
        le_trans (hermitianAngle_mem_Icc _ _).2 (by linarith [Real.pi_pos])⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩
      rw [cos_hermitianAngle hw₁ hw₂, hnorm_in, Real.cos_pi_div_three]
    · apply Real.injOn_cos (hermitianPhaseAngle_mem_Icc _ _)
        ⟨by positivity, by linarith [Real.pi_pos]⟩
      rw [cos_hermitianPhaseAngle (ne_zero_of_norm_one hw₁) hne0, hre_in, hnorm_in,
        Real.cos_pi_div_three]; norm_num
    · rw [cos_hermitianRealAngle hw₁ hw₂, hre_in]

/-- **Section 4 (lines 346–356)**: any two distinct phased bases among `{B, C, D}` satisfy
`IsProjectiveMUBPair` via Shirokov's law of cosines `\eqref{e22}`:
* for `j = k`: `\cos d = 1/9 + (8/9)(-1/2) - 0 = -1/3`;
* for `j ≠ k`: `\cos d = 1/9 + (8/9)(1/4) - 2(4/9)(3/4) = -1/3`. -/
theorem isProjectiveMUBPair_phased_phased {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3)}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (h12 : ⟪v₁, v₂⟫_ℂ = 0)
    {i₁ i₂ : Fin 3} (hi : i₁ ≠ i₂) :
    IsProjectiveMUBPair
      (mubProjectiveSystem hu₀ hv₁ hv₂ h01 h02 h12 i₁.succ)
      (mubProjectiveSystem hu₀ hv₁ hv₂ h01 h02 h12 i₂.succ) := by
  rw [isProjectiveMUBPair_def]
  intro j k
  rw [mubProjectiveSystem_phased_eq_geodesic, mubProjectiveSystem_phased_eq_geodesic]
  set w₁ := mubPhase i₁ • equatorDir v₁ v₂ j
  set w₂ := mubPhase i₂ • equatorDir v₁ v₂ k
  have hw₁ := norm_phased_equatorDir hv₁ hv₂ h12 i₁ j
  have hw₂ := norm_phased_equatorDir hv₁ hv₂ h12 i₂ k
  have h01' := inner_base_phased_equatorDir h01 h02 i₁ j
  have h02' := inner_base_phased_equatorDir h01 h02 i₂ k
  have hm := mubDist_mem_Ioo
  have hsin_d_sq : Real.sin mubDist ^ 2 = 8 / 9 := by
    have hcs := Real.cos_sq_add_sin_sq mubDist
    rw [cos_mubDist] at hcs; linarith
  have hsin_half_sq : Real.sin (mubDist / 2) ^ 2 = 2 / 3 := by
    rw [sin_mubDist_div_two, Real.sq_sqrt (by norm_num)]
  have hsh := cos_dist_unitCPGeodesic_shirokov_vec hu₀ hw₁ hw₂ h01' h02' mubDist mubDist
  obtain ⟨hsame, hdiff⟩ := phased_cross_angles_at_base hv₁ hv₂ h12 hi j k
  apply Real.injOn_cos ⟨dist_nonneg, dist_unitCP_le_pi _ _⟩ ⟨hm.1.le, hm.2.le⟩
  rw [hsh, ← sq (Real.cos mubDist), ← sq (Real.sin mubDist), cos_mubDist, hsin_d_sq, hsin_half_sq]
  by_cases hjk : j = k
  · obtain ⟨hθ, _, hα⟩ := hsame hjk
    rw [hθ, hα, Real.sin_zero,
      show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    norm_num
  · obtain ⟨hθ, _, hcos_α⟩ := hdiff hjk
    have hsin3 : Real.sin (Real.pi / 3) ^ 2 = 3 / 4 := by
      rw [Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hθ, hcos_α, hsin3]
    norm_num

/-- **Complete synthetic verification**: all `4` triples of `mubProjectiveSystem` are projective
orthonormal bases (`IsProjectiveBasis`) and every pair of distinct triples is mutually unbiased
(`IsProjectiveMUBPair`). -/
theorem mubProjectiveSystem_complete {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3)}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (h12 : ⟪v₁, v₂⟫_ℂ = 0) :
    (∀ a : Fin 4, IsProjectiveBasis (mubProjectiveSystem hu₀ hv₁ hv₂ h01 h02 h12 a)) ∧
      Pairwise fun a b ↦
        IsProjectiveMUBPair
          (mubProjectiveSystem hu₀ hv₁ hv₂ h01 h02 h12 a)
          (mubProjectiveSystem hu₀ hv₁ hv₂ h01 h02 h12 b) := by
  have hsymm : ∀ {p q : Fin 3 → UnitCurvatureCP 2},
      IsProjectiveMUBPair p q → IsProjectiveMUBPair q p := fun h ↦ by
    rw [isProjectiveMUBPair_def] at h ⊢
    intro i j; rw [dist_comm]; exact h j i
  have h0_eq : mubProjectiveSystem hu₀ hv₁ hv₂ h01 h02 h12 0 =
      ![unitCPMk u₀ (ne_zero_of_norm_one hu₀),
        unitCPMk (equatorPolePlus v₁ v₂)
          (ne_zero_of_norm_one (norm_equatorPolePlus hv₁ hv₂ h12)),
        unitCPMk (equatorPoleMinus v₁ v₂)
          (ne_zero_of_norm_one (norm_equatorPoleMinus hv₁ hv₂ h12))] := by
    funext k; fin_cases k <;> rfl
  refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_⟩
  · refine Fin.cases ?_ (fun i ↦ isProjectiveBasis_phased hu₀ hv₁ hv₂ h01 h02 h12 i) a
    rw [h0_eq]
    exact isProjectiveBasis_poles hu₀ hv₁ hv₂ h01 h02 h12
  · induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => exact absurd rfl hab
      | succ i₂ => exact isProjectiveMUBPair_first_phased hu₀ hv₁ hv₂ h01 h02 h12 i₂
    | succ i₁ =>
      induction b using Fin.cases with
      | zero => exact hsymm (isProjectiveMUBPair_first_phased hu₀ hv₁ hv₂ h01 h02 h12 i₁)
      | succ i₂ =>
        exact isProjectiveMUBPair_phased_phased hu₀ hv₁ hv₂ h01 h02 h12
          (fun h ↦ hab (congrArg Fin.succ h))

end

end Papers.arxiv_2405_20873
