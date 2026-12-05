module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinran Liu, Yikun Bai, Rocío Díaz Martín,
   Kaiwen Shi, Ashkan Shahbazi, Bennett A. Landman, Catie Chang, Soheil Kolouri, "Linear
   Spherical Sliced Optimal Transport: A Fast Metric for Comparing Spherical Data",
   arXiv:2411.06055 (v1), https://arxiv.org/abs/2411.06055. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06055.Defs
public import Papers.arxiv_2411_06055.RadonGeneral
public import Papers.arxiv_2411_06055.RadonS2Coords
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Semicircle, Spherical Radon, and Hielscher Transforms on $\mathbb{S}^2$

This module formalizes Appendix A.3 (`lines 904–1008`) of Xinran Liu, Yikun Bai, Rocío Díaz
Martín, Kaiwen Shi, Ashkan Shahbazi, Bennett A. Landman, Catie Chang, and Soheil Kolouri,
*"Linear Spherical Sliced Optimal Transport: A Fast Metric for Comparing Spherical Data"*
(`arXiv:2411.06055v1`), proved under standard Lean axioms:

1. **Euler-Angle, Matrix, and Hielscher Semicircle Transforms**: `eulerSph`, `matSph`,
   `semicircleTransformNorm` (`𝒲`), `semicircleTransformUnnorm` (`𝒰𝒲`),
   `semicircleTransformNormMat`, `semicircleTransformUnnormMat`, `hielscherSemicircleTransform`,
   `hielscherSwapMatrix`, and the open-semicircle image characterization
   `semicircle3Open_eq_image_eulerSph`.
2. **Equivalence with the 3D Spherical Radon Transform**: Circle parametrization of 3D
   hemispherical and Funk integrals via `TauCeti.circleSphereHomeomorph` and equivalence of
   `radonTransformUnweighted` with `4 * π * semicircleTransformUnnorm` and
   `4 * π * semicircleTransformUnnormMat`.
3. **Meridian Antipodal Sum vs. Equatorial Funk Transform**: Proof that
   `radonTransformUnweighted f U z + radonTransformUnweighted f U (-z)` equals the Funk transform
   around `Convex.planePerpVec` (in all dimensions `d ≥ 2`), together with an explicit witness in
   `d = 3` refuting the claim that it equals `Convex.funkTransform f (normalVec U)`.
4. **Normalized Semicircle Weight Discrepancy**: Explicit counterexample refuting the equivalence
   between the `sin (zen s)`-weighted Euler semicircle transform and the `sin ξ`-weighted `SO(3)`
   formula.
5. **Sharp Hielscher Equivalence**: Proof of `4 * π * semicircleTransformUnnormMat f Q =
   hielscherSemicircleTransform f ⟨hielscherSwapMatrix * Qᵀ, _⟩` and an explicit counterexample
   showing that omitting the `4 * π` factor fails.
-/

public section

namespace Papers.arxiv_2411_06055

open MeasureTheory Real
open scoped InnerProductSpace Matrix

local notation "EFin " d:arg => EuclideanSpace ℝ (Fin d)
local notation "SFin " d:arg => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

private lemma norm_eq_one_iff_dot {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ = 1 ↔ x.ofLp ⬝ᵥ x.ofLp = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-! ## 1. Euler-Angle, Matrix, and Hielscher Semicircle Transforms -/

/-- Sphere point `Ψ(α, β, γ) Φ(0, ξ) ∈ 𝕊²` along the Euler-angle semicircle. -/
noncomputable def eulerSph (α β γ ξ : ℝ) : SFin 3 :=
  ⟨WithLp.toLp 2 (eulerRot α β γ *ᵥ (sphParam 0 ξ).ofLp),
    coe_sphParamSphere 0 ξ ▸
      mem_sphere_so3_mulVec (eulerRot_mem_specialOrthogonalGroup α β γ) (sphParamSphere 0 ξ)⟩

/-- Definitional expansion of `eulerSph`. -/
theorem eulerSph_def (α β γ ξ : ℝ) :
    eulerSph α β γ ξ =
      ⟨WithLp.toLp 2 (eulerRot α β γ *ᵥ (sphParam 0 ξ).ofLp),
        coe_sphParamSphere 0 ξ ▸
          mem_sphere_so3_mulVec (eulerRot_mem_specialOrthogonalGroup α β γ)
            (sphParamSphere 0 ξ)⟩ := by rfl

/-- Ambient Euclidean coordinates of `eulerSph`. -/
@[grind =]
theorem coe_eulerSph (α β γ ξ : ℝ) :
    (eulerSph α β γ ξ : EFin 3) = WithLp.toLp 2 (eulerRot α β γ *ᵥ (sphParam 0 ξ).ofLp) := by
  rfl

/-- Sphere point `Q Φ(0, ξ) ∈ 𝕊²` along the `SO(3)` matrix semicircle. -/
noncomputable def matSph (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (ξ : ℝ) : SFin 3 :=
  ⟨WithLp.toLp 2 (Q.1 *ᵥ (sphParam 0 ξ).ofLp),
    coe_sphParamSphere 0 ξ ▸ mem_sphere_so3_mulVec Q.2 (sphParamSphere 0 ξ)⟩

/-- Definitional expansion of `matSph`. -/
theorem matSph_def (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (ξ : ℝ) :
    matSph Q ξ =
      ⟨WithLp.toLp 2 (Q.1 *ᵥ (sphParam 0 ξ).ofLp),
        coe_sphParamSphere 0 ξ ▸ mem_sphere_so3_mulVec Q.2 (sphParamSphere 0 ξ)⟩ := by rfl

/-- Ambient Euclidean coordinates of `matSph`. -/
@[grind =]
theorem coe_matSph (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (ξ : ℝ) :
    (matSph Q ξ : EFin 3) = WithLp.toLp 2 (Q.1 *ᵥ (sphParam 0 ξ).ofLp) := by rfl

/-- Identification `eulerSph α β γ ξ = matSph ⟨eulerRot α β γ, _⟩ ξ`. -/
theorem eulerSph_eq_matSph (α β γ ξ : ℝ) :
    eulerSph α β γ ξ =
      matSph ⟨eulerRot α β γ, eulerRot_mem_specialOrthogonalGroup α β γ⟩ ξ := by rfl

/-- Normalized semicircle transform `𝒲 f (α*, β*, γ)` weighted by `sin (zen s)` (`eq:Wf_n`). -/
noncomputable def semicircleTransformNorm (f : SFin 3 → ℝ) (α β γ : ℝ) : ℝ :=
  (1 / (4 * Real.pi)) *
    ∫ ξ in (0 : ℝ)..Real.pi, f (eulerSph α β γ ξ) * Real.sin (zen (eulerSph α β γ ξ))

/-- Definitional expansion of `semicircleTransformNorm`. -/
theorem semicircleTransformNorm_def (f : SFin 3 → ℝ) (α β γ : ℝ) :
    semicircleTransformNorm f α β γ =
      (1 / (4 * Real.pi)) *
        ∫ ξ in (0 : ℝ)..Real.pi, f (eulerSph α β γ ξ) * Real.sin (zen (eulerSph α β γ ξ)) := by
  rfl

/-- Zero function evaluates to `0` under `semicircleTransformNorm`. -/
@[simp, grind =]
theorem semicircleTransformNorm_zero (α β γ : ℝ) :
    semicircleTransformNorm (fun _ : SFin 3 ↦ (0 : ℝ)) α β γ = 0 := by
  simp [semicircleTransformNorm_def]

/-- Un-normalized semicircle transform `𝒰𝒲 f (α*, β*, γ)` (`eq:Wf_un`). -/
noncomputable def semicircleTransformUnnorm (f : SFin 3 → ℝ) (α β γ : ℝ) : ℝ :=
  (1 / (4 * Real.pi)) * ∫ ξ in (0 : ℝ)..Real.pi, f (eulerSph α β γ ξ)

/-- Definitional expansion of `semicircleTransformUnnorm`. -/
theorem semicircleTransformUnnorm_def (f : SFin 3 → ℝ) (α β γ : ℝ) :
    semicircleTransformUnnorm f α β γ =
      (1 / (4 * Real.pi)) * ∫ ξ in (0 : ℝ)..Real.pi, f (eulerSph α β γ ξ) := by rfl

/-- Zero function evaluates to `0` under `semicircleTransformUnnorm`. -/
@[simp, grind =]
theorem semicircleTransformUnnorm_zero (α β γ : ℝ) :
    semicircleTransformUnnorm (fun _ : SFin 3 ↦ (0 : ℝ)) α β γ = 0 := by
  simp [semicircleTransformUnnorm_def]

/-- Matrix-form normalized semicircle transform weighted by `sin ξ` (`L964`). -/
noncomputable def semicircleTransformNormMat (f : SFin 3 → ℝ)
    (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : ℝ :=
  (1 / (4 * Real.pi)) * ∫ ξ in (0 : ℝ)..Real.pi, f (matSph Q ξ) * Real.sin ξ

/-- Definitional expansion of `semicircleTransformNormMat`. -/
theorem semicircleTransformNormMat_def (f : SFin 3 → ℝ)
    (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    semicircleTransformNormMat f Q =
      (1 / (4 * Real.pi)) * ∫ ξ in (0 : ℝ)..Real.pi, f (matSph Q ξ) * Real.sin ξ := by rfl

/-- Zero function evaluates to `0` under `semicircleTransformNormMat`. -/
@[simp, grind =]
theorem semicircleTransformNormMat_zero (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    semicircleTransformNormMat (fun _ : SFin 3 ↦ (0 : ℝ)) Q = 0 := by
  simp [semicircleTransformNormMat_def]

/-- Matrix-form un-normalized semicircle transform `𝒰𝒲 f (Q)` (`L965`). -/
noncomputable def semicircleTransformUnnormMat (f : SFin 3 → ℝ)
    (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : ℝ :=
  (1 / (4 * Real.pi)) * ∫ ξ in (0 : ℝ)..Real.pi, f (matSph Q ξ)

/-- Definitional expansion of `semicircleTransformUnnormMat`. -/
theorem semicircleTransformUnnormMat_def (f : SFin 3 → ℝ)
    (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    semicircleTransformUnnormMat f Q =
      (1 / (4 * Real.pi)) * ∫ ξ in (0 : ℝ)..Real.pi, f (matSph Q ξ) := by rfl

/-- Zero function evaluates to `0` under `semicircleTransformUnnormMat`. -/
@[simp, grind =]
theorem semicircleTransformUnnormMat_zero (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    semicircleTransformUnnormMat (fun _ : SFin 3 ↦ (0 : ℝ)) Q = 0 := by
  simp [semicircleTransformUnnormMat_def]

/-- Equality of Euler-angle and `SO(3)` matrix un-normalized semicircle transforms. -/
theorem semicircleTransformUnnorm_eq_mat (f : SFin 3 → ℝ) (α β γ : ℝ) :
    semicircleTransformUnnorm f α β γ =
      semicircleTransformUnnormMat f
        ⟨eulerRot α β γ, eulerRot_mem_specialOrthogonalGroup α β γ⟩ := by
  rfl

/-- Hielscher un-normalized semicircle transform `∫_{-π/2}^{π/2} f(Qᵀ Φ(ξ, π/2)) dξ` (`L971`). -/
noncomputable def hielscherSemicircleTransform (f : SFin 3 → ℝ)
    (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : ℝ :=
  ∫ ξ in (-Real.pi / 2)..(Real.pi / 2),
    f ⟨WithLp.toLp 2 (Q.1ᵀ *ᵥ (sphParam ξ (Real.pi / 2)).ofLp),
      coe_sphParamSphere ξ (Real.pi / 2) ▸
        mem_sphere_so3T_mulVec Q.2 (sphParamSphere ξ (Real.pi / 2))⟩

/-- Definitional expansion of `hielscherSemicircleTransform`. -/
theorem hielscherSemicircleTransform_def (f : SFin 3 → ℝ)
    (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    hielscherSemicircleTransform f Q =
      ∫ ξ in (-Real.pi / 2)..(Real.pi / 2),
        f ⟨WithLp.toLp 2 (Q.1ᵀ *ᵥ (sphParam ξ (Real.pi / 2)).ofLp),
          coe_sphParamSphere ξ (Real.pi / 2) ▸
            mem_sphere_so3T_mulVec Q.2 (sphParamSphere ξ (Real.pi / 2))⟩ := by rfl

/-- Zero function evaluates to `0` under `hielscherSemicircleTransform`. -/
@[simp, grind =]
theorem hielscherSemicircleTransform_zero (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    hielscherSemicircleTransform (fun _ : SFin 3 ↦ (0 : ℝ)) Q = 0 := by
  simp [hielscherSemicircleTransform_def]

/-- Axis-swap rotation matrix relating `semicircleTransformUnnormMat` and
`hielscherSemicircleTransform` (`L977–981`). -/
def hielscherSwapMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 0, -1; 0, 1, 0]

/-- Definitional expansion of `hielscherSwapMatrix`. -/
theorem hielscherSwapMatrix_def :
    hielscherSwapMatrix = !![1, 0, 0; 0, 0, -1; 0, 1, 0] := by rfl

/-- `hielscherSwapMatrix` belongs to `SO(3)`. -/
theorem hielscherSwapMatrix_mem_specialOrthogonalGroup :
    hielscherSwapMatrix ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [hielscherSwapMatrix_def, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [Matrix.det_fin_three]; norm_num [hielscherSwapMatrix_def]

private lemma so3_T_mul {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Aᵀ * A = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hA.1

private lemma so3_mul_T {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : A * Aᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hA.1

/-- Open semicircle parametrization `𝒮𝒞^γ_{α*, β*} \ {±Φ(α*, β*)} = eulerSph α* β* γ '' (0, π)`
(`L951–960`). -/
theorem semicircle3Open_eq_image_eulerSph {α β γ : ℝ}
    (hαβ : (α ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ β ∈ Set.Ioo (0 : ℝ) Real.pi) ∨
      (α = 0 ∧ (β = 0 ∨ β = Real.pi)))
    (hγ : γ ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    semicircle3Open α β γ = eulerSph α β γ '' Set.Ioo (0 : ℝ) Real.pi := by
  have hazi : azi (sphParamSphere α β) = α := (azi_zen_sphParamSphere hαβ).1
  have hzen : zen (sphParamSphere α β) = β := (azi_zen_sphParamSphere hαβ).2
  have hP_eq : pointRot (sphParamSphere α β) = eulerRot α β 0 := by
    rw [pointRot_def, hazi, hzen]
  have hP := pointRot_mem_specialOrthogonalGroup (sphParamSphere α β)
  ext s
  rw [semicircle3Open_def, Set.mem_sdiff, semicircle3_def, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
  let s' : SFin 3 :=
    ⟨WithLp.toLp 2 ((pointRot (sphParamSphere α β))ᵀ *ᵥ s.1.ofLp),
      mem_sphere_so3T_mulVec hP s⟩
  have hs'_eq (ξ : ℝ) :
      ((pointRot (sphParamSphere α β))ᵀ *ᵥ (eulerSph α β γ ξ).1.ofLp) =
        (sphParam γ ξ).ofLp := by
    rw [coe_eulerSph, WithLp.ofLp_toLp, eulerRot_mulVec_sphParam_zero, ← hP_eq,
      Matrix.mulVec_mulVec, so3_T_mul hP, Matrix.one_mulVec]
  constructor
  · rintro ⟨hs_azi, hs_poles⟩
    have hs'_2_ne_one : s'.1 2 ≠ 1 := by
      intro h2
      have h01 : s'.1 0 = 0 ∧ s'.1 1 = 0 := by
        have hsq := (norm_eq_one_iff_dot s'.1).mp (mem_sphere_zero_iff_norm.mp s'.2)
        have hsum : s'.1 0 ^ 2 + s'.1 1 ^ 2 + s'.1 2 ^ 2 = 1 := by
          simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.vec3_dotProduct, sq] using hsq
        rw [h2, one_pow] at hsum
        exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (s'.1 1)]),
          sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (s'.1 0)])⟩
      have hs'_np : s'.1.ofLp = ![0, 0, 1] := by
        ext i; fin_cases i
        · exact h01.1
        · exact h01.2
        · exact h2
      apply hs_poles; left; apply Subtype.ext; apply WithLp.ofLp_injective 2
      calc s.1.ofLp = pointRot (sphParamSphere α β) *ᵥ ((pointRot (sphParamSphere α β))ᵀ *ᵥ
            s.1.ofLp) := by rw [Matrix.mulVec_mulVec, so3_mul_T hP, Matrix.one_mulVec]
        _ = pointRot (sphParamSphere α β) *ᵥ ![0, 0, 1] := by rw [← hs'_np]
        _ = (sphParamSphere α β).1.ofLp := pointRot_mulVec_northPole _
    have hs'_2_ne_neg_one : s'.1 2 ≠ -1 := by
      intro h2
      have h01 : s'.1 0 = 0 ∧ s'.1 1 = 0 := by
        have hsq := (norm_eq_one_iff_dot s'.1).mp (mem_sphere_zero_iff_norm.mp s'.2)
        have hsum : s'.1 0 ^ 2 + s'.1 1 ^ 2 + s'.1 2 ^ 2 = 1 := by
          simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.vec3_dotProduct, sq] using hsq
        rw [h2] at hsum
        exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (s'.1 1)]),
          sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (s'.1 0)])⟩
      have hs'_sp : s'.1.ofLp = -![0, 0, 1] := by
        ext i; fin_cases i
        · simp [h01.1]
        · simp [h01.2]
        · simp [h2]
      apply hs_poles; right; apply Subtype.ext; apply WithLp.ofLp_injective 2
      calc s.1.ofLp = pointRot (sphParamSphere α β) *ᵥ ((pointRot (sphParamSphere α β))ᵀ *ᵥ
            s.1.ofLp) := by rw [Matrix.mulVec_mulVec, so3_mul_T hP, Matrix.one_mulVec]
        _ = pointRot (sphParamSphere α β) *ᵥ (-![0, 0, 1]) := by rw [← hs'_sp]
        _ = -((sphParamSphere α β).1.ofLp) := by
          rw [Matrix.mulVec_neg, pointRot_mulVec_northPole]
    have hzen_mem : zen s' ∈ Set.Ioo (0 : ℝ) Real.pi := by
      have hcc := zen_mem_Icc s'
      refine ⟨lt_of_le_of_ne hcc.1 fun h0 ↦ hs'_2_ne_one ?_,
        lt_of_le_of_ne hcc.2 fun hπ ↦ hs'_2_ne_neg_one ?_⟩
      · rw [← cos_zen s', ← h0, Real.cos_zero]
      · rw [← cos_zen s', hπ, Real.cos_pi]
    refine ⟨zen s', hzen_mem, Subtype.ext <| WithLp.ofLp_injective 2 ?_⟩
    have hrec : s' = sphParamSphere γ (zen s') := by
      change azi s' = γ at hs_azi
      rw [← hs_azi]; exact (sphParamSphere_azi_zen s').symm
    have hs'_sph : (pointRot (sphParamSphere α β))ᵀ *ᵥ s.1.ofLp = (sphParam γ (zen s')).ofLp := by
      have h := congr_arg (fun w : SFin 3 ↦ (w : EFin 3).ofLp) hrec
      rw [coe_sphParamSphere] at h
      exact h
    rw [coe_eulerSph, WithLp.ofLp_toLp, eulerRot_mulVec_sphParam_zero, ← hP_eq, ← hs'_sph,
      Matrix.mulVec_mulVec, so3_mul_T hP, Matrix.one_mulVec]
  · rintro ⟨ξ, hξ, rfl⟩
    refine ⟨?_, ?_⟩
    · have hsub : (⟨WithLp.toLp 2 ((pointRot (sphParamSphere α β))ᵀ *ᵥ
            (eulerSph α β γ ξ).1.ofLp),
          mem_sphere_so3T_mulVec hP (eulerSph α β γ ξ)⟩ : SFin 3) = sphParamSphere γ ξ := by
        rw [Subtype.ext_iff, coe_sphParamSphere]
        exact WithLp.ofLp_injective 2 (hs'_eq ξ)
      rw [hsub]
      exact (azi_zen_sphParamSphere (Or.inl ⟨hγ, hξ⟩)).1
    · rintro (hpos | hneg)
      · have h2 := congr_fun (hs'_eq ξ) 2
        rw [hpos, pointRot_transpose_mulVec_self] at h2
        simp only [Matrix.cons_val_two, Matrix.tail_cons, ofLp_sphParam] at h2
        have hcos : Real.cos ξ = 1 := h2.symm
        have hlt : Real.cos ξ < 1 := by
          rw [← Real.cos_zero]
          exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hξ.1.le, hξ.2.le⟩ hξ.1
        linarith
      · have h2 := congr_fun (hs'_eq ξ) 2
        have hneg' : (eulerSph α β γ ξ).1.ofLp = -(sphParamSphere α β).1.ofLp :=
          congr_arg (fun w : SFin 3 ↦ w.1.ofLp) hneg
        rw [hneg', Matrix.mulVec_neg, pointRot_transpose_mulVec_self] at h2
        simp only [Pi.neg_apply, Matrix.cons_val_two, Matrix.tail_cons, ofLp_sphParam] at h2
        have hcos : Real.cos ξ = -1 := h2.symm
        have hgt : -1 < Real.cos ξ := by
          rw [← Real.cos_pi]
          exact Real.strictAntiOn_cos ⟨hξ.1.le, hξ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hξ.2
        linarith

/-! ## 2. Circle Parametrization and Equivalence with 3D Spherical Radon Transform -/

private lemma integral_toSphere_fin_two_eq (g : SFin 2 → ℝ) :
    ∫ w : SFin 2, g w ∂(volume : Measure (EFin 2)).toSphere =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g (TauCeti.circleSphereHomeomorph θ) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have h_univ : (volume : Measure (EFin 2)).toSphere Set.univ =
      ENNReal.ofReal (2 * Real.pi) := by
    rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
    simp [Real.Gamma_one]
  have h_meas : (volume : Measure (EFin 2)).toSphere =
      ENNReal.ofReal (2 * Real.pi) • TauCeti.Probability.uniformSphereMeasure (EFin 2) := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, h_univ, smul_smul,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr h2pi_pos).ne' ENNReal.ofReal_ne_top,
      one_smul]
  have _ : Fact (0 < 2 * Real.pi) := ⟨h2pi_pos⟩
  rw [h_meas, integral_smul_measure, ENNReal.toReal_ofReal h2pi_pos.le, smul_eq_mul,
    ← TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle,
    TauCeti.circleSphereHomeomorph.measurableEmbedding.integral_map,
    AddCircle.integral_haarAddCircle, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ h2pi_pos.ne', one_mul,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add]

/-- Any orthogonal unit pair `v, n ∈ 𝕊²` traces a unit circle `sin θ • v + cos θ • n ∈ 𝕊²`. -/
theorem mem_sphere_sin_smul_add_cos_smul {v n : SFin 3} (hvn : ⟪v.1, n.1⟫_ℝ = 0) (θ : ℝ) :
    Real.sin θ • v.1 + Real.cos θ • n.1 ∈ Metric.sphere (0 : EFin 3) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    @norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hvn, mul_zero, mul_zero,
    mul_zero, add_zero, norm_smul, norm_smul, norm_eq_of_mem_sphere v, norm_eq_of_mem_sphere n,
    mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    Real.sin_sq_add_cos_sq]

private noncomputable def orthoPlaneEquivFinThree {ξ v n : SFin 3}
    (hξv : ⟪ξ.1, v.1⟫_ℝ = 0) (hξn : ⟪ξ.1, n.1⟫_ℝ = 0) (hvn : ⟪v.1, n.1⟫_ℝ = 0) :
    EFin 2 ≃ₗᵢ[ℝ] (ℝ ∙ ξ.1)ᗮ :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := fun w ↦ ⟨w 0 • n.1 + w 1 • v.1, by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_add_right,
          real_inner_smul_right, real_inner_smul_right, hξn, hξv, mul_zero, mul_zero, add_zero]⟩
      map_add' := fun x y ↦ Subtype.ext <| by
        change (x 0 + y 0) • n.1 + (x 1 + y 1) • v.1 =
          (x 0 • n.1 + x 1 • v.1) + (y 0 • n.1 + y 1 • v.1)
        rw [add_smul, add_smul]; abel
      map_smul' := fun c x ↦ Subtype.ext <| by
        change (c * x 0) • n.1 + (c * x 1) • v.1 = c • (x 0 • n.1 + x 1 • v.1)
        rw [mul_smul, mul_smul, smul_add]
      norm_map' := fun w ↦ by
        change ‖w 0 • n.1 + w 1 • v.1‖ = ‖w‖
        have hnv : ⟪n.1, v.1⟫_ℝ = 0 := by rw [real_inner_comm]; exact hvn
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), @norm_add_sq_real,
          real_inner_smul_left, real_inner_smul_right, hnv, mul_zero, mul_zero, mul_zero,
          add_zero, norm_smul, norm_smul, norm_eq_of_mem_sphere n, norm_eq_of_mem_sphere v,
          mul_one, mul_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] }
    (by
      have hξ_ne : ξ.1 ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere ξ; simp [h0] at h1
      have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ξ.1)
      rw [finrank_span_singleton hξ_ne, finrank_euclideanSpace_fin] at h
      rw [finrank_euclideanSpace_fin]; omega)

private lemma integral_toSphere_ortho_fin_three {ξ v n : SFin 3}
    (hξv : ⟪ξ.1, v.1⟫_ℝ = 0) (hξn : ⟪ξ.1, n.1⟫_ℝ = 0) (hvn : ⟪v.1, n.1⟫_ℝ = 0)
    (g : Metric.sphere (0 : (ℝ ∙ ξ.1)ᗮ) 1 → ℝ) :
    ∫ u : Metric.sphere (0 : (ℝ ∙ ξ.1)ᗮ) 1, g u ∂(volume : Measure (ℝ ∙ ξ.1)ᗮ).toSphere =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        g ((orthoPlaneEquivFinThree hξv hξn hvn).unitSphereEquiv
          (TauCeti.circleSphereHomeomorph θ)) := by
  let e := orthoPlaneEquivFinThree hξv hξn hvn
  have hmap : (volume : Measure (EFin 2)).toSphere.map e.unitSphereEquiv =
      (volume : Measure (ℝ ∙ ξ.1)ᗮ).toSphere := by
    rw [show (e.unitSphereEquiv : SFin 2 → Metric.sphere (0 : (ℝ ∙ ξ.1)ᗮ) 1) =
        Subtype.map e (fun x hx ↦ by simpa using hx) from funext fun _ ↦ Subtype.ext (by simp),
      e.map_toSphere _, e.measurePreserving.map_eq]
  have hemb : MeasurableEmbedding e.unitSphereEquiv := by
    rw [show e.unitSphereEquiv = (e.unitSphereIsometryEquiv.toHomeomorph : _ → _) from
      funext fun _ ↦ Subtype.ext (by simp)]
    exact e.unitSphereIsometryEquiv.toHomeomorph.measurableEmbedding
  rw [← hmap, hemb.integral_map]
  exact integral_toSphere_fin_two_eq (fun w ↦ g (e.unitSphereEquiv w))

private lemma coe_orthoSphereIncl_orthoPlaneEquiv_circle {ξ v n : SFin 3}
    (hξv : ⟪ξ.1, v.1⟫_ℝ = 0) (hξn : ⟪ξ.1, n.1⟫_ℝ = 0) (hvn : ⟪v.1, n.1⟫_ℝ = 0)
    (θ : ℝ) :
    Convex.orthoSphereIncl ξ
        ((orthoPlaneEquivFinThree hξv hξn hvn).unitSphereEquiv
          (TauCeti.circleSphereHomeomorph θ)) =
      ⟨Real.sin θ • v.1 + Real.cos θ • n.1, mem_sphere_sin_smul_add_cos_smul hvn θ⟩ := by
  ext i
  rw [Convex.coe_orthoSphereIncl, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
  change (TauCeti.circleSphereHomeomorph θ).1 0 * n.1 i +
      (TauCeti.circleSphereHomeomorph θ).1 1 * v.1 i =
    Real.sin θ * v.1 i + Real.cos θ * n.1 i
  rw [TauCeti.circleSphereHomeomorph_coe]; simp [add_comm]

/-- Circle integral representation of the 3D Funk transform. -/
theorem funkTransform_fin_three_eq_intervalIntegral (f : SFin 3 → ℝ)
    {ξ v n : SFin 3} (hξv : ⟪ξ.1, v.1⟫_ℝ = 0) (hξn : ⟪ξ.1, n.1⟫_ℝ = 0)
    (hvn : ⟪v.1, n.1⟫_ℝ = 0) :
    Convex.funkTransform f ξ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f ⟨Real.sin θ • v.1 + Real.cos θ • n.1, mem_sphere_sin_smul_add_cos_smul hvn θ⟩ := by
  rw [Convex.funkTransform_def, integral_toSphere_ortho_fin_three hξv hξn hvn]
  simp_rw [coe_orthoSphereIncl_orthoPlaneEquiv_circle hξv hξn hvn]

/-- Circle integral representation of the 3D unweighted hemispherical transform over `[0, π]`. -/
theorem hemisphericalTransform_fin_three_eq_intervalIntegral (f : SFin 3 → ℝ)
    {ξ v n : SFin 3} (hξv : ⟪ξ.1, v.1⟫_ℝ = 0) (hξn : ⟪ξ.1, n.1⟫_ℝ = 0)
    (hvn : ⟪v.1, n.1⟫_ℝ = 0) :
    Convex.hemisphericalTransform f ξ v =
      ∫ θ in (0 : ℝ)..Real.pi,
        f ⟨Real.sin θ • v.1 + Real.cos θ • n.1, mem_sphere_sin_smul_add_cos_smul hvn θ⟩ := by
  let e := orthoPlaneEquivFinThree hξv hξn hvn
  have hm_hemi : MeasurableSet (Convex.hemisphericalSet ξ v) := by
    rw [Convex.hemisphericalSet_def]
    exact (isClosed_le continuous_const <|
      (continuous_subtype_val.comp (Convex.continuous_orthoSphereIncl ξ)).inner
        continuous_const).measurableSet
  have hm_sin : MeasurableSet {θ : ℝ | 0 ≤ Real.sin θ} :=
    (isClosed_le continuous_const Real.continuous_sin).measurableSet
  have hind_eq (θ : ℝ) :
      (Convex.hemisphericalSet ξ v).indicator
          (fun u ↦ f (Convex.orthoSphereIncl ξ u))
          (e.unitSphereEquiv (TauCeti.circleSphereHomeomorph θ)) =
        {θ : ℝ | 0 ≤ Real.sin θ}.indicator
          (fun θ ↦ f ⟨Real.sin θ • v.1 + Real.cos θ • n.1,
            mem_sphere_sin_smul_add_cos_smul hvn θ⟩) θ := by
    have himg : Convex.orthoSphereIncl ξ (e.unitSphereEquiv (TauCeti.circleSphereHomeomorph θ)) =
        ⟨Real.sin θ • v.1 + Real.cos θ • n.1, mem_sphere_sin_smul_add_cos_smul hvn θ⟩ :=
      coe_orthoSphereIncl_orthoPlaneEquiv_circle hξv hξn hvn θ
    have hin : ⟪(Convex.orthoSphereIncl ξ (e.unitSphereEquiv
          (TauCeti.circleSphereHomeomorph θ)) : EFin 3), v.1⟫_ℝ = Real.sin θ := by
      rw [himg]; change ⟪Real.sin θ • v.1 + Real.cos θ • n.1, v.1⟫_ℝ = Real.sin θ
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere v, real_inner_comm, hvn]
      ring
    by_cases hθ : 0 ≤ Real.sin θ
    · have hmem : e.unitSphereEquiv (TauCeti.circleSphereHomeomorph θ) ∈
          Convex.hemisphericalSet ξ v := by
        rw [Convex.mem_hemisphericalSet_iff, hin]; exact hθ
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hθ, himg]
    · have hnmem : e.unitSphereEquiv (TauCeti.circleSphereHomeomorph θ) ∉
          Convex.hemisphericalSet ξ v := by
        rw [Convex.mem_hemisphericalSet_iff, hin]; exact hθ
      rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hθ]
  have hae_set : (Set.Ioc (0 : ℝ) (2 * Real.pi) ∩ {θ : ℝ | 0 ≤ Real.sin θ}) =ᵐ[volume]
      Set.Ioc (0 : ℝ) Real.pi := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (t := {(2 * Real.pi : ℝ)}) (fun θ hθ ↦ ?_) (by simp),
      measure_mono_null (t := ∅) (fun θ hθ ↦ ?_) (by simp)⟩
    · rcases hθ with ⟨⟨⟨h0, h2π⟩, hsin⟩, hnπ⟩
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnπ
      have hπ : Real.pi < θ := hnπ.resolve_left (not_le_of_gt h0)
      by_contra hne
      have hlt : θ < 2 * Real.pi := lt_of_le_of_ne h2π hne
      have hneg : Real.sin θ < 0 := by
        have h1 : 0 < Real.sin (2 * Real.pi - θ) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        rw [Real.sin_two_pi_sub] at h1; linarith
      exact not_lt_of_ge hsin hneg
    · exfalso; apply hθ.2
      exact ⟨⟨hθ.1.1, hθ.1.2.trans (by linarith [Real.pi_pos])⟩,
        Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.1.le hθ.1.2⟩
  rw [Convex.hemisphericalTransform_def, ← integral_indicator hm_hemi,
    integral_toSphere_ortho_fin_three hξv hξn hvn,
    intervalIntegral.integral_congr fun θ _ ↦ hind_eq θ,
    intervalIntegral.integral_of_le Real.two_pi_pos.le,
    setIntegral_indicator hm_sin, setIntegral_congr_set hae_set,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]

private lemma eulerSph_eq_sin_smul_add_cos_smul
    {U : TauCeti.stiefel (EFin 3) 2} {z : SFin 2} {α β γ : ℝ}
    (hαβ : (α ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ β ∈ Set.Ioo (0 : ℝ) Real.pi) ∨
      (α = 0 ∧ (β = 0 ∨ β = Real.pi)))
    (hn : normalVec U = sphParamSphere α β)
    (hz : (sliceApply U z.1).ofLp = pointRot (normalVec U) *ᵥ (sphParam γ (Real.pi / 2)).ofLp)
    (θ : ℝ) :
    (eulerSph α β γ θ : EFin 3) =
      Real.sin θ • sliceApply U z.1 + Real.cos θ • (normalVec U : EFin 3) := by
  have hazi : azi (normalVec U) = α := by rw [hn]; exact (azi_zen_sphParamSphere hαβ).1
  have hzen : zen (normalVec U) = β := by rw [hn]; exact (azi_zen_sphParamSphere hαβ).2
  have hdec : (sphParam γ θ).ofLp =
      Real.sin θ • (sphParam γ (Real.pi / 2)).ofLp + Real.cos θ • ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [smul_eq_mul, mul_comm]
  apply WithLp.ofLp_injective 2
  rw [coe_eulerSph, WithLp.ofLp_toLp, eulerRot_mulVec_sphParam_zero, ← hazi, ← hzen,
    ← pointRot_def, hdec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ← hz,
    pointRot_mulVec_northPole]
  rfl

private lemma inner_planePerpVec_normalVec_zero (U : TauCeti.stiefel (EFin 3) 2) (z : SFin 2) :
    let hU := TauCeti.mem_stiefel_two_iff.mp U.2
    ⟪(Convex.planePerpVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z : EFin 3),
      (normalVec U : EFin 3)⟫_ℝ = 0 := by
  intro hU
  have hmem : (Convex.planePerpVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z : EFin 3) ∈
      slicePlane U := by
    rw [Convex.coe_planePerpVec, mem_slicePlane_iff]
    exact ⟨WithLp.toLp 2 ![-(z.1 1), z.1 0], by simp [sliceApply_def]⟩
  rw [real_inner_comm]
  exact (mem_slicePlane_iff_inner_normalVec_eq_zero U _).mp hmem

private lemma inner_planeCircleVec_normalVec_zero (U : TauCeti.stiefel (EFin 3) 2) (z : SFin 2) :
    let hU := TauCeti.mem_stiefel_two_iff.mp U.2
    ⟪(Convex.planeCircleVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z : EFin 3),
      (normalVec U : EFin 3)⟫_ℝ = 0 := by
  intro hU
  have hmem : (Convex.planeCircleVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z : EFin 3) ∈
      slicePlane U := by
    rw [Convex.coe_planeCircleVec, ← sliceApply_def]
    exact sliceApply_mem_slicePlane U z.1
  rw [real_inner_comm]
  exact (mem_slicePlane_iff_inner_normalVec_eq_zero U _).mp hmem

private lemma azi_zen_mem_domain (s : SFin 3) :
    (azi s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ zen s ∈ Set.Ioo (0 : ℝ) Real.pi) ∨
      (azi s = 0 ∧ (zen s = 0 ∨ zen s = Real.pi)) := by
  by_cases hxy : s.1 0 = 0 ∧ s.1 1 = 0
  · right; refine ⟨azi_of_xy_eq_zero hxy.1 hxy.2, ?_⟩
    have hsq : s.1 2 ^ 2 = 1 := by
      have hs := (norm_eq_one_iff_dot s.1).mp (mem_sphere_zero_iff_norm.mp s.2)
      have hsum : s.1 0 ^ 2 + s.1 1 ^ 2 + s.1 2 ^ 2 = 1 := by
        simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.vec3_dotProduct, sq] using hs
      rw [hxy.1, hxy.2] at hsum; linarith
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · left; rw [zen_def, h1, Real.arccos_one]
    · right; rw [zen_def, h1, Real.arccos_neg_one]
  · left; refine ⟨azi_mem_Ico s, ?_⟩
    have hcc := zen_mem_Icc s
    refine ⟨lt_of_le_of_ne hcc.1 fun h0 ↦ hxy ?_, lt_of_le_of_ne hcc.2 fun hπ ↦ hxy ?_⟩
    · have hsin : Real.sin (zen s) = 0 := by rw [← h0, Real.sin_zero]
      have hx := cos_azi_mul_sin_zen s
      have hy := sin_azi_mul_sin_zen s
      rw [hsin, mul_zero] at hx hy; exact ⟨hx.symm, hy.symm⟩
    · have hsin : Real.sin (zen s) = 0 := by rw [hπ, Real.sin_pi]
      have hx := cos_azi_mul_sin_zen s
      have hy := sin_azi_mul_sin_zen s
      rw [hsin, mul_zero] at hx hy; exact ⟨hx.symm, hy.symm⟩

private lemma sliceApply_sphere_inner_normalVec_zero
    (U : TauCeti.stiefel (EFin 3) 2) (z : SFin 2) :
    ⟪sliceApply U z.1, (normalVec U : EFin 3)⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact (mem_slicePlane_iff_inner_normalVec_eq_zero U _).mp (sliceApply_mem_slicePlane U z.1)

private lemma radonTransformUnweighted_fin_three_eq_intervalIntegral (f : SFin 3 → ℝ)
    (U : TauCeti.stiefel (EFin 3) 2) (z : SFin 2) :
    radonTransformUnweighted f U z =
      ∫ θ in (0 : ℝ)..Real.pi,
        f ⟨Real.sin θ • sliceApply U z.1 + Real.cos θ • (normalVec U : EFin 3),
          mem_sphere_sin_smul_add_cos_smul (v := ⟨sliceApply U z.1, by simp⟩)
            (sliceApply_sphere_inner_normalVec_zero U z) θ⟩ := by
  have hU := TauCeti.mem_stiefel_two_iff.mp U.2
  rw [radonTransformUnweighted_def]
  dsimp only
  rw [hemisphericalTransform_fin_three_eq_intervalIntegral f
    (Convex.inner_planePerpVec_planeCircleVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z)
    (inner_planePerpVec_normalVec_zero U z) (inner_planeCircleVec_normalVec_zero U z)]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  congr 1; apply Subtype.ext; dsimp only; rw [Convex.coe_planeCircleVec, sliceApply_def]

private lemma funkTransform_planePerpVec_fin_three_eq_intervalIntegral (f : SFin 3 → ℝ)
    (U : TauCeti.stiefel (EFin 3) 2) (z : SFin 2) :
    let hU := TauCeti.mem_stiefel_two_iff.mp U.2
    Convex.funkTransform f (Convex.planePerpVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f ⟨Real.sin θ • sliceApply U z.1 + Real.cos θ • (normalVec U : EFin 3),
          mem_sphere_sin_smul_add_cos_smul (v := ⟨sliceApply U z.1, by simp⟩)
            (sliceApply_sphere_inner_normalVec_zero U z) θ⟩ := by
  intro hU
  rw [funkTransform_fin_three_eq_intervalIntegral f
    (Convex.inner_planePerpVec_planeCircleVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z)
    (inner_planePerpVec_normalVec_zero U z) (inner_planeCircleVec_normalVec_zero U z)]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  congr 1; apply Subtype.ext; dsimp only; rw [Convex.coe_planeCircleVec, sliceApply_def]

/-- Proposition `L924–935`: `4 * π * 𝒰𝒲 f (α*, β*, γ) = ℛ f (U, z)` for corresponding
parameters `(α*, β*, γ)` and `(U, z)`. -/
theorem radonTransformUnweighted_eq_four_pi_mul_semicircleTransformUnnorm (f : SFin 3 → ℝ)
    {U : TauCeti.stiefel (EFin 3) 2} {z : SFin 2} {α β γ : ℝ}
    (hαβ : (α ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ β ∈ Set.Ioo (0 : ℝ) Real.pi) ∨
      (α = 0 ∧ (β = 0 ∨ β = Real.pi)))
    (hn : normalVec U = sphParamSphere α β)
    (hz : (sliceApply U z.1).ofLp = pointRot (normalVec U) *ᵥ (sphParam γ (Real.pi / 2)).ofLp) :
    4 * Real.pi * semicircleTransformUnnorm f α β γ = radonTransformUnweighted f U z := by
  rw [radonTransformUnweighted_fin_three_eq_intervalIntegral f U z,
    semicircleTransformUnnorm_def, ← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  congr 1; apply Subtype.ext
  exact eulerSph_eq_sin_smul_add_cos_smul hαβ hn hz θ

/-- Equivalent division form `𝒰𝒲 f (α*, β*, γ) = (1 / (4 * π)) * ℛ f (U, z)` of Proposition
`L924`. -/
theorem semicircleTransformUnnorm_eq_radonTransformUnweighted (f : SFin 3 → ℝ)
    {U : TauCeti.stiefel (EFin 3) 2} {z : SFin 2} {α β γ : ℝ}
    (hαβ : (α ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ β ∈ Set.Ioo (0 : ℝ) Real.pi) ∨
      (α = 0 ∧ (β = 0 ∨ β = Real.pi)))
    (hn : normalVec U = sphParamSphere α β)
    (hz : (sliceApply U z.1).ofLp = pointRot (normalVec U) *ᵥ (sphParam γ (Real.pi / 2)).ofLp) :
    semicircleTransformUnnorm f α β γ =
      (1 / (4 * Real.pi)) * radonTransformUnweighted f U z := by
  rw [← radonTransformUnweighted_eq_four_pi_mul_semicircleTransformUnnorm f hαβ hn hz,
    ← mul_assoc, one_div_mul_cancel (by positivity), one_mul]

/-- Existential Proposition `L924` matching `trans_param_1_forward`. -/
theorem exists_radonTransformUnweighted_eq_four_pi_mul_semicircleTransformUnnorm
    (f : SFin 3 → ℝ) (U : TauCeti.stiefel (EFin 3) 2) (z : SFin 2) :
    ∃ α ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∃ β ∈ Set.Icc (0 : ℝ) Real.pi,
      ∃ γ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        normalVec U = sphParamSphere α β ∧
          (sliceApply U z.1).ofLp =
            pointRot (normalVec U) *ᵥ (sphParam γ (Real.pi / 2)).ofLp ∧
          4 * Real.pi * semicircleTransformUnnorm f α β γ = radonTransformUnweighted f U z := by
  let p : Metric.sphere (0 : EFin 3) 1 := ⟨sliceApply U z.1, by simp⟩
  have hp_mem : p ∈ greatCircle U := by
    rw [mem_greatCircle_iff]; exact sliceApply_mem_slicePlane U _
  set γ := (greatCircleEquivIco U).symm ⟨p, hp_mem⟩
  have hn : normalVec U = sphParamSphere (azi (normalVec U)) (zen (normalVec U)) :=
    (sphParamSphere_azi_zen (normalVec U)).symm
  have hz : (sliceApply U z.1).ofLp =
      pointRot (normalVec U) *ᵥ (sphParam γ.1 (Real.pi / 2)).ofLp := by
    have h := congr_arg (fun q : greatCircle U ↦ (q.1 : EFin 3).ofLp)
      ((greatCircleEquivIco U).apply_symm_apply ⟨p, hp_mem⟩)
    rw [greatCircleEquivIco_apply U γ] at h
    exact h.symm
  exact ⟨azi (normalVec U), azi_mem_Ico _, zen (normalVec U), zen_mem_Icc _, γ.1, γ.2, hn, hz,
    radonTransformUnweighted_eq_four_pi_mul_semicircleTransformUnnorm f
      (azi_zen_mem_domain (normalVec U)) hn hz⟩

private lemma matSph_eq_sin_smul_add_cos_smul
    (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (θ : ℝ) :
    (matSph Q θ : EFin 3) =
      Real.sin θ • WithLp.toLp 2 (Q.1 *ᵥ ![1, 0, 0]) +
        Real.cos θ • WithLp.toLp 2 (Q.1 *ᵥ ![0, 0, 1]) := by
  have hsp : (sphParam 0 θ).ofLp = Real.sin θ • ![1, 0, 0] + Real.cos θ • ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [smul_eq_mul]
  apply WithLp.ofLp_injective 2
  rw [coe_matSph, WithLp.ofLp_toLp, hsp, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul]
  rfl

/-- Matrix-form equivalence `4 * π * 𝒰𝒲 f (Q) = ℛ f (U, z)` when the first column of `Q` aligns
with `U z` and the third column of `Q` aligns with `n_U`. -/
theorem radonTransformUnweighted_eq_four_pi_mul_semicircleTransformUnnormMat (f : SFin 3 → ℝ)
    {U : TauCeti.stiefel (EFin 3) 2} {z : SFin 2}
    {Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hn : (normalVec U : EFin 3).ofLp = Q.1 *ᵥ ![0, 0, 1])
    (hz : (sliceApply U z.1).ofLp = Q.1 *ᵥ ![1, 0, 0]) :
    4 * Real.pi * semicircleTransformUnnormMat f Q = radonTransformUnweighted f U z := by
  rw [radonTransformUnweighted_fin_three_eq_intervalIntegral f U z,
    semicircleTransformUnnormMat_def, ← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  congr 1; apply Subtype.ext; apply WithLp.ofLp_injective 2
  rw [matSph_eq_sin_smul_add_cos_smul Q θ, ← hn, ← hz]

/-- Converse `SO(3)` correspondence: every `Q ∈ SO(3)` arises from a pair `(U, z) ∈ V₂(ℝ³) × 𝕊¹`
with `𝒰𝒲 f (Q) = (1 / (4 * π)) * ℛ f (U, z)` for all `f`. -/
theorem exists_stiefel_circle_semicircleTransformUnnormMat_eq
    (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ (U : TauCeti.stiefel (EFin 3) 2) (z : SFin 2), ∀ f : SFin 3 → ℝ,
      semicircleTransformUnnormMat f Q = (1 / (4 * Real.pi)) * radonTransformUnweighted f U z := by
  let p := (eulerRotEquivSO3.symm Q).1
  let γ := (eulerRotEquivSO3.symm Q).2
  have hQ_eq : Q = eulerRotEquivSO3 (p, γ) := (eulerRotEquivSO3.apply_symm_apply Q).symm
  have hQ_mat : Q.1 = eulerRot (azi p) (zen p) γ.1 :=
    (congrArg Subtype.val hQ_eq).trans (eulerRotEquivSO3_apply (p, γ))
  obtain ⟨z, U, hn, hz⟩ := trans_param_1_converse (azi_mem_Ico p) (zen_mem_Icc p) γ.2
  refine ⟨U, z, fun f ↦ ?_⟩
  have hmat : semicircleTransformUnnormMat f Q =
      semicircleTransformUnnorm f (azi p) (zen p) γ.1 := by
    rw [semicircleTransformUnnorm_eq_mat]
    congr 1; exact Subtype.ext hQ_mat
  rw [hmat]
  exact semicircleTransformUnnorm_eq_radonTransformUnweighted f (azi_zen_mem_domain p) hn hz

/-! ## 3. Meridian Antipodal Sum vs. Erroneous Remark `L937–945` -/

private lemma planePerpVec_neg_gen {d : ℕ} (U : TauCeti.stiefel (EFin d) 2) (z : SFin 2) :
    let hU := TauCeti.mem_stiefel_two_iff.mp U.2
    Convex.planePerpVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 (-z) =
      -Convex.planePerpVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z := by
  intro hU; ext i
  rw [Convex.coe_planePerpVec]
  change (-( (-z : SFin 2).1 1) • U.1 0 + (-z : SFin 2).1 0 • U.1 1) i =
    -((Convex.planePerpVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z : EFin d) i)
  rw [Convex.coe_planePerpVec]
  have h0 : (-z : SFin 2).1 0 = -(z.1 0) := rfl
  have h1 : (-z : SFin 2).1 1 = -(z.1 1) := rfl
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0, h1]
  ring

private lemma planeCircleVec_neg_gen {d : ℕ} (U : TauCeti.stiefel (EFin d) 2) (z : SFin 2) :
    let hU := TauCeti.mem_stiefel_two_iff.mp U.2
    Convex.planeCircleVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 (-z) =
      -Convex.planeCircleVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z := by
  intro hU; ext i
  rw [Convex.coe_planeCircleVec]
  change ((-z : SFin 2).1 0 • U.1 0 + (-z : SFin 2).1 1 • U.1 1) i =
    -((Convex.planeCircleVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z : EFin d) i)
  rw [Convex.coe_planeCircleVec]
  have h0 : (-z : SFin 2).1 0 = -(z.1 0) := rfl
  have h1 : (-z : SFin 2).1 1 = -(z.1 1) := rfl
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0, h1]
  ring

/-- True antipodal sum identity (`L943` corrected): for any `d ≥ 2`, continuous `f`, `U ∈ V₂(ℝᵈ)`,
and `z ∈ 𝕊¹`, `ℛ f (U, z) + ℛ f (U, -z)` is the Funk transform around the meridian normal
`Convex.planePerpVec U z` (not `normalVec U`). -/
theorem radonTransformUnweighted_add_neg_eq_funkTransform_planePerpVec {d : ℕ} (hd : 2 ≤ d)
    {f : SFin d → ℝ} (hf : Continuous f) (U : TauCeti.stiefel (EFin d) 2) (z : SFin 2) :
    let hU := TauCeti.mem_stiefel_two_iff.mp U.2
    radonTransformUnweighted f U z + radonTransformUnweighted f U (-z) =
      Convex.funkTransform f
        (Convex.planePerpVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z) := by
  intro hU
  rw [radonTransformUnweighted_def]
  dsimp only
  rw [planePerpVec_neg_gen U z, planeCircleVec_neg_gen U z, hemisphericalTransform_neg_left]
  exact Convex.hemisphericalTransform_add_neg_eq_funkTransform
    (by rw [finrank_euclideanSpace_fin]; exact hd) hf
    (Convex.inner_planePerpVec_planeCircleVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z)

/-- In `d = 3`, the meridian normal `Convex.planePerpVec U z` is orthogonal to `normalVec U`. -/
theorem inner_planePerpVec_normalVec_eq_zero (U : TauCeti.stiefel (EFin 3) 2) (z : SFin 2) :
    let hU := TauCeti.mem_stiefel_two_iff.mp U.2
    ⟪(Convex.planePerpVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z : EFin 3),
      (normalVec U : EFin 3)⟫_ℝ = 0 :=
  inner_planePerpVec_normalVec_zero U z

private lemma integral_cos_sq_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 = Real.pi := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x : ℝ ↦ (x + Real.sin x * Real.cos x) / 2) (Real.cos θ ^ 2) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 θ := hasDerivAt_id θ
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin x * Real.cos x)
        (Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ)) θ :=
      (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)
    have h3 : HasDerivAt (fun x : ℝ ↦ (x + Real.sin x * Real.cos x) / 2)
        ((1 + (Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ))) / 2) θ :=
      (h1.add h2).div_const 2
    convert h3 using 1
    linear_combination (1 / 2 : ℝ) * (Real.sin_sq_add_cos_sq θ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.pow 2).intervalIntegrable 0 (2 * Real.pi))]
  simp [Real.sin_two_pi]

/-- Erratum disproof for `arXiv_LSSOT.tex:943`: for `f(s) = s₂²`, `U = [e₀, e₁]`, `z = e₀`,
`Convex.funkTransform f (normalVec U) = 0 ≠ π = ℛ f (U, z) + ℛ f (U, -z)`. -/
theorem funkTransform_normalVec_ne_radonTransformUnweighted_add_neg :
    ∃ (f : SFin 3 → ℝ) (U : TauCeti.stiefel (EFin 3) 2) (z : SFin 2),
      Continuous f ∧
      Convex.funkTransform f (normalVec U) = 0 ∧
      radonTransformUnweighted f U z + radonTransformUnweighted f U (-z) = Real.pi ∧
      Convex.funkTransform f (normalVec U) ≠
        radonTransformUnweighted f U z + radonTransformUnweighted f U (-z) := by
  let f : SFin 3 → ℝ := fun s ↦ s.1 2 ^ 2
  have hf_cont : Continuous f :=
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val).pow 2
  let U : TauCeti.stiefel (EFin 3) 2 :=
    ⟨![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1], by
      rw [TauCeti.mem_stiefel_two_euclideanSpace_iff]; simp⟩
  let z : SFin 2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hn_eq : (normalVec U : EFin 3) = EuclideanSpace.single 2 1 := by
    ext i; rw [coe_normalVec]
    have h0 : (U.1 0).ofLp = ![1, 0, 0] := by ext j; fin_cases j <;> simp [U]
    have h1 : (U.1 1).ofLp = ![0, 1, 0] := by ext j; fin_cases j <;> simp [U]
    simp only [h0, h1, cross_apply]
    fin_cases i <;> simp
  have hfunk_zero : Convex.funkTransform f (normalVec U) = 0 := by
    rw [Convex.funkTransform_def]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    have hu_orth : ⟪(Convex.orthoSphereIncl (normalVec U) u : EFin 3),
        (normalVec U : EFin 3)⟫_ℝ = 0 := Convex.inner_orthoSphereIncl_eq_zero (normalVec U) u
    rw [hn_eq, EuclideanSpace.inner_single_right] at hu_orth
    simp only [starRingEnd_apply, star_trivial, one_mul] at hu_orth
    change (Convex.orthoSphereIncl (normalVec U) u : EFin 3) 2 ^ 2 = 0
    rw [hu_orth, zero_pow two_ne_zero]
  have hsum_pi : radonTransformUnweighted f U z + radonTransformUnweighted f U (-z) = Real.pi := by
    rw [radonTransformUnweighted_add_neg_eq_funkTransform_planePerpVec (by omega) hf_cont U z,
      funkTransform_planePerpVec_fin_three_eq_intervalIntegral f U z]
    have hv2 : sliceApply U z.1 2 = 0 := by
      rw [sliceApply_def]; simp [U, z]
    have hcongr (θ : ℝ) :
        f ⟨Real.sin θ • sliceApply U z.1 + Real.cos θ • (normalVec U : EFin 3),
            mem_sphere_sin_smul_add_cos_smul (v := ⟨sliceApply U z.1, by simp⟩)
              (sliceApply_sphere_inner_normalVec_zero U z) θ⟩ = Real.cos θ ^ 2 := by
      change (Real.sin θ * sliceApply U z.1 2 + Real.cos θ * (normalVec U : EFin 3) 2) ^ 2 =
        Real.cos θ ^ 2
      rw [hv2, hn_eq]; simp
    simp_rw [hcongr]
    exact integral_cos_sq_two_pi
  refine ⟨f, U, z, hf_cont, hfunk_zero, hsum_pi, ?_⟩
  rw [hfunk_zero, hsum_pi]
  exact Real.pi_ne_zero.symm

/-! ## 4. Erratum Disproof of Normalized Semicircle Formula `L907` vs. `L964` -/

private lemma eulerSph_zero_pi_div_two_zero (ξ : ℝ) :
    (eulerSph 0 (Real.pi / 2) 0 ξ : EFin 3) = WithLp.toLp 2 ![Real.cos ξ, 0, -Real.sin ξ] := by
  apply WithLp.ofLp_injective 2
  rw [coe_eulerSph, WithLp.ofLp_toLp, WithLp.ofLp_toLp, eulerRot_def, rotZ_zero, Matrix.one_mul,
    Matrix.mul_one]
  ext i; fin_cases i <;>
    simp [rotY_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Erratum disproof for `arXiv_LSSOT.tex:907` vs. `964`: for `f(s) = s₂²` and
`Q = Ψ(0, π/2, 0)`, `𝒲 f (0, π/2, 0) = 1 / (6π) ≠ 1 / (3π) = 𝒲_mat f (Q)`. -/
theorem semicircleTransformNorm_ne_semicircleTransformNormMat :
    let f : SFin 3 → ℝ := fun s ↦ s.1 2 ^ 2
    let Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      ⟨eulerRot 0 (Real.pi / 2) 0, eulerRot_mem_specialOrthogonalGroup 0 (Real.pi / 2) 0⟩
    Continuous f ∧
      semicircleTransformNorm f 0 (Real.pi / 2) 0 = 1 / (6 * Real.pi) ∧
      semicircleTransformNormMat f Q = 1 / (3 * Real.pi) ∧
      semicircleTransformNorm f 0 (Real.pi / 2) 0 ≠ semicircleTransformNormMat f Q := by
  intro f Q
  have hf_cont : Continuous f :=
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val).pow 2
  have hpi2_nonneg : 0 ≤ Real.pi / 2 := div_nonneg Real.pi_pos.le (by norm_num)
  have hpi2_le_pi : Real.pi / 2 ≤ Real.pi := half_le_self Real.pi_pos.le
  have h_euler_cont : Continuous (fun ξ : ℝ ↦ eulerSph 0 (Real.pi / 2) 0 ξ) := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.congr ?_ (fun ξ ↦ (eulerSph_zero_pi_div_two_zero ξ).symm)
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact Real.continuous_cos
      · exact continuous_const
      · exact Real.continuous_sin.neg)
  have h_zen_cont : Continuous (fun s : SFin 3 ↦ zen s) := by
    refine Continuous.congr ?_ (fun s ↦ (zen_def s).symm)
    exact Real.continuous_arccos.comp
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val)
  have h_int_euler : Continuous (fun ξ : ℝ ↦
      f (eulerSph 0 (Real.pi / 2) 0 ξ) * Real.sin (zen (eulerSph 0 (Real.pi / 2) 0 ξ))) :=
    (hf_cont.comp h_euler_cont).mul (Real.continuous_sin.comp (h_zen_cont.comp h_euler_cont))
  have h_sin_zen_sq (ξ : ℝ) :
      Real.sin (zen (eulerSph 0 (Real.pi / 2) 0 ξ)) ^ 2 = Real.cos ξ ^ 2 := by
    have hcos := cos_zen (eulerSph 0 (Real.pi / 2) 0 ξ)
    have h2 : (eulerSph 0 (Real.pi / 2) 0 ξ).1 2 = -Real.sin ξ := by
      rw [eulerSph_zero_pi_div_two_zero]; rfl
    rw [h2] at hcos
    have h1 := Real.sin_sq_add_cos_sq (zen (eulerSph 0 (Real.pi / 2) 0 ξ))
    rw [hcos, neg_sq] at h1
    linarith [h1, Real.sin_sq_add_cos_sq ξ]
  have hf_val (ξ : ℝ) : f (eulerSph 0 (Real.pi / 2) 0 ξ) = Real.sin ξ ^ 2 := by
    dsimp only [f]; rw [eulerSph_zero_pi_div_two_zero]; simp
  have h_left :
      ∫ ξ in (0 : ℝ)..(Real.pi / 2),
          f (eulerSph 0 (Real.pi / 2) 0 ξ) * Real.sin (zen (eulerSph 0 (Real.pi / 2) 0 ξ)) =
        1 / 3 := by
    have h_eq : Set.EqOn
        (fun ξ ↦ f (eulerSph 0 (Real.pi / 2) 0 ξ) *
          Real.sin (zen (eulerSph 0 (Real.pi / 2) 0 ξ)))
        (fun ξ ↦ Real.sin ξ ^ 2 * Real.cos ξ) (Set.uIcc 0 (Real.pi / 2)) := by
      intro ξ hξ
      rw [Set.uIcc_of_le hpi2_nonneg] at hξ
      have hcos_nonneg : 0 ≤ Real.cos ξ := Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [hξ.1, Real.pi_pos], hξ.2⟩
      have hsin_eq : Real.sin (zen (eulerSph 0 (Real.pi / 2) 0 ξ)) = Real.cos ξ := by
        nlinarith [h_sin_zen_sq ξ, sin_zen_nonneg (eulerSph 0 (Real.pi / 2) 0 ξ), hcos_nonneg]
      dsimp only
      rw [hf_val ξ, hsin_eq]
    rw [intervalIntegral.integral_congr h_eq]
    have hderiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun x : ℝ ↦ Real.sin x ^ 3 / 3) (Real.sin ξ ^ 2 * Real.cos ξ) ξ := by
      intro ξ _
      have hd := ((Real.hasDerivAt_sin ξ).pow 3).div_const 3
      convert hd using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((Real.continuous_sin.pow 2).mul Real.continuous_cos).intervalIntegrable 0 (Real.pi / 2))]
    simp
  have h_right :
      ∫ ξ in (Real.pi / 2)..Real.pi,
          f (eulerSph 0 (Real.pi / 2) 0 ξ) * Real.sin (zen (eulerSph 0 (Real.pi / 2) 0 ξ)) =
        1 / 3 := by
    have h_eq : Set.EqOn
        (fun ξ ↦ f (eulerSph 0 (Real.pi / 2) 0 ξ) *
          Real.sin (zen (eulerSph 0 (Real.pi / 2) 0 ξ)))
        (fun ξ ↦ -(Real.sin ξ ^ 2 * Real.cos ξ)) (Set.uIcc (Real.pi / 2) Real.pi) := by
      intro ξ hξ
      rw [Set.uIcc_of_le hpi2_le_pi] at hξ
      have hcos_nonpos : Real.cos ξ ≤ 0 := by
        have h := Real.cos_nonneg_of_mem_Icc
          (show Real.pi - ξ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
            ⟨by linarith [hξ.2, Real.pi_pos], by linarith [hξ.1]⟩)
        rw [Real.cos_pi_sub] at h; linarith
      have hsin_eq : Real.sin (zen (eulerSph 0 (Real.pi / 2) 0 ξ)) = -Real.cos ξ := by
        nlinarith [h_sin_zen_sq ξ, sin_zen_nonneg (eulerSph 0 (Real.pi / 2) 0 ξ), hcos_nonpos]
      dsimp only
      rw [hf_val ξ, hsin_eq]; ring
    rw [intervalIntegral.integral_congr h_eq]
    have hderiv : ∀ ξ ∈ Set.uIcc (Real.pi / 2) Real.pi,
        HasDerivAt (fun x : ℝ ↦ -(Real.sin x ^ 3 / 3)) (-(Real.sin ξ ^ 2 * Real.cos ξ)) ξ := by
      intro ξ _
      have hd := (((Real.hasDerivAt_sin ξ).pow 3).div_const 3).neg
      convert hd using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((((Real.continuous_sin.pow 2).mul Real.continuous_cos).neg).intervalIntegrable
        (Real.pi / 2) Real.pi)]
    simp
  have hw_euler : semicircleTransformNorm f 0 (Real.pi / 2) 0 = 1 / (6 * Real.pi) := by
    rw [semicircleTransformNorm_def,
      ← intervalIntegral.integral_add_adjacent_intervals
        (h_int_euler.intervalIntegrable 0 (Real.pi / 2))
        (h_int_euler.intervalIntegrable (Real.pi / 2) Real.pi),
      h_left, h_right]
    field_simp; norm_num
  have hw_mat : semicircleTransformNormMat f Q = 1 / (3 * Real.pi) := by
    rw [semicircleTransformNormMat_def]
    have hcongr (ξ : ℝ) : f (matSph Q ξ) * Real.sin ξ = Real.sin ξ ^ 3 := by
      change f (eulerSph 0 (Real.pi / 2) 0 ξ) * Real.sin ξ = Real.sin ξ ^ 3
      rw [hf_val ξ]; ring
    simp_rw [hcongr]
    have hderiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun x : ℝ ↦ -Real.cos x + Real.cos x ^ 3 / 3) (Real.sin ξ ^ 3) ξ := by
      intro ξ _
      have hd := (Real.hasDerivAt_cos ξ).neg.add (((Real.hasDerivAt_cos ξ).pow 3).div_const 3)
      convert hd using 1
      norm_num
      linear_combination Real.sin ξ * Real.sin_sq_add_cos_sq ξ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_sin.pow 3).intervalIntegrable 0 Real.pi)]
    simp only [Real.cos_pi, Real.cos_zero]
    field_simp; norm_num
  refine ⟨hf_cont, hw_euler, hw_mat, ?_⟩
  rw [hw_euler, hw_mat]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  intro heq
  have h := congr_arg (· * (6 * Real.pi)) heq
  field_simp at h
  norm_num at h

/-! ## 5. Sharp Hielscher Equivalence `L974–1006` and Erratum Disproof -/

/-- Sharp Hielscher equivalence (`L974–983` corrected): `4 * π * 𝒰𝒲 f (Q) = 𝒰𝒲_H f (S * Qᵀ)`,
where `S = hielscherSwapMatrix`. -/
theorem four_pi_mul_semicircleTransformUnnormMat_eq_hielscher (f : SFin 3 → ℝ)
    (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    let Q' : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      ⟨hielscherSwapMatrix * Q.1ᵀ,
        Submonoid.mul_mem _ hielscherSwapMatrix_mem_specialOrthogonalGroup (Q⁻¹).2⟩
    4 * Real.pi * semicircleTransformUnnormMat f Q = hielscherSemicircleTransform f Q' := by
  intro Q'
  rw [semicircleTransformUnnormMat_def, hielscherSemicircleTransform_def, ← mul_assoc,
    mul_one_div_cancel (by positivity), one_mul]
  have hvec (ξ : ℝ) :
      (Q'.1)ᵀ *ᵥ (sphParam (ξ - Real.pi / 2) (Real.pi / 2)).ofLp =
        Q.1 *ᵥ (sphParam 0 ξ).ofLp := by
    have hQT : (Q'.1)ᵀ = Q.1 * hielscherSwapMatrixᵀ := by
      change (hielscherSwapMatrix * Q.1ᵀ)ᵀ = Q.1 * hielscherSwapMatrixᵀ
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hQT, ← Matrix.mulVec_mulVec]
    congr 1
    ext i; fin_cases i <;>
      simp [hielscherSwapMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
  have hcongr (ξ : ℝ) :
      f (matSph Q ξ) =
        f ⟨WithLp.toLp 2 (Q'.1ᵀ *ᵥ (sphParam (ξ - Real.pi / 2) (Real.pi / 2)).ofLp),
          coe_sphParamSphere (ξ - Real.pi / 2) (Real.pi / 2) ▸
            mem_sphere_so3T_mulVec Q'.2 (sphParamSphere (ξ - Real.pi / 2) (Real.pi / 2))⟩ := by
    congr 1; apply Subtype.ext; apply WithLp.ofLp_injective 2
    rw [coe_matSph, WithLp.ofLp_toLp]
    dsimp only
    rw [WithLp.ofLp_toLp, hvec ξ]
  simp_rw [hcongr]
  rw [intervalIntegral.integral_comp_sub_right
    (fun η ↦ f ⟨WithLp.toLp 2 (Q'.1ᵀ *ᵥ (sphParam η (Real.pi / 2)).ofLp),
      coe_sphParamSphere η (Real.pi / 2) ▸
        mem_sphere_so3T_mulVec Q'.2 (sphParamSphere η (Real.pi / 2))⟩) (Real.pi / 2)]
  have ha : (0 : ℝ) - Real.pi / 2 = -Real.pi / 2 := by ring
  have hb : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
  rw [ha, hb]

/-- Equivalent division form `𝒰𝒲 f (Q) = (1 / (4 * π)) * 𝒰𝒲_H f (S * Qᵀ)`. -/
theorem semicircleTransformUnnormMat_eq_inv_four_pi_mul_hielscher (f : SFin 3 → ℝ)
    (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    let Q' : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      ⟨hielscherSwapMatrix * Q.1ᵀ,
        Submonoid.mul_mem _ hielscherSwapMatrix_mem_specialOrthogonalGroup (Q⁻¹).2⟩
    semicircleTransformUnnormMat f Q =
      (1 / (4 * Real.pi)) * hielscherSemicircleTransform f Q' := by
  intro Q'
  rw [← four_pi_mul_semicircleTransformUnnormMat_eq_hielscher f Q, ← mul_assoc,
    one_div_mul_cancel (by positivity), one_mul]

/-- Erratum disproof for `arXiv_LSSOT.tex:977`: omitting `4 * π` fails even for `f = 1` and
`Q = I₃`, where `𝒰𝒲 1 (I₃) = 1 / 4 ≠ π = 𝒰𝒲_H 1 (hielscherSwapMatrix)`. -/
theorem exists_semicircleTransformUnnormMat_ne_hielscher :
    let f : SFin 3 → ℝ := fun _ ↦ (1 : ℝ)
    let Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ := 1
    let Q' : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      ⟨hielscherSwapMatrix * Q.1ᵀ,
        Submonoid.mul_mem _ hielscherSwapMatrix_mem_specialOrthogonalGroup (Q⁻¹).2⟩
    Continuous f ∧
      semicircleTransformUnnormMat f Q = 1 / 4 ∧
      hielscherSemicircleTransform f Q' = Real.pi ∧
      semicircleTransformUnnormMat f Q ≠ hielscherSemicircleTransform f Q' := by
  intro f Q Q'
  have hm : semicircleTransformUnnormMat f Q = 1 / 4 := by
    rw [semicircleTransformUnnormMat_def]
    dsimp only [f]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp
  have hh : hielscherSemicircleTransform f Q' = Real.pi := by
    rw [hielscherSemicircleTransform_def]
    dsimp only [f]
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  refine ⟨continuous_const, hm, hh, ?_⟩
  rw [hm, hh]
  linarith [Real.pi_gt_three]

end Papers.arxiv_2411_06055
