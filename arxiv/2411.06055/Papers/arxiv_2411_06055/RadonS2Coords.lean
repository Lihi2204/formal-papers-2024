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

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2411_06055.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Spherical Coordinates, Euler Rotations, and Semicircles on $\mathbb{S}^2$

This module formalizes Appendix A.1–A.2 (`lines 615–902`) of Xinran Liu, Yikun Bai, Rocío Díaz
Martín, Kaiwen Shi, Ashkan Shahbazi, Bennett A. Landman, Catie Chang, and Soheil Kolouri,
*"Linear Spherical Sliced Optimal Transport: A Fast Metric for Comparing Spherical Data"*
(`arXiv:2411.06055v1`), proved under standard Lean axioms:

1. **Frame Normal `normalVec`** (`eq:n_U`): Unit normal `U[:,0] × U[:,1]` to `U ∈ V₂(ℝ³)`, spanning
   `slicePerp U` and unique up to `±1`.
2. **Spherical Coordinates** (`eq:phi`–`eq:zen`, `Remark A.1`): `sphParam` / `sphParamSphere`,
   `azi` and `zen`, exact left inverse on `([0, 2π) × (0, π)) ∪ {(0, 0), (0, π)}`, and pole
   non-injectivity.
3. **Euler Rotations and `SO(3)`** (`eq:bijection_Psi`): `rotZ`, `rotY`, `eulerRot`, `pointRot`,
   and explicit bijection `eulerRotEquivSO3 : 𝕊² × [0, 2π) ≃ SO(3)`.
4. **Great Circles and Projections** (`lem:S(U)`, `lem:gamma-S(U)`, `pro:proj_12`): `equator3`,
   `greatCircleEquivIco`, `proj2S2`, and equality with `greatCircleProj1` off `{±normalVec U}`.
5. **Parameter Correspondence and Semicircles** (`lem:trans_param_1`, `rm:SC`, `pro:SC`):
   `trans_param_1_forward` / `trans_param_1_converse`, `semicircle3`, `semicircle3Open`, fiber
   identification away from `{±normalVec U}`, and pole dependence on normal sign.
-/

public section

namespace Papers.arxiv_2411_06055

open MeasureTheory Real
open scoped InnerProductSpace Matrix

private lemma norm_eq_one_iff_dot {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ = 1 ↔ x.ofLp ⬝ᵥ x.ofLp = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private lemma mem_sphere_toLp_iff {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    WithLp.toLp 2 v ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↔ v ⬝ᵥ v = 1 := by
  rw [mem_sphere_zero_iff_norm]; exact norm_eq_one_iff_dot (WithLp.toLp 2 v)

private lemma so3_mul_T {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : A * Aᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hA.1

private lemma so3_T_mul {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Aᵀ * A = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hA.1

private lemma orth_mulVec_dot {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (v : Fin n → ℝ) :
    (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ v := by
  calc (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = (v ᵥ* Aᵀ) ⬝ᵥ (A *ᵥ v) := by rw [Matrix.vecMul_transpose]
    _ = v ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ v)) := by rw [← Matrix.dotProduct_mulVec]
    _ = v ⬝ᵥ v := by
        rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hA,
          Matrix.one_mulVec]

/-- Left multiplication by an `SO(3)` matrix preserves the unit sphere `𝕊²`. -/
theorem mem_sphere_so3_mulVec {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    WithLp.toLp 2 (Q *ᵥ s.1.ofLp) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_toLp_iff, orth_mulVec_dot hQ.1]
  exact (norm_eq_one_iff_dot s.1).mp (mem_sphere_zero_iff_norm.mp s.2)

/-- Left multiplication by `Qᵀ` for `Q ∈ SO(3)` preserves the unit sphere `𝕊²`. -/
theorem mem_sphere_so3T_mulVec {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    WithLp.toLp 2 (Qᵀ *ᵥ s.1.ofLp) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have hQT : Qᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    ((⟨Q, hQ⟩ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)⁻¹).2
  exact mem_sphere_so3_mulVec hQT s

/-! ## 1. Unit Normal Vector of a Stiefel Two-Frame in `ℝ³` -/

/-- Unit normal vector `n_U = U[:,0] × U[:,1] ∈ 𝕊²` of a Stiefel frame `U ∈ V₂(ℝ³)`. -/
noncomputable def normalVec (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 ((U.1 0).ofLp ⨯₃ (U.1 1).ofLp), by
    rw [mem_sphere_toLp_iff, cross_dot_cross]
    obtain ⟨h0, h1, h01⟩ := TauCeti.mem_stiefel_two_euclideanSpace_iff.mp U.2
    rw [h0, h1, h01]; ring⟩

/-- Definitional expansion of `normalVec`. -/
theorem normalVec_def (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2) :
    (normalVec U : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ((U.1 0).ofLp ⨯₃ (U.1 1).ofLp) := by rfl

/-- `ofLp` coordinates of `normalVec U`. -/
@[grind =]
theorem coe_normalVec (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2) :
    (normalVec U : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ((U.1 0).ofLp ⨯₃ (U.1 1).ofLp) := by rfl

/-- Orthogonality `Uᵀ n_U = 0` (`eq:n_U`). -/
@[simp, grind =]
theorem sliceTransposeApply_normalVec (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2) :
    sliceTransposeApply U (normalVec U : EuclideanSpace ℝ (Fin 3)) = 0 := by
  ext i; fin_cases i
  · simp [coe_normalVec, sliceTransposeApply_apply_zero,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  · simp [coe_normalVec, sliceTransposeApply_apply_one,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- `normalVec U` lies in `slicePerp U`. -/
theorem normalVec_mem_slicePerp (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2) :
    (normalVec U : EuclideanSpace ℝ (Fin 3)) ∈ slicePerp U :=
  mem_slicePerp_iff.mpr (sliceTransposeApply_normalVec U)

/-- Orthonormal frame decomposition `x = U (Uᵀ x) + ⟪n_U, x⟫ n_U` in `ℝ³`. -/
theorem eq_sliceApply_add_inner_normalVec (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x = sliceApply U (sliceTransposeApply U x) +
      ⟪(normalVec U : EuclideanSpace ℝ (Fin 3)), x⟫_ℝ •
        (normalVec U : EuclideanSpace ℝ (Fin 3)) := by
  let u0 := (U.1 0).ofLp
  let u1 := (U.1 1).ofLp
  let n := u0 ⨯₃ u1
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![u0, u1, n]
  obtain ⟨h0, h1, h01⟩ := TauCeti.mem_stiefel_two_euclideanSpace_iff.mp U.2
  have h10 : u1 ⬝ᵥ u0 = 0 := by rw [dotProduct_comm]; exact h01
  have hn0 : u0 ⬝ᵥ n = 0 := by
    dsimp [n]; rw [cross_apply, Matrix.vec3_dotProduct]; dsimp; ring
  have h0n : n ⬝ᵥ u0 = 0 := by rw [dotProduct_comm]; exact hn0
  have hn1 : u1 ⬝ᵥ n = 0 := by
    dsimp [n]; rw [cross_apply, Matrix.vec3_dotProduct]; dsimp; ring
  have h1n : n ⬝ᵥ u1 = 0 := by rw [dotProduct_comm]; exact hn1
  have hnn : n ⬝ᵥ n = 1 := by rw [cross_dot_cross, h0, h1, h01]; ring
  have hMMt : M * Mᵀ = 1 := by
    ext i j
    change M i ⬝ᵥ M j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
    fin_cases i <;> fin_cases j <;> simp only [M, Matrix.one_apply]
    · exact h0
    · norm_num; exact h01
    · norm_num; exact hn0
    · norm_num; exact h10
    · exact h1
    · norm_num; exact hn1
    · norm_num; exact h0n
    · norm_num; exact h1n
    · exact hnn
  have hMtM : Mᵀ * M = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 3))).mp hMMt
  have hv := congr_arg (· *ᵥ x.ofLp) hMtM
  rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hv
  have hdot : ∀ i : Fin 3, (Mᵀ *ᵥ (M *ᵥ x.ofLp)) i =
      (M *ᵥ x.ofLp) 0 * M 0 i + (M *ᵥ x.ofLp) 1 * M 1 i + (M *ᵥ x.ofLp) 2 * M 2 i := by
    intro i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
  have hm0 : (M *ᵥ x.ofLp) 0 = ⟪U.1 0, x⟫_ℝ := by
    change u0 ⬝ᵥ x.ofLp = _
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hm1 : (M *ᵥ x.ofLp) 1 = ⟪U.1 1, x⟫_ℝ := by
    change u1 ⬝ᵥ x.ofLp = _
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hm2 : (M *ᵥ x.ofLp) 2 = ⟪(normalVec U : EuclideanSpace ℝ (Fin 3)), x⟫_ℝ := by
    change n ⬝ᵥ x.ofLp = _
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, coe_normalVec, dotProduct_comm]
  ext i
  have hvi := congr_fun hv i
  rw [hdot i, hm0, hm1, hm2] at hvi
  have hM0i : M 0 i = (U.1 0).ofLp i := rfl
  have hM1i : M 1 i = (U.1 1).ofLp i := rfl
  have hM2i : M 2 i = (normalVec U : EuclideanSpace ℝ (Fin 3)).ofLp i := by
    rw [coe_normalVec]; rfl
  rw [hM0i, hM1i, hM2i] at hvi
  change x.ofLp i = (sliceApply U (sliceTransposeApply U x) +
    ⟪(normalVec U : EuclideanSpace ℝ (Fin 3)), x⟫_ℝ •
      (normalVec U : EuclideanSpace ℝ (Fin 3))).ofLp i
  rw [PiLp.add_apply, sliceApply_def, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    PiLp.smul_apply, sliceTransposeApply_apply_zero, sliceTransposeApply_apply_one, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, ← hvi]

/-- `slicePerp U` is the line spanned by `normalVec U`. -/
theorem slicePerp_eq_span_normalVec (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2) :
    slicePerp U = Submodule.span ℝ {(normalVec U : EuclideanSpace ℝ (Fin 3))} := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · have hdec := eq_sliceApply_add_inner_normalVec U x
    rw [mem_slicePerp_iff.mp hx, sliceApply_zero, zero_add] at hdec
    rw [hdec]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rintro _ rfl; exact normalVec_mem_slicePerp U

/-- Unit vectors orthogonal to `slicePlane U` are precisely `± normalVec U`. -/
theorem mem_slicePerp_sphere_iff (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2)
    (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (s : EuclideanSpace ℝ (Fin 3)) ∈ slicePerp U ↔ s = normalVec U ∨ s = -normalVec U := by
  rw [slicePerp_eq_span_normalVec, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have hs : ‖(s : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp s.2
    have hn : ‖(normalVec U : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (normalVec U).2
    rw [← hc, norm_smul, hn, mul_one, Real.norm_eq_abs] at hs
    rcases abs_eq zero_le_one |>.mp hs with rfl | rfl
    · exact Or.inl (Subtype.ext (by simpa using hc.symm))
    · exact Or.inr (Subtype.ext (by simpa using hc.symm))
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨-1, neg_one_smul _ _⟩

/-- Uniqueness up to sign of any unit vector `n ∈ 𝕊²` satisfying `Uᵀ n = 0`. -/
theorem eq_normalVec_or_neg_of_sliceTransposeApply_eq_zero
    {U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2}
    {n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hn : sliceTransposeApply U (n : EuclideanSpace ℝ (Fin 3)) = 0) :
    n = normalVec U ∨ n = -normalVec U :=
  (mem_slicePerp_sphere_iff U n).mp (mem_slicePerp_iff.mpr hn)

/-- Membership in `slicePlane U` is equivalent to orthogonality to `normalVec U`. -/
theorem mem_slicePlane_iff_inner_normalVec_eq_zero
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ slicePlane U ↔ ⟪(normalVec U : EuclideanSpace ℝ (Fin 3)), x⟫_ℝ = 0 := by
  rw [← Submodule.orthogonal_orthogonal (slicePlane U), ← slicePerp_def,
    slicePerp_eq_span_normalVec, Submodule.mem_orthogonal_singleton_iff_inner_left,
    real_inner_comm]

/-! ## 2. Spherical Coordinates `Φ`, `azi`, `zen` and Remark A.1 -/

/-- Spherical parameterization `Φ(α, β) = (cos α sin β, sin α sin β, cos β) ∈ ℝ³`. -/
noncomputable def sphParam (α β : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos α * Real.sin β, Real.sin α * Real.sin β, Real.cos β]

/-- Definitional expansion of `sphParam`. -/
theorem sphParam_def (α β : ℝ) :
    sphParam α β =
      WithLp.toLp 2 ![Real.cos α * Real.sin β, Real.sin α * Real.sin β, Real.cos β] := by rfl

/-- `ofLp` coordinates of `sphParam`. -/
@[simp, grind =]
theorem ofLp_sphParam (α β : ℝ) :
    (sphParam α β).ofLp = ![Real.cos α * Real.sin β, Real.sin α * Real.sin β, Real.cos β] := by
  rfl

/-- `sphParam α β` has unit norm on `ℝ³`. -/
@[simp, grind =]
theorem norm_sphParam (α β : ℝ) : ‖sphParam α β‖ = 1 := by
  rw [norm_eq_one_iff_dot, ofLp_sphParam, Matrix.vec3_dotProduct]
  dsimp
  linear_combination Real.sin β ^ 2 * Real.cos_sq_add_sin_sq α + Real.sin_sq_add_cos_sq β

/-- Unit-sphere map `Φ(α, β) ∈ 𝕊²` (`eq:phi`). -/
noncomputable def sphParamSphere (α β : ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨sphParam α β, mem_sphere_zero_iff_norm.mpr (norm_sphParam α β)⟩

/-- Definitional expansion of `sphParamSphere`. -/
theorem sphParamSphere_def (α β : ℝ) :
    sphParamSphere α β = ⟨sphParam α β, mem_sphere_zero_iff_norm.mpr (norm_sphParam α β)⟩ := by
  rfl

/-- Underlying Euclidean vector of `sphParamSphere α β`. -/
@[simp, grind =]
theorem coe_sphParamSphere (α β : ℝ) :
    (sphParamSphere α β : EuclideanSpace ℝ (Fin 3)) = sphParam α β := by rfl

/-- Zenith angle `zen(s) = arccos(s₂) ∈ [0, π]` (`eq:zen`). -/
noncomputable def zen (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  Real.arccos (s.1 2)

/-- Definitional expansion of `zen`. -/
theorem zen_def (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    zen s = Real.arccos (s.1 2) := by rfl

/-- `zen s` lies in `[0, π]`. -/
theorem zen_mem_Icc (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    zen s ∈ Set.Icc (0 : ℝ) Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

private lemma sphere_sq_sum (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    s.1 0 ^ 2 + s.1 1 ^ 2 + s.1 2 ^ 2 = 1 := by
  have h := (norm_eq_one_iff_dot s.1).mp (mem_sphere_zero_iff_norm.mp s.2)
  simpa [Matrix.vec3_dotProduct, sq] using h

/-- `cos (zen s) = s₂`. -/
@[simp, grind =]
theorem cos_zen (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Real.cos (zen s) = s.1 2 := by
  have hsq : s.1 2 ^ 2 ≤ 1 := by
    nlinarith [sphere_sq_sum s, sq_nonneg (s.1 0), sq_nonneg (s.1 1)]
  have habs : |s.1 2| ≤ 1 := by nlinarith [abs_nonneg (s.1 2), sq_abs (s.1 2)]
  exact Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2

/-- `sin (zen s)` is nonnegative. -/
theorem sin_zen_nonneg (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    0 ≤ Real.sin (zen s) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (zen_mem_Icc s).1 (zen_mem_Icc s).2

private lemma sin_zen_sq (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Real.sin (zen s) ^ 2 = s.1 0 ^ 2 + s.1 1 ^ 2 := by
  have h := sphere_sq_sum s; rw [← cos_zen s] at h
  linarith [Real.sin_sq_add_cos_sq (zen s)]

private lemma sin_zen_eq_zero_iff (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Real.sin (zen s) = 0 ↔ s.1 0 = 0 ∧ s.1 1 = 0 := by
  constructor
  · intro h
    have h0 : s.1 0 ^ 2 + s.1 1 ^ 2 = 0 := by rw [← sin_zen_sq s, h, zero_pow two_ne_zero]
    exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (s.1 1)]),
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (s.1 0)])⟩
  · rintro ⟨h0, h1⟩; exact sq_eq_zero_iff.mp (by rw [sin_zen_sq s, h0, h1]; ring)

/-- Normalized `(x, y)` projection `(s₀ / sin(zen s), s₁ / sin(zen s))` on `𝕊¹`. -/
theorem mem_sphere_proj_div_sin_zen {s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : ¬(s.1 0 = 0 ∧ s.1 1 = 0)) :
    WithLp.toLp 2 ![s.1 0 / Real.sin (zen s), s.1 1 / Real.sin (zen s)] ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have hsin : Real.sin (zen s) ≠ 0 := mt (sin_zen_eq_zero_iff s).mp h
  rw [mem_sphere_toLp_iff, Matrix.vec2_dotProduct]
  dsimp; rw [← sq, ← sq, div_pow, div_pow, ← add_div, ← sin_zen_sq s, div_self (pow_ne_zero 2 hsin)]

/-- Azimuth angle `azi(s) ∈ [0, 2π)` (`eq:azi`), set to `0` at the poles `±[0, 0, 1]`. -/
noncomputable def azi (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ := by
  classical
  exact if h : s.1 0 = 0 ∧ s.1 1 = 0 then 0
  else 2 * Real.pi *
    angleParam ⟨WithLp.toLp 2 ![s.1 0 / Real.sin (zen s), s.1 1 / Real.sin (zen s)],
      mem_sphere_proj_div_sin_zen h⟩

/-- Definitional expansion of `azi`. -/
theorem azi_def (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    azi s = (by
      classical
      exact if h : s.1 0 = 0 ∧ s.1 1 = 0 then 0
      else 2 * Real.pi *
        angleParam ⟨WithLp.toLp 2 ![s.1 0 / Real.sin (zen s), s.1 1 / Real.sin (zen s)],
          mem_sphere_proj_div_sin_zen h⟩) := by rfl

/-- `azi s` lies in `[0, 2π)`. -/
theorem azi_mem_Ico (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    azi s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
  classical
  rw [azi_def]; split_ifs with h
  · exact ⟨le_rfl, Real.two_pi_pos⟩
  · exact ⟨mul_nonneg Real.two_pi_pos.le (angleParam_nonneg _),
      by simpa using mul_lt_mul_of_pos_left (angleParam_lt_one _) Real.two_pi_pos⟩

/-- At the poles `s₀ = s₁ = 0`, `azi s = 0`. -/
@[simp, grind =]
theorem azi_of_xy_eq_zero {s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h0 : s.1 0 = 0) (h1 : s.1 1 = 0) : azi s = 0 := by
  classical
  simp [azi_def, h0, h1]

private lemma azi_trig_mul_sin_zen (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Real.cos (azi s) * Real.sin (zen s) = s.1 0 ∧
      Real.sin (azi s) * Real.sin (zen s) = s.1 1 := by
  classical
  rw [azi_def]; split_ifs with h
  · rw [(sin_zen_eq_zero_iff s).mpr h]; simp [h.1, h.2]
  · let z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨WithLp.toLp 2 ![s.1 0 / Real.sin (zen s), s.1 1 / Real.sin (zen s)],
        mem_sphere_proj_div_sin_zen h⟩
    have hsin : Real.sin (zen s) ≠ 0 := mt (sin_zen_eq_zero_iff s).mp h
    have hz := (congr_arg Subtype.val (unitCircleHomeomorph_coe_angleParam z)).symm.trans
      (unitCircleHomeomorph_coe_apply (angleParam z))
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hz
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hz
    change s.1 0 / Real.sin (zen s) = Real.cos (2 * Real.pi * angleParam z) at h0
    change s.1 1 / Real.sin (zen s) = Real.sin (2 * Real.pi * angleParam z) at h1
    exact ⟨by rw [← h0, div_mul_cancel₀ _ hsin], by rw [← h1, div_mul_cancel₀ _ hsin]⟩

/-- `cos (azi s) * sin (zen s) = s₀`. -/
@[simp, grind =]
theorem cos_azi_mul_sin_zen (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Real.cos (azi s) * Real.sin (zen s) = s.1 0 := (azi_trig_mul_sin_zen s).1

/-- `sin (azi s) * sin (zen s) = s₁`. -/
@[simp, grind =]
theorem sin_azi_mul_sin_zen (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Real.sin (azi s) * Real.sin (zen s) = s.1 1 := (azi_trig_mul_sin_zen s).2

/-- Every point `s ∈ 𝕊²` is reconstructed by `sphParamSphere (azi s) (zen s)`. -/
@[simp, grind =]
theorem sphParamSphere_azi_zen (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphParamSphere (azi s) (zen s) = s := by
  ext i; fin_cases i
  · exact cos_azi_mul_sin_zen s
  · exact sin_azi_mul_sin_zen s
  · exact cos_zen s

/-- For `β ∈ [0, π]`, `zen (sphParamSphere α β) = β`. -/
theorem zen_sphParamSphere {α β : ℝ} (h0 : 0 ≤ β) (hπ : β ≤ Real.pi) :
    zen (sphParamSphere α β) = β := Real.arccos_cos h0 hπ

/-- For `α ∈ [0, 2π)` and `β ∈ (0, π)`, `azi (sphParamSphere α β) = α`. -/
theorem azi_sphParamSphere_of_mem_Ioo {α β : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hβ : β ∈ Set.Ioo (0 : ℝ) Real.pi) : azi (sphParamSphere α β) = α := by
  classical
  have hsin : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2
  have hne : ¬((sphParamSphere α β).1 0 = 0 ∧ (sphParamSphere α β).1 1 = 0) := by
    rintro ⟨h0, h1⟩
    simp only [coe_sphParamSphere, ofLp_sphParam, Matrix.cons_val_zero, Matrix.cons_val_one]
      at h0 h1
    have h0' : Real.cos α = 0 := (mul_eq_zero.mp h0).resolve_right hsin.ne'
    have h1' : Real.sin α = 0 := (mul_eq_zero.mp h1).resolve_right hsin.ne'
    have hsq := Real.cos_sq_add_sin_sq α
    rw [h0', h1'] at hsq
    norm_num at hsq
  rw [azi_def]; split_ifs
  have hzen : zen (sphParamSphere α β) = β := zen_sphParamSphere hβ.1.le hβ.2.le
  set z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨WithLp.toLp 2 ![(sphParamSphere α β).1 0 / Real.sin (zen (sphParamSphere α β)),
      (sphParamSphere α β).1 1 / Real.sin (zen (sphParamSphere α β))],
      mem_sphere_proj_div_sin_zen hne⟩
  have hz_eq : z = unitCircleHomeomorph ((α / (2 * Real.pi) : ℝ) : UnitAddCircle) := by
    ext i; rw [unitCircleHomeomorph_coe_apply, show 2 * Real.pi * (α / (2 * Real.pi)) = α by
      field_simp]
    fin_cases i
    · change (Real.cos α * Real.sin β) / Real.sin (zen (sphParamSphere α β)) = Real.cos α
      rw [hzen, mul_div_cancel_right₀ _ hsin.ne']
    · change (Real.sin α * Real.sin β) / Real.sin (zen (sphParamSphere α β)) = Real.sin α
      rw [hzen, mul_div_cancel_right₀ _ hsin.ne']
  rw [hz_eq, angleParam_unitCircleHomeomorph_coe
    ⟨div_nonneg hα.1 Real.two_pi_pos.le, (div_lt_one Real.two_pi_pos).mpr hα.2⟩]
  field_simp

/-- Remark A.1 (`L654–659`): exact left inverse `(azi, zen)` on the canonical bijection domain. -/
theorem azi_zen_sphParamSphere {α β : ℝ}
    (h : (α ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ β ∈ Set.Ioo (0 : ℝ) Real.pi) ∨
      (α = 0 ∧ (β = 0 ∨ β = Real.pi))) :
    azi (sphParamSphere α β) = α ∧ zen (sphParamSphere α β) = β := by
  rcases h with ⟨hα, hβ⟩ | ⟨rfl, rfl | rfl⟩
  · exact ⟨azi_sphParamSphere_of_mem_Ioo hα hβ, zen_sphParamSphere hβ.1.le hβ.2.le⟩
  · exact ⟨azi_of_xy_eq_zero (by simp) (by simp), zen_sphParamSphere le_rfl Real.pi_pos.le⟩
  · exact ⟨azi_of_xy_eq_zero (by simp) (by simp), zen_sphParamSphere Real.pi_pos.le le_rfl⟩

/-- Pole non-injectivity of `sphParamSphere` without the Remark A.1 convention. -/
theorem sphParamSphere_pole_not_injective :
    sphParamSphere 1 0 = sphParamSphere 0 0 ∧
      sphParamSphere 1 Real.pi = sphParamSphere 0 Real.pi := by
  constructor <;> ext i <;> fin_cases i <;> simp

/-! ## 3. Euler-Angle Rotations `Ψ` and the `SO(3)` Bijection -/

/-- `3 × 3` rotation around the `z`-axis by `θ`. -/
noncomputable def rotZ (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]

/-- Definitional expansion of `rotZ`. -/
theorem rotZ_def (θ : ℝ) :
    rotZ θ = !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1] := by rfl

/-- `rotZ 0 = 1`. -/
@[simp, grind =]
theorem rotZ_zero : rotZ 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [rotZ_def]

/-- `rotZ θ ∈ SO(3)`. -/
theorem rotZ_mem_specialOrthogonalGroup (θ : ℝ) :
    rotZ θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotZ_def, Matrix.mul_apply, Fin.sum_univ_three, ← sq, mul_comm]
  · rw [Matrix.det_fin_three]; simp [rotZ_def]; linear_combination Real.cos_sq_add_sin_sq θ

/-- `3 × 3` rotation around the `y`-axis by `θ`. -/
noncomputable def rotY (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, 0, Real.sin θ; 0, 1, 0; -Real.sin θ, 0, Real.cos θ]

/-- Definitional expansion of `rotY`. -/
theorem rotY_def (θ : ℝ) :
    rotY θ = !![Real.cos θ, 0, Real.sin θ; 0, 1, 0; -Real.sin θ, 0, Real.cos θ] := by rfl

/-- `rotY 0 = 1`. -/
@[simp, grind =]
theorem rotY_zero : rotY 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [rotY_def]

/-- `rotY θ ∈ SO(3)`. -/
theorem rotY_mem_specialOrthogonalGroup (θ : ℝ) :
    rotY θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotY_def, Matrix.mul_apply, Fin.sum_univ_three, ← sq, mul_comm]
  · rw [Matrix.det_fin_three]; simp [rotY_def]; linear_combination Real.cos_sq_add_sin_sq θ

/-- Euler-angle rotation matrix `Ψ(α, β, γ) = R_z(α) R_y(β) R_z(γ)` (`L673`). -/
noncomputable def eulerRot (α β γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rotZ α * rotY β * rotZ γ

/-- Definitional expansion of `eulerRot`. -/
theorem eulerRot_def (α β γ : ℝ) : eulerRot α β γ = rotZ α * rotY β * rotZ γ := by rfl

/-- `eulerRot α β γ ∈ SO(3)`. -/
theorem eulerRot_mem_specialOrthogonalGroup (α β γ : ℝ) :
    eulerRot α β γ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _ (rotZ_mem_specialOrthogonalGroup α) (rotY_mem_specialOrthogonalGroup β))
    (rotZ_mem_specialOrthogonalGroup γ)

/-- `eulerRot α β γ` maps `![0, 0, 1]` to `sphParam α β`. -/
@[simp, grind =]
theorem eulerRot_mulVec_northPole (α β γ : ℝ) :
    eulerRot α β γ *ᵥ ![0, 0, 1] = (sphParam α β).ofLp := by
  ext i; fin_cases i <;>
    simp [eulerRot_def, rotZ_def, rotY_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.mul_apply]

/-- `eulerRot α β γ *ᵥ sphParam 0 ξ = eulerRot α β 0 *ᵥ sphParam γ ξ`. -/
theorem eulerRot_mulVec_sphParam_zero (α β γ ξ : ℝ) :
    eulerRot α β γ *ᵥ (sphParam 0 ξ).ofLp = eulerRot α β 0 *ᵥ (sphParam γ ξ).ofLp := by
  rw [eulerRot_def, eulerRot_def, rotZ_zero, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  congr 1; ext i; fin_cases i <;>
    simp [rotZ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Point rotation `Ψ(s) = Ψ(azi s, zen s, 0)` (`L699`) mapping `[0, 0, 1]ᵀ` to `s`. -/
noncomputable def pointRot (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  eulerRot (azi s) (zen s) 0

/-- Definitional expansion of `pointRot`. -/
theorem pointRot_def (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    pointRot s = eulerRot (azi s) (zen s) 0 := by rfl

/-- `pointRot s ∈ SO(3)`. -/
theorem pointRot_mem_specialOrthogonalGroup
    (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    pointRot s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  eulerRot_mem_specialOrthogonalGroup (azi s) (zen s) 0

/-- `Ψ(s) [0, 0, 1]ᵀ = s` (`L709`). -/
@[simp, grind =]
theorem pointRot_mulVec_northPole (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    pointRot s *ᵥ ![0, 0, 1] = s.1.ofLp := by
  rw [pointRot_def, eulerRot_mulVec_northPole, ← coe_sphParamSphere, sphParamSphere_azi_zen]

/-- `Ψ(s)ᵀ s = [0, 0, 1]ᵀ` (`L708`). -/
@[simp, grind =]
theorem pointRot_transpose_mulVec_self (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (pointRot s)ᵀ *ᵥ s.1.ofLp = ![0, 0, 1] := by
  rw [← pointRot_mulVec_northPole s, Matrix.mulVec_mulVec,
    so3_T_mul (pointRot_mem_specialOrthogonalGroup s), Matrix.one_mulVec]

private lemma pointRot_transpose_mulVec_apply_two
    (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (x : EuclideanSpace ℝ (Fin 3)) :
    ((pointRot s)ᵀ *ᵥ x.ofLp) 2 = ⟪s.1, x⟫_ℝ := by
  have hcol : (fun j : Fin 3 ↦ (pointRot s) j 2) = s.1.ofLp := by
    ext j; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
      congr_fun (pointRot_mulVec_northPole s) j
  change (fun j : Fin 3 ↦ (pointRot s) j 2) ⬝ᵥ x.ofLp = ⟪s.1, x⟫_ℝ
  rw [hcol, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma so3_eq_rotZ_of_fix_northPole {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hfix : R *ᵥ ![0, 0, 1] = ![0, 0, 1]) :
    ∃ γ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), R = rotZ γ ∧
      ∀ γ' ∈ Set.Ico (0 : ℝ) (2 * Real.pi), R = rotZ γ' → γ' = γ := by
  have hfixT : Rᵀ *ᵥ ![0, 0, 1] = ![0, 0, 1] := by
    calc Rᵀ *ᵥ ![0, 0, 1] = Rᵀ *ᵥ (R *ᵥ ![0, 0, 1]) := by rw [hfix]
      _ = ![0, 0, 1] := by rw [Matrix.mulVec_mulVec, so3_T_mul hR, Matrix.one_mulVec]
  have hc0 : R 0 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hfix 0
  have hc1 : R 1 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hfix 1
  have hc2 : R 2 2 = 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hfix 2
  have hr0 : R 2 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hfixT 0
  have hr1 : R 2 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hfixT 1
  have hRR := so3_mul_T hR
  have hdet : R 0 0 * R 1 1 - R 0 1 * R 1 0 = 1 := by
    have hd := (Matrix.mem_specialOrthogonalGroup_iff.mp hR).2
    rw [Matrix.det_fin_three, hc0, hc1, hc2, hr0, hr1] at hd; linarith
  have h2 : !![R 0 0, R 0 1; R 1 0, R 1 1] ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    refine ⟨?_, by simp [Matrix.det_fin_two, hdet]⟩
    ext i j; fin_cases i <;> fin_cases j
    · simpa [Matrix.mul_apply, Fin.sum_univ_three, hc0] using congr_fun (congr_fun hRR 0) 0
    · simpa [Matrix.mul_apply, Fin.sum_univ_three, hc0, hc1] using congr_fun (congr_fun hRR 0) 1
    · simpa [Matrix.mul_apply, Fin.sum_univ_three, hc0, hc1] using congr_fun (congr_fun hRR 1) 0
    · simpa [Matrix.mul_apply, Fin.sum_univ_three, hc1] using congr_fun (congr_fun hRR 1) 1
  obtain ⟨ha, hb, hsq⟩ := Matrix.of_mem_specialOrthogonalGroup_fin_two_iff.mp h2
  have hsq' : R 0 0 ^ 2 + R 1 0 ^ 2 = 1 := by rw [hb, neg_sq] at hsq; exact hsq
  let z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨WithLp.toLp 2 ![R 0 0, R 1 0], by
      rw [mem_sphere_toLp_iff, Matrix.vec2_dotProduct]; dsimp; linarith⟩
  let γ := 2 * Real.pi * angleParam z
  have hγ : γ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
    ⟨mul_nonneg Real.two_pi_pos.le (angleParam_nonneg z),
      by simpa using mul_lt_mul_of_pos_left (angleParam_lt_one z) Real.two_pi_pos⟩
  have hz := (congr_arg Subtype.val (unitCircleHomeomorph_coe_angleParam z)).symm.trans
    (unitCircleHomeomorph_coe_apply (angleParam z))
  have hcos : Real.cos γ = R 0 0 := (congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hz).symm
  have hsin : Real.sin γ = R 1 0 := (congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hz).symm
  refine ⟨γ, hγ, ?_, fun γ' hγ' hR' ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [rotZ_def, hcos, hsin, hc0, hc1, hc2, hr0, hr1,
      ha, hb]
  · have hcos' : Real.cos γ' = R 0 0 := by rw [hR']; rfl
    have hsin' : Real.sin γ' = R 1 0 := by rw [hR']; rfl
    have hz' : z = unitCircleHomeomorph ((γ' / (2 * Real.pi) : ℝ) : UnitAddCircle) := by
      ext i; rw [unitCircleHomeomorph_coe_apply, show 2 * Real.pi * (γ' / (2 * Real.pi)) = γ' by
        field_simp]
      fin_cases i <;> simp [z, hcos', hsin']
    rw [show γ = 2 * Real.pi * angleParam z from rfl, hz', angleParam_unitCircleHomeomorph_coe
      ⟨div_nonneg hγ'.1 Real.two_pi_pos.le, (div_lt_one Real.two_pi_pos).mpr hγ'.2⟩]
    field_simp

/-- Explicit `SO(3)` bijection `(s, γ) ↦ Ψ(azi s, zen s, γ)` (`eq:bijection_Psi`, `L689`). -/
noncomputable def eulerRotEquivSO3 :
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Set.Ico (0 : ℝ) (2 * Real.pi)) ≃
      Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Equiv.ofBijective
    (fun p ↦ ⟨eulerRot (azi p.1) (zen p.1) p.2.1,
      eulerRot_mem_specialOrthogonalGroup (azi p.1) (zen p.1) p.2.1⟩)
    (by
      constructor
      · rintro ⟨s₁, ⟨γ₁, hγ₁⟩⟩ ⟨s₂, ⟨γ₂, hγ₂⟩⟩ heq
        have hm := congr_arg (fun Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ Q.1) heq
        dsimp only at hm
        have hs : s₁ = s₂ := Subtype.ext <| WithLp.ofLp_injective 2 <| by
          have hmv := congr_arg (· *ᵥ ![0, 0, 1]) hm
          simpa [← coe_sphParamSphere] using hmv
        subst hs
        have hR : (pointRot s₁)ᵀ * eulerRot (azi s₁) (zen s₁) γ₁ = rotZ γ₁ := by
          rw [eulerRot_def, ← Matrix.mul_one (rotZ (azi s₁) * rotY (zen s₁)), ← rotZ_zero,
            ← eulerRot_def, ← pointRot_def, ← Matrix.mul_assoc,
            so3_T_mul (pointRot_mem_specialOrthogonalGroup s₁), Matrix.one_mul]
        have hR' : (pointRot s₁)ᵀ * eulerRot (azi s₁) (zen s₁) γ₁ = rotZ γ₂ := by
          rw [hm, eulerRot_def, ← Matrix.mul_one (rotZ (azi s₁) * rotY (zen s₁)), ← rotZ_zero,
            ← eulerRot_def, ← pointRot_def, ← Matrix.mul_assoc,
            so3_T_mul (pointRot_mem_specialOrthogonalGroup s₁), Matrix.one_mul]
        have hrot : rotZ γ₁ = rotZ γ₂ := hR.symm.trans hR'
        have hfix : rotZ γ₁ *ᵥ ![0, 0, 1] = ![0, 0, 1] := by
          ext i; fin_cases i <;> simp [rotZ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        obtain ⟨γ₀, _, _, huniq⟩ := so3_eq_rotZ_of_fix_northPole
          (rotZ_mem_specialOrthogonalGroup γ₁) hfix
        have hγeq : γ₁ = γ₂ := (huniq γ₁ hγ₁ rfl).trans (huniq γ₂ hγ₂ hrot).symm
        subst hγeq; rfl
      · intro Q
        let s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
          ⟨WithLp.toLp 2 (Q.1 *ᵥ ![0, 0, 1]), by
            rw [mem_sphere_toLp_iff, orth_mulVec_dot Q.2.1]; simp⟩
        let R : Matrix (Fin 3) (Fin 3) ℝ := (pointRot s)ᵀ * Q.1
        have hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
          Submonoid.mul_mem _
            ((⟨pointRot s, pointRot_mem_specialOrthogonalGroup s⟩ :
              Matrix.specialOrthogonalGroup (Fin 3) ℝ)⁻¹).2 Q.2
        have hfix : R *ᵥ ![0, 0, 1] = ![0, 0, 1] := by
          dsimp [R]; rw [← Matrix.mulVec_mulVec]; exact pointRot_transpose_mulVec_self s
        obtain ⟨γ, hγ, hRrot, _⟩ := so3_eq_rotZ_of_fix_northPole hR hfix
        refine ⟨(s, ⟨γ, hγ⟩), Subtype.ext ?_⟩
        change eulerRot (azi s) (zen s) γ = Q.1
        rw [eulerRot_def, ← Matrix.mul_one (rotZ (azi s) * rotY (zen s)), ← rotZ_zero,
          ← eulerRot_def, ← pointRot_def, ← hRrot]
        dsimp [R]; rw [← Matrix.mul_assoc, so3_mul_T (pointRot_mem_specialOrthogonalGroup s),
          Matrix.one_mul])

/-- Evaluation of `eulerRotEquivSO3`. -/
@[simp, grind =]
theorem eulerRotEquivSO3_apply
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Set.Ico (0 : ℝ) (2 * Real.pi)) :
    (eulerRotEquivSO3 p : Matrix (Fin 3) (Fin 3) ℝ) = eulerRot (azi p.1) (zen p.1) p.2.1 := by
  rfl

/-! ## 4. Equator, Great Circles, and Projection Equivalence `pro:proj_12` -/

/-- The equator `ℰ = {s ∈ 𝕊² | s₂ = 0}` (`L713`). -/
def equator3 : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | s.1 2 = 0}

/-- Definitional expansion of `equator3`. -/
theorem equator3_def :
    equator3 = {s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | s.1 2 = 0} := by rfl

/-- Membership characterization for `equator3`. -/
@[simp, grind =]
theorem mem_equator3_iff {s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    s ∈ equator3 ↔ s.1 2 = 0 := by rfl

/-- Characterization `lem:S(U)` (`L717`): `s ∈ 𝒮(U) ↔ Ψ(n_U)ᵀ s ∈ ℰ`. -/
theorem mem_greatCircle_iff_pointRot_transpose_mem_equator3
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2)
    (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    s ∈ greatCircle U ↔
      (⟨WithLp.toLp 2 ((pointRot (normalVec U))ᵀ *ᵥ s.1.ofLp),
        mem_sphere_so3T_mulVec (pointRot_mem_specialOrthogonalGroup (normalVec U)) s⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∈ equator3 := by
  rw [mem_greatCircle_iff, mem_slicePlane_iff_inner_normalVec_eq_zero, mem_equator3_iff]
  change _ ↔ ((pointRot (normalVec U))ᵀ *ᵥ s.1.ofLp) 2 = 0
  rw [pointRot_transpose_mulVec_apply_two]

/-- Explicit bijection `[0, 2π) ≃ ℰ` sending `γ ↦ Φ(γ, π/2)` (`lem:gamma-S(U)` part 1). -/
noncomputable def equator3EquivIco : Set.Ico (0 : ℝ) (2 * Real.pi) ≃ equator3 where
  toFun γ := ⟨sphParamSphere γ.1 (Real.pi / 2), by simp [mem_equator3_iff]⟩
  invFun s := ⟨azi s.1, azi_mem_Ico s.1⟩
  left_inv γ := Subtype.ext <|
    (azi_zen_sphParamSphere (Or.inl ⟨γ.2, ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩⟩)).1
  right_inv s := by
    apply Subtype.ext; apply Subtype.ext
    change (sphParamSphere (azi s.1) (Real.pi / 2) : EuclideanSpace ℝ (Fin 3)) = s.1
    rw [← show zen s.1 = Real.pi / 2 by rw [zen_def, mem_equator3_iff.mp s.2, Real.arccos_zero]]
    exact congrArg Subtype.val (sphParamSphere_azi_zen s.1)

/-- Evaluation of `equator3EquivIco`. -/
@[simp, grind =]
theorem equator3EquivIco_apply (γ : Set.Ico (0 : ℝ) (2 * Real.pi)) :
    (equator3EquivIco γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      sphParamSphere γ.1 (Real.pi / 2) := by rfl

/-- Explicit bijection `ℰ ≃ 𝒮(U)` given by `s ↦ Ψ(n_U) s` (`lem:gamma-S(U)` part 2). -/
noncomputable def greatCircleEquivEquator3 (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2) :
    equator3 ≃ greatCircle U where
  toFun e :=
    ⟨⟨WithLp.toLp 2 (pointRot (normalVec U) *ᵥ e.1.1.ofLp),
      mem_sphere_so3_mulVec (pointRot_mem_specialOrthogonalGroup (normalVec U)) e.1⟩, by
      rw [mem_greatCircle_iff_pointRot_transpose_mem_equator3]
      convert e.2 using 2; ext i
      change ((pointRot (normalVec U))ᵀ *ᵥ (pointRot (normalVec U) *ᵥ e.1.1.ofLp)) i = e.1.1 i
      rw [Matrix.mulVec_mulVec, so3_T_mul (pointRot_mem_specialOrthogonalGroup (normalVec U)),
        Matrix.one_mulVec]⟩
  invFun s :=
    ⟨⟨WithLp.toLp 2 ((pointRot (normalVec U))ᵀ *ᵥ s.1.1.ofLp),
      mem_sphere_so3T_mulVec (pointRot_mem_specialOrthogonalGroup (normalVec U)) s.1⟩,
      (mem_greatCircle_iff_pointRot_transpose_mem_equator3 U s.1).mp s.2⟩
  left_inv e := by
    ext i
    change ((pointRot (normalVec U))ᵀ *ᵥ (pointRot (normalVec U) *ᵥ e.1.1.ofLp)) i = e.1.1 i
    rw [Matrix.mulVec_mulVec, so3_T_mul (pointRot_mem_specialOrthogonalGroup (normalVec U)),
      Matrix.one_mulVec]
  right_inv s := by
    ext i
    change (pointRot (normalVec U) *ᵥ ((pointRot (normalVec U))ᵀ *ᵥ s.1.1.ofLp)) i = s.1.1 i
    rw [Matrix.mulVec_mulVec, so3_mul_T (pointRot_mem_specialOrthogonalGroup (normalVec U)),
      Matrix.one_mulVec]

/-- Explicit bijection `[0, 2π) ≃ 𝒮(U)` (`lem:gamma-S(U)` part 3, `L754`). -/
noncomputable def greatCircleEquivIco (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2) :
    Set.Ico (0 : ℝ) (2 * Real.pi) ≃ greatCircle U :=
  equator3EquivIco.trans (greatCircleEquivEquator3 U)

/-- Explicit coordinate formula for `greatCircleEquivIco`. -/
@[simp, grind =]
theorem greatCircleEquivIco_apply (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2)
    (γ : Set.Ico (0 : ℝ) (2 * Real.pi)) :
    ((greatCircleEquivIco U γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 (pointRot (normalVec U) *ᵥ (sphParam γ.1 (Real.pi / 2)).ofLp) := by rfl

/-- Spherical-coordinate great-circle projection `𝒫²_{𝒮(U)}(s)` (`L771`). -/
noncomputable def proj2S2 (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2)
    (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  let s' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨WithLp.toLp 2 ((pointRot (normalVec U))ᵀ *ᵥ s.1.ofLp),
      mem_sphere_so3T_mulVec (pointRot_mem_specialOrthogonalGroup (normalVec U)) s⟩
  (greatCircleEquivIco U ⟨azi s', azi_mem_Ico s'⟩).1

/-- Definitional expansion of `proj2S2`. -/
theorem proj2S2_def (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2)
    (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (proj2S2 U s : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 (pointRot (normalVec U) *ᵥ
        (sphParam (azi ⟨WithLp.toLp 2 ((pointRot (normalVec U))ᵀ *ᵥ s.1.ofLp),
          mem_sphere_so3T_mulVec (pointRot_mem_specialOrthogonalGroup (normalVec U)) s⟩)
          (Real.pi / 2)).ofLp) := by rfl

private lemma proj2S2_core_eq_greatCircleProj1
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2)
    {n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hn : n = normalVec U ∨ n = -normalVec U)
    {s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hs : (s : EuclideanSpace ℝ (Fin 3)) ∉ slicePerp U) :
    let s' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨WithLp.toLp 2 ((pointRot n)ᵀ *ᵥ s.1.ofLp),
        mem_sphere_so3T_mulVec (pointRot_mem_specialOrthogonalGroup n) s⟩
    WithLp.toLp 2 (pointRot n *ᵥ (sphParam (azi s') (Real.pi / 2)).ofLp) =
      greatCircleProj1 U s := by
  intro s'
  set γ := azi s'; set β := zen s'
  set w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (pointRot n *ᵥ (sphParam γ (Real.pi / 2)).ofLp)
  have hP := pointRot_mem_specialOrthogonalGroup n
  have hw_plane : w ∈ slicePlane U := by
    rw [mem_slicePlane_iff_inner_normalVec_eq_zero]
    have h2 : ((pointRot n)ᵀ *ᵥ w.ofLp) 2 = 0 := by
      change ((pointRot n)ᵀ *ᵥ (pointRot n *ᵥ (sphParam γ (Real.pi / 2)).ofLp)) 2 = 0
      rw [Matrix.mulVec_mulVec, so3_T_mul hP, Matrix.one_mulVec]; simp
    rw [pointRot_transpose_mulVec_apply_two] at h2
    rcases hn with rfl | rfl
    · exact h2
    · simpa [inner_neg_left] using h2
  have hs'_eq : s'.1.ofLp =
      Real.sin β • (sphParam γ (Real.pi / 2)).ofLp + Real.cos β • ![0, 0, 1] := by
    have hrec : s' = sphParamSphere γ β := (sphParamSphere_azi_zen s').symm
    rw [hrec]; ext i; fin_cases i <;> simp [smul_eq_mul, mul_comm]
  have hs_dec : (s : EuclideanSpace ℝ (Fin 3)) = Real.sin β • w + Real.cos β • n.1 := by
    ext i
    have h1 : s.1.ofLp = pointRot n *ᵥ s'.1.ofLp := by
      change s.1.ofLp = pointRot n *ᵥ ((pointRot n)ᵀ *ᵥ s.1.ofLp)
      rw [Matrix.mulVec_mulVec, so3_mul_T hP, Matrix.one_mulVec]
    rw [hs'_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      pointRot_mulVec_northPole] at h1
    simpa [w, smul_eq_mul] using congr_fun h1 i
  have htr_n : sliceTransposeApply U n.1 = 0 := by
    rcases hn with rfl | rfl
    · exact sliceTransposeApply_normalVec U
    · have h0 : sliceTransposeApply U (normalVec U : EuclideanSpace ℝ (Fin 3)) = 0 :=
        sliceTransposeApply_normalVec U
      ext i; fin_cases i
      · have h00 : ⟪U.1 0, (normalVec U : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
          rw [← sliceTransposeApply_apply_zero, h0]; rfl
        change sliceTransposeApply U (-(normalVec U : EuclideanSpace ℝ (Fin 3))) 0 =
          (0 : EuclideanSpace ℝ (Fin 2)) 0
        rw [sliceTransposeApply_apply_zero, inner_neg_right, h00, neg_zero]; rfl
      · have h01 : ⟪U.1 1, (normalVec U : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
          rw [← sliceTransposeApply_apply_one, h0]; rfl
        change sliceTransposeApply U (-(normalVec U : EuclideanSpace ℝ (Fin 3))) 1 =
          (0 : EuclideanSpace ℝ (Fin 2)) 1
        rw [sliceTransposeApply_apply_one, inner_neg_right, h01, neg_zero]; rfl
  have hn0 : ⟪U.1 0, n.1⟫_ℝ = 0 := by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) htr_n
    simpa [sliceTransposeApply_apply_zero] using this
  have hn1 : ⟪U.1 1, n.1⟫_ℝ = 0 := by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) htr_n
    simpa [sliceTransposeApply_apply_one] using this
  have htr : sliceTransposeApply U s.1 = Real.sin β • sliceTransposeApply U w := by
    ext i; fin_cases i <;>
      simp [hs_dec, sliceTransposeApply_apply_zero, sliceTransposeApply_apply_one, inner_add_right,
        real_inner_smul_right, hn0, hn1]
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_eq_one_iff_dot, orth_mulVec_dot hP.1]
    exact (norm_eq_one_iff_dot _).mp (norm_sphParam γ (Real.pi / 2))
  have hw_tr_norm : ‖sliceTransposeApply U w‖ = 1 := by
    rw [← norm_sliceApply_sliceTransposeApply U w,
      eq_sliceApply_sliceTransposeApply_of_mem_slicePlane hw_plane, hw_norm]
  have hsin_pos : 0 < Real.sin β := lt_of_le_of_ne (sin_zen_nonneg s') <| Ne.symm fun h0 ↦
    hs (mem_slicePerp_iff.mpr (by rw [htr, h0, zero_smul]))
  have hnorm_tr : ‖sliceTransposeApply U s.1‖ = Real.sin β := by
    rw [htr, norm_smul, hw_tr_norm, mul_one, Real.norm_of_nonneg hsin_pos.le]
  rw [greatCircleProj1_def, hnorm_tr, htr, sliceApply_smul,
    eq_sliceApply_sliceTransposeApply_of_mem_slicePlane hw_plane,
    smul_smul, inv_mul_cancel₀ hsin_pos.ne', one_smul]

/-- Proposition `pro:proj_12` (`L773`): `𝒫²_{𝒮(U)}(s) = 𝒫¹_{𝒮(U)}(s)` on `𝕊² \ {±n_U}`. -/
theorem coe_proj2S2_eq_greatCircleProj1 (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2)
    {s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hs : (s : EuclideanSpace ℝ (Fin 3)) ∉ slicePerp U) :
    (proj2S2 U s : EuclideanSpace ℝ (Fin 3)) = greatCircleProj1 U s :=
  proj2S2_core_eq_greatCircleProj1 U (Or.inl rfl) hs

/-! ## 5. Parameter Correspondence `lem:trans_param_1` and Semicircles `pro:SC` -/

/-- Lemma `lem:trans_param_1` forward direction (`L821–826`): every `(z, U) ∈ 𝕊¹ × V₂(ℝ³)` is
represented by `(α*, β*, γ) ∈ [0, 2π) × [0, π] × [0, 2π)`. -/
theorem trans_param_1_forward (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2) :
    ∃ α ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∃ β ∈ Set.Icc (0 : ℝ) Real.pi,
      ∃ γ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        normalVec U = sphParamSphere α β ∧
          (sliceApply U z.1).ofLp =
            pointRot (normalVec U) *ᵥ (sphParam γ (Real.pi / 2)).ofLp := by
  let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨sliceApply U z.1, by simp⟩
  have hp_mem : p ∈ greatCircle U := by
    rw [mem_greatCircle_iff]; exact sliceApply_mem_slicePlane U _
  set γ := (greatCircleEquivIco U).symm ⟨p, hp_mem⟩
  refine ⟨azi (normalVec U), azi_mem_Ico _, zen (normalVec U), zen_mem_Icc _, γ.1, γ.2,
    (sphParamSphere_azi_zen (normalVec U)).symm, ?_⟩
  have h := congr_arg (fun q : greatCircle U ↦ (q.1 : EuclideanSpace ℝ (Fin 3)).ofLp)
    ((greatCircleEquivIco U).apply_symm_apply ⟨p, hp_mem⟩)
  rw [greatCircleEquivIco_apply U γ] at h
  exact h.symm

private lemma crossProduct_col0_col1_of_mem_SO3 {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (Q *ᵥ ![1, 0, 0]) ⨯₃ (Q *ᵥ ![0, 1, 0]) = Q *ᵥ ![0, 0, 1] := by
  let c0 := Q *ᵥ ![1, 0, 0]; let c1 := Q *ᵥ ![0, 1, 0]; let c2 := Q *ᵥ ![0, 0, 1]
  have hc0 : c0 ⬝ᵥ c0 = 1 := by rw [orth_mulVec_dot hQ.1]; simp
  have hc1 : c1 ⬝ᵥ c1 = 1 := by rw [orth_mulVec_dot hQ.1]; simp
  have hc2 : c2 ⬝ᵥ c2 = 1 := by rw [orth_mulVec_dot hQ.1]; simp
  have hc01 : c0 ⬝ᵥ c1 = 0 := by
    calc (Q *ᵥ ![1, 0, 0]) ⬝ᵥ (Q *ᵥ ![0, 1, 0])
        = (![1, 0, 0] ᵥ* Qᵀ) ⬝ᵥ (Q *ᵥ ![0, 1, 0]) := by rw [Matrix.vecMul_transpose]
      _ = (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ ![0, 1, 0])) := by
          rw [← Matrix.dotProduct_mulVec]
      _ = (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ((Qᵀ * Q) *ᵥ ![0, 1, 0]) := by
          rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [so3_T_mul hQ, Matrix.one_mulVec]; simp
  have hcr2 : (c0 ⨯₃ c1) ⬝ᵥ (c0 ⨯₃ c1) = 1 := by rw [cross_dot_cross, hc0, hc1, hc01]; ring
  have hdet : c2 ⬝ᵥ (c0 ⨯₃ c1) = 1 := by
    rw [triple_product_eq_det]
    change (Matrix.of ![c2, c0, c1]).det = 1
    rw [Matrix.det_fin_three]
    have hQd := (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).2
    rw [Matrix.det_fin_three] at hQd
    dsimp [c0, c1, c2]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    dsimp
    linarith
  have hsq : (c0 ⨯₃ c1 - c2) ⬝ᵥ (c0 ⨯₃ c1 - c2) = 0 := by
    rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, hcr2, hc2, dotProduct_comm (c0 ⨯₃ c1) c2,
      hdet]; ring
  have hnorm : ‖WithLp.toLp 2 (c0 ⨯₃ c1 - c2)‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact hsq
  exact sub_eq_zero.mp <| funext fun i ↦
    congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

/-- Lemma `lem:trans_param_1` converse (`L827`): every `(α*, β*, γ) ∈ [0, 2π) × [0, π] × [0, 2π)`
arises from some `(z, U) ∈ 𝕊¹ × V₂(ℝ³)`. -/
theorem trans_param_1_converse {α β γ : ℝ} (_hα : α ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (_hβ : β ∈ Set.Icc (0 : ℝ) Real.pi) (_hγ : γ ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    ∃ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∃ U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2,
        normalVec U = sphParamSphere α β ∧
          (sliceApply U z.1).ofLp = pointRot (normalVec U) *ᵥ (sphParam γ (Real.pi / 2)).ofLp := by
  let s := sphParamSphere α β; let P := pointRot s
  have hP := pointRot_mem_specialOrthogonalGroup s
  let u0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (P *ᵥ ![1, 0, 0])
  let u1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (P *ᵥ ![0, 1, 0])
  have hu0 : u0.ofLp ⬝ᵥ u0.ofLp = 1 := by rw [orth_mulVec_dot hP.1]; simp
  have hu1 : u1.ofLp ⬝ᵥ u1.ofLp = 1 := by rw [orth_mulVec_dot hP.1]; simp
  have hu01 : u0.ofLp ⬝ᵥ u1.ofLp = 0 := by
    calc (P *ᵥ ![1, 0, 0]) ⬝ᵥ (P *ᵥ ![0, 1, 0])
        = (![1, 0, 0] ᵥ* Pᵀ) ⬝ᵥ (P *ᵥ ![0, 1, 0]) := by rw [Matrix.vecMul_transpose]
      _ = (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ (Pᵀ *ᵥ (P *ᵥ ![0, 1, 0])) := by
          rw [← Matrix.dotProduct_mulVec]
      _ = (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ((Pᵀ * P) *ᵥ ![0, 1, 0]) := by
          rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [so3_T_mul hP, Matrix.one_mulVec]; simp
  let U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2 :=
    ⟨![u0, u1], TauCeti.mem_stiefel_two_euclideanSpace_iff.mpr ⟨hu0, hu1, hu01⟩⟩
  have hn : normalVec U = s := Subtype.ext <| WithLp.ofLp_injective 2 <| by
    rw [coe_normalVec]
    exact (crossProduct_col0_col1_of_mem_SO3 hP).trans (pointRot_mulVec_northPole s)
  let z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨WithLp.toLp 2 ![Real.cos γ, Real.sin γ], by
      rw [mem_sphere_toLp_iff, Matrix.vec2_dotProduct]; dsimp
      linear_combination Real.cos_sq_add_sin_sq γ⟩
  refine ⟨z, U, hn, ?_⟩
  rw [hn, sliceApply_def]
  have hsp : (sphParam γ (Real.pi / 2)).ofLp =
      Real.cos γ • ![1, 0, 0] + Real.sin γ • ![0, 1, 0] := by
    ext i; fin_cases i <;> simp [smul_eq_mul]
  rw [hsp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; rfl

/-- Semicircle `𝒮𝒞^γ_{α, β} = {s ∈ 𝕊² | azi(Ψ(Φ(α, β))ᵀ s) = γ}` (`eq:SC(U,gamma)`, `L866`). -/
noncomputable def semicircle3 (α β γ : ℝ) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
    azi ⟨WithLp.toLp 2 ((pointRot (sphParamSphere α β))ᵀ *ᵥ s.1.ofLp),
      mem_sphere_so3T_mulVec (pointRot_mem_specialOrthogonalGroup (sphParamSphere α β)) s⟩ = γ}

/-- Open semicircle `𝒮𝒞^γ_{α, β} \ {±Φ(α, β)}` (`eq:SC(U,gamma),2`, `L872`). -/
noncomputable def semicircle3Open (α β γ : ℝ) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  semicircle3 α β γ \ {sphParamSphere α β, -sphParamSphere α β}

/-- Definitional expansion of `semicircle3`. -/
theorem semicircle3_def (α β γ : ℝ) :
    semicircle3 α β γ =
      {s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        azi ⟨WithLp.toLp 2 ((pointRot (sphParamSphere α β))ᵀ *ᵥ s.1.ofLp),
          mem_sphere_so3T_mulVec (pointRot_mem_specialOrthogonalGroup (sphParamSphere α β)) s⟩ =
          γ} := by rfl

/-- Definitional expansion of `semicircle3Open`. -/
theorem semicircle3Open_def (α β γ : ℝ) :
    semicircle3Open α β γ = semicircle3 α β γ \ {sphParamSphere α β, -sphParamSphere α β} := by
  rfl

/-- Remark `rm:SC` (`L869–875`): when `γ ≠ 0`, `semicircle3 α β γ = semicircle3Open α β γ`. -/
theorem semicircle3_eq_semicircle3Open {α β γ : ℝ} (hγ : γ ≠ 0) :
    semicircle3 α β γ = semicircle3Open α β γ := by
  ext s; refine ⟨fun hs ↦ ⟨hs, ?_⟩, fun hs ↦ hs.1⟩
  rintro (rfl | rfl)
  · have hvec : (pointRot (sphParamSphere α β))ᵀ *ᵥ (sphParamSphere α β).1.ofLp = ![0, 0, 1] :=
      pointRot_transpose_mulVec_self _
    have h0 : azi ⟨WithLp.toLp 2 ((pointRot (sphParamSphere α β))ᵀ *ᵥ
        (sphParamSphere α β).1.ofLp),
        mem_sphere_so3T_mulVec (pointRot_mem_specialOrthogonalGroup _) _⟩ = 0 :=
      azi_of_xy_eq_zero (congr_fun hvec 0) (congr_fun hvec 1)
    exact hγ (hs.symm.trans h0)
  · have hvec : (pointRot (sphParamSphere α β))ᵀ *ᵥ (-sphParamSphere α β).1.ofLp =
        -![0, 0, 1] := by
      change (pointRot (sphParamSphere α β))ᵀ *ᵥ -(sphParamSphere α β).1.ofLp = -![0, 0, 1]
      rw [Matrix.mulVec_neg, pointRot_transpose_mulVec_self]
    have h0 : azi ⟨WithLp.toLp 2 ((pointRot (sphParamSphere α β))ᵀ *ᵥ
        (-sphParamSphere α β).1.ofLp),
        mem_sphere_so3T_mulVec (pointRot_mem_specialOrthogonalGroup _) _⟩ = 0 :=
      azi_of_xy_eq_zero ((congr_fun hvec 0).trans neg_zero) ((congr_fun hvec 1).trans neg_zero)
    exact hγ (hs.symm.trans h0)

private lemma mem_semicircle3_sdiff_iff_sliceCoordProj_of_normal
    {z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    {U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2}
    {α β γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hn : sphParamSphere α β = normalVec U ∨ sphParamSphere α β = -normalVec U)
    (hz : (sliceApply U z.1).ofLp =
      pointRot (sphParamSphere α β) *ᵥ (sphParam γ (Real.pi / 2)).ofLp)
    (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    s ∈ semicircle3 α β γ \ {normalVec U, -normalVec U} ↔
      (s : EuclideanSpace ℝ (Fin 3)) ∉ slicePerp U ∧ sliceCoordProj U s = z := by
  have hpoles : s ∉ ({normalVec U, -normalVec U} : Set _) ↔
      (s : EuclideanSpace ℝ (Fin 3)) ∉ slicePerp U := by rw [mem_slicePerp_sphere_iff]; simp
  constructor
  · rintro ⟨hs_sc, hs_not⟩
    have hs_perp := hpoles.mp hs_not; refine ⟨hs_perp, ?_⟩
    have hproj := proj2S2_core_eq_greatCircleProj1 U hn hs_perp
    dsimp only at hproj
    rw [greatCircleProj1_eq_sliceApply_sliceCoordProj hs_perp] at hproj
    have hs_azi : azi ⟨WithLp.toLp 2 ((pointRot (sphParamSphere α β))ᵀ *ᵥ s.1.ofLp), _⟩ = γ :=
      hs_sc
    rw [hs_azi] at hproj
    have hproj' : sliceApply U z.1 =
        sliceApply U (sliceCoordProj U s : EuclideanSpace ℝ (Fin 2)) :=
      WithLp.ofLp_injective 2 (hz.trans (congr_arg WithLp.ofLp hproj))
    ext i
    have htr := congr_arg (sliceTransposeApply U) hproj'
    rw [sliceTransposeApply_sliceApply, sliceTransposeApply_sliceApply] at htr
    exact congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) htr.symm
  · rintro ⟨hs_perp, hcoord⟩
    refine ⟨?_, hpoles.mpr hs_perp⟩
    have hproj := proj2S2_core_eq_greatCircleProj1 U hn hs_perp
    dsimp only at hproj
    rw [greatCircleProj1_eq_sliceApply_sliceCoordProj hs_perp, hcoord] at hproj
    have hproj' : pointRot (sphParamSphere α β) *ᵥ
        (sphParam (azi ⟨WithLp.toLp 2 ((pointRot (sphParamSphere α β))ᵀ *ᵥ s.1.ofLp), _⟩)
          (Real.pi / 2)).ofLp =
        pointRot (sphParamSphere α β) *ᵥ (sphParam γ (Real.pi / 2)).ofLp :=
      (congr_arg WithLp.ofLp hproj).trans hz
    have hmul := congr_arg ((pointRot (sphParamSphere α β))ᵀ *ᵥ ·) hproj'
    dsimp only at hmul
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      so3_T_mul (pointRot_mem_specialOrthogonalGroup (sphParamSphere α β)),
      Matrix.one_mulVec, Matrix.one_mulVec] at hmul
    set s' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨WithLp.toLp 2 ((pointRot (sphParamSphere α β))ᵀ *ᵥ s.1.ofLp),
        mem_sphere_so3T_mulVec (pointRot_mem_specialOrthogonalGroup (sphParamSphere α β)) s⟩
    have heq : sphParamSphere (azi s') (Real.pi / 2) = sphParamSphere γ (Real.pi / 2) :=
      Subtype.ext <| WithLp.ofLp_injective 2 hmul
    have hazi := congr_arg (fun w : equator3 ↦ (equator3EquivIco.symm w).1)
      (Subtype.ext heq : equator3EquivIco ⟨azi s', azi_mem_Ico s'⟩ = equator3EquivIco ⟨γ, hγ⟩)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hazi
    exact hazi

/-- Proposition `pro:SC` (`L879`): away from `{±n_U}`, the semicircle `𝒮𝒞^γ_{α*, β*}` coincides
with the fiber `{s ∈ 𝕊² \ {±n_U} | P^U(s) = z}`. -/
theorem semicircle3_sdiff_eq_sliceCoordProj_preimage
    {z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    {U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2}
    {α β γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hn : normalVec U = sphParamSphere α β)
    (hz : (sliceApply U z.1).ofLp = pointRot (normalVec U) *ᵥ (sphParam γ (Real.pi / 2)).ofLp) :
    semicircle3 α β γ \ {normalVec U, -normalVec U} =
      {s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        (s : EuclideanSpace ℝ (Fin 3)) ∉ slicePerp U ∧ sliceCoordProj U s = z} := by
  ext s; exact mem_semicircle3_sdiff_iff_sliceCoordProj_of_normal hγ (Or.inl hn.symm)
    (by rw [← hn]; exact hz) s

/-- Remark `L899–902`: any two parameter triples representing `(z, U)` (even with opposite normal
orientation `±n_U`) yield identical open semicircles `𝒮𝒞 \ {±n_U}`. -/
theorem semicircle3_sdiff_poles_eq
    {z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    {U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2}
    {α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) (hγ₂ : γ₂ ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hn₁ : sphParamSphere α₁ β₁ = normalVec U ∨ sphParamSphere α₁ β₁ = -normalVec U)
    (hn₂ : sphParamSphere α₂ β₂ = normalVec U ∨ sphParamSphere α₂ β₂ = -normalVec U)
    (hz₁ : (sliceApply U z.1).ofLp =
      pointRot (sphParamSphere α₁ β₁) *ᵥ (sphParam γ₁ (Real.pi / 2)).ofLp)
    (hz₂ : (sliceApply U z.1).ofLp =
      pointRot (sphParamSphere α₂ β₂) *ᵥ (sphParam γ₂ (Real.pi / 2)).ofLp) :
    semicircle3 α₁ β₁ γ₁ \ {normalVec U, -normalVec U} =
      semicircle3 α₂ β₂ γ₂ \ {normalVec U, -normalVec U} := by
  ext s; rw [mem_semicircle3_sdiff_iff_sliceCoordProj_of_normal hγ₁ hn₁ hz₁ s,
    mem_semicircle3_sdiff_iff_sliceCoordProj_of_normal hγ₂ hn₂ hz₂ s]

/-- Remark `L899–902` pole-dependence witness: for `U = [e₀, e₁]` and `z = (1, 0)`, comparing
`(0, 0, 0)` (for `n_U = e₂`) vs `(0, π, π)` (for `-n_U = -e₂`), the north pole `e₂` lies in
`semicircle3 0 0 0` and not in `semicircle3 0 π π`, while their open semicircles agree. -/
theorem semicircle3_pole_depends_on_normal_sign :
    let U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2 :=
      ⟨![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1], by
        rw [TauCeti.mem_stiefel_two_euclideanSpace_iff]; simp⟩
    let z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    let np : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨EuclideanSpace.single 2 1, by simp⟩
    normalVec U = sphParamSphere 0 0 ∧ -normalVec U = sphParamSphere 0 Real.pi ∧
      (sliceApply U z.1).ofLp =
        pointRot (sphParamSphere 0 0) *ᵥ (sphParam 0 (Real.pi / 2)).ofLp ∧
      (sliceApply U z.1).ofLp =
        pointRot (sphParamSphere 0 Real.pi) *ᵥ (sphParam Real.pi (Real.pi / 2)).ofLp ∧
      np ∈ semicircle3 0 0 0 ∧ np ∉ semicircle3 0 Real.pi Real.pi ∧
      semicircle3Open 0 0 0 = semicircle3Open 0 Real.pi Real.pi := by
  intro U z np
  have hU0 : (U.1 0).ofLp = ![1, 0, 0] := by ext i; fin_cases i <;> simp [U]
  have hU1 : (U.1 1).ofLp = ![0, 1, 0] := by ext i; fin_cases i <;> simp [U]
  have hn : normalVec U = sphParamSphere 0 0 := by
    ext i; simp only [coe_normalVec, coe_sphParamSphere, ofLp_sphParam, hU0, hU1, cross_apply]
    fin_cases i <;> simp
  have hnn : -normalVec U = sphParamSphere 0 Real.pi := by rw [hn]; ext i; fin_cases i <;> simp
  have hpt0 : pointRot (sphParamSphere 0 0) = 1 := by
    have h := azi_zen_sphParamSphere (Or.inr ⟨rfl, Or.inl rfl⟩)
    rw [pointRot_def, h.1, h.2, eulerRot_def, rotZ_zero, rotY_zero, Matrix.mul_one, Matrix.mul_one]
  have hptπ : pointRot (sphParamSphere 0 Real.pi) = rotY Real.pi := by
    have h := azi_zen_sphParamSphere (Or.inr ⟨rfl, Or.inr rfl⟩)
    rw [pointRot_def, h.1, h.2, eulerRot_def, rotZ_zero, Matrix.one_mul, Matrix.mul_one]
  have hz0 : (sliceApply U z.1).ofLp =
      pointRot (sphParamSphere 0 0) *ᵥ (sphParam 0 (Real.pi / 2)).ofLp := by
    rw [hpt0, Matrix.one_mulVec, sliceApply_def]; ext i; fin_cases i <;> simp [U, z]
  have hzπ : (sliceApply U z.1).ofLp =
      pointRot (sphParamSphere 0 Real.pi) *ᵥ (sphParam Real.pi (Real.pi / 2)).ofLp := by
    rw [hptπ, sliceApply_def]; ext i; fin_cases i <;>
      simp [U, z, rotY_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hnp0 : np ∈ semicircle3 0 0 0 := by
    change azi _ = 0; refine azi_of_xy_eq_zero ?_ ?_ <;> simp [hpt0, np]
  have hnpπ : np ∉ semicircle3 0 Real.pi Real.pi := by
    intro hmem
    have h0 : azi ⟨WithLp.toLp 2 ((pointRot (sphParamSphere 0 Real.pi))ᵀ *ᵥ np.1.ofLp),
        mem_sphere_so3T_mulVec (pointRot_mem_specialOrthogonalGroup _) np⟩ = 0 :=
      azi_of_xy_eq_zero (by simp [hptπ, rotY_def, Matrix.mulVec, dotProduct, np])
        (by simp [hptπ, rotY_def, Matrix.mulVec, dotProduct, np])
    exact Real.pi_ne_zero (h0.symm.trans hmem).symm
  have hopen : semicircle3Open 0 0 0 = semicircle3Open 0 Real.pi Real.pi := by
    rw [semicircle3Open_def, semicircle3Open_def, ← hn, ← hnn]
    rw [show ({-normalVec U, - -normalVec U} :
        Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) =
      {normalVec U, -normalVec U} from by ext w; simp [or_comm]]
    exact semicircle3_sdiff_poles_eq ⟨le_rfl, Real.two_pi_pos⟩
      ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
      (Or.inl hn.symm) (Or.inr hnn.symm) hz0 hzπ
  exact ⟨hn, hnn, hz0, hzπ, hnp0, hnpπ, hopen⟩

end Papers.arxiv_2411_06055
