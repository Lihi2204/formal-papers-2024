module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermina Fongi, María Celeste Gonzalez,
   "Proper splittings of Hilbert space operators", arXiv:2403.10247 (v1),
   https://arxiv.org/abs/2403.10247, DOI: https://doi.org/10.1016/j.jmaa.2024.129093.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
public import PaperLib.Analysis.InnerProductSpace.GroupInverse
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Core Definitions for Proper Splittings of Hilbert Space Operators

Foundational operator-theoretic definitions and basic API for *Proper splittings of Hilbert space
operators* by Guillermina Fongi and María Celeste Gonzalez (`arXiv:2403.10247v1`), proved under
standard Lean axioms:

1. **Orthogonal range projection** (`rangeProj`): the orthogonal projection `P_T` onto the closure
   of `T.range` (which equals `T.range` when `T` has closed range), together with `P_{T*}` onto
   `T.kerᗮ` and closed-range Moore–Penrose identities `T ∘L T⁺ = P_T` and `T⁺ ∘L T = P_{T*}`.
2. **Real-valued operator spectral radius** (`opSpectralRadius`): the real spectral radius
   `ρ(A) = (spectralRadius ℂ A).toReal` with norm bounds, equality `ρ(A) = ‖A‖` for normal and
   self-adjoint operators, product commutativity `ρ(A ∘L B) = ρ(B ∘L A)`, similarity and unitary
   invariance, and the Banach-algebra power-convergence criterion `A ^ k → 0 ↔ ρ(A) < 1`.
3. **Reduced solution for a closed complement** (`reducedSolution`): for a closed complement `M` of
   `T.ker` (`H = M ⊕ T.ker`), the unique bounded operator `X_M` with `T ∘L X_M = S` and
   `X_M.range ≤ M` when `S.range ≤ T.range`, specializing to Douglas' reduced solution
   `S.rightFactorThru T` on `T.kerᗮ`.
4. **Operator product classes** (`MemProjMulHermitian`, `MemProjMulPositive`, `MemProjMulProj`):
   products `P ∘L B` of orthogonal projections with Hermitian, positive, and orthogonal-projection
   operators.
5. **Proper splittings, iterative process, and convergence** (`IsProperSplitting`, `splittingIter`,
   `ProperSplittingConverges`): decompositions `T = U - V` preserving range and kernel, the
   affine operator iteration `X_{k+1} = Y_M ∘L X_k + Z_M`, and the spectral-radius convergence
   condition `ρ(U⁺ ∘L V) < 1`.
6. **Named proper splittings**: the polar proper splitting (`polarSplittingRest`,
   `PolarSplittingConverges`), the oblique `Q_T`-proper and group proper splittings for split
   operators (`qSplittingRest`, `QSplittingConverges`, `groupSplittingRest`,
   `GroupSplittingConverges`), and the Moore–Penrose and projection proper splittings for
   closed-range Hermitian operators (`mpSplittingRest`, `MPSplittingConverges`,
   `projSplittingRest`, `ProjSplittingConverges`).
-/

public section

open scoped InnerProduct InnerProductSpace ENNReal NNReal Topology

namespace Papers.arxiv_2403_10247

private lemma starProjection_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U V : Submodule ℂ E} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (h : U = V) :
    U.starProjection = V.starProjection := by
  subst h; rfl

/-! ### 1. Orthogonal range projection (`rangeProj`) -/

section RangeProjCodomainComplete

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- The orthogonal projection onto the topological closure of the range of a bounded linear
operator `T : H₁ →L[ℂ] H₂`. When `T` has closed range, this is the orthogonal projection onto
`T.range`. -/
noncomputable def rangeProj (T : H₁ →L[ℂ] H₂) : H₂ →L[ℂ] H₂ :=
  T.range.topologicalClosure.starProjection

/-- Definitional formula for `rangeProj` via `Submodule.starProjection`. -/
theorem rangeProj_def (T : H₁ →L[ℂ] H₂) :
    rangeProj T = T.range.topologicalClosure.starProjection := by rfl

/-- The orthogonal range projection `rangeProj T` is idempotent under operator composition. -/
@[simp] theorem rangeProj_comp_rangeProj (T : H₁ →L[ℂ] H₂) :
    rangeProj T ∘L rangeProj T = rangeProj T :=
  T.range.topologicalClosure.isIdempotentElem_starProjection

/-- The Hilbert-space adjoint of `rangeProj T` is `rangeProj T`. -/
@[simp] theorem adjoint_rangeProj (T : H₁ →L[ℂ] H₂) : (rangeProj T).adjoint = rangeProj T :=
  ((ContinuousLinearMap.eq_adjoint_iff (rangeProj T) (rangeProj T)).mpr
    T.range.topologicalClosure.starProjection_isSymmetric).symm

/-- The orthogonal range projection `rangeProj T` is self-adjoint. -/
@[simp] theorem isSelfAdjoint_rangeProj (T : H₁ →L[ℂ] H₂) : IsSelfAdjoint (rangeProj T) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_rangeProj]

/-- The orthogonal range projection `rangeProj T` is a star projection. -/
@[simp] theorem isStarProjection_rangeProj (T : H₁ →L[ℂ] H₂) : IsStarProjection (rangeProj T) :=
  ⟨rangeProj_comp_rangeProj T, isSelfAdjoint_rangeProj T⟩

/-- The operator norm of `rangeProj T` is at most `1`. -/
theorem opNorm_rangeProj_le_one (T : H₁ →L[ℂ] H₂) : ‖rangeProj T‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  rw [one_mul, rangeProj_def]
  have hpyth := T.range.topologicalClosure.norm_sq_eq_add_norm_sq_starProjection y
  have hsq : ‖T.range.topologicalClosure.starProjection y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    linarith [sq_nonneg ‖T.range.topologicalClosureᗮ.starProjection y‖]
  nlinarith [norm_nonneg (T.range.topologicalClosure.starProjection y), norm_nonneg y]

/-- Left-composing `T` with its orthogonal range projection `rangeProj T` leaves `T` unchanged. -/
@[simp] theorem rangeProj_comp_self (T : H₁ →L[ℂ] H₂) : rangeProj T ∘L T = T := by
  ext x
  exact Submodule.starProjection_eq_self_iff.mpr
    (T.range.le_topologicalClosure (LinearMap.mem_range_self _ x))

/-- For the zero operator, `rangeProj 0 = 0`. -/
@[simp] theorem rangeProj_zero : rangeProj (0 : H₁ →L[ℂ] H₂) = 0 := by
  rw [rangeProj_def]
  have hbot : (0 : H₁ →L[ℂ] H₂).range.topologicalClosure = ⊥ := by
    have hr : (0 : H₁ →L[ℂ] H₂).range = ⊥ := LinearMap.range_zero
    rw [hr]; exact isClosed_singleton.submodule_topologicalClosure_eq
  rw [starProjection_congr hbot, Submodule.starProjection_bot]

/-- When `T` has closed range, the range of `rangeProj T` is `T.range`. -/
theorem range_rangeProj_of_isClosed_range {T : H₁ →L[ℂ] H₂} (hT : IsClosed (T.range : Set H₂)) :
    (rangeProj T).range = T.range := by
  rw [rangeProj_def, Submodule.range_starProjection, hT.submodule_topologicalClosure_eq]

/-- The kernel of `rangeProj T` is `T.rangeᗮ` whenever `T` has closed range. -/
theorem ker_rangeProj_of_isClosed_range {T : H₁ →L[ℂ] H₂} (hT : IsClosed (T.range : Set H₂)) :
    (rangeProj T).ker = T.rangeᗮ := by
  rw [rangeProj_def, Submodule.ker_starProjection, hT.submodule_topologicalClosure_eq]

/-- When `T` has closed range and `T.range` carries an orthogonal projection instance, `rangeProj T`
agrees with `T.range.starProjection`. -/
theorem rangeProj_eq_starProjection_of_hasOrthogonalProjection {T : H₁ →L[ℂ] H₂}
    [T.range.HasOrthogonalProjection] (hT : IsClosed (T.range : Set H₂)) :
    rangeProj T = T.range.starProjection :=
  starProjection_congr hT.submodule_topologicalClosure_eq

end RangeProjCodomainComplete

section RangeProjBothComplete

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Right-composing `T` with the orthogonal range projection of `T.adjoint` leaves `T` unchanged. -/
@[simp] theorem self_comp_rangeProj_adjoint (T : H₁ →L[ℂ] H₂) : T ∘L rangeProj T.adjoint = T := by
  apply ContinuousLinearMap.adjoint.injective
  rw [ContinuousLinearMap.adjoint_comp, adjoint_rangeProj, rangeProj_comp_self]

/-- The orthogonal range projection of `T.adjoint` coincides with the orthogonal projection onto
`T.kerᗮ`. -/
theorem rangeProj_adjoint_eq_starProjection_ker_orthogonal (T : H₁ →L[ℂ] H₂) :
    rangeProj T.adjoint = T.kerᗮ.starProjection := by
  rw [rangeProj_def]
  apply starProjection_congr
  have hker : T.ker = T.adjoint.rangeᗮ := by
    simpa only [ContinuousLinearMap.adjoint_adjoint] using T.adjoint.orthogonal_range.symm
  rw [hker, Submodule.orthogonal_orthogonal_eq_closure]

/-- For a closed-range operator `T`, `T ∘L T.moorePenrose hT = rangeProj T`. -/
theorem comp_moorePenrose_eq_rangeProj {T : H₁ →L[ℂ] H₂} (hT : IsClosed (T.range : Set H₂)) :
    T ∘L T.moorePenrose hT = rangeProj T := by
  have : CompleteSpace T.range := hT.completeSpace_coe
  rw [T.comp_moorePenrose_eq_starProjection_range hT,
    rangeProj_eq_starProjection_of_hasOrthogonalProjection hT]

/-- For a closed-range operator `T`, `T.moorePenrose hT ∘L T = rangeProj T.adjoint`. -/
theorem moorePenrose_comp_eq_rangeProj_adjoint {T : H₁ →L[ℂ] H₂}
    (hT : IsClosed (T.range : Set H₂)) :
    T.moorePenrose hT ∘L T = rangeProj T.adjoint := by
  rw [T.moorePenrose_comp_eq_starProjection_ker_orthogonal hT,
    rangeProj_adjoint_eq_starProjection_ker_orthogonal]

/-- For a self-adjoint operator `T`, `rangeProj T.adjoint = rangeProj T`. -/
theorem rangeProj_eq_of_isSelfAdjoint {T : H →L[ℂ] H} (hsa : IsSelfAdjoint T) :
    rangeProj T.adjoint = rangeProj T := by
  rw [← ContinuousLinearMap.star_eq_adjoint, hsa.star_eq]

/-- Every star projection `P` with closed range satisfies `P.moorePenrose hcl = P`. -/
theorem moorePenrose_of_isStarProjection {P : H →L[ℂ] H} (hP : IsStarProjection P)
    (hcl : IsClosed (P.range : Set H)) : P.moorePenrose hcl = P := by
  symm
  rw [← P.eq_moorePenrose_iff_isMoorePenroseInverse hcl P]
  have hPP : P ∘L P = P := hP.isIdempotentElem
  have hPPP : P ∘L P ∘L P = P := by rw [hPP, hPP]
  have hsymm : LinearMap.IsSymmetric ((P : H →ₗ[ℂ] H) ∘ₗ (P : H →ₗ[ℂ] H)) := by
    have hcoe : (P : H →ₗ[ℂ] H) ∘ₗ (P : H →ₗ[ℂ] H) = (P : H →ₗ[ℂ] H) :=
      congrArg ContinuousLinearMap.toLinearMap hPP
    rw [hcoe]
    intro x y
    calc
      ⟪P x, y⟫_ℂ = ⟪x, P.adjoint y⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right P x y).symm
      _ = ⟪x, P y⟫_ℂ := by rw [← ContinuousLinearMap.star_eq_adjoint, hP.isSelfAdjoint.star_eq]
  exact ⟨congrArg ContinuousLinearMap.toLinearMap hPPP,
    congrArg ContinuousLinearMap.toLinearMap hPPP, hsymm, hsymm⟩

omit [CompleteSpace H₁] in
/-- The Moore–Penrose pseudoinverse of `rangeProj T` is `rangeProj T`. -/
@[simp] theorem moorePenrose_rangeProj (T : H₁ →L[ℂ] H₂)
    (hcl : IsClosed ((rangeProj T).range : Set H₂)) :
    (rangeProj T).moorePenrose hcl = rangeProj T :=
  moorePenrose_of_isStarProjection (isStarProjection_rangeProj T) hcl

end RangeProjBothComplete

/-! ### 2. Real-valued operator spectral radius (`opSpectralRadius`) -/

section OpSpectralRadiusBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The real-valued spectral radius `ρ(A)` of a bounded linear operator `A : H →L[ℂ] H`. -/
noncomputable def opSpectralRadius (A : H →L[ℂ] H) : ℝ := (spectralRadius ℂ A).toReal

/-- Definitional formula for `opSpectralRadius` in terms of `spectralRadius ℂ`. -/
theorem opSpectralRadius_def (A : H →L[ℂ] H) :
    opSpectralRadius A = (spectralRadius ℂ A).toReal := by rfl

/-- The spectral radius `opSpectralRadius A` is nonnegative. -/
@[simp] theorem opSpectralRadius_nonneg (A : H →L[ℂ] H) : 0 ≤ opSpectralRadius A :=
  ENNReal.toReal_nonneg

/-- The spectral radius of the zero operator is `0`. -/
@[simp] theorem opSpectralRadius_zero : opSpectralRadius (0 : H →L[ℂ] H) = 0 := by
  simp [opSpectralRadius_def]

end OpSpectralRadiusBasic

section OpSpectralRadiusComplete

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- The `ℝ≥0∞`-valued spectral radius of a bounded Hilbert-space operator is always finite. -/
theorem spectralRadius_ne_top (A : H →L[ℂ] H) : spectralRadius ℂ A ≠ ⊤ :=
  ((spectralRadius_le_nnNorm A).trans_lt ENNReal.coe_lt_top).ne

/-- Coercing `opSpectralRadius A` back into `ℝ≥0∞` recovers `spectralRadius ℂ A`. -/
@[simp] theorem ofReal_opSpectralRadius (A : H →L[ℂ] H) :
    ENNReal.ofReal (opSpectralRadius A) = spectralRadius ℂ A :=
  ENNReal.ofReal_toReal (spectralRadius_ne_top A)

/-- The spectral radius of any bounded linear operator is bounded above by its operator norm. -/
theorem opSpectralRadius_le_opNorm (A : H →L[ℂ] H) : opSpectralRadius A ≤ ‖A‖ := by
  rw [opSpectralRadius_def, ← coe_nnNorm]
  exact ENNReal.toReal_le_coe_of_le_coe (spectralRadius_le_nnNorm A)

/-- `opSpectralRadius A < 1` if and only if `spectralRadius ℂ A < 1`. -/
theorem opSpectralRadius_lt_one_iff (A : H →L[ℂ] H) :
    opSpectralRadius A < 1 ↔ spectralRadius ℂ A < 1 := by
  rw [← ofReal_opSpectralRadius A, ← ENNReal.ofReal_one]
  exact ⟨(ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr,
    (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp⟩

/-- `opSpectralRadius A ≤ 1` if and only if `spectralRadius ℂ A ≤ 1`. -/
theorem opSpectralRadius_le_one_iff (A : H →L[ℂ] H) :
    opSpectralRadius A ≤ 1 ↔ spectralRadius ℂ A ≤ 1 := by
  rw [← ofReal_opSpectralRadius A, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).symm

/-- For a normal Hilbert-space operator `A`, `opSpectralRadius A = ‖A‖`. -/
theorem opSpectralRadius_eq_opNorm_of_isStarNormal (A : H →L[ℂ] H) [IsStarNormal A] :
    opSpectralRadius A = ‖A‖ := by
  simp [opSpectralRadius_def, IsStarNormal.spectralRadius_eq_nnNorm]

/-- For a self-adjoint Hilbert-space operator `A`, `opSpectralRadius A = ‖A‖`. -/
theorem opSpectralRadius_eq_opNorm_of_isSelfAdjoint {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    opSpectralRadius A = ‖A‖ :=
  let _ : IsStarNormal A := hA.isStarNormal
  opSpectralRadius_eq_opNorm_of_isStarNormal A

/-- Alias of `opSpectralRadius_eq_opNorm_of_isSelfAdjoint`. -/
alias IsSelfAdjoint.opSpectralRadius_eq_opNorm := opSpectralRadius_eq_opNorm_of_isSelfAdjoint

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private lemma isUnit_algebraMap_sub_comp_imp (A : H₁ →L[ℂ] H₂) (B : H₂ →L[ℂ] H₁)
    {z : ℂ} (hz : z ≠ 0) (hu : IsUnit (algebraMap ℂ (H₂ →L[ℂ] H₂) z - A ∘L B)) :
    IsUnit (algebraMap ℂ (H₁ →L[ℂ] H₁) z - B ∘L A) := by
  rcases hu with ⟨u, hu_eq⟩
  let R : H₂ →L[ℂ] H₂ := ↑u⁻¹
  have hR_right : (z • (1 : H₂ →L[ℂ] H₂) - A ∘L B) ∘L R = 1 := by
    have hmul : (u : H₂ →L[ℂ] H₂) * R = 1 := Units.mul_inv u
    rwa [hu_eq, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.mul_def] at hmul
  have hR_left : R ∘L (z • (1 : H₂ →L[ℂ] H₂) - A ∘L B) = 1 := by
    have hmul : R * (u : H₂ →L[ℂ] H₂) = 1 := Units.inv_mul u
    rwa [hu_eq, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.mul_def] at hmul
  let S : H₁ →L[ℂ] H₁ := z⁻¹ • (1 + B ∘L R ∘L A)
  have hmul1 : (algebraMap ℂ (H₁ →L[ℂ] H₁) z - B ∘L A) * S = 1 := by
    rw [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.mul_def]
    have hmid : (z • (1 : H₁ →L[ℂ] H₁) - B ∘L A) ∘L (1 + B ∘L R ∘L A) = z • 1 := calc
      (z • (1 : H₁ →L[ℂ] H₁) - B ∘L A) ∘L (1 + B ∘L R ∘L A)
          = z • 1 - B ∘L A + B ∘L ((z • (1 : H₂ →L[ℂ] H₂) - A ∘L B) ∘L R) ∘L A := by
            ext x; simp [sub_add_eq_add_sub]
      _ = z • 1 - B ∘L A + B ∘L (1 : H₂ →L[ℂ] H₂) ∘L A := by rw [hR_right]
      _ = z • 1 := by ext x; simp
    rw [ContinuousLinearMap.comp_smul, hmid, smul_smul, inv_mul_cancel₀ hz, one_smul]
  have hmul2 : S * (algebraMap ℂ (H₁ →L[ℂ] H₁) z - B ∘L A) = 1 := by
    rw [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.mul_def]
    have hmid : (1 + B ∘L R ∘L A) ∘L (z • (1 : H₁ →L[ℂ] H₁) - B ∘L A) = z • 1 := calc
      (1 + B ∘L R ∘L A) ∘L (z • (1 : H₁ →L[ℂ] H₁) - B ∘L A)
          = z • 1 - B ∘L A + B ∘L (R ∘L (z • (1 : H₂ →L[ℂ] H₂) - A ∘L B)) ∘L A := by
            ext x
            simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
              one_apply_eq_self, map_sub, map_smul, smul_add]
            abel
      _ = z • 1 - B ∘L A + B ∘L (1 : H₂ →L[ℂ] H₂) ∘L A := by rw [hR_left]
      _ = z • 1 := by ext x; simp
    rw [ContinuousLinearMap.smul_comp, hmid, smul_smul, inv_mul_cancel₀ hz, one_smul]
  exact isUnit_iff_exists.mpr ⟨S, hmul1, hmul2⟩

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Commutativity of the operator spectral radius under composition of bounded operators between
possibly distinct inner product spaces: `opSpectralRadius (A ∘L B) = opSpectralRadius (B ∘L A)`. -/
theorem opSpectralRadius_comp_comm (A : H₁ →L[ℂ] H₂) (B : H₂ →L[ℂ] H₁) :
    opSpectralRadius (A ∘L B) = opSpectralRadius (B ∘L A) := by
  suffices hspec : spectralRadius ℂ (A ∘L B) = spectralRadius ℂ (B ∘L A) by
    rw [opSpectralRadius_def, opSpectralRadius_def, hspec]
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]
  refine le_antisymm (iSup₂_le fun z hz ↦ ?_) (iSup₂_le fun z hz ↦ ?_)
  · by_cases hz0 : z = 0
    · simp [hz0]
    · refine le_iSup₂_of_le z ?_ le_rfl
      rw [spectrum.mem_iff] at hz ⊢
      exact fun hu ↦ hz (isUnit_algebraMap_sub_comp_imp B A hz0 hu)
  · by_cases hz0 : z = 0
    · simp [hz0]
    · refine le_iSup₂_of_le z ?_ le_rfl
      rw [spectrum.mem_iff] at hz ⊢
      exact fun hu ↦ hz (isUnit_algebraMap_sub_comp_imp A B hz0 hu)

omit [CompleteSpace H] in
/-- Similarity invariance of `opSpectralRadius` under conjugation by an invertible bounded
operator. -/
theorem opSpectralRadius_conj_isUnit {A G : H →L[ℂ] H} (hG : IsUnit G) :
    opSpectralRadius ((hG.unit : H →L[ℂ] H) ∘L A ∘L ↑hG.unit⁻¹) = opSpectralRadius A := by
  rw [opSpectralRadius_comp_comm (hG.unit : H →L[ℂ] H) (A ∘L ↑hG.unit⁻¹),
    ContinuousLinearMap.comp_assoc]
  have hinv : (↑hG.unit⁻¹ : H →L[ℂ] H) ∘L (hG.unit : H →L[ℂ] H) = 1 := Units.inv_mul hG.unit
  rw [hinv, ← ContinuousLinearMap.mul_def, mul_one]

/-- Unitary conjugation invariance of `opSpectralRadius`: for `U ∈ unitary (H →L[ℂ] H)`,
`opSpectralRadius (U ∘L A ∘L U.adjoint) = opSpectralRadius A`. -/
theorem opSpectralRadius_conj_unitary (A : H →L[ℂ] H) {U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) :
    opSpectralRadius (U ∘L A ∘L U.adjoint) = opSpectralRadius A := by
  rw [opSpectralRadius_comp_comm U (A ∘L U.adjoint), ContinuousLinearMap.comp_assoc]
  have hU_left : U.adjoint ∘L U = 1 := (Unitary.mem_iff.mp hU).1
  rw [hU_left, ← ContinuousLinearMap.mul_def, mul_one]

/-- Operator-norm power convergence `A ^ k → 0` holds if and only if `opSpectralRadius A < 1`. -/
theorem tendsto_pow_atTop_nhds_zero_iff_opSpectralRadius_lt_one (A : H →L[ℂ] H) :
    Filter.Tendsto (fun k : ℕ ↦ A ^ k) Filter.atTop (nhds 0) ↔ opSpectralRadius A < 1 := by
  constructor
  · intro hconv
    by_cases hnt : Nontrivial H
    · have : Nontrivial (H →L[ℂ] H) := inferInstance
      have hnorm : Filter.Tendsto (fun k : ℕ ↦ ‖A ^ k‖) Filter.atTop (nhds 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp hconv
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hnorm.eventually (gt_mem_nhds zero_lt_one))
      have hpow_lt : ‖A ^ (N + 1)‖ < 1 := hN (N + 1) (Nat.le_add_right N 1)
      obtain ⟨z, hz, hz_eq⟩ := spectrum.exists_nnNorm_eq_spectralRadius A
      have hz_pow : z ^ (N + 1) ∈ spectrum ℂ (A ^ (N + 1)) := spectrum.pow_mem_pow A (N + 1) hz
      have hznorm_pow : ‖z‖ ^ (N + 1) < 1 := calc
        ‖z‖ ^ (N + 1) = ‖z ^ (N + 1)‖ := (norm_pow z (N + 1)).symm
        _ ≤ ‖A ^ (N + 1)‖ := spectrum.norm_le_norm_of_mem hz_pow
        _ < 1 := hpow_lt
      have hznorm_lt : ‖z‖ < 1 := by
        by_contra! hge
        linarith [one_le_pow₀ (n := N + 1) hge]
      rw [opSpectralRadius_lt_one_iff, ← hz_eq]
      exact_mod_cast hznorm_lt
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have : Subsingleton (H →L[ℂ] H) := inferInstance
      rw [opSpectralRadius_lt_one_iff, spectrum.SpectralRadius.of_subsingleton]
      exact zero_lt_one
  · intro hlt
    let r : ℝ := (opSpectralRadius A + 1) / 2
    have hr_def : r = (opSpectralRadius A + 1) / 2 := rfl
    have hrho_nonneg : 0 ≤ opSpectralRadius A := opSpectralRadius_nonneg A
    have hr_pos : 0 < r := by linarith [hr_def]
    have hr_lt_one : r < 1 := by linarith [hr_def]
    have hrho_lt_r : spectralRadius ℂ A < ENNReal.ofReal r := by
      rw [← ofReal_opSpectralRadius A]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by linarith [hr_def])
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A).eventually
        (gt_mem_nhds hrho_lt_r))
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ k : ℕ in Filter.atTop, ‖A ^ k‖ ≤ r ^ k := by
      rw [Filter.eventually_atTop]
      refine ⟨max N 1, fun k hk ↦ ?_⟩
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (le_of_max_le_right hk)
      have hroot_lt : ‖A ^ k‖ ^ (1 / (k : ℝ)) < r :=
        (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp (hN k (le_of_max_le_left hk))
      calc
        ‖A ^ k‖ = (‖A ^ k‖ ^ (1 / (k : ℝ))) ^ (k : ℝ) := by
          rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hk_pos.ne', Real.rpow_one]
        _ ≤ r ^ (k : ℝ) := Real.rpow_le_rpow (by positivity) hroot_lt.le hk_pos.le
        _ = r ^ k := Real.rpow_natCast r k
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt_one)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound

end OpSpectralRadiusComplete

/-! ### 3. Reduced solution for a closed complement (`reducedSolution`) -/

section ReducedSolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `M` is a closed subspace of `H` algebraically complementary to `T.ker`, then `M` and `T.ker`
are topological complements in `H`. -/
theorem isTopCompl_of_isClosed_isCompl {M : Submodule ℂ H} (T : H →L[ℂ] H)
    (hMcl : IsClosed (M : Set H)) (hMc : IsCompl M T.ker) : Submodule.IsTopCompl M T.ker := by
  have : CompleteSpace M := hMcl.completeSpace_coe
  have : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  let Ψ : (M × T.ker) →L[ℂ] H := M.subtypeL.coprod T.ker.subtypeL
  have hΨ_coe : (Ψ : M × T.ker → H) = M.prodEquivOfIsCompl T.ker hMc := by ext p; rfl
  have hbij : Function.Bijective Ψ := hΨ_coe ▸ (M.prodEquivOfIsCompl T.ker hMc).bijective
  let e : (M × T.ker) ≃L[ℂ] H :=
    ContinuousLinearEquiv.ofBijective Ψ
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  rw [Submodule.IsCompl.isTopCompl_iff_isHomeomorph_prodEquivOfIsCompl hMc, ← hΨ_coe]
  exact e.toHomeomorph.isHomeomorph

omit [CompleteSpace H] in
private lemma comp_projectionL_ker {M : Submodule ℂ H} (T : H →L[ℂ] H)
    (htc : Submodule.IsTopCompl M T.ker) : T ∘L M.projectionL T.ker htc = T := by
  ext x
  have hker_mem : T.ker.projectionL M htc.symm x ∈ T.ker :=
    Submodule.projectionL_apply_mem htc.symm x
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hker_mem
  calc
    T (M.projectionL T.ker htc x)
        = T (M.projectionL T.ker htc x) + T (T.ker.projectionL M htc.symm x) := by
          rw [hker_mem, add_zero]
    _ = T (M.projectionL T.ker htc x + T.ker.projectionL M htc.symm x) := (map_add T _ _).symm
    _ = T x := by rw [Submodule.projectionL_add_projectionL_eq_self htc x]

/-- The *reduced solution* `X_M` for a closed complement `M` of `T.ker` to the operator equation
`T ∘L X = S`, constructed by projecting Douglas' canonical factor `S.rightFactorThru T` onto `M`
along `T.ker`. -/
noncomputable def reducedSolution (S T : H →L[ℂ] H) (M : Submodule ℂ H)
    (hMcl : IsClosed (M : Set H)) (hMc : IsCompl M T.ker) : H →L[ℂ] H :=
  M.projectionL T.ker (isTopCompl_of_isClosed_isCompl T hMcl hMc) ∘L S.rightFactorThru T

/-- Definitional formula for `reducedSolution` in terms of `Submodule.projectionL` and
`ContinuousLinearMap.rightFactorThru`. -/
theorem reducedSolution_def (S T : H →L[ℂ] H) (M : Submodule ℂ H)
    (hMcl : IsClosed (M : Set H)) (hMc : IsCompl M T.ker) :
    reducedSolution S T M hMcl hMc =
      M.projectionL T.ker (isTopCompl_of_isClosed_isCompl T hMcl hMc) ∘L S.rightFactorThru T := by
  rfl

/-- The range of `reducedSolution S T M hMcl hMc` is always contained in `M`. -/
theorem range_reducedSolution_le (S T : H →L[ℂ] H) (M : Submodule ℂ H)
    (hMcl : IsClosed (M : Set H)) (hMc : IsCompl M T.ker) :
    (reducedSolution S T M hMcl hMc).range ≤ M := by
  rintro _ ⟨x, rfl⟩
  exact Submodule.projectionL_apply_mem (isTopCompl_of_isClosed_isCompl T hMcl hMc) _

/-- When `S.range ≤ T.range`, the reduced solution satisfies
`T ∘L reducedSolution S T M hMcl hMc = S`. -/
theorem comp_reducedSolution {S T : H →L[ℂ] H} {M : Submodule ℂ H}
    {hMcl : IsClosed (M : Set H)} {hMc : IsCompl M T.ker} (h : S.range ≤ T.range) :
    T ∘L reducedSolution S T M hMcl hMc = S := by
  rw [reducedSolution_def, ← ContinuousLinearMap.comp_assoc,
    comp_projectionL_ker T (isTopCompl_of_isClosed_isCompl T hMcl hMc),
    ContinuousLinearMap.comp_rightFactorThru h]

/-- Uniqueness characterization of `reducedSolution`: when `S.range ≤ T.range`, an operator `X`
equals `reducedSolution S T M hMcl hMc` if and only if `T ∘L X = S` and `X.range ≤ M`. -/
theorem eq_reducedSolution_iff {S T : H →L[ℂ] H} {M : Submodule ℂ H}
    {hMcl : IsClosed (M : Set H)} {hMc : IsCompl M T.ker} (h : S.range ≤ T.range)
    {X : H →L[ℂ] H} :
    X = reducedSolution S T M hMcl hMc ↔ T ∘L X = S ∧ X.range ≤ M := by
  refine ⟨fun hX ↦ hX ▸ ⟨comp_reducedSolution h, range_reducedSolution_le S T M hMcl hMc⟩, ?_⟩
  rintro ⟨hTX, hXM⟩
  ext x
  have hdiff_M : (X - reducedSolution S T M hMcl hMc) x ∈ M :=
    M.sub_mem (hXM (LinearMap.mem_range_self _ x))
      (range_reducedSolution_le S T M hMcl hMc (LinearMap.mem_range_self _ x))
  have hdiff_ker : (X - reducedSolution S T M hMcl hMc) x ∈ T.ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, map_sub]
    have h1 := DFunLike.congr_fun hTX x
    have h2 := DFunLike.congr_fun (comp_reducedSolution (M := M) (hMcl := hMcl) (hMc := hMc) h) x
    simp only [ContinuousLinearMap.comp_apply] at h1 h2
    rw [h1, h2, sub_self]
  have hbot : (X - reducedSolution S T M hMcl hMc) x ∈ M ⊓ T.ker := ⟨hdiff_M, hdiff_ker⟩
  rwa [hMc.inf_eq_bot, Submodule.mem_bot, sub_apply, sub_eq_zero] at hbot

/-- Existence and uniqueness of the reduced solution `X_M` to `T ∘L X = S` with `X.range ≤ M` when
`S.range ≤ T.range`. -/
theorem existsUnique_reducedSolution {S T : H →L[ℂ] H} {M : Submodule ℂ H}
    (hMcl : IsClosed (M : Set H)) (hMc : IsCompl M T.ker) (h : S.range ≤ T.range) :
    ∃! X : H →L[ℂ] H, T ∘L X = S ∧ X.range ≤ M :=
  ⟨reducedSolution S T M hMcl hMc,
    ⟨comp_reducedSolution h, range_reducedSolution_le S T M hMcl hMc⟩,
    fun _ hX ↦ (eq_reducedSolution_iff h).mpr hX⟩

/-- When `S.range ≤ T.range`, the reduced solution has the same kernel as `S`. -/
theorem ker_reducedSolution {S T : H →L[ℂ] H} {M : Submodule ℂ H}
    {hMcl : IsClosed (M : Set H)} {hMc : IsCompl M T.ker} (h : S.range ≤ T.range) :
    (reducedSolution S T M hMcl hMc).ker = S.ker := by
  ext x
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  have hcomp := DFunLike.congr_fun
    (comp_reducedSolution (M := M) (hMcl := hMcl) (hMc := hMc) h) x
  simp only [ContinuousLinearMap.comp_apply] at hcomp
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [hx, map_zero] at hcomp; exact hcomp.symm
  · rw [hx] at hcomp
    have hker : reducedSolution S T M hMcl hMc x ∈ T.ker :=
      LinearMap.mem_ker.mpr hcomp
    have hmem : reducedSolution S T M hMcl hMc x ∈ M ⊓ T.ker :=
      ⟨range_reducedSolution_le S T M hMcl hMc (LinearMap.mem_range_self _ x), hker⟩
    rwa [hMc.inf_eq_bot, Submodule.mem_bot] at hmem

/-- For the orthogonal complement `M = T.kerᗮ`, `reducedSolution` coincides with Douglas' reduced
solution `S.rightFactorThru T`. -/
theorem reducedSolution_orthogonal_ker (S T : H →L[ℂ] H) :
    reducedSolution S T T.kerᗮ T.ker.isClosed_orthogonal T.ker.isCompl_orthogonal.symm =
      S.rightFactorThru T := by
  ext x
  rw [reducedSolution_def, ContinuousLinearMap.comp_apply]
  exact (Submodule.projectionL_eq_self_iff _ _).mpr
    (S.rightFactorThru_apply_mem_orthogonal_ker T x)

/-- The reduced solution for `S = 0` is `0`. -/
@[simp] theorem reducedSolution_zero_left (T : H →L[ℂ] H) (M : Submodule ℂ H)
    (hMcl : IsClosed (M : Set H)) (hMc : IsCompl M T.ker) :
    reducedSolution 0 T M hMcl hMc = 0 := by
  rw [reducedSolution_def, ContinuousLinearMap.rightFactorThru_zero_left,
    ContinuousLinearMap.comp_zero]

end ReducedSolution

/-! ### 4. Operator product classes -/

section ProductClasses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Membership in the class `𝒫 · ℒ^h` of bounded operators factorizable as `P ∘L B` for an
orthogonal projection `P` and a self-adjoint operator `B`. -/
def MemProjMulHermitian (T : H →L[ℂ] H) : Prop :=
  ∃ P B : H →L[ℂ] H, IsStarProjection P ∧ IsSelfAdjoint B ∧ T = P ∘L B

/-- Definitional equality for `MemProjMulHermitian`. -/
theorem memProjMulHermitian_def (T : H →L[ℂ] H) :
    MemProjMulHermitian T =
      (∃ P B : H →L[ℂ] H, IsStarProjection P ∧ IsSelfAdjoint B ∧ T = P ∘L B) := by rfl

@[simp, grind =] theorem memProjMulHermitian_iff (T : H →L[ℂ] H) :
    MemProjMulHermitian T ↔
      ∃ P B : H →L[ℂ] H, IsStarProjection P ∧ IsSelfAdjoint B ∧ T = P ∘L B := by rfl

/-- Membership in the class `𝒫 · ℒ^+` of bounded operators factorizable as `P ∘L A` for an
orthogonal projection `P` and a positive operator `A` (`0 ≤ A`). -/
def MemProjMulPositive (T : H →L[ℂ] H) : Prop :=
  ∃ P A : H →L[ℂ] H, IsStarProjection P ∧ 0 ≤ A ∧ T = P ∘L A

/-- Definitional equality for `MemProjMulPositive`. -/
theorem memProjMulPositive_def (T : H →L[ℂ] H) :
    MemProjMulPositive T =
      (∃ P A : H →L[ℂ] H, IsStarProjection P ∧ 0 ≤ A ∧ T = P ∘L A) := by rfl

@[simp, grind =] theorem memProjMulPositive_iff (T : H →L[ℂ] H) :
    MemProjMulPositive T ↔
      ∃ P A : H →L[ℂ] H, IsStarProjection P ∧ 0 ≤ A ∧ T = P ∘L A := by rfl

/-- Membership in the class `𝒫 · 𝒫` of products `P ∘L Q` of two orthogonal projections. -/
def MemProjMulProj (T : H →L[ℂ] H) : Prop :=
  ∃ P Q : H →L[ℂ] H, IsStarProjection P ∧ IsStarProjection Q ∧ T = P ∘L Q

/-- Definitional equality for `MemProjMulProj`. -/
theorem memProjMulProj_def (T : H →L[ℂ] H) :
    MemProjMulProj T =
      (∃ P Q : H →L[ℂ] H, IsStarProjection P ∧ IsStarProjection Q ∧ T = P ∘L Q) := by rfl

@[simp, grind =] theorem memProjMulProj_iff (T : H →L[ℂ] H) :
    MemProjMulProj T ↔
      ∃ P Q : H →L[ℂ] H, IsStarProjection P ∧ IsStarProjection Q ∧ T = P ∘L Q := by rfl

/-- Every product of two orthogonal projections belongs to `MemProjMulPositive`. -/
theorem MemProjMulProj.memProjMulPositive {T : H →L[ℂ] H} (h : MemProjMulProj T) :
    MemProjMulPositive T := by
  rcases h with ⟨P, Q, hP, hQ, rfl⟩; exact ⟨P, Q, hP, hQ.nonneg, rfl⟩

/-- Every product of an orthogonal projection with a positive operator belongs to
`MemProjMulHermitian`. -/
theorem MemProjMulPositive.memProjMulHermitian {T : H →L[ℂ] H} (h : MemProjMulPositive T) :
    MemProjMulHermitian T := by
  rcases h with ⟨P, A, hP, hA, rfl⟩; exact ⟨P, A, hP, IsSelfAdjoint.of_nonneg hA, rfl⟩

end ProductClasses

/-! ### 5. Proper splittings, iterative process, and convergence -/

section ProperSplittingAlgebraic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A decomposition `T = U - V` of bounded operators on `H` is a *proper splitting* if `U` has the
same range and the same kernel as `T`. -/
def IsProperSplitting (T U V : H →L[ℂ] H) : Prop :=
  T = U - V ∧ U.range = T.range ∧ U.ker = T.ker

/-- Definitional equality for `IsProperSplitting`. -/
theorem isProperSplitting_def (T U V : H →L[ℂ] H) :
    IsProperSplitting T U V = (T = U - V ∧ U.range = T.range ∧ U.ker = T.ker) := by rfl

@[grind =] theorem isProperSplitting_iff (T U V : H →L[ℂ] H) :
    IsProperSplitting T U V ↔ T = U - V ∧ U.range = T.range ∧ U.ker = T.ker := by rfl

/-- From `IsProperSplitting T U V`, `T = U - V`. -/
theorem IsProperSplitting.eq_sub {T U V : H →L[ℂ] H} (h : IsProperSplitting T U V) :
    T = U - V := h.1

/-- From `IsProperSplitting T U V`, `V = U - T`. -/
theorem IsProperSplitting.sub_eq {T U V : H →L[ℂ] H} (h : IsProperSplitting T U V) :
    V = U - T := by rw [h.1]; abel

/-- From `IsProperSplitting T U V`, `U.range = T.range`. -/
theorem IsProperSplitting.range_eq {T U V : H →L[ℂ] H} (h : IsProperSplitting T U V) :
    U.range = T.range := h.2.1

/-- From `IsProperSplitting T U V`, `U.ker = T.ker`. -/
theorem IsProperSplitting.ker_eq {T U V : H →L[ℂ] H} (h : IsProperSplitting T U V) :
    U.ker = T.ker := h.2.2

/-- If `T = U - V` is a proper splitting and `T` has closed range, then `U` has closed range. -/
theorem IsProperSplitting.isClosed_range {T U V : H →L[ℂ] H} (h : IsProperSplitting T U V)
    (hT : IsClosed (T.range : Set H)) : IsClosed (U.range : Set H) :=
  h.range_eq.symm ▸ hT

/-- In any proper splitting `T = U - V`, `V.range ≤ U.range`. -/
theorem IsProperSplitting.range_sub_le {T U V : H →L[ℂ] H} (h : IsProperSplitting T U V) :
    V.range ≤ U.range := by
  rintro _ ⟨x, rfl⟩
  rw [ContinuousLinearMap.coe_coe, h.sub_eq, sub_apply]
  refine U.range.sub_mem (LinearMap.mem_range_self _ x) ?_
  rw [h.range_eq]; exact LinearMap.mem_range_self _ x

/-- In any proper splitting `T = U - V`, `U.ker ≤ V.ker`. -/
theorem IsProperSplitting.ker_le_ker_sub {T U V : H →L[ℂ] H} (h : IsProperSplitting T U V) :
    U.ker ≤ V.ker := by
  intro x hx
  have hxT : x ∈ T.ker := h.ker_eq ▸ hx
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx hxT ⊢
  rw [h.sub_eq, sub_apply, hx, hxT, sub_self]

end ProperSplittingAlgebraic

section ProperSplittingComplete

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- In any proper splitting `T = U - V`, `rangeProj U = rangeProj T`. -/
theorem IsProperSplitting.rangeProj_eq {T U V : H →L[ℂ] H} (h : IsProperSplitting T U V) :
    rangeProj U = rangeProj T :=
  starProjection_congr (congrArg Submodule.topologicalClosure h.range_eq)

/-- In any proper splitting `T = U - V`, `rangeProj U.adjoint = rangeProj T.adjoint`. -/
theorem IsProperSplitting.rangeProj_adjoint_eq {T U V : H →L[ℂ] H} (h : IsProperSplitting T U V) :
    rangeProj U.adjoint = rangeProj T.adjoint := by
  rw [rangeProj_adjoint_eq_starProjection_ker_orthogonal,
    rangeProj_adjoint_eq_starProjection_ker_orthogonal]
  exact starProjection_congr (congrArg Submodule.orthogonal h.ker_eq)

/-- The affine iterative sequence `X_{k+1} = Y_M ∘L X_k + Z_M` associated to a proper splitting
`T = U - V`, right-hand side `W`, closed complement `M` of `T.ker`, and initial operator `X₀`. -/
noncomputable def splittingIter (T U V W : H →L[ℂ] H) (M : Submodule ℂ H)
    (hMcl : IsClosed (M : Set H)) (hMc : IsCompl M T.ker) (hsplit : IsProperSplitting T U V)
    (X₀ : H →L[ℂ] H) : ℕ → H →L[ℂ] H
  | 0 => X₀
  | k + 1 =>
    reducedSolution V U M hMcl (hsplit.ker_eq.symm ▸ hMc) ∘L
      splittingIter T U V W M hMcl hMc hsplit X₀ k +
    reducedSolution W U M hMcl (hsplit.ker_eq.symm ▸ hMc)

@[simp] theorem splittingIter_zero (T U V W : H →L[ℂ] H) (M : Submodule ℂ H)
    (hMcl : IsClosed (M : Set H)) (hMc : IsCompl M T.ker) (hsplit : IsProperSplitting T U V)
    (X₀ : H →L[ℂ] H) :
    splittingIter T U V W M hMcl hMc hsplit X₀ 0 = X₀ := by rfl

@[simp] theorem splittingIter_succ (T U V W : H →L[ℂ] H) (M : Submodule ℂ H)
    (hMcl : IsClosed (M : Set H)) (hMc : IsCompl M T.ker) (hsplit : IsProperSplitting T U V)
    (X₀ : H →L[ℂ] H) (k : ℕ) :
    splittingIter T U V W M hMcl hMc hsplit X₀ (k + 1) =
      reducedSolution V U M hMcl (hsplit.ker_eq.symm ▸ hMc) ∘L
        splittingIter T U V W M hMcl hMc hsplit X₀ k +
      reducedSolution W U M hMcl (hsplit.ker_eq.symm ▸ hMc) := by rfl

/-- Convergence predicate for a proper splitting `T = U - V` of a closed-range operator `T`,
defined by the spectral-radius criterion `opSpectralRadius (U⁺ ∘L V) < 1`. -/
def ProperSplittingConverges (T U V : H →L[ℂ] H) (hT : IsClosed (T.range : Set H))
    (hsplit : IsProperSplitting T U V) : Prop :=
  opSpectralRadius (U.moorePenrose (hsplit.isClosed_range hT) ∘L V) < 1

/-- Definitional equality for `ProperSplittingConverges`. -/
theorem properSplittingConverges_def (T U V : H →L[ℂ] H) (hT : IsClosed (T.range : Set H))
    (hsplit : IsProperSplitting T U V) :
    ProperSplittingConverges T U V hT hsplit =
      (opSpectralRadius (U.moorePenrose (hsplit.isClosed_range hT) ∘L V) < 1) := by rfl

@[simp, grind =] theorem properSplittingConverges_iff (T U V : H →L[ℂ] H)
    (hT : IsClosed (T.range : Set H)) (hsplit : IsProperSplitting T U V) :
    ProperSplittingConverges T U V hT hsplit ↔
      opSpectralRadius (U.moorePenrose (hsplit.isClosed_range hT) ∘L V) < 1 := by rfl

/-! ### 6. Named proper splittings -/

/-! #### Polar proper splitting -/

/-- The remainder term `V = U_T - T` of the polar proper splitting `T = U_T - V`, where
`U_T = T.polarFactor` is the partial isometry in the polar decomposition of `T`. -/
noncomputable def polarSplittingRest (T : H →L[ℂ] H) : H →L[ℂ] H := T.polarFactor - T

/-- Definitional formula for `polarSplittingRest`. -/
theorem polarSplittingRest_def (T : H →L[ℂ] H) :
    polarSplittingRest T = T.polarFactor - T := by rfl

/-- The range of `T.polarFactor` is always closed. -/
theorem isClosed_range_polarFactor (T : H₁ →L[ℂ] H₂) :
    IsClosed (T.polarFactor.range : Set H₂) := by
  rw [T.range_polarFactor]; exact T.range.isClosed_topologicalClosure

/-- The Moore–Penrose pseudoinverse of the partial isometry `T.polarFactor` coincides with its
adjoint `T.polarFactor.adjoint`. -/
theorem moorePenrose_polarFactor (T : H₁ →L[ℂ] H₂)
    (hU : IsClosed (T.polarFactor.range : Set H₂)) :
    T.polarFactor.moorePenrose hU = T.polarFactor.adjoint := by
  symm
  rw [← T.polarFactor.eq_moorePenrose_iff_isMoorePenroseInverse hU T.polarFactor.adjoint]
  have h1 : T.polarFactor ∘L T.polarFactor.adjoint ∘L T.polarFactor = T.polarFactor := by
    ext x
    have hcomp := DFunLike.congr_fun T.polarFactor_comp_adjoint_polarFactor (T.polarFactor x)
    have hmem : T.polarFactor x ∈ T.range.topologicalClosure := by
      rw [← T.range_polarFactor]; exact LinearMap.mem_range_self _ x
    simpa only [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_apply,
      Submodule.starProjection_eq_self_iff.mpr hmem] using hcomp
  have h2 : T.polarFactor.adjoint ∘L T.polarFactor ∘L T.polarFactor.adjoint =
      T.polarFactor.adjoint := by
    simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.comp_assoc] using congrArg ContinuousLinearMap.adjoint h1
  refine ⟨congrArg ContinuousLinearMap.toLinearMap h1,
    congrArg ContinuousLinearMap.toLinearMap h2, ?_, ?_⟩
  · rw [show (T.polarFactor : H₁ →ₗ[ℂ] H₂) ∘ₗ (T.polarFactor.adjoint : H₂ →ₗ[ℂ] H₁) =
        (T.range.topologicalClosure.starProjection : H₂ →ₗ[ℂ] H₂) from
        congrArg ContinuousLinearMap.toLinearMap T.polarFactor_comp_adjoint_polarFactor]
    exact T.range.topologicalClosure.starProjection_isSymmetric
  · rw [show (T.polarFactor.adjoint : H₂ →ₗ[ℂ] H₁) ∘ₗ (T.polarFactor : H₁ →ₗ[ℂ] H₂) =
        (T.kerᗮ.starProjection : H₁ →ₗ[ℂ] H₁) from
        congrArg ContinuousLinearMap.toLinearMap T.adjoint_polarFactor_comp_polarFactor]
    exact T.kerᗮ.starProjection_isSymmetric

/-- For a closed-range operator `T`, `T = T.polarFactor - polarSplittingRest T` is a proper
splitting. -/
theorem isProperSplitting_polar {T : H →L[ℂ] H} (hT : IsClosed (T.range : Set H)) :
    IsProperSplitting T T.polarFactor (polarSplittingRest T) :=
  ⟨by simp [polarSplittingRest_def],
    by rw [T.range_polarFactor, hT.submodule_topologicalClosure_eq],
    T.ker_polarFactor⟩

/-- Convergence of the polar proper splitting `T = T.polarFactor - polarSplittingRest T`. -/
def PolarSplittingConverges (T : H →L[ℂ] H) (hT : IsClosed (T.range : Set H)) : Prop :=
  ProperSplittingConverges T T.polarFactor (polarSplittingRest T) hT (isProperSplitting_polar hT)

/-- Definitional equality for `PolarSplittingConverges`. -/
theorem polarSplittingConverges_def (T : H →L[ℂ] H) (hT : IsClosed (T.range : Set H)) :
    PolarSplittingConverges T hT =
      ProperSplittingConverges T T.polarFactor (polarSplittingRest T) hT
        (isProperSplitting_polar hT) := by rfl

@[simp, grind =] theorem polarSplittingConverges_iff (T : H →L[ℂ] H)
    (hT : IsClosed (T.range : Set H)) :
    PolarSplittingConverges T hT ↔
      opSpectralRadius (T.polarFactor.adjoint ∘L polarSplittingRest T) < 1 := by
  simp [polarSplittingConverges_def, moorePenrose_polarFactor]

/-! #### `Q_T`-proper and group proper splittings for split operators -/

/-- The remainder term `V = Q_T - T` of the `Q_T`-proper splitting of a split operator `T`, where
`Q_T = T.rangeKerProj hT` is the oblique projection onto `T.range` along `T.ker`. -/
noncomputable def qSplittingRest (T : H →L[ℂ] H) (hT : T.IsSplitOperator) : H →L[ℂ] H :=
  T.rangeKerProj hT - T

/-- Definitional formula for `qSplittingRest`. -/
theorem qSplittingRest_def (T : H →L[ℂ] H) (hT : T.IsSplitOperator) :
    qSplittingRest T hT = T.rangeKerProj hT - T := by rfl

/-- The remainder term `V = T♯ - T` of the group proper splitting of a split operator `T`, where
`T♯ = T.groupInverse hT` is the bounded group inverse of `T`. -/
noncomputable def groupSplittingRest (T : H →L[ℂ] H) (hT : T.IsSplitOperator) : H →L[ℂ] H :=
  T.groupInverse hT - T

/-- Definitional formula for `groupSplittingRest`. -/
theorem groupSplittingRest_def (T : H →L[ℂ] H) (hT : T.IsSplitOperator) :
    groupSplittingRest T hT = T.groupInverse hT - T := by rfl

/-- For any split operator `T`, `T = T.rangeKerProj hT - qSplittingRest T hT` is a proper
splitting. -/
theorem isProperSplitting_qSplitting {T : H →L[ℂ] H} (hT : T.IsSplitOperator) :
    IsProperSplitting T (T.rangeKerProj hT) (qSplittingRest T hT) :=
  ⟨by simp [qSplittingRest_def], T.range_rangeKerProj hT, T.ker_rangeKerProj hT⟩

/-- For any split operator `T`, `T = T.groupInverse hT - groupSplittingRest T hT` is a proper
splitting. -/
theorem isProperSplitting_groupSplitting {T : H →L[ℂ] H} (hT : T.IsSplitOperator) :
    IsProperSplitting T (T.groupInverse hT) (groupSplittingRest T hT) :=
  ⟨by simp [groupSplittingRest_def], T.range_groupInverse hT, T.ker_groupInverse hT⟩

/-- Convergence of the `Q_T`-proper splitting of a split operator `T`. -/
def QSplittingConverges (T : H →L[ℂ] H) (hT : T.IsSplitOperator) : Prop :=
  ProperSplittingConverges T (T.rangeKerProj hT) (qSplittingRest T hT) hT.isClosed_range
    (isProperSplitting_qSplitting hT)

/-- Definitional equality for `QSplittingConverges`. -/
theorem qSplittingConverges_def (T : H →L[ℂ] H) (hT : T.IsSplitOperator) :
    QSplittingConverges T hT =
      ProperSplittingConverges T (T.rangeKerProj hT) (qSplittingRest T hT) hT.isClosed_range
        (isProperSplitting_qSplitting hT) := by rfl

@[simp, grind =] theorem qSplittingConverges_iff (T : H →L[ℂ] H) (hT : T.IsSplitOperator) :
    QSplittingConverges T hT ↔
      opSpectralRadius
        ((T.rangeKerProj hT).moorePenrose
          ((isProperSplitting_qSplitting hT).isClosed_range hT.isClosed_range) ∘L
          qSplittingRest T hT) < 1 := by rfl

/-- Convergence of the group proper splitting of a split operator `T`. -/
def GroupSplittingConverges (T : H →L[ℂ] H) (hT : T.IsSplitOperator) : Prop :=
  ProperSplittingConverges T (T.groupInverse hT) (groupSplittingRest T hT) hT.isClosed_range
    (isProperSplitting_groupSplitting hT)

/-- Definitional equality for `GroupSplittingConverges`. -/
theorem groupSplittingConverges_def (T : H →L[ℂ] H) (hT : T.IsSplitOperator) :
    GroupSplittingConverges T hT =
      ProperSplittingConverges T (T.groupInverse hT) (groupSplittingRest T hT) hT.isClosed_range
        (isProperSplitting_groupSplitting hT) := by rfl

@[simp, grind =] theorem groupSplittingConverges_iff (T : H →L[ℂ] H) (hT : T.IsSplitOperator) :
    GroupSplittingConverges T hT ↔
      opSpectralRadius
        ((T.groupInverse hT).moorePenrose
          ((isProperSplitting_groupSplitting hT).isClosed_range hT.isClosed_range) ∘L
          groupSplittingRest T hT) < 1 := by rfl

/-! #### Moore–Penrose and projection proper splittings for Hermitian operators -/

/-- The remainder term `W = T⁺ - T` of the Moore–Penrose proper splitting of a closed-range
operator `T`. -/
noncomputable def mpSplittingRest (T : H →L[ℂ] H) (hT : IsClosed (T.range : Set H)) : H →L[ℂ] H :=
  T.moorePenrose hT - T

/-- Definitional formula for `mpSplittingRest`. -/
theorem mpSplittingRest_def (T : H →L[ℂ] H) (hT : IsClosed (T.range : Set H)) :
    mpSplittingRest T hT = T.moorePenrose hT - T := by rfl

/-- The remainder term `Z = P_T - T` of the projection proper splitting of an operator `T`. -/
noncomputable def projSplittingRest (T : H →L[ℂ] H) : H →L[ℂ] H := rangeProj T - T

/-- Definitional formula for `projSplittingRest`. -/
theorem projSplittingRest_def (T : H →L[ℂ] H) :
    projSplittingRest T = rangeProj T - T := by rfl

/-- For a closed-range self-adjoint operator `T`, `T = T.moorePenrose hT - mpSplittingRest T hT` is
a proper splitting. -/
theorem isProperSplitting_mp {T : H →L[ℂ] H} (hsa : IsSelfAdjoint T)
    (hT : IsClosed (T.range : Set H)) :
    IsProperSplitting T (T.moorePenrose hT) (mpSplittingRest T hT) := by
  have hadj : T.adjoint = T := by rw [← ContinuousLinearMap.star_eq_adjoint, hsa.star_eq]
  refine ⟨by simp [mpSplittingRest_def], ?_, ?_⟩
  · have hker : T.ker = T.rangeᗮ := by simpa only [hadj] using T.orthogonal_range.symm
    rw [T.range_moorePenrose hT, hker, Submodule.orthogonal_orthogonal_eq_closure,
      hT.submodule_topologicalClosure_eq]
  · rw [T.ker_moorePenrose hT, T.orthogonal_range, hadj]

/-- For a closed-range self-adjoint operator `T`, `T = rangeProj T - projSplittingRest T` is a
proper splitting. -/
theorem isProperSplitting_proj {T : H →L[ℂ] H} (hsa : IsSelfAdjoint T)
    (hT : IsClosed (T.range : Set H)) :
    IsProperSplitting T (rangeProj T) (projSplittingRest T) := by
  have hadj : T.adjoint = T := by rw [← ContinuousLinearMap.star_eq_adjoint, hsa.star_eq]
  refine ⟨by simp [projSplittingRest_def], range_rangeProj_of_isClosed_range hT, ?_⟩
  rw [ker_rangeProj_of_isClosed_range hT, T.orthogonal_range, hadj]

/-- Convergence of the Moore–Penrose proper splitting of a closed-range self-adjoint operator `T`.
-/
def MPSplittingConverges (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T)
    (hT : IsClosed (T.range : Set H)) : Prop :=
  ProperSplittingConverges T (T.moorePenrose hT) (mpSplittingRest T hT) hT
    (isProperSplitting_mp hsa hT)

/-- Definitional equality for `MPSplittingConverges`. -/
theorem mpSplittingConverges_def (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T)
    (hT : IsClosed (T.range : Set H)) :
    MPSplittingConverges T hsa hT =
      ProperSplittingConverges T (T.moorePenrose hT) (mpSplittingRest T hT) hT
        (isProperSplitting_mp hsa hT) := by rfl

@[simp, grind =] theorem mpSplittingConverges_iff (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T)
    (hT : IsClosed (T.range : Set H)) :
    MPSplittingConverges T hsa hT ↔ opSpectralRadius (T ∘L mpSplittingRest T hT) < 1 := by
  simp [mpSplittingConverges_def]

/-- Convergence of the projection proper splitting of a closed-range self-adjoint operator `T`. -/
def ProjSplittingConverges (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T)
    (hT : IsClosed (T.range : Set H)) : Prop :=
  ProperSplittingConverges T (rangeProj T) (projSplittingRest T) hT
    (isProperSplitting_proj hsa hT)

/-- Definitional equality for `ProjSplittingConverges`. -/
theorem projSplittingConverges_def (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T)
    (hT : IsClosed (T.range : Set H)) :
    ProjSplittingConverges T hsa hT =
      ProperSplittingConverges T (rangeProj T) (projSplittingRest T) hT
        (isProperSplitting_proj hsa hT) := by rfl

@[simp, grind =] theorem projSplittingConverges_iff (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T)
    (hT : IsClosed (T.range : Set H)) :
    ProjSplittingConverges T hsa hT ↔
      opSpectralRadius (rangeProj T ∘L projSplittingRest T) < 1 := by
  simp [projSplittingConverges_def]

end ProperSplittingComplete

end Papers.arxiv_2403_10247
