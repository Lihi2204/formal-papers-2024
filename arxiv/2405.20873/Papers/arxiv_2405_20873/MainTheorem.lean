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

public import Papers.arxiv_2405_20873.MubConstruction

/-!
# Main Theorem: Complete Systems of Four Mutually Unbiased Bases in `ℂ³` and `ℂℙ²`

Formalization of **Theorem 1.1 (`\label{t11}`)** of Mikhail G. Katz, *"Mutually unbiased bases via
complex projective trigonometry"* (`arXiv:2405.20873`, `2024-05-31`):

1. **Synthetic projective form on `UnitCurvatureCP 2`** (`theorem1_1_projective_complete_mub`):
   every projective orthonormal basis `{A, A', A''}` in `ℂℙ²` (`IsProjectiveBasis`) extends via
   Katz's synthetic cut-locus / equator / spherical-tetrahedron / real-projective-plane
   construction to a system of `4` pairwise unbiased projective bases (`IsProjectiveMUBPair`),
   exhibiting the equidistant equator `S¹ ⊆ cutLocus A`, equilateral triangle `E, E', E''`,
   regular inscribed spherical tetrahedron `{A, B, C, D}` on `ℓ = AE`, and totally geodesic real
   projective planes `ℝℙ²_B, ℝℙ²_C, ℝℙ²_D`.
2. **Orthonormal-basis MUB system on `EuclideanSpace ℂ (Fin 3)`** (`mubOrthonormalSystem`,
   `isCompleteMUB_mubOrthonormalSystem`, `exists_completeMUB_extending_euclideanSpace`):
   lifting `mubSystemVec` directly to
   `Fin 4 → OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3))`
   yields `OrthonormalBasis.IsCompleteMUB` (`4 = 3 + 1`), extending any prescribed orthonormal
   basis `b₀` of `ℂ³`.
3. **Coordinate-free `3`-dimensional complex Hilbert spaces**
   (`exists_completeMUB_extending_of_finrank_eq_three`, `exists_completeMUB_of_finrank_eq_three`):
   for any complex inner product space `E` with `Module.finrank ℂ E = 3`, every orthonormal basis
   extends to a complete system of `4` mutually unbiased bases (`OrthonormalBasis.IsCompleteMUB`),
   attaining the `d + 1 = 4` upper bound (`card_le_finrank_add_one`).
4. **Concrete non-vacuity witnesses** (`standardFrameMUBSystem`,
   `isCompleteMUB_standardFrameMUBSystem`): zero-hypothesis instantiation on the standard frame of
   `EuclideanSpace ℂ (Fin 3)`.

## Source correspondence

From `main.tex`:
* Theorem 1.1 (`\label{t11}`, lines 180–185) and Section 4 conclusion (lines 357–362):
  `theorem1_1_projective_complete_mub`, `mubOrthonormalSystem`,
  `isCompleteMUB_mubOrthonormalSystem`, `exists_completeMUB_extending_euclideanSpace`,
  `exists_completeMUB_extending_of_finrank_eq_three`, `exists_completeMUB_of_finrank_eq_three`.
-/

public section

namespace Papers.arxiv_2405_20873

noncomputable section

open Bundle ComplexProjective CovariantDerivative InnerProductGeometry Metric Module
open Projectivization Set TauCeti TauCeti.Manifold
open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization
open scoped Manifold Matrix MatrixGroups Real RealInnerProductSpace TauCeti.ComplexManifold

private abbrev instFinDimRealFinComplexMain (d : ℕ) : FiniteDimensional ℝ (Fin d → ℂ) :=
  FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)

attribute [local instance] instFinDimRealFinComplexMain

/-! ### 1. Polar Decomposition of Any Orthonormal Basis `b₀` into `(u₀, v₁, v₂)` -/

/-- First equator-frame vector `v₁ = (1 / √2) • (b₀ 1 + b₀ 2)` extracted from an orthonormal
basis `b₀` of `ℂ³` so that `equatorPolePlus v₁ v₂ = b₀ 1` and `equatorPoleMinus v₁ v₂ = b₀ 2`. -/
def basisEquatorFirst (b₀ : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3))) :
    EuclideanSpace ℂ (Fin 3) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (b₀ 1 + b₀ 2)

/-- Second equator-frame vector `v₂ = (-i / √2) • (b₀ 1 - b₀ 2)` extracted from `b₀`. -/
def basisEquatorSecond (b₀ : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3))) :
    EuclideanSpace ℂ (Fin 3) :=
  (-Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) • (b₀ 1 - b₀ 2)

theorem basisEquator_orthonormal_and_poles
    (b₀ : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3))) :
    ‖b₀ 0‖ = 1 ∧
      ‖basisEquatorFirst b₀‖ = 1 ∧
      ‖basisEquatorSecond b₀‖ = 1 ∧
      ⟪b₀ 0, basisEquatorFirst b₀⟫_ℂ = 0 ∧
      ⟪b₀ 0, basisEquatorSecond b₀⟫_ℂ = 0 ∧
      ⟪basisEquatorFirst b₀, basisEquatorSecond b₀⟫_ℂ = 0 ∧
      equatorPolePlus (basisEquatorFirst b₀) (basisEquatorSecond b₀) = b₀ 1 ∧
      equatorPoleMinus (basisEquatorFirst b₀) (basisEquatorSecond b₀) = b₀ 2 := by
  have hn0 : ‖b₀ 0‖ = 1 := b₀.orthonormal.1 0
  have hn1 : ‖b₀ 1‖ = 1 := b₀.orthonormal.1 1
  have hn2 : ‖b₀ 2‖ = 1 := b₀.orthonormal.1 2
  have h01 : ⟪b₀ 0, b₀ 1⟫_ℂ = 0 := b₀.orthonormal.2 (by decide)
  have h02 : ⟪b₀ 0, b₀ 2⟫_ℂ = 0 := b₀.orthonormal.2 (by decide)
  have h12 : ⟪b₀ 1, b₀ 2⟫_ℂ = 0 := b₀.orthonormal.2 (by decide)
  have h21 : ⟪b₀ 2, b₀ 1⟫_ℂ = 0 := b₀.orthonormal.2 (by decide)
  have hrt : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hnv1 : ‖basisEquatorFirst b₀‖ = 1 := by
    have hi : ⟪basisEquatorFirst b₀, basisEquatorFirst b₀⟫_ℂ = 1 := by
      rw [basisEquatorFirst, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        inner_add_left, inner_add_right, inner_add_right, h12, h21,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hn1, hn2,
        RCLike.ofReal_one, one_pow]
      simp only [add_zero, zero_add, one_add_one_eq_two, ← mul_assoc, hrt]
      norm_num
    rw [inner_self_eq_norm_sq_to_K] at hi
    have hre : ‖basisEquatorFirst b₀‖ ^ 2 = 1 ^ 2 := by
      simpa [← Complex.ofReal_pow] using congrArg Complex.re hi
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hre
  have hnv2 : ‖basisEquatorSecond b₀‖ = 1 := by
    have hi : ⟪basisEquatorSecond b₀, basisEquatorSecond b₀⟫_ℂ = 1 := by
      rw [basisEquatorSecond, inner_smul_left, inner_smul_right, map_mul, map_neg,
        Complex.conj_I, Complex.conj_ofReal, neg_neg,
        inner_sub_left, inner_sub_right, inner_sub_right, h12, h21,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hn1, hn2,
        RCLike.ofReal_one, one_pow]
      simp only [sub_zero, zero_sub, sub_neg_eq_add, one_add_one_eq_two]
      calc (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
            ((-Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * 2)
          = -(Complex.I * Complex.I) *
              (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * 2 := by ring
        _ = 1 := by rw [Complex.I_mul_I, hrt]; norm_num
    rw [inner_self_eq_norm_sq_to_K] at hi
    have hre : ‖basisEquatorSecond b₀‖ ^ 2 = 1 ^ 2 := by
      simpa [← Complex.ofReal_pow] using congrArg Complex.re hi
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hre
  have ho01 : ⟪b₀ 0, basisEquatorFirst b₀⟫_ℂ = 0 := by
    rw [basisEquatorFirst, inner_smul_right, inner_add_right, h01, h02, add_zero, mul_zero]
  have ho02 : ⟪b₀ 0, basisEquatorSecond b₀⟫_ℂ = 0 := by
    rw [basisEquatorSecond, inner_smul_right, inner_sub_right, h01, h02, sub_zero, mul_zero]
  have ho12 : ⟪basisEquatorFirst b₀, basisEquatorSecond b₀⟫_ℂ = 0 := by
    rw [basisEquatorFirst, basisEquatorSecond, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, inner_add_left, inner_sub_right, inner_sub_right, h12, h21,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hn1, hn2,
      RCLike.ofReal_one, one_pow]
    simp
  have hp_plus : equatorPolePlus (basisEquatorFirst b₀) (basisEquatorSecond b₀) = b₀ 1 := by
    rw [equatorPolePlus_def, basisEquatorFirst, basisEquatorSecond]
    ext j
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    calc ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (((1 / Real.sqrt 2 : ℝ) : ℂ) * (b₀ 1 j + b₀ 2 j) +
            Complex.I * ((-Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * (b₀ 1 j - b₀ 2 j)))
        = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
            ((b₀ 1 j + b₀ 2 j) - (Complex.I * Complex.I) * (b₀ 1 j - b₀ 2 j)) := by ring
      _ = b₀ 1 j := by rw [hrt, Complex.I_mul_I]; ring
  have hp_minus : equatorPoleMinus (basisEquatorFirst b₀) (basisEquatorSecond b₀) = b₀ 2 := by
    rw [equatorPoleMinus_def, basisEquatorFirst, basisEquatorSecond]
    ext j
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    calc ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (((1 / Real.sqrt 2 : ℝ) : ℂ) * (b₀ 1 j + b₀ 2 j) -
            Complex.I * ((-Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * (b₀ 1 j - b₀ 2 j)))
        = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
            ((b₀ 1 j + b₀ 2 j) + (Complex.I * Complex.I) * (b₀ 1 j - b₀ 2 j)) := by ring
      _ = b₀ 2 j := by rw [hrt, Complex.I_mul_I]; ring
  exact ⟨hn0, hnv1, hnv2, ho01, ho02, ho12, hp_plus, hp_minus⟩

/-! ### 2. Lifting `mubSystemVec` to `OrthonormalBasis.IsCompleteMUB` on `ℂ³` -/

/-- Orthonormality of each vector triple `mubSystemVec u₀ v₁ v₂ a` in `ℂ³`, deduced directly from
`mubProjectiveSystem_complete` (`dist = π ↔ ⟪·, ·⟫ = 0`). -/
theorem orthonormal_mubSystemVec {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3)}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (h12 : ⟪v₁, v₂⟫_ℂ = 0) (a : Fin 4) :
    Orthonormal ℂ (mubSystemVec u₀ v₁ v₂ a) := by
  refine ⟨fun k ↦ norm_mubSystemVec hu₀ hv₁ hv₂ h01 h02 h12 a k, fun j k hjk ↦ ?_⟩
  have hproj :=
    (isProjectiveBasis_def _).mp ((mubProjectiveSystem_complete hu₀ hv₁ hv₂ h01 h02 h12).1 a) hjk
  dsimp only at hproj
  rw [mubProjectiveSystem_apply, mubProjectiveSystem_apply] at hproj
  exact (dist_unitCP_eq_pi_iff
    (norm_mubSystemVec hu₀ hv₁ hv₂ h01 h02 h12 a j)
    (norm_mubSystemVec hu₀ hv₁ hv₂ h01 h02 h12 a k)).mp hproj

/-- Katz's synthetic family of `4` orthonormal bases on `EuclideanSpace ℂ (Fin 3)` associated to
any orthonormal triple `(u₀, v₁, v₂)`. -/
def mubOrthonormalSystem {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3)}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (h12 : ⟪v₁, v₂⟫_ℂ = 0) :
    Fin 4 → OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) :=
  fun a ↦
    (basisOfOrthonormalOfCardEqFinrank
      (orthonormal_mubSystemVec hu₀ hv₁ hv₂ h01 h02 h12 a)
      (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])).toOrthonormalBasis
      (by simpa using orthonormal_mubSystemVec hu₀ hv₁ hv₂ h01 h02 h12 a)

@[simp]
theorem mubOrthonormalSystem_apply {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3)}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (h12 : ⟪v₁, v₂⟫_ℂ = 0)
    (a : Fin 4) (k : Fin 3) :
    mubOrthonormalSystem hu₀ hv₁ hv₂ h01 h02 h12 a k = mubSystemVec u₀ v₁ v₂ a k := by
  simp [mubOrthonormalSystem]

@[simp]
theorem basisProjPoints_mubOrthonormalSystem {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3)}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (h12 : ⟪v₁, v₂⟫_ℂ = 0) (a : Fin 4) :
    basisProjPoints (mubOrthonormalSystem hu₀ hv₁ hv₂ h01 h02 h12 a) =
      mubProjectiveSystem hu₀ hv₁ hv₂ h01 h02 h12 a := by
  funext k
  rw [basisProjPoints_apply, mubProjectiveSystem_apply]
  congr 1
  exact mubOrthonormalSystem_apply hu₀ hv₁ hv₂ h01 h02 h12 a k

/-- **Theorem 1.1 (`\label{t11}`, Euclidean vector-space form)**: for any orthonormal triple
`(u₀, v₁, v₂)` in `ℂ³`, `mubOrthonormalSystem` is a complete family of `4` mutually unbiased
orthonormal bases (`OrthonormalBasis.IsCompleteMUB`). -/
theorem isCompleteMUB_mubOrthonormalSystem {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3)}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (h12 : ⟪v₁, v₂⟫_ℂ = 0) :
    OrthonormalBasis.IsCompleteMUB (mubOrthonormalSystem hu₀ hv₁ hv₂ h01 h02 h12) := by
  refine ⟨fun a b hab ↦ ?_, ?_⟩
  · dsimp only
    rw [← isProjectiveMUBPair_basisProjPoints_iff,
      basisProjPoints_mubOrthonormalSystem, basisProjPoints_mubOrthonormalSystem]
    exact (mubProjectiveSystem_complete hu₀ hv₁ hv₂ h01 h02 h12).2 hab
  · rw [Fintype.card_fin, finrank_euclideanSpace_fin]

/-! ### 3. Main Theorem 1.1 (`\label{t11}`) in Projective and General Hilbert Space Forms -/

/-- **Theorem 1.1 (`\label{t11}`, synthetic complex projective geometry form)**:
Every projective orthonormal basis `p₀ = {A, A', A''}` in `UnitCurvatureCP 2` extends via Katz's
synthetic construction to a complete system `P : Fin 4 → Fin 3 → UnitCurvatureCP 2` of `4`
pairwise mutually unbiased projective bases (`P 0 = p₀`) together with an orthonormal frame
`(u₀, v₁, v₂)` realizing:
* `A = [u₀]`, `A' = [equatorPolePlus v₁ v₂]`, `A'' = [equatorPoleMinus v₁ v₂]`,
* the equidistant equator `S¹ = equatorSet hv₁ hv₂ h12 ⊆ cutLocus A` and equilateral triangle
  `E, E', E''` at pairwise distance `2 π / 3`,
* the regular inscribed spherical tetrahedron `{A, B, C, D}` on `ℓ = cpLineSpan u₀ v₁`
  (`ℓ ∩ cutLocus A = {E}`),
* and three totally geodesic real projective planes `ℝℙ²_i` (`i : Fin 3`) each containing `S¹` and
  the `i`-th unbiased basis `{B, B', B''}`, `{C, C', C''}`, `{D, D', D''}`. -/
theorem theorem1_1_projective_complete_mub
    {p₀ : Fin 3 → UnitCurvatureCP 2} (hp₀ : IsProjectiveBasis p₀) :
    ∃ (u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3))
      (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
      (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (h12 : ⟪v₁, v₂⟫_ℂ = 0),
      let P := mubProjectiveSystem hu₀ hv₁ hv₂ h01 h02 h12
      P 0 = p₀ ∧
      (∀ a : Fin 4, IsProjectiveBasis (P a)) ∧
      (Pairwise fun a b ↦ IsProjectiveMUBPair (P a) (P b)) ∧
      cpLineSpan u₀ v₁ ∩ cutLocus (P 0 0) = {equatorTrianglePoint hv₁ hv₂ h12 0} ∧
      (Pairwise fun j k ↦
        dist (equatorTrianglePoint hv₁ hv₂ h12 j) (equatorTrianglePoint hv₁ hv₂ h12 k) =
          2 * Real.pi / 3) ∧
      (∀ a : Fin 4, P a 0 ∈ cpLineSpan u₀ v₁) ∧
      IsRegularSphericalTetrahedron (fun a : Fin 4 ↦ P a 0) ∧
      (∀ i : Fin 3, ∃ Ui : Matrix.unitaryGroup (Fin 3) ℂ,
        equatorSet hv₁ hv₂ h12 ⊆ rp2Subspace Ui ∧
        ∀ k : Fin 3, P i.succ k ∈ rp2Subspace Ui) := by
  obtain ⟨b₀, hb₀⟩ := exists_orthonormalBasis_basisProjPoints_eq hp₀
  obtain ⟨hu₀, hv₁, hv₂, h01, h02, h12, hp_plus, hp_minus⟩ :=
    basisEquator_orthonormal_and_poles b₀
  refine ⟨b₀ 0, basisEquatorFirst b₀, basisEquatorSecond b₀, hu₀, hv₁, hv₂, h01, h02, h12, ?_⟩
  intro P
  have hP0 : P 0 = p₀ := by
    rw [← hb₀]
    funext k
    dsimp only [P]
    rw [basisProjPoints_apply, mubProjectiveSystem_apply]
    congr 1
    rw [mubSystemVec_def]
    fin_cases k
    · rfl
    · exact hp_plus
    · exact hp_minus
  have hP00 : P 0 0 = unitCPMk (b₀ 0) (ne_zero_of_norm_one hu₀) := by
    dsimp only [P]
    rw [mubProjectiveSystem_apply]
    congr 1
    rw [mubSystemVec_def]
    rfl
  have hE0 : equatorTrianglePoint hv₁ hv₂ h12 0 =
      unitCPMk (basisEquatorFirst b₀) (ne_zero_of_norm_one hv₁) := by
    rw [equatorTrianglePoint_def]
    dsimp only [Matrix.cons_val_zero]
    rw [equatorCircle_apply, unitCPGeodesic_zero]
  obtain ⟨hbas, hmub⟩ := mubProjectiveSystem_complete hu₀ hv₁ hv₂ h01 h02 h12
  obtain ⟨_, hline, htet⟩ := mubProjectiveSystem_tetrahedron_on_line hu₀ hv₁ hv₂ h01 h02 h12
  refine ⟨hP0, hbas, hmub, ?_, dist_equatorTrianglePoint hv₁ hv₂ h12, hline, htet, fun i ↦ ?_⟩
  · rw [hP00, hE0]
    exact cpLineSpan_inter_cutLocus_eq_singleton hu₀ hv₁ h01
  · have hmem := mubBasis_and_geodesics_mem_rp2Subspace hu₀ hv₁ hv₂ h01 h02 h12 i
    dsimp only at hmem
    exact ⟨_, hmem.1, hmem.2.2⟩

/-- Every orthonormal basis `b₀` of `EuclideanSpace ℂ (Fin 3)` extends to a complete system of `4`
mutually unbiased orthonormal bases (`B 0 = b₀`). -/
theorem exists_completeMUB_extending_euclideanSpace
    (b₀ : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3))) :
    ∃ B : Fin 4 → OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)),
      B 0 = b₀ ∧ OrthonormalBasis.IsCompleteMUB B := by
  obtain ⟨hu₀, hv₁, hv₂, h01, h02, h12, hp_plus, hp_minus⟩ :=
    basisEquator_orthonormal_and_poles b₀
  refine ⟨mubOrthonormalSystem hu₀ hv₁ hv₂ h01 h02 h12, ?_,
    isCompleteMUB_mubOrthonormalSystem hu₀ hv₁ hv₂ h01 h02 h12⟩
  refine DFunLike.ext _ _ fun k ↦ ?_
  rw [mubOrthonormalSystem_apply, mubSystemVec_def]
  fin_cases k
  · rfl
  · exact hp_plus
  · exact hp_minus

/-- **Theorem 1.1 (`\label{t11}`, general 3-dimensional complex Hilbert space extension form)**:
for any complex inner product space `E` of dimension `Module.finrank ℂ E = 3` and any prescribed
orthonormal basis `b₀` of `E`, there exists a complete system
`B : Fin 4 → OrthonormalBasis (Fin 3) ℂ E` of `4` mutually unbiased orthonormal bases with
`B 0 = b₀`. -/
theorem exists_completeMUB_extending_of_finrank_eq_three
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b₀ : OrthonormalBasis (Fin 3) ℂ E) :
    ∃ B : Fin 4 → OrthonormalBasis (Fin 3) ℂ E,
      B 0 = b₀ ∧ OrthonormalBasis.IsCompleteMUB B := by
  let U : E ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3) := b₀.repr
  let stdB : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) :=
    EuclideanSpace.basisFun (Fin 3) ℂ
  obtain ⟨B_euc, hB0, hcomp⟩ := exists_completeMUB_extending_euclideanSpace stdB
  refine ⟨fun a ↦ (B_euc a).map U.symm, ?_, hcomp.map U.symm⟩
  refine DFunLike.ext _ _ fun k ↦ ?_
  simp [hB0, stdB, U]

/-- **Theorem 1.1 (`\label{t11}`, coordinate-free existence in dimension `3`)**: every complex
inner product space `E` of dimension `Module.finrank ℂ E = 3` admits a complete system of `4`
mutually unbiased orthonormal bases (`OrthonormalBasis.IsCompleteMUB`), achieving the maximum
possible cardinality `Module.finrank ℂ E + 1 = 4`. -/
theorem exists_completeMUB_of_finrank_eq_three
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (hdim : Module.finrank ℂ E = 3) :
    ∃ B : Fin 4 → OrthonormalBasis (Fin 3) ℂ E,
      OrthonormalBasis.IsCompleteMUB B ∧
      (∀ {α : Type*} [Fintype α] (B' : α → OrthonormalBasis (Fin 3) ℂ E),
        OrthonormalBasis.IsMutuallyUnbiasedFamily B' → Fintype.card α ≤ 4) := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  let b₀ : OrthonormalBasis (Fin 3) ℂ E := (stdOrthonormalBasis ℂ E).reindex
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_fin, hdim]))
  obtain ⟨B, _, hcomp⟩ := exists_completeMUB_extending_of_finrank_eq_three b₀
  refine ⟨B, hcomp, fun {α} _ B' hB' ↦ ?_⟩
  have hle := hB'.card_le_finrank_add_one (by omega)
  omega

/-! ### 4. Concrete Non-Vacuity Witness on the Standard Frame of `ℂ³` -/

/-- Concrete complete MUB system on `EuclideanSpace ℂ (Fin 3)` built from the standard coordinate
frame `e₀, e₁, e₂`. -/
def standardFrameMUBSystem : Fin 4 → OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) :=
  mubOrthonormalSystem
    (u₀ := EuclideanSpace.single 0 1)
    (v₁ := EuclideanSpace.single 1 1)
    (v₂ := EuclideanSpace.single 2 1)
    (by simp) (by simp) (by simp)
    (by rw [EuclideanSpace.inner_single_left]; simp)
    (by rw [EuclideanSpace.inner_single_left]; simp)
    (by rw [EuclideanSpace.inner_single_left]; simp)

/-- Zero-hypothesis witness verifying that `standardFrameMUBSystem` is a complete system of `4`
mutually unbiased bases on `EuclideanSpace ℂ (Fin 3)` and its `0`-th projective points form a
regular inscribed spherical tetrahedron in `UnitCurvatureCP 2`. -/
theorem isCompleteMUB_standardFrameMUBSystem :
    OrthonormalBasis.IsCompleteMUB standardFrameMUBSystem ∧
      IsRegularSphericalTetrahedron
        (fun a : Fin 4 ↦ basisProjPoints (standardFrameMUBSystem a) 0) := by
  refine ⟨isCompleteMUB_mubOrthonormalSystem _ _ _ _ _ _, ?_⟩
  have heq : (fun a : Fin 4 ↦ basisProjPoints (standardFrameMUBSystem a) 0) =
      fun a : Fin 4 ↦ mubProjectiveSystem
        (u₀ := EuclideanSpace.single 0 1)
        (v₁ := EuclideanSpace.single 1 1)
        (v₂ := EuclideanSpace.single 2 1)
        (by simp) (by simp) (by simp)
        (by rw [EuclideanSpace.inner_single_left]; simp)
        (by rw [EuclideanSpace.inner_single_left]; simp)
        (by rw [EuclideanSpace.inner_single_left]; simp) a 0 := by
    funext a
    rw [standardFrameMUBSystem, basisProjPoints_mubOrthonormalSystem]
  rw [heq]
  exact (mubProjectiveSystem_tetrahedron_on_line _ _ _ _ _ _).2.2

end

end Papers.arxiv_2405_20873
