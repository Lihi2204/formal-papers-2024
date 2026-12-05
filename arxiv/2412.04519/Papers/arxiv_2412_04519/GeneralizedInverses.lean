module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. C. Hsu, P. R. Raickwade, K. C.
   Sivakumar, "Generalized Inverse Preservers of Hadamard Circulant Majorization",
   arXiv:2412.04519 (v1), https://arxiv.org/abs/2412.04519v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_04519/README.md.
-/

public import PaperLib.LinearAlgebra.Endomorphism.AscentDescent
public import PaperLib.RingTheory.GeneralizedInverse.Drazin
public import Papers.arxiv_2412_04519.CirculantPreservers
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

/-!
# Generalized Inverse Preservers of Hadamard Circulant Majorization

Formalization of the generalized-inverse characterizations and preserver theorems from
C. C. Hsu, P. R. Raickwade, and K. C. Sivakumar, *Generalized Inverse Preservers of Hadamard
Circulant Majorization* (`arXiv:2412.04519v1`):

* Frobenius adjoint `frobeniusAdjoint` ($T^*$) and Moore–Penrose inverse `frobeniusMoorePenrose`
  ($T^\dagger$) on $M_n(\mathbb{R})$, defined via the isometric identification `frobeniusEquiv`
  with `EuclideanSpace ℝ (Fin n × Fin n)` and `LinearMap.moorePenroseInverse`.
* Orthogonal characterization of the Moore–Penrose inverse $T^\dagger$ on $M_n(\mathbb{R})$:
  `isFrobeniusMoorePenroseInverse_iff_forall_ker_orthogonal_and_range_orthogonal` and
  `eq_frobeniusMoorePenrose_iff`.
* Rank-stabilization characterization of the Drazin index $\mathrm{Ind}\,T$ and subspace
  characterization of the Drazin inverse $T^D$ on $M_n(\mathbb{R})$:
  `drazinIndex_eq_natFind_finrank_range`,
  `isDrazinInverseOf_drazinIndex_iff_forall_ker_and_range`, and `eq_drazinInverse_iff`.
* Preservation of Hadamard circulant majorization by linear bijections (`T⁻¹`):
  `PreservesHadamardCirculantMajorization.symm_of_bijective`.
* Preservation of Hadamard circulant majorization by the Frobenius adjoint (`T^*`):
  `PreservesHadamardCirculantMajorization.frobeniusAdjoint`.
* Preservation of Hadamard circulant majorization by the Drazin inverse (`T^D`):
  `PreservesHadamardCirculantMajorization.drazinInverse`.
* Preservation of Hadamard circulant majorization by the group inverse (`T^#`):
  `PreservesHadamardCirculantMajorization.groupInverse`.
* Preservation of Hadamard circulant majorization by the Moore–Penrose inverse (`T^\dagger`),
  together with the self-adjoint factorization proof via $T^\dagger = T^*(T T^*)^\dagger$:
  `PreservesHadamardCirculantMajorization.frobeniusMoorePenrose` and
  `PreservesHadamardCirculantMajorization.frobeniusMoorePenrose_via_adjoint`.

## Main declarations

* `frobeniusAdjoint`, `IsFrobeniusMoorePenroseInverse`, `frobeniusMoorePenrose`.
* `eq_frobeniusMoorePenrose_iff`.
* `drazinIndex_eq_natFind_finrank_range`, `eq_drazinInverse_iff`.
* `PreservesHadamardCirculantMajorization.symm_of_bijective`.
* `PreservesHadamardCirculantMajorization.frobeniusAdjoint`.
* `PreservesHadamardCirculantMajorization.drazinInverse`.
* `PreservesHadamardCirculantMajorization.groupInverse`.
* `PreservesHadamardCirculantMajorization.frobeniusMoorePenrose`.
* `PreservesHadamardCirculantMajorization.frobeniusMoorePenrose_via_adjoint`.

## Source correspondence

* `main.tex` (`arXiv:2412.04519v1`):
  - Proposition 1.6:
    `isFrobeniusMoorePenroseInverse_iff_forall_ker_orthogonal_and_range_orthogonal`,
    `eq_frobeniusMoorePenrose_iff`.
  - Definition 1.7: `drazinIndex_eq_natFind_finrank_range`.
  - Proposition 1.8:
    `isDrazinInverseOf_drazinIndex_iff_forall_ker_and_range`, `eq_drazinInverse_iff`.
  - Theorem 1.9: `PreservesHadamardCirculantMajorization.symm_of_bijective`.
  - Theorem 2.5: `PreservesHadamardCirculantMajorization.frobeniusAdjoint`.
  - Theorem 2.6: `PreservesHadamardCirculantMajorization.drazinInverse`.
  - Corollary 2.7: `PreservesHadamardCirculantMajorization.groupInverse`.
  - Theorem 2.9:
    `PreservesHadamardCirculantMajorization.frobeniusMoorePenrose`.
  - Remark 2.10: `isSelfAdjoint_isGroupInvertible`,
    `isSelfAdjoint_drazinInverse_eq_frobeniusMoorePenrose`,
    `frobeniusMoorePenrose_eq_adjoint_comp_mul_adjoint`,
    `PreservesHadamardCirculantMajorization.frobeniusMoorePenrose_via_adjoint`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_04519

open Matrix
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Frobenius adjoint and Moore–Penrose inverse on $M_n(\mathbb{R})$ -/

section FrobeniusOperators

/-- Conjugation of a linear operator on $M_n(\mathbb{R})$ to $\mathbb{R}^{n \times n}$ via the
Frobenius coordinate isometry `frobeniusEquiv n`. -/
noncomputable def conjEuclidean {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n × Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
  (frobeniusEquiv n : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin n)) ∘ₗ
    T ∘ₗ ((frobeniusEquiv n).symm :
      EuclideanSpace ℝ (Fin n × Fin n) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)

/-- Inverse conjugation of a linear operator on $\mathbb{R}^{n \times n}$ back to
$M_n(\mathbb{R})$ via `frobeniusEquiv n`. -/
noncomputable def unconjEuclidean {n : ℕ}
    (S : EuclideanSpace ℝ (Fin n × Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin n)) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  ((frobeniusEquiv n).symm :
      EuclideanSpace ℝ (Fin n × Fin n) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) ∘ₗ
    S ∘ₗ (frobeniusEquiv n : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin n))

private lemma conjEuclidean_apply {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n × Fin n)) :
    conjEuclidean T v = frobeniusEquiv n (T ((frobeniusEquiv n).symm v)) := rfl

private lemma unconjEuclidean_apply {n : ℕ}
    (S : EuclideanSpace ℝ (Fin n × Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ) :
    unconjEuclidean S X = (frobeniusEquiv n).symm (S (frobeniusEquiv n X)) := rfl

private lemma conjEuclidean_unconjEuclidean {n : ℕ}
    (S : EuclideanSpace ℝ (Fin n × Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin n)) :
    conjEuclidean (unconjEuclidean S) = S := by
  ext v
  simp [conjEuclidean_apply, unconjEuclidean_apply]

private lemma unconjEuclidean_conjEuclidean {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) :
    unconjEuclidean (conjEuclidean T) = T := by
  ext X
  simp [conjEuclidean_apply, unconjEuclidean_apply]

private lemma conjEuclidean_comp {n : ℕ}
    (T₁ T₂ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) :
    conjEuclidean (T₁ ∘ₗ T₂) = conjEuclidean T₁ ∘ₗ conjEuclidean T₂ := by
  ext v
  simp [conjEuclidean_apply]

private lemma unconjEuclidean_comp {n : ℕ}
    (S₁ S₂ : EuclideanSpace ℝ (Fin n × Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin n)) :
    unconjEuclidean (S₁ ∘ₗ S₂) = unconjEuclidean S₁ ∘ₗ unconjEuclidean S₂ := by
  ext X
  simp [unconjEuclidean_apply]

/-- The Frobenius adjoint $T^* : M_n(\mathbb{R}) \to M_n(\mathbb{R})$ of a linear operator
$T : M_n(\mathbb{R}) \to M_n(\mathbb{R})$. -/
noncomputable def frobeniusAdjoint {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  unconjEuclidean (LinearMap.adjoint (conjEuclidean T))

/-- Definitional unfolding of `frobeniusAdjoint`. -/
theorem frobeniusAdjoint_def {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) :
    frobeniusAdjoint T = unconjEuclidean (LinearMap.adjoint (conjEuclidean T)) := rfl

/-- Adjointness property $\langle T^*(X), Y \rangle = \langle X, T(Y) \rangle$ for the Frobenius
inner product. -/
theorem frobeniusAdjoint_inner_left {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (X Y : Matrix (Fin n) (Fin n) ℝ) :
    ⟪frobeniusAdjoint T X, Y⟫_ℝ = ⟪X, T Y⟫_ℝ := by
  rw [← inner_frobeniusEquiv, frobeniusAdjoint_def, unconjEuclidean_apply,
    (frobeniusEquiv n).apply_symm_apply, LinearMap.adjoint_inner_left, conjEuclidean_apply,
    (frobeniusEquiv n).symm_apply_apply, inner_frobeniusEquiv]

/-- Right adjointness property $\langle X, T^*(Y) \rangle = \langle T(X), Y \rangle$ for the
Frobenius inner product. -/
theorem frobeniusAdjoint_inner_right {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (X Y : Matrix (Fin n) (Fin n) ℝ) :
    ⟪X, frobeniusAdjoint T Y⟫_ℝ = ⟪T X, Y⟫_ℝ := by
  rw [real_inner_comm, frobeniusAdjoint_inner_left, real_inner_comm]

/-- Involution property $(T^*)^* = T$ of the Frobenius adjoint. -/
@[simp]
theorem frobeniusAdjoint_frobeniusAdjoint {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) :
    frobeniusAdjoint (frobeniusAdjoint T) = T := by
  rw [frobeniusAdjoint_def, frobeniusAdjoint_def, conjEuclidean_unconjEuclidean,
    LinearMap.adjoint_adjoint, unconjEuclidean_conjEuclidean]

/-- Composition reversal $(T_1 \circ T_2)^* = T_2^* \circ T_1^*$ for the Frobenius adjoint. -/
theorem frobeniusAdjoint_comp {n : ℕ}
    (T₁ T₂ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) :
    frobeniusAdjoint (T₁ ∘ₗ T₂) = frobeniusAdjoint T₂ ∘ₗ frobeniusAdjoint T₁ := by
  rw [frobeniusAdjoint_def, conjEuclidean_comp, LinearMap.adjoint_comp, unconjEuclidean_comp]
  rfl

/-- Kernel of the Frobenius adjoint equals the Frobenius orthogonal complement of the range:
$\ker(T^*) = (\mathrm{im}\,T)^\perp$. -/
theorem ker_frobeniusAdjoint_eq_frobeniusOrthogonal_range {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) :
    LinearMap.ker (frobeniusAdjoint T) = frobeniusOrthogonal (LinearMap.range T) := by
  ext Y
  rw [LinearMap.mem_ker, mem_frobeniusOrthogonal_iff]
  constructor
  · rintro hY _ ⟨X, rfl⟩
    rw [← frobeniusAdjoint_inner_left, hY, inner_zero_left]
  · intro horth
    refine ext_frobenius_inner_right fun X ↦ ?_
    rw [frobeniusAdjoint_inner_left, inner_zero_left]
    exact horth (T X) (LinearMap.mem_range_self T X)

/-- Range of the Frobenius adjoint equals the Frobenius orthogonal complement of the kernel:
$\mathrm{im}(T^*) = (\ker T)^\perp$. -/
theorem range_frobeniusAdjoint_eq_frobeniusOrthogonal_ker {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) :
    LinearMap.range (frobeniusAdjoint T) = frobeniusOrthogonal (LinearMap.ker T) := by
  ext X
  rw [LinearMap.mem_range, mem_frobeniusOrthogonal_iff]
  constructor
  · rintro ⟨Y, rfl⟩ Z hZ
    rw [frobeniusAdjoint_inner_left, LinearMap.mem_ker.mp hZ, inner_zero_right]
  · intro horth
    have hv : frobeniusEquiv n X ∈ (LinearMap.ker (conjEuclidean T))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      rw [LinearMap.mem_ker, conjEuclidean_apply, LinearEquiv.map_eq_zero_iff] at hw
      rw [← (frobeniusEquiv n).apply_symm_apply w, inner_frobeniusEquiv, real_inner_comm]
      exact horth _ hw
    rw [LinearMap.orthogonal_ker] at hv
    obtain ⟨w, hw⟩ := hv
    refine ⟨(frobeniusEquiv n).symm w, ?_⟩
    apply (frobeniusEquiv n).injective
    rw [frobeniusAdjoint_def, unconjEuclidean_apply, (frobeniusEquiv n).apply_symm_apply,
      (frobeniusEquiv n).apply_symm_apply, hw]

/-- `IsFrobeniusMoorePenroseInverse T U` states that $U : M_n(\mathbb{R}) \to M_n(\mathbb{R})$
is the Moore–Penrose inverse of $T$ with respect to the Frobenius inner product. -/
def IsFrobeniusMoorePenroseInverse {n : ℕ}
    (T U : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (conjEuclidean T).IsMoorePenroseInverse (conjEuclidean U)

/-- Definitional unfolding of `IsFrobeniusMoorePenroseInverse`. -/
theorem isFrobeniusMoorePenroseInverse_def {n : ℕ}
    (T U : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) :
    IsFrobeniusMoorePenroseInverse T U ↔
      (conjEuclidean T).IsMoorePenroseInverse (conjEuclidean U) := Iff.rfl

/-- Equivalence of `IsFrobeniusMoorePenroseInverse T U` with the four Penrose equations
$T U T = T$, $U T U = U$, $(T U)^* = T U$, and $(U T)^* = U T$. -/
theorem isFrobeniusMoorePenroseInverse_iff_penrose {n : ℕ}
    {T U : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ} :
    IsFrobeniusMoorePenroseInverse T U ↔
      T ∘ₗ U ∘ₗ T = T ∧ U ∘ₗ T ∘ₗ U = U ∧
        frobeniusAdjoint (T ∘ₗ U) = T ∘ₗ U ∧ frobeniusAdjoint (U ∘ₗ T) = U ∘ₗ T := by
  rw [isFrobeniusMoorePenroseInverse_def]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := congrArg unconjEuclidean h.comp_comp_self
      rw [← conjEuclidean_comp, ← conjEuclidean_comp,
        unconjEuclidean_conjEuclidean, unconjEuclidean_conjEuclidean] at h1
      exact h1
    · have h2 := congrArg unconjEuclidean h.comp_comp_self'
      rw [← conjEuclidean_comp, ← conjEuclidean_comp,
        unconjEuclidean_conjEuclidean, unconjEuclidean_conjEuclidean] at h2
      exact h2
    · have h3 := congrArg unconjEuclidean h.isSymmetric_comp.adjoint_eq
      rw [← conjEuclidean_comp, ← frobeniusAdjoint_def, unconjEuclidean_conjEuclidean] at h3
      exact h3
    · have h4 := congrArg unconjEuclidean h.isSymmetric_comp'.adjoint_eq
      rw [← conjEuclidean_comp, ← frobeniusAdjoint_def, unconjEuclidean_conjEuclidean] at h4
      exact h4
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1' := congrArg conjEuclidean h1
      simpa [conjEuclidean_comp, LinearMap.comp_assoc] using h1'
    · have h2' := congrArg conjEuclidean h2
      simpa [conjEuclidean_comp, LinearMap.comp_assoc] using h2'
    · intro v w
      rw [← conjEuclidean_comp, conjEuclidean_apply, conjEuclidean_apply,
        ← (frobeniusEquiv n).apply_symm_apply w, inner_frobeniusEquiv,
        ← (frobeniusEquiv n).apply_symm_apply v, inner_frobeniusEquiv,
        ← h3, frobeniusAdjoint_inner_left, h3]
      simp only [(frobeniusEquiv n).symm_apply_apply]
    · intro v w
      rw [← conjEuclidean_comp, conjEuclidean_apply, conjEuclidean_apply,
        ← (frobeniusEquiv n).apply_symm_apply w, inner_frobeniusEquiv,
        ← (frobeniusEquiv n).apply_symm_apply v, inner_frobeniusEquiv,
        ← h4, frobeniusAdjoint_inner_left, h4]
      simp only [(frobeniusEquiv n).symm_apply_apply]

/-- The Moore–Penrose inverse $T^\dagger : M_n(\mathbb{R}) \to M_n(\mathbb{R})$ of a linear
operator $T : M_n(\mathbb{R}) \to M_n(\mathbb{R})$ with respect to the Frobenius inner product. -/
noncomputable def frobeniusMoorePenrose {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  unconjEuclidean (conjEuclidean T).moorePenroseInverse

/-- Definitional unfolding of `frobeniusMoorePenrose`. -/
theorem frobeniusMoorePenrose_def {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) :
    frobeniusMoorePenrose T = unconjEuclidean (conjEuclidean T).moorePenroseInverse := rfl

/-- `frobeniusMoorePenrose T` satisfies `IsFrobeniusMoorePenroseInverse T`. -/
@[simp]
theorem isFrobeniusMoorePenroseInverse_frobeniusMoorePenrose {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) :
    IsFrobeniusMoorePenroseInverse T (frobeniusMoorePenrose T) := by
  rw [isFrobeniusMoorePenroseInverse_def, frobeniusMoorePenrose_def, conjEuclidean_unconjEuclidean]
  exact (conjEuclidean T).isMoorePenroseInverse_moorePenroseInverse

/-- Characterization of `frobeniusMoorePenrose T` via `IsFrobeniusMoorePenroseInverse`. -/
theorem isFrobeniusMoorePenroseInverse_iff_eq_frobeniusMoorePenrose {n : ℕ}
    {T U : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ} :
    IsFrobeniusMoorePenroseInverse T U ↔ U = frobeniusMoorePenrose T := by
  rw [isFrobeniusMoorePenroseInverse_def,
    (conjEuclidean T).isMoorePenroseInverse_iff_eq_moorePenroseInverse,
    frobeniusMoorePenrose_def]
  constructor
  · intro h
    calc U = unconjEuclidean (conjEuclidean U) := (unconjEuclidean_conjEuclidean U).symm
      _ = unconjEuclidean (conjEuclidean T).moorePenroseInverse := by rw [h]
  · rintro rfl
    rw [conjEuclidean_unconjEuclidean]

end FrobeniusOperators

/-! ### Orthogonal characterization of the Moore–Penrose inverse (Proposition 1.6) -/

section MoorePenroseCharacterization

/-- A linear operator $U : M_n(\mathbb{R}) \to M_n(\mathbb{R})$ is a Moore–Penrose inverse of
$T : M_n(\mathbb{R}) \to M_n(\mathbb{R})$ if and only if $U(T(X)) = X$ for all
$X \in (\ker T)^\perp$ and $U(Y) = 0$ for all $Y \in (\mathrm{im}\,T)^\perp$. -/
theorem isFrobeniusMoorePenroseInverse_iff_forall_ker_orthogonal_and_range_orthogonal {n : ℕ}
    {T U : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ} :
    IsFrobeniusMoorePenroseInverse T U ↔
      (∀ X ∈ frobeniusOrthogonal (LinearMap.ker T), U (T X) = X) ∧
        (∀ Y ∈ frobeniusOrthogonal (LinearMap.range T), U Y = 0) := by
  rw [isFrobeniusMoorePenroseInverse_iff_penrose]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun X hX ↦ ?_, fun Y hY ↦ ?_⟩
    · refine ext_frobenius_inner_right fun Z ↦ ?_
      have hker : U (T Z) - Z ∈ LinearMap.ker T := by
        rw [LinearMap.mem_ker, map_sub]
        have hTZ := LinearMap.congr_fun h1 Z
        simp only [LinearMap.comp_apply] at hTZ
        rw [hTZ, sub_self]
      have hsymm : ⟪U (T X), Z⟫_ℝ = ⟪X, U (T Z)⟫_ℝ := by
        calc ⟪U (T X), Z⟫_ℝ = ⟪(U ∘ₗ T) X, Z⟫_ℝ := rfl
          _ = ⟪frobeniusAdjoint (U ∘ₗ T) X, Z⟫_ℝ := by rw [h4]
          _ = ⟪X, (U ∘ₗ T) Z⟫_ℝ := frobeniusAdjoint_inner_left _ _ _
          _ = ⟪X, U (T Z)⟫_ℝ := rfl
      calc ⟪U (T X), Z⟫_ℝ = ⟪X, U (T Z)⟫_ℝ := hsymm
        _ = ⟪X, Z⟫_ℝ + ⟪X, U (T Z) - Z⟫_ℝ := by
            rw [← inner_add_right, add_sub_cancel]
        _ = ⟪X, Z⟫_ℝ := by
            rw [(mem_frobeniusOrthogonal_iff).mp hX _ hker, add_zero]
    · have hTY : T (U Y) = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℝ)]
        calc ⟪T (U Y), T (U Y)⟫_ℝ
            = ⟪(T ∘ₗ U) Y, T (U Y)⟫_ℝ := rfl
          _ = ⟪frobeniusAdjoint (T ∘ₗ U) Y, T (U Y)⟫_ℝ := by rw [h3]
          _ = ⟪Y, (T ∘ₗ U) (T (U Y))⟫_ℝ := frobeniusAdjoint_inner_left _ _ _
          _ = ⟪Y, T (U (T (U Y)))⟫_ℝ := rfl
          _ = ⟪Y, T (U Y)⟫_ℝ := by
              have h1U := LinearMap.congr_fun h1 (U Y)
              simp only [LinearMap.comp_apply] at h1U
              rw [h1U]
          _ = 0 :=
              (mem_frobeniusOrthogonal_iff).mp hY _ (LinearMap.mem_range_self T _)
      have h2Y := LinearMap.congr_fun h2 Y
      simp only [LinearMap.comp_apply] at h2Y
      rw [← h2Y, hTY, map_zero]
  · rintro ⟨hker_orth, hrange_orth⟩
    have hMP := isFrobeniusMoorePenroseInverse_iff_penrose.mp
      (isFrobeniusMoorePenroseInverse_frobeniusMoorePenrose T)
    have hMP_ker : ∀ X ∈ frobeniusOrthogonal (LinearMap.ker T),
        frobeniusMoorePenrose T (T X) = X := by
      intro X hX
      refine ext_frobenius_inner_right fun Z ↦ ?_
      have hker : frobeniusMoorePenrose T (T Z) - Z ∈ LinearMap.ker T := by
        rw [LinearMap.mem_ker, map_sub]
        have hTZ := LinearMap.congr_fun hMP.1 Z
        simp only [LinearMap.comp_apply] at hTZ
        rw [hTZ, sub_self]
      have hsymm : ⟪frobeniusMoorePenrose T (T X), Z⟫_ℝ =
          ⟪X, frobeniusMoorePenrose T (T Z)⟫_ℝ := by
        calc ⟪frobeniusMoorePenrose T (T X), Z⟫_ℝ
            = ⟪(frobeniusMoorePenrose T ∘ₗ T) X, Z⟫_ℝ := rfl
          _ = ⟪frobeniusAdjoint (frobeniusMoorePenrose T ∘ₗ T) X, Z⟫_ℝ := by rw [hMP.2.2.2]
          _ = ⟪X, (frobeniusMoorePenrose T ∘ₗ T) Z⟫_ℝ := frobeniusAdjoint_inner_left _ _ _
          _ = ⟪X, frobeniusMoorePenrose T (T Z)⟫_ℝ := rfl
      calc ⟪frobeniusMoorePenrose T (T X), Z⟫_ℝ
          = ⟪X, frobeniusMoorePenrose T (T Z)⟫_ℝ := hsymm
        _ = ⟪X, Z⟫_ℝ + ⟪X, frobeniusMoorePenrose T (T Z) - Z⟫_ℝ := by
            rw [← inner_add_right, add_sub_cancel]
        _ = ⟪X, Z⟫_ℝ := by
            rw [(mem_frobeniusOrthogonal_iff).mp hX _ hker, add_zero]
    have hMP_range : ∀ Y ∈ frobeniusOrthogonal (LinearMap.range T),
        frobeniusMoorePenrose T Y = 0 := by
      intro Y hY
      have hTY : T (frobeniusMoorePenrose T Y) = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℝ)]
        calc ⟪T (frobeniusMoorePenrose T Y), T (frobeniusMoorePenrose T Y)⟫_ℝ
            = ⟪(T ∘ₗ frobeniusMoorePenrose T) Y, T (frobeniusMoorePenrose T Y)⟫_ℝ := rfl
          _ = ⟪frobeniusAdjoint (T ∘ₗ frobeniusMoorePenrose T) Y,
                T (frobeniusMoorePenrose T Y)⟫_ℝ := by rw [hMP.2.2.1]
          _ = ⟪Y, (T ∘ₗ frobeniusMoorePenrose T) (T (frobeniusMoorePenrose T Y))⟫_ℝ :=
              frobeniusAdjoint_inner_left _ _ _
          _ = ⟪Y, T (frobeniusMoorePenrose T (T (frobeniusMoorePenrose T Y)))⟫_ℝ := rfl
          _ = ⟪Y, T (frobeniusMoorePenrose T Y)⟫_ℝ := by
              have h1U := LinearMap.congr_fun hMP.1 (frobeniusMoorePenrose T Y)
              simp only [LinearMap.comp_apply] at h1U
              rw [h1U]
          _ = 0 :=
              (mem_frobeniusOrthogonal_iff).mp hY _ (LinearMap.mem_range_self T _)
      have h2Y := LinearMap.congr_fun hMP.2.1 Y
      simp only [LinearMap.comp_apply] at h2Y
      rw [← h2Y, hTY, map_zero]
    have hUeq : U = frobeniusMoorePenrose T := by
      refine LinearMap.ext fun Z ↦ ?_
      obtain ⟨X, hX, Y, hY, rfl⟩ := exists_add_mem_mem_frobeniusOrthogonal (LinearMap.range T) Z
      obtain ⟨A, rfl⟩ := hX
      obtain ⟨A₁, hA₁, A₂, hA₂, rfl⟩ :=
        exists_add_mem_mem_frobeniusOrthogonal (LinearMap.ker T) A
      have hTA : T (A₁ + A₂) = T A₂ := by
        rw [map_add, LinearMap.mem_ker.mp hA₁, zero_add]
      rw [hTA, map_add, map_add, hker_orth A₂ hA₂, hMP_ker A₂ hA₂,
        hrange_orth Y hY, hMP_range Y hY]
    rwa [hUeq]

/-- Uniqueness characterization of the Moore–Penrose inverse $T^\dagger$ on $M_n(\mathbb{R})$:
$U = T^\dagger$ if and only if $U(T(X)) = X$ for all $X \in (\ker T)^\perp$ and $U(Y) = 0$ for
all $Y \in (\mathrm{im}\,T)^\perp$. -/
theorem eq_frobeniusMoorePenrose_iff {n : ℕ}
    {T U : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ} :
    U = frobeniusMoorePenrose T ↔
      (∀ X ∈ frobeniusOrthogonal (LinearMap.ker T), U (T X) = X) ∧
        (∀ Y ∈ frobeniusOrthogonal (LinearMap.range T), U Y = 0) := by
  rw [← isFrobeniusMoorePenroseInverse_iff_eq_frobeniusMoorePenrose,
    isFrobeniusMoorePenroseInverse_iff_forall_ker_orthogonal_and_range_orthogonal]

end MoorePenroseCharacterization

/-! ### Drazin index and subspace characterization of the Drazin inverse (Definition 1.7 &
Proposition 1.8) -/

section DrazinCharacterization

/-- Every linear endomorphism $T$ on $M_n(\mathbb{R})$ is Drazin invertible. -/
theorem isDrazinInvertible_end_matrix {n : ℕ}
    (T : Module.End ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    IsDrazinInvertible T :=
  Module.End.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mpr
    ⟨Module.End.hasFiniteAscent_of_isNoetherian T, Module.End.hasFiniteDescent_of_isArtinian T⟩

/-- Stabilization of the range chain $\mathrm{im}(T^{m+1}) = \mathrm{im}(T^m)$ at
$m = \mathrm{Ind}\,T$. -/
theorem range_pow_drazinIndex_succ_eq {n : ℕ}
    (T : Module.End ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    LinearMap.range (T ^ (drazinIndex T + 1)) = LinearMap.range (T ^ drazinIndex T) := by
  have hT := isDrazinInvertible_end_matrix T
  rw [Module.End.drazinIndex_eq_toNat_descent hT]
  exact (Module.End.hasFiniteDescent_of_isDrazinInvertible hT).range_pow_toNat_descent_succ_eq

/-- For a linear endomorphism $T$ on $M_n(\mathbb{R})$, $k \ge \mathrm{Ind}\,T$ if and only if
$\mathrm{rank}(T^k) = \mathrm{rank}(T^{k+1})$. -/
theorem drazinIndex_le_iff_finrank_range_eq {n : ℕ}
    (T : Module.End ℝ (Matrix (Fin n) (Fin n) ℝ)) (k : ℕ) :
    drazinIndex T ≤ k ↔
      Module.finrank ℝ (LinearMap.range (T ^ k)) =
        Module.finrank ℝ (LinearMap.range (T ^ (k + 1))) := by
  have hT := isDrazinInvertible_end_matrix T
  have hd := Module.End.hasFiniteDescent_of_isDrazinInvertible hT
  rw [Module.End.drazinIndex_eq_toNat_descent hT, hd.toNat_descent_le_iff]
  constructor
  · intro heq
    rw [heq]
  · intro hrank
    exact Submodule.eq_of_le_of_finrank_eq (LinearMap.range_pow_succ_le T k) hrank.symm

/-- For a linear endomorphism $T$ on $M_n(\mathbb{R})$, $\mathrm{Ind}\,T$ is the smallest
nonnegative integer $k$ for which $\mathrm{rank}(T^k) = \mathrm{rank}(T^{k+1})$. -/
theorem drazinIndex_eq_natFind_finrank_range {n : ℕ}
    (T : Module.End ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    drazinIndex T =
      @Nat.find (fun k ↦ Module.finrank ℝ (LinearMap.range (T ^ k)) =
        Module.finrank ℝ (LinearMap.range (T ^ (k + 1))))
        (Classical.decPred _)
        ⟨drazinIndex T, (drazinIndex_le_iff_finrank_range_eq T (drazinIndex T)).mp le_rfl⟩ := by
  let p : ℕ → Prop := fun k ↦
    Module.finrank ℝ (LinearMap.range (T ^ k)) = Module.finrank ℝ (LinearMap.range (T ^ (k + 1)))
  let inst : DecidablePred p := Classical.decPred p
  have hex : ∃ k, p k :=
    ⟨drazinIndex T, (drazinIndex_le_iff_finrank_range_eq T (drazinIndex T)).mp le_rfl⟩
  refine le_antisymm ?_ ?_
  · exact (drazinIndex_le_iff_finrank_range_eq T (@Nat.find p inst hex)).mpr
      (@Nat.find_spec p inst hex)
  · exact @Nat.find_min' p inst hex (drazinIndex T)
      ((drazinIndex_le_iff_finrank_range_eq T (drazinIndex T)).mp le_rfl)

/-- For a linear endomorphism $T$ on $M_n(\mathbb{R})$ with $m = \mathrm{Ind}\,T$, an operator
$U$ is an index-$m$ Drazin inverse of $T$ if and only if $U(X) = 0$ for all $X \in \ker(T^m)$ and
$U(T(Y)) = T(U(Y)) = Y$ for all $Y \in \mathrm{im}(T^m)$. -/
theorem isDrazinInverseOf_drazinIndex_iff_forall_ker_and_range {n : ℕ}
    {T U : Module.End ℝ (Matrix (Fin n) (Fin n) ℝ)} :
    IsDrazinInverseOf T U (drazinIndex T) ↔
      (∀ X ∈ LinearMap.ker (T ^ drazinIndex T), U X = 0) ∧
        (∀ Y ∈ LinearMap.range (T ^ drazinIndex T), U (T Y) = Y ∧ T (U Y) = Y) := by
  set m := drazinIndex T
  have hT := isDrazinInvertible_end_matrix T
  have hcompl := Module.End.isCompl_ker_pow_drazinIndex_range_pow_drazinIndex hT
  change IsCompl (LinearMap.ker (T ^ m)) (LinearMap.range (T ^ m)) at hcompl
  constructor
  · intro hU
    refine ⟨fun X hX ↦ ?_, fun Y hY ↦ ?_⟩
    · have hpow : U = U ^ (m + 1) * T ^ m :=
        eq_pow_succ_mul_pow_of_commute_of_mul_self hU.1 hU.2.1 m
      calc U X = (U ^ (m + 1) * T ^ m) X := by rw [← hpow]
        _ = (U ^ (m + 1)) ((T ^ m) X) := rfl
        _ = 0 := by rw [LinearMap.mem_ker.mp hX, map_zero]
    · obtain ⟨Z, rfl⟩ := hY
      have h1 : U * T ^ (m + 1) = T ^ m := hU.mul_pow_succ_eq_pow le_rfl
      refine ⟨?_, ?_⟩
      · calc U (T ((T ^ m) Z)) = (U * T ^ (m + 1)) Z := by
              rw [pow_succ', _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp]
          _ = (T ^ m) Z := by rw [h1]
      · calc T (U ((T ^ m) Z)) = (T * U * T ^ m) Z := rfl
          _ = (U * T * T ^ m) Z := by rw [hU.1.eq]
          _ = (U * T ^ (m + 1)) Z := by rw [mul_assoc, ← pow_succ']
          _ = (T ^ m) Z := by rw [h1]
  · rintro ⟨hker, hrange⟩
    have hD := hT.isDrazinInverseOf_drazinInverse
    change IsDrazinInverseOf T (drazinInverse T) m at hD
    have hD_ker : ∀ X ∈ LinearMap.ker (T ^ m), drazinInverse T X = 0 := by
      intro X hX
      have hpow : drazinInverse T = drazinInverse T ^ (m + 1) * T ^ m :=
        eq_pow_succ_mul_pow_of_commute_of_mul_self hD.1 hD.2.1 m
      calc drazinInverse T X = (drazinInverse T ^ (m + 1) * T ^ m) X := by rw [← hpow]
        _ = (drazinInverse T ^ (m + 1)) ((T ^ m) X) := rfl
        _ = 0 := by rw [LinearMap.mem_ker.mp hX, map_zero]
    have hD_range : ∀ Y ∈ LinearMap.range (T ^ m),
        drazinInverse T (T Y) = Y ∧ T (drazinInverse T Y) = Y := by
      intro Y hY
      obtain ⟨Z, rfl⟩ := hY
      refine ⟨?_, ?_⟩
      · calc drazinInverse T (T ((T ^ m) Z))
            = (drazinInverse T * T ^ (m + 1)) Z := by
              rw [pow_succ', _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp]
          _ = (T ^ m) Z := by rw [hD.mul_pow_succ_eq_pow le_rfl]
      · calc T (drazinInverse T ((T ^ m) Z))
            = (T * drazinInverse T * T ^ m) Z := rfl
          _ = (drazinInverse T * T * T ^ m) Z := by rw [hD.1.eq]
          _ = (drazinInverse T * T ^ (m + 1)) Z := by rw [mul_assoc, ← pow_succ']
          _ = (T ^ m) Z := by rw [hD.mul_pow_succ_eq_pow le_rfl]
    have hUeq : U = drazinInverse T := by
      refine LinearMap.ext fun B ↦ ?_
      have hB : B ∈ LinearMap.ker (T ^ m) ⊔ LinearMap.range (T ^ m) := by
        rw [hcompl.sup_eq_top]; trivial
      obtain ⟨X, hX, Y, hY, rfl⟩ := Submodule.mem_sup.mp hB
      have hY' : Y ∈ LinearMap.range (T ^ (m + 1)) := by
        rwa [range_pow_drazinIndex_succ_eq T]
      obtain ⟨Z, rfl⟩ := hY'
      have hTZ : (T ^ (m + 1)) Z = T ((T ^ m) Z) := by
        rw [pow_succ', _root_.mul_apply_eq_comp]
      have hTmZ : (T ^ m) Z ∈ LinearMap.range (T ^ m) := LinearMap.mem_range_self _ Z
      rw [map_add, map_add, hTZ, hker X hX, hD_ker X hX,
        (hrange _ hTmZ).1, (hD_range _ hTmZ).1]
    rwa [hUeq]

/-- Uniqueness characterization of the Drazin inverse $T^D$ on $M_n(\mathbb{R})$: with
$m = \mathrm{Ind}\,T$, $U = T^D$ if and only if $U(X) = 0$ for all $X \in \ker(T^m)$ and
$U(T(Y)) = T(U(Y)) = Y$ for all $Y \in \mathrm{im}(T^m)$. -/
theorem eq_drazinInverse_iff {n : ℕ}
    {T U : Module.End ℝ (Matrix (Fin n) (Fin n) ℝ)} :
    U = drazinInverse T ↔
      (∀ X ∈ LinearMap.ker (T ^ drazinIndex T), U X = 0) ∧
        (∀ Y ∈ LinearMap.range (T ^ drazinIndex T), U (T Y) = Y ∧ T (U Y) = Y) := by
  have hT := isDrazinInvertible_end_matrix T
  refine ⟨fun h ↦ isDrazinInverseOf_drazinIndex_iff_forall_ker_and_range.mp
    (h ▸ hT.isDrazinInverseOf_drazinInverse), fun h ↦ ?_⟩
  exact (isDrazinInverseOf_drazinIndex_iff_forall_ker_and_range.mpr h).eq_drazinInverse

end DrazinCharacterization

/-! ### Main preserver theorems: inverse, adjoint, Drazin, group, and Moore–Penrose -/

section MainPreserverTheorems

/-- If a linear bijection $T : M_n \to M_n$ preserves Hadamard circulant majorization, then so does
$T^{-1}$. -/
theorem PreservesHadamardCirculantMajorization.symm_of_bijective {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    (hTbij : Function.Bijective T) (hT : PreservesHadamardCirculantMajorization T) :
    PreservesHadamardCirculantMajorization
      ((LinearEquiv.ofBijective T hTbij).symm :
        Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) := by
  let e := LinearEquiv.ofBijective T hTbij
  obtain ⟨P, hTP⟩ := exists_perm_apply_hadamard_circulantPermMatrix hT
  rw [preservesHadamardCirculantMajorization_iff_forall_exists_circulantDoublyStochastic]
  intro k B
  refine ⟨circulantPermMatrix (P.symm k),
    circulantPermMatrix_mem_circulantDoublyStochastic (P.symm k), ?_⟩
  apply e.injective
  have he : ∀ X, e X = T X := fun _ ↦ rfl
  have hsymm : ∀ X, ((LinearEquiv.ofBijective T hTbij).symm :
      Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) X = e.symm X := fun _ ↦ rfl
  rw [hsymm, hsymm, Matrix.hadamard_comm, e.apply_symm_apply, he,
    hTP (P.symm k) (e.symm B), P.apply_symm_apply, ← he, e.apply_symm_apply]

/-- If $T : M_n \to M_n$ is linear and preserves Hadamard circulant majorization, then so does its
adjoint $T^*$. -/
theorem PreservesHadamardCirculantMajorization.frobeniusAdjoint {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    (hT : PreservesHadamardCirculantMajorization T) :
    PreservesHadamardCirculantMajorization
      (Papers.arxiv_2412_04519.frobeniusAdjoint T) := by
  obtain ⟨P, hTP⟩ := exists_perm_apply_hadamard_circulantPermMatrix hT
  rw [preservesHadamardCirculantMajorization_iff_forall_exists_circulantDoublyStochastic]
  intro k B
  refine ⟨circulantPermMatrix (P.symm k),
    circulantPermMatrix_mem_circulantDoublyStochastic (P.symm k), ?_⟩
  obtain ⟨X, hX, Y, hY, rfl⟩ := exists_add_mem_mem_frobeniusOrthogonal (LinearMap.range T) B
  have hCY : circulantPermMatrix k ⊙ Y ∈
      LinearMap.ker (Papers.arxiv_2412_04519.frobeniusAdjoint T) := by
    rw [ker_frobeniusAdjoint_eq_frobeniusOrthogonal_range]
    exact hadamard_mem_range_orthogonal_of_preservesHadamardCirculantMajorization hT
      (circulantPermMatrix_mem_circulantDoublyStochastic k) hY
  have hY_ker : Y ∈ LinearMap.ker (Papers.arxiv_2412_04519.frobeniusAdjoint T) := by
    rwa [ker_frobeniusAdjoint_eq_frobeniusOrthogonal_range]
  rw [Matrix.add_hadamard, map_add, Matrix.hadamard_comm (A := Y),
    LinearMap.mem_ker.mp hCY, add_zero, map_add, LinearMap.mem_ker.mp hY_ker, add_zero,
    Matrix.hadamard_comm (A := X)]
  refine ext_frobenius_inner_right fun Z ↦ ?_
  obtain ⟨Z₁, hZ₁, Z₂, hZ₂, rfl⟩ := exists_add_mem_mem_frobeniusOrthogonal (LinearMap.ker T) Z
  have hTZ : T (Z₁ + Z₂) = T Z₂ := by
    rw [map_add, LinearMap.mem_ker.mp hZ₁, zero_add]
  have hCZ₂ : circulantPermMatrix (P.symm k) ⊙ Z₂ ∈ frobeniusOrthogonal (LinearMap.ker T) :=
    hadamard_mem_ker_orthogonal_of_preservesHadamardCirculantMajorization hT
      (circulantPermMatrix_mem_circulantDoublyStochastic (P.symm k)) hZ₂
  have hAdjX : Papers.arxiv_2412_04519.frobeniusAdjoint T X ∈
      frobeniusOrthogonal (LinearMap.ker T) := by
    rw [← range_frobeniusAdjoint_eq_frobeniusOrthogonal_ker]
    exact LinearMap.mem_range_self _ X
  have hCAdjX : circulantPermMatrix (P.symm k) ⊙
      Papers.arxiv_2412_04519.frobeniusAdjoint T X ∈
      frobeniusOrthogonal (LinearMap.ker T) :=
    hadamard_mem_ker_orthogonal_of_preservesHadamardCirculantMajorization hT
      (circulantPermMatrix_mem_circulantDoublyStochastic (P.symm k)) hAdjX
  calc ⟪Papers.arxiv_2412_04519.frobeniusAdjoint T (circulantPermMatrix k ⊙ X), Z₁ + Z₂⟫_ℝ
      = ⟪circulantPermMatrix k ⊙ X, T (Z₁ + Z₂)⟫_ℝ :=
        frobeniusAdjoint_inner_left T _ _
    _ = ⟪X, circulantPermMatrix k ⊙ T Z₂⟫_ℝ := by
        rw [hTZ, inner_hadamard_left]
    _ = ⟪X, T (circulantPermMatrix (P.symm k) ⊙ Z₂)⟫_ℝ := by
        rw [hTP (P.symm k) Z₂, P.apply_symm_apply]
    _ = ⟪Papers.arxiv_2412_04519.frobeniusAdjoint T X,
          circulantPermMatrix (P.symm k) ⊙ Z₂⟫_ℝ :=
        (frobeniusAdjoint_inner_left T _ _).symm
    _ = ⟪circulantPermMatrix (P.symm k) ⊙
          Papers.arxiv_2412_04519.frobeniusAdjoint T X, Z₂⟫_ℝ :=
        (inner_hadamard_left _ _ _).symm
    _ = ⟪circulantPermMatrix (P.symm k) ⊙
          Papers.arxiv_2412_04519.frobeniusAdjoint T X, Z₁⟫_ℝ +
          ⟪circulantPermMatrix (P.symm k) ⊙
            Papers.arxiv_2412_04519.frobeniusAdjoint T X, Z₂⟫_ℝ := by
        rw [(mem_frobeniusOrthogonal_iff).mp hCAdjX Z₁ hZ₁, zero_add]
    _ = ⟪circulantPermMatrix (P.symm k) ⊙
          Papers.arxiv_2412_04519.frobeniusAdjoint T X, Z₁ + Z₂⟫_ℝ :=
        (inner_add_right _ _ _).symm

/-- If $T : M_n \to M_n$ is a linear operator preserving Hadamard circulant majorization, then its
Drazin inverse $T^D$ inherits that property. -/
theorem PreservesHadamardCirculantMajorization.drazinInverse {n : ℕ}
    {T : Module.End ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (hT : PreservesHadamardCirculantMajorization T) :
    PreservesHadamardCirculantMajorization (_root_.drazinInverse T) := by
  set m := drazinIndex T
  have hT_inv := isDrazinInvertible_end_matrix T
  have hD := hT_inv.isDrazinInverseOf_drazinInverse
  change IsDrazinInverseOf T (_root_.drazinInverse T) m at hD
  have hchar := isDrazinInverseOf_drazinIndex_iff_forall_ker_and_range.mp hD
  change (∀ X ∈ LinearMap.ker (T ^ m), _root_.drazinInverse T X = 0) ∧
    (∀ Y ∈ LinearMap.range (T ^ m),
      _root_.drazinInverse T (T Y) = Y ∧ T (_root_.drazinInverse T Y) = Y) at hchar
  have hcompl := Module.End.isCompl_ker_pow_drazinIndex_range_pow_drazinIndex hT_inv
  change IsCompl (LinearMap.ker (T ^ m)) (LinearMap.range (T ^ m)) at hcompl
  have hTm : PreservesHadamardCirculantMajorization (T ^ m) := hT.pow m
  obtain ⟨P, hTP⟩ := exists_perm_apply_hadamard_circulantPermMatrix hT
  rw [preservesHadamardCirculantMajorization_iff_forall_exists_circulantDoublyStochastic]
  intro k B
  refine ⟨circulantPermMatrix (P.symm k),
    circulantPermMatrix_mem_circulantDoublyStochastic (P.symm k), ?_⟩
  have hB : B ∈ LinearMap.ker (T ^ m) ⊔ LinearMap.range (T ^ m) := by
    rw [hcompl.sup_eq_top]; trivial
  obtain ⟨X, hX, Y, hY, rfl⟩ := Submodule.mem_sup.mp hB
  have hCX : circulantPermMatrix k ⊙ X ∈ LinearMap.ker (T ^ m) :=
    hadamard_mem_ker_of_preservesHadamardCirculantMajorization hTm
      (circulantPermMatrix_mem_circulantDoublyStochastic k) hX
  have hY' : Y ∈ LinearMap.range (T ^ (m + 1)) := by
    rwa [range_pow_drazinIndex_succ_eq T]
  obtain ⟨W, rfl⟩ := hY'
  have hW_mem : W ∈ LinearMap.ker (T ^ m) ⊔ LinearMap.range (T ^ m) := by
    rw [hcompl.sup_eq_top]; trivial
  obtain ⟨W₁, hW₁, Z, hZ, rfl⟩ := Submodule.mem_sup.mp hW_mem
  have hTW : (T ^ (m + 1)) (W₁ + Z) = (T ^ (m + 1)) Z := by
    rw [map_add, pow_succ', _root_.mul_apply_eq_comp, LinearMap.mem_ker.mp hW₁,
      map_zero, zero_add]
  rw [hTW]
  have hintertwine : (T ^ (m + 1)) (circulantPermMatrix ((P ^ (m + 1)).symm k) ⊙ Z) =
      circulantPermMatrix k ⊙ (T ^ (m + 1)) Z := by
    rw [apply_pow_hadamard_circulantPermMatrix_of_forall hTP (m + 1),
      (P ^ (m + 1)).apply_symm_apply]
  have hstep1 : _root_.drazinInverse T (circulantPermMatrix k ⊙ (T ^ (m + 1)) Z) =
      (T ^ m) (circulantPermMatrix ((P ^ (m + 1)).symm k) ⊙ Z) := by
    rw [← hintertwine, pow_succ', _root_.mul_apply_eq_comp]
    exact (hchar.2 _ (LinearMap.mem_range_self (T ^ m) _)).1
  have hperm_pow : P (P.symm k) = k := P.apply_symm_apply k
  have hperm_shift : (P ^ m) ((P ^ (m + 1)).symm k) = P.symm k := by
    apply P.injective
    rw [← Equiv.Perm.mul_apply, ← pow_succ', (P ^ (m + 1)).apply_symm_apply, hperm_pow]
  have hstep2 : (T ^ m) (circulantPermMatrix ((P ^ (m + 1)).symm k) ⊙ Z) =
      circulantPermMatrix (P.symm k) ⊙ (T ^ m) Z := by
    rw [apply_pow_hadamard_circulantPermMatrix_of_forall hTP m, hperm_shift]
  have hDB : _root_.drazinInverse T (X + (T ^ (m + 1)) Z) = (T ^ m) Z := by
    rw [map_add, hchar.1 X hX, zero_add, pow_succ', _root_.mul_apply_eq_comp]
    exact (hchar.2 _ (LinearMap.mem_range_self (T ^ m) Z)).1
  rw [Matrix.add_hadamard, map_add, Matrix.hadamard_comm (A := X), hchar.1 _ hCX, zero_add,
    Matrix.hadamard_comm (A := (T ^ (m + 1)) Z), hstep1, hstep2, hDB]

/-- If $T : M_n \to M_n$ is a group-invertible linear operator preserving Hadamard circulant
majorization, then its group inverse $T^{\#}$ (`drazinInverse T`) preserves Hadamard circulant
majorization. -/
theorem PreservesHadamardCirculantMajorization.groupInverse {n : ℕ}
    {T : Module.End ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (_hgrp : IsGroupInvertible T) (hT : PreservesHadamardCirculantMajorization T) :
    PreservesHadamardCirculantMajorization (_root_.drazinInverse T) :=
  hT.drazinInverse

/-- If $T : M_n \to M_n$ is linear and preserves Hadamard circulant majorization, then so does its
Moore–Penrose inverse $T^\dagger$. -/
theorem PreservesHadamardCirculantMajorization.frobeniusMoorePenrose {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    (hT : PreservesHadamardCirculantMajorization T) :
    PreservesHadamardCirculantMajorization
      (Papers.arxiv_2412_04519.frobeniusMoorePenrose T) := by
  have hchar := isFrobeniusMoorePenroseInverse_iff_forall_ker_orthogonal_and_range_orthogonal.mp
    (isFrobeniusMoorePenroseInverse_frobeniusMoorePenrose T)
  obtain ⟨P, hTP⟩ := exists_perm_apply_hadamard_circulantPermMatrix hT
  rw [preservesHadamardCirculantMajorization_iff_forall_exists_circulantDoublyStochastic]
  intro k B
  refine ⟨circulantPermMatrix (P.symm k),
    circulantPermMatrix_mem_circulantDoublyStochastic (P.symm k), ?_⟩
  obtain ⟨X, hX, Y, hY, rfl⟩ := exists_add_mem_mem_frobeniusOrthogonal (LinearMap.range T) B
  have hCY : circulantPermMatrix k ⊙ Y ∈ frobeniusOrthogonal (LinearMap.range T) :=
    hadamard_mem_range_orthogonal_of_preservesHadamardCirculantMajorization hT
      (circulantPermMatrix_mem_circulantDoublyStochastic k) hY
  obtain ⟨A₀, rfl⟩ := hX
  obtain ⟨A₁, hA₁, A, hA, rfl⟩ :=
    exists_add_mem_mem_frobeniusOrthogonal (LinearMap.ker T) A₀
  have hTA : T (A₁ + A) = T A := by
    rw [map_add, LinearMap.mem_ker.mp hA₁, zero_add]
  rw [hTA]
  have hCA : circulantPermMatrix (P.symm k) ⊙ A ∈ frobeniusOrthogonal (LinearMap.ker T) :=
    hadamard_mem_ker_orthogonal_of_preservesHadamardCirculantMajorization hT
      (circulantPermMatrix_mem_circulantDoublyStochastic (P.symm k)) hA
  have hMP_TA : Papers.arxiv_2412_04519.frobeniusMoorePenrose T (T A) = A := hchar.1 A hA
  rw [Matrix.add_hadamard, map_add, Matrix.hadamard_comm (A := Y), hchar.2 _ hCY, add_zero,
    map_add, hchar.2 Y hY, add_zero, hMP_TA, Matrix.hadamard_comm (A := T A),
    ← P.apply_symm_apply k, ← hTP (P.symm k) A, hchar.1 _ hCA, P.symm_apply_apply]

end MainPreserverTheorems

/-! ### Self-adjoint identity and alternate Moore–Penrose proof (Remark 2.10) -/

section RemarkAlternateProof

private theorem frobeniusAdjoint_frobeniusMoorePenrose_eq_self_of_isSelfAdjoint {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    (hS : frobeniusAdjoint S = S) :
    frobeniusAdjoint (frobeniusMoorePenrose S) = frobeniusMoorePenrose S := by
  have hMP := isFrobeniusMoorePenroseInverse_iff_penrose.mp
    (isFrobeniusMoorePenroseInverse_frobeniusMoorePenrose S)
  rw [← isFrobeniusMoorePenroseInverse_iff_eq_frobeniusMoorePenrose,
    isFrobeniusMoorePenroseInverse_iff_penrose]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc S ∘ₗ frobeniusAdjoint (frobeniusMoorePenrose S) ∘ₗ S
        = frobeniusAdjoint S ∘ₗ frobeniusAdjoint (frobeniusMoorePenrose S) ∘ₗ
            frobeniusAdjoint S := by rw [hS]
      _ = frobeniusAdjoint (S ∘ₗ frobeniusMoorePenrose S ∘ₗ S) := by
            simp only [frobeniusAdjoint_comp, LinearMap.comp_assoc]
      _ = frobeniusAdjoint S := by rw [hMP.1]
      _ = S := hS
  · calc frobeniusAdjoint (frobeniusMoorePenrose S) ∘ₗ S ∘ₗ
            frobeniusAdjoint (frobeniusMoorePenrose S)
        = frobeniusAdjoint (frobeniusMoorePenrose S) ∘ₗ frobeniusAdjoint S ∘ₗ
            frobeniusAdjoint (frobeniusMoorePenrose S) := by rw [hS]
      _ = frobeniusAdjoint (frobeniusMoorePenrose S ∘ₗ S ∘ₗ frobeniusMoorePenrose S) := by
            simp only [frobeniusAdjoint_comp, LinearMap.comp_assoc]
      _ = frobeniusAdjoint (frobeniusMoorePenrose S) := by rw [hMP.2.1]
  · calc frobeniusAdjoint (S ∘ₗ frobeniusAdjoint (frobeniusMoorePenrose S))
        = frobeniusMoorePenrose S ∘ₗ frobeniusAdjoint S := by
            rw [frobeniusAdjoint_comp, frobeniusAdjoint_frobeniusAdjoint]
      _ = frobeniusMoorePenrose S ∘ₗ S := by rw [hS]
      _ = frobeniusAdjoint (frobeniusMoorePenrose S ∘ₗ S) := hMP.2.2.2.symm
      _ = frobeniusAdjoint S ∘ₗ frobeniusAdjoint (frobeniusMoorePenrose S) :=
            frobeniusAdjoint_comp _ _
      _ = S ∘ₗ frobeniusAdjoint (frobeniusMoorePenrose S) := by rw [hS]
  · calc frobeniusAdjoint (frobeniusAdjoint (frobeniusMoorePenrose S) ∘ₗ S)
        = frobeniusAdjoint S ∘ₗ frobeniusMoorePenrose S := by
            rw [frobeniusAdjoint_comp, frobeniusAdjoint_frobeniusAdjoint]
      _ = S ∘ₗ frobeniusMoorePenrose S := by rw [hS]
      _ = frobeniusAdjoint (S ∘ₗ frobeniusMoorePenrose S) := hMP.2.2.1.symm
      _ = frobeniusAdjoint (frobeniusMoorePenrose S) ∘ₗ frobeniusAdjoint S :=
            frobeniusAdjoint_comp _ _
      _ = frobeniusAdjoint (frobeniusMoorePenrose S) ∘ₗ S := by rw [hS]

private theorem isSelfAdjoint_isDrazinInverseOf_one {n : ℕ}
    {S : Module.End ℝ (Matrix (Fin n) (Fin n) ℝ)} (hS : frobeniusAdjoint S = S) :
    IsDrazinInverseOf S (frobeniusMoorePenrose S) 1 := by
  have hMP := isFrobeniusMoorePenroseInverse_iff_penrose.mp
    (isFrobeniusMoorePenroseInverse_frobeniusMoorePenrose S)
  have hMP_adj := frobeniusAdjoint_frobeniusMoorePenrose_eq_self_of_isSelfAdjoint hS
  have hcomm_comp : S ∘ₗ frobeniusMoorePenrose S = frobeniusMoorePenrose S ∘ₗ S := by
    calc S ∘ₗ frobeniusMoorePenrose S
        = frobeniusAdjoint (S ∘ₗ frobeniusMoorePenrose S) := hMP.2.2.1.symm
      _ = frobeniusAdjoint (frobeniusMoorePenrose S) ∘ₗ frobeniusAdjoint S :=
            frobeniusAdjoint_comp _ _
      _ = frobeniusMoorePenrose S ∘ₗ S := by rw [hMP_adj, hS]
  have hcomm : Commute S (frobeniusMoorePenrose S) := hcomm_comp
  refine isDrazinInverseOf_iff.mpr ⟨hcomm, ?_, ?_⟩
  · change frobeniusMoorePenrose S ∘ₗ S ∘ₗ frobeniusMoorePenrose S = frobeniusMoorePenrose S
    exact hMP.2.1
  · change S ∘ₗ frobeniusMoorePenrose S ∘ₗ S = S
    exact hMP.1

/-- Every Frobenius self-adjoint linear operator $S : M_n(\mathbb{R}) \to M_n(\mathbb{R})$
($S^* = S$) is group invertible. -/
theorem isSelfAdjoint_isGroupInvertible {n : ℕ}
    {S : Module.End ℝ (Matrix (Fin n) (Fin n) ℝ)} (hS : frobeniusAdjoint S = S) :
    IsGroupInvertible S :=
  ⟨frobeniusMoorePenrose S, isSelfAdjoint_isDrazinInverseOf_one hS⟩

/-- For a Frobenius self-adjoint linear operator $S : M_n(\mathbb{R}) \to M_n(\mathbb{R})$,
the group inverse $S^{\#}$ (`drazinInverse S`) coincides with the Moore–Penrose inverse
$S^\dagger$ (`frobeniusMoorePenrose S`). -/
theorem isSelfAdjoint_drazinInverse_eq_frobeniusMoorePenrose {n : ℕ}
    {S : Module.End ℝ (Matrix (Fin n) (Fin n) ℝ)} (hS : frobeniusAdjoint S = S) :
    _root_.drazinInverse S = frobeniusMoorePenrose S :=
  (isSelfAdjoint_isDrazinInverseOf_one hS).eq_drazinInverse.symm

/-- For any linear operator $T : M_n(\mathbb{R}) \to M_n(\mathbb{R})$,
$T^\dagger = T^* \circ (T T^*)^\dagger$. -/
theorem frobeniusMoorePenrose_eq_adjoint_comp_mul_adjoint {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) :
    frobeniusMoorePenrose T =
      frobeniusAdjoint T ∘ₗ frobeniusMoorePenrose (T ∘ₗ frobeniusAdjoint T) := by
  symm
  rw [eq_frobeniusMoorePenrose_iff]
  have hMP := isFrobeniusMoorePenroseInverse_iff_forall_ker_orthogonal_and_range_orthogonal.mp
    (isFrobeniusMoorePenroseInverse_frobeniusMoorePenrose (T ∘ₗ frobeniusAdjoint T))
  refine ⟨fun X hX ↦ ?_, fun Y hY ↦ ?_⟩
  · have hX' : X ∈ LinearMap.range (frobeniusAdjoint T) := by
      rwa [range_frobeniusAdjoint_eq_frobeniusOrthogonal_ker]
    obtain ⟨W, hW⟩ := hX'
    obtain ⟨W₀, hW₀, W₁, hW₁, rfl⟩ :=
      exists_add_mem_mem_frobeniusOrthogonal (LinearMap.ker (frobeniusAdjoint T)) W
    have hX_eq : X = frobeniusAdjoint T W₁ := by
      rw [← hW, map_add, LinearMap.mem_ker.mp hW₀, zero_add]
    rw [hX_eq, LinearMap.comp_apply]
    have hker_eq : LinearMap.ker (T ∘ₗ frobeniusAdjoint T) =
        LinearMap.ker (frobeniusAdjoint T) := by
      ext Z
      simp only [LinearMap.mem_ker, LinearMap.comp_apply]
      constructor
      · intro hZ
        rw [← inner_self_eq_zero (𝕜 := ℝ)]
        calc ⟪frobeniusAdjoint T Z, frobeniusAdjoint T Z⟫_ℝ
            = ⟪Z, T (frobeniusAdjoint T Z)⟫_ℝ := frobeniusAdjoint_inner_left T _ _
          _ = 0 := by rw [hZ, inner_zero_right]
      · intro hZ
        rw [hZ, map_zero]
    have hW₁_orth : W₁ ∈ frobeniusOrthogonal (LinearMap.ker (T ∘ₗ frobeniusAdjoint T)) := by
      rwa [hker_eq]
    have h1 := hMP.1 W₁ hW₁_orth
    simp only [LinearMap.comp_apply] at h1
    rw [h1]
  · rw [LinearMap.comp_apply]
    have hY' : Y ∈ frobeniusOrthogonal (LinearMap.range (T ∘ₗ frobeniusAdjoint T)) := by
      rw [mem_frobeniusOrthogonal_iff]
      rintro _ ⟨W, rfl⟩
      exact (mem_frobeniusOrthogonal_iff).mp hY (T (frobeniusAdjoint T W))
        (LinearMap.mem_range_self T _)
    rw [hMP.2 Y hY', map_zero]

/-- Alternate proof that if $T : M_n \to M_n$ preserves Hadamard circulant majorization, then so
does $T^\dagger$, deduced from $T^\dagger = T^* (T T^*)^\dagger$ via
`PreservesHadamardCirculantMajorization.frobeniusAdjoint` and
`PreservesHadamardCirculantMajorization.groupInverse`. -/
theorem PreservesHadamardCirculantMajorization.frobeniusMoorePenrose_via_adjoint {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    (hT : PreservesHadamardCirculantMajorization T) :
    PreservesHadamardCirculantMajorization
      (Papers.arxiv_2412_04519.frobeniusMoorePenrose T) := by
  have hTTstar : PreservesHadamardCirculantMajorization
      (T ∘ₗ Papers.arxiv_2412_04519.frobeniusAdjoint T) :=
    hT.comp hT.frobeniusAdjoint
  have hself : Papers.arxiv_2412_04519.frobeniusAdjoint
      (T ∘ₗ Papers.arxiv_2412_04519.frobeniusAdjoint T) =
      T ∘ₗ Papers.arxiv_2412_04519.frobeniusAdjoint T := by
    rw [frobeniusAdjoint_comp, frobeniusAdjoint_frobeniusAdjoint]
  have hgrp : IsGroupInvertible (T ∘ₗ Papers.arxiv_2412_04519.frobeniusAdjoint T) :=
    isSelfAdjoint_isGroupInvertible hself
  have hdrazin : PreservesHadamardCirculantMajorization
      (_root_.drazinInverse (T ∘ₗ Papers.arxiv_2412_04519.frobeniusAdjoint T)) :=
    hTTstar.groupInverse hgrp
  rw [isSelfAdjoint_drazinInverse_eq_frobeniusMoorePenrose hself] at hdrazin
  rw [frobeniusMoorePenrose_eq_adjoint_comp_mul_adjoint T]
  exact hT.frobeniusAdjoint.comp hdrazin

end RemarkAlternateProof

end Papers.arxiv_2412_04519
