module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "Stability
   of the Poincaré–Korn Inequality", arXiv:2405.01441, https://arxiv.org/abs/2405.01441, DOI:
   https://doi.org/10.1007/s00205-025-02127-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.EuclideanKorn
public import PaperLib.Geometry.IsotropicConvex.SteinKernel
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Antisymmetric Linear Maps, Hilbert--Schmidt Inner Product, and Symmetrized Gradients

Foundational operator and vector-calculus infrastructure for Thomas A. Courtade and Max Fathi,
*Stability of the Poincaré--Korn inequality* (`arXiv:2405.01441v1`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- Antisymmetric operators $\mathcal{A}$:
  `Papers.arxiv_2405_01441.antisymCLMSubmodule`,
  `Papers.arxiv_2405_01441.mem_antisymCLMSubmodule_iff`,
  `Papers.arxiv_2405_01441.inner_eq_neg_of_mem_antisymCLMSubmodule`,
  `Papers.arxiv_2405_01441.inner_self_eq_zero_of_mem_antisymCLMSubmodule`,
  `Papers.arxiv_2405_01441.toEuclideanCLM_mem_antisymCLMSubmodule_iff`.
- Hilbert--Schmidt inner product on continuous linear endomorphisms:
  `Papers.arxiv_2405_01441.eucHsInner`,
  `Papers.arxiv_2405_01441.eucHsInner_self_eq_eucHsSq`,
  `Papers.arxiv_2405_01441.abs_eucHsInner_le`,
  `Papers.arxiv_2405_01441.integral_inner_clm_eq_eucHsInner`,
  `Papers.arxiv_2405_01441.integral_norm_sq_clm_eq_eucHsSq`.
- Symmetrized and antisymmetrized gradients:
  `Papers.arxiv_2405_01441.symGrad`,
  `Papers.arxiv_2405_01441.antisymGrad`,
  `Papers.arxiv_2405_01441.fderiv_eq_symGrad_add_antisymGrad`,
  `Papers.arxiv_2405_01441.symGrad_selfAdjoint`,
  `Papers.arxiv_2405_01441.antisymGrad_mem_antisymCLMSubmodule`,
  `Papers.arxiv_2405_01441.symGrad_eq_zero_of_mem_antisymCLMSubmodule`,
  `Papers.arxiv_2405_01441.symGrad_coord`,
  `Papers.arxiv_2405_01441.eucHsSq_fderiv_eq_add`,
  `Papers.arxiv_2405_01441.measurable_symGrad`,
  `Papers.arxiv_2405_01441.memLp_symGrad_two_iff_integrable_eucHsSq`,
  `Papers.arxiv_2405_01441.integral_inner_fderiv_eq_neg_integral_symGrad`.

## Source correspondence

- Section 1 (`main.tex` lines 75--84): antisymmetric linear subspace $\mathcal{A}$ and symmetrized
  gradient $\nabla_s u$.
- Section 2.1 (`main.tex` lines 182--200): $L^2(\mu)$ vector and Hilbert--Schmidt matrix inner
  products and norms.
- Section 2.3 (`main.tex` lines 264, 356): kernel inclusion $\mathcal{A} \subset \ker(\nabla_s)$
  and coordinate formula $2[\nabla_s u]_{k\ell} = \partial_k u_\ell + \partial_\ell u_k$.

## Formalization Notes

See `Papers/arxiv_2405_01441/PoincareKorn.lean` and `README.md#formalization-notes` regarding
the minus-sign typo in the display formula for $\nabla_s u$ on `main.tex` line 83.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01441

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Antisymmetric Continuous Linear Maps $\mathcal{A}$ -/

section AntisymCLM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (E) in
/-- The $\mathbb{R}$-submodule $\mathcal{A}$ of skew-adjoint (antisymmetric) continuous linear
endomorphisms $A \colon E \to_L[\mathbb{R}] E$ satisfying $A^\dagger = -A$. -/
def antisymCLMSubmodule : Submodule ℝ (E →L[ℝ] E) where
  carrier := {A : E →L[ℝ] E | ContinuousLinearMap.adjoint A = -A}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    change ContinuousLinearMap.adjoint (A + B) = -(A + B)
    rw [map_add, hA, hB, neg_add]
  smul_mem' c {A} hA := by
    change ContinuousLinearMap.adjoint (c • A) = -(c • A)
    rw [map_smulₛₗ, starRingEnd_apply, star_trivial, hA, smul_neg]

variable (E) in
/-- Definitional characterization of membership in `antisymCLMSubmodule`. -/
theorem antisymCLMSubmodule_def (A : E →L[ℝ] E) :
    A ∈ antisymCLMSubmodule E ↔ ContinuousLinearMap.adjoint A = -A :=
  Iff.rfl

@[simp, grind =]
theorem mem_antisymCLMSubmodule_iff {A : E →L[ℝ] E} :
    A ∈ antisymCLMSubmodule E ↔ ContinuousLinearMap.adjoint A = -A :=
  Iff.rfl

/-- An antisymmetric continuous linear endomorphism reverses sign upon moving across the real
inner product: $\langle A x, y \rangle = -\langle x, A y \rangle$. -/
theorem inner_eq_neg_of_mem_antisymCLMSubmodule {A : E →L[ℝ] E}
    (hA : A ∈ antisymCLMSubmodule E) (x y : E) :
    ⟪A x, y⟫_ℝ = -⟪x, A y⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, mem_antisymCLMSubmodule_iff.mp hA,
    neg_apply, inner_neg_right]

/-- Characterization of `antisymCLMSubmodule` by skew-symmetry of the associated bilinear form. -/
theorem mem_antisymCLMSubmodule_iff_inner {A : E →L[ℝ] E} :
    A ∈ antisymCLMSubmodule E ↔ ∀ x y : E, ⟪A x, y⟫_ℝ = -⟪x, A y⟫_ℝ := by
  refine ⟨inner_eq_neg_of_mem_antisymCLMSubmodule, fun h ↦ ?_⟩
  rw [mem_antisymCLMSubmodule_iff]
  ext x
  refine ext_inner_left ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, neg_apply, inner_neg_right]
  exact h y x

/-- Every antisymmetric continuous linear endomorphism has vanishing quadratic form:
$\langle A x, x \rangle = 0$. -/
theorem inner_self_eq_zero_of_mem_antisymCLMSubmodule {A : E →L[ℝ] E}
    (hA : A ∈ antisymCLMSubmodule E) (x : E) :
    ⟪A x, x⟫_ℝ = 0 := by
  have h := inner_eq_neg_of_mem_antisymCLMSubmodule hA x x
  rw [real_inner_comm (A x) x] at h
  linarith

/-- Non-tautology witness: on a nontrivial space, the identity operator is not antisymmetric. -/
theorem exists_notMem_antisymCLMSubmodule [Nontrivial E] :
    ∃ A : E →L[ℝ] E, A ∉ antisymCLMSubmodule E := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨ContinuousLinearMap.id ℝ E, fun h ↦ hv ?_⟩
  simpa [inner_self_eq_zero] using inner_self_eq_zero_of_mem_antisymCLMSubmodule h v

end AntisymCLM

section AntisymEuclidean

/-- On `EuclideanSpace ℝ (Fin n)`, the operator `Matrix.toEuclideanCLM M` of a real $n \times n$
matrix $M$ belongs to `antisymCLMSubmodule` if and only if $M^T = -M$. -/
@[grind =]
theorem toEuclideanCLM_mem_antisymCLMSubmodule_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M ∈
      antisymCLMSubmodule (EuclideanSpace ℝ (Fin n)) ↔ M.transpose = -M := by
  rw [mem_antisymCLMSubmodule_iff, Matrix.adjoint_toEuclideanCLM, ← map_neg,
    EmbeddingLike.apply_eq_iff_eq, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- A continuous linear endomorphism of `EuclideanSpace ℝ (Fin n)` is antisymmetric if and only if
its representing matrix is skew-symmetric. -/
theorem mem_antisymCLMSubmodule_euclideanSpace_iff {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    A ∈ antisymCLMSubmodule (EuclideanSpace ℝ (Fin n)) ↔
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm A).transpose =
        -(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm A := by
  simpa using toEuclideanCLM_mem_antisymCLMSubmodule_iff
    ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm A)

/-- Non-vacuity witness: for $n \ge 2$, `antisymCLMSubmodule (EuclideanSpace ℝ (Fin n))` contains
a nonzero operator. -/
theorem exists_mem_antisymCLMSubmodule_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    ∃ A ∈ antisymCLMSubmodule (EuclideanSpace ℝ (Fin n)), A ≠ 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
  let M : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun a b ↦ if a = i₀ ∧ b = i₁ then 1 else if a = i₁ ∧ b = i₀ then -1 else 0
  refine ⟨Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M, ?_, ?_⟩
  · rw [toEuclideanCLM_mem_antisymCLMSubmodule_iff]
    ext a b
    by_cases h1 : b = i₀ ∧ a = i₁
    · rcases h1 with ⟨rfl, rfl⟩; simp [M, hne.symm]
    · by_cases h2 : b = i₁ ∧ a = i₀
      · rcases h2 with ⟨rfl, rfl⟩; simp [M, hne]
      · have h1' : ¬(a = i₀ ∧ b = i₁) := fun ⟨ha, hb⟩ ↦ h2 ⟨hb, ha⟩
        have h2' : ¬(a = i₁ ∧ b = i₀) := fun ⟨ha, hb⟩ ↦ h1 ⟨hb, ha⟩
        simp [M, h1, h2, h1', h2']
  · intro h0
    have hM : M = 0 := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).injective (by simpa using h0)
    have hval : M i₀ i₁ = 0 := by simp [hM]
    simp [M] at hval

end AntisymEuclidean

/-! ### 2. Hilbert--Schmidt Inner Product and Isotropic Operator Integrals -/

section HsInnerAndIsotropic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Hilbert--Schmidt inner product $\langle A, B \rangle_{\mathrm{HS}} =
\sum_j \langle A e_j, B e_j \rangle$ of two continuous linear endomorphisms on a
finite-dimensional real inner product space $E$. -/
def eucHsInner (A B : E →L[ℝ] E) : ℝ :=
  ∑ j : Fin (Module.finrank ℝ E),
    ⟪A (stdOrthonormalBasis ℝ E j), B (stdOrthonormalBasis ℝ E j)⟫_ℝ

/-- Definitional unfolding of `eucHsInner`. -/
theorem eucHsInner_def (A B : E →L[ℝ] E) :
    eucHsInner A B =
      ∑ j : Fin (Module.finrank ℝ E),
        ⟪A (stdOrthonormalBasis ℝ E j), B (stdOrthonormalBasis ℝ E j)⟫_ℝ := by
  rfl

/-- `eucHsInner` may be evaluated in any orthonormal basis of $E$. -/
theorem eucHsInner_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (A B : E →L[ℝ] E) :
    eucHsInner A B = ∑ i : ι, ⟪A (b i), B (b i)⟫_ℝ := by
  let e := stdOrthonormalBasis ℝ E
  calc eucHsInner A B
      = ∑ j : Fin (Module.finrank ℝ E), ∑ i : ι, ⟪A (e j), b i⟫_ℝ * ⟪b i, B (e j)⟫_ℝ :=
        Finset.sum_congr rfl fun j _ ↦ (b.sum_inner_mul_inner (A (e j)) (B (e j))).symm
    _ = ∑ i : ι, ∑ j : Fin (Module.finrank ℝ E),
          ⟪(ContinuousLinearMap.adjoint A) (b i), e j⟫_ℝ *
            ⟪e j, (ContinuousLinearMap.adjoint B) (b i)⟫_ℝ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
          real_inner_comm (A (e j)) (b i), real_inner_comm (b i) (B (e j))]
    _ = ∑ i : ι, ⟪(ContinuousLinearMap.adjoint A) (b i),
          (ContinuousLinearMap.adjoint B) (b i)⟫_ℝ :=
        Finset.sum_congr rfl fun i _ ↦ e.sum_inner_mul_inner _ _
    _ = ∑ i : ι, ∑ k : ι,
          ⟪(ContinuousLinearMap.adjoint A) (b i), b k⟫_ℝ *
            ⟪b k, (ContinuousLinearMap.adjoint B) (b i)⟫_ℝ :=
        Finset.sum_congr rfl fun i _ ↦ (b.sum_inner_mul_inner _ _).symm
    _ = ∑ k : ι, ∑ i : ι, ⟪A (b k), b i⟫_ℝ * ⟪b i, B (b k)⟫_ℝ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
          real_inner_comm (b i) (A (b k)), real_inner_comm (B (b k)) (b i)]
    _ = ∑ k : ι, ⟪A (b k), B (b k)⟫_ℝ :=
        Finset.sum_congr rfl fun k _ ↦ b.sum_inner_mul_inner (A (b k)) (B (b k))

/-- Coordinate matrix entry expansion of `eucHsInner` on `EuclideanSpace ℝ (Fin n)`:
$A \cdot B = \sum_{k,\ell} \langle A e_\ell, e_k \rangle \langle B e_\ell, e_k \rangle$. -/
theorem eucHsInner_euclideanSpace {n : ℕ}
    (A B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    eucHsInner A B =
      ∑ k : Fin n, ∑ l : Fin n,
        ⟪A (EuclideanSpace.single l 1), EuclideanSpace.single k 1⟫_ℝ *
          ⟪B (EuclideanSpace.single l 1), EuclideanSpace.single k 1⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hb_apply (l : Fin n) : b l = EuclideanSpace.single l (1 : ℝ) :=
    EuclideanSpace.basisFun_apply (Fin n) ℝ l
  rw [eucHsInner_eq_sum_orthonormalBasis b A B]
  calc ∑ l : Fin n, ⟪A (b l), B (b l)⟫_ℝ
      = ∑ l : Fin n, ∑ k : Fin n, ⟪A (b l), b k⟫_ℝ * ⟪b k, B (b l)⟫_ℝ :=
        Finset.sum_congr rfl fun l _ ↦ (b.sum_inner_mul_inner (A (b l)) (B (b l))).symm
    _ = ∑ k : Fin n, ∑ l : Fin n,
          ⟪A (EuclideanSpace.single l 1), EuclideanSpace.single k 1⟫_ℝ *
            ⟪B (EuclideanSpace.single l 1), EuclideanSpace.single k 1⟫_ℝ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hb_apply l, hb_apply k, real_inner_comm (EuclideanSpace.single k 1)
          (B (EuclideanSpace.single l 1))]

/-- Symmetry of `eucHsInner`. -/
theorem eucHsInner_comm (A B : E →L[ℝ] E) : eucHsInner A B = eucHsInner B A :=
  Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _

/-- Self-inner product `eucHsInner A A` equals `TauCeti.PDE.eucHsSq A`. -/
@[simp, grind =]
theorem eucHsInner_self_eq_eucHsSq (A : E →L[ℝ] E) :
    eucHsInner A A = TauCeti.PDE.eucHsSq A := by
  rw [eucHsInner_def, TauCeti.PDE.hsNormSq_eq_sum_orthonormalBasis (stdOrthonormalBasis ℝ E) A]
  exact Finset.sum_congr rfl fun _ _ ↦ real_inner_self_eq_norm_sq _

@[simp]
theorem eucHsInner_zero_left (B : E →L[ℝ] E) : eucHsInner 0 B = 0 := by
  simp [eucHsInner_def]

@[simp]
theorem eucHsInner_zero_right (A : E →L[ℝ] E) : eucHsInner A 0 = 0 := by
  simp [eucHsInner_def]

theorem eucHsInner_add_left (A₁ A₂ B : E →L[ℝ] E) :
    eucHsInner (A₁ + A₂) B = eucHsInner A₁ B + eucHsInner A₂ B := by
  simp only [eucHsInner_def, add_apply, inner_add_left, Finset.sum_add_distrib]

theorem eucHsInner_add_right (A B₁ B₂ : E →L[ℝ] E) :
    eucHsInner A (B₁ + B₂) = eucHsInner A B₁ + eucHsInner A B₂ := by
  rw [eucHsInner_comm, eucHsInner_add_left, eucHsInner_comm B₁, eucHsInner_comm B₂]

theorem eucHsInner_sub_left (A₁ A₂ B : E →L[ℝ] E) :
    eucHsInner (A₁ - A₂) B = eucHsInner A₁ B - eucHsInner A₂ B := by
  simp only [eucHsInner_def, sub_apply, inner_sub_left, Finset.sum_sub_distrib]

theorem eucHsInner_sub_right (A B₁ B₂ : E →L[ℝ] E) :
    eucHsInner A (B₁ - B₂) = eucHsInner A B₁ - eucHsInner A B₂ := by
  rw [eucHsInner_comm, eucHsInner_sub_left, eucHsInner_comm B₁, eucHsInner_comm B₂]

theorem eucHsInner_smul_left (c : ℝ) (A B : E →L[ℝ] E) :
    eucHsInner (c • A) B = c * eucHsInner A B := by
  simp only [eucHsInner_def, smul_apply, inner_smul_left, RCLike.conj_to_real,
    Finset.mul_sum]

theorem eucHsInner_smul_right (c : ℝ) (A B : E →L[ℝ] E) :
    eucHsInner A (c • B) = c * eucHsInner A B := by
  rw [eucHsInner_comm, eucHsInner_smul_left, eucHsInner_comm]

/-- Continuity of `eucHsInner` on `(E →L[ℝ] E) × (E →L[ℝ] E)`. -/
theorem continuous_eucHsInner : Continuous fun p : (E →L[ℝ] E) × (E →L[ℝ] E) ↦
    eucHsInner p.1 p.2 := by
  simp only [eucHsInner_def]
  fun_prop

/-- Cauchy--Schwarz inequality for `eucHsInner`:
$|\langle A, B \rangle_{\mathrm{HS}}| \le \sqrt{\|A\|_{\mathrm{HS}}^2}
\sqrt{\|B\|_{\mathrm{HS}}^2}$. -/
theorem abs_eucHsInner_le (A B : E →L[ℝ] E) :
    |eucHsInner A B| ≤ Real.sqrt (TauCeti.PDE.eucHsSq A) * Real.sqrt (TauCeti.PDE.eucHsSq B) := by
  let b := stdOrthonormalBasis ℝ E
  have hsq : (eucHsInner A B) ^ 2 ≤ TauCeti.PDE.eucHsSq A * TauCeti.PDE.eucHsSq B := by
    calc (eucHsInner A B) ^ 2
        ≤ (∑ j : Fin (Module.finrank ℝ E), |⟪A (b j), B (b j)⟫_ℝ|) ^ 2 := by
          have habs : |eucHsInner A B| ≤ ∑ j, |⟪A (b j), B (b j)⟫_ℝ| :=
            Finset.abs_sum_le_sum_abs _ _
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ ≤ (∑ j : Fin (Module.finrank ℝ E), ‖A (b j)‖ * ‖B (b j)‖) ^ 2 := by
          refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.sum_le_sum fun j _ ↦ abs_real_inner_le_norm _ _) 2
      _ ≤ (∑ j, ‖A (b j)‖ ^ 2) * ∑ j, ‖B (b j)‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = TauCeti.PDE.eucHsSq A * TauCeti.PDE.eucHsSq B := by
          rw [TauCeti.PDE.hsNormSq_eq_sum_orthonormalBasis b A,
            TauCeti.PDE.hsNormSq_eq_sum_orthonormalBasis b B]
  rw [← Real.sqrt_mul (TauCeti.PDE.eucHsSq_nonneg A), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

section IsotropicCLMIntegral

variable [MeasurableSpace E] [BorelSpace E]

/-- Under a probabilistically isotropic measure $\mu$ on $E$, the $L^2(\mu)$ inner product of two
continuous linear maps $A, B \colon E \to_L[\mathbb{R}] E$ equals their Hilbert--Schmidt inner
product `eucHsInner A B`. -/
theorem integral_inner_clm_eq_eucHsInner {μ : Measure E} (hμ : IsProbIsotropicMeasure μ)
    (A B : E →L[ℝ] E) :
    ∫ x, ⟪A x, B x⟫_ℝ ∂μ = eucHsInner A B := by
  let b := stdOrthonormalBasis ℝ E
  have hsq_int : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hμ.memLp_two_id.aestronglyMeasurable).mp hμ.memLp_two_id
  have hint_ij (i j : Fin (Module.finrank ℝ E)) :
      Integrable (fun x : E ↦ (⟪x, b i⟫_ℝ * ⟪x, b j⟫_ℝ) * ⟪A (b i), B (b j)⟫_ℝ) μ := by
    refine (hsq_int.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)).mul_const _
    rw [Real.norm_eq_abs, abs_mul]
    have hi : |⟪x, b i⟫_ℝ| ≤ ‖x‖ := by
      simpa [b.orthonormal.1 i] using abs_real_inner_le_norm x (b i)
    have hj : |⟪x, b j⟫_ℝ| ≤ ‖x‖ := by
      simpa [b.orthonormal.1 j] using abs_real_inner_le_norm x (b j)
    simpa [sq] using mul_le_mul hi hj (abs_nonneg _) (norm_nonneg x)
  have hexpand (x : E) :
      ⟪A x, B x⟫_ℝ =
        ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          (⟪x, b i⟫_ℝ * ⟪x, b j⟫_ℝ) * ⟪A (b i), B (b j)⟫_ℝ := by
    have hx (T : E →L[ℝ] E) :
        T x = ∑ i : Fin (Module.finrank ℝ E), ⟪x, b i⟫_ℝ • T (b i) := by
      conv_lhs => rw [← b.sum_repr' x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, real_inner_comm]
    rw [hx A, hx B, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  rw [integral_congr_ae (ae_of_all _ hexpand)]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
  rw [eucHsInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
  calc
    ∑ j : Fin (Module.finrank ℝ E),
        ∫ x, (⟪x, b i⟫_ℝ * ⟪x, b j⟫_ℝ) * ⟪A (b i), B (b j)⟫_ℝ ∂μ
      = ∑ j : Fin (Module.finrank ℝ E), ⟪b i, b j⟫_ℝ * ⟪A (b i), B (b j)⟫_ℝ :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [integral_mul_const, ← inner_measureCovarianceOp hμ.memLp_two_id (b i) (b j),
            hμ.measureCovarianceOp_eq_id, LinearMap.id_apply]
    _ = ⟪A (b i), B (b i)⟫_ℝ := by
        rw [Finset.sum_eq_single i]
        · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, one_mul]
        · intro j _ hji; rw [b.orthonormal.2 hji.symm, zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Under a probabilistically isotropic measure $\mu$ on $E$, the $L^2(\mu)$ squared norm of any
continuous linear endomorphism $A \colon E \to_L[\mathbb{R}] E$ equals its squared
Hilbert--Schmidt norm `TauCeti.PDE.eucHsSq A`. -/
theorem integral_norm_sq_clm_eq_eucHsSq {μ : Measure E} (hμ : IsProbIsotropicMeasure μ)
    (A : E →L[ℝ] E) :
    ∫ x, ‖A x‖ ^ 2 ∂μ = TauCeti.PDE.eucHsSq A := by
  simp_rw [← real_inner_self_eq_norm_sq]
  rw [integral_inner_clm_eq_eucHsInner hμ A A, eucHsInner_self_eq_eucHsSq]

end IsotropicCLMIntegral

end HsInnerAndIsotropic

/-! ### 3. Symmetrized & Antisymmetrized Gradients and Distributional Polarization -/

section SymAndAntisymGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The **symmetrized gradient** $\nabla_s u(x) = \frac{1}{2}(D u(x) + D u(x)^\dagger)$ of a
vector field $u \colon E \to E$ at $x \in E$. -/
def symGrad (u : E → E) (x : E) : E →L[ℝ] E :=
  TauCeti.PDE.symPartL (fderiv ℝ u x)

/-- The **antisymmetrized gradient** $\nabla_a u(x) = \frac{1}{2}(D u(x) - D u(x)^\dagger)$ of a
vector field $u \colon E \to E$ at $x \in E$. -/
def antisymGrad (u : E → E) (x : E) : E →L[ℝ] E :=
  (1 / 2 : ℝ) • (fderiv ℝ u x - ContinuousLinearMap.adjoint (fderiv ℝ u x))

/-- Operator-level unfolding of `symGrad`. -/
theorem symGrad_def (u : E → E) (x : E) :
    symGrad u x = TauCeti.PDE.symPartL (fderiv ℝ u x) := by
  rfl

@[simp, grind =]
theorem symGrad_apply (u : E → E) (x v : E) :
    symGrad u x v =
      (1 / 2 : ℝ) • (fderiv ℝ u x v + ContinuousLinearMap.adjoint (fderiv ℝ u x) v) := by
  simp [symGrad_def, TauCeti.PDE.symPartL_apply]

/-- Operator-level unfolding of `antisymGrad`. -/
theorem antisymGrad_def (u : E → E) (x : E) :
    antisymGrad u x =
      (1 / 2 : ℝ) • (fderiv ℝ u x - ContinuousLinearMap.adjoint (fderiv ℝ u x)) := by
  rfl

@[simp, grind =]
theorem antisymGrad_apply (u : E → E) (x v : E) :
    antisymGrad u x v =
      (1 / 2 : ℝ) • (fderiv ℝ u x v - ContinuousLinearMap.adjoint (fderiv ℝ u x) v) := by
  simp [antisymGrad_def]

/-- Decomposition of the Fréchet derivative into symmetric and antisymmetric parts:
$D u(x) = \nabla_s u(x) + \nabla_a u(x)$. -/
theorem fderiv_eq_symGrad_add_antisymGrad (u : E → E) (x : E) :
    fderiv ℝ u x = symGrad u x + antisymGrad u x := by
  ext v
  simp only [add_apply, symGrad_apply, antisymGrad_apply]
  module

/-- The symmetrized gradient is self-adjoint at every point. -/
theorem symGrad_selfAdjoint (u : E → E) (x : E) :
    ContinuousLinearMap.adjoint (symGrad u x) = symGrad u x := by
  rw [symGrad_def, TauCeti.PDE.symPartL_apply, map_smulₛₗ, map_add,
    ContinuousLinearMap.adjoint_adjoint, starRingEnd_apply, star_trivial, add_comm]

/-- The antisymmetrized gradient belongs to `antisymCLMSubmodule E` at every point. -/
theorem antisymGrad_mem_antisymCLMSubmodule (u : E → E) (x : E) :
    antisymGrad u x ∈ antisymCLMSubmodule E := by
  rw [mem_antisymCLMSubmodule_iff, antisymGrad_def, map_smulₛₗ, map_sub,
    ContinuousLinearMap.adjoint_adjoint, starRingEnd_apply, star_trivial]
  module

/-- Bilinear form of `symGrad`:
$\langle \nabla_s u(x) v, w \rangle = \frac{1}{2}(\langle D u(x) v, w \rangle +
\langle v, D u(x) w \rangle)$. -/
theorem inner_symGrad (u : E → E) (x v w : E) :
    ⟪symGrad u x v, w⟫_ℝ = (1 / 2 : ℝ) * (⟪fderiv ℝ u x v, w⟫_ℝ + ⟪v, fderiv ℝ u x w⟫_ℝ) := by
  rw [symGrad_def, TauCeti.PDE.symPartL_inner]

/-- Quadratic form of `symGrad`:
$\langle \nabla_s u(x) v, v \rangle = \langle D u(x) v, v \rangle$. -/
theorem inner_symGrad_self (u : E → E) (x v : E) :
    ⟪symGrad u x v, v⟫_ℝ = ⟪fderiv ℝ u x v, v⟫_ℝ := by
  rw [real_inner_comm, symGrad_def, TauCeti.PDE.symPartL_inner_self, real_inner_comm]

/-- The symmetrized gradient of a continuous linear endomorphism is its constant symmetric part. -/
theorem symGrad_clm (A : E →L[ℝ] E) (x : E) :
    symGrad A x = TauCeti.PDE.symPartL A := by
  rw [symGrad_def, A.fderiv]

/-- Every antisymmetric continuous linear endomorphism lies in the kernel of `symGrad`
($\mathcal{A} \subset \ker(\nabla_s)$). -/
theorem symGrad_eq_zero_of_mem_antisymCLMSubmodule {A : E →L[ℝ] E}
    (hA : A ∈ antisymCLMSubmodule E) (x : E) :
    symGrad A x = 0 := by
  rw [symGrad_clm, TauCeti.PDE.symPartL_apply, mem_antisymCLMSubmodule_iff.mp hA,
    add_neg_cancel, smul_zero]

@[simp, grind =]
theorem symGrad_zero (x : E) : symGrad (0 : E → E) x = 0 := by
  rw [symGrad_def, Pi.zero_def, fderiv_const_apply, map_zero]

@[simp, grind =]
theorem antisymGrad_zero (x : E) : antisymGrad (0 : E → E) x = 0 := by
  rw [antisymGrad_def, Pi.zero_def, fderiv_const_apply, map_zero, sub_self, smul_zero]

/-- Scalar linearity of `symGrad`. -/
theorem symGrad_smul (c : ℝ) (u : E → E) (x : E) :
    symGrad (c • u) x = c • symGrad u x := by
  rw [symGrad_def, symGrad_def, fderiv_const_smul_field, Pi.smul_apply, map_smul]

/-- Negation commutes with `symGrad`. -/
theorem symGrad_neg (u : E → E) (x : E) :
    symGrad (-u) x = -symGrad u x := by
  simpa using symGrad_smul (-1 : ℝ) u x

/-- Additivity of `symGrad` at a point of differentiability. -/
theorem symGrad_add {u v : E → E} {x : E} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    symGrad (u + v) x = symGrad u x + symGrad v x := by
  rw [symGrad_def, symGrad_def, symGrad_def, fderiv_add hu hv, map_add]

/-- Subtractivity of `symGrad` at a point of differentiability. -/
theorem symGrad_sub {u v : E → E} {x : E} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    symGrad (u - v) x = symGrad u x - symGrad v x := by
  rw [symGrad_def, symGrad_def, symGrad_def, fderiv_sub hu hv, map_sub]

end SymAndAntisymGrad

section SymGradEuclideanAndHS

/-- Coordinate formula for `symGrad` on `EuclideanSpace ℝ (Fin n)`:
$\langle \nabla_s u(x) e_\ell, e_k \rangle = \frac{1}{2}(\partial_\ell u_k(x) +
\partial_k u_\ell(x))$. -/
theorem symGrad_coord {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u x) (k l : Fin n) :
    ⟪symGrad u x (EuclideanSpace.single l 1), EuclideanSpace.single k 1⟫_ℝ =
      (1 / 2 : ℝ) *
        (fderiv ℝ (fun y ↦ u y k) x (EuclideanSpace.single l 1) +
          fderiv ℝ (fun y ↦ u y l) x (EuclideanSpace.single k 1)) := by
  have hcoord (m : Fin n) :
      fderiv ℝ (fun y ↦ u y m) x = (EuclideanSpace.proj m).comp (fderiv ℝ u x) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt.comp x hu.hasFDerivAt).fderiv
  rw [inner_symGrad, hcoord k, hcoord l]
  simp [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left]

/-- Coordinate formula for `antisymGrad` on `EuclideanSpace ℝ (Fin n)`:
$\langle \nabla_a u(x) e_\ell, e_k \rangle = \frac{1}{2}(\partial_\ell u_k(x) -
\partial_k u_\ell(x))$. -/
theorem antisymGrad_coord {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u x) (k l : Fin n) :
    ⟪antisymGrad u x (EuclideanSpace.single l 1), EuclideanSpace.single k 1⟫_ℝ =
      (1 / 2 : ℝ) *
        (fderiv ℝ (fun y ↦ u y k) x (EuclideanSpace.single l 1) -
          fderiv ℝ (fun y ↦ u y l) x (EuclideanSpace.single k 1)) := by
  have hcoord (m : Fin n) :
      fderiv ℝ (fun y ↦ u y m) x = (EuclideanSpace.proj m).comp (fderiv ℝ u x) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt.comp x hu.hasFDerivAt).fderiv
  rw [antisymGrad_apply, inner_smul_left, inner_sub_left,
    ContinuousLinearMap.adjoint_inner_left, hcoord k, hcoord l]
  simp [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left]

/-- Hilbert--Schmidt Pythagorean decomposition of the Fréchet derivative into symmetric and
antisymmetric parts: $\|D u(x)\|_{\mathrm{HS}}^2 = \|\nabla_s u(x)\|_{\mathrm{HS}}^2 +
\|\nabla_a u(x)\|_{\mathrm{HS}}^2$. -/
theorem eucHsSq_fderiv_eq_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (u : E → E) (x : E) :
    TauCeti.PDE.eucHsSq (fderiv ℝ u x) =
      TauCeti.PDE.eucHsSq (symGrad u x) + TauCeti.PDE.eucHsSq (antisymGrad u x) := by
  let b := stdOrthonormalBasis ℝ E
  let S := symGrad u x
  let A := antisymGrad u x
  have hS : ContinuousLinearMap.adjoint S = S := symGrad_selfAdjoint u x
  have hA : A ∈ antisymCLMSubmodule E := antisymGrad_mem_antisymCLMSubmodule u x
  have horth : ∑ j : Fin (Module.finrank ℝ E), ⟪S (b j), A (b j)⟫_ℝ = 0 := by
    have hparseval :
        ∑ j : Fin (Module.finrank ℝ E), ⟪S (b j), A (b j)⟫_ℝ =
          ∑ j : Fin (Module.finrank ℝ E), ∑ i : Fin (Module.finrank ℝ E),
            ⟪S (b j), b i⟫_ℝ * ⟪b i, A (b j)⟫_ℝ :=
      Finset.sum_congr rfl fun j _ ↦ (b.sum_inner_mul_inner (S (b j)) (A (b j))).symm
    have hflip :
        ∑ j : Fin (Module.finrank ℝ E), ∑ i : Fin (Module.finrank ℝ E),
            ⟪S (b j), b i⟫_ℝ * ⟪b i, A (b j)⟫_ℝ =
          -(∑ j : Fin (Module.finrank ℝ E), ∑ i : Fin (Module.finrank ℝ E),
            ⟪S (b j), b i⟫_ℝ * ⟪b i, A (b j)⟫_ℝ) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : ⟪S (b j), b i⟫_ℝ = ⟪S (b i), b j⟫_ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hS, real_inner_comm]
      have h2 : ⟪b i, A (b j)⟫_ℝ = -⟪b j, A (b i)⟫_ℝ := by
        rw [real_inner_comm (A (b j)) (b i), inner_eq_neg_of_mem_antisymCLMSubmodule hA]
      rw [h1, h2]
      ring
    linarith
  rw [fderiv_eq_symGrad_add_antisymGrad u x,
    TauCeti.PDE.hsNormSq_eq_sum_orthonormalBasis b (S + A),
    TauCeti.PDE.hsNormSq_eq_sum_orthonormalBasis b S,
    TauCeti.PDE.hsNormSq_eq_sum_orthonormalBasis b A]
  have hexp :
      ∑ j : Fin (Module.finrank ℝ E), ‖(S + A) (b j)‖ ^ 2 =
        (∑ j : Fin (Module.finrank ℝ E), ‖S (b j)‖ ^ 2) +
          2 * (∑ j : Fin (Module.finrank ℝ E), ⟪S (b j), A (b j)⟫_ℝ) +
          ∑ j : Fin (Module.finrank ℝ E), ‖A (b j)‖ ^ 2 := by
    simp_rw [add_apply, norm_add_sq_real, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  linarith

/-- Pointwise Hilbert--Schmidt inequality $\|\nabla_s u(x)\|_{\mathrm{HS}}^2 \le
\|D u(x)\|_{\mathrm{HS}}^2$. -/
theorem eucHsSq_symGrad_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (u : E → E) (x : E) :
    TauCeti.PDE.eucHsSq (symGrad u x) ≤ TauCeti.PDE.eucHsSq (fderiv ℝ u x) := by
  rw [symGrad_def]
  exact TauCeti.PDE.hsNormSq_symPartL_le (fderiv ℝ u x)

end SymGradEuclideanAndHS

section MeasurabilityAndPolarization

/-- Borel measurability of `symGrad`. -/
@[fun_prop]
theorem measurable_symGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] (u : E → E) :
    Measurable (symGrad u) :=
  TauCeti.PDE.symPartL.measurable.comp (measurable_fderiv ℝ u)

/-- Borel measurability of `antisymGrad`. -/
@[fun_prop]
theorem measurable_antisymGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] (u : E → E) :
    Measurable (antisymGrad u) := by
  have hadj : Continuous (ContinuousLinearMap.adjoint : (E →L[ℝ] E) → (E →L[ℝ] E)) :=
    (ContinuousLinearMap.adjoint : (E →L[ℝ] E) ≃ₗᵢ⋆[ℝ] (E →L[ℝ] E)).continuous
  exact ((continuous_id.sub hadj).const_smul (1 / 2 : ℝ)).measurable.comp (measurable_fderiv ℝ u)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- On a finite-dimensional real inner product space, `symGrad u` belongs to $L^2(\mu)$ in
operator norm if and only if its squared Hilbert--Schmidt norm `eucHsSq (symGrad u x)` is
$\mu$-integrable. -/
theorem memLp_symGrad_two_iff_integrable_eucHsSq {μ : Measure E} (u : E → E) :
    MemLp (symGrad u) 2 μ ↔ Integrable (fun x ↦ TauCeti.PDE.eucHsSq (symGrad u x)) μ := by
  rw [memLp_two_iff_integrable_sq_norm (measurable_symGrad u).aestronglyMeasurable]
  constructor
  · intro hint
    refine (hint.const_mul (Module.finrank ℝ E : ℝ)).mono'
      (TauCeti.PDE.continuous_eucHsSq.measurable.comp (measurable_symGrad u)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (TauCeti.PDE.eucHsSq_nonneg _)]
    exact TauCeti.PDE.hsNormSq_le_finrank_mul_opNorm_sq (symGrad u x)
  · intro hint
    refine hint.mono' ((measurable_symGrad u).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact TauCeti.PDE.opNorm_sq_le_eucHsSq (symGrad u x)

private lemma integral_inner_fderiv_eq_neg_integral_symGrad_unit
    {u : E → E} (hu : Differentiable ℝ u)
    (hloc : LocallyIntegrable (symGrad u) volume)
    {θ : E → ℝ} (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ)
    {e : E} (he : ‖e‖ = 1) :
    ∫ y, ⟪u y, e⟫_ℝ * fderiv ℝ θ y e = -∫ y, ⟪symGrad u y e, e⟫_ℝ * θ y := by
  let F : E → ℝ := fun y ↦ ⟪u y, e⟫_ℝ * fderiv ℝ θ y e
  let G : E → ℝ := fun y ↦ ⟪symGrad u y e, e⟫_ℝ * θ y
  have hθ_diff : Differentiable ℝ θ := hθ.differentiable one_ne_zero
  have hθ_cont : Continuous θ := hθ.continuous
  have hfderiv_cont : Continuous fun y ↦ fderiv ℝ θ y e :=
    (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hθ.continuous_fderiv one_ne_zero)
  have hfderiv_zero {y : E} (hy : y ∉ tsupport θ) : fderiv ℝ θ y = 0 := by
    have hzero : θ =ᶠ[𝓝 y] (0 : E → ℝ) := by
      filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds hy] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    simpa using hzero.fderiv_eq
  have hF_supp : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact hθc.isCompact fun y hy ↦ ?_
    by_contra hnot; exact hy (by simp [F, hfderiv_zero hnot])
  have hF_int : Integrable F volume :=
    ((hu.continuous.inner continuous_const).mul hfderiv_cont).integrable_of_hasCompactSupport
      hF_supp
  have hG_int : Integrable G volume := by
    obtain ⟨C, hC⟩ := hθc.exists_bound_of_continuous hθ_cont
    have hC0 : 0 ≤ C := (norm_nonneg (θ 0)).trans (hC 0)
    have hGK : IntegrableOn G (tsupport θ) volume := by
      refine ((hloc.integrableOn_isCompact hθc.isCompact).norm.const_mul C).mono'
        ((((continuous_id.inner (continuous_const (y := e))).measurable.comp
          ((measurable_symGrad u).apply_continuousLinearMap e)).mul
            hθ_cont.measurable)).aestronglyMeasurable
        (ae_restrict_of_forall_mem (isClosed_tsupport θ).measurableSet fun y _ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      have h1 : |⟪symGrad u y e, e⟫_ℝ| ≤ ‖symGrad u y‖ := by
        calc
          |⟪symGrad u y e, e⟫_ℝ| ≤ ‖symGrad u y e‖ * ‖e‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖symGrad u y‖ * ‖e‖) * ‖e‖ :=
            mul_le_mul_of_nonneg_right ((symGrad u y).le_opNorm e) (norm_nonneg e)
          _ = ‖symGrad u y‖ := by simp [he]
      exact (mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC y)
        (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left h1 hC0)
    have hG_sub : Function.support G ⊆ tsupport θ := fun y hy ↦ by
      by_contra hnot; exact hy (by simp [G, image_eq_zero_of_notMem_tsupport hnot])
    exact (integrableOn_iff_integrable_of_support_subset hG_sub).mp hGK
  obtain ⟨R, hR_sub⟩ := hθc.isCompact.isBounded.subset_closedBall (0 : E)
  let M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by positivity
  have hM_gt : R < M := lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
  have hout (z : (ℝ ∙ e)ᗮ) {t : ℝ} (ht : M ≤ |t|) : (z : E) + t • e ∉ tsupport θ := by
    intro hmem
    have hle : ‖(z : E) + t • e‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR_sub hmem
    have hz_orth : ⟪(z : E), t • e⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal' _ _).mp z.2 (t • e) (Submodule.mem_span_singleton.mpr ⟨t, rfl⟩)
    have hpyth : |t| ^ 2 ≤ ‖(z : E) + t • e‖ ^ 2 := by
      rw [sq_abs, norm_add_sq_real, hz_orth, norm_smul, he, Real.norm_eq_abs, mul_one, sq_abs]
      nlinarith [sq_nonneg ‖(z : E)‖]
    have habs : |t| ≤ ‖(z : E) + t • e‖ := by
      nlinarith [abs_nonneg t, norm_nonneg ((z : E) + t • e)]
    linarith
  let Φ := TauCeti.orthogonalLineEquiv e he
  have hmp : MeasurePreserving Φ (volume.prod volume) volume :=
    TauCeti.measurePreserving_orthogonalLineEquiv e he
  have hFG_prod : Integrable (fun p : (ℝ ∙ e)ᗮ × ℝ ↦ F (Φ p) + G (Φ p)) (volume.prod volume) :=
    hmp.integrable_comp_of_integrable (hF_int.add hG_int)
  have hae_slice : ∀ᵐ z : (ℝ ∙ e)ᗮ ∂volume,
      Integrable (fun t : ℝ ↦ F ((z : E) + t • e) + G ((z : E) + t • e)) volume := by
    simpa only [Φ, TauCeti.orthogonalLineEquiv_apply] using hFG_prod.prod_right_ae
  have hsum_zero : ∫ y, (F y + G y) = 0 := by
    rw [← hmp.integral_comp Φ.toHomeomorph.measurableEmbedding (fun y ↦ F y + G y),
      integral_prod _ hFG_prod]
    refine integral_eq_zero_of_ae (hae_slice.mono fun z hz_int ↦ ?_)
    simp only [Φ, TauCeti.orthogonalLineEquiv_apply]
    let φ : ℝ → ℝ := fun t ↦ ⟪u ((z : E) + t • e), e⟫_ℝ * θ ((z : E) + t • e)
    let φ' : ℝ → ℝ := fun t ↦ F ((z : E) + t • e) + G ((z : E) + t • e)
    have hderiv (t : ℝ) : HasDerivAt φ (φ' t) t := by
      let x : E := (z : E) + t • e
      have hline : HasDerivAt (fun s : ℝ ↦ (z : E) + s • e) e t := by
        simpa using ((hasDerivAt_id t).smul_const e).const_add (z : E)
      have hu_vec : HasDerivAt (fun s : ℝ ↦ u ((z : E) + s • e)) (fderiv ℝ u x e) t :=
        (hu x).hasFDerivAt.comp_hasDerivAt t hline
      have hu_line : HasDerivAt (fun s : ℝ ↦ ⟪u ((z : E) + s • e), e⟫_ℝ)
          ⟪symGrad u x e, e⟫_ℝ t := by
        refine (hu_vec.inner ℝ (hasDerivAt_const t e)).congr_deriv ?_
        simp only [inner_zero_right, zero_add, inner_symGrad_self]
      have hθ_line : HasDerivAt (fun s : ℝ ↦ θ ((z : E) + s • e)) (fderiv ℝ θ x e) t :=
        (hθ_diff x).hasFDerivAt.comp_hasDerivAt t hline
      refine (hu_line.mul hθ_line).congr_deriv ?_
      dsimp only [φ', F, G, x]
      ring
    have hline_cont : Continuous fun t : ℝ ↦ (z : E) + t • e :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hφ_cont : Continuous φ :=
      ((hu.continuous.comp hline_cont).inner continuous_const).mul (hθ_cont.comp hline_cont)
    have hftc : ∫ t in (-M)..M, φ' t = φ M - φ (-M) :=
      MeasureTheory.integral_eq_of_hasDerivAt_off_countable φ φ' Set.countable_empty
        hφ_cont.continuousOn (fun t _ ↦ hderiv t) hz_int.intervalIntegrable
    have hφM : φ M = 0 := by
      have h0 : θ ((z : E) + M • e) = 0 :=
        image_eq_zero_of_notMem_tsupport (hout z (by rw [abs_of_pos hM_pos]))
      simp only [φ, h0, mul_zero]
    have hφnegM : φ (-M) = 0 := by
      have h0 : θ ((z : E) + (-M) • e) = 0 :=
        image_eq_zero_of_notMem_tsupport (hout z (by rw [abs_neg, abs_of_pos hM_pos]))
      simp only [φ, h0, mul_zero]
    have hsupp_sub : Function.support φ' ⊆ Set.Ioc (-M) M := by
      intro t ht
      by_contra hnot
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot
      have habs : M ≤ |t| := by
        rcases hnot with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (hM_pos.trans h2)]; exact h2.le
      have hts := hout z habs
      exact ht (by simp [φ', F, G, hfderiv_zero hts, image_eq_zero_of_notMem_tsupport hts])
    calc
      ∫ t : ℝ, φ' t = ∫ t in Set.Ioc (-M) M, φ' t :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦
          Function.notMem_support.mp fun hs ↦ ht (hsupp_sub hs)).symm
      _ = ∫ t in (-M)..M, φ' t := (intervalIntegral.integral_of_le (by linarith : -M ≤ M)).symm
      _ = 0 := by rw [hftc, hφM, hφnegM, sub_self]
  rw [integral_add hF_int hG_int] at hsum_zero
  linarith

/-- **Distributional polarization identity** for `symGrad`: for every differentiable field
$u \colon E \to E$ with locally integrable symmetrized gradient and every compactly supported $C^1$
test function $\theta \colon E \to \mathbb{R}$ and direction $\xi \in E$,
$\int \langle u(y), \xi \rangle D\theta(y)\xi \, dy =
-\int \langle \nabla_s u(y)\xi, \xi \rangle \theta(y) \, dy$. -/
theorem integral_inner_fderiv_eq_neg_integral_symGrad
    {u : E → E} (hu : Differentiable ℝ u)
    (hloc : LocallyIntegrable (symGrad u) volume)
    {θ : E → ℝ} (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ) (ξ : E) :
    ∫ y, ⟪u y, ξ⟫_ℝ * fderiv ℝ θ y ξ = -∫ y, ⟪symGrad u y ξ, ξ⟫_ℝ * θ y := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · let r : ℝ := ‖ξ‖
    have hr : 0 < r := norm_pos_iff.mpr hξ
    have hr0 : r ≠ 0 := hr.ne'
    let e : E := r⁻¹ • ξ
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr0]
    have hξe : ξ = r • e := by simp [e, smul_smul, mul_inv_cancel₀ hr0]
    have hunit := integral_inner_fderiv_eq_neg_integral_symGrad_unit hu hloc hθ hθc he
    have hlhs : (fun y : E ↦ ⟪u y, ξ⟫_ℝ * fderiv ℝ θ y ξ) =
        fun y ↦ r ^ 2 * (⟪u y, e⟫_ℝ * fderiv ℝ θ y e) := by
      ext y; rw [hξe, inner_smul_right, map_smul, smul_eq_mul]; ring
    have hrhs : (fun y : E ↦ ⟪symGrad u y ξ, ξ⟫_ℝ * θ y) =
        fun y ↦ r ^ 2 * (⟪symGrad u y e, e⟫_ℝ * θ y) := by
      ext y; rw [hξe, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
    rw [hlhs, hrhs, integral_const_mul, integral_const_mul, hunit, mul_neg]

end MeasurabilityAndPolarization

end Papers.arxiv_2405_01441
