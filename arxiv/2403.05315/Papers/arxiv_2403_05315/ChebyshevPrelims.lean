module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Henk J. van Waarde, M. Kanat
   Camlibel, "Chebyshev centers and radii for sets induced by quadratic matrix inequalities",
   arXiv:2403.05315v2, https://arxiv.org/abs/2403.05315v2, DOI:
   https://doi.org/10.1007/s00498-025-00424-w. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Analysis.Matrix.UnitarilyInvariantNorm
public import PaperLib.Geometry.Convex.ChebyshevCenter
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Chebyshev Invariants, Unitarily Invariant Matrix Norms, and Essential Strict Convexity

Matrix specializations of Chebyshev radii, diameters, Chebyshev centers, and affine-hull inradii
for compact sets of real `p × q` matrices, together with symmetric gauge representations on
`Fin (min p q) → ℝ`, normalization of unitarily invariant norms, canonical real matrix seminorms
(spectral, Frobenius, nuclear, Ky Fan `k`, and Schatten `r`), and Ziętak's characterization of
essential strict convexity.

## Main declarations

- **Matrix Chebyshev invariants and translation formulas**:
  `Matrix.vadd_eq_image_add`, `seminormDiam_const_add`,
  `chebyshevRadius_const_add`, `chebyshevCenters_const_add`,
  `Metric.seminormInradius_const_add`, `Matrix.chebyshevRadius_eq_sInf_closedBall`,
  `isLeast_closedBall_of_mem_chebyshevCenters`,
  `Matrix.chebyshevRadius_eq_sInf_closedBall_of_mem`,
  `Matrix.prop_chebuniq_a`, `Matrix.prop_chebuniq_b`, `Matrix.chebyshevCenters_nonempty`,
  `Matrix.prop_chebuniq_c`, `Matrix.prop_chebuniq_c_vadd`,
  `Matrix.prop_chebuniq_d`, `Matrix.chebyshevCenters_subsingleton`.
- **Matrix symmetric gauges and normalized unitarily invariant seminorms**:
  `minDimEquiv`, `Matrix.singularValues_toEuclideanLin_transpose`,
  `matrixGauge`,
  `TauCeti.isSymmetricGauge_matrixGauge UnitarilyInvariantSeminorm`,
  `TauCeti.UnitarilyInvariantSeminorm.toMatrixSeminorm_eq_matrixGauge_singularValues`,
  `TauCeti.toMatrixSeminorm_eq_zero_iff_matrixGauge UnitarilyInvariantSeminorm`,
  `matrixGauge_eq_zero_iff`,
  `matrixGauge_pos_single_zero`,
  `matrixGauge_eq_of_forall_map_eq`,
  `matrixGauge_schatten`,
  `matrixGauge_opNorm`,
  `matrixGauge_frobenius`,
  `matrixGauge_nuclear_apply`,
  `IsNormalized`,
  `isNormalized_opNorm`,
  `isNormalized_frobenius`,
  `isNormalized_nuclear`,
  `isNormalized_kyFan`,
  `isNormalized_schatten`.
- **Canonical real matrix seminorms**:
  `Matrix.opSeminorm`, `Matrix.frobeniusSeminorm`, `Matrix.nuclearSeminorm`,
  `Matrix.kyFanSeminorm`, `Matrix.schattenSeminorm`, with `@[simp, grind =]` evaluation lemmas
  and definiteness characterizations.
- **Essential strict convexity and concrete consequences**:
  `TauCeti.isEssentiallyStrictlyConvex_toMatrixSeminorm_iff UnitarilyInvariantSeminorm`,
  `Matrix.prop_uin_strict`, `Matrix.isEssentiallyStrictlyConvex_frobeniusSeminorm`,
  `Matrix.unique_chebyshevCenter_frobenius`,
  `Matrix.not_isEssentiallyStrictlyConvex_opSeminorm_finTwo`,
  `Matrix.not_isEssentiallyStrictlyConvex_nuclearSeminorm_finTwo`.

## Source correspondence

Formalizes Section 2.1, Section 2.2, and Section 2.4 of A. Shakouri, H. J. van Waarde, and
M. K. Camlibel, *Chebyshev centers and radii for sets induced by quadratic matrix inequalities*
(`arXiv:2403.05315`, `sn-article.tex`):

- `\label{eq:diam}`: `Metric.seminormDiam`.
- `\label{eq:cheb}` and ball-inclusion characterization: `Metric.seminormChebyshevRadius`,
  `Matrix.chebyshevRadius_eq_sInf_closedBall`, `Matrix.chebyshevRadius_eq_sInf_closedBall_of_mem`.
- `\label{eq:cent}`: `Metric.chebyshevCenters`.
- `\label{prop:chebuniq}` parts `(a)`–`(d)` (`\label{prop:chebuniq-a}`,
  `\label{prop:chebuniq-b}`, `\label{prop:chebuniq-bc}`, `\label{prop:chebuniq-c}`):
  `Matrix.prop_chebuniq_a`, `Matrix.prop_chebuniq_b`, `Matrix.prop_chebuniq_c`,
  `Matrix.prop_chebuniq_d`.
- `\label{prop:uin_strict}` and Frobenius / spectral / nuclear witnesses:
  `Matrix.prop_uin_strict`, `Matrix.isEssentiallyStrictlyConvex_frobeniusSeminorm`,
  `Matrix.unique_chebyshevCenter_frobenius`,
  `Matrix.not_isEssentiallyStrictlyConvex_opSeminorm_finTwo`,
  `Matrix.not_isEssentiallyStrictlyConvex_nuclearSeminorm_finTwo`.
- Normalized unitarily invariant norms, Schatten `p`-norms, Ky Fan `k`-norms, Frobenius,
  spectral, and nuclear norms: `IsNormalized`,
  `Matrix.opSeminorm`, `Matrix.frobeniusSeminorm`, `Matrix.nuclearSeminorm`,
  `Matrix.kyFanSeminorm`, `Matrix.schattenSeminorm`.
-/

@[expose] public section

noncomputable section

open Module
open scoped ENNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2403_05315

open Metric TauCeti TauCeti.UnitarilyInvariantSeminorm Matrix

/-! ### 1. Matrix Chebyshev Invariants and Proposition 1 -/

section ConstAdd

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

omit [Module ℝ E] in
private lemma image_add_eq_vadd (x₀ : E) (X : Set E) :
    (fun x ↦ x₀ + x) '' X = x₀ +ᵥ X := by
  ext y
  simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]

/-- Translation invariance of `Metric.seminormDiam` for `(fun x ↦ x₀ + x) '' X`. -/
@[grind =]
theorem seminormDiam_const_add (N : Seminorm ℝ E) (x₀ : E) (X : Set E) :
    seminormDiam N ((fun x ↦ x₀ + x) '' X) = seminormDiam N X := by
  rw [image_add_eq_vadd]; exact seminormDiam_vadd N x₀ X

/-- Translation invariance of `Metric.seminormChebyshevRadius` for `(fun x ↦ x₀ + x) '' X`. -/
@[grind =]
theorem chebyshevRadius_const_add (N : Seminorm ℝ E) (x₀ : E) (X : Set E) :
    seminormChebyshevRadius N ((fun x ↦ x₀ + x) '' X) = seminormChebyshevRadius N X := by
  rw [image_add_eq_vadd]; exact seminormChebyshevRadius_vadd N x₀ X

/-- Translation equivariance of `Metric.chebyshevCenters` for `(fun x ↦ x₀ + x) '' X`. -/
@[grind =]
theorem chebyshevCenters_const_add (N : Seminorm ℝ E) (x₀ : E) (X : Set E) :
    chebyshevCenters N ((fun x ↦ x₀ + x) '' X) = (fun c ↦ x₀ + c) '' chebyshevCenters N X := by
  rw [image_add_eq_vadd, chebyshevCenters_vadd N x₀ X, image_add_eq_vadd]

/-- Translation invariance of `Metric.seminormInradius` for `(fun x ↦ x₀ + x) '' X`. -/
@[grind =]
theorem seminormInradius_const_add (N : Seminorm ℝ E) (x₀ : E) (X : Set E) (c : E) :
    seminormInradius N ((fun x ↦ x₀ + x) '' X) (x₀ + c) = seminormInradius N X c := by
  rw [image_add_eq_vadd]; exact seminormInradius_vadd N x₀ X c

/-- Around any Chebyshev center `c`, the Chebyshev radius is the least nonnegative radius `ρ`
such that `X ⊆ seminormClosedBall N c ρ`. -/
theorem isLeast_closedBall_of_mem_chebyshevCenters (N : Seminorm ℝ E) {X : Set E} {c : E}
    (hc : c ∈ chebyshevCenters N X) :
    IsLeast {ρ : ℝ | 0 ≤ ρ ∧ X ⊆ seminormClosedBall N c ρ} (seminormChebyshevRadius N X) := by
  refine ⟨⟨seminormChebyshevRadius_nonneg N X, fun x hx ↦ ?_⟩, fun ρ ⟨hρ, hsub⟩ ↦ ?_⟩
  · rw [mem_seminormClosedBall, map_sub_rev]
    exact (mem_chebyshevCenters.1 hc) x hx
  · rcases X.eq_empty_or_nonempty with rfl | hX
    · simpa using hρ
    · refine (seminormChebyshevRadius_le_seminormEccentricity N X c).trans ?_
      exact seminormEccentricity_le N hX fun x hx ↦ by
        rw [map_sub_rev]; exact (mem_seminormClosedBall.1 (hsub hx))

end ConstAdd


/-- Pointwise translation of a matrix set `X₀ +ᵥ 𝓧` as `(fun X ↦ X₀ + X) '' 𝓧`. -/
theorem vadd_eq_image_add {p q : ℕ} (X₀ : Matrix (Fin p) (Fin q) ℝ)
    (𝓧 : Set (Matrix (Fin p) (Fin q) ℝ)) :
    X₀ +ᵥ 𝓧 = (fun X ↦ X₀ + X) '' 𝓧 := by
  ext Y
  simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add]

/-- Chebyshev radius of a compact matrix set as the infimum of enclosing ball radii. -/
theorem chebyshevRadius_eq_sInf_closedBall {p q : ℕ}
    (N : Seminorm ℝ (Matrix (Fin p) (Fin q) ℝ)) {𝓧 : Set (Matrix (Fin p) (Fin q) ℝ)}
    (hcomp : IsCompact 𝓧) :
    Metric.seminormChebyshevRadius N 𝓧 =
      sInf {ρ : ℝ | 0 ≤ ρ ∧ ∃ C : Matrix (Fin p) (Fin q) ℝ, 𝓧 ⊆ Metric.seminormClosedBall N C ρ} :=
  Metric.seminormChebyshevRadius_eq_sInf_closedBall N hcomp

/-- Around any Chebyshev center `C`, the Chebyshev radius equals the infimum of enclosing ball
radii centered at `C`. -/
theorem chebyshevRadius_eq_sInf_closedBall_of_mem {p q : ℕ}
    (N : Seminorm ℝ (Matrix (Fin p) (Fin q) ℝ)) {𝓧 : Set (Matrix (Fin p) (Fin q) ℝ)}
    {C : Matrix (Fin p) (Fin q) ℝ} (hC : C ∈ Metric.chebyshevCenters N 𝓧) :
    Metric.seminormChebyshevRadius N 𝓧 =
      sInf {ρ : ℝ | 0 ≤ ρ ∧ 𝓧 ⊆ Metric.seminormClosedBall N C ρ} :=
  (isLeast_closedBall_of_mem_chebyshevCenters N hC).csInf_eq.symm

/-- Diameter and Chebyshev radius bounds for compact sets of real `p × q` matrices:
`(1 / 2) * diam 𝓧 ≤ rad 𝓧 ≤ diam 𝓧`. -/
theorem prop_chebuniq_a {p q : ℕ} (N : Seminorm ℝ (Matrix (Fin p) (Fin q) ℝ))
    {𝓧 : Set (Matrix (Fin p) (Fin q) ℝ)} (hcomp : IsCompact 𝓧) :
    (1 / 2 : ℝ) * Metric.seminormDiam N 𝓧 ≤ Metric.seminormChebyshevRadius N 𝓧 ∧
      Metric.seminormChebyshevRadius N 𝓧 ≤ Metric.seminormDiam N 𝓧 :=
  ⟨Metric.seminormDiam_le_two_mul_seminormChebyshevRadius N hcomp,
    Metric.seminormChebyshevRadius_le_seminormDiam N hcomp⟩

/-- Every nonempty compact set of real `p × q` matrices admits a Chebyshev center for any
positive-definite seminorm. -/
theorem chebyshevCenters_nonempty {p q : ℕ} (N : Seminorm ℝ (Matrix (Fin p) (Fin q) ℝ))
    (hN : ∀ X, N X = 0 → X = 0) {𝓧 : Set (Matrix (Fin p) (Fin q) ℝ)} (hX : 𝓧.Nonempty)
    (hcomp : IsCompact 𝓧) : (Metric.chebyshevCenters N 𝓧).Nonempty :=
  Metric.chebyshevCenters_nonempty N hN hX hcomp

/-- For a positive-definite seminorm on real `p × q` matrices (`p, q ≥ 1`) and a nonempty compact
set `𝓧`, the set of Chebyshev centers is compact, convex, and has empty interior. -/
theorem prop_chebuniq_b {p q : ℕ} [NeZero p] [NeZero q]
    (N : Seminorm ℝ (Matrix (Fin p) (Fin q) ℝ)) (hN : ∀ X, N X = 0 → X = 0)
    {𝓧 : Set (Matrix (Fin p) (Fin q) ℝ)} (hX : 𝓧.Nonempty) (hcomp : IsCompact 𝓧) :
    IsCompact (Metric.chebyshevCenters N 𝓧) ∧
      Convex ℝ (Metric.chebyshevCenters N 𝓧) ∧
      interior (Metric.chebyshevCenters N 𝓧) = ∅ := by
  have hnt : Nontrivial (Matrix (Fin p) (Fin q) ℝ) :=
    ⟨⟨Matrix.single 0 0 1, 0, fun h ↦ by simpa using congrFun (congrFun h 0) 0⟩⟩
  exact ⟨Metric.isCompact_chebyshevCenters N hN hX, Metric.convex_chebyshevCenters N 𝓧,
    Metric.interior_chebyshevCenters_eq_empty N hN hX hcomp⟩

/-- Translation invariance of diameter and Chebyshev radius and equivariance of Chebyshev centers
on `Matrix (Fin p) (Fin q) ℝ` in image-addition form. -/
theorem prop_chebuniq_c {p q : ℕ} (N : Seminorm ℝ (Matrix (Fin p) (Fin q) ℝ))
    (X₀ : Matrix (Fin p) (Fin q) ℝ) (𝓧 : Set (Matrix (Fin p) (Fin q) ℝ)) :
    Metric.seminormDiam N ((fun X ↦ X₀ + X) '' 𝓧) = Metric.seminormDiam N 𝓧 ∧
      Metric.seminormChebyshevRadius N ((fun X ↦ X₀ + X) '' 𝓧) =
        Metric.seminormChebyshevRadius N 𝓧 ∧
      Metric.chebyshevCenters N ((fun X ↦ X₀ + X) '' 𝓧) =
        (fun C ↦ X₀ + C) '' Metric.chebyshevCenters N 𝓧 :=
  ⟨seminormDiam_const_add N X₀ 𝓧, chebyshevRadius_const_add N X₀ 𝓧,
    chebyshevCenters_const_add N X₀ 𝓧⟩

/-- Translation invariance of diameter and Chebyshev radius and equivariance of Chebyshev centers
on `Matrix (Fin p) (Fin q) ℝ` in `vadd` form. -/
theorem prop_chebuniq_c_vadd {p q : ℕ} (N : Seminorm ℝ (Matrix (Fin p) (Fin q) ℝ))
    (X₀ : Matrix (Fin p) (Fin q) ℝ) (𝓧 : Set (Matrix (Fin p) (Fin q) ℝ)) :
    Metric.seminormDiam N (X₀ +ᵥ 𝓧) = Metric.seminormDiam N 𝓧 ∧
      Metric.seminormChebyshevRadius N (X₀ +ᵥ 𝓧) = Metric.seminormChebyshevRadius N 𝓧 ∧
      Metric.chebyshevCenters N (X₀ +ᵥ 𝓧) = X₀ +ᵥ Metric.chebyshevCenters N 𝓧 :=
  ⟨Metric.seminormDiam_vadd N X₀ 𝓧, Metric.seminormChebyshevRadius_vadd N X₀ 𝓧,
    Metric.chebyshevCenters_vadd N X₀ 𝓧⟩

/-- Subsingleton property of Chebyshev centers for an essentially strictly convex matrix norm. -/
theorem chebyshevCenters_subsingleton {p q : ℕ}
    (N : Seminorm ℝ (Matrix (Fin p) (Fin q) ℝ)) (hN : ∀ X, N X = 0 → X = 0)
    (hESC : N.IsEssentiallyStrictlyConvex) {𝓧 : Set (Matrix (Fin p) (Fin q) ℝ)}
    (hX : 𝓧.Nonempty) (hcomp : IsCompact 𝓧) :
    (Metric.chebyshevCenters N 𝓧).Subsingleton :=
  Metric.chebyshevCenters_subsingleton_of_isEssentiallyStrictlyConvex N hN hESC hX hcomp

/-- Uniqueness of the Chebyshev center of a nonempty compact matrix set for an essentially
strictly convex positive-definite matrix seminorm. -/
theorem prop_chebuniq_d {p q : ℕ} (N : Seminorm ℝ (Matrix (Fin p) (Fin q) ℝ))
    (hN : ∀ X, N X = 0 → X = 0) (hESC : N.IsEssentiallyStrictlyConvex)
    {𝓧 : Set (Matrix (Fin p) (Fin q) ℝ)} (hX : 𝓧.Nonempty) (hcomp : IsCompact 𝓧) :
    ∃! C : Matrix (Fin p) (Fin q) ℝ, C ∈ Metric.chebyshevCenters N 𝓧 :=
  Metric.existsUnique_chebyshevCenters_of_isEssentiallyStrictlyConvex N hN hESC hX hcomp


/-! ### 2. Matrix Symmetric Gauges, Normalization, and Standard Matrix Norms -/

/-- Canonical index equivalence identifying the gauge dimension
`min (finrank ℝ (EuclideanSpace ℝ (Fin q))) (finrank ℝ (EuclideanSpace ℝ (Fin p)))` with
`min p q`. -/
def minDimEquiv (p q : ℕ) :
    Fin (min (finrank ℝ (EuclideanSpace ℝ (Fin q))) (finrank ℝ (EuclideanSpace ℝ (Fin p)))) ≃
      Fin (min p q) :=
  finCongr (by rw [finrank_euclideanSpace, finrank_euclideanSpace, Fintype.card_fin,
    Fintype.card_fin, min_comm])

/-- Coercion of `minDimEquiv p q i` to `ℕ` equals `(i : ℕ)`. -/
@[simp, grind =]
theorem minDimEquiv_apply (p q : ℕ)
    (i : Fin (min (finrank ℝ (EuclideanSpace ℝ (Fin q)))
      (finrank ℝ (EuclideanSpace ℝ (Fin p))))) :
    ((minDimEquiv p q i : Fin (min p q)) : ℕ) = i := rfl

/-- Coercion of `(minDimEquiv p q).symm i` to `ℕ` equals `(i : ℕ)`. -/
@[simp, grind =]
theorem minDimEquiv_symm_apply (p q : ℕ) (i : Fin (min p q)) :
    (((minDimEquiv p q).symm i : Fin (min (finrank ℝ (EuclideanSpace ℝ (Fin q)))
      (finrank ℝ (EuclideanSpace ℝ (Fin p))))) : ℕ) = i := rfl

/-- Transposing a real matrix preserves the singular values of its induced Euclidean linear map. -/
@[simp, grind =]
theorem singularValues_toEuclideanLin_transpose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    Aᵀ.toEuclideanLin.singularValues = A.toEuclideanLin.singularValues := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]


section MatrixGauge

variable {p q : ℕ}
  (N : UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin p)))

/-- Reindexed symmetric gauge of a unitarily invariant seminorm on `EuclideanSpace ℝ (Fin q) →ₗ
EuclideanSpace ℝ (Fin p)`, living directly on `Fin (min p q) → ℝ`. -/
def matrixGauge : Seminorm ℝ (Fin (min p q) → ℝ) :=
  N.gauge.comp (LinearMap.funLeft ℝ ℝ (minDimEquiv p q))

/-- Definitional expansion of `matrixGauge`. -/
theorem matrixGauge_def :
    matrixGauge N = N.gauge.comp (LinearMap.funLeft ℝ ℝ (minDimEquiv p q)) := rfl

/-- Evaluation of `matrixGauge` at a vector in
`Fin (min p q) → ℝ`. -/
@[simp, grind =]
theorem matrixGauge_apply (x : Fin (min p q) → ℝ) :
    matrixGauge N x = N.gauge (x ∘ minDimEquiv p q) := rfl

/-- The matrix gauge `matrixGauge N` is a symmetric gauge on `Fin (min p q) → ℝ`. -/
theorem isSymmetricGauge_matrixGauge : (matrixGauge N).IsSymmetricGauge :=
  N.isSymmetricGauge_gauge.comp_funLeft (minDimEquiv p q)

/-- Evaluating `N.toMatrixSeminorm A` via `matrixGauge N` on the `min p q` singular values of
`A`. -/
theorem toMatrixSeminorm_eq_matrixGauge_singularValues (A : Matrix (Fin p) (Fin q) ℝ) :
    N.toMatrixSeminorm A =
      matrixGauge N (fun i : Fin (min p q) ↦ A.toEuclideanLin.singularValues i) := by
  rw [toMatrixSeminorm_apply, N.map_eq_gauge_singularValues, matrixGauge_apply]
  congr 1

/-- Definiteness of `N.toMatrixSeminorm` is equivalent to definiteness of `matrixGauge N`. -/
theorem toMatrixSeminorm_eq_zero_iff_matrixGauge :
    (∀ A : Matrix (Fin p) (Fin q) ℝ, N.toMatrixSeminorm A = 0 → A = 0) ↔
      (∀ x : Fin (min p q) → ℝ, matrixGauge N x = 0 → x = 0) := by
  have heq : (∀ A : Matrix (Fin p) (Fin q) ℝ, N.toMatrixSeminorm A = 0 → A = 0) ↔
      (∀ T : EuclideanSpace ℝ (Fin q) →ₗ[ℝ] EuclideanSpace ℝ (Fin p), N T = 0 → T = 0) := by
    let e := Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin p) (n := Fin q)
    refine ⟨fun h T hT ↦ ?_, fun h A hA ↦ e.injective ?_⟩
    · have h0 := h (e.symm T) (by simpa [e, toMatrixSeminorm_apply] using hT)
      rw [← e.apply_symm_apply T, h0, map_zero]
    · rw [map_zero]; exact h A.toEuclideanLin (by simpa [toMatrixSeminorm_apply] using hA)
  rw [heq, N.eq_zero_iff_gauge]
  let equiv := minDimEquiv p q
  refine ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · have hy0 := h (x ∘ equiv) (by simpa [matrixGauge_apply, equiv] using hx)
    ext i; simpa [equiv] using congrFun hy0 (equiv.symm i)
  · have hcomp : (y ∘ equiv.symm) ∘ equiv = y := by
      ext j
      simp [equiv]
    have hx0 := h (y ∘ equiv.symm) (by rw [matrixGauge_apply, hcomp]; exact hy)
    ext j; simpa [equiv] using congrFun hx0 (equiv j)

/-- Zero characterization of `matrixGauge N` for a definite matrix norm `N`. -/
theorem matrixGauge_eq_zero_iff
    (hN : ∀ A : Matrix (Fin p) (Fin q) ℝ, N.toMatrixSeminorm A = 0 → A = 0)
    (x : Fin (min p q) → ℝ) : matrixGauge N x = 0 ↔ x = 0 :=
  ⟨((toMatrixSeminorm_eq_zero_iff_matrixGauge N).1 hN) x, fun hx ↦ hx ▸ map_zero (matrixGauge N)⟩

/-- Positivity of `matrixGauge N (Pi.single 0 1)` when `0 < min p q` and `N.toMatrixSeminorm` is
definite. -/
theorem matrixGauge_pos_single_zero [NeZero (min p q)]
    (hN : ∀ A : Matrix (Fin p) (Fin q) ℝ, N.toMatrixSeminorm A = 0 → A = 0) :
    0 < matrixGauge N (Pi.single 0 1) :=
  (isSymmetricGauge_matrixGauge N).pos_single_zero
    ((toMatrixSeminorm_eq_zero_iff_matrixGauge N).1 hN)

/-- Positivity of `matrixGauge N (Pi.single ⟨0, ...⟩ 1)` when `p, q ≥ 1` and
`N.toMatrixSeminorm` is definite. -/
theorem matrixGauge_pos_single_zero_of_neZero [NeZero p] [NeZero q]
    (hN : ∀ A : Matrix (Fin p) (Fin q) ℝ, N.toMatrixSeminorm A = 0 → A = 0) :
    0 < matrixGauge N (Pi.single ⟨0, lt_min (NeZero.pos p) (NeZero.pos q)⟩ 1) := by
  have : NeZero (min p q) := ⟨(lt_min (NeZero.pos p) (NeZero.pos q)).ne'⟩
  exact matrixGauge_pos_single_zero N hN

/-- Uniqueness of the symmetric gauge on `Fin (min p q) → ℝ` representing `N.toMatrixSeminorm`. -/
theorem matrixGauge_eq_of_forall_map_eq {g : Seminorm ℝ (Fin (min p q) → ℝ)}
    (hg : g.IsSymmetricGauge)
    (h : ∀ A : Matrix (Fin p) (Fin q) ℝ,
      N.toMatrixSeminorm A = g (fun i : Fin (min p q) ↦ A.toEuclideanLin.singularValues i)) :
    matrixGauge N = g := by
  let g' : Seminorm ℝ (Fin (min (finrank ℝ (EuclideanSpace ℝ (Fin q)))
      (finrank ℝ (EuclideanSpace ℝ (Fin p)))) → ℝ) :=
    g.comp (LinearMap.funLeft ℝ ℝ (minDimEquiv p q).symm)
  have hg' : g'.IsSymmetricGauge := hg.comp_funLeft (minDimEquiv p q).symm
  have hN' : N.gauge = g' := N.gauge_eq_of_forall_map_eq hg' fun T ↦ by
    let A : Matrix (Fin p) (Fin q) ℝ := Matrix.toEuclideanLin.symm T
    have hAT : A.toEuclideanLin = T := Matrix.toEuclideanLin.apply_symm_apply T
    have hval := h A
    rw [toMatrixSeminorm_apply, hAT] at hval
    rw [hval, Seminorm.comp_apply]
    congr 1
  ext x
  rw [matrixGauge_apply, hN', Seminorm.comp_apply]
  congr 1

end MatrixGauge

section StandardGauges

/-- Symmetric gauge of the Schatten `r`-norm on `p × q` real matrices is the `ℓʳ` norm on
`Fin (min p q) → ℝ`. -/
theorem matrixGauge_schatten (p q : ℕ) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    matrixGauge (schatten ℝ (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin p)) r) =
      (normSeminorm ℝ (PiLp r fun _ : Fin (min p q) ↦ ℝ)).comp
        (WithLp.linearEquiv r ℝ (Fin (min p q) → ℝ)).symm.toLinearMap := by
  let g : Seminorm ℝ (Fin (min p q) → ℝ) :=
    (normSeminorm ℝ (PiLp r fun _ : Fin (min p q) ↦ ℝ)).comp
      (WithLp.linearEquiv r ℝ (Fin (min p q) → ℝ)).symm.toLinearMap
  have hg : g.IsSymmetricGauge := Seminorm.isSymmetricGauge_piLp r
  refine matrixGauge_eq_of_forall_map_eq _ hg fun A ↦ ?_
  rw [toMatrixSeminorm_apply]
  let T := A.toEuclideanLin
  change schatten ℝ (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin p)) r T =
    ‖WithLp.toLp r fun i : Fin (min p q) ↦ T.singularValues i‖
  have hvan (i : ℕ) (hi : min p q ≤ i) : T.singularValues i = 0 := by
    rcases min_le_iff.mp hi with hp | hq
    · exact T.singularValues_of_finrank_le_right (by simpa [finrank_euclideanSpace] using hp)
    · exact T.singularValues_of_finrank_le (by simpa [finrank_euclideanSpace] using hq)
  rcases eq_or_ne r ∞ with rfl | hr
  · rw [schatten_top, opNorm_apply, T.norm_toContinuousLinearMap_eq_singularValues_zero]
    rcases Nat.eq_zero_or_pos (min p q) with hmin | hmin
    · have h0 := hvan 0 (by omega)
      have : IsEmpty (Fin (min p q)) := by rw [hmin]; exact Fin.isEmpty
      rw [h0, Subsingleton.elim (WithLp.toLp ∞ _) 0, norm_zero]
    · rw [PiLp.norm_toLp]
      refine le_antisymm ?_ ?_
      · refine le_trans ?_ (norm_le_pi_norm (fun i : Fin (min p q) ↦ T.singularValues i) ⟨0, hmin⟩)
        simp [Real.norm_of_nonneg (T.singularValues_nonneg 0)]
      · rw [pi_norm_le_iff_of_nonneg (T.singularValues_nonneg 0)]
        intro i
        rw [Real.norm_of_nonneg (T.singularValues_nonneg _)]
        exact T.singularValues_antitone (Nat.zero_le _)
  · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hr
    rw [schatten_apply_of_ne_top r hr, PiLp.norm_eq_sum hr_pos]
    congr 1
    simp only [Real.norm_of_nonneg (T.singularValues_nonneg _)]
    rw [← T.sum_fin_singularValues (· ^ r.toReal) (Real.zero_rpow hr_pos.ne')]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ T.singularValues i ^ r.toReal),
      Fin.sum_univ_eq_sum_range (fun i ↦ T.singularValues i ^ r.toReal)]
    rw [finrank_euclideanSpace, Fintype.card_fin]
    exact (Finset.sum_subset (Finset.range_subset_range.mpr (min_le_right p q)) fun j _ hj ↦ by
      have hj' : min p q ≤ j := by
        by_contra hlt
        exact hj (Finset.mem_range.mpr (Nat.lt_of_not_le hlt))
      rw [hvan j hj', Real.zero_rpow hr_pos.ne']).symm

/-- Evaluation of `matrixGauge (schatten ... r)` at `x : Fin (min p q) → ℝ`. -/
theorem matrixGauge_schatten_apply (p q : ℕ) (r : ℝ≥0∞) [Fact (1 ≤ r)] (x : Fin (min p q) → ℝ) :
    matrixGauge (schatten ℝ (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin p)) r) x =
      ‖WithLp.toLp r x‖ := by
  rw [matrixGauge_schatten]
  rfl

/-- Symmetric gauge of the spectral norm on `p × q` real matrices is the `ℓ∞` norm on
`Fin (min p q) → ℝ`. -/
theorem matrixGauge_opNorm (p q : ℕ) :
    matrixGauge (opNorm ℝ (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin p))) =
      normSeminorm ℝ (Fin (min p q) → ℝ) := by
  ext x
  rw [← schatten_top, matrixGauge_schatten_apply, PiLp.norm_toLp]
  rfl

/-- Symmetric gauge of the Frobenius norm on `p × q` real matrices is the Euclidean norm on
`Fin (min p q) → ℝ`. -/
theorem matrixGauge_frobenius (p q : ℕ) :
    matrixGauge (frobenius ℝ (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin p))) =
      (normSeminorm ℝ (EuclideanSpace ℝ (Fin (min p q)))).comp
        (WithLp.linearEquiv 2 ℝ (Fin (min p q) → ℝ)).symm.toLinearMap := by
  rw [← schatten_two, matrixGauge_schatten]

/-- Evaluation of `matrixGauge (frobenius ...)` as `√(∑ i, x i ^ 2)`. -/
theorem matrixGauge_frobenius_apply (p q : ℕ) (x : Fin (min p q) → ℝ) :
    matrixGauge (frobenius ℝ (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin p))) x =
      √(∑ i : Fin (min p q), x i ^ 2) := by
  rw [← schatten_two, matrixGauge_schatten_apply, PiLp.norm_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- Evaluation of `matrixGauge (nuclear ...)` as `∑ i, |x i|`. -/
theorem matrixGauge_nuclear_apply (p q : ℕ) (x : Fin (min p q) → ℝ) :
    matrixGauge (nuclear ℝ (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin p))) x =
      ∑ i : Fin (min p q), |x i| := by
  rw [← schatten_one, matrixGauge_schatten_apply, PiLp.norm_eq_sum (p := (1 : ℝ≥0∞)) (by simp)]
  simp [Real.norm_eq_abs]

end StandardGauges

section Normalization

private lemma singularValues_rankOne_stdBasis {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (hdim : 0 < min (finrank 𝕜 E) (finrank 𝕜 F)) (k : ℕ) :
    ((InnerProductSpace.rankOne 𝕜
        (stdOrthonormalBasis 𝕜 F ⟨0, hdim.trans_le (min_le_right _ _)⟩)
        (stdOrthonormalBasis 𝕜 E ⟨0, hdim.trans_le (min_le_left _ _)⟩)).toLinearMap).singularValues
      k = if k = 0 then 1 else 0 := by
  let e := stdOrthonormalBasis 𝕜 E
  let f := stdOrthonormalBasis 𝕜 F
  let hE : 0 < finrank 𝕜 E := hdim.trans_le (min_le_left _ _)
  let iE : Fin (finrank 𝕜 E) := ⟨0, hE⟩
  let iF : Fin (finrank 𝕜 F) := ⟨0, hdim.trans_le (min_le_right _ _)⟩
  let R : E →ₗ[𝕜] F := (InnerProductSpace.rankOne 𝕜 (f iF) (e iE)).toLinearMap
  let d : Fin (finrank 𝕜 E) → 𝕜 := Pi.single iE (1 : 𝕜)
  let D : E →ₗ[𝕜] E := Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal d)
  have hnorm : ∀ z : E, ‖R z‖ = ‖D z‖ := fun z ↦ by
    have hRz : ‖R z‖ = ‖⟪e iE, z⟫_𝕜‖ := by
      simp [R, InnerProductSpace.rankOne_apply, norm_smul, f.orthonormal.1 iF]
    have hDz : D z = ⟪e iE, z⟫_𝕜 • e iE := by
      have hrepr : z = ∑ j : Fin (finrank 𝕜 E), ⟪e j, z⟫_𝕜 • e j := (e.sum_repr' z).symm
      conv_lhs => rw [hrepr]
      simp only [D, map_sum, map_smul, Matrix.toLin_diagonal_apply_self]
      rw [Finset.sum_eq_single iE (fun j _ hj ↦ by simp [d, Pi.single_eq_of_ne hj]) (by simp)]
      simp [d]
    rw [hRz, hDz, norm_smul, e.orthonormal.1 iE, mul_one]
  have hsing := LinearMap.singularValues_eq_of_norm_apply_eq hnorm
  rcases lt_or_ge k (finrank 𝕜 E) with hk | hk
  · let σ : Equiv.Perm (Fin (finrank 𝕜 E)) := Equiv.refl _
    have hanti : Antitone fun j : Fin (finrank 𝕜 E) ↦ ‖d (σ j)‖ := by
      intro a b hab
      change ‖d b‖ ≤ ‖d a‖
      rcases eq_or_ne b iE with rfl | hb
      · have ha0 : a = iE := Fin.ext (Nat.eq_zero_of_le_zero hab)
        simp [ha0]
      · simp [d, Pi.single_eq_of_ne hb, norm_nonneg]
    have hd := Matrix.singularValues_toLin_diagonal e d σ hanti ⟨k, hk⟩
    rw [hsing, hd]
    change ‖d ⟨k, hk⟩‖ = if k = 0 then 1 else 0
    by_cases hk0 : k = 0
    · subst hk0; simp [d, iE]
    · have hne : (⟨k, hk⟩ : Fin (finrank 𝕜 E)) ≠ iE := fun h ↦ hk0 (congrArg Fin.val h)
      simp [d, hk0, hne]
  · have hkne : k ≠ 0 := by omega
    rw [R.singularValues_of_finrank_le hk]; simp [hkne]

private lemma gauge_first_eq_rankOne {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (N : UnitarilyInvariantSeminorm 𝕜 E F) (hdim : 0 < min (finrank 𝕜 E) (finrank 𝕜 F)) :
    N.gauge (fun i ↦ if i.1 = 0 then 1 else 0) =
      N (InnerProductSpace.rankOne 𝕜
        (stdOrthonormalBasis 𝕜 F ⟨0, hdim.trans_le (min_le_right _ _)⟩)
        (stdOrthonormalBasis 𝕜 E ⟨0, hdim.trans_le (min_le_left _ _)⟩)).toLinearMap := by
  let v := stdOrthonormalBasis 𝕜 E ∘ Fin.castLE (min_le_left (finrank 𝕜 E) (finrank 𝕜 F))
  let w := stdOrthonormalBasis 𝕜 F ∘ Fin.castLE (min_le_right (finrank 𝕜 E) (finrank 𝕜 F))
  have hv : Orthonormal 𝕜 v := (stdOrthonormalBasis 𝕜 E).orthonormal.comp _ (Fin.castLE_injective _)
  have hw : Orthonormal 𝕜 w := (stdOrthonormalBasis 𝕜 F).orthonormal.comp _ (Fin.castLE_injective _)
  rw [gauge_apply _ hv hw]
  congr 1
  rw [Finset.sum_eq_single (⟨0, hdim⟩ : Fin (min (finrank 𝕜 E) (finrank 𝕜 F)))]
  · simp [v, w]
  · intro j _ hj; have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h); simp [hj0]
  · intro hi; exact absurd (Finset.mem_univ _) hi

/-- A unitarily invariant seminorm `N` is *normalized* if `0 < min (dim E) (dim F)` and its
symmetric gauge evaluates to `1` on the first standard basis vector `e₁`. -/
def IsNormalized {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (N : UnitarilyInvariantSeminorm 𝕜 E F) : Prop :=
  0 < min (finrank 𝕜 E) (finrank 𝕜 F) ∧
    N.gauge (fun i ↦ if i.1 = 0 then 1 else 0) = 1

/-- Definitional expansion of `IsNormalized`. -/
theorem isNormalized_def {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (N : UnitarilyInvariantSeminorm 𝕜 E F) :
    IsNormalized N ↔
      0 < min (finrank 𝕜 E) (finrank 𝕜 F) ∧ N.gauge (fun i ↦ if i.1 = 0 then 1 else 0) = 1 :=
  Iff.rfl

/-- Characterization of `IsNormalized` using `N.gauge (Pi.single 0 1) = 1` when
`0 < min (dim E) (dim F)`. -/
theorem isNormalized_iff_gauge_single_zero {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (N : UnitarilyInvariantSeminorm 𝕜 E F) [NeZero (min (finrank 𝕜 E) (finrank 𝕜 F))] :
    IsNormalized N ↔ N.gauge (Pi.single 0 1) = 1 := by
  have hdim : 0 < min (finrank 𝕜 E) (finrank 𝕜 F) :=
    NeZero.pos (min (finrank 𝕜 E) (finrank 𝕜 F))
  have hsingle : (fun i : Fin (min (finrank 𝕜 E) (finrank 𝕜 F)) ↦
      if i.1 = 0 then (1 : ℝ) else 0) = Pi.single 0 1 := by
    ext i
    by_cases hi : i.1 = 0
    · have hi0 : i = 0 := Fin.ext hi
      simp [hi0]
    · have hi0 : i ≠ 0 := fun h ↦ hi (congrArg Fin.val h)
      simp [hi, hi0]
  rw [isNormalized_def, hsingle]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hdim, h⟩⟩

/-- Matrix characterization of `IsNormalized` using `matrixGauge N (Pi.single 0 1) = 1` when
`[NeZero (min p q)]`. -/
theorem isNormalized_iff_matrixGauge_single_zero' {p q : ℕ} [NeZero (min p q)]
    (N : UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin p))) :
    IsNormalized N ↔ matrixGauge N (Pi.single 0 1) = 1 := by
  have hdim : 0 < min (finrank ℝ (EuclideanSpace ℝ (Fin q)))
      (finrank ℝ (EuclideanSpace ℝ (Fin p))) := by
    rw [finrank_euclideanSpace, finrank_euclideanSpace, Fintype.card_fin, Fintype.card_fin,
      min_comm]
    exact NeZero.pos (min p q)
  have hsingle : (fun i : Fin (min (finrank ℝ (EuclideanSpace ℝ (Fin q)))
      (finrank ℝ (EuclideanSpace ℝ (Fin p)))) ↦ if i.1 = 0 then (1 : ℝ) else 0) =
      (Pi.single 0 (1 : ℝ) : Fin (min p q) → ℝ) ∘ minDimEquiv p q := by
    ext i
    by_cases hi : i.1 = 0
    · have hi0 : minDimEquiv p q i = 0 := Fin.ext (by simp [hi])
      simp [hi, hi0]
    · have hi0 : minDimEquiv p q i ≠ 0 := fun h ↦ hi (by simpa using congrArg Fin.val h)
      simp [hi, hi0]
  rw [isNormalized_def, matrixGauge_apply, ← hsingle]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hdim, h⟩⟩

/-- Matrix characterization of `IsNormalized` using `matrixGauge N` at the `0`-th unit vector
for `p, q ≥ 1`. -/
theorem isNormalized_iff_matrixGauge_single_zero {p q : ℕ} [NeZero p] [NeZero q]
    (N : UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin p))) :
    IsNormalized N ↔
      matrixGauge N (Pi.single ⟨0, lt_min (NeZero.pos p) (NeZero.pos q)⟩ 1) = 1 := by
  have : NeZero (min p q) := ⟨(lt_min (NeZero.pos p) (NeZero.pos q)).ne'⟩
  exact isNormalized_iff_matrixGauge_single_zero' N

/-- Extracting `0 < min (dim E) (dim F)` from `IsNormalized`. -/
theorem IsNormalized.pos_min_finrank {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {N : UnitarilyInvariantSeminorm 𝕜 E F} (hN : IsNormalized N) :
    0 < min (finrank 𝕜 E) (finrank 𝕜 F) :=
  hN.1

/-- Extracting `matrixGauge N (Pi.single 0 1) = 1` from `IsNormalized` when `[NeZero (min p q)]`. -/
theorem IsNormalized.matrixGauge_single_zero' {p q : ℕ} [NeZero (min p q)]
    {N : UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin p))}
    (hN : IsNormalized N) : matrixGauge N (Pi.single 0 1) = 1 :=
  (isNormalized_iff_matrixGauge_single_zero' N).1 hN

/-- Extracting `matrixGauge N (Pi.single ⟨0, ...⟩ 1) = 1` from `IsNormalized` for `p, q ≥ 1`. -/
theorem IsNormalized.matrixGauge_single_zero {p q : ℕ} [NeZero p] [NeZero q]
    {N : UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin p))}
    (hN : IsNormalized N) :
    matrixGauge N (Pi.single ⟨0, lt_min (NeZero.pos p) (NeZero.pos q)⟩ 1) = 1 :=
  (isNormalized_iff_matrixGauge_single_zero N).1 hN

/-- Every normalized unitarily invariant seminorm is positive definite (faithful). -/
theorem IsNormalized.forall_eq_zero {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {N : UnitarilyInvariantSeminorm 𝕜 E F} (hN : IsNormalized N) :
    ∀ A : E →ₗ[𝕜] F, N A = 0 → A = 0 := by
  let R := (InnerProductSpace.rankOne 𝕜
    (stdOrthonormalBasis 𝕜 F ⟨0, hN.1.trans_le (min_le_right _ _)⟩)
    (stdOrthonormalBasis 𝕜 E ⟨0, hN.1.trans_le (min_le_left _ _)⟩)).toLinearMap
  have hR : N R = 1 := (gauge_first_eq_rankOne N hN.1).symm.trans hN.2
  exact N.forall_eq_zero_of_ne_zero ⟨R, by rw [hR]; exact one_ne_zero⟩

/-- Every Schatten `r`-seminorm (`1 ≤ r ≤ ∞`) is normalized whenever `0 < min (dim E) (dim F)`. -/
theorem isNormalized_schatten {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (r : ℝ≥0∞) [Fact (1 ≤ r)] (hdim : 0 < min (finrank 𝕜 E) (finrank 𝕜 F)) :
    IsNormalized (schatten 𝕜 E F r) := by
  refine ⟨hdim, (gauge_first_eq_rankOne _ hdim).trans ?_⟩
  let R : E →ₗ[𝕜] F := (InnerProductSpace.rankOne 𝕜
    (stdOrthonormalBasis 𝕜 F ⟨0, hdim.trans_le (min_le_right _ _)⟩)
    (stdOrthonormalBasis 𝕜 E ⟨0, hdim.trans_le (min_le_left _ _)⟩)).toLinearMap
  obtain rfl | hr := eq_or_ne r ∞
  · rw [schatten_top, opNorm_apply, R.norm_toContinuousLinearMap_eq_singularValues_zero]
    exact singularValues_rankOne_stdBasis hdim 0
  · rw [schatten_apply_of_ne_top r hr]
    have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hr
    have hsum : (R.singularValues.sum fun _ s ↦ s ^ r.toReal) = 1 := by
      rw [← R.sum_fin_singularValues (· ^ r.toReal) (Real.zero_rpow hr_pos.ne')]
      have hE : 0 < finrank 𝕜 E := hdim.trans_le (min_le_left _ _)
      rw [Finset.sum_eq_single (⟨0, hE⟩ : Fin (finrank 𝕜 E))]
      · have hsv0 := singularValues_rankOne_stdBasis hdim 0
        change R.singularValues 0 = _ at hsv0; simp [hsv0]
      · intro j _ hj
        have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
        have hsvj := singularValues_rankOne_stdBasis hdim j.1
        change R.singularValues j.1 = _ at hsvj; simp [hsvj, hj0, Real.zero_rpow hr_pos.ne']
      · intro hi; exact absurd (Finset.mem_univ _) hi
    rw [hsum, Real.one_rpow]

/-- The operator norm is normalized whenever `0 < min (dim E) (dim F)`. -/
theorem isNormalized_opNorm {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (hdim : 0 < min (finrank 𝕜 E) (finrank 𝕜 F)) : IsNormalized (opNorm 𝕜 E F) := by
  simpa only [schatten_top] using isNormalized_schatten ∞ hdim

/-- The Frobenius norm is normalized whenever `0 < min (dim E) (dim F)`. -/
theorem isNormalized_frobenius {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (hdim : 0 < min (finrank 𝕜 E) (finrank 𝕜 F)) : IsNormalized (frobenius 𝕜 E F) := by
  simpa only [schatten_two] using isNormalized_schatten 2 hdim

/-- The nuclear norm is normalized whenever `0 < min (dim E) (dim F)`. -/
theorem isNormalized_nuclear {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (hdim : 0 < min (finrank 𝕜 E) (finrank 𝕜 F)) : IsNormalized (nuclear 𝕜 E F) := by
  simpa only [schatten_one] using isNormalized_schatten 1 hdim

/-- Every Ky Fan `k`-norm (`1 ≤ k`) is normalized whenever `0 < min (dim E) (dim F)`. -/
theorem isNormalized_kyFan {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {k : ℕ} (hk : 1 ≤ k) (hdim : 0 < min (finrank 𝕜 E) (finrank 𝕜 F)) :
    IsNormalized (kyFan 𝕜 E F k) := by
  refine ⟨hdim, (gauge_first_eq_rankOne _ hdim).trans ?_⟩
  rw [kyFan_apply, LinearMap.kyFanSum_def, Finset.sum_eq_single 0]
  · simpa using singularValues_rankOne_stdBasis hdim 0
  · intro j _ hj; simpa [hj] using singularValues_rankOne_stdBasis hdim j
  · intro h0; exact absurd (Finset.mem_range.mpr hk) h0

end Normalization


/-! ### Standard Real Matrix Seminorms -/

/-- The spectral (Euclidean operator) norm on `Matrix (Fin p) (Fin q) ℝ` as a `Seminorm`. -/
def opSeminorm (p q : ℕ) : Seminorm ℝ (Matrix (Fin p) (Fin q) ℝ) :=
  (TauCeti.UnitarilyInvariantSeminorm.opNorm ℝ
    (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin p))).toMatrixSeminorm

/-- Definitional expansion of `Matrix.opSeminorm`. -/
theorem opSeminorm_def (p q : ℕ) :
    opSeminorm p q = (TauCeti.UnitarilyInvariantSeminorm.opNorm ℝ
      (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin p))).toMatrixSeminorm := rfl

open scoped Matrix.Norms.L2Operator in
/-- `Matrix.opSeminorm p q A` coincides with the `Matrix.Norms.L2Operator` norm `‖A‖`. -/
@[simp, grind =]
theorem opSeminorm_apply {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    opSeminorm p q A = ‖A‖ := by
  rw [opSeminorm_def, TauCeti.UnitarilyInvariantSeminorm.toMatrixSeminorm_apply,
    TauCeti.UnitarilyInvariantSeminorm.opNorm_apply, Matrix.l2_opNorm_def, LinearEquiv.trans_apply]

/-- `Matrix.opSeminorm p q` is positive definite. -/
theorem opSeminorm_eq_zero_iff {p q : ℕ} {A : Matrix (Fin p) (Fin q) ℝ} :
    opSeminorm p q A = 0 ↔ A = 0 := by
  open scoped Matrix.Norms.L2Operator in
  rw [opSeminorm_apply, norm_eq_zero]

/-- The Frobenius norm on `Matrix (Fin p) (Fin q) ℝ` as a `Seminorm`. -/
def frobeniusSeminorm (p q : ℕ) : Seminorm ℝ (Matrix (Fin p) (Fin q) ℝ) :=
  (TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
    (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin p))).toMatrixSeminorm

/-- Definitional expansion of `Matrix.frobeniusSeminorm`. -/
theorem frobeniusSeminorm_def (p q : ℕ) :
    frobeniusSeminorm p q = (TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
      (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin p))).toMatrixSeminorm := rfl

open scoped Matrix.Norms.Frobenius in
/-- `Matrix.frobeniusSeminorm p q A` coincides with the `Matrix.Norms.Frobenius` norm `‖A‖`. -/
@[simp, grind =]
theorem frobeniusSeminorm_apply {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    frobeniusSeminorm p q A = ‖A‖ := by
  rw [frobeniusSeminorm_def, TauCeti.UnitarilyInvariantSeminorm.toMatrixSeminorm_apply]
  simpa only [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin] using
    (LinearMap.frobenius_norm_toMatrix (𝕜 := ℝ) (A := A.toEuclideanLin)
      (EuclideanSpace.basisFun (Fin q) ℝ) (EuclideanSpace.basisFun (Fin p) ℝ)).symm

/-- `Matrix.frobeniusSeminorm p q` is positive definite. -/
theorem frobeniusSeminorm_eq_zero_iff {p q : ℕ} {A : Matrix (Fin p) (Fin q) ℝ} :
    frobeniusSeminorm p q A = 0 ↔ A = 0 := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobeniusSeminorm_apply, norm_eq_zero]

/-- The nuclear (trace) norm on `Matrix (Fin p) (Fin q) ℝ` as a `Seminorm`. -/
def nuclearSeminorm (p q : ℕ) : Seminorm ℝ (Matrix (Fin p) (Fin q) ℝ) :=
  (TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ
    (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin p))).toMatrixSeminorm

/-- Definitional expansion of `Matrix.nuclearSeminorm`. -/
theorem nuclearSeminorm_def (p q : ℕ) :
    nuclearSeminorm p q = (TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ
      (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin p))).toMatrixSeminorm := rfl

/-- `Matrix.nuclearSeminorm p q A` coincides with `Matrix.nuclearNorm A`. -/
@[simp, grind =]
theorem nuclearSeminorm_apply {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    nuclearSeminorm p q A = Matrix.nuclearNorm A := by
  rw [nuclearSeminorm_def, TauCeti.UnitarilyInvariantSeminorm.toMatrixSeminorm_apply,
    ← Matrix.nuclearNorm_def]

/-- `Matrix.nuclearSeminorm p q` is positive definite. -/
theorem nuclearSeminorm_eq_zero_iff {p q : ℕ} {A : Matrix (Fin p) (Fin q) ℝ} :
    nuclearSeminorm p q A = 0 ↔ A = 0 := by
  rw [nuclearSeminorm_apply, Matrix.nuclearNorm_eq_zero_iff]

/-- The Ky Fan `k`-norm on `Matrix (Fin p) (Fin q) ℝ` as a `Seminorm`. -/
def kyFanSeminorm (p q k : ℕ) : Seminorm ℝ (Matrix (Fin p) (Fin q) ℝ) :=
  (TauCeti.UnitarilyInvariantSeminorm.kyFan ℝ
    (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin p)) k).toMatrixSeminorm

/-- Definitional expansion of `Matrix.kyFanSeminorm`. -/
theorem kyFanSeminorm_def (p q k : ℕ) :
    kyFanSeminorm p q k = (TauCeti.UnitarilyInvariantSeminorm.kyFan ℝ
      (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin p)) k).toMatrixSeminorm := rfl

/-- Evaluation of `Matrix.kyFanSeminorm p q k` as the Ky Fan `k`-sum of singular values. -/
@[simp, grind =]
theorem kyFanSeminorm_apply {p q k : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    kyFanSeminorm p q k A = A.toEuclideanLin.kyFanSum k := by
  rw [kyFanSeminorm_def, TauCeti.UnitarilyInvariantSeminorm.toMatrixSeminorm_apply,
    TauCeti.UnitarilyInvariantSeminorm.kyFan_apply]

/-- For `1 ≤ k`, `Matrix.kyFanSeminorm p q k` is positive definite. -/
theorem kyFanSeminorm_eq_zero_iff {p q k : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin p) (Fin q) ℝ} :
    kyFanSeminorm p q k A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [kyFanSeminorm_apply] at h
  have h0 : A.toEuclideanLin.singularValues 0 ≤ 0 := by
    calc A.toEuclideanLin.singularValues 0
        = A.toEuclideanLin.kyFanSum 1 := by simp [LinearMap.kyFanSum_def]
      _ ≤ A.toEuclideanLin.kyFanSum k := A.toEuclideanLin.kyFanSum_mono hk
      _ = 0 := h
  have hsv0 : A.toEuclideanLin.singularValues 0 = 0 :=
    le_antisymm h0 (A.toEuclideanLin.singularValues_nonneg 0)
  have hclm : LinearMap.toContinuousLinearMap A.toEuclideanLin = 0 := by
    rw [← norm_eq_zero, A.toEuclideanLin.norm_toContinuousLinearMap_eq_singularValues_zero, hsv0]
  exact Matrix.toEuclideanLin.injective (by
    rw [map_zero]
    exact LinearMap.toContinuousLinearMap.map_eq_zero_iff.mp hclm)

/-- The Schatten `r`-norm (`1 ≤ r ≤ ∞`) on `Matrix (Fin p) (Fin q) ℝ` as a `Seminorm`. -/
def schattenSeminorm (p q : ℕ) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    Seminorm ℝ (Matrix (Fin p) (Fin q) ℝ) :=
  (TauCeti.UnitarilyInvariantSeminorm.schatten ℝ
    (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin p)) r).toMatrixSeminorm

/-- Definitional expansion of `Matrix.schattenSeminorm`. -/
theorem schattenSeminorm_def (p q : ℕ) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    schattenSeminorm p q r = (TauCeti.UnitarilyInvariantSeminorm.schatten ℝ
      (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin p)) r).toMatrixSeminorm := rfl

/-- Evaluation of `Matrix.schattenSeminorm p q r` in terms of
`TauCeti.UnitarilyInvariantSeminorm.schatten`. -/
@[simp, grind =]
theorem schattenSeminorm_apply {p q : ℕ} (r : ℝ≥0∞) [Fact (1 ≤ r)] (A : Matrix (Fin p) (Fin q) ℝ) :
    schattenSeminorm p q r A =
      TauCeti.UnitarilyInvariantSeminorm.schatten ℝ (EuclideanSpace ℝ (Fin q))
        (EuclideanSpace ℝ (Fin p)) r A.toEuclideanLin := by
  rw [schattenSeminorm_def, TauCeti.UnitarilyInvariantSeminorm.toMatrixSeminorm_apply]

/-- For finite `r`, `Matrix.schattenSeminorm p q r A` equals `(∑ᵢ σᵢ(A)^r)^(1/r)`. -/
theorem schattenSeminorm_apply_of_ne_top {p q : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞)
    (A : Matrix (Fin p) (Fin q) ℝ) :
    schattenSeminorm p q r A =
      (A.toEuclideanLin.singularValues.sum fun _ s ↦ s ^ r.toReal) ^ (1 / r.toReal) := by
  rw [schattenSeminorm_apply, TauCeti.UnitarilyInvariantSeminorm.schatten_apply_of_ne_top r hr]

/-- At `r = 1`, `Matrix.schattenSeminorm` equals `Matrix.nuclearSeminorm`. -/
@[simp]
theorem schattenSeminorm_one (p q : ℕ) : schattenSeminorm p q 1 = nuclearSeminorm p q := by
  rw [schattenSeminorm_def, TauCeti.UnitarilyInvariantSeminorm.schatten_one, ← nuclearSeminorm_def]

/-- At `r = 2`, `Matrix.schattenSeminorm` equals `Matrix.frobeniusSeminorm`. -/
@[simp]
theorem schattenSeminorm_two (p q : ℕ) : schattenSeminorm p q 2 = frobeniusSeminorm p q := by
  rw [schattenSeminorm_def, TauCeti.UnitarilyInvariantSeminorm.schatten_two,
    ← frobeniusSeminorm_def]

/-- At `r = ∞`, `Matrix.schattenSeminorm` equals `Matrix.opSeminorm`. -/
@[simp]
theorem schattenSeminorm_top (p q : ℕ) : schattenSeminorm p q ∞ = opSeminorm p q := by
  rw [schattenSeminorm_def, TauCeti.UnitarilyInvariantSeminorm.schatten_top, ← opSeminorm_def]

/-- `Matrix.schattenSeminorm p q r` is positive definite. -/
theorem schattenSeminorm_eq_zero_iff {p q : ℕ} (r : ℝ≥0∞) [Fact (1 ≤ r)]
    {A : Matrix (Fin p) (Fin q) ℝ} : schattenSeminorm p q r A = 0 ↔ A = 0 := by
  rw [schattenSeminorm_apply, TauCeti.UnitarilyInvariantSeminorm.schatten_apply_eq_zero_iff]
  exact Matrix.toEuclideanLin.map_eq_zero_iff


/-! ### 3. Essential Strict Convexity Characterization and Consequences -/

/-- Essential strict convexity of a unitarily invariant matrix seminorm is equivalent to essential
strict convexity of its reindexed symmetric gauge on `Fin (min p q) → ℝ`. -/
theorem isEssentiallyStrictlyConvex_toMatrixSeminorm_iff {p q : ℕ}
    (N : UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin p))) :
    N.toMatrixSeminorm.IsEssentiallyStrictlyConvex ↔
      (matrixGauge N).IsEssentiallyStrictlyConvex := by
  rw [Seminorm.isEssentiallyStrictlyConvex_iff, Seminorm.isEssentiallyStrictlyConvex_iff]
  have hset_mat : {A : Matrix (Fin p) (Fin q) ℝ | N.toMatrixSeminorm A ≤ 1} =
      {A : Matrix (Fin p) (Fin q) ℝ | N A.toEuclideanLin ≤ 1} := by
    ext A; simp [toMatrixSeminorm_apply]
  rw [hset_mat, strictConvex_matrixClosedBall_iff_gauge N]
  let e := minDimEquiv p q
  let L₁ : (Fin (min p q) → ℝ) →ₗ[ℝ]
      (Fin (min (finrank ℝ (EuclideanSpace ℝ (Fin q)))
        (finrank ℝ (EuclideanSpace ℝ (Fin p)))) → ℝ) := LinearMap.funLeft ℝ ℝ e
  let L₂ : (Fin (min (finrank ℝ (EuclideanSpace ℝ (Fin q)))
      (finrank ℝ (EuclideanSpace ℝ (Fin p)))) → ℝ) →ₗ[ℝ] (Fin (min p q) → ℝ) :=
    LinearMap.funLeft ℝ ℝ e.symm
  have hpre₁ : {x : Fin (min p q) → ℝ | matrixGauge N x ≤ 1} =
      L₁ ⁻¹' {y | N.gauge y ≤ 1} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, matrixGauge_apply]
    rfl
  have hpre₂ : {y : Fin (min (finrank ℝ (EuclideanSpace ℝ (Fin q)))
      (finrank ℝ (EuclideanSpace ℝ (Fin p)))) → ℝ | N.gauge y ≤ 1} =
      L₂ ⁻¹' {x | matrixGauge N x ≤ 1} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, matrixGauge_apply]
    have hcomp : (L₂ y) ∘ e = y := by
      ext i
      simp [L₂, e]
    rw [hcomp]
  constructor
  · intro h
    rw [hpre₁]
    exact h.linear_preimage L₁ (LinearMap.continuous_of_finiteDimensional L₁)
      (LinearEquiv.funCongrLeft ℝ ℝ e).injective
  · intro h
    rw [hpre₂]
    exact h.linear_preimage L₂ (LinearMap.continuous_of_finiteDimensional L₂)
      (LinearEquiv.funCongrLeft ℝ ℝ e.symm).injective


/-- A unitarily invariant matrix norm is essentially strictly convex if and only if its
associated symmetric gauge function on `Fin (min p q) → ℝ` is essentially strictly convex. -/
theorem prop_uin_strict {p q : ℕ}
    (N : TauCeti.UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin q))
      (EuclideanSpace ℝ (Fin p))) :
    N.toMatrixSeminorm.IsEssentiallyStrictlyConvex ↔
      (matrixGauge N).IsEssentiallyStrictlyConvex :=
  isEssentiallyStrictlyConvex_toMatrixSeminorm_iff N

/-- The Frobenius norm on `Matrix (Fin p) (Fin q) ℝ` is essentially strictly convex for all
dimensions `p, q : ℕ`. -/
theorem isEssentiallyStrictlyConvex_frobeniusSeminorm (p q : ℕ) :
    (frobeniusSeminorm p q).IsEssentiallyStrictlyConvex := by
  rw [frobeniusSeminorm_def, prop_uin_strict]
  let N := TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
    (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin p))
  let L := (WithLp.linearEquiv 2 ℝ (Fin (min p q) → ℝ)).symm.toLinearMap
  have hL_set : {x : Fin (min p q) → ℝ | matrixGauge N x ≤ 1} =
      L ⁻¹' {z : EuclideanSpace ℝ (Fin (min p q)) |
        normSeminorm ℝ (EuclideanSpace ℝ (Fin (min p q))) z ≤ 1} := by
    ext x
    dsimp only [N]
    rw [matrixGauge_frobenius]
    simp [L, coe_normSeminorm]
  have hESC : (normSeminorm ℝ (EuclideanSpace ℝ (Fin (min p q)))).IsEssentiallyStrictlyConvex :=
    Seminorm.strictConvexSpace_iff_isEssentiallyStrictlyConvex.1 inferInstance
  rw [Seminorm.isEssentiallyStrictlyConvex_iff, hL_set]
  exact (Seminorm.isEssentiallyStrictlyConvex_iff _).1 hESC |>.linear_preimage L
    (LinearMap.continuous_of_finiteDimensional L)
    (WithLp.linearEquiv 2 ℝ (Fin (min p q) → ℝ)).symm.injective

/-- Every nonempty compact set of real `p × q` matrices has a unique Chebyshev center with
respect to the Frobenius norm. -/
theorem unique_chebyshevCenter_frobenius {p q : ℕ}
    {𝓧 : Set (Matrix (Fin p) (Fin q) ℝ)} (hX : 𝓧.Nonempty) (hcomp : IsCompact 𝓧) :
    ∃! C : Matrix (Fin p) (Fin q) ℝ, C ∈ Metric.chebyshevCenters (frobeniusSeminorm p q) 𝓧 :=
  prop_chebuniq_d (frobeniusSeminorm p q) (fun _ ↦ frobeniusSeminorm_eq_zero_iff.1)
    (isEssentiallyStrictlyConvex_frobeniusSeminorm p q) hX hcomp

/-- Negative witness (`2 × 2`): the spectral norm `Matrix.opSeminorm 2 2` is not essentially
strictly convex. -/
theorem not_isEssentiallyStrictlyConvex_opSeminorm_finTwo :
    ¬ (opSeminorm 2 2).IsEssentiallyStrictlyConvex := by
  rw [Seminorm.isEssentiallyStrictlyConvex_iff]
  simpa only [opSeminorm_def, TauCeti.UnitarilyInvariantSeminorm.toMatrixSeminorm_apply] using
    _root_.Matrix.not_strictConvex_opNorm_matrixClosedBall_fin_two

/-- Negative witness (`2 × 2`): the nuclear norm `Matrix.nuclearSeminorm 2 2` is not essentially
strictly convex. -/
theorem not_isEssentiallyStrictlyConvex_nuclearSeminorm_finTwo :
    ¬ (nuclearSeminorm 2 2).IsEssentiallyStrictlyConvex := by
  rw [Seminorm.isEssentiallyStrictlyConvex_iff]
  simpa only [nuclearSeminorm_def, TauCeti.UnitarilyInvariantSeminorm.toMatrixSeminorm_apply] using
    _root_.Matrix.not_strictConvex_nuclear_matrixClosedBall_fin_two


end Papers.arxiv_2403_05315

end
