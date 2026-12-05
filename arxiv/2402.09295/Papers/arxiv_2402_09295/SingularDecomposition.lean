module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Dallas, Sara Pollock, Leo G. Rebholz,
   "Analysis of an Adaptive Safeguarded Newton-Anderson Algorithm of Depth One with Applications
   to Fluid Problems", arXiv:2402.09295, https://arxiv.org/abs/2402.09295. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09295.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Orthogonal Subspace Decomposition and Two-Regularity Inverse

Finite-dimensional orthogonal decomposition $E = N \oplus R$ along $N = \ker f'(x^*)$ and
$R = \mathrm{range}\, f'(x^*)$, the Moore--Penrose-type right inverse `rangeRightInv` on $R$, and
invertibility and operator-norm bounds for the 2-regularity operator $\hat{D}(x)$ on $N$
(`arXiv:2402.09295`, Section 2).

## Main declarations

- `nullProj_add_rangeProj`, `norm_sq_eq_nullProj_add_rangeProj`: orthogonal decomposition
  $v = P_N v + P_R v$ and Pythagorean identity when $R \perp N$.
- `rangeRightInv`, `apply_rangeRightInv`, `rangeRightInv_apply_self`: canonical right inverse
  $A_R^{-1} P_R$ of $A = f'(x^*)$ supported on $R$.
- `twoRegularNullInv`, `isUnit_twoRegularNullOp_of_finrank_eq_one`,
  `twoRegularOp_twoRegularNullInv`, `twoRegularNullInv_twoRegularOp`, `norm_twoRegularNullInv_le`:
  ambient lift $\hat{D}(x)^{-1} P_N$ and inverse norm bound
  $\|\hat{D}(x)^{-1} P_N\| \le C_D / \|P_N(x - x^*)\|$ when $\dim N = 1$.

## Source correspondence

- Section 2 (`DaPoRe24_ACSE.tex:374-391`, `458-496`): orthogonal splitting $R \perp N$,
  invertibility equivalence between $\hat{D}(\varphi)$ and $\hat{D}(x)$ for
  $P_N(x - x^*) \ne 0$, and block inverses on $N$ and $R$.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_09295

section OrthogonalDecomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every vector in `nullProj A v` lies in `nullSubspace A`. -/
lemma nullProj_mem (A : E →L[ℝ] E) (v : E) : nullProj A v ∈ nullSubspace A := by
  rw [nullProj_def]; exact Submodule.starProjection_apply_mem (nullSubspace A) v

/-- Every vector in `rangeProj A v` lies in `rangeSubspace A`. -/
lemma rangeProj_mem (A : E →L[ℝ] E) (v : E) : rangeProj A v ∈ rangeSubspace A := by
  rw [rangeProj_def]; exact Submodule.starProjection_apply_mem (rangeSubspace A) v

/-- `A` annihilates `nullProj A v`. -/
@[simp]
lemma apply_nullProj (A : E →L[ℝ] E) (v : E) : A (nullProj A v) = 0 := nullProj_mem A v

/-- `nullProj A` fixes elements of `nullSubspace A`. -/
lemma nullProj_of_mem {A : E →L[ℝ] E} {v : E} (hv : v ∈ nullSubspace A) : nullProj A v = v := by
  rw [nullProj_def]; exact Submodule.starProjection_eq_self_iff.mpr hv

/-- `rangeProj A` fixes elements of `rangeSubspace A`. -/
lemma rangeProj_of_mem {A : E →L[ℝ] E} {v : E} (hv : v ∈ rangeSubspace A) : rangeProj A v = v := by
  rw [rangeProj_def]; exact Submodule.starProjection_eq_self_iff.mpr hv

/-- `nullProj A` is idempotent. -/
@[simp]
lemma nullProj_nullProj (A : E →L[ℝ] E) (v : E) : nullProj A (nullProj A v) = nullProj A v :=
  nullProj_of_mem (nullProj_mem A v)

/-- `rangeProj A` is idempotent. -/
@[simp]
lemma rangeProj_rangeProj (A : E →L[ℝ] E) (v : E) : rangeProj A (rangeProj A v) = rangeProj A v :=
  rangeProj_of_mem (rangeProj_mem A v)

/-- `rangeProj A (A v) = A v`. -/
@[simp]
lemma rangeProj_apply_self (A : E →L[ℝ] E) (v : E) : rangeProj A (A v) = A v :=
  rangeProj_of_mem (LinearMap.mem_range_self A.toLinearMap v)

/-- Operator norm bound `‖nullProj A v‖ ≤ ‖v‖`. -/
lemma norm_nullProj_le (A : E →L[ℝ] E) (v : E) : ‖nullProj A v‖ ≤ ‖v‖ := by
  rw [nullProj_def]; exact Submodule.norm_starProjection_apply_le (nullSubspace A) v

/-- Operator norm bound `‖rangeProj A v‖ ≤ ‖v‖`. -/
lemma norm_rangeProj_le (A : E →L[ℝ] E) (v : E) : ‖rangeProj A v‖ ≤ ‖v‖ := by
  rw [rangeProj_def]; exact Submodule.norm_starProjection_apply_le (rangeSubspace A) v

/-- When `Submodule.IsOrtho (rangeSubspace A) (nullSubspace A)`, the null space equals the
orthogonal complement of the range space. -/
lemma nullSubspace_eq_orthogonal_rangeSubspace {A : E →L[ℝ] E}
    (hperp : Submodule.IsOrtho (rangeSubspace A) (nullSubspace A)) :
    nullSubspace A = (rangeSubspace A)ᗮ := by
  refine Submodule.eq_of_le_of_finrank_eq (fun x hx y hy ↦ inner_eq_zero_symm.mp (hperp hy _ hx)) ?_
  have h1 := LinearMap.finrank_range_add_finrank_ker A.toLinearMap
  have h2 := Submodule.finrank_add_finrank_orthogonal (rangeSubspace A)
  rw [← rangeSubspace_def, ← nullSubspace_def] at h1
  omega

/-- When `Submodule.IsOrtho (rangeSubspace A) (nullSubspace A)`, the range space equals the
orthogonal complement of the null space. -/
lemma rangeSubspace_eq_orthogonal_nullSubspace {A : E →L[ℝ] E}
    (hperp : Submodule.IsOrtho (rangeSubspace A) (nullSubspace A)) :
    rangeSubspace A = (nullSubspace A)ᗮ := by
  rw [nullSubspace_eq_orthogonal_rangeSubspace hperp, Submodule.orthogonal_orthogonal]

/-- Orthogonal decomposition `nullProj A v + rangeProj A v = v` when `R ⊥ N`. -/
lemma nullProj_add_rangeProj {A : E →L[ℝ] E}
    (hperp : Submodule.IsOrtho (rangeSubspace A) (nullSubspace A)) (v : E) :
    nullProj A v + rangeProj A v = v := by
  rw [nullProj_def, rangeProj_def, nullSubspace_eq_orthogonal_rangeSubspace hperp, add_comm]
  exact Submodule.starProjection_add_starProjection_orthogonal v

/-- `nullProj A` annihilates `rangeProj A v` when `R ⊥ N`. -/
lemma nullProj_rangeProj {A : E →L[ℝ] E}
    (hperp : Submodule.IsOrtho (rangeSubspace A) (nullSubspace A)) (v : E) :
    nullProj A (rangeProj A v) = 0 := by
  simpa [rangeProj_rangeProj] using nullProj_add_rangeProj hperp (rangeProj A v)

/-- `rangeProj A` annihilates `nullProj A v` when `R ⊥ N`. -/
lemma rangeProj_nullProj {A : E →L[ℝ] E}
    (hperp : Submodule.IsOrtho (rangeSubspace A) (nullSubspace A)) (v : E) :
    rangeProj A (nullProj A v) = 0 := by
  simpa [nullProj_nullProj] using nullProj_add_rangeProj hperp (nullProj A v)

/-- `nullProj A (A v) = 0` when `R ⊥ N`. -/
lemma nullProj_apply_self {A : E →L[ℝ] E}
    (hperp : Submodule.IsOrtho (rangeSubspace A) (nullSubspace A)) (v : E) :
    nullProj A (A v) = 0 := by
  rw [← rangeProj_apply_self A v, nullProj_rangeProj hperp]

/-- `A (rangeProj A v) = A v` when `R ⊥ N`. -/
lemma apply_rangeProj {A : E →L[ℝ] E}
    (hperp : Submodule.IsOrtho (rangeSubspace A) (nullSubspace A)) (v : E) :
    A (rangeProj A v) = A v := by
  simpa only [map_add, apply_nullProj, zero_add] using congrArg A (nullProj_add_rangeProj hperp v)

/-- Orthogonality of `nullProj A u` and `rangeProj A v` when `R ⊥ N`. -/
lemma inner_nullProj_rangeProj {A : E →L[ℝ] E}
    (hperp : Submodule.IsOrtho (rangeSubspace A) (nullSubspace A))
    (u v : E) : inner ℝ (nullProj A u) (rangeProj A v) = 0 :=
  hperp (rangeProj_mem A v) _ (nullProj_mem A u)

/-- Pythagorean norm identity `‖v‖ ^ 2 = ‖nullProj A v‖ ^ 2 + ‖rangeProj A v‖ ^ 2` when `R ⊥ N`. -/
lemma norm_sq_eq_nullProj_add_rangeProj {A : E →L[ℝ] E}
    (hperp : Submodule.IsOrtho (rangeSubspace A) (nullSubspace A)) (v : E) :
    ‖v‖ ^ 2 = ‖nullProj A v‖ ^ 2 + ‖rangeProj A v‖ ^ 2 := by
  have h := norm_add_sq_real (nullProj A v) (rangeProj A v)
  rw [nullProj_add_rangeProj hperp v, inner_nullProj_rangeProj hperp v v] at h; linarith

/-- Triangle bound `‖v‖ ≤ ‖nullProj A v‖ + ‖rangeProj A v‖` when `R ⊥ N`. -/
lemma norm_le_norm_nullProj_add_norm_rangeProj {A : E →L[ℝ] E}
    (hperp : Submodule.IsOrtho (rangeSubspace A) (nullSubspace A)) (v : E) :
    ‖v‖ ≤ ‖nullProj A v‖ + ‖rangeProj A v‖ := by
  calc ‖v‖ = ‖nullProj A v + rangeProj A v‖ := by rw [nullProj_add_rangeProj hperp v]
    _ ≤ ‖nullProj A v‖ + ‖rangeProj A v‖ := norm_add_le _ _

omit [FiniteDimensional ℝ E] in
private lemma rangeRestrict_comp_subtype_injective {A : E →L[ℝ] E}
    (hperp : Submodule.IsOrtho (rangeSubspace A) (nullSubspace A)) :
    Function.Injective
      ((A.toLinearMap.rangeRestrict).comp (rangeSubspace A).subtypeL.toLinearMap) := by
  intro y₁ y₂ h
  have hsub : A (y₁.1 - y₂.1) = 0 := by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h
  have horth : inner ℝ (y₁.1 - y₂.1) (y₁.1 - y₂.1) = 0 :=
    hperp ((rangeSubspace A).sub_mem y₁.2 y₂.2) _ hsub
  ext; exact sub_eq_zero.mp (inner_self_eq_zero.mp horth)

private lemma rangeRestrict_comp_subtype_bijective {A : E →L[ℝ] E}
    (hperp : Submodule.IsOrtho (rangeSubspace A) (nullSubspace A)) :
    Function.Bijective
      ((A.toLinearMap.rangeRestrict).comp (rangeSubspace A).subtypeL.toLinearMap) :=
  ⟨rangeRestrict_comp_subtype_injective hperp,
    LinearMap.injective_iff_surjective.mp (rangeRestrict_comp_subtype_injective hperp)⟩

/-- Canonical right inverse $A_R^{-1} P_R : E \toL[\mathbb{R}] E$ of `A` restricted to
`rangeSubspace A` (defaulting to `0` when the restriction is not bijective). -/
def rangeRightInv (A : E →L[ℝ] E) : E →L[ℝ] E := by
  classical
  let fR := (A.toLinearMap.rangeRestrict).comp (rangeSubspace A).subtypeL.toLinearMap
  exact if h : Function.Bijective fR then
    (rangeSubspace A).subtypeL.comp
      ((LinearEquiv.ofBijective fR h).symm.toLinearMap.toContinuousLinearMap.comp
        (rangeSubspace A).orthogonalProjectionOnto)
  else 0

/-- Explicit formula unfolding `rangeRightInv`. -/
lemma rangeRightInv_def (A : E →L[ℝ] E) :
    rangeRightInv A = by
      classical
      let fR := (A.toLinearMap.rangeRestrict).comp (rangeSubspace A).subtypeL.toLinearMap
      exact if h : Function.Bijective fR then
        (rangeSubspace A).subtypeL.comp
          ((LinearEquiv.ofBijective fR h).symm.toLinearMap.toContinuousLinearMap.comp
            (rangeSubspace A).orthogonalProjectionOnto)
      else 0 := by
  rw [rangeRightInv]

/-- `rangeRightInv A v` lies in `rangeSubspace A`. -/
lemma rangeRightInv_mem (A : E →L[ℝ] E) (v : E) :
    rangeRightInv A v ∈ rangeSubspace A := by
  classical
  rw [rangeRightInv_def]; dsimp only
  split_ifs with h
  · exact Submodule.coe_mem _
  · exact (rangeSubspace A).zero_mem

/-- `nullProj A (rangeRightInv A v) = 0` when `R ⊥ N`. -/
lemma nullProj_rangeRightInv {A : E →L[ℝ] E}
    (hperp : Submodule.IsOrtho (rangeSubspace A) (nullSubspace A)) (v : E) :
    nullProj A (rangeRightInv A v) = 0 := by
  rw [← rangeProj_of_mem (rangeRightInv_mem A v), nullProj_rangeProj hperp]

/-- `rangeProj A (rangeRightInv A v) = rangeRightInv A v`. -/
lemma rangeProj_rangeRightInv (A : E →L[ℝ] E) (v : E) :
    rangeProj A (rangeRightInv A v) = rangeRightInv A v :=
  rangeProj_of_mem (rangeRightInv_mem A v)

/-- `A (rangeRightInv A v) = rangeProj A v` when `R ⊥ N`. -/
lemma apply_rangeRightInv {A : E →L[ℝ] E}
    (hperp : Submodule.IsOrtho (rangeSubspace A) (nullSubspace A)) (v : E) :
    A (rangeRightInv A v) = rangeProj A v := by
  classical
  have hbij := rangeRestrict_comp_subtype_bijective hperp
  rw [rangeRightInv_def]; dsimp only; split_ifs
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  have h1 := congrArg Subtype.val
    ((LinearEquiv.ofBijective _ hbij).apply_symm_apply
      ((rangeSubspace A).orthogonalProjectionOnto v))
  change A (((LinearEquiv.ofBijective _ hbij).symm
    ((rangeSubspace A).orthogonalProjectionOnto v)) : E) = rangeProj A v
  rw [rangeProj_def]; exact h1

/-- `rangeRightInv A (A v) = rangeProj A v` when `R ⊥ N`. -/
lemma rangeRightInv_apply_self {A : E →L[ℝ] E}
    (hperp : Submodule.IsOrtho (rangeSubspace A) (nullSubspace A)) (v : E) :
    rangeRightInv A (A v) = rangeProj A v := by
  classical
  have hbij := rangeRestrict_comp_subtype_bijective hperp
  rw [rangeRightInv_def]; dsimp only; split_ifs
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  let fR := (A.toLinearMap.rangeRestrict).comp (rangeSubspace A).subtypeL.toLinearMap
  have hproj : (rangeSubspace A).orthogonalProjectionOnto (A v) =
      fR ⟨rangeProj A v, rangeProj_mem A v⟩ :=
    Subtype.ext (by
      change (rangeSubspace A).starProjection (A v) = A (rangeProj A v)
      rw [← rangeProj_def, rangeProj_apply_self, apply_rangeProj hperp v])
  exact congrArg (fun z ↦
    ((LinearEquiv.ofBijective fR hbij).symm.toLinearMap.toContinuousLinearMap z : E)) hproj |>.trans
    (congrArg Subtype.val
      ((LinearEquiv.ofBijective fR hbij).symm_apply_apply ⟨rangeProj A v, rangeProj_mem A v⟩))

/-- `rangeRightInv A (rangeProj A v) = rangeRightInv A v`. -/
lemma rangeRightInv_rangeProj (A : E →L[ℝ] E) (v : E) :
    rangeRightInv A (rangeProj A v) = rangeRightInv A v := by
  classical
  rw [rangeRightInv_def]; dsimp only
  split_ifs with h
  · simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    have hproj : (rangeSubspace A).orthogonalProjectionOnto (rangeProj A v) =
        (rangeSubspace A).orthogonalProjectionOnto v := Subtype.ext (rangeProj_rangeProj A v)
    exact congrArg (fun z ↦
      ((LinearEquiv.ofBijective _ h).symm.toLinearMap.toContinuousLinearMap z : E)) hproj
  · simp

/-- `rangeRightInv A (nullProj A v) = 0` when `R ⊥ N`. -/
lemma rangeRightInv_nullProj {A : E →L[ℝ] E}
    (hperp : Submodule.IsOrtho (rangeSubspace A) (nullSubspace A)) (v : E) :
    rangeRightInv A (nullProj A v) = 0 := by
  rw [← rangeRightInv_rangeProj A (nullProj A v), rangeProj_nullProj hperp, map_zero]

end OrthogonalDecomposition

section TwoRegularInverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `twoRegularNullOp f xStar` is linear in the direction `v`. -/
lemma twoRegularNullOp_smul_dir (f : E → E) (xStar : E) (s : ℝ) (v : E) :
    twoRegularNullOp f xStar (s • v) = s • twoRegularNullOp f xStar v := by
  ext u; simp [twoRegularNullOp_apply, map_smul]

/-- Ambient lift $\hat{D}(x)^{-1} P_N : E \toL[\mathbb{R}] E$ of the inverse of
`twoRegularNullOp f xStar (nullProj (fderiv ℝ f xStar) (x - xStar))` on `nullSubspace`. -/
def twoRegularNullInv (f : E → E) (xStar x : E) : E →L[ℝ] E :=
  (nullSubspace (fderiv ℝ f xStar)).subtypeL.comp
    ((twoRegularNullOp f xStar (nullProj (fderiv ℝ f xStar) (x - xStar))).inverse.comp
      (nullSubspace (fderiv ℝ f xStar)).orthogonalProjectionOnto)

/-- Explicit formula unfolding `twoRegularNullInv`. -/
lemma twoRegularNullInv_def (f : E → E) (xStar x : E) :
    twoRegularNullInv f xStar x =
      (nullSubspace (fderiv ℝ f xStar)).subtypeL.comp
        ((twoRegularNullOp f xStar (nullProj (fderiv ℝ f xStar) (x - xStar))).inverse.comp
          (nullSubspace (fderiv ℝ f xStar)).orthogonalProjectionOnto) := by
  rw [twoRegularNullInv]

/-- Evaluation lemma for `twoRegularNullInv`. -/
@[simp]
lemma twoRegularNullInv_apply (f : E → E) (xStar x v : E) :
    twoRegularNullInv f xStar x v =
      (twoRegularNullOp f xStar (nullProj (fderiv ℝ f xStar) (x - xStar))).inverse
        ((nullSubspace (fderiv ℝ f xStar)).orthogonalProjectionOnto v) := by
  rw [twoRegularNullInv_def]; rfl

/-- `twoRegularNullInv f xStar x v` lies in `nullSubspace (fderiv ℝ f xStar)`. -/
lemma twoRegularNullInv_mem (f : E → E) (xStar x v : E) :
    twoRegularNullInv f xStar x v ∈ nullSubspace (fderiv ℝ f xStar) := by
  rw [twoRegularNullInv_apply]; exact Submodule.coe_mem _

/-- `rangeProj A (twoRegularNullInv f xStar x v) = 0` when `R ⊥ N`. -/
lemma rangeProj_twoRegularNullInv (f : E → E) (xStar x v : E)
    (hperp : Submodule.IsOrtho (rangeSubspace (fderiv ℝ f xStar))
      (nullSubspace (fderiv ℝ f xStar))) :
    rangeProj (fderiv ℝ f xStar) (twoRegularNullInv f xStar x v) = 0 := by
  rw [← nullProj_of_mem (twoRegularNullInv_mem f xStar x v), rangeProj_nullProj hperp]

/-- `twoRegularNullInv f xStar x (nullProj A v) = twoRegularNullInv f xStar x v`. -/
lemma twoRegularNullInv_nullProj (f : E → E) (xStar x v : E) :
    twoRegularNullInv f xStar x (nullProj (fderiv ℝ f xStar) v) =
      twoRegularNullInv f xStar x v := by
  have hproj : (nullSubspace (fderiv ℝ f xStar)).orthogonalProjectionOnto
      (nullProj (fderiv ℝ f xStar) v) =
      (nullSubspace (fderiv ℝ f xStar)).orthogonalProjectionOnto v :=
    Subtype.ext (nullProj_nullProj (fderiv ℝ f xStar) v)
  simp only [twoRegularNullInv_apply, hproj]

/-- `twoRegularNullInv f xStar x (rangeProj A v) = 0` when `R ⊥ N`. -/
lemma twoRegularNullInv_rangeProj (f : E → E) (xStar x v : E)
    (hperp : Submodule.IsOrtho (rangeSubspace (fderiv ℝ f xStar))
      (nullSubspace (fderiv ℝ f xStar))) :
    twoRegularNullInv f xStar x (rangeProj (fderiv ℝ f xStar) v) = 0 := by
  rw [← twoRegularNullInv_nullProj, nullProj_rangeProj hperp, map_zero]

/-- Invertibility and exact inverse norm of $\hat{D}(x)$ whenever $\dim N = 1$, $\hat{D}(\varphi)$
is invertible, and $P_N(x - x^*) \ne 0$. -/
lemma isUnit_twoRegularNullOp_of_finrank_eq_one {f : E → E} {xStar φ x : E}
    (hdim : Module.finrank ℝ (nullSubspace (fderiv ℝ f xStar)) = 1)
    (hφ_mem : φ ∈ nullSubspace (fderiv ℝ f xStar)) (hφ_ne : φ ≠ 0)
    (hD_unit : IsUnit (twoRegularNullOp f xStar φ))
    (hxN : nullProj (fderiv ℝ f xStar) (x - xStar) ≠ 0) :
    IsUnit (twoRegularNullOp f xStar (nullProj (fderiv ℝ f xStar) (x - xStar))) ∧
      ‖(twoRegularNullOp f xStar (nullProj (fderiv ℝ f xStar) (x - xStar))).inverse‖ =
        (‖φ‖ * ‖(twoRegularNullOp f xStar φ).inverse‖) /
          ‖nullProj (fderiv ℝ f xStar) (x - xStar)‖ := by
  let φSub : nullSubspace (fderiv ℝ f xStar) := ⟨φ, hφ_mem⟩
  have hφSub_ne : φSub ≠ 0 := fun h ↦ hφ_ne (congrArg Subtype.val h)
  obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_ne_zero' φSub hφSub_ne).mp hdim
    ⟨nullProj (fderiv ℝ f xStar) (x - xStar), nullProj_mem (fderiv ℝ f xStar) (x - xStar)⟩
  have hs_val : s • φ = nullProj (fderiv ℝ f xStar) (x - xStar) := congrArg Subtype.val hs
  have hs_ne : s ≠ 0 := fun h0 ↦ hxN (by rw [← hs_val, h0, zero_smul])
  have hD_eq : twoRegularNullOp f xStar (nullProj (fderiv ℝ f xStar) (x - xStar)) =
      s • twoRegularNullOp f xStar φ := by rw [← hs_val, twoRegularNullOp_smul_dir]
  let uD := hD_unit.unit
  let uS : (nullSubspace (fderiv ℝ f xStar) →L[ℝ] nullSubspace (fderiv ℝ f xStar))ˣ :=
    { val := s • (1 : nullSubspace (fderiv ℝ f xStar) →L[ℝ] nullSubspace (fderiv ℝ f xStar))
      inv := s⁻¹ • (1 : nullSubspace (fderiv ℝ f xStar) →L[ℝ] nullSubspace (fderiv ℝ f xStar))
      val_inv := by
        ext w : 1; simp only [mul_apply_eq_comp, smul_apply, one_apply_eq_self, smul_smul,
          mul_inv_cancel₀ hs_ne, one_smul]
      inv_val := by
        ext w : 1; simp only [mul_apply_eq_comp, smul_apply, one_apply_eq_self, smul_smul,
          inv_mul_cancel₀ hs_ne, one_smul] }
  have hprod : (uS * uD).val =
      twoRegularNullOp f xStar (nullProj (fderiv ℝ f xStar) (x - xStar)) := by
    rw [hD_eq]; ext w; simp [uS, uD, IsUnit.unit_spec]
  have hunit_x : IsUnit (twoRegularNullOp f xStar (nullProj (fderiv ℝ f xStar) (x - xStar))) := by
    rw [← hprod]; exact (uS * uD).isUnit
  have hinv_eq : (twoRegularNullOp f xStar (nullProj (fderiv ℝ f xStar) (x - xStar))).inverse =
      s⁻¹ • (twoRegularNullOp f xStar φ).inverse := by
    rw [← ContinuousLinearMap.ringInverse_eq_inverse, ← hprod, Ring.inverse_unit,
      ← hD_unit.unit_spec, Ring.inverse_unit]
    ext w; simp [uS, uD]
  have hnorm_xN : ‖nullProj (fderiv ℝ f xStar) (x - xStar)‖ = |s| * ‖φ‖ := by
    rw [← hs_val, norm_smul, Real.norm_eq_abs]
  have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ_ne
  refine ⟨hunit_x, ?_⟩
  rw [hinv_eq, norm_smul, Real.norm_eq_abs, abs_inv, hnorm_xN]
  field_simp [abs_ne_zero.mpr hs_ne, hφ_pos.ne']

/-- Right inverse identity `twoRegularOp ... (twoRegularNullInv ... v) = nullProj A v`. -/
lemma twoRegularOp_twoRegularNullInv {f : E → E} {xStar φ x : E}
    (hdim : Module.finrank ℝ (nullSubspace (fderiv ℝ f xStar)) = 1)
    (hφ_mem : φ ∈ nullSubspace (fderiv ℝ f xStar)) (hφ_ne : φ ≠ 0)
    (hD_unit : IsUnit (twoRegularNullOp f xStar φ))
    (hxN : nullProj (fderiv ℝ f xStar) (x - xStar) ≠ 0) (v : E) :
    twoRegularOp f xStar (nullProj (fderiv ℝ f xStar) (x - xStar))
      (twoRegularNullInv f xStar x v) = nullProj (fderiv ℝ f xStar) v := by
  obtain ⟨hunit_x, _⟩ := isUnit_twoRegularNullOp_of_finrank_eq_one hdim hφ_mem hφ_ne hD_unit hxN
  rw [twoRegularOp_apply, nullProj_of_mem (twoRegularNullInv_mem f xStar x v)]
  have h1 : nullProj (fderiv ℝ f xStar)
      (fderiv ℝ (fderiv ℝ f) xStar (nullProj (fderiv ℝ f xStar) (x - xStar))
        (twoRegularNullInv f xStar x v)) =
      (twoRegularNullOp f xStar (nullProj (fderiv ℝ f xStar) (x - xStar))
        ((twoRegularNullOp f xStar (nullProj (fderiv ℝ f xStar) (x - xStar))).inverse
          ((nullSubspace (fderiv ℝ f xStar)).orthogonalProjectionOnto v)) : E) := by
    simp [twoRegularNullOp_apply, twoRegularNullInv_apply]
  rw [h1, ← ContinuousLinearMap.ringInverse_eq_inverse, ← hunit_x.unit_spec, Ring.inverse_unit]
  exact congrArg (fun T : nullSubspace (fderiv ℝ f xStar) →L[ℝ]
      nullSubspace (fderiv ℝ f xStar) ↦
      (T ((nullSubspace (fderiv ℝ f xStar)).orthogonalProjectionOnto v) : E))
    (Units.mul_inv hunit_x.unit)

/-- Left inverse identity `twoRegularNullInv ... (twoRegularOp ... v) = nullProj A v`. -/
lemma twoRegularNullInv_twoRegularOp {f : E → E} {xStar φ x : E}
    (hdim : Module.finrank ℝ (nullSubspace (fderiv ℝ f xStar)) = 1)
    (hφ_mem : φ ∈ nullSubspace (fderiv ℝ f xStar)) (hφ_ne : φ ≠ 0)
    (hD_unit : IsUnit (twoRegularNullOp f xStar φ))
    (hxN : nullProj (fderiv ℝ f xStar) (x - xStar) ≠ 0) (v : E) :
    twoRegularNullInv f xStar x
      (twoRegularOp f xStar (nullProj (fderiv ℝ f xStar) (x - xStar)) v) =
      nullProj (fderiv ℝ f xStar) v := by
  obtain ⟨hunit_x, _⟩ := isUnit_twoRegularNullOp_of_finrank_eq_one hdim hφ_mem hφ_ne hD_unit hxN
  have hproj : (nullSubspace (fderiv ℝ f xStar)).orthogonalProjectionOnto
      (twoRegularOp f xStar (nullProj (fderiv ℝ f xStar) (x - xStar)) v) =
      twoRegularNullOp f xStar (nullProj (fderiv ℝ f xStar) (x - xStar))
        ((nullSubspace (fderiv ℝ f xStar)).orthogonalProjectionOnto v) :=
    Subtype.ext (by
      change nullProj (fderiv ℝ f xStar)
        (twoRegularOp f xStar (nullProj (fderiv ℝ f xStar) (x - xStar)) v) =
        (twoRegularNullOp f xStar (nullProj (fderiv ℝ f xStar) (x - xStar))
          ((nullSubspace (fderiv ℝ f xStar)).orthogonalProjectionOnto v) : E)
      rw [twoRegularOp_apply, twoRegularNullOp_apply, nullProj_nullProj]; rfl)
  rw [twoRegularNullInv_apply, hproj, ← ContinuousLinearMap.ringInverse_eq_inverse,
    ← hunit_x.unit_spec, Ring.inverse_unit]
  exact congrArg (fun T : nullSubspace (fderiv ℝ f xStar) →L[ℝ]
      nullSubspace (fderiv ℝ f xStar) ↦
      (T ((nullSubspace (fderiv ℝ f xStar)).orthogonalProjectionOnto v) : E))
    (Units.inv_mul hunit_x.unit)

/-- Operator norm bound `‖twoRegularNullInv f xStar x‖ ≤ C_D / ‖nullProj A (x - xStar)‖`. -/
lemma norm_twoRegularNullInv_le {f : E → E} {xStar φ x : E}
    (hdim : Module.finrank ℝ (nullSubspace (fderiv ℝ f xStar)) = 1)
    (hφ_mem : φ ∈ nullSubspace (fderiv ℝ f xStar)) (hφ_ne : φ ≠ 0)
    (hD_unit : IsUnit (twoRegularNullOp f xStar φ))
    (hxN : nullProj (fderiv ℝ f xStar) (x - xStar) ≠ 0) :
    ‖twoRegularNullInv f xStar x‖ ≤
      (‖φ‖ * ‖(twoRegularNullOp f xStar φ).inverse‖) /
        ‖nullProj (fderiv ℝ f xStar) (x - xStar)‖ := by
  obtain ⟨_, hnorm_inv⟩ := isUnit_twoRegularNullOp_of_finrank_eq_one hdim hφ_mem hφ_ne hD_unit hxN
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  calc ‖twoRegularNullInv f xStar x v‖
      ≤ ‖(twoRegularNullOp f xStar (nullProj (fderiv ℝ f xStar) (x - xStar))).inverse‖ *
          ‖(nullSubspace (fderiv ℝ f xStar)).orthogonalProjectionOnto v‖ := by
        simpa [twoRegularNullInv_apply] using ContinuousLinearMap.le_opNorm
          (twoRegularNullOp f xStar (nullProj (fderiv ℝ f xStar) (x - xStar))).inverse
          ((nullSubspace (fderiv ℝ f xStar)).orthogonalProjectionOnto v)
    _ ≤ ‖(twoRegularNullOp f xStar (nullProj (fderiv ℝ f xStar) (x - xStar))).inverse‖ * ‖v‖ := by
          gcongr; simpa [nullProj_def] using norm_nullProj_le (fderiv ℝ f xStar) v
    _ = ((‖φ‖ * ‖(twoRegularNullOp f xStar φ).inverse‖) /
          ‖nullProj (fderiv ℝ f xStar) (x - xStar)‖) * ‖v‖ := by rw [hnorm_inv]

end TwoRegularInverse

end Papers.arxiv_2402_09295
