module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Esposito, Andersen Ang, "Chordal-NMF
   with Riemannian Multiplicative Update", arXiv:2405.12823, https://arxiv.org/abs/2405.12823.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2405_12823.GradientTools
public import Papers.arxiv_2405_12823.RiemannianMU

/-!
# Column-Wise $h$-Subproblem over the Ellipsoid Manifold

This module formalizes Section 3.1 (`sec:H`) and Appendix B (`app:proof_retract_h`) of
`arXiv:2405.12823`: the ellipsoid manifold $\mathcal{E}_{\mathbf{A}}^{r-1} = \{ \boldsymbol{\xi}
\in \mathbb{R}^r \mid \langle \mathbf{A}\boldsymbol{\xi}, \boldsymbol{\xi} \rangle = 1 \}$ for
positive definite $\mathbf{A} = \mathbf{W}^\top \mathbf{W}$, its tangent space
$T_{\boldsymbol{\zeta}}\mathcal{E}_{\mathbf{A}}^{r-1}$, Proposition 3 (`prop:projTE_h`) proving
that $\proj_{T_{\boldsymbol{\zeta}}\mathcal{E}_{\mathbf{A}}^{r-1}}$ is the orthogonal projector,
Proposition 4 (`prop:restract_h`) proving that $\mathcal{R}_{\boldsymbol{\zeta}}$ is a metric
retraction, and the Riemannian Multiplicative Update (RMU) step for the $h$-subproblem.

## Main declarations

* `Papers.«arxiv-2405.12823».ellipsoidInner`, `Papers.«arxiv-2405.12823».ellipsoidNorm`,
  `Papers.«arxiv-2405.12823».ellipsoidSet`: ellipsoid inner product, norm, and manifold
  $\mathcal{E}_{\mathbf{A}}^{r-1}$ (`def:ellipsoid-h`).
* `Papers.«arxiv-2405.12823».ellipsoidTangentSpace`: tangent space
  $T_{\boldsymbol{\zeta}}\mathcal{E}_{\mathbf{A}}^{r-1}$ (`def:TangentEllipse`).
* `Papers.«arxiv-2405.12823».projEllipsoidTangent`,
  `Papers.«arxiv-2405.12823».ellipsoidProjMatrix`,
  `Papers.«arxiv-2405.12823».projEllipsoidTangent_eq_starProjection`: Proposition 3
  (`prop:projTE_h`) establishing range, idempotence, orthogonality, symmetry, and equality with
  `Submodule.starProjection`.
* `Papers.«arxiv-2405.12823».retractEllipsoid`,
  `Papers.«arxiv-2405.12823».retractEllipsoid_mem`,
  `Papers.«arxiv-2405.12823».hasDerivAt_retractEllipsoid_curve`: Proposition 4 (`prop:restract_h`)
  and Appendix B proof that $\mathcal{R}_{\boldsymbol{\zeta}}$ maps
  $T_{\boldsymbol{\zeta}}\mathcal{E}_{\mathbf{A}}^{r-1} \to \mathcal{E}_{\mathbf{A}}^{r-1}$ with
  $c(0) = \boldsymbol{\zeta}$ and $c'(0) = \boldsymbol{\xi}$.
* `Papers.«arxiv-2405.12823».rmuUpdateH`, `Papers.«arxiv-2405.12823».rmuUpdateH_nonneg`,
  `Papers.«arxiv-2405.12823».rmuUpdateH_mem_ellipsoid`: explicit RMU step for the $h$-subproblem
  preserving nonnegativity and membership in $\mathcal{E}_{\mathbf{W}^\top\mathbf{W}}^{r-1}$.

## Source correspondence

* Section 3.1 (`sec:H`, `main_final.tex`, lines 640–890)
* Equation `(h-manifold-subproblem)` (`main_final.tex`, lines 643–653)
* Equation `(def:ellipsoid-h)` (`main_final.tex`, lines 655–666)
* Equation `(def:TangentEllipse)` (`main_final.tex`, lines 764–768)
* Proposition 3 (`prop:projTE_h`, `main_final.tex`, lines 786–841)
* Proposition 4 (`prop:restract_h`, `main_final.tex`, lines 845–856; Appendix B, lines 1390–1408)
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2405_12823

section EllipsoidGeometry

variable {m r : Type*} [Fintype m] [Fintype r]

/-- Ellipsoid inner product $\langle \boldsymbol{\xi}, \boldsymbol{\zeta} \rangle_{\mathcal{E}}
= \langle \mathbf{A}\boldsymbol{\xi}, \boldsymbol{\zeta} \rangle$ induced by a symmetric
positive definite matrix $\mathbf{A} \in \mathbb{R}^{r \times r}$. -/
def ellipsoidInner (A : Matrix r r ℝ) (ξ ζ : EuclideanSpace ℝ r) : ℝ :=
  ⟪WithLp.toLp 2 (A *ᵥ ξ.ofLp), ζ⟫

/-- Ellipsoid norm $\|\boldsymbol{\xi}\|_{\mathcal{E}} =
\sqrt{\langle \mathbf{A}\boldsymbol{\xi}, \boldsymbol{\xi} \rangle}$. -/
def ellipsoidNorm (A : Matrix r r ℝ) (ξ : EuclideanSpace ℝ r) : ℝ :=
  Real.sqrt (ellipsoidInner A ξ ξ)

/-- Ellipsoid manifold $\mathcal{E}_{\mathbf{A}}^{r-1} = \{ \boldsymbol{\xi} \in \mathbb{R}^r
\mid \langle \mathbf{A}\boldsymbol{\xi}, \boldsymbol{\xi} \rangle = 1 \}$
(`def:ellipsoid-h`). -/
def ellipsoidSet (A : Matrix r r ℝ) : Set (EuclideanSpace ℝ r) :=
  { ξ | ellipsoidInner A ξ ξ = 1 }

theorem ellipsoidInner_symm {A : Matrix r r ℝ} (hA : A.IsSymm)
    (ξ ζ : EuclideanSpace ℝ r) :
    ellipsoidInner A ξ ζ = ellipsoidInner A ζ ξ := by
  simp only [ellipsoidInner, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.mulVec, dotProduct]
  calc
    ∑ i : r, ζ.ofLp i * ∑ j : r, A i j * ξ.ofLp j
        = ∑ i : r, ∑ j : r, ξ.ofLp j * (A i j * ζ.ofLp i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    _ = ∑ j : r, ∑ i : r, ξ.ofLp j * (A i j * ζ.ofLp i) := Finset.sum_comm
    _ = ∑ j : r, ξ.ofLp j * ∑ i : r, A j i * ζ.ofLp i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hij : A i j = A j i := by
            have := congr_fun (congr_fun hA j) i
            simpa using this
          rw [hij]

theorem ellipsoidInner_add_left (A : Matrix r r ℝ) (ξ₁ ξ₂ ζ : EuclideanSpace ℝ r) :
    ellipsoidInner A (ξ₁ + ξ₂) ζ = ellipsoidInner A ξ₁ ζ + ellipsoidInner A ξ₂ ζ := by
  have h : WithLp.toLp 2 (A *ᵥ (ξ₁ + ξ₂).ofLp) =
      WithLp.toLp 2 (A *ᵥ ξ₁.ofLp) + WithLp.toLp 2 (A *ᵥ ξ₂.ofLp) := by
    ext i; simp [Matrix.mulVec_add]
  simp only [ellipsoidInner, h, inner_add_left]

theorem ellipsoidInner_add_right (A : Matrix r r ℝ) (ξ ζ₁ ζ₂ : EuclideanSpace ℝ r) :
    ellipsoidInner A ξ (ζ₁ + ζ₂) = ellipsoidInner A ξ ζ₁ + ellipsoidInner A ξ ζ₂ := by
  simp only [ellipsoidInner, inner_add_right]

theorem ellipsoidInner_smul_left (A : Matrix r r ℝ) (c : ℝ) (ξ ζ : EuclideanSpace ℝ r) :
    ellipsoidInner A (c • ξ) ζ = c * ellipsoidInner A ξ ζ := by
  have h : WithLp.toLp 2 (A *ᵥ (c • ξ).ofLp) = c • WithLp.toLp 2 (A *ᵥ ξ.ofLp) := by
    ext i; simp [Matrix.mulVec_smul]
  simp only [ellipsoidInner, h, real_inner_smul_left]

theorem ellipsoidInner_smul_right (A : Matrix r r ℝ) (c : ℝ) (ξ ζ : EuclideanSpace ℝ r) :
    ellipsoidInner A ξ (c • ζ) = c * ellipsoidInner A ξ ζ := by
  simp only [ellipsoidInner, real_inner_smul_right]

theorem ellipsoidInner_pos {A : Matrix r r ℝ} (hA : A.PosDef) {ξ : EuclideanSpace ℝ r}
    (hξ : ξ ≠ 0) :
    0 < ellipsoidInner A ξ ξ := by
  have hξ' : ξ.ofLp ≠ 0 := by
    intro h0
    apply hξ
    ext i
    exact congr_fun h0 i
  have hpos := Matrix.PosDef.dotProduct_mulVec_pos hA hξ'
  simp only [star_trivial, dotProduct] at hpos
  simpa [ellipsoidInner, PiLp.inner_apply] using hpos

theorem ellipsoidInner_nonneg {A : Matrix r r ℝ} (hA : A.PosDef) (ξ : EuclideanSpace ℝ r) :
    0 ≤ ellipsoidInner A ξ ξ := by
  by_cases hξ : ξ = 0
  · subst hξ; simp [ellipsoidInner]
  · exact le_of_lt (ellipsoidInner_pos hA hξ)

theorem ellipsoidNorm_sq {A : Matrix r r ℝ} (hA : A.PosDef) (ξ : EuclideanSpace ℝ r) :
    ellipsoidNorm A ξ ^ 2 = ellipsoidInner A ξ ξ :=
  Real.sq_sqrt (ellipsoidInner_nonneg hA ξ)

theorem ellipsoidNorm_eq_zero_iff {A : Matrix r r ℝ} (hA : A.PosDef) (ξ : EuclideanSpace ℝ r) :
    ellipsoidNorm A ξ = 0 ↔ ξ = 0 := by
  constructor
  · intro h0
    by_contra hne
    have hpos := ellipsoidInner_pos hA hne
    have hsq := ellipsoidNorm_sq hA ξ
    rw [h0, sq, zero_mul] at hsq
    linarith
  · rintro rfl
    simp [ellipsoidNorm, ellipsoidInner]

/-- When $\mathbf{W} \in \mathbb{R}^{m \times r}$ has full column rank
(`Function.Injective W.mulVec`), $\mathbf{A} = \mathbf{W}^\top \mathbf{W}$ is positive definite. -/
theorem posDef_transpose_mul_self_of_injective {W : Matrix m r ℝ}
    (hW : Function.Injective W.mulVec) :
    (Wᵀ * W).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    simp [Matrix.mul_apply, mul_comm]
  · have hWx : W *ᵥ x ≠ 0 := fun h0 ↦ hx (hW (by simpa using h0))
    have hex : ∃ i : m, (W *ᵥ x) i ≠ 0 := Function.ne_iff.mp hWx
    have hsum_eq : star x ⬝ᵥ (Wᵀ * W) *ᵥ x = ∑ i : m, ((W *ᵥ x) i) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
      calc
        ∑ i : r, x i * ∑ j : r, (∑ k : m, W k i * W k j) * x j
            = ∑ i : r, ∑ j : r, ∑ k : m, (W k i * x i) * (W k j * x j) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              ring
        _ = ∑ k : m, ∑ i : r, ∑ j : r, (W k i * x i) * (W k j * x j) := by
              calc
                ∑ i : r, ∑ j : r, ∑ k : m, (W k i * x i) * (W k j * x j)
                    = ∑ i : r, ∑ k : m, ∑ j : r, (W k i * x i) * (W k j * x j) :=
                      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                _ = ∑ k : m, ∑ i : r, ∑ j : r, (W k i * x i) * (W k j * x j) := Finset.sum_comm
        _ = ∑ k : m, (∑ i : r, W k i * x i) ^ 2 := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hsum_eq]
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩

/-- For $\mathbf{A} = \mathbf{W}^\top \mathbf{W}$, the ellipsoid inner product equals the
Euclidean inner product $\langle \mathbf{W}\boldsymbol{\xi}, \mathbf{W}\boldsymbol{\zeta}
\rangle$, and $\|\boldsymbol{\xi}\|_{\mathcal{E}} = \|\mathbf{W}\boldsymbol{\xi}\|_2$. -/
theorem ellipsoidInner_transpose_mul_self (W : Matrix m r ℝ) (ξ ζ : EuclideanSpace ℝ r) :
    ellipsoidInner (Wᵀ * W) ξ ζ =
      ⟪WithLp.toLp 2 (W *ᵥ ξ.ofLp), WithLp.toLp 2 (W *ᵥ ζ.ofLp)⟫ := by
  simp only [ellipsoidInner, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
  calc
    ∑ i : r, ζ.ofLp i * ∑ j : r, (∑ k : m, W k i * W k j) * ξ.ofLp j
        = ∑ i : r, ∑ j : r, ∑ k : m, (W k j * ξ.ofLp j) * (W k i * ζ.ofLp i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
    _ = ∑ k : m, ∑ i : r, ∑ j : r, (W k j * ξ.ofLp j) * (W k i * ζ.ofLp i) := by
          calc
            ∑ i : r, ∑ j : r, ∑ k : m, (W k j * ξ.ofLp j) * (W k i * ζ.ofLp i)
                = ∑ i : r, ∑ k : m, ∑ j : r, (W k j * ξ.ofLp j) * (W k i * ζ.ofLp i) :=
                  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ k : m, ∑ i : r, ∑ j : r, (W k j * ξ.ofLp j) * (W k i * ζ.ofLp i) :=
                  Finset.sum_comm
    _ = ∑ k : m, (∑ i : r, W k i * ζ.ofLp i) * ∑ j : r, W k j * ξ.ofLp j := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring

theorem ellipsoidNorm_transpose_mul_self (W : Matrix m r ℝ) (h : EuclideanSpace ℝ r) :
    ellipsoidNorm (Wᵀ * W) h = ‖WithLp.toLp 2 (W *ᵥ h.ofLp)‖ := by
  rw [ellipsoidNorm, ellipsoidInner_transpose_mul_self, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

theorem mulVec_ne_zero_of_mem_ellipsoidSet (A : Matrix r r ℝ) {ζ : EuclideanSpace ℝ r}
    (hζ : ζ ∈ ellipsoidSet A) :
    WithLp.toLp 2 (A *ᵥ ζ.ofLp) ≠ 0 := by
  intro h0
  have h1 : ellipsoidInner A ζ ζ = 1 := hζ
  rw [ellipsoidInner, h0, inner_zero_left] at h1
  exact zero_ne_one h1

end EllipsoidGeometry

section HSubproblemReformulation

variable {m r : Type*} [Fintype m] [Fintype r]

/-- Ray-cosine objective of the $h$-subproblem in Algorithm 1 (`alg:BCD`, line 3):
$\langle \mathbf{m}_{:j}, \mathbf{W}\mathbf{h} \rangle / \|\mathbf{W}\mathbf{h}\|_2$. -/
def hSubproblemRayObj (W : Matrix m r ℝ) (mCol : EuclideanSpace ℝ m)
    (h : EuclideanSpace ℝ r) : ℝ :=
  ⟪mCol, WithLp.toLp 2 (W *ᵥ h.ofLp)⟫ / ‖WithLp.toLp 2 (W *ᵥ h.ofLp)‖

/-- Manifold objective $\phi(\mathbf{h}) = 1 - \langle \mathbf{m}_{:j}, \mathbf{W}\mathbf{h}
\rangle$ in `(h-manifold-subproblem)`. -/
def hSubproblemManifoldObj (W : Matrix m r ℝ) (mCol : EuclideanSpace ℝ m)
    (h : EuclideanSpace ℝ r) : ℝ :=
  1 - ⟪mCol, WithLp.toLp 2 (W *ᵥ h.ofLp)⟫

theorem hSubproblemRayObj_eq_one_sub_manifoldObj (W : Matrix m r ℝ) (mCol : EuclideanSpace ℝ m)
    {h : EuclideanSpace ℝ r} (hh : h ∈ ellipsoidSet (Wᵀ * W)) :
    hSubproblemRayObj W mCol h = 1 - hSubproblemManifoldObj W mCol h := by
  have hnorm : ‖WithLp.toLp 2 (W *ᵥ h.ofLp)‖ = 1 := by
    rw [← ellipsoidNorm_transpose_mul_self, ellipsoidNorm, hh, Real.sqrt_one]
  simp only [hSubproblemRayObj, hSubproblemManifoldObj, hnorm, div_one]
  ring

theorem normalizeToEllipsoid_mem {W : Matrix m r ℝ} (hW : Function.Injective W.mulVec)
    {h : EuclideanSpace ℝ r} (hh : h ≠ 0) :
    (1 / ellipsoidNorm (Wᵀ * W) h) • h ∈ ellipsoidSet (Wᵀ * W) := by
  have hA := posDef_transpose_mul_self_of_injective hW
  have hn0 : ellipsoidNorm (Wᵀ * W) h ≠ 0 := (ellipsoidNorm_eq_zero_iff hA h).not.mpr hh
  change ellipsoidInner (Wᵀ * W) ((1 / ellipsoidNorm (Wᵀ * W) h) • h)
      ((1 / ellipsoidNorm (Wᵀ * W) h) • h) = 1
  rw [ellipsoidInner_smul_left, ellipsoidInner_smul_right, ← ellipsoidNorm_sq hA h]
  field_simp [hn0]

theorem hSubproblemRayObj_normalizeToEllipsoid {W : Matrix m r ℝ}
    (hW : Function.Injective W.mulVec) (mCol : EuclideanSpace ℝ m)
    {h : EuclideanSpace ℝ r} (hh : h ≠ 0) :
    hSubproblemRayObj W mCol ((1 / ellipsoidNorm (Wᵀ * W) h) • h) =
      hSubproblemRayObj W mCol h := by
  have hA := posDef_transpose_mul_self_of_injective hW
  have hpos : 0 < 1 / ellipsoidNorm (Wᵀ * W) h := by
    have hnn := Real.sqrt_nonneg (ellipsoidInner (Wᵀ * W) h h)
    have hne := (ellipsoidNorm_eq_zero_iff hA h).not.mpr hh
    exact one_div_pos.mpr (lt_of_le_of_ne hnn (Ne.symm hne))
  have hmul : WithLp.toLp 2 (W *ᵥ ((1 / ellipsoidNorm (Wᵀ * W) h) • h).ofLp) =
      (1 / ellipsoidNorm (Wᵀ * W) h) • WithLp.toLp 2 (W *ᵥ h.ofLp) := by
    ext i; simp [Matrix.mulVec_smul]
  simp only [hSubproblemRayObj, hmul, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg (le_of_lt hpos)]
  have hc0 : 1 / ellipsoidNorm (Wᵀ * W) h ≠ 0 := ne_of_gt hpos
  field_simp [hc0]
  exact mul_div_mul_left _ _ ((ellipsoidNorm_eq_zero_iff hA h).not.mpr hh)

end HSubproblemReformulation

section EllipsoidTangentAndProjection

variable {r : Type*} [Fintype r]

/-- Tangent space $T_{\boldsymbol{\zeta}}\mathcal{E}_{\mathbf{A}}^{r-1} =
\{ \boldsymbol{\xi} \in \mathbb{R}^r \mid \langle \mathbf{A}\boldsymbol{\zeta},
\boldsymbol{\xi} \rangle = 0 \}$ (`def:TangentEllipse`). -/
def ellipsoidTangentSpace (A : Matrix r r ℝ) (ζ : EuclideanSpace ℝ r) :
    Submodule ℝ (EuclideanSpace ℝ r) :=
  (Submodule.span ℝ ({WithLp.toLp 2 (A *ᵥ ζ.ofLp)} : Set (EuclideanSpace ℝ r)))ᗮ

theorem mem_ellipsoidTangentSpace_iff (A : Matrix r r ℝ) (ζ ξ : EuclideanSpace ℝ r) :
    ξ ∈ ellipsoidTangentSpace A ζ ↔ ⟪WithLp.toLp 2 (A *ᵥ ζ.ofLp), ξ⟫ = 0 := by
  rw [ellipsoidTangentSpace, Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]

/-- Adjoint differential $\mathrm{D}h(\boldsymbol{\zeta})^*[\alpha] =
2\alpha\mathbf{A}\boldsymbol{\zeta}$ of the ellipsoid defining function
$h(\boldsymbol{\xi}) = \langle \mathbf{A}\boldsymbol{\xi}, \boldsymbol{\xi} \rangle - 1$. -/
def ellipsoidDiffAdjoint (A : Matrix r r ℝ) (ζ : EuclideanSpace ℝ r) (α : ℝ) :
    EuclideanSpace ℝ r :=
  (2 * α) • WithLp.toLp 2 (A *ᵥ ζ.ofLp)

theorem ellipsoidDiffAdjoint_spec (A : Matrix r r ℝ) (ζ ξ : EuclideanSpace ℝ r) (α : ℝ) :
    (2 * ⟪WithLp.toLp 2 (A *ᵥ ζ.ofLp), ξ⟫) * α = ⟪ellipsoidDiffAdjoint A ζ α, ξ⟫ := by
  simp only [ellipsoidDiffAdjoint, real_inner_smul_left]
  ring

/-- Least-squares covector $\overline{\alpha} = \frac{1}{2}
\frac{\langle \mathbf{A}\boldsymbol{\zeta}, \boldsymbol{\xi} \rangle}
{\|\mathbf{A}\boldsymbol{\zeta}\|_2^2}$. -/
def ellipsoidCovector (A : Matrix r r ℝ) (ζ ξ : EuclideanSpace ℝ r) : ℝ :=
  (1 / 2 : ℝ) * (⟪WithLp.toLp 2 (A *ᵥ ζ.ofLp), ξ⟫ / ‖WithLp.toLp 2 (A *ᵥ ζ.ofLp)‖ ^ 2)

/-- $\overline{\alpha}$ minimizes
$\alpha \mapsto \|\boldsymbol{\xi} - \mathrm{D}h(\boldsymbol{\zeta})^*[\alpha]\|_2^2$ over
$\alpha \in \mathbb{R}$. -/
theorem isMinOn_ellipsoidCovector (A : Matrix r r ℝ) (ζ ξ : EuclideanSpace ℝ r)
    (hne : WithLp.toLp 2 (A *ᵥ ζ.ofLp) ≠ 0) :
    IsMinOn (fun α : ℝ ↦ ‖ξ - ellipsoidDiffAdjoint A ζ α‖ ^ 2) Set.univ
      (ellipsoidCovector A ζ ξ) := by
  intro α _
  change ‖ξ - ellipsoidDiffAdjoint A ζ (ellipsoidCovector A ζ ξ)‖ ^ 2 ≤
    ‖ξ - ellipsoidDiffAdjoint A ζ α‖ ^ 2
  set v := WithLp.toLp 2 (A *ᵥ ζ.ofLp)
  have hexpand : ∀ t : ℝ, ‖ξ - ellipsoidDiffAdjoint A ζ t‖ ^ 2 =
      ‖ξ‖ ^ 2 - 4 * t * ⟪v, ξ⟫ + 4 * t ^ 2 * ‖v‖ ^ 2 := by
    intro t
    simp only [ellipsoidDiffAdjoint]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, real_inner_comm]
    have habs : |2 * t| ^ 2 = 4 * t ^ 2 := by
      rw [sq_abs]
      ring
    calc
      ‖ξ‖ ^ 2 - 2 * (2 * t * ⟪v, ξ⟫) + (|2 * t| * ‖v‖) ^ 2
          = ‖ξ‖ ^ 2 - 4 * t * ⟪v, ξ⟫ + |2 * t| ^ 2 * ‖v‖ ^ 2 := by ring
      _ = ‖ξ‖ ^ 2 - 4 * t * ⟪v, ξ⟫ + 4 * t ^ 2 * ‖v‖ ^ 2 := by rw [habs]
  rw [hexpand (ellipsoidCovector A ζ ξ), hexpand α]
  have hdiff :
      (‖ξ‖ ^ 2 - 4 * α * ⟪v, ξ⟫ + 4 * α ^ 2 * ‖v‖ ^ 2) -
        (‖ξ‖ ^ 2 - 4 * ellipsoidCovector A ζ ξ * ⟪v, ξ⟫ +
          4 * ellipsoidCovector A ζ ξ ^ 2 * ‖v‖ ^ 2) =
      4 * ‖v‖ ^ 2 * (α - ellipsoidCovector A ζ ξ) ^ 2 := by
    simp only [ellipsoidCovector]
    dsimp only [v]
    set s := ‖WithLp.toLp 2 (A *ᵥ ζ.ofLp)‖
    have hs0 : s ≠ 0 := norm_ne_zero_iff.mpr hne
    field_simp [hs0]
    ring
  have hnonneg : 0 ≤ 4 * ‖v‖ ^ 2 * (α - ellipsoidCovector A ζ ξ) ^ 2 := by positivity
  linarith

/-- Orthogonal projection
$\proj_{T_{\boldsymbol{\zeta}}\mathcal{E}_{\mathbf{A}}^{r-1}}(\boldsymbol{\xi}) =
\boldsymbol{\xi} - \frac{\langle \mathbf{A}\boldsymbol{\zeta}, \boldsymbol{\xi} \rangle}
{\|\mathbf{A}\boldsymbol{\zeta}\|_2^2} \mathbf{A}\boldsymbol{\zeta}$ (`prop:projTE_h`). -/
def projEllipsoidTangent (A : Matrix r r ℝ) (ζ ξ : EuclideanSpace ℝ r) :
    EuclideanSpace ℝ r :=
  ξ - (⟪WithLp.toLp 2 (A *ᵥ ζ.ofLp), ξ⟫ / ‖WithLp.toLp 2 (A *ᵥ ζ.ofLp)‖ ^ 2) •
    WithLp.toLp 2 (A *ᵥ ζ.ofLp)

/-- Projector matrix $\mathbf{P} = \mathbf{I}_r -
\frac{(\mathbf{A}\boldsymbol{\zeta})^{\otimes 2}}{\|\mathbf{A}\boldsymbol{\zeta}\|_2^2}$
in Proposition 3 (`prop:projTE_h`). -/
def ellipsoidProjMatrix [DecidableEq r] (A : Matrix r r ℝ) (ζ : EuclideanSpace ℝ r) :
    Matrix r r ℝ :=
  (1 : Matrix r r ℝ) -
    (1 / ‖WithLp.toLp 2 (A *ᵥ ζ.ofLp)‖ ^ 2) • Matrix.vecMulVec (A *ᵥ ζ.ofLp) (A *ᵥ ζ.ofLp)

theorem projEllipsoidTangent_eq_mulVec [DecidableEq r] (A : Matrix r r ℝ)
    (ζ ξ : EuclideanSpace ℝ r) :
    projEllipsoidTangent A ζ ξ = WithLp.toLp 2 (ellipsoidProjMatrix A ζ *ᵥ ξ.ofLp) := by
  have hout := vecMulVec_mulVec_eq_inner_smul
    (WithLp.toLp 2 (A *ᵥ ζ.ofLp)) (WithLp.toLp 2 (A *ᵥ ζ.ofLp)) ξ
  ext i
  have hout_i := congr_arg (fun y : EuclideanSpace ℝ r ↦ y.ofLp i) hout
  simp only [projEllipsoidTangent, ellipsoidProjMatrix, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, PiLp.sub_apply, PiLp.smul_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul] at hout_i ⊢
  rw [hout_i]
  ring

theorem projEllipsoidTangent_eq_sub_adjoint (A : Matrix r r ℝ) (ζ ξ : EuclideanSpace ℝ r) :
    projEllipsoidTangent A ζ ξ =
      ξ - ellipsoidDiffAdjoint A ζ (ellipsoidCovector A ζ ξ) := by
  simp only [projEllipsoidTangent, ellipsoidDiffAdjoint, ellipsoidCovector]
  congr 1
  congr 1
  ring

/-- Proposition 3 (`prop:projTE_h`, range):
$\proj_{T_{\boldsymbol{\zeta}}\mathcal{E}_{\mathbf{A}}^{r-1}}$ maps into
$T_{\boldsymbol{\zeta}}\mathcal{E}_{\mathbf{A}}^{r-1}$. -/
theorem projEllipsoidTangent_mem (A : Matrix r r ℝ) (ζ ξ : EuclideanSpace ℝ r)
    (hne : WithLp.toLp 2 (A *ᵥ ζ.ofLp) ≠ 0) :
    projEllipsoidTangent A ζ ξ ∈ ellipsoidTangentSpace A ζ := by
  rw [mem_ellipsoidTangentSpace_iff, projEllipsoidTangent, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hv0 : ‖WithLp.toLp 2 (A *ᵥ ζ.ofLp)‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  field_simp [hv0]
  ring

theorem projEllipsoidTangent_eq_self_iff (A : Matrix r r ℝ) (ζ ξ : EuclideanSpace ℝ r)
    (hne : WithLp.toLp 2 (A *ᵥ ζ.ofLp) ≠ 0) :
    projEllipsoidTangent A ζ ξ = ξ ↔ ξ ∈ ellipsoidTangentSpace A ζ := by
  rw [mem_ellipsoidTangentSpace_iff, projEllipsoidTangent, sub_eq_self, smul_eq_zero,
    div_eq_zero_iff, pow_eq_zero_iff (by norm_num), norm_eq_zero]
  simp [hne]

/-- Proposition 3 (`prop:projTE_h`, idempotence):
$\proj_{T_{\boldsymbol{\zeta}}\mathcal{E}_{\mathbf{A}}^{r-1}}^2 =
\proj_{T_{\boldsymbol{\zeta}}\mathcal{E}_{\mathbf{A}}^{r-1}}$. -/
theorem projEllipsoidTangent_idempotent (A : Matrix r r ℝ) (ζ ξ : EuclideanSpace ℝ r)
    (hne : WithLp.toLp 2 (A *ᵥ ζ.ofLp) ≠ 0) :
    projEllipsoidTangent A ζ (projEllipsoidTangent A ζ ξ) = projEllipsoidTangent A ζ ξ :=
  (projEllipsoidTangent_eq_self_iff A ζ (projEllipsoidTangent A ζ ξ) hne).mpr
    (projEllipsoidTangent_mem A ζ ξ hne)

/-- Proposition 3 (`prop:projTE_h`, symmetry of $\mathbf{P}$): $\mathbf{P}^\top = \mathbf{P}$. -/
theorem ellipsoidProjMatrix_isSymm [DecidableEq r] (A : Matrix r r ℝ) (ζ : EuclideanSpace ℝ r) :
    (ellipsoidProjMatrix A ζ).IsSymm := by
  ext i j
  simp only [ellipsoidProjMatrix, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, eq_comm]
  ring

/-- Proposition 3 (`prop:projTE_h`, orthogonality):
$\langle \boldsymbol{\xi} -
\proj_{T_{\boldsymbol{\zeta}}\mathcal{E}_{\mathbf{A}}^{r-1}}(\boldsymbol{\xi}),
\mathbf{y} \rangle = 0$ for all
$\mathbf{y} \in T_{\boldsymbol{\zeta}}\mathcal{E}_{\mathbf{A}}^{r-1}$. -/
theorem projEllipsoidTangent_orthogonal (A : Matrix r r ℝ) (ζ ξ : EuclideanSpace ℝ r)
    {y : EuclideanSpace ℝ r} (hy : y ∈ ellipsoidTangentSpace A ζ) :
    ⟪ξ - projEllipsoidTangent A ζ ξ, y⟫ = 0 := by
  rw [mem_ellipsoidTangentSpace_iff] at hy
  have hsub : ξ - projEllipsoidTangent A ζ ξ =
      (⟪WithLp.toLp 2 (A *ᵥ ζ.ofLp), ξ⟫ / ‖WithLp.toLp 2 (A *ᵥ ζ.ofLp)‖ ^ 2) •
        WithLp.toLp 2 (A *ᵥ ζ.ofLp) := by
    simp [projEllipsoidTangent]
  rw [hsub, real_inner_smul_left, hy, mul_zero]

/-- Proposition 3 (`prop:projTE_h`, equivalence with canonical orthogonal projection):
$\proj_{T_{\boldsymbol{\zeta}}\mathcal{E}_{\mathbf{A}}^{r-1}}$ agrees with Mathlib's
`Submodule.starProjection`. -/
theorem projEllipsoidTangent_eq_starProjection (A : Matrix r r ℝ) (ζ ξ : EuclideanSpace ℝ r)
    (hne : WithLp.toLp 2 (A *ᵥ ζ.ofLp) ≠ 0) :
    projEllipsoidTangent A ζ ξ = (ellipsoidTangentSpace A ζ).starProjection ξ := by
  symm
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (projEllipsoidTangent_mem A ζ ξ hne)
    (fun y hy ↦ projEllipsoidTangent_orthogonal A ζ ξ hy)

end EllipsoidTangentAndProjection

section EllipsoidRetraction

variable {r : Type*} [Fintype r]

/-- Metric retraction $\mathcal{R}_{\boldsymbol{\zeta}}(\boldsymbol{\xi}) =
(\boldsymbol{\zeta} + \boldsymbol{\xi}) / \|\boldsymbol{\zeta} + \boldsymbol{\xi}\|_{\mathcal{E}}$
onto $\mathcal{E}_{\mathbf{A}}^{r-1}$ (`prop:restract_h`). -/
def retractEllipsoid (A : Matrix r r ℝ) (ζ ξ : EuclideanSpace ℝ r) :
    EuclideanSpace ℝ r :=
  (1 / ellipsoidNorm A (ζ + ξ)) • (ζ + ξ)

theorem ellipsoidInner_add_self_of_mem_tangent {A : Matrix r r ℝ} (hA : A.IsSymm)
    {ζ ξ : EuclideanSpace ℝ r} (hζ : ζ ∈ ellipsoidSet A)
    (hξ : ξ ∈ ellipsoidTangentSpace A ζ) :
    ellipsoidInner A (ζ + ξ) (ζ + ξ) = 1 + ellipsoidInner A ξ ξ := by
  rw [ellipsoidInner_add_left, ellipsoidInner_add_right, ellipsoidInner_add_right]
  have h1 : ellipsoidInner A ζ ζ = 1 := hζ
  have h2 : ellipsoidInner A ζ ξ = 0 := (mem_ellipsoidTangentSpace_iff A ζ ξ).mp hξ
  have h3 : ellipsoidInner A ξ ζ = 0 := by
    rw [ellipsoidInner_symm hA]
    exact h2
  linarith

/-- Equation `(prop:retract_ellipse)`: for $\boldsymbol{\zeta} \in \mathcal{E}_{\mathbf{A}}^{r-1}$
and $\boldsymbol{\xi} \in T_{\boldsymbol{\zeta}}\mathcal{E}_{\mathbf{A}}^{r-1}$,
$\mathcal{R}_{\boldsymbol{\zeta}}(\boldsymbol{\xi}) =
(\boldsymbol{\zeta} + \boldsymbol{\xi}) / \sqrt{1 + \|\boldsymbol{\xi}\|_{\mathcal{E}}^2}$. -/
theorem retractEllipsoid_eq_div_sqrt {A : Matrix r r ℝ} (hA : A.PosDef)
    {ζ ξ : EuclideanSpace ℝ r} (hζ : ζ ∈ ellipsoidSet A)
    (hξ : ξ ∈ ellipsoidTangentSpace A ζ) :
    retractEllipsoid A ζ ξ =
      (1 / Real.sqrt (1 + ellipsoidNorm A ξ ^ 2)) • (ζ + ξ) := by
  have hnorm_eq : ellipsoidNorm A (ζ + ξ) = Real.sqrt (1 + ellipsoidNorm A ξ ^ 2) := by
    rw [ellipsoidNorm, ellipsoidInner_add_self_of_mem_tangent hA.1.isSymm hζ hξ,
      ellipsoidNorm_sq hA ξ]
  rw [retractEllipsoid, hnorm_eq]

/-- Proposition 4 (`prop:restract_h`, range): $\mathcal{R}_{\boldsymbol{\zeta}}(\boldsymbol{\xi})
\in \mathcal{E}_{\mathbf{A}}^{r-1}$ for all $\boldsymbol{\zeta} \in \mathcal{E}_{\mathbf{A}}^{r-1}$
and $\boldsymbol{\xi} \in T_{\boldsymbol{\zeta}}\mathcal{E}_{\mathbf{A}}^{r-1}$. -/
theorem retractEllipsoid_mem {A : Matrix r r ℝ} (hA : A.PosDef)
    {ζ ξ : EuclideanSpace ℝ r} (hζ : ζ ∈ ellipsoidSet A)
    (hξ : ξ ∈ ellipsoidTangentSpace A ζ) :
    retractEllipsoid A ζ ξ ∈ ellipsoidSet A := by
  rw [retractEllipsoid_eq_div_sqrt hA hζ hξ]
  have hnn : 0 ≤ ellipsoidNorm A ξ ^ 2 := sq_nonneg _
  have hpos : 0 < 1 + ellipsoidNorm A ξ ^ 2 := by linarith
  have hs0 : Real.sqrt (1 + ellipsoidNorm A ξ ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hpos)
  change ellipsoidInner A ((1 / Real.sqrt (1 + ellipsoidNorm A ξ ^ 2)) • (ζ + ξ))
      ((1 / Real.sqrt (1 + ellipsoidNorm A ξ ^ 2)) • (ζ + ξ)) = 1
  rw [ellipsoidInner_smul_left, ellipsoidInner_smul_right,
    ellipsoidInner_add_self_of_mem_tangent hA.1.isSymm hζ hξ, ellipsoidNorm_sq hA ξ]
  have hsq : Real.sqrt (1 + ellipsoidInner A ξ ξ) ^ 2 = 1 + ellipsoidInner A ξ ξ :=
    Real.sq_sqrt (by linarith [ellipsoidInner_nonneg hA ξ])
  have hs0' : Real.sqrt (1 + ellipsoidInner A ξ ξ) ≠ 0 := by
    rw [← ellipsoidNorm_sq hA ξ]; exact hs0
  field_simp [hs0']
  linarith [hsq]

/-- Proposition 4 (`prop:restract_h`, Appendix B curve derivative): for
$\boldsymbol{\zeta} \in \mathcal{E}_{\mathbf{A}}^{r-1}$ and
$\boldsymbol{\xi} \in T_{\boldsymbol{\zeta}}\mathcal{E}_{\mathbf{A}}^{r-1}$, the curve
$c(t) = \mathcal{R}_{\boldsymbol{\zeta}}(t\boldsymbol{\xi})$ lies in
$\mathcal{E}_{\mathbf{A}}^{r-1}$ for all $t \in \mathbb{R}$ and satisfies
$c(0) = \boldsymbol{\zeta}$ and $c'(0) = \boldsymbol{\xi}$. -/
theorem hasDerivAt_retractEllipsoid_curve {A : Matrix r r ℝ} (hA : A.PosDef)
    {ζ ξ : EuclideanSpace ℝ r} (hζ : ζ ∈ ellipsoidSet A)
    (hξ : ξ ∈ ellipsoidTangentSpace A ζ) :
    (∀ t : ℝ, retractEllipsoid A ζ (t • ξ) ∈ ellipsoidSet A) ∧
      retractEllipsoid A ζ ((0 : ℝ) • ξ) = ζ ∧
      HasDerivAt (fun t : ℝ ↦ retractEllipsoid A ζ (t • ξ)) ξ 0 := by
  have ht_tan : ∀ t : ℝ, t • ξ ∈ ellipsoidTangentSpace A ζ :=
    fun t ↦ (ellipsoidTangentSpace A ζ).smul_mem t hξ
  have hnorm_t : ∀ t : ℝ, ellipsoidNorm A (t • ξ) ^ 2 = t ^ 2 * ellipsoidNorm A ξ ^ 2 := by
    intro t
    rw [ellipsoidNorm_sq hA, ellipsoidInner_smul_left, ellipsoidInner_smul_right,
      ellipsoidNorm_sq hA]
    ring
  refine ⟨fun t ↦ retractEllipsoid_mem hA hζ (ht_tan t), ?_, ?_⟩
  · rw [retractEllipsoid_eq_div_sqrt hA hζ (ht_tan 0)]
    simp [ellipsoidNorm, ellipsoidInner]
  · have hcurve : (fun t : ℝ ↦ retractEllipsoid A ζ (t • ξ)) =
        fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2 * ellipsoidNorm A ξ ^ 2))⁻¹ • (ζ + t • ξ) := by
      ext t
      rw [retractEllipsoid_eq_div_sqrt hA hζ (ht_tan t), one_div, hnorm_t t]
    rw [hcurve]
    have hpoly : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 * ellipsoidNorm A ξ ^ 2)
        ((2 * 0) * ellipsoidNorm A ξ ^ 2) 0 := by
      simpa using
        (((hasDerivAt_pow 2 (0 : ℝ)).mul_const (ellipsoidNorm A ξ ^ 2)).const_add (1 : ℝ))
    have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2 * ellipsoidNorm A ξ ^ 2))
        (((2 * (0 : ℝ)) * ellipsoidNorm A ξ ^ 2) /
          (2 * Real.sqrt (1 + (0 : ℝ) ^ 2 * ellipsoidNorm A ξ ^ 2))) 0 :=
      hpoly.sqrt (by norm_num)
    have hinv : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2 * ellipsoidNorm A ξ ^ 2))⁻¹)
        (-(((2 * (0 : ℝ)) * ellipsoidNorm A ξ ^ 2) /
            (2 * Real.sqrt (1 + (0 : ℝ) ^ 2 * ellipsoidNorm A ξ ^ 2))) /
          (Real.sqrt (1 + (0 : ℝ) ^ 2 * ellipsoidNorm A ξ ^ 2)) ^ 2) 0 :=
      hsqrt.inv (by norm_num)
    have hvec : HasDerivAt (fun t : ℝ ↦ ζ + t • ξ) ((1 : ℝ) • ξ) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add ζ
    have hprod := hinv.smul hvec
    convert hprod using 1
    simp

end EllipsoidRetraction

section HRMUpdate

variable {m r : Type*} [Fintype m] [Fintype r]

/-- Positive part $\grad^+ \phi(\mathbf{h}) =
\frac{\langle \mathbf{A}\mathbf{h}, \mathbf{W}^\top\mathbf{m}_{:j} \rangle}
{\|\mathbf{A}\mathbf{h}\|_2^2} \mathbf{A}\mathbf{h}$ (with $\mathbf{A} = \mathbf{W}^\top\mathbf{W}$)
of the Riemannian gradient in Section 3.1. -/
def riemannianGradPhiPos (W : Matrix m r ℝ) (mCol : EuclideanSpace ℝ m)
    (h : EuclideanSpace ℝ r) : EuclideanSpace ℝ r :=
  let Ah := WithLp.toLp 2 ((Wᵀ * W) *ᵥ h.ofLp)
  let Wtm := WithLp.toLp 2 (Wᵀ *ᵥ mCol.ofLp)
  (⟪Ah, Wtm⟫ / ‖Ah‖ ^ 2) • Ah

theorem riemannianGradPhiPos_def (W : Matrix m r ℝ) (mCol : EuclideanSpace ℝ m)
    (h : EuclideanSpace ℝ r) :
    riemannianGradPhiPos W mCol h =
      (⟪WithLp.toLp 2 ((Wᵀ * W) *ᵥ h.ofLp), WithLp.toLp 2 (Wᵀ *ᵥ mCol.ofLp)⟫ /
        ‖WithLp.toLp 2 ((Wᵀ * W) *ᵥ h.ofLp)‖ ^ 2) •
        WithLp.toLp 2 ((Wᵀ * W) *ᵥ h.ofLp) :=
  rfl

/-- Negative part $\grad^- \phi(\mathbf{h}) = \mathbf{W}^\top \mathbf{m}_{:j}$
of the Riemannian gradient in Section 3.1. -/
def riemannianGradPhiNeg (W : Matrix m r ℝ) (mCol : EuclideanSpace ℝ m) :
    EuclideanSpace ℝ r :=
  WithLp.toLp 2 (Wᵀ *ᵥ mCol.ofLp)

omit [Fintype r] in
theorem riemannianGradPhiNeg_def (W : Matrix m r ℝ) (mCol : EuclideanSpace ℝ m) :
    riemannianGradPhiNeg W mCol = WithLp.toLp 2 (Wᵀ *ᵥ mCol.ofLp) :=
  rfl

/-- Riemannian gradient decomposition $\grad \phi(\mathbf{h}) =
\proj_{T_{\mathbf{h}}\mathcal{E}_{\mathbf{W}^\top\mathbf{W}}^{r-1}}(-\mathbf{W}^\top\mathbf{m}_{:j})
= \grad^+ \phi(\mathbf{h}) - \grad^- \phi(\mathbf{h})$ (Section 3.1). -/
theorem riemannianGradPhi_eq_sub (W : Matrix m r ℝ) (mCol : EuclideanSpace ℝ m)
    (h : EuclideanSpace ℝ r) :
    projEllipsoidTangent (Wᵀ * W) h (-riemannianGradPhiNeg W mCol) =
      riemannianGradPhiPos W mCol h - riemannianGradPhiNeg W mCol := by
  simp only [projEllipsoidTangent, riemannianGradPhiPos, riemannianGradPhiNeg, inner_neg_right,
    neg_div, neg_smul]
  abel

omit [Fintype r] in
theorem riemannianGradPhiNeg_nonneg {W : Matrix m r ℝ} (hW : W.IsEntrywiseNonneg)
    {mCol : EuclideanSpace ℝ m} (hm : ∀ i, 0 ≤ mCol.ofLp i) (k : r) :
    0 ≤ (riemannianGradPhiNeg W mCol).ofLp k := by
  simp only [riemannianGradPhiNeg, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hW i k) (hm i)

theorem riemannianGradPhiPos_nonneg {W : Matrix m r ℝ} (hW : W.IsEntrywiseNonneg)
    {mCol : EuclideanSpace ℝ m} (hm : ∀ i, 0 ≤ mCol.ofLp i)
    {h : EuclideanSpace ℝ r} (hh : ∀ k, 0 ≤ h.ofLp k) (k : r) :
    0 ≤ (riemannianGradPhiPos W mCol h).ofLp k := by
  have hA : (Wᵀ * W).IsEntrywiseNonneg := hW.transpose.mul hW
  have hAh : ∀ a, 0 ≤ ((Wᵀ * W) *ᵥ h.ofLp) a := by
    intro a
    exact Finset.sum_nonneg fun b _ ↦ mul_nonneg (hA a b) (hh b)
  have hWtm : ∀ a, 0 ≤ (Wᵀ *ᵥ mCol.ofLp) a :=
    riemannianGradPhiNeg_nonneg hW hm
  have hinner :
      0 ≤ ⟪WithLp.toLp 2 ((Wᵀ * W) *ᵥ h.ofLp), WithLp.toLp 2 (Wᵀ *ᵥ mCol.ofLp)⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hWtm a) (hAh a)
  simp only [riemannianGradPhiPos, PiLp.smul_apply, smul_eq_mul]
  exact mul_nonneg (div_nonneg hinner (sq_nonneg _)) (hAh k)

/-- Explicit RMU update for a column $\mathbf{h}_{:j}$ over the ellipsoid
$\mathcal{E}_{\mathbf{W}^\top\mathbf{W}}^{r-1}$ (Section 3.1):
$$\mathbf{h}_{k+1} = \frac{\mathbf{z}}
{\|\mathbf{z}\|_{\mathcal{E}_{\mathbf{W}^\top\mathbf{W}}^{r-1}}}, \quad
\mathbf{z} = \mathbf{h}_k \odot \grad^- \phi(\mathbf{h}_k) \oslash
\grad^+ \phi(\mathbf{h}_k).$$ -/
def rmuUpdateH (W : Matrix m r ℝ) (mCol : EuclideanSpace ℝ m)
    (h : EuclideanSpace ℝ r) : EuclideanSpace ℝ r :=
  let z := WithLp.toLp 2 (rmuMultiplicativeRatio h.ofLp
    (riemannianGradPhiPos W mCol h).ofLp (riemannianGradPhiNeg W mCol).ofLp)
  (1 / ellipsoidNorm (Wᵀ * W) z) • z

/-- The $h$-subproblem RMU update preserves entrywise nonnegativity
$\mathbf{h}_{k+1} \ge \mathbf{0}$. -/
theorem rmuUpdateH_nonneg {W : Matrix m r ℝ} (hW : W.IsEntrywiseNonneg)
    {mCol : EuclideanSpace ℝ m} (hm : ∀ i, 0 ≤ mCol.ofLp i)
    {h : EuclideanSpace ℝ r} (hh : ∀ k, 0 ≤ h.ofLp k) (k : r) :
    0 ≤ (rmuUpdateH W mCol h).ofLp k := by
  simp only [rmuUpdateH, PiLp.smul_apply, smul_eq_mul, rmuMultiplicativeRatio_apply]
  exact mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))
    (div_nonneg
      (mul_nonneg (hh k) (riemannianGradPhiNeg_nonneg hW hm k))
      (riemannianGradPhiPos_nonneg hW hm hh k))

/-- When $\mathbf{W}$ has full column rank and the multiplicative ratio vector $\mathbf{z}$ is
nonzero, the $h$-subproblem RMU update lies on the ellipsoid
$\mathcal{E}_{\mathbf{W}^\top\mathbf{W}}^{r-1}$. -/
theorem rmuUpdateH_mem_ellipsoid {W : Matrix m r ℝ} (hW : Function.Injective W.mulVec)
    (mCol : EuclideanSpace ℝ m) (h : EuclideanSpace ℝ r)
    (hz : WithLp.toLp 2 (rmuMultiplicativeRatio h.ofLp
      (riemannianGradPhiPos W mCol h).ofLp (riemannianGradPhiNeg W mCol).ofLp) ≠ 0) :
    rmuUpdateH W mCol h ∈ ellipsoidSet (Wᵀ * W) := by
  have hA := posDef_transpose_mul_self_of_injective hW
  set z := WithLp.toLp 2 (rmuMultiplicativeRatio h.ofLp
    (riemannianGradPhiPos W mCol h).ofLp (riemannianGradPhiNeg W mCol).ofLp)
  have hn0 : ellipsoidNorm (Wᵀ * W) z ≠ 0 := (ellipsoidNorm_eq_zero_iff hA z).not.mpr hz
  change ellipsoidInner (Wᵀ * W) ((1 / ellipsoidNorm (Wᵀ * W) z) • z)
      ((1 / ellipsoidNorm (Wᵀ * W) z) • z) = 1
  rw [ellipsoidInner_smul_left, ellipsoidInner_smul_right, ← ellipsoidNorm_sq hA z]
  field_simp [hn0]

end HRMUpdate

end Papers.arxiv_2405_12823
