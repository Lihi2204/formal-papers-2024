module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Aspeel, Necmiye Ozay, "A Simulation
   Preorder for Koopman-like Lifted Control Systems", arXiv:2401.14909 (v2),
   https://arxiv.org/abs/2401.14909. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Convex.Polytope.Flags
public import PaperLib.Geometry.Convex.RegularPolytope
public import PaperLib.Geometry.Convex.Zonotope
public import Papers.arxiv_2401_14909.UnliftedVerification
public import TauCeti.Analysis.Convex.Polyhedron.Pi.Basic

/-!
# Block Vector and Matrix Decompositions and Affine Comparison Assumptions

Formalizes the block vector and matrix decompositions into output coordinates
$x \in \mathbb{R}^{n_{\mathcal{X}}}$ and auxiliary lifted coordinates
$\bar{x} \in \mathbb{R}^{n_{\mathcal{A}} - n_{\mathcal{X}}}$, Assumption 2, affine refinement maps
$\rho(z) = R z \oplus W_\rho$, reduced affine refinement maps
$\rho(z) = \{z_{1:n_{\mathcal{X}}}\} \times (R^{\bar{x}:} z \oplus W_\rho^{\bar{x}})$, and the
four finite-dimensional conditions (10a)–(10d) from Section 4.2 of
Antoine Aspeel and Necmiye Ozay, *A Simulation Preorder for Koopman-like Lifted Control Systems*
(`arXiv:2401.14909v2`).

## Main declarations

- `Papers.arxiv_2401_14909.fstBlock`, `Papers.arxiv_2401_14909.sndBlock`,
  `Papers.arxiv_2401_14909.joinBlock`, `Papers.arxiv_2401_14909.blockProd`,
  `Papers.arxiv_2401_14909.projMatrix`
- `Papers.arxiv_2401_14909.blockXX`, `Papers.arxiv_2401_14909.blockXBar`,
  `Papers.arxiv_2401_14909.blockBarX`, `Papers.arxiv_2401_14909.blockBarBar`,
  `Papers.arxiv_2401_14909.blockColX`, `Papers.arxiv_2401_14909.blockColBar`,
  `Papers.arxiv_2401_14909.blockRowX`, `Papers.arxiv_2401_14909.blockRowBar`,
  `Papers.arxiv_2401_14909.mulVec_joinBlock`, `Papers.arxiv_2401_14909.image_mulVec_blockProd`
- `Papers.arxiv_2401_14909.AffineSystemAssumption`,
  `Papers.arxiv_2401_14909.AffineSystemAssumption.isAffine`,
  `Papers.arxiv_2401_14909.AffineComparisonAssumption`,
  `Papers.arxiv_2401_14909.affineRefinementMap`,
  `Papers.arxiv_2401_14909.IsAffineRefinementMap`,
  `Papers.arxiv_2401_14909.reducedAffineRefinementMap`,
  `Papers.arxiv_2401_14909.reducedAffineRefinementMap_eq_affineRefinementMap`,
  `Papers.arxiv_2401_14909.AffineOrderConditions`
- `Papers.arxiv_2401_14909.Icc_eq_pi_Icc`,
  `Papers.arxiv_2401_14909.isConvexPolyhedron_Icc`,
  `Papers.arxiv_2401_14909.isPolytope_Icc`,
  `Papers.arxiv_2401_14909.isFullDimensional_Icc`,
  `Papers.arxiv_2401_14909.blockProd_singleton_zero_Icc`

## Source correspondence

In `arxiv_v2.tex` (`arXiv:2401.14909v2`):
- `\label{sec:computation:affine}`, `\label{assumption:computation:affine}` (lines 346–363):
  `fstBlock`, `sndBlock`, `joinBlock`, `projMatrix`, `AffineSystemAssumption`,
  `AffineComparisonAssumption`, `Icc_eq_pi_Icc`, `isConvexPolyhedron_Icc`, `isPolytope_Icc`,
  `isFullDimensional_Icc`.
- Affine refinement maps $\rho(z) = R z \oplus W_\rho$ and block matrix decompositions
  (lines 364–377): `affineRefinementMap`, `IsAffineRefinementMap`, `blockXX`, `blockXBar`,
  `blockBarX`, `blockBarBar`, `blockColX`, `blockColBar`, `blockRowX`, `blockRowBar`.
- `\label{eq:order:affine}`, `\label{eq:order:affine:dyn:x_bar}` (lines 380–390):
  `reducedAffineRefinementMap`, `reducedAffineRefinementMap_eq_affineRefinementMap`,
  `AffineOrderConditions`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2401_14909

open Set Function Matrix BigOperators
open scoped Pointwise

/-! ### Block Vector and Matrix Decompositions -/

section BlockDecompositions

variable {nX mBar nBar : ℕ} {m n : Type*}

/-- The first block `z_{1:n_X} ∈ ℝ^{n_X}` of a block vector `z ∈ ℝ^{n_X + nBar}`. -/
def fstBlock (z : Fin (nX + nBar) → ℝ) : Fin nX → ℝ :=
  fun i ↦ z (Fin.castAdd nBar i)

@[simp, grind =]
theorem fstBlock_apply (z : Fin (nX + nBar) → ℝ) (i : Fin nX) :
    fstBlock z i = z (Fin.castAdd nBar i) := rfl

/-- The second block `z^{\bar{x}} ∈ ℝ^{nBar}` of a block vector `z ∈ ℝ^{n_X + nBar}`. -/
def sndBlock (z : Fin (nX + nBar) → ℝ) : Fin nBar → ℝ :=
  fun j ↦ z (Fin.natAdd nX j)

@[simp, grind =]
theorem sndBlock_apply (z : Fin (nX + nBar) → ℝ) (j : Fin nBar) :
    sndBlock z j = z (Fin.natAdd nX j) := rfl

/-- Block concatenation `[x; xBar] ∈ ℝ^{n_X + nBar}` of `x ∈ ℝ^{n_X}` and `xBar ∈ ℝ^{nBar}`. -/
def joinBlock (x : Fin nX → ℝ) (xBar : Fin nBar → ℝ) : Fin (nX + nBar) → ℝ :=
  Fin.addCases x xBar

@[simp, grind =]
theorem joinBlock_apply_castAdd (x : Fin nX → ℝ) (xBar : Fin nBar → ℝ) (i : Fin nX) :
    joinBlock x xBar (Fin.castAdd nBar i) = x i := by
  simp [joinBlock]

@[simp, grind =]
theorem joinBlock_apply_natAdd (x : Fin nX → ℝ) (xBar : Fin nBar → ℝ) (j : Fin nBar) :
    joinBlock x xBar (Fin.natAdd nX j) = xBar j := by
  simp [joinBlock]

@[simp, grind =]
theorem fstBlock_joinBlock (x : Fin nX → ℝ) (xBar : Fin nBar → ℝ) :
    fstBlock (joinBlock x xBar) = x := by
  ext i
  simp [fstBlock, joinBlock]

@[simp, grind =]
theorem sndBlock_joinBlock (x : Fin nX → ℝ) (xBar : Fin nBar → ℝ) :
    sndBlock (joinBlock x xBar) = xBar := by
  ext j
  simp [sndBlock, joinBlock]

@[simp, grind =]
theorem joinBlock_fstBlock_sndBlock (z : Fin (nX + nBar) → ℝ) :
    joinBlock (fstBlock z) (sndBlock z) = z := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [fstBlock, sndBlock, joinBlock]

@[simp]
theorem fstBlock_add (z₁ z₂ : Fin (nX + nBar) → ℝ) :
    fstBlock (z₁ + z₂) = fstBlock z₁ + fstBlock z₂ := rfl

@[simp]
theorem sndBlock_add (z₁ z₂ : Fin (nX + nBar) → ℝ) :
    sndBlock (z₁ + z₂) = sndBlock z₁ + sndBlock z₂ := rfl

@[simp]
theorem fstBlock_sub (z₁ z₂ : Fin (nX + nBar) → ℝ) :
    fstBlock (z₁ - z₂) = fstBlock z₁ - fstBlock z₂ := rfl

@[simp]
theorem sndBlock_sub (z₁ z₂ : Fin (nX + nBar) → ℝ) :
    sndBlock (z₁ - z₂) = sndBlock z₁ - sndBlock z₂ := rfl

@[simp]
theorem fstBlock_zero :
    fstBlock (0 : Fin (nX + nBar) → ℝ) = 0 := rfl

@[simp]
theorem sndBlock_zero :
    sndBlock (0 : Fin (nX + nBar) → ℝ) = 0 := rfl

@[simp]
theorem joinBlock_add (x₁ x₂ : Fin nX → ℝ) (y₁ y₂ : Fin nBar → ℝ) :
    joinBlock (x₁ + x₂) (y₁ + y₂) = joinBlock x₁ y₁ + joinBlock x₂ y₂ := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [joinBlock]

@[simp]
theorem joinBlock_zero :
    joinBlock (0 : Fin nX → ℝ) (0 : Fin nBar → ℝ) = 0 := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [joinBlock]

/-- Linear map wrapper for `sndBlock : ℝ^{n_X + nBar} →ₗ[ℝ] ℝ^{nBar}`. -/
def sndBlockLinearMap (nX nBar : ℕ) : (Fin (nX + nBar) → ℝ) →ₗ[ℝ] (Fin nBar → ℝ) where
  toFun := sndBlock
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl

@[simp]
theorem sndBlockLinearMap_apply (nX nBar : ℕ) (z : Fin (nX + nBar) → ℝ) :
    sndBlockLinearMap nX nBar z = sndBlock z := rfl

/-- The second block projection `sndBlock` does not increase the supremum norm. -/
theorem norm_sndBlock_le (z : Fin (nX + nBar) → ℝ) :
    ‖sndBlock z‖ ≤ ‖z‖ :=
  pi_norm_le_iff_of_nonneg (norm_nonneg z) |>.mpr fun j ↦ norm_le_pi_norm z (Fin.natAdd nX j)

/-- `joinBlock 0` preserves the supremum norm. -/
theorem norm_joinBlock_zero_le (w : Fin nBar → ℝ) :
    ‖joinBlock (0 : Fin nX → ℝ) w‖ ≤ ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun k ↦ ?_
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp [joinBlock]
  · simpa [joinBlock] using norm_le_pi_norm w j

/-- If `W_ρ` is metrically bounded in `ℝ^{n_X + nBar}`, then `sndBlock '' W_ρ` is metrically
bounded in `ℝ^{nBar}`. -/
theorem isBounded_image_sndBlock {W_ρ : Set (Fin (nX + nBar) → ℝ)}
    (hbdd : Bornology.IsBounded W_ρ) :
    Bornology.IsBounded (sndBlock '' W_ρ) := by
  rcases hbdd.subset_closedBall 0 with ⟨r, hr⟩
  refine (Metric.isBounded_closedBall (x := (0 : Fin nBar → ℝ)) (r := r)).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  have hzr : ‖z‖ ≤ r := by simpa using hr hz
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact le_trans (norm_sndBlock_le z) hzr

/-- If `W` is metrically bounded, then its linear image `(R *ᵥ ·) '' W` under a matrix `R` is
metrically bounded. -/
theorem isBounded_image_mulVec {pDim qDim : ℕ}
    (R : Matrix (Fin pDim) (Fin qDim) ℝ) {W : Set (Fin qDim → ℝ)}
    (hbdd : Bornology.IsBounded W) :
    Bornology.IsBounded ((R *ᵥ ·) '' W) := by
  rcases hbdd.subset_closedBall 0 with ⟨r, hr⟩
  let C : ℝ := ∑ i : Fin pDim, ∑ j : Fin qDim, |R i j|
  refine (Metric.isBounded_closedBall (x := (0 : Fin pDim → ℝ)) (r := C * |r|)).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  have hzr : ‖z‖ ≤ |r| := le_trans (by simpa using hr hz) (le_abs_self r)
  simp only [Metric.mem_closedBall, dist_zero_right]
  have hC_nonneg : 0 ≤ C * |r| :=
    mul_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
      (abs_nonneg r)
  refine (pi_norm_le_iff_of_nonneg hC_nonneg).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  calc
    |(R *ᵥ z) i| = |∑ j : Fin qDim, R i j * z j| := rfl
    _ ≤ ∑ j : Fin qDim, |R i j * z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin qDim, |R i j| * |r| := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z j) hzr)
        (abs_nonneg _)
    _ = (∑ j : Fin qDim, |R i j|) * |r| := by rw [← Finset.sum_mul]
    _ ≤ C * |r| := by
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg r)
      exact Finset.single_le_sum
        (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (R k j))
        (Finset.mem_univ i)

/-- The block Cartesian product `Sx × Sbar ⊆ ℝ^{n_X + nBar}` of `Sx ⊆ ℝ^{n_X}` and
`Sbar ⊆ ℝ^{nBar}`. -/
def blockProd (Sx : Set (Fin nX → ℝ)) (Sbar : Set (Fin nBar → ℝ)) :
    Set (Fin (nX + nBar) → ℝ) :=
  {z | fstBlock z ∈ Sx ∧ sndBlock z ∈ Sbar}

@[simp, grind =]
theorem mem_blockProd_iff {Sx : Set (Fin nX → ℝ)} {Sbar : Set (Fin nBar → ℝ)}
    {z : Fin (nX + nBar) → ℝ} :
    z ∈ blockProd Sx Sbar ↔ fstBlock z ∈ Sx ∧ sndBlock z ∈ Sbar := Iff.rfl

@[grind =]
theorem joinBlock_mem_blockProd_iff {Sx : Set (Fin nX → ℝ)} {Sbar : Set (Fin nBar → ℝ)}
    {x : Fin nX → ℝ} {xBar : Fin nBar → ℝ} :
    joinBlock x xBar ∈ blockProd Sx Sbar ↔ x ∈ Sx ∧ xBar ∈ Sbar := by
  simp [blockProd]

/-- `blockProd {0} Sbar` is the image of `Sbar` under `joinBlock 0`. -/
theorem blockProd_singleton_zero_eq_image (Sbar : Set (Fin nBar → ℝ)) :
    blockProd ({0} : Set (Fin nX → ℝ)) Sbar = joinBlock 0 '' Sbar := by
  ext z
  constructor
  · rintro ⟨hz1, hz2⟩
    rw [mem_singleton_iff] at hz1
    refine ⟨sndBlock z, hz2, ?_⟩
    rw [← hz1, joinBlock_fstBlock_sndBlock]
  · rintro ⟨w, hw, rfl⟩
    simp [hw]

/-- If `Sbar` is a convex polytope in `ℝ^{nBar}`, then `blockProd {0} Sbar` is a convex polytope
in `ℝ^{n_X + nBar}`. -/
theorem isPolytope_blockProd_singleton_zero {Sbar : Set (Fin nBar → ℝ)}
    (hpoly : Convex.IsPolytope Sbar) :
    Convex.IsPolytope (blockProd ({0} : Set (Fin nX → ℝ)) Sbar) := by
  let L : (Fin nBar → ℝ) →ₗ[ℝ] (Fin (nX + nBar) → ℝ) :=
    { toFun := joinBlock 0
      map_add' := fun y₁ y₂ ↦ by rw [← joinBlock_add, add_zero]
      map_smul' := fun c y ↦ by
        ext k
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [joinBlock] }
  rw [blockProd_singleton_zero_eq_image]
  exact hpoly.image_linearMap L

/-- If `Sbar` is metrically bounded in `ℝ^{nBar}`, then `blockProd {0} Sbar` is metrically bounded
in `ℝ^{n_X + nBar}`. -/
theorem isBounded_blockProd_singleton_zero {Sbar : Set (Fin nBar → ℝ)}
    (hbdd : Bornology.IsBounded Sbar) :
    Bornology.IsBounded (blockProd ({0} : Set (Fin nX → ℝ)) Sbar) := by
  rcases hbdd.subset_closedBall 0 with ⟨r, hr⟩
  rw [blockProd_singleton_zero_eq_image]
  refine (Metric.isBounded_closedBall (x := (0 : Fin (nX + nBar) → ℝ)) (r := r)).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  have hwr : ‖w‖ ≤ r := by simpa using hr hw
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact le_trans (norm_joinBlock_zero_le w) hwr

/-- The canonical output projection matrix
`C_A = [I_{n_X}  0_{n_X × nBar}] ∈ ℝ^{n_X × (n_X + nBar)}` from Assumption 2. -/
def projMatrix (nX nBar : ℕ) : Matrix (Fin nX) (Fin (nX + nBar)) ℝ :=
  fun i ↦ Fin.addCases ((1 : Matrix (Fin nX) (Fin nX) ℝ) i) 0

@[simp, grind =]
theorem projMatrix_apply_castAdd (nX nBar : ℕ) (i j : Fin nX) :
    projMatrix nX nBar i (Fin.castAdd nBar j) = if i = j then (1 : ℝ) else 0 := by
  simp [projMatrix, Matrix.one_apply]

@[simp, grind =]
theorem projMatrix_apply_natAdd (nX nBar : ℕ) (i : Fin nX) (j : Fin nBar) :
    projMatrix nX nBar i (Fin.natAdd nX j) = 0 := by
  simp [projMatrix]

@[simp, grind =]
theorem projMatrix_mulVec (z : Fin (nX + nBar) → ℝ) :
    projMatrix nX nBar *ᵥ z = fstBlock z := by
  ext i
  simp [projMatrix, mulVec, dotProduct, Fin.sum_univ_add, fstBlock, Matrix.one_apply]

/-- Top-left block `A^{xx} ∈ ℝ^{n_X × n_X}` of a block matrix. -/
def blockXX (A : Matrix (Fin (nX + mBar)) (Fin (nX + nBar)) ℝ) :
    Matrix (Fin nX) (Fin nX) ℝ :=
  A.submatrix (Fin.castAdd mBar) (Fin.castAdd nBar)

@[simp, grind =]
theorem blockXX_apply (A : Matrix (Fin (nX + mBar)) (Fin (nX + nBar)) ℝ) (i j : Fin nX) :
    blockXX A i j = A (Fin.castAdd mBar i) (Fin.castAdd nBar j) := rfl

/-- Top-right block `A^{x\bar{x}} ∈ ℝ^{n_X × nBar}` of a block matrix. -/
def blockXBar (A : Matrix (Fin (nX + mBar)) (Fin (nX + nBar)) ℝ) :
    Matrix (Fin nX) (Fin nBar) ℝ :=
  A.submatrix (Fin.castAdd mBar) (Fin.natAdd nX)

@[simp, grind =]
theorem blockXBar_apply (A : Matrix (Fin (nX + mBar)) (Fin (nX + nBar)) ℝ)
    (i : Fin nX) (j : Fin nBar) :
    blockXBar A i j = A (Fin.castAdd mBar i) (Fin.natAdd nX j) := rfl

/-- Bottom-left block `A^{\bar{x}x} ∈ ℝ^{mBar × n_X}` of a block matrix. -/
def blockBarX (A : Matrix (Fin (nX + mBar)) (Fin (nX + nBar)) ℝ) :
    Matrix (Fin mBar) (Fin nX) ℝ :=
  A.submatrix (Fin.natAdd nX) (Fin.castAdd nBar)

@[simp, grind =]
theorem blockBarX_apply (A : Matrix (Fin (nX + mBar)) (Fin (nX + nBar)) ℝ)
    (i : Fin mBar) (j : Fin nX) :
    blockBarX A i j = A (Fin.natAdd nX i) (Fin.castAdd nBar j) := rfl

/-- Bottom-right block `A^{\bar{x}\bar{x}} ∈ ℝ^{mBar × nBar}` of a block matrix. -/
def blockBarBar (A : Matrix (Fin (nX + mBar)) (Fin (nX + nBar)) ℝ) :
    Matrix (Fin mBar) (Fin nBar) ℝ :=
  A.submatrix (Fin.natAdd nX) (Fin.natAdd nX)

@[simp, grind =]
theorem blockBarBar_apply (A : Matrix (Fin (nX + mBar)) (Fin (nX + nBar)) ℝ)
    (i : Fin mBar) (j : Fin nBar) :
    blockBarBar A i j = A (Fin.natAdd nX i) (Fin.natAdd nX j) := rfl

/-- Left column block `A^{:x} ∈ ℝ^{m × n_X}` of a matrix with `n_X + nBar` columns. -/
def blockColX (A : Matrix m (Fin (nX + nBar)) ℝ) : Matrix m (Fin nX) ℝ :=
  A.submatrix id (Fin.castAdd nBar)

@[simp, grind =]
theorem blockColX_apply (A : Matrix m (Fin (nX + nBar)) ℝ) (i : m) (j : Fin nX) :
    blockColX A i j = A i (Fin.castAdd nBar j) := rfl

/-- Right column block `A^{:\bar{x}} ∈ ℝ^{m × nBar}` of a matrix with `n_X + nBar` columns. -/
def blockColBar (A : Matrix m (Fin (nX + nBar)) ℝ) : Matrix m (Fin nBar) ℝ :=
  A.submatrix id (Fin.natAdd nX)

@[simp, grind =]
theorem blockColBar_apply (A : Matrix m (Fin (nX + nBar)) ℝ) (i : m) (j : Fin nBar) :
    blockColBar A i j = A i (Fin.natAdd nX j) := rfl

/-- Top row block `A^{x:} ∈ ℝ^{n_X × n}` of a matrix with `n_X + mBar` rows. -/
def blockRowX (A : Matrix (Fin (nX + mBar)) n ℝ) : Matrix (Fin nX) n ℝ :=
  A.submatrix (Fin.castAdd mBar) id

@[simp, grind =]
theorem blockRowX_apply (A : Matrix (Fin (nX + mBar)) n ℝ) (i : Fin nX) (j : n) :
    blockRowX A i j = A (Fin.castAdd mBar i) j := rfl

/-- Bottom row block `A^{\bar{x}:} ∈ ℝ^{mBar × n}` of a matrix with `n_X + mBar` rows. -/
def blockRowBar (A : Matrix (Fin (nX + mBar)) n ℝ) : Matrix (Fin mBar) n ℝ :=
  A.submatrix (Fin.natAdd nX) id

@[simp, grind =]
theorem blockRowBar_apply (A : Matrix (Fin (nX + mBar)) n ℝ) (i : Fin mBar) (j : n) :
    blockRowBar A i j = A (Fin.natAdd nX i) j := rfl

@[simp, grind =]
theorem fstBlock_mulVec [Fintype n] (A : Matrix (Fin (nX + mBar)) n ℝ) (v : n → ℝ) :
    fstBlock (A *ᵥ v) = blockRowX A *ᵥ v := rfl

@[simp, grind =]
theorem sndBlock_mulVec [Fintype n] (A : Matrix (Fin (nX + mBar)) n ℝ) (v : n → ℝ) :
    sndBlock (A *ᵥ v) = blockRowBar A *ᵥ v := rfl

/-- Column-block expansion `A *ᵥ [x; xBar] = A^{:x} *ᵥ x + A^{:\bar{x}} *ᵥ xBar`. -/
theorem mulVec_joinBlock (A : Matrix m (Fin (nX + nBar)) ℝ)
    (x : Fin nX → ℝ) (xBar : Fin nBar → ℝ) :
    A *ᵥ joinBlock x xBar = blockColX A *ᵥ x + blockColBar A *ᵥ xBar := by
  ext i
  simp [mulVec, dotProduct, Fin.sum_univ_add, joinBlock, blockColX, blockColBar]

@[simp]
theorem mulVec_joinBlock_zero_left (A : Matrix m (Fin (nX + nBar)) ℝ)
    (xBar : Fin nBar → ℝ) :
    A *ᵥ joinBlock 0 xBar = blockColBar A *ᵥ xBar := by
  rw [mulVec_joinBlock, mulVec_zero, zero_add]

@[simp]
theorem image_mulVec_blockProd_singleton_zero
    (A : Matrix m (Fin (nX + nBar)) ℝ) (Sbar : Set (Fin nBar → ℝ)) :
    (A *ᵥ ·) '' blockProd ({0} : Set (Fin nX → ℝ)) Sbar =
      (blockColBar A *ᵥ ·) '' Sbar := by
  ext y
  simp [blockProd_singleton_zero_eq_image]

/-- Image of a product set `blockProd Sx Sbar` under `A *ᵥ ·` decomposes as the Minkowski sum of
the column-block images `A^{:x}(Sx) ⊕ A^{:\bar{x}}(Sbar)`. -/
theorem image_mulVec_blockProd (A : Matrix m (Fin (nX + nBar)) ℝ)
    (Sx : Set (Fin nX → ℝ)) (Sbar : Set (Fin nBar → ℝ)) :
    (A *ᵥ ·) '' blockProd Sx Sbar =
      (blockColX A *ᵥ ·) '' Sx + (blockColBar A *ᵥ ·) '' Sbar := by
  ext y
  constructor
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
    dsimp only
    have hmul := mulVec_joinBlock A (fstBlock z) (sndBlock z)
    rw [joinBlock_fstBlock_sndBlock] at hmul
    rw [hmul]
    exact Set.mem_add.mpr
      ⟨blockColX A *ᵥ fstBlock z, ⟨fstBlock z, hz1, rfl⟩,
        blockColBar A *ᵥ sndBlock z, ⟨sndBlock z, hz2, rfl⟩, rfl⟩
  · intro hy
    rcases Set.mem_add.mp hy with ⟨y₁, ⟨x, hx, rfl⟩, y₂, ⟨xBar, hxBar, rfl⟩, rfl⟩
    refine ⟨joinBlock x xBar, by simp [hx, hxBar], ?_⟩
    exact mulVec_joinBlock A x xBar

end BlockDecompositions

/-! ### Assumption 2, Affine Refinement Maps, and Conditions (10a)–(10d) -/

section AffineComparisonDefs

variable {nX nU nYBar nZBar : ℕ}
variable {X : Set (Fin nX → ℝ)} {U : Set (Fin nU → ℝ)}

/-- Per-system clauses of Assumption 2 (`\label{assumption:computation:affine}`, lines 355–361) for
an affine lifted system `LifSys_A` of dimension `n_A = n_X + nABar`:
- `ψ_A(x) = [x; ψ_A^{\bar{x}}(x)]`
- `g_A(z) = C_A z` with `C_A = [I_{n_X}  0_{n_X × (n_A - n_X)}]`
- `ψ_A` is polynomial
- `f_A(z, u) = A_A z + B_A u ⊕ W_A` with full-dimensional convex polyhedron `W_A`. -/
structure AffineSystemAssumption {nABar : ℕ}
    (lsys : LiftedSystem X U (nX + nABar))
    (ψBar : (Fin nX → ℝ) → (Fin nABar → ℝ))
    (A : Matrix (Fin (nX + nABar)) (Fin (nX + nABar)) ℝ)
    (B : Matrix (Fin (nX + nABar)) (Fin nU) ℝ)
    (W : Set (Fin (nX + nABar) → ℝ)) : Prop where
  /-- Lifting map structure `ψ_A(x) = [x; ψ_A^{\bar{x}}(x)]`. -/
  ψ_eq : ∀ x : Fin nX → ℝ, lsys.ψ x = joinBlock x (ψBar x)
  /-- Output map structure `g_A(z) = C_A z` with `C_A = [I_{n_X}  0]`. -/
  g_eq : ∀ z : Fin (nX + nABar) → ℝ, lsys.g z = projMatrix nX nABar *ᵥ z
  /-- Polynomial lifting function `ψ_A`. -/
  poly_ψ : IsPolynomialVecMap lsys.ψ
  /-- Affine dynamics `f_A(z, u) = A_A z + B_A u ⊕ W_A`. -/
  f_eq : ∀ z u, lsys.f z u = {A *ᵥ z + B *ᵥ u} + W
  /-- `W_A` is a convex polyhedron. -/
  polyhedron_W : TauCeti.IsConvexPolyhedron W
  /-- `W_A` is full-dimensional. -/
  fullDim_W : Convex.IsFullDimensional W

/-- Under `AffineSystemAssumption`, the domain `D_A = g_A⁻¹[X]` equals
`X × ℝ^{n_A - n_X} = blockProd X univ` (proof of Theorem 5, line 414). -/
theorem AffineSystemAssumption.domain_eq {nABar : ℕ}
    {lsys : LiftedSystem X U (nX + nABar)}
    {ψBar : (Fin nX → ℝ) → (Fin nABar → ℝ)}
    {A : Matrix (Fin (nX + nABar)) (Fin (nX + nABar)) ℝ}
    {B : Matrix (Fin (nX + nABar)) (Fin nU) ℝ}
    {W : Set (Fin (nX + nABar) → ℝ)}
    (hassump : AffineSystemAssumption lsys ψBar A B W) :
    lsys.domain = blockProd X univ := by
  ext z
  simp [hassump.g_eq]

/-- Under `AffineSystemAssumption`, `W_A` is nonempty because it is full-dimensional. -/
theorem AffineSystemAssumption.nonempty_W {nABar : ℕ}
    {lsys : LiftedSystem X U (nX + nABar)}
    {ψBar : (Fin nX → ℝ) → (Fin nABar → ℝ)}
    {A : Matrix (Fin (nX + nABar)) (Fin (nX + nABar)) ℝ}
    {B : Matrix (Fin (nX + nABar)) (Fin nU) ℝ}
    {W : Set (Fin (nX + nABar) → ℝ)}
    (hassump : AffineSystemAssumption lsys ψBar A B W) :
    W.Nonempty :=
  hassump.fullDim_W.nonempty

/-- Under `AffineSystemAssumption`, `lsys` is an affine lifted system (`LiftedSystem.IsAffine`). -/
theorem AffineSystemAssumption.isAffine {nABar : ℕ}
    {lsys : LiftedSystem X U (nX + nABar)}
    {ψBar : (Fin nX → ℝ) → (Fin nABar → ℝ)}
    {A : Matrix (Fin (nX + nABar)) (Fin (nX + nABar)) ℝ}
    {B : Matrix (Fin (nX + nABar)) (Fin nU) ℝ}
    {W : Set (Fin (nX + nABar) → ℝ)}
    (hassump : AffineSystemAssumption lsys ψBar A B W) :
    lsys.IsAffine :=
  ⟨A, B, projMatrix nX nABar, W, hassump.polyhedron_W, hassump.f_eq, hassump.g_eq⟩

/-- Full Assumption 2 (`\label{assumption:computation:affine}`, lines 349–363) for comparing two
affine lifted systems `LifSys_Y` and `LifSys_Z`. -/
structure AffineComparisonAssumption
    (lsysY : LiftedSystem X U (nX + nYBar))
    (lsysZ : LiftedSystem X U (nX + nZBar))
    (ψYBar : (Fin nX → ℝ) → (Fin nYBar → ℝ))
    (ψZBar : (Fin nX → ℝ) → (Fin nZBar → ℝ))
    (A_Y : Matrix (Fin (nX + nYBar)) (Fin (nX + nYBar)) ℝ)
    (B_Y : Matrix (Fin (nX + nYBar)) (Fin nU) ℝ)
    (W_Y : Set (Fin (nX + nYBar) → ℝ))
    (A_Z : Matrix (Fin (nX + nZBar)) (Fin (nX + nZBar)) ℝ)
    (B_Z : Matrix (Fin (nX + nZBar)) (Fin nU) ℝ)
    (W_Z : Set (Fin (nX + nZBar) → ℝ)) : Prop where
  /-- `X` is a convex polytope. -/
  polytope_X : Convex.IsPolytope X
  /-- `X` is full-dimensional. -/
  fullDim_X : Convex.IsFullDimensional X
  /-- `U` is a convex polytope. -/
  polytope_U : Convex.IsPolytope U
  /-- `U` is full-dimensional. -/
  fullDim_U : Convex.IsFullDimensional U
  /-- `LifSys_Y` satisfies the lifted-system clauses of Assumption 2. -/
  sysY : AffineSystemAssumption lsysY ψYBar A_Y B_Y W_Y
  /-- `LifSys_Z` satisfies the lifted-system clauses of Assumption 2. -/
  sysZ : AffineSystemAssumption lsysZ ψZBar A_Z B_Z W_Z

/-- The affine set-valued map `ρ(z) = {R z} + W_ρ = R z ⊕ W_ρ` (Section 4.2, line 366). -/
def affineRefinementMap
    (R : Matrix (Fin (nX + nYBar)) (Fin (nX + nZBar)) ℝ)
    (W_ρ : Set (Fin (nX + nYBar) → ℝ)) :
    (Fin (nX + nZBar) → ℝ) → Set (Fin (nX + nYBar) → ℝ) :=
  fun z ↦ {R *ᵥ z} + W_ρ

@[simp, grind =]
theorem affineRefinementMap_apply
    (R : Matrix (Fin (nX + nYBar)) (Fin (nX + nZBar)) ℝ)
    (W_ρ : Set (Fin (nX + nYBar) → ℝ)) (z : Fin (nX + nZBar) → ℝ) :
    affineRefinementMap R W_ρ z = {R *ᵥ z} + W_ρ := rfl

/-- A set-valued map `ρ : ℝ^{n_Z} ⇉ ℝ^{n_Y}` is an *affine refinement map* (Section 4.2,
lines 364–368) if `ρ(z) = R z ⊕ W_ρ` for some matrix `R ∈ ℝ^{n_Y × n_Z}` and some nonempty bounded
polytope `W_ρ ⊆ ℝ^{n_Y}`. -/
def IsAffineRefinementMap
    (ρ : (Fin (nX + nZBar) → ℝ) → Set (Fin (nX + nYBar) → ℝ)) : Prop :=
  ∃ (R : Matrix (Fin (nX + nYBar)) (Fin (nX + nZBar)) ℝ)
    (W_ρ : Set (Fin (nX + nYBar) → ℝ)),
    Convex.IsPolytope W_ρ ∧ W_ρ.Nonempty ∧ Bornology.IsBounded W_ρ ∧
      ρ = affineRefinementMap R W_ρ

/-- The reduced affine refinement map
`ρ(z) = {z_{1:n_X}} × (R^{\bar{x}:} z ⊕ W_ρ^{\bar{x}})` from Theorem 5 (line 389). -/
def reducedAffineRefinementMap
    (R : Matrix (Fin (nX + nYBar)) (Fin (nX + nZBar)) ℝ)
    (W_ρ_bar : Set (Fin nYBar → ℝ)) :
    (Fin (nX + nZBar) → ℝ) → Set (Fin (nX + nYBar) → ℝ) :=
  fun z ↦ blockProd {fstBlock z} ({blockRowBar R *ᵥ z} + W_ρ_bar)

@[simp, grind =]
theorem reducedAffineRefinementMap_apply
    (R : Matrix (Fin (nX + nYBar)) (Fin (nX + nZBar)) ℝ)
    (W_ρ_bar : Set (Fin nYBar → ℝ)) (z : Fin (nX + nZBar) → ℝ) :
    reducedAffineRefinementMap R W_ρ_bar z =
      blockProd {fstBlock z} ({blockRowBar R *ᵥ z} + W_ρ_bar) := rfl

/-- When `R^{x:} = [I  0]` (`blockRowX R = projMatrix nX nZBar`), the reduced affine refinement map
`{z_{1:n_X}} × (R^{\bar{x}:} z ⊕ W_ρ^{\bar{x}})` equals `R z ⊕ ({0_{n_X}} × W_ρ^{\bar{x}})`. -/
theorem reducedAffineRefinementMap_eq_affineRefinementMap
    {R : Matrix (Fin (nX + nYBar)) (Fin (nX + nZBar)) ℝ}
    (hR : blockRowX R = projMatrix nX nZBar)
    (W_ρ_bar : Set (Fin nYBar → ℝ)) :
    reducedAffineRefinementMap R W_ρ_bar =
      affineRefinementMap R (blockProd ({0} : Set (Fin nX → ℝ)) W_ρ_bar) := by
  funext z
  ext y
  have hfstRz : fstBlock (R *ᵥ z) = fstBlock z := by
    rw [fstBlock_mulVec, hR, projMatrix_mulVec]
  constructor
  · rintro ⟨hy1, hy2⟩
    rw [mem_singleton_iff] at hy1
    rcases Set.mem_add.mp hy2 with ⟨v, hv, wBar, hwBar, hsum⟩
    rw [mem_singleton_iff] at hv
    subst hv
    refine Set.mem_add.mpr ⟨R *ᵥ z, mem_singleton _, joinBlock 0 wBar, by simp [hwBar], ?_⟩
    rw [← joinBlock_fstBlock_sndBlock (R *ᵥ z), hfstRz, sndBlock_mulVec,
      ← joinBlock_add, add_zero, hsum, ← hy1, joinBlock_fstBlock_sndBlock]
  · intro hy
    rcases Set.mem_add.mp hy with ⟨v, hv, w, ⟨hw1, hw2⟩, rfl⟩
    rw [mem_singleton_iff] at hv hw1
    subst hv
    refine ⟨?_, ?_⟩
    · simp [hfstRz, hw1]
    · simp only [sndBlock_add, sndBlock_mulVec]
      exact Set.mem_add.mpr ⟨blockRowBar R *ᵥ z, mem_singleton _, sndBlock w, hw2, rfl⟩

/-- Conditions (10a)–(10d) in Theorem 5:
- (10a) `R^{x:} = [I  0]`
- (10b) `∀ x ∈ X, ψ_Y^{\bar{x}}(x) - R^{\bar{x}:} ψ_Z(x) ∈ W_ρ^{\bar{x}}`
- (10c) `(A_Y R - R A_Z)^{:x} X ⊕ (B_Y - R B_Z) U ⊕ A_Y^{:\bar{x}} W_ρ^{\bar{x}} ⊕ W_Y`
  `⊆ R W_Z ⊕ ({0_{n_X}} × W_ρ^{\bar{x}})`
- (10d) `(A_Y R - R A_Z)^{:\bar{x}} = 0`. -/
structure AffineOrderConditions
    (X : Set (Fin nX → ℝ)) (U : Set (Fin nU → ℝ))
    (ψYBar : (Fin nX → ℝ) → (Fin nYBar → ℝ))
    (ψ_Z : (Fin nX → ℝ) → (Fin (nX + nZBar) → ℝ))
    (A_Y : Matrix (Fin (nX + nYBar)) (Fin (nX + nYBar)) ℝ)
    (B_Y : Matrix (Fin (nX + nYBar)) (Fin nU) ℝ)
    (W_Y : Set (Fin (nX + nYBar) → ℝ))
    (A_Z : Matrix (Fin (nX + nZBar)) (Fin (nX + nZBar)) ℝ)
    (B_Z : Matrix (Fin (nX + nZBar)) (Fin nU) ℝ)
    (W_Z : Set (Fin (nX + nZBar) → ℝ))
    (R : Matrix (Fin (nX + nYBar)) (Fin (nX + nZBar)) ℝ)
    (W_ρ_bar : Set (Fin nYBar → ℝ)) : Prop where
  /-- Condition (10a): `R^{x:} = [I  0]`. -/
  rowX_eq : blockRowX R = projMatrix nX nZBar
  /-- Condition (10b):
  `∀ x ∈ X, ψ_Y^{\bar{x}}(x) - R^{\bar{x}:} ψ_Z(x) ∈ W_ρ^{\bar{x}}`. -/
  psi_mem : ∀ x ∈ X, ψYBar x - blockRowBar R *ᵥ ψ_Z x ∈ W_ρ_bar
  /-- Condition (10c): Minkowski sum inclusion. -/
  dyn_x_subset :
    (blockColX (A_Y * R - R * A_Z) *ᵥ ·) '' X +
      ((B_Y - R * B_Z) *ᵥ ·) '' U +
      (blockColBar A_Y *ᵥ ·) '' W_ρ_bar +
      W_Y ⊆
      (R *ᵥ ·) '' W_Z + blockProd ({0} : Set (Fin nX → ℝ)) W_ρ_bar
  /-- Condition (10d): `(A_Y R - R A_Z)^{:\bar{x}} = 0`. -/
  dyn_x_bar_eq_zero : blockColBar (A_Y * R - R * A_Z) = 0

end AffineComparisonDefs

/-! ### Canonical Box Polyhedra and Polytopes (`Set.Icc`) -/

section CanonicalBoxPolytopes

/-- Any coordinatewise closed interval `Set.Icc a b` in `ι → ℝ` equals the Cartesian product
`Set.univ.pi fun i ↦ Set.Icc (a i) (b i)`. -/
theorem Icc_eq_pi_Icc {ι : Type*} (a b : ι → ℝ) :
    Set.Icc a b = Set.univ.pi fun i ↦ Set.Icc (a i) (b i) := by
  ext y
  simp [Set.mem_Icc, Pi.le_def]

/-- Every axis-aligned closed box `Set.Icc a b` in `ι → ℝ` (`[Finite ι]`) is a convex polyhedron
via `TauCeti.isConvexPolyhedron_pi_Icc`. -/
theorem isConvexPolyhedron_Icc {ι : Type*} [Finite ι] (a b : ι → ℝ) :
    TauCeti.IsConvexPolyhedron (Set.Icc a b) := by
  rw [Icc_eq_pi_Icc]
  exact TauCeti.isConvexPolyhedron_pi_Icc a b

/-- Every nonempty axis-aligned closed box `Set.Icc a b` in `ι → ℝ` (`[Finite ι]`, `a ≤ b`) is
a convex polytope via `Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope`. -/
theorem isPolytope_Icc {ι : Type*} [Finite ι] {a b : ι → ℝ} (hle : a ≤ b) :
    Convex.IsPolytope (Set.Icc a b) := by
  have := Fintype.ofFinite ι
  have hcp : Convex.IsCompactPolyhedron (Set.Icc a b) :=
    Convex.isCompactPolyhedron_iff.mpr
      ⟨Set.nonempty_Icc.mpr hle, isCompact_Icc, isConvexPolyhedron_Icc a b⟩
  exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hcp).2

/-- Every axis-aligned closed box `Set.Icc a b` in `ι → ℝ` (`[Finite ι]`) with `a i < b i` for
every coordinate `i` is full-dimensional (`affineSpan ℝ (Set.Icc a b) = ⊤`). -/
theorem isFullDimensional_Icc {ι : Type*} [Finite ι]
    {a b : ι → ℝ} (hlt : ∀ i : ι, a i < b i) :
    Convex.IsFullDimensional (Set.Icc a b) := by
  classical
  have := Fintype.ofFinite ι
  rw [Convex.isFullDimensional_iff, eq_top_iff]
  intro v _hv
  have hle : a ≤ b := fun i ↦ (hlt i).le
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hle⟩
  have ha_span : a ∈ affineSpan ℝ (Set.Icc a b) := subset_affineSpan ℝ _ ha_mem
  have hbasis : ∀ i : ι,
      Pi.single i (1 : ℝ) ∈ (affineSpan ℝ (Set.Icc a b)).direction := by
    intro i
    let w : ι → ℝ := Function.update a i (b i)
    have hw_mem : w ∈ Set.Icc a b := by
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · by_cases hj : j = i
        · subst hj; simpa [w] using hle j
        · simp [w, hj]
      · by_cases hj : j = i
        · subst hj; simp [w]
        · simpa [w, hj] using hle j
    have hw_vsub : w -ᵥ a ∈ (affineSpan ℝ (Set.Icc a b)).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hw_mem) ha_span
    have hdiff : w -ᵥ a = (b i - a i) • Pi.single i (1 : ℝ) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [w, vsub_eq_sub]
      · simp [w, hj, vsub_eq_sub]
    have hinv : (b i - a i)⁻¹ • (w -ᵥ a) ∈ (affineSpan ℝ (Set.Icc a b)).direction :=
      (affineSpan ℝ (Set.Icc a b)).direction.smul_mem _ hw_vsub
    have hne : b i - a i ≠ 0 := sub_ne_zero.mpr (hlt i).ne'
    have hsingle : (b i - a i)⁻¹ • (w -ᵥ a) = Pi.single i (1 : ℝ) := by
      rw [hdiff, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rwa [← hsingle]
  have hdir : v -ᵥ a ∈ (affineSpan ℝ (Set.Icc a b)).direction := by
    have hdecomp : v -ᵥ a = ∑ i : ι, (v i - a i) • Pi.single i (1 : ℝ) := by
      ext j
      simp [vsub_eq_sub, Pi.single_apply]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun i _ ↦
      (affineSpan ℝ (Set.Icc a b)).direction.smul_mem (v i - a i) (hbasis i)
  have hv_eq : (v -ᵥ a) +ᵥ a = v := vsub_vadd v a
  rw [← hv_eq]
  exact AffineSubspace.vadd_mem_of_mem_direction hdir ha_span

/-- For a lower-left singleton `{0}` and an axis-aligned box `Set.Icc h_lower h_upper`, the block
product `blockProd {0} (Set.Icc h_lower h_upper)` equals
`Set.Icc (joinBlock 0 h_lower) (joinBlock 0 h_upper)`. -/
theorem blockProd_singleton_zero_Icc {nX nBar : ℕ} (h_lower h_upper : Fin nBar → ℝ) :
    blockProd ({0} : Set (Fin nX → ℝ)) (Set.Icc h_lower h_upper) =
      Set.Icc (joinBlock 0 h_lower) (joinBlock 0 h_upper) := by
  ext z
  simp only [mem_blockProd_iff, mem_singleton_iff, Set.mem_Icc, Pi.le_def]
  constructor
  · rintro ⟨hz1, hz2lo, hz2hi⟩
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · have hzi : z (Fin.castAdd nBar i) = 0 := congrFun hz1 i
        simp [hzi]
      · simpa using hz2lo j
    · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · have hzi : z (Fin.castAdd nBar i) = 0 := congrFun hz1 i
        simp [hzi]
      · simpa using hz2hi j
  · rintro ⟨hlo, hhi⟩
    refine ⟨funext fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · have h1 := hlo (Fin.castAdd nBar i)
      have h2 := hhi (Fin.castAdd nBar i)
      simp only [joinBlock_apply_castAdd, Pi.zero_apply] at h1 h2
      exact le_antisymm h2 h1
    · simpa using hlo (Fin.natAdd nX j)
    · simpa using hhi (Fin.natAdd nX j)

end CanonicalBoxPolytopes

end Papers.arxiv_2401_14909
