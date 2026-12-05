module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Morotti, Davide Evangelista, Andrea
   Sebastiani, Elena Loli Piccolomini, "Space-Variant Total Variation boosted by learning
   techniques in few-view tomographic imaging", arXiv:2404.16900 (v1),
   https://arxiv.org/abs/2404.16900. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.DirectMethod
public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Core Variational Model and Space-Variant Weights

Formalization of the finite-dimensional inverse problem spaces, discrete 2D gradient operator,
isotropic and space-variant Total Variation regularizers, variational objective functional, dual
subgradient witness map $\hat{\mathbf{D}}$, and space-variant edge weights $\mathbf{w}_\eta$ from
`arXiv:2404.16900` (`arXiv:2404.16900v1`, Sections 1, 2, 2b, 2c, 6), under standard
Lean axioms.

## Main declarations

- Feasible set and orthant projection: `Papers.arxiv_2404_16900.nonnegOrthant`,
  `Papers.arxiv_2404_16900.nonnegProj`,
  `Papers.arxiv_2404_16900.isMetricProj_nonnegOrthant`,
  `Papers.arxiv_2404_16900.nonnegProj_eq_max_zero`.
- Linear operators and norms: `Papers.arxiv_2404_16900.toCLM`,
  `Papers.arxiv_2404_16900.grad2D`, `Papers.arxiv_2404_16900.gradBlock`,
  `Papers.arxiv_2404_16900.gradMag`, `Papers.arxiv_2404_16900.groupL21Norm`,
  `Papers.arxiv_2404_16900.grad2DOpNormL1`, `Papers.arxiv_2404_16900.totalVariation`,
  `Papers.arxiv_2404_16900.weightedTV`, `Papers.arxiv_2404_16900.totalPVariation`,
  `Papers.arxiv_2404_16900.fidelity`, `Papers.arxiv_2404_16900.variationalObj`,
  `Papers.arxiv_2404_16900.weightedObjective`, `Papers.arxiv_2404_16900.minSet`,
  `Papers.arxiv_2404_16900.dHat`.
- Coercivity and existence: `Papers.arxiv_2404_16900.exists_isMinOn_weightedObjective`,
  `Papers.arxiv_2404_16900.isNormCoerciveOn_weightedObjective`.
- Space-variant weights: `Papers.arxiv_2404_16900.spaceVariantWeights`,
  `Papers.arxiv_2404_16900.spaceVariantWeights_pos`,
  `Papers.arxiv_2404_16900.spaceVariantWeights_le_one`,
  `Papers.arxiv_2404_16900.spaceVariantWeights_eq_one_iff`,
  `Papers.arxiv_2404_16900.vecL1Norm_spaceVariantWeights_sub_le`,
  `Papers.arxiv_2404_16900.lipschitz_spaceVariantWeights`.

## Source correspondence

- `1_Introduction.tex`
- `2_ProblStatement.tex`
- `2b_unicita.tex` (`\mathcal{X}`, `\mathcal{M}`, `\W\D`)
- `2c_convergence.tex`
- `6_Appendix.tex` (`\label{prop:lip_of_w}`, `\|D\|_{2,1}`)

## Formalization Notes

None in this module; see `README.md#formalization-notes` for compiled statement notes.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2404_16900

/-! ### 1. Finite-Dimensional Spaces, Feasible Orthant, and Euclidean Linear Maps -/

/-- The canonical Euclidean image space $\mathbb{R}^n$. -/
abbrev ImageVec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The canonical Euclidean measurement (sinogram) space $\mathbb{R}^m$. -/
abbrev SinoVec (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- The canonical concatenated discrete-gradient space $\mathbb{R}^{2n}$. -/
abbrev DualGradVec (n : ℕ) := EuclideanSpace ℝ (Fin (n + n))

/-- The $n$-block $2$-dimensional Hilbert product space
$\bigl((\mathbb{R}^2)^n, \ell_2\bigr)$ for pixelwise discrete-gradient pairs. -/
abbrev BlockGradVec (n : ℕ) := PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2))

/-- The nonnegative orthant $\mathcal{X} = \{ \mathbf{x} \in \mathbb{R}^n \mid
\forall i,\, 0 \le x_i \}$. -/
def nonnegOrthant (n : ℕ) : Set (ImageVec n) :=
  {x : ImageVec n | ∀ i : Fin n, 0 ≤ x.ofLp i}

/-- Definitional unfolding of `nonnegOrthant`. -/
theorem nonnegOrthant_def (n : ℕ) :
    nonnegOrthant n = {x : ImageVec n | ∀ i : Fin n, 0 ≤ x.ofLp i} := rfl

/-- Membership characterization for `nonnegOrthant`. -/
@[simp, grind =]
theorem mem_nonnegOrthant_iff {n : ℕ} {x : ImageVec n} :
    x ∈ nonnegOrthant n ↔ ∀ i : Fin n, 0 ≤ x.ofLp i := Iff.rfl

/-- Zero lies in the nonnegative orthant. -/
theorem zero_mem_nonnegOrthant (n : ℕ) : (0 : ImageVec n) ∈ nonnegOrthant n := by
  intro i; simp

/-- The nonnegative orthant is nonempty. -/
theorem nonempty_nonnegOrthant (n : ℕ) : (nonnegOrthant n).Nonempty :=
  ⟨0, zero_mem_nonnegOrthant n⟩

/-- The nonnegative orthant is convex. -/
theorem convex_nonnegOrthant (n : ℕ) : Convex ℝ (nonnegOrthant n) := by
  intro x hx y hy a b ha hb _ i
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- The nonnegative orthant is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_nonnegOrthant (n : ℕ) : IsClosed (nonnegOrthant n) := by
  have heq : nonnegOrthant n = ⋂ i : Fin n, {x : ImageVec n | 0 ≤ x.ofLp i} := by
    ext x; simp [mem_nonnegOrthant_iff]
  rw [heq]
  refine isClosed_iInter fun i ↦ ?_
  have hcont : Continuous fun x : ImageVec n ↦ x.ofLp i :=
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ))
  exact isClosed_le continuous_const hcont

/-- Coordinatewise Euclidean projection $\mathcal{P}_+(\mathbf{x})_i = \max(x_i, 0)$ onto the
nonnegative orthant $\mathcal{X}$. -/
noncomputable def nonnegProj {n : ℕ} (x : ImageVec n) : ImageVec n :=
  WithLp.toLp 2 (fun i ↦ max (x.ofLp i) 0)

/-- Definitional unfolding of `nonnegProj`. -/
theorem nonnegProj_def {n : ℕ} (x : ImageVec n) :
    nonnegProj x = WithLp.toLp 2 (fun i ↦ max (x.ofLp i) 0) := rfl

/-- Coordinate evaluation of `nonnegProj`. -/
@[simp, grind =]
theorem nonnegProj_apply {n : ℕ} (x : ImageVec n) (i : Fin n) :
    (nonnegProj x).ofLp i = max (x.ofLp i) 0 := rfl

/-- `nonnegProj x` lies in `nonnegOrthant n`. -/
theorem nonnegProj_mem_nonnegOrthant {n : ℕ} (x : ImageVec n) :
    nonnegProj x ∈ nonnegOrthant n := fun _ ↦ le_max_right _ _

/-- `nonnegProj` is the unique Hilbert-space metric projection selector onto `nonnegOrthant n`. -/
theorem isMetricProj_nonnegOrthant (n : ℕ) :
    VariationalAnalysis.IsMetricProj (nonnegOrthant n) (nonnegProj (n := n)) := by
  rw [VariationalAnalysis.isMetricProj_iff]
  intro x
  rw [VariationalAnalysis.mem_nearestPts_iff_inner_le_zero_of_convex
    (convex_nonnegOrthant n)]
  refine ⟨nonnegProj_mem_nonnegOrthant x, fun z hz ↦ ?_⟩
  rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub, Pi.sub_apply, nonnegProj_apply]
  by_cases hxi : 0 ≤ x.ofLp i
  · rw [max_eq_left hxi]; ring_nf; exact le_rfl
  · have hxi_neg : x.ofLp i ≤ 0 := le_of_not_ge hxi
    rw [max_eq_right hxi_neg]
    have hzi : 0 ≤ z.ofLp i := hz i
    nlinarith

/-- Any metric projection selector onto `nonnegOrthant n` coincides with `nonnegProj`. -/
theorem nonnegProj_eq_max_zero {n : ℕ} {P : ImageVec n → ImageVec n}
    (hP : VariationalAnalysis.IsMetricProj (nonnegOrthant n) P) (x : ImageVec n) :
    P x = WithLp.toLp 2 (fun i ↦ max (x.ofLp i) 0) := by
  have huniq := VariationalAnalysis.subsingleton_nearestPts_of_convex (convex_nonnegOrthant n) x
  exact huniq (hP x) (isMetricProj_nonnegOrthant n x)

/-- Continuous linear map on `EuclideanSpace ℝ` induced by a matrix
`A : Matrix (Fin m) (Fin n) ℝ`. -/
noncomputable def toCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ImageVec n →L[ℝ] SinoVec m :=
  A.toEuclideanLin.toContinuousLinearMap

/-- Definitional unfolding of `toCLM`. -/
theorem toCLM_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    toCLM A = A.toEuclideanLin.toContinuousLinearMap := rfl

/-- Evaluation formula for `toCLM`. -/
@[simp, grind =]
theorem toCLM_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : ImageVec n) :
    toCLM A x = A.toEuclideanLin x := rfl

/-- Coordinatewise action of `toCLM A` as matrix-vector multiplication `A.mulVec x.ofLp`. -/
theorem toCLM_ofLp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : ImageVec n) (i : Fin m) :
    (toCLM A x).ofLp i = (A *ᵥ x.ofLp) i := by
  rw [toCLM_apply, Matrix.toEuclideanLin.eq_def, Matrix.toLpLin_apply, WithLp.ofLp_toLp]

/-- The Hilbert-space adjoint `(toCLM A).adjoint` coincides with `toCLM Aᵀ`. -/
theorem toCLM_adjoint {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (toCLM A).adjoint = toCLM Aᵀ := by
  ext x i
  let ei : ImageVec n := WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have hadj : ⟪toCLM Aᵀ x, ei⟫_ℝ = ⟪(toCLM A).adjoint x, ei⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [ei, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toCLM_ofLp,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have h1 : ⟪toCLM Aᵀ x, ei⟫_ℝ = (toCLM Aᵀ x).ofLp i := by
    simp [ei, PiLp.inner_apply]
  have h2 : ⟪(toCLM A).adjoint x, ei⟫_ℝ = ((toCLM A).adjoint x).ofLp i := by
    simp [ei, PiLp.inner_apply]
  change ((toCLM A).adjoint x).ofLp i = (toCLM Aᵀ x).ofLp i
  linarith

/-! ### 2. Discrete 2D Gradient Operator $\mathbf{D}$, Norm $\|\cdot\|_{2,1}$, and Objectives -/

/-- The concatenated discrete 2D gradient operator $\mathbf{D} = [\mathbf{D}_h; \mathbf{D}_v] :
\mathbb{R}^n \to \mathbb{R}^{2n}$. -/
noncomputable def grad2D {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n) :
    ImageVec n →L[ℝ] DualGradVec n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦
        WithLp.toLp 2 (Fin.addCases (fun i ↦ (Dh x).ofLp i) (fun i ↦ (Dv x).ofLp i))
      map_add' := fun x y ↦ by
        apply WithLp.ofLp_injective
        funext k
        refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
        · simp only [map_add, WithLp.ofLp_add, Pi.add_apply, Fin.addCases_left]
        · simp only [map_add, WithLp.ofLp_add, Pi.add_apply, Fin.addCases_right]
      map_smul' := fun c x ↦ by
        apply WithLp.ofLp_injective
        funext k
        refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
        · simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply, Fin.addCases_left]
        · simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply, Fin.addCases_right] }

/-- Definitional evaluation formula for `grad2D`. -/
theorem grad2D_def {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (x : ImageVec n) :
    grad2D Dh Dv x =
      WithLp.toLp 2 (Fin.addCases (fun i ↦ (Dh x).ofLp i) (fun i ↦ (Dv x).ofLp i)) := rfl

/-- Evaluation of `grad2D` on horizontal indices `Fin.castAdd n i`. -/
@[simp, grind =]
theorem grad2D_castAdd {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (x : ImageVec n) (i : Fin n) :
    (grad2D Dh Dv x).ofLp (Fin.castAdd n i) = (Dh x).ofLp i := by
  rw [grad2D_def, WithLp.ofLp_toLp, Fin.addCases_left]

/-- Evaluation of `grad2D` on vertical indices `Fin.natAdd n i`. -/
@[simp, grind =]
theorem grad2D_natAdd {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (x : ImageVec n) (i : Fin n) :
    (grad2D Dh Dv x).ofLp (Fin.natAdd n i) = (Dv x).ofLp i := by
  rw [grad2D_def, WithLp.ofLp_toLp, Fin.addCases_right]

private theorem sum_fin_add_eq {n : ℕ} (f : Fin (n + n) → ℝ) :
    ∑ k : Fin (n + n), f k =
      ∑ i : Fin n, f (Fin.castAdd n i) + ∑ i : Fin n, f (Fin.natAdd n i) :=
  Fin.sum_univ_add f

/-- Isometric linear equivalence between `DualGradVec n` ($\mathbb{R}^{2n}$) and the
block-grouped space `BlockGradVec n` (`PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2))`). -/
noncomputable def dualToBlock (n : ℕ) : DualGradVec n ≃ₗᵢ[ℝ] BlockGradVec n where
  toFun q := WithLp.toLp 2 (fun i : Fin n ↦
    WithLp.toLp 2 ![(q.ofLp (Fin.castAdd n i)), (q.ofLp (Fin.natAdd n i))])
  invFun b := WithLp.toLp 2
    (Fin.addCases (fun i : Fin n ↦ (b.ofLp i).ofLp 0) (fun i : Fin n ↦ (b.ofLp i).ofLp 1))
  left_inv q := by
    apply WithLp.ofLp_injective
    funext k
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
    · change (Fin.addCases (motive := fun _ ↦ ℝ)
          (fun j ↦ (WithLp.toLp 2 ![q.ofLp (Fin.castAdd n j),
            q.ofLp (Fin.natAdd n j)] : EuclideanSpace ℝ (Fin 2)).ofLp 0)
          (fun j ↦ (WithLp.toLp 2 ![q.ofLp (Fin.castAdd n j),
            q.ofLp (Fin.natAdd n j)] : EuclideanSpace ℝ (Fin 2)).ofLp 1)
          (Fin.castAdd n i)) = q.ofLp (Fin.castAdd n i)
      simp only [Fin.addCases_left]
      rfl
    · change (Fin.addCases (motive := fun _ ↦ ℝ)
          (fun j ↦ (WithLp.toLp 2 ![q.ofLp (Fin.castAdd n j),
            q.ofLp (Fin.natAdd n j)] : EuclideanSpace ℝ (Fin 2)).ofLp 0)
          (fun j ↦ (WithLp.toLp 2 ![q.ofLp (Fin.castAdd n j),
            q.ofLp (Fin.natAdd n j)] : EuclideanSpace ℝ (Fin 2)).ofLp 1)
          (Fin.natAdd n i)) = q.ofLp (Fin.natAdd n i)
      simp only [Fin.addCases_right]
      rfl
  right_inv b := by
    apply WithLp.ofLp_injective
    funext i
    apply WithLp.ofLp_injective
    ext j
    fin_cases j
    · change (Fin.addCases (motive := fun _ ↦ ℝ)
          (fun k ↦ (b.ofLp k).ofLp 0) (fun k ↦ (b.ofLp k).ofLp 1)
          (Fin.castAdd n i)) = (b.ofLp i).ofLp 0
      simp only [Fin.addCases_left]
    · change (Fin.addCases (motive := fun _ ↦ ℝ)
          (fun k ↦ (b.ofLp k).ofLp 0) (fun k ↦ (b.ofLp k).ofLp 1)
          (Fin.natAdd n i)) = (b.ofLp i).ofLp 1
      simp only [Fin.addCases_right]
  map_add' q₁ q₂ := by
    apply WithLp.ofLp_injective
    funext i
    apply WithLp.ofLp_injective
    ext j
    fin_cases j <;> simp
  map_smul' c q := by
    apply WithLp.ofLp_injective
    funext i
    apply WithLp.ofLp_injective
    ext j
    fin_cases j <;> simp
  norm_map' q := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      EuclideanSpace.real_norm_sq_eq, sum_fin_add_eq]
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ rfl)
      (Finset.sum_congr rfl fun i _ ↦ rfl)

/-- Coordinate evaluation of `dualToBlock`. -/
@[simp, grind =]
theorem dualToBlock_apply {n : ℕ} (q : DualGradVec n) (i : Fin n) :
    ((dualToBlock n q).ofLp i).ofLp = ![q.ofLp (Fin.castAdd n i), q.ofLp (Fin.natAdd n i)] :=
  rfl

/-- Inverse evaluation of `dualToBlock` on horizontal indices. -/
@[simp, grind =]
theorem dualToBlock_symm_castAdd {n : ℕ} (b : BlockGradVec n) (i : Fin n) :
    ((dualToBlock n).symm b).ofLp (Fin.castAdd n i) = (b.ofLp i).ofLp 0 := by
  change (Fin.addCases (motive := fun _ ↦ ℝ)
      (fun k ↦ (b.ofLp k).ofLp 0) (fun k ↦ (b.ofLp k).ofLp 1) (Fin.castAdd n i)) =
    (b.ofLp i).ofLp 0
  simp only [Fin.addCases_left]

/-- Inverse evaluation of `dualToBlock` on vertical indices. -/
@[simp, grind =]
theorem dualToBlock_symm_natAdd {n : ℕ} (b : BlockGradVec n) (i : Fin n) :
    ((dualToBlock n).symm b).ofLp (Fin.natAdd n i) = (b.ofLp i).ofLp 1 := by
  change (Fin.addCases (motive := fun _ ↦ ℝ)
      (fun k ↦ (b.ofLp k).ofLp 0) (fun k ↦ (b.ofLp k).ofLp 1) (Fin.natAdd n i)) =
    (b.ofLp i).ofLp 1
  simp only [Fin.addCases_right]

/-- Inner product preservation along `dualToBlock`. -/
theorem dualToBlock_inner {n : ℕ} (q₁ q₂ : DualGradVec n) :
    ⟪dualToBlock n q₁, dualToBlock n q₂⟫_ℝ = ⟪q₁, q₂⟫_ℝ :=
  (dualToBlock n).inner_map_map q₁ q₂

/-- The discrete gradient operator viewed as a continuous linear map into `BlockGradVec n`. -/
noncomputable def gradBlock {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n) :
    ImageVec n →L[ℝ] BlockGradVec n :=
  (dualToBlock n).toContinuousLinearEquiv.toContinuousLinearMap.comp (grad2D Dh Dv)

/-- Evaluation formula for `gradBlock`. -/
@[simp, grind =]
theorem gradBlock_apply {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (x : ImageVec n) (i : Fin n) :
    (gradBlock Dh Dv x).ofLp i = WithLp.toLp 2 ![(Dh x).ofLp i, (Dv x).ofLp i] := by
  apply WithLp.ofLp_injective
  ext j
  fin_cases j <;> simp [gradBlock]

/-- Group $\ell_{2,1}$ norm $\|\mathbf{q}\|_{2,1} = \sum_{i=1}^n \sqrt{q_i^2 + q_{n+i}^2}$
on $\mathbb{R}^{2n}$. -/
noncomputable def groupL21Norm {n : ℕ} (q : DualGradVec n) : ℝ :=
  ∑ i : Fin n, Real.sqrt (q.ofLp (Fin.castAdd n i) ^ 2 + q.ofLp (Fin.natAdd n i) ^ 2)

/-- Definitional unfolding of `groupL21Norm`. -/
theorem groupL21Norm_def {n : ℕ} (q : DualGradVec n) :
    groupL21Norm q =
      ∑ i : Fin n, Real.sqrt (q.ofLp (Fin.castAdd n i) ^ 2 + q.ofLp (Fin.natAdd n i) ^ 2) := rfl

/-- `groupL21Norm q` coincides with `∑ i, ‖(dualToBlock n q).ofLp i‖`. -/
theorem groupL21Norm_eq_block {n : ℕ} (q : DualGradVec n) :
    groupL21Norm q = ∑ i : Fin n, ‖(dualToBlock n q).ofLp i‖ := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_eq]
  simp only [dualToBlock_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
    Matrix.cons_val_zero]
  rfl

/-- Nonnegativity of `groupL21Norm`. -/
theorem groupL21Norm_nonneg {n : ℕ} (q : DualGradVec n) : 0 ≤ groupL21Norm q :=
  Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

/-- Zero evaluation of `groupL21Norm`. -/
@[simp, grind =]
theorem groupL21Norm_zero (n : ℕ) : groupL21Norm (0 : DualGradVec n) = 0 := by
  simp [groupL21Norm_def]

/-- Triangle inequality for `groupL21Norm`. -/
theorem groupL21Norm_add_le {n : ℕ} (q₁ q₂ : DualGradVec n) :
    groupL21Norm (q₁ + q₂) ≤ groupL21Norm q₁ + groupL21Norm q₂ := by
  rw [groupL21Norm_eq_block, groupL21Norm_eq_block, groupL21Norm_eq_block,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [map_add, WithLp.ofLp_add, Pi.add_apply] using
    norm_add_le ((dualToBlock n q₁).ofLp i) ((dualToBlock n q₂).ofLp i)

/-- Absolute homogeneity of `groupL21Norm`. -/
theorem groupL21Norm_smul {n : ℕ} (c : ℝ) (q : DualGradVec n) :
    groupL21Norm (c • q) = |c| * groupL21Norm q := by
  rw [groupL21Norm_eq_block, groupL21Norm_eq_block, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, Real.norm_eq_abs] using
    norm_smul c ((dualToBlock n q).ofLp i)

/-- Norm domination: `‖q‖ ≤ groupL21Norm q`. -/
theorem norm_le_groupL21Norm {n : ℕ} (q : DualGradVec n) : ‖q‖ ≤ groupL21Norm q := by
  have h1 : ‖q‖ ^ 2 ≤ groupL21Norm q ^ 2 := by
    rw [← (dualToBlock n).norm_map q, PiLp.norm_sq_eq_of_L2, groupL21Norm_eq_block]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _
  exact le_of_sq_le_sq h1 (groupL21Norm_nonneg q)

/-- Upper bound `groupL21Norm q ≤ √n * ‖q‖`. -/
theorem groupL21Norm_le_sqrt_mul_norm {n : ℕ} (q : DualGradVec n) :
    groupL21Norm q ≤ Real.sqrt (n : ℝ) * ‖q‖ := by
  rw [groupL21Norm_eq_block, ← (dualToBlock n).norm_map q]
  have hsq : (∑ i : Fin n, ‖(dualToBlock n q).ofLp i‖) ^ 2 ≤
      (n : ℝ) * ‖dualToBlock n q‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n ↦ (1 : ℝ)) (fun i : Fin n ↦ ‖(dualToBlock n q).ofLp i‖)
    simpa [Finset.card_univ, Fintype.card_fin] using hcs
  have hsq' : (∑ i : Fin n, ‖(dualToBlock n q).ofLp i‖) ^ 2 ≤
      (Real.sqrt (n : ℝ) * ‖dualToBlock n q‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; exact hsq
  exact le_of_sq_le_sq hsq' (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Continuity of `groupL21Norm`. -/
@[continuity, fun_prop]
theorem continuous_groupL21Norm (n : ℕ) : Continuous (groupL21Norm (n := n)) := by
  rw [show (groupL21Norm (n := n)) = fun q ↦ ∑ i : Fin n, ‖(dualToBlock n q).ofLp i‖ from
    funext groupL21Norm_eq_block]
  have hterm : ∀ i : Fin n, Continuous fun q : DualGradVec n ↦ ‖(dualToBlock n q).ofLp i‖ :=
    fun i ↦ continuous_norm.comp ((continuous_apply i).comp
      ((PiLp.continuous_ofLp 2 _).comp (dualToBlock n).continuous))
  fun_prop

/-- The pointwise gradient-magnitude vector $| \mathbf{D}\mathbf{x} | \in \mathbb{R}^n$ with
$(|\mathbf{D}\mathbf{x}|)_i =
\sqrt{(\mathbf{D}_h \mathbf{x})_i^2 + (\mathbf{D}_v \mathbf{x})_i^2}$. -/
noncomputable def gradMag {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (x : ImageVec n) : ImageVec n :=
  WithLp.toLp 2 (fun i : Fin n ↦ Real.sqrt ((Dh x).ofLp i ^ 2 + (Dv x).ofLp i ^ 2))

/-- Definitional unfolding of `gradMag`. -/
theorem gradMag_def {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (x : ImageVec n) :
    gradMag Dh Dv x =
      WithLp.toLp 2 (fun i : Fin n ↦ Real.sqrt ((Dh x).ofLp i ^ 2 + (Dv x).ofLp i ^ 2)) := rfl

/-- Coordinate evaluation of `gradMag`. -/
@[simp, grind =]
theorem gradMag_apply {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (x : ImageVec n) (i : Fin n) :
    (gradMag Dh Dv x).ofLp i = Real.sqrt ((Dh x).ofLp i ^ 2 + (Dv x).ofLp i ^ 2) := rfl

/-- Nonnegativity of each entry of `gradMag`. -/
theorem gradMag_nonneg {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (x : ImageVec n) (i : Fin n) : 0 ≤ (gradMag Dh Dv x).ofLp i :=
  Real.sqrt_nonneg _

/-- Squared coordinate identity for `gradMag`. -/
theorem gradMag_sq {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (x : ImageVec n) (i : Fin n) :
    (gradMag Dh Dv x).ofLp i ^ 2 = (Dh x).ofLp i ^ 2 + (Dv x).ofLp i ^ 2 := by
  rw [gradMag_apply, Real.sq_sqrt (by positivity)]

/-- `gradMag` equals the coordinatewise Euclidean norms of `gradBlock`. -/
theorem gradMag_eq_norm_gradBlock {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (x : ImageVec n) (i : Fin n) :
    (gradMag Dh Dv x).ofLp i = ‖(gradBlock Dh Dv x).ofLp i‖ := by
  rw [gradMag_apply, EuclideanSpace.norm_eq]
  simp only [gradBlock_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
    Matrix.cons_val_zero]
  rfl

/-- Reverse triangle inequality for `gradMag`. -/
theorem abs_gradMag_sub_le {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (x y : ImageVec n) (i : Fin n) :
    |(gradMag Dh Dv x).ofLp i - (gradMag Dh Dv y).ofLp i| ≤
      (gradMag Dh Dv (x - y)).ofLp i := by
  rw [gradMag_eq_norm_gradBlock, gradMag_eq_norm_gradBlock, gradMag_eq_norm_gradBlock, map_sub,
    WithLp.ofLp_sub, Pi.sub_apply]
  exact abs_norm_sub_norm_le _ _

/-- The isotropic Total Variation prior $TV(\mathbf{x}) = \|\mathbf{D}\mathbf{x}\|_{2,1} =
\sum_{i=1}^n |\mathbf{D}\mathbf{x}|_i$. -/
noncomputable def totalVariation {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (x : ImageVec n) : ℝ :=
  groupL21Norm (grad2D Dh Dv x)

/-- Definitional unfolding of `totalVariation`. -/
theorem totalVariation_def {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (x : ImageVec n) :
    totalVariation Dh Dv x = groupL21Norm (grad2D Dh Dv x) := rfl

/-- Summation formula for `totalVariation`. -/
theorem totalVariation_eq_sum {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (x : ImageVec n) :
    totalVariation Dh Dv x = ∑ i : Fin n, (gradMag Dh Dv x).ofLp i := by
  simp [totalVariation_def, groupL21Norm_def, gradMag_apply]

/-- Nonnegativity of `totalVariation`. -/
theorem totalVariation_nonneg {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (x : ImageVec n) :
    0 ≤ totalVariation Dh Dv x :=
  groupL21Norm_nonneg _

/-- Zero evaluation of `totalVariation`. -/
@[simp, grind =]
theorem totalVariation_zero {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n) :
    totalVariation Dh Dv 0 = 0 := by
  simp [totalVariation_def]

/-- Triangle inequality for `totalVariation`. -/
theorem totalVariation_add_le {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (x y : ImageVec n) :
    totalVariation Dh Dv (x + y) ≤ totalVariation Dh Dv x + totalVariation Dh Dv y := by
  simpa only [totalVariation_def, map_add] using
    groupL21Norm_add_le (grad2D Dh Dv x) (grad2D Dh Dv y)

/-- Absolute homogeneity of `totalVariation`. -/
theorem totalVariation_smul {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (c : ℝ) (x : ImageVec n) :
    totalVariation Dh Dv (c • x) = |c| * totalVariation Dh Dv x := by
  simpa only [totalVariation_def, map_smul] using groupL21Norm_smul c (grad2D Dh Dv x)

/-- The $\ell_1$ vector norm on $\mathbb{R}^n$: $\|\mathbf{v}\|_1 = \sum_{i=1}^n |v_i|$. -/
def vecL1Norm {n : ℕ} (v : ImageVec n) : ℝ :=
  ∑ i : Fin n, |v.ofLp i|

/-- Definitional unfolding of `vecL1Norm`. -/
theorem vecL1Norm_def {n : ℕ} (v : ImageVec n) :
    vecL1Norm v = ∑ i : Fin n, |v.ofLp i| := rfl

/-- Nonnegativity of `vecL1Norm`. -/
theorem vecL1Norm_nonneg {n : ℕ} (v : ImageVec n) : 0 ≤ vecL1Norm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Zero characterization of `vecL1Norm`. -/
@[simp, grind =]
theorem vecL1Norm_eq_zero_iff {n : ℕ} (v : ImageVec n) : vecL1Norm v = 0 ↔ v = 0 := by
  rw [vecL1Norm_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ abs_nonneg (v.ofLp i))]
  constructor
  · intro h
    apply WithLp.ofLp_injective
    funext i
    exact abs_eq_zero.mp (h i (Finset.mem_univ i))
  · rintro rfl i _; simp

/-- Triangle inequality for `vecL1Norm`. -/
theorem vecL1Norm_add_le {n : ℕ} (u v : ImageVec n) :
    vecL1Norm (u + v) ≤ vecL1Norm u + vecL1Norm v := by
  rw [vecL1Norm_def, vecL1Norm_def, vecL1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (u.ofLp i) (v.ofLp i)

/-- Triangle inequality for `vecL1Norm (u - v)`. -/
theorem vecL1Norm_sub_le {n : ℕ} (u v w : ImageVec n) :
    vecL1Norm (u - w) ≤ vecL1Norm (u - v) + vecL1Norm (v - w) := by
  simpa [sub_add_sub_cancel] using vecL1Norm_add_le (u - v) (v - w)

/-- Symmetry of `vecL1Norm (u - v)`. -/
theorem vecL1Norm_sub_comm {n : ℕ} (u v : ImageVec n) :
    vecL1Norm (u - v) = vecL1Norm (v - u) := by
  refine Finset.sum_congr rfl fun i _ ↦ abs_sub_comm _ _

/-- Equivalence between `vecL1Norm` and the Euclidean $\ell_2$ norm on $\mathbb{R}^n$:
$\|\mathbf{v}\|_2 \le \|\mathbf{v}\|_1 \le \sqrt{n}\,\|\mathbf{v}\|_2$. -/
theorem norm_le_vecL1Norm {n : ℕ} (v : ImageVec n) : ‖v‖ ≤ vecL1Norm v := by
  have hsq : ‖v‖ ^ 2 ≤ vecL1Norm v ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, vecL1Norm_def]
    calc
      ∑ i : Fin n, v.ofLp i ^ 2 = ∑ i : Fin n, |v.ofLp i| ^ 2 := by simp [sq_abs]
      _ ≤ (∑ i : Fin n, |v.ofLp i|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _
  exact le_of_sq_le_sq hsq (vecL1Norm_nonneg v)

/-- Upper $\ell_1$-$\ell_2$ norm bound `vecL1Norm v ≤ √n * ‖v‖`. -/
theorem vecL1Norm_le_sqrt_mul_norm {n : ℕ} (v : ImageVec n) :
    vecL1Norm v ≤ Real.sqrt (n : ℝ) * ‖v‖ := by
  have hsq : vecL1Norm v ^ 2 ≤ (Real.sqrt (n : ℝ) * ‖v‖) ^ 2 := by
    rw [vecL1Norm_def, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), EuclideanSpace.real_norm_sq_eq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n ↦ (1 : ℝ)) (fun i : Fin n ↦ |v.ofLp i|)
    simpa [Finset.card_univ, Fintype.card_fin, sq_abs] using hcs
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Continuity of `vecL1Norm`. -/
@[continuity, fun_prop]
theorem continuous_vecL1Norm (n : ℕ) : Continuous (vecL1Norm (n := n)) := by
  rw [show (vecL1Norm (n := n)) = fun v ↦ ∑ i : Fin n, |v.ofLp i| from funext vecL1Norm_def]
  have hterm : ∀ i : Fin n, Continuous fun v : ImageVec n ↦ |v.ofLp i| :=
    fun i ↦ continuous_abs.comp ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))
  fun_prop

/-- Supremum/$\ell_\infty$ norm on $\mathbb{R}^n$: $\|\mathbf{v}\|_\infty = \sup_i |v_i|$. -/
def vecLInfNorm {n : ℕ} (v : ImageVec n) : ℝ :=
  ‖v.ofLp‖

/-- Definitional unfolding of `vecLInfNorm`. -/
theorem vecLInfNorm_def {n : ℕ} (v : ImageVec n) : vecLInfNorm v = ‖v.ofLp‖ := rfl

/-- Bound `vecL1Norm v ≤ n * vecLInfNorm v`. -/
theorem vecL1Norm_le_card_mul_vecLInfNorm {n : ℕ} (v : ImageVec n) :
    vecL1Norm v ≤ (n : ℝ) * vecLInfNorm v := by
  rw [vecL1Norm_def, vecLInfNorm_def]
  calc
    ∑ i : Fin n, |v.ofLp i| ≤ ∑ _i : Fin n, ‖v.ofLp‖ :=
      Finset.sum_le_sum fun i _ ↦ norm_le_pi_norm v.ofLp i
    _ = (n : ℝ) * ‖v.ofLp‖ := by simp

/-- Bound `vecLInfNorm v ≤ ‖v‖`. -/
theorem vecLInfNorm_le_norm {n : ℕ} (v : ImageVec n) : vecLInfNorm v ≤ ‖v‖ := by
  rw [vecLInfNorm_def]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i

/-- The induced $\ell_{2,1}/\ell_1$ operator bound
$\|\mathbf{D}\|_{2,1} := \sup \{ \|\mathbf{D}\mathbf{x}\|_{2,1} \mid \|\mathbf{x}\|_1 \le 1 \}$. -/
noncomputable def grad2DOpNormL1 {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n) : ℝ :=
  sSup ((fun x : ImageVec n ↦ totalVariation Dh Dv x) '' {x | vecL1Norm x ≤ 1})

/-- Unfolding of `grad2DOpNormL1`. -/
theorem grad2DOpNormL1_def {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n) :
    grad2DOpNormL1 Dh Dv =
      sSup ((fun x : ImageVec n ↦ totalVariation Dh Dv x) '' {x | vecL1Norm x ≤ 1}) := rfl

/-- Elementary bound `totalVariation Dh Dv x ≤ Real.sqrt n * ‖grad2D Dh Dv‖ * vecL1Norm x`. -/
theorem totalVariation_le_const_mul_vecL1Norm {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (x : ImageVec n) :
    totalVariation Dh Dv x ≤ Real.sqrt (n : ℝ) * ‖grad2D Dh Dv‖ * vecL1Norm x := by
  calc
    totalVariation Dh Dv x = groupL21Norm (grad2D Dh Dv x) := rfl
    _ ≤ Real.sqrt (n : ℝ) * ‖grad2D Dh Dv x‖ := groupL21Norm_le_sqrt_mul_norm _
    _ ≤ Real.sqrt (n : ℝ) * (‖grad2D Dh Dv‖ * ‖x‖) := by
      gcongr; exact (grad2D Dh Dv).le_opNorm x
    _ ≤ Real.sqrt (n : ℝ) * (‖grad2D Dh Dv‖ * vecL1Norm x) := by
      gcongr; exact norm_le_vecL1Norm x
    _ = Real.sqrt (n : ℝ) * ‖grad2D Dh Dv‖ * vecL1Norm x := by ring

/-- Nonnegativity of `grad2DOpNormL1`. -/
theorem grad2DOpNormL1_nonneg {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n) :
    0 ≤ grad2DOpNormL1 Dh Dv := by
  refine le_csSup ?_ ?_
  · refine ⟨Real.sqrt (n : ℝ) * ‖grad2D Dh Dv‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx' : vecL1Norm x ≤ 1 := by simpa only [Set.mem_ofPred_eq] using hx
    calc
      totalVariation Dh Dv x ≤ Real.sqrt (n : ℝ) * ‖grad2D Dh Dv‖ * vecL1Norm x :=
        totalVariation_le_const_mul_vecL1Norm Dh Dv x
      _ ≤ Real.sqrt (n : ℝ) * ‖grad2D Dh Dv‖ * 1 := by gcongr
      _ = Real.sqrt (n : ℝ) * ‖grad2D Dh Dv‖ := mul_one _
  · exact ⟨0, by simp [vecL1Norm_def], totalVariation_zero Dh Dv⟩

/-- Operator-norm inequality
$\|\mathbf{D}\mathbf{x}\|_{2,1} \le \|\mathbf{D}\|_{2,1} \|\mathbf{x}\|_1$. -/
theorem totalVariation_le_grad2DOpNormL1_mul_vecL1Norm {n : ℕ}
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (x : ImageVec n) :
    totalVariation Dh Dv x ≤ grad2DOpNormL1 Dh Dv * vecL1Norm x := by
  have hbdd : BddAbove
      ((fun y : ImageVec n ↦ totalVariation Dh Dv y) '' {y | vecL1Norm y ≤ 1}) := by
    refine ⟨Real.sqrt (n : ℝ) * ‖grad2D Dh Dv‖, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hy' : vecL1Norm y ≤ 1 := by simpa only [Set.mem_ofPred_eq] using hy
    calc
      totalVariation Dh Dv y ≤ Real.sqrt (n : ℝ) * ‖grad2D Dh Dv‖ * vecL1Norm y :=
        totalVariation_le_const_mul_vecL1Norm Dh Dv y
      _ ≤ Real.sqrt (n : ℝ) * ‖grad2D Dh Dv‖ * 1 := by gcongr
      _ = Real.sqrt (n : ℝ) * ‖grad2D Dh Dv‖ := mul_one _
  by_cases hx : x = 0
  · subst hx; simp [vecL1Norm_def]
  · have hxpos : 0 < vecL1Norm x := lt_of_le_of_ne (vecL1Norm_nonneg x) (by
      intro h0; exact hx ((vecL1Norm_eq_zero_iff x).mp h0.symm))
    have hunit : vecL1Norm ((vecL1Norm x)⁻¹ • x) = 1 := by
      rw [vecL1Norm_def]
      calc
        ∑ i : Fin n, |((vecL1Norm x)⁻¹ • x).ofLp i|
            = ∑ i : Fin n, (vecL1Norm x)⁻¹ * |x.ofLp i| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
            abs_of_nonneg (inv_nonneg.mpr hxpos.le)]
        _ = (vecL1Norm x)⁻¹ * vecL1Norm x := by rw [← Finset.mul_sum, vecL1Norm_def]
        _ = 1 := inv_mul_cancel₀ hxpos.ne'
    have hsup : totalVariation Dh Dv ((vecL1Norm x)⁻¹ • x) ≤ grad2DOpNormL1 Dh Dv :=
      le_csSup hbdd ⟨_, hunit.le, rfl⟩
    rw [totalVariation_smul, abs_of_nonneg (inv_nonneg.mpr hxpos.le)] at hsup
    calc
      totalVariation Dh Dv x
          = vecL1Norm x * ((vecL1Norm x)⁻¹ * totalVariation Dh Dv x) := by
            field_simp [hxpos.ne']
      _ ≤ vecL1Norm x * grad2DOpNormL1 Dh Dv :=
        mul_le_mul_of_nonneg_left hsup hxpos.le
      _ = grad2DOpNormL1 Dh Dv * vecL1Norm x := mul_comm _ _

/-- The space-variant weighted Total Variation functional
$TV_{\mathbf{w}}(\mathbf{x}) := \sum_{i=1}^n w_i |\mathbf{D}\mathbf{x}|_i =
\|\mathbf{w} \odot |\mathbf{D}\mathbf{x}|\|_1$. -/
noncomputable def weightedTV {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (w x : ImageVec n) : ℝ :=
  ∑ i : Fin n, w.ofLp i * (gradMag Dh Dv x).ofLp i

/-- Definitional unfolding of `weightedTV`. -/
theorem weightedTV_def {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (w x : ImageVec n) :
    weightedTV Dh Dv w x = ∑ i : Fin n, w.ofLp i * (gradMag Dh Dv x).ofLp i := rfl

/-- At uniform unit weights `w = 1`, `weightedTV` reduces to `totalVariation`. -/
theorem weightedTV_ones {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (x : ImageVec n) :
    weightedTV Dh Dv (WithLp.toLp 2 (fun _ ↦ (1 : ℝ))) x = totalVariation Dh Dv x := by
  simp [weightedTV_def, totalVariation_eq_sum]

/-- Zero evaluation of `weightedTV`. -/
@[simp, grind =]
theorem weightedTV_zero {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (w : ImageVec n) :
    weightedTV Dh Dv w 0 = 0 := by
  simp [weightedTV_def]

/-- Nonnegativity of `weightedTV` when weights are nonnegative. -/
theorem weightedTV_nonneg {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {w : ImageVec n} (hw : ∀ i, 0 ≤ w.ofLp i) (x : ImageVec n) :
    0 ≤ weightedTV Dh Dv w x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (gradMag_nonneg Dh Dv x i)

/-- Triangle inequality for `weightedTV` when weights are nonnegative. -/
theorem weightedTV_add_le {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {w : ImageVec n} (hw : ∀ i, 0 ≤ w.ofLp i) (x y : ImageVec n) :
    weightedTV Dh Dv w (x + y) ≤ weightedTV Dh Dv w x + weightedTV Dh Dv w y := by
  rw [weightedTV_def, weightedTV_def, weightedTV_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have htri : (gradMag Dh Dv (x + y)).ofLp i ≤
      (gradMag Dh Dv x).ofLp i + (gradMag Dh Dv y).ofLp i := by
    rw [gradMag_eq_norm_gradBlock, gradMag_eq_norm_gradBlock, gradMag_eq_norm_gradBlock, map_add,
      WithLp.ofLp_add, Pi.add_apply]
    exact norm_add_le _ _
  calc
    w.ofLp i * (gradMag Dh Dv (x + y)).ofLp i
        ≤ w.ofLp i * ((gradMag Dh Dv x).ofLp i + (gradMag Dh Dv y).ofLp i) :=
      mul_le_mul_of_nonneg_left htri (hw i)
    _ = w.ofLp i * (gradMag Dh Dv x).ofLp i + w.ofLp i * (gradMag Dh Dv y).ofLp i := by ring

/-- Positive/absolute homogeneity of `weightedTV`. -/
theorem weightedTV_smul {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (w : ImageVec n) (c : ℝ) (x : ImageVec n) :
    weightedTV Dh Dv w (c • x) = |c| * weightedTV Dh Dv w x := by
  rw [weightedTV_def, weightedTV_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnorm : (gradMag Dh Dv (c • x)).ofLp i = |c| * (gradMag Dh Dv x).ofLp i := by
    rw [gradMag_eq_norm_gradBlock, gradMag_eq_norm_gradBlock, map_smul, WithLp.ofLp_smul,
      Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  rw [hnorm]; ring

/-- Convexity of `weightedTV` on `Set.univ` for nonnegative weights. -/
theorem convexOn_weightedTV {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {w : ImageVec n} (hw : ∀ i, 0 ≤ w.ofLp i) :
    ConvexOn ℝ Set.univ (weightedTV Dh Dv w) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  calc
    weightedTV Dh Dv w (a • x + b • y)
        ≤ weightedTV Dh Dv w (a • x) + weightedTV Dh Dv w (b • y) :=
      weightedTV_add_le Dh Dv hw _ _
    _ = |a| * weightedTV Dh Dv w x + |b| * weightedTV Dh Dv w y := by
      rw [weightedTV_smul, weightedTV_smul]
    _ = a * weightedTV Dh Dv w x + b * weightedTV Dh Dv w y := by
      rw [abs_of_nonneg ha, abs_of_nonneg hb]

/-- Continuity of `weightedTV`. -/
@[continuity, fun_prop]
theorem continuous_weightedTV {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (w : ImageVec n) :
    Continuous (weightedTV Dh Dv w) := by
  rw [show weightedTV Dh Dv w = fun x ↦ ∑ i : Fin n, w.ofLp i * ‖(gradBlock Dh Dv x).ofLp i‖ from
    funext fun x ↦ Finset.sum_congr rfl fun i _ ↦ by rw [gradMag_eq_norm_gradBlock]]
  have hterm : ∀ i : Fin n, Continuous fun x : ImageVec n ↦
      w.ofLp i * ‖(gradBlock Dh Dv x).ofLp i‖ := fun i ↦
    continuous_const.mul (continuous_norm.comp ((continuous_apply i).comp
      ((PiLp.continuous_ofLp 2 _).comp (gradBlock Dh Dv).continuous)))
  fun_prop

/-- Weighted component linear operator $\mathbf{W}\mathbf{D}_h : \mathbb{R}^n \to
\mathbb{R}^n$ scaling coordinate $i$ by $w_i$. -/
noncomputable def weightedComp {n : ℕ} (w : ImageVec n) (D : ImageVec n →L[ℝ] ImageVec n) :
    ImageVec n →L[ℝ] ImageVec n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ w.ofLp i * (D x).ofLp i)
      map_add' := fun x y ↦ by apply WithLp.ofLp_injective; funext i; simp; ring
      map_smul' := fun c x ↦ by apply WithLp.ofLp_injective; funext i; simp; ring }

/-- Evaluation formula for `weightedComp`. -/
@[simp, grind =]
theorem weightedComp_apply {n : ℕ} (w : ImageVec n) (D : ImageVec n →L[ℝ] ImageVec n)
    (x : ImageVec n) (i : Fin n) :
    (weightedComp w D x).ofLp i = w.ofLp i * (D x).ofLp i := rfl

/-- The diagonal-weighted gradient operator $\mathbf{W}\mathbf{D} : \mathbb{R}^n \to
\mathbb{R}^{2n}$ multiplying both horizontal and vertical block entries of pixel $i$ by $w_i$. -/
noncomputable def weightedGrad {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (w : ImageVec n) : ImageVec n →L[ℝ] DualGradVec n :=
  grad2D (weightedComp w Dh) (weightedComp w Dv)

/-- Definitional unfolding of `weightedGrad`. -/
theorem weightedGrad_def {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (w : ImageVec n) :
    weightedGrad Dh Dv w = grad2D (weightedComp w Dh) (weightedComp w Dv) := rfl

/-- Evaluation of `weightedGrad` on horizontal indices `Fin.castAdd n i`. -/
@[simp, grind =]
theorem weightedGrad_castAdd {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (w x : ImageVec n) (i : Fin n) :
    (weightedGrad Dh Dv w x).ofLp (Fin.castAdd n i) = w.ofLp i * (Dh x).ofLp i := by
  rw [weightedGrad_def, grad2D_castAdd, weightedComp_apply]

/-- Evaluation of `weightedGrad` on vertical indices `Fin.natAdd n i`. -/
@[simp, grind =]
theorem weightedGrad_natAdd {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (w x : ImageVec n) (i : Fin n) :
    (weightedGrad Dh Dv w x).ofLp (Fin.natAdd n i) = w.ofLp i * (Dv x).ofLp i := by
  rw [weightedGrad_def, grad2D_natAdd, weightedComp_apply]

/-- When $0 \le w_i$ for all $i$,
`groupL21Norm (weightedGrad Dh Dv w x) = weightedTV Dh Dv w x`. -/
theorem groupL21Norm_weightedGrad_eq_weightedTV {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {w : ImageVec n} (hw : ∀ i, 0 ≤ w.ofLp i) (x : ImageVec n) :
    groupL21Norm (weightedGrad Dh Dv w x) = weightedTV Dh Dv w x := by
  rw [groupL21Norm_def, weightedTV_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weightedGrad_castAdd, weightedGrad_natAdd, gradMag_apply]
  rw [show (w.ofLp i * (Dh x).ofLp i) ^ 2 + (w.ofLp i * (Dv x).ofLp i) ^ 2 =
      w.ofLp i ^ 2 * ((Dh x).ofLp i ^ 2 + (Dv x).ofLp i ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hw i)]

/-- Total $p$-Variation regularizer $||\mathbf{D}\mathbf{x}||_{2,p}^p =
\sum_{i=1}^n |\mathbf{D}\mathbf{x}|_i^p$ ($0 < p < 1$). -/
noncomputable def totalPVariation {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (p : ℝ) (x : ImageVec n) : ℝ :=
  ∑ i : Fin n, ((gradMag Dh Dv x).ofLp i) ^ p

/-- Definitional unfolding of `totalPVariation`. -/
theorem totalPVariation_def {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (p : ℝ)
    (x : ImageVec n) :
    totalPVariation Dh Dv p x = ∑ i : Fin n, ((gradMag Dh Dv x).ofLp i) ^ p := rfl

/-- Least-squares data fidelity functional $\mathcal{F}(\mathbf{x}, \mathbf{y}^\delta) =
\frac{1}{2} \|\mathbf{K}\mathbf{x} - \mathbf{y}^\delta\|_2^2$. -/
noncomputable def fidelity {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (y : SinoVec m) (x : ImageVec n) : ℝ :=
  (1 / 2 : ℝ) * ‖K x - y‖ ^ 2

/-- Definitional unfolding of `fidelity`. -/
theorem fidelity_def {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m) (y : SinoVec m)
    (x : ImageVec n) :
    fidelity K y x = (1 / 2 : ℝ) * ‖K x - y‖ ^ 2 := rfl

/-- Nonnegativity of `fidelity`. -/
theorem fidelity_nonneg {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m) (y : SinoVec m)
    (x : ImageVec n) :
    0 ≤ fidelity K y x := by
  rw [fidelity_def]; positivity

/-- Continuity of `fidelity`. -/
@[continuity, fun_prop]
theorem continuous_fidelity {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m) (y : SinoVec m) :
    Continuous (fidelity K y) := by
  rw [show fidelity K y = fun x ↦ (1 / 2 : ℝ) * ‖K x - y‖ ^ 2 from funext (fidelity_def K y)]
  fun_prop

/-- Convexity of `fidelity` on `Set.univ`. -/
theorem convexOn_fidelity {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m) (y : SinoVec m) :
    ConvexOn ℝ Set.univ (fidelity K y) := by
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
  simp only [fidelity_def, smul_eq_mul]
  have hvec : K (a • x + b • z) - y = a • (K x - y) + b • (K z - y) := by
    rw [map_add, map_smul, map_smul]
    calc (a • K x + b • K z) - y = (a • K x + b • K z) - (a + b) • y := by rw [hab, one_smul]
      _ = a • (K x - y) + b • (K z - y) := by rw [add_smul, smul_sub, smul_sub]; abel
  have htri : ‖K (a • x + b • z) - y‖ ≤ a * ‖K x - y‖ + b * ‖K z - y‖ := by
    rw [hvec]
    exact (norm_add_le _ _).trans_eq <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : ‖K (a • x + b • z) - y‖ ^ 2 ≤ a * ‖K x - y‖ ^ 2 + b * ‖K z - y‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hdiff : a * ‖K x - y‖ ^ 2 + b * ‖K z - y‖ ^ 2 - (a * ‖K x - y‖ + b * ‖K z - y‖) ^ 2 =
        a * b * (‖K x - y‖ - ‖K z - y‖) ^ 2 := by
      linear_combination (a * ‖K x - y‖ ^ 2 + b * ‖K z - y‖ ^ 2) * hab.symm
    nlinarith [sq_nonneg (‖K x - y‖ - ‖K z - y‖), mul_nonneg ha hb]
  nlinarith

/-- Variational objective $\mathcal{J}(\mathbf{x}, \mathbf{y}^\delta) :=
\frac{1}{2} \|\mathbf{K}\mathbf{x} - \mathbf{y}^\delta\|_2^2 + \lambda \mathcal{R}(\mathbf{x})$
with arbitrary regularizer $\mathcal{R}$. -/
noncomputable def variationalObj {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (R : ImageVec n → ℝ) (lam : ℝ) (y : SinoVec m) (x : ImageVec n) : ℝ :=
  fidelity K y x + lam * R x

/-- Definitional unfolding of `variationalObj`. -/
theorem variationalObj_def {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (R : ImageVec n → ℝ) (lam : ℝ) (y : SinoVec m) (x : ImageVec n) :
    variationalObj K R lam y x = fidelity K y x + lam * R x := rfl

/-- Space-variant TV variational objective
$\mathcal{J}(\mathbf{x}, \mathbf{y}^\delta) =
\frac{1}{2} \|\mathbf{K}\mathbf{x} - \mathbf{y}^\delta\|_2^2 +
\lambda \|\mathbf{w} \odot |\mathbf{D}\mathbf{x}|\|_1$. -/
noncomputable def weightedObjective {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (lam : ℝ) (w : ImageVec n)
    (y : SinoVec m) (x : ImageVec n) : ℝ :=
  variationalObj K (weightedTV Dh Dv w) lam y x

/-- Definitional unfolding of `weightedObjective`. -/
theorem weightedObjective_def {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (lam : ℝ) (w : ImageVec n)
    (y : SinoVec m) (x : ImageVec n) :
    weightedObjective K Dh Dv lam w y x = fidelity K y x + lam * weightedTV Dh Dv w x := rfl

/-- Continuity of `weightedObjective`. -/
@[continuity, fun_prop]
theorem continuous_weightedObjective {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (lam : ℝ) (w : ImageVec n) (y : SinoVec m) :
    Continuous (weightedObjective K Dh Dv lam w y) :=
  (continuous_fidelity K y).add (continuous_const.mul (continuous_weightedTV Dh Dv w))

/-- Convexity of `weightedObjective` on `Set.univ` when `0 ≤ lam` and weights are nonnegative. -/
theorem convexOn_weightedObjective {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) {lam : ℝ} (hlam : 0 ≤ lam)
    {w : ImageVec n} (hw : ∀ i, 0 ≤ w.ofLp i) (y : SinoVec m) :
    ConvexOn ℝ Set.univ (weightedObjective K Dh Dv lam w y) :=
  (convexOn_fidelity K y).add ((convexOn_weightedTV Dh Dv hw).smul hlam)

/-- The set of global constrained minimizers
$\mathcal{M} = \{ \mathbf{x} \in \mathcal{X} \mid \forall \mathbf{z} \in \mathcal{X},\,
J(\mathbf{x}) \le J(\mathbf{z}) \}$ using `IsMinOn`. -/
def minSet {n : ℕ} (J : ImageVec n → ℝ) : Set (ImageVec n) :=
  {x ∈ nonnegOrthant n | IsMinOn J (nonnegOrthant n) x}

/-- Definitional unfolding of `minSet`. -/
theorem minSet_def {n : ℕ} (J : ImageVec n → ℝ) :
    minSet J = {x ∈ nonnegOrthant n | IsMinOn J (nonnegOrthant n) x} := rfl

/-- Membership characterization for `minSet`. -/
@[simp, grind =]
theorem mem_minSet_iff {n : ℕ} {J : ImageVec n → ℝ} {x : ImageVec n} :
    x ∈ minSet J ↔ x ∈ nonnegOrthant n ∧ IsMinOn J (nonnegOrthant n) x := Iff.rfl

/-- Convexity of `minSet J` when `J` is convex on `Set.univ`. -/
theorem convex_minSet {n : ℕ} {J : ImageVec n → ℝ} (hJ : ConvexOn ℝ Set.univ J) :
    Convex ℝ (minSet J) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_nonnegOrthant n hx.1 hy.1 ha hb hab, fun z hz ↦ ?_⟩
  have hconv := hJ.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hconv
  have hxle : J x ≤ J z := hx.2 hz
  have hyle : J y ≤ J z := hy.2 hz
  calc
    J (a • x + b • y) ≤ a * J x + b * J y := hconv
    _ ≤ a * J z + b * J z := add_le_add
      (mul_le_mul_of_nonneg_left hxle ha) (mul_le_mul_of_nonneg_left hyle hb)
    _ = (a + b) * J z := by ring
    _ = J z := by rw [hab, one_mul]

/-- Any two minimizers in `minSet J` achieve the same minimum value. -/
theorem eq_of_mem_minSet {n : ℕ} {J : ImageVec n → ℝ} {x₁ x₂ : ImageVec n}
    (hx₁ : x₁ ∈ minSet J) (hx₂ : x₂ ∈ minSet J) : J x₁ = J x₂ :=
  le_antisymm (hx₁.2 hx₂.1) (hx₂.2 hx₁.1)

/-- The dual subgradient witness map $\hat{\mathbf{D}} : \mathbb{R}^n \to \mathbb{R}^{2n}$
defined piecewise by
$(\hat{\mathbf{D}}\mathbf{x})_i = (\mathbf{D}_h\mathbf{x})_i / |\mathbf{D}\mathbf{x}|_i$
(or $1/2$ when $|\mathbf{D}\mathbf{x}|_i = 0$) on horizontal indices and analogously on
vertical indices. -/
noncomputable def dHat {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (x : ImageVec n) : DualGradVec n :=
  WithLp.toLp 2 <| Fin.addCases
    (fun i : Fin n ↦
      if (gradMag Dh Dv x).ofLp i ≠ 0 then (Dh x).ofLp i / (gradMag Dh Dv x).ofLp i
      else (1 / 2 : ℝ))
    (fun i : Fin n ↦
      if (gradMag Dh Dv x).ofLp i ≠ 0 then (Dv x).ofLp i / (gradMag Dh Dv x).ofLp i
      else (1 / 2 : ℝ))

/-- Definitional unfolding of `dHat`. -/
theorem dHat_def {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (x : ImageVec n) :
    dHat Dh Dv x = WithLp.toLp 2 (Fin.addCases
      (fun i : Fin n ↦
        if (gradMag Dh Dv x).ofLp i ≠ 0 then (Dh x).ofLp i / (gradMag Dh Dv x).ofLp i
        else (1 / 2 : ℝ))
      (fun i : Fin n ↦
        if (gradMag Dh Dv x).ofLp i ≠ 0 then (Dv x).ofLp i / (gradMag Dh Dv x).ofLp i
        else (1 / 2 : ℝ))) := rfl

/-- Evaluation of `dHat` on horizontal indices `Fin.castAdd n i`. -/
@[simp, grind =]
theorem dHat_castAdd {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (x : ImageVec n) (i : Fin n) :
    (dHat Dh Dv x).ofLp (Fin.castAdd n i) =
      if (gradMag Dh Dv x).ofLp i ≠ 0 then (Dh x).ofLp i / (gradMag Dh Dv x).ofLp i
      else (1 / 2 : ℝ) := by
  simp [dHat_def]

/-- Evaluation of `dHat` on vertical indices `Fin.natAdd n i`. -/
@[simp, grind =]
theorem dHat_natAdd {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (x : ImageVec n) (i : Fin n) :
    (dHat Dh Dv x).ofLp (Fin.natAdd n i) =
      if (gradMag Dh Dv x).ofLp i ≠ 0 then (Dv x).ofLp i / (gradMag Dh Dv x).ofLp i
      else (1 / 2 : ℝ) := by
  rw [dHat_def, WithLp.ofLp_toLp, Fin.addCases_right]

/-! ### 3. Coercivity and Existence of Minimizers -/

private lemma exists_pos_lower_bound_of_trivial_inter_ker {m n : ℕ}
    (K : ImageVec n →L[ℝ] SinoVec m) (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (hker : LinearMap.ker K.toLinearMap ⊓ LinearMap.ker (grad2D Dh Dv).toLinearMap = ⊥) :
    ∃ c > 0, ∀ x : ImageVec n, c * ‖x‖ ≤ ‖K x‖ + totalVariation Dh Dv x := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, one_pos, fun x ↦ ?_⟩
    have hx0 : x = 0 := by apply WithLp.ofLp_injective; funext i; exact Fin.elim0 i
    simp [hx0]
  have : Nonempty (ImageVec n) := ⟨0⟩
  have hS : IsCompact (Metric.sphere (0 : ImageVec n) 1) := isCompact_sphere 0 1
  have hSne : (Metric.sphere (0 : ImageVec n) 1).Nonempty := by
    have hn' : 0 < n := Nat.pos_of_ne_zero hn
    refine ⟨WithLp.toLp 2 (Pi.single ⟨0, hn'⟩ 1), ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    simp
  have hcont : Continuous fun x : ImageVec n ↦ ‖K x‖ + totalVariation Dh Dv x :=
    (continuous_norm.comp K.continuous).add
      ((continuous_groupL21Norm n).comp (grad2D Dh Dv).continuous)
  obtain ⟨u₀, hu₀, hmin⟩ := hS.exists_isMinOn hSne hcont.continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu₀
  have hpos : 0 < ‖K u₀‖ + totalVariation Dh Dv u₀ := by
    have hnn : 0 ≤ ‖K u₀‖ + totalVariation Dh Dv u₀ :=
      add_nonneg (norm_nonneg _) (totalVariation_nonneg Dh Dv u₀)
    refine lt_of_le_of_ne hnn fun heq ↦ ?_
    have hK0 : ‖K u₀‖ = 0 := by
      linarith [norm_nonneg (K u₀), totalVariation_nonneg Dh Dv u₀]
    have hTV0 : totalVariation Dh Dv u₀ = 0 := by
      linarith [norm_nonneg (K u₀), totalVariation_nonneg Dh Dv u₀]
    have hD0 : grad2D Dh Dv u₀ = 0 :=
      norm_le_zero_iff.mp ((norm_le_groupL21Norm _).trans_eq hTV0)
    have hmem : u₀ ∈ LinearMap.ker K.toLinearMap ⊓ LinearMap.ker (grad2D Dh Dv).toLinearMap :=
      ⟨norm_eq_zero.mp hK0, hD0⟩
    rw [hker, Submodule.mem_bot] at hmem
    rw [hmem, norm_zero] at hu₀_norm
    exact zero_ne_one hu₀_norm
  refine ⟨‖K u₀‖ + totalVariation Dh Dv u₀, hpos, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hmem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : ImageVec n) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne']
    have hle := hmin hmem
    change ‖K u₀‖ + totalVariation Dh Dv u₀ ≤
        ‖K (‖x‖⁻¹ • x)‖ + totalVariation Dh Dv (‖x‖⁻¹ • x) at hle
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le),
      totalVariation_smul, abs_of_nonneg (inv_nonneg.mpr hxpos.le), ← mul_add] at hle
    calc
      (‖K u₀‖ + totalVariation Dh Dv u₀) * ‖x‖
          ≤ (‖x‖⁻¹ * (‖K x‖ + totalVariation Dh Dv x)) * ‖x‖ :=
        mul_le_mul_of_nonneg_right hle hxpos.le
      _ = ‖K x‖ + totalVariation Dh Dv x := by field_simp [hxpos.ne']

/-- If $\ker \mathbf{K} \cap \ker \mathbf{D} = \{0\}$, $\lambda > 0$, and weights $w_i > 0$,
then `weightedObjective` is norm-coercive on `nonnegOrthant n` (in fact on $\mathbb{R}^n$). -/
theorem isNormCoerciveOn_weightedObjective {m n : ℕ}
    (K : ImageVec n →L[ℝ] SinoVec m) (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {lam : ℝ} (hlam : 0 < lam) {w : ImageVec n} (hw : ∀ i, 0 < w.ofLp i)
    (y : SinoVec m)
    (hker : LinearMap.ker K.toLinearMap ⊓ LinearMap.ker (grad2D Dh Dv).toLinearMap = ⊥) :
    TauCeti.IsNormCoerciveOn
      (fun x : ImageVec n ↦ (weightedObjective K Dh Dv lam w y x : EReal))
      (nonnegOrthant n) := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_lower_bound_of_trivial_inter_ker K Dh Dv hker
  have hwmin : ∃ w₀ > 0, ∀ i : Fin n, w₀ ≤ w.ofLp i := by
    by_cases hn : n = 0
    · subst hn; exact ⟨1, one_pos, fun i ↦ Fin.elim0 i⟩
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i ↦ w.ofLp i) hne
      exact ⟨w.ofLp i₀, hw i₀, fun i ↦ hi₀ i (Finset.mem_univ i)⟩
  obtain ⟨w₀, hw₀, hw_ge⟩ := hwmin
  rw [TauCeti.isNormCoerciveOn_iff]
  intro r
  rw [Metric.isBounded_iff_subset_closedBall (0 : ImageVec n)]
  refine ⟨(2 * max r 0 + 1 + ‖y‖) / c + max r 0 / (lam * w₀ * c) + 1, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hJx_le : weightedObjective K Dh Dv lam w y x ≤ r := by
    have h2 := hx.2
    rw [EReal.coe_le_coe_iff] at h2
    exact h2
  have htv_le_wtv : w₀ * totalVariation Dh Dv x ≤ weightedTV Dh Dv w x := by
    rw [totalVariation_eq_sum, weightedTV_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hw_ge i) (gradMag_nonneg Dh Dv x i)
  have hwtv_nn : 0 ≤ weightedTV Dh Dv w x :=
    weightedTV_nonneg Dh Dv (fun i ↦ (hw i).le) x
  have hfid_nn : 0 ≤ fidelity K y x := fidelity_nonneg K y x
  have hfid_le : (1 / 2 : ℝ) * ‖K x - y‖ ^ 2 ≤ max r 0 := by
    have h1 : fidelity K y x + lam * weightedTV Dh Dv w x ≤ r := hJx_le
    rw [fidelity_def] at h1
    have hmul : 0 ≤ lam * weightedTV Dh Dv w x := mul_nonneg hlam.le hwtv_nn
    have hr : r ≤ max r 0 := le_max_left r 0
    linarith
  have hKx_le : ‖K x‖ ≤ Real.sqrt (2 * max r 0) + ‖y‖ := by
    have hsq : ‖K x - y‖ ^ 2 ≤ 2 * max r 0 := by linarith
    have hnorm : ‖K x - y‖ ≤ Real.sqrt (2 * max r 0) :=
      Real.le_sqrt_of_sq_le hsq
    calc ‖K x‖ = ‖(K x - y) + y‖ := by congr 1; abel
      _ ≤ ‖K x - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ Real.sqrt (2 * max r 0) + ‖y‖ := add_le_add_left hnorm ‖y‖
  have hsqrt_le : Real.sqrt (2 * max r 0) ≤ 2 * max r 0 + 1 := by
    nlinarith [Real.sqrt_nonneg (2 * max r 0),
      Real.sq_sqrt (by positivity : 0 ≤ 2 * max r 0)]
  have htv_le : totalVariation Dh Dv x ≤ max r 0 / (lam * w₀) := by
    have h1 : lam * (w₀ * totalVariation Dh Dv x) ≤ max r 0 := by
      have h0 : fidelity K y x + lam * weightedTV Dh Dv w x ≤ r := hJx_le
      have h2 : lam * weightedTV Dh Dv w x ≤ max r 0 := by
        linarith [le_max_left r (0 : ℝ), hfid_nn]
      exact (mul_le_mul_of_nonneg_left htv_le_wtv hlam.le).trans h2
    have hlw : 0 < lam * w₀ := mul_pos hlam hw₀
    rw [le_div_iff₀ hlw]
    linarith
  have hcx : c * ‖x‖ ≤ (2 * max r 0 + 1 + ‖y‖) + max r 0 / (lam * w₀) := by
    have hbx := hbound x
    linarith
  have hcx' : ‖x‖ ≤ (2 * max r 0 + 1 + ‖y‖) / c + max r 0 / (lam * w₀ * c) := by
    rw [← le_div_iff₀' hc] at hcx
    calc ‖x‖ ≤ ((2 * max r 0 + 1 + ‖y‖) + max r 0 / (lam * w₀)) / c := hcx
      _ = (2 * max r 0 + 1 + ‖y‖) / c + max r 0 / (lam * w₀) / c := add_div _ _ _
      _ = (2 * max r 0 + 1 + ‖y‖) / c + max r 0 / (lam * w₀ * c) := by rw [div_div]
  linarith

/-- Existence of a global constrained minimizer in `nonnegOrthant n` for `weightedObjective`
whenever $\ker \mathbf{K} \cap \ker \mathbf{D} = \{0\}$, $\lambda > 0$, and $w_i > 0$ for all
$i$. -/
theorem exists_isMinOn_weightedObjective {m n : ℕ}
    (K : ImageVec n →L[ℝ] SinoVec m) (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {lam : ℝ} (hlam : 0 < lam) {w : ImageVec n} (hw : ∀ i, 0 < w.ofLp i)
    (y : SinoVec m)
    (hker : LinearMap.ker K.toLinearMap ⊓ LinearMap.ker (grad2D Dh Dv).toLinearMap = ⊥) :
    (minSet (weightedObjective K Dh Dv lam w y)).Nonempty := by
  have hconvOn : ConvexOn ℝ Set.univ (weightedObjective K Dh Dv lam w y) :=
    convexOn_weightedObjective K Dh Dv hlam.le (fun i ↦ (hw i).le) y
  have hconvEpi : Convex ℝ {p : ImageVec n × ℝ |
      (weightedObjective K Dh Dv lam w y p.1 : EReal) ≤ p.2} := by
    convert hconvOn.convex_epigraph using 1
    ext ⟨x, t⟩
    simp [EReal.coe_le_coe_iff]
  have hlsc : LowerSemicontinuous (fun x : ImageVec n ↦
      (weightedObjective K Dh Dv lam w y x : EReal)) :=
    (continuous_coe_real_ereal.comp
      (continuous_weightedObjective K Dh Dv lam w y)).lowerSemicontinuous
  have hcoerc : TauCeti.IsNormCoerciveOn
      (fun x : ImageVec n ↦ (weightedObjective K Dh Dv lam w y x : EReal))
      (nonnegOrthant n) :=
    isNormCoerciveOn_weightedObjective K Dh Dv hlam hw y hker
  obtain ⟨x₀, hx₀, hmin, _⟩ := TauCeti.exists_isMinOn_of_convex_epigraph
    (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (H := ImageVec n))
    (nonempty_nonnegOrthant n) (isClosed_nonnegOrthant n) (convex_nonnegOrthant n)
    hconvEpi hlsc (Or.inr hcoerc)
  refine ⟨x₀, hx₀, fun z hz ↦ ?_⟩
  have hle : ((weightedObjective K Dh Dv lam w y x₀ : ℝ) : EReal) ≤
      ((weightedObjective K Dh Dv lam w y z : ℝ) : EReal) := hmin hz
  exact EReal.coe_le_coe_iff.mp hle

/-! ### 4. Space-Variant Weights $\mathbf{w}_\eta(\tilde{\mathbf{x}})$ and Properties -/

/-- Scalar weight kernel
$f_{\eta, p}(\alpha) = \left(\frac{\eta}{\sqrt{\eta^2 + \alpha^2}}\right)^{1 - p}$. -/
noncomputable def weightScalar (p eta a : ℝ) : ℝ :=
  (eta / Real.sqrt (eta ^ 2 + a ^ 2)) ^ (1 - p)

/-- Definitional unfolding of `weightScalar`. -/
theorem weightScalar_def (p eta a : ℝ) :
    weightScalar p eta a = (eta / Real.sqrt (eta ^ 2 + a ^ 2)) ^ (1 - p) := rfl

/-- The space-variant TV weights vector
$\mathbf{w}_\eta(\tilde{\mathbf{x}}) = \left(\frac{\eta}{\sqrt{\eta^2 +
|\mathbf{D}\tilde{\mathbf{x}}|^2}}\right)^{1-p}$. -/
noncomputable def spaceVariantWeights {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (p eta : ℝ) (xTilde : ImageVec n) : ImageVec n :=
  WithLp.toLp 2 (fun i : Fin n ↦ weightScalar p eta ((gradMag Dh Dv xTilde).ofLp i))

/-- Definitional unfolding of `spaceVariantWeights`. -/
theorem spaceVariantWeights_def {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (p eta : ℝ) (xTilde : ImageVec n) :
    spaceVariantWeights Dh Dv p eta xTilde =
      WithLp.toLp 2 (fun i : Fin n ↦ weightScalar p eta ((gradMag Dh Dv xTilde).ofLp i)) := rfl

/-- Coordinate evaluation of `spaceVariantWeights`. -/
@[simp, grind =]
theorem spaceVariantWeights_apply {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (p eta : ℝ) (xTilde : ImageVec n) (i : Fin n) :
    (spaceVariantWeights Dh Dv p eta xTilde).ofLp i =
      weightScalar p eta ((gradMag Dh Dv xTilde).ofLp i) := rfl

/-- For $\eta > 0$ and any $p \in \mathbb{R}$, every entry $(w_\eta(\tilde{\mathbf{x}}))_i$ is
strictly positive. -/
theorem spaceVariantWeights_pos {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (p : ℝ) {eta : ℝ} (heta : 0 < eta)
    (xTilde : ImageVec n) (i : Fin n) :
    0 < (spaceVariantWeights Dh Dv p eta xTilde).ofLp i := by
  rw [spaceVariantWeights_apply, weightScalar_def]
  have hden : 0 < Real.sqrt (eta ^ 2 + (gradMag Dh Dv xTilde).ofLp i ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  exact Real.rpow_pos_of_pos (div_pos heta hden) (1 - p)

/-- For $\eta > 0$ and $p < 1$, every entry $(w_\eta(\tilde{\mathbf{x}}))_i$ satisfies
$(w_\eta(\tilde{\mathbf{x}}))_i \le 1$. -/
theorem spaceVariantWeights_le_one {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {p eta : ℝ} (hp1 : p < 1) (heta : 0 < eta)
    (xTilde : ImageVec n) (i : Fin n) :
    (spaceVariantWeights Dh Dv p eta xTilde).ofLp i ≤ 1 := by
  rw [spaceVariantWeights_apply, weightScalar_def]
  have hden : 0 < Real.sqrt (eta ^ 2 + (gradMag Dh Dv xTilde).ofLp i ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hle1 : eta / Real.sqrt (eta ^ 2 + (gradMag Dh Dv xTilde).ofLp i ^ 2) ≤ 1 := by
    rw [div_le_one hden]
    calc
      eta = Real.sqrt (eta ^ 2) := (Real.sqrt_sq heta.le).symm
      _ ≤ Real.sqrt (eta ^ 2 + (gradMag Dh Dv xTilde).ofLp i ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  exact Real.rpow_le_one (div_pos heta hden).le hle1 (sub_nonneg.mpr hp1.le)

/-- For $\eta > 0$ and $p < 1$, $(w_\eta(\tilde{\mathbf{x}}))_i = 1$ if and only if
$|\mathbf{D}\tilde{\mathbf{x}}|_i = 0$. -/
theorem spaceVariantWeights_eq_one_iff {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {p eta : ℝ} (hp1 : p < 1) (heta : 0 < eta)
    (xTilde : ImageVec n) (i : Fin n) :
    (spaceVariantWeights Dh Dv p eta xTilde).ofLp i = 1 ↔
      (gradMag Dh Dv xTilde).ofLp i = 0 := by
  rw [spaceVariantWeights_apply, weightScalar_def]
  have hden : 0 < Real.sqrt (eta ^ 2 + (gradMag Dh Dv xTilde).ofLp i ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hbase_pos : 0 < eta / Real.sqrt (eta ^ 2 + (gradMag Dh Dv xTilde).ofLp i ^ 2) :=
    div_pos heta hden
  have hexp_ne : (1 - p : ℝ) ≠ 0 := sub_ne_zero.mpr hp1.ne'
  constructor
  · intro heq
    have hbase_eq : eta / Real.sqrt (eta ^ 2 + (gradMag Dh Dv xTilde).ofLp i ^ 2) = 1 := by
      have hpow := congrArg (fun t : ℝ ↦ t ^ (1 - p)⁻¹) heq
      dsimp only at hpow
      rw [← Real.rpow_mul hbase_pos.le, mul_inv_cancel₀ hexp_ne, Real.rpow_one,
        Real.one_rpow] at hpow
      exact hpow
    rw [div_eq_one_iff_eq hden.ne'] at hbase_eq
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hbase_eq
    dsimp only at hsq
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hgrad_sq : (gradMag Dh Dv xTilde).ofLp i ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hgrad_sq
  · intro hzero
    rw [hzero]
    simp [Real.sqrt_sq heta.le, div_self heta.ne']

private lemma weightScalar_eq_rpow (p eta a : ℝ) (heta : 0 < eta) :
    weightScalar p eta a = eta ^ (1 - p) * (eta ^ 2 + a ^ 2) ^ (-((1 - p) / 2)) := by
  rw [weightScalar_def]
  have hpos : 0 < eta ^ 2 + a ^ 2 := by positivity
  have hsqrt : Real.sqrt (eta ^ 2 + a ^ 2) = (eta ^ 2 + a ^ 2) ^ ((1 / 2 : ℝ)) :=
    Real.sqrt_eq_rpow _
  rw [hsqrt, Real.div_rpow heta.le (Real.rpow_nonneg hpos.le _),
    ← Real.rpow_mul hpos.le, div_eq_mul_inv,
    ← Real.rpow_neg hpos.le]
  congr 1; congr 1; ring

private lemma abs_weightScalar_sub_le {p eta : ℝ} (hp1 : p < 1) (heta : 0 < eta)
    (a b : ℝ) :
    |weightScalar p eta a - weightScalar p eta b| ≤ ((1 - p) / eta) * |a - b| := by
  have heta_pos : 0 < eta := heta
  let g : ℝ → ℝ := fun t ↦ eta ^ (1 - p) * (eta ^ 2 + t ^ 2) ^ (-((1 - p) / 2))
  let g' : ℝ → ℝ := fun t ↦
    eta ^ (1 - p) * (-((1 - p) / 2) * (eta ^ 2 + t ^ 2) ^ (-((1 - p) / 2) - 1) * (2 * t))
  have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have ht_pos : 0 < eta ^ 2 + t ^ 2 := by positivity
    have hinner : HasDerivAt (fun u : ℝ ↦ eta ^ 2 + u ^ 2) (2 * t) t := by
      have hc := hasDerivAt_const t (eta ^ 2)
      have hp2 := hasDerivAt_pow 2 t
      exact (hc.add hp2).congr_deriv (by ring)
    have hrpow : HasDerivAt (fun u : ℝ ↦ (eta ^ 2 + u ^ 2) ^ (-((1 - p) / 2)))
        (-((1 - p) / 2) * (eta ^ 2 + t ^ 2) ^ (-((1 - p) / 2) - 1) * (2 * t)) t := by
      have hr := HasDerivAt.rpow hinner (hasDerivAt_const t (-((1 - p) / 2))) ht_pos
      simpa [mul_assoc, mul_comm, mul_left_comm] using hr
    exact ((hasDerivAt_const t (eta ^ (1 - p))).mul hrpow).congr_deriv (by simp [g'])
  have hbound : ∀ t : ℝ, |g' t| ≤ (1 - p) / eta := fun t ↦ by
    have ht_pos : 0 < eta ^ 2 + t ^ 2 := by positivity
    have hsqrt_pos : 0 < Real.sqrt (eta ^ 2 + t ^ 2) := Real.sqrt_pos.mpr ht_pos
    have hexpr : g' t = -((1 - p) * (t / Real.sqrt (eta ^ 2 + t ^ 2)) *
        (eta / Real.sqrt (eta ^ 2 + t ^ 2)) ^ (1 - p) / Real.sqrt (eta ^ 2 + t ^ 2)) := by
      dsimp only [g']
      have h1 : (eta ^ 2 + t ^ 2) ^ (-((1 - p) / 2) - 1) =
          (eta ^ 2 + t ^ 2) ^ (-((1 - p) / 2)) * (eta ^ 2 + t ^ 2)⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add ht_pos, Real.rpow_neg_one]
      have h2 : eta ^ (1 - p) * (eta ^ 2 + t ^ 2) ^ (-((1 - p) / 2)) =
          (eta / Real.sqrt (eta ^ 2 + t ^ 2)) ^ (1 - p) := by
        rw [← weightScalar_eq_rpow p eta t heta, weightScalar_def]
      have hsq : eta ^ 2 + t ^ 2 = Real.sqrt (eta ^ 2 + t ^ 2) ^ 2 :=
        (Real.sq_sqrt ht_pos.le).symm
      calc
        eta ^ (1 - p) * (-((1 - p) / 2) * (eta ^ 2 + t ^ 2) ^ (-((1 - p) / 2) - 1) * (2 * t))
            = -((1 - p) * t * (eta ^ (1 - p) * (eta ^ 2 + t ^ 2) ^ (-((1 - p) / 2))) *
                (eta ^ 2 + t ^ 2)⁻¹) := by
              rw [h1]; ring
        _ = -((1 - p) * t * (eta / Real.sqrt (eta ^ 2 + t ^ 2)) ^ (1 - p) *
              (Real.sqrt (eta ^ 2 + t ^ 2) ^ 2)⁻¹) := by
              rw [h2, ← hsq]
        _ = -((1 - p) * (t / Real.sqrt (eta ^ 2 + t ^ 2)) *
              (eta / Real.sqrt (eta ^ 2 + t ^ 2)) ^ (1 - p) / Real.sqrt (eta ^ 2 + t ^ 2)) := by
              field_simp [hsqrt_pos.ne']
    rw [hexpr, abs_neg, abs_div, abs_of_pos hsqrt_pos, abs_mul, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hp1.le)]
    have hnum_le1 : |t / Real.sqrt (eta ^ 2 + t ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos hsqrt_pos, div_le_one hsqrt_pos]
      calc |t| = Real.sqrt (t ^ 2) := (Real.sqrt_sq_eq_abs t).symm
        _ ≤ Real.sqrt (eta ^ 2 + t ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    have hden_ge : eta ≤ Real.sqrt (eta ^ 2 + t ^ 2) := by
      calc eta = Real.sqrt (eta ^ 2) := (Real.sqrt_sq heta_pos.le).symm
        _ ≤ Real.sqrt (eta ^ 2 + t ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have hrpow_abs : |((eta / Real.sqrt (eta ^ 2 + t ^ 2)) ^ (1 - p))| ≤ 1 := by
      have hb_pos : 0 < eta / Real.sqrt (eta ^ 2 + t ^ 2) := div_pos heta_pos hsqrt_pos
      rw [abs_of_pos (Real.rpow_pos_of_pos hb_pos _)]
      have hb_le1 : eta / Real.sqrt (eta ^ 2 + t ^ 2) ≤ 1 := by
        rwa [div_le_one hsqrt_pos]
      exact Real.rpow_le_one hb_pos.le hb_le1 (sub_nonneg.mpr hp1.le)
    calc (1 - p) * |t / Real.sqrt (eta ^ 2 + t ^ 2)| *
            |(eta / Real.sqrt (eta ^ 2 + t ^ 2)) ^ (1 - p)| / Real.sqrt (eta ^ 2 + t ^ 2)
        ≤ (1 - p) * 1 * 1 / Real.sqrt (eta ^ 2 + t ^ 2) := by
          gcongr
      _ = (1 - p) / Real.sqrt (eta ^ 2 + t ^ 2) := by ring
      _ ≤ (1 - p) / eta := by gcongr
  have hlip : LipschitzWith (Real.toNNReal ((1 - p) / eta)) g := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hderiv t).differentiableAt) fun t ↦ ?_
    have hd : deriv g t = g' t := (hderiv t).deriv
    rw [hd, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      Real.coe_toNNReal _ (by positivity)]
    exact hbound t
  have hdist := hlip.dist_le_mul a b
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at hdist
  simpa [weightScalar_eq_rpow p eta a heta, weightScalar_eq_rpow p eta b heta] using hdist

/-- Explicit $\ell_1$-Lipschitz bound for `spaceVariantWeights` with constant $(1 - p)/\eta$
when $\eta > 0$ and $p < 1$. -/
theorem vecL1Norm_spaceVariantWeights_sub_le {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {p eta : ℝ} (hp1 : p < 1) (heta : 0 < eta) (x₁ x₂ : ImageVec n) :
    vecL1Norm (spaceVariantWeights Dh Dv p eta x₁ - spaceVariantWeights Dh Dv p eta x₂) ≤
      ((1 - p) / eta) * vecL1Norm (gradMag Dh Dv x₁ - gradMag Dh Dv x₂) := by
  rw [vecL1Norm_def, vecL1Norm_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [WithLp.ofLp_sub, Pi.sub_apply, spaceVariantWeights_apply] using
    abs_weightScalar_sub_le hp1 heta ((gradMag Dh Dv x₁).ofLp i) ((gradMag Dh Dv x₂).ofLp i)

/-- For $\eta > 0$ and $p < 1$, $\mathbf{w}_\eta(\tilde{\mathbf{x}})$ is Lipschitz continuous as
a function of $|\mathbf{D}\tilde{\mathbf{x}}|$ in $\ell_1$-norm. -/
theorem lipschitz_spaceVariantWeights {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {p eta : ℝ} (hp1 : p < 1) (heta : 0 < eta) :
    ∃ L ≥ 0, ∀ x₁ x₂ : ImageVec n,
      vecL1Norm (spaceVariantWeights Dh Dv p eta x₁ - spaceVariantWeights Dh Dv p eta x₂) ≤
        L * vecL1Norm (gradMag Dh Dv x₁ - gradMag Dh Dv x₂) :=
  ⟨(1 - p) / eta, by positivity, vecL1Norm_spaceVariantWeights_sub_le Dh Dv hp1 heta⟩

end Papers.arxiv_2404_16900
