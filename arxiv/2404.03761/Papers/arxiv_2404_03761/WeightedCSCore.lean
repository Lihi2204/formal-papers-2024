module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ben Adcock, Simone Brugiapaglia, Nick Dexter, and Sebastian Moraga,
"Learning smooth functions in high dimensions: from sparse polynomials to deep neural networks",
arXiv:2404.03761 (v1), https://arxiv.org/abs/2404.03761. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.RestrictedInvertibility
public import PaperLib.Statistics.HighDimensional.WeightedSparsity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2404_03761.Combinatorics

/-!
# Deterministic Weighted Compressed Sensing in Hilbert Spaces

This module formalizes the deterministic Hilbert-space weighted compressed sensing theory used in
Adcock, Brugiapaglia, Dexter, and Moraga (`arXiv:2404.03761v1`, Sections 6 and 8.3):

1. **Hilbert-valued matrix action, norms, lifting, and Gram equivalence**:
   - Action `matActHilbert` of `A : Matrix ι J ℝ` on `z : J → V` in an arbitrary real
     inner product space `V`, together with `hilbertL2Norm` and
     `hilbertWeightedL1Norm`.
   - Span lifting between scalar and Hilbert-valued sampling discretizations
     (`hilbert_lift_lower_of_support`, `hilbert_lift_upper_of_support`,
     `hilbert_lift_iff_scalar`).
   - Basis and Gram-matrix reformulation using canonical `Matrix.gramMatrix` (`expandInBasis`,
     `norm_sq_expandInBasis`, `hilbertL2Norm_sq_matActHilbert_sub_expandInBasis`,
     `hilbertWeightedL1Norm_expandInBasis_of_orthonormal`).
2. **Weighted RIP and Hilbert-valued weighted rNSP**:
   - Canonical `Matrix.IsWeightedRestrictedIsometry` and `HasHilbertWeightedRNSP`.
   - `Matrix.IsWeightedRestrictedIsometry` of order $74 k$ ($\delta \le 1/5$) plus heavy-column
     control ($w_j^2 > 36 k$) implies `HasHilbertWeightedRNSP` with $\rho = 1/2$ and
     $\tau = (1 - \delta)^{-1/2}$ (`hasHilbertWeightedRNSP_of_hasWeightedRIP`).
3. **Perturbation stability**:
   - Entrywise perturbation bounds (`hilbertL2Norm_matActHilbert_sub_le_l1`,
     `hilbertL2Norm_matActHilbert_sub_le_l2`) and preservation of weighted rNSP
     (`hasHilbertWeightedRNSP_of_perturb`).
4. **Weighted square-root LASSO recovery for $\gamma$-minimizers**:
   - `weightedSqrtLassoObj`, `IsGammaMinimizer`, Markov-threshold
     $\ell^2$ control (`hilbertL2Norm_le_of_hasHilbertWeightedRNSP`), and $\ell^1_w$
     and $\ell^2$ recovery bounds (`weightedSqrtLasso_l1_recovery`,
     `weightedSqrtLasso_l2_recovery`).
5. **Necessity of sampling discretizations and non-vacuity**:
   - Sharp lower bound $(1 - \delta) / \sqrt{\alpha}$ on the $\varepsilon$-Lipschitz constant of any
     $\delta$-accurate reconstruction map (`sampling_discretization_necessity`), and concrete
     witnesses on `Fin 2` (`weightedCSCore_nonvacuity_fin2`).

## Main declarations

- `matActHilbert`, `hilbertL2Norm`,
  `hilbertWeightedL1Norm`, `hilbert_lift_lower_of_support`,
  `hilbert_lift_upper_of_support`, `hilbert_lift_iff_scalar`.
- `expandInBasis`, `norm_sq_expandInBasis`,
  `hilbertL2Norm_sq_matActHilbert_sub_expandInBasis`,
  `hilbertL2Norm_sq_matActHilbert_sub_of_orthonormal`,
  `hilbertWeightedL1Norm_expandInBasis_of_orthonormal`.
- `HasHilbertWeightedRNSP`, `hasHilbertWeightedRNSP_of_hasWeightedRIP`,
  `hasHilbertWeightedRNSP_of_hasWeightedRIP_of_le`.
- `hilbertL2Norm_matActHilbert_sub_le_l1`,
  `hilbertL2Norm_matActHilbert_sub_le_l2`,
  `hasHilbertWeightedRNSP_of_perturb`.
- `weightedSqrtLassoObj`, `IsGammaMinimizer`,
  `hilbertL2Norm_le_of_hasHilbertWeightedRNSP`,
  `weightedSqrtLasso_master_ineq`, `weightedSqrtLasso_l1_recovery`,
  `weightedSqrtLasso_l2_recovery`.
- `sampling_discretization_necessity`,
  `weightedCSCore_nonvacuity_fin2`.

## Source correspondence

Corresponds to `arXiv:2404.03761v1`:
- `\label{rem:lifting}`: `hilbert_lift_lower_of_support`,
  `hilbert_lift_upper_of_support`, `hilbert_lift_iff_scalar`.
- `\label{basis-practical-soln}`, `\label{min-equiv}`: `Matrix.gramMatrix`,
  `expandInBasis`, `hilbertL2Norm_sq_matActHilbert_sub_expandInBasis`,
  `hilbertWeightedL1Norm_expandInBasis_of_orthonormal`.
- `\label{fdef1}`: `weightedSqrtLassoObj`, `IsGammaMinimizer`,
  `weightedSqrtLasso_l1_recovery`, `weightedSqrtLasso_l2_recovery`.
- `\label{acc-rec-map}`: `sampling_discretization_necessity`.
- Section 8.3, Step (iv): `hilbertL2Norm_matActHilbert_sub_le_l2`,
  `hasHilbertWeightedRNSP_of_perturb`.

## Formalization notes

In `arXiv:2404.03761v1`, Section 6.2 (Remark on necessity of sampling discretizations, after
`\label{acc-rec-map}`), the displayed lower bound on the $\varepsilon$-Lipschitz constant is
printed as $L_\varepsilon \ge (1 - \delta)\sqrt{\alpha}$ instead of
$L_\varepsilon \ge (1 - \delta)/\sqrt{\alpha}$. The corrected bound $(1 - \delta)/\sqrt{\alpha}$
is proved here (`sampling_discretization_necessity`), while the explicit counterexample on
`C(UnitCubeInf, ℝ)` with `δ > 0` lives in `OrthogonalPoly.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2404_03761

/-! ### 1. Hilbert-valued matrix action, norms, lifting, and Gram equivalence -/

section MatrixActionBasic

variable {ι J V : Type*} [Fintype J] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Action of a real scalar matrix `A : Matrix ι J ℝ` on a `V`-valued vector `z : J → V`,
defined componentwise by $(A z)_i = \sum_{j \in J} A_{ij} z_j$. -/
def matActHilbert (A : Matrix ι J ℝ) (z : J → V) (i : ι) : V := ∑ j, A i j • z j

@[simp] lemma matActHilbert_zero (A : Matrix ι J ℝ) : matActHilbert A (0 : J → V) = 0 := by
  ext i; simp [matActHilbert]

lemma matActHilbert_add (A : Matrix ι J ℝ) (z₁ z₂ : J → V) :
    matActHilbert A (z₁ + z₂) = matActHilbert A z₁ + matActHilbert A z₂ := by
  ext i; simp [matActHilbert, smul_add, Finset.sum_add_distrib]

lemma matActHilbert_sub (A : Matrix ι J ℝ) (z₁ z₂ : J → V) :
    matActHilbert A (z₁ - z₂) = matActHilbert A z₁ - matActHilbert A z₂ := by
  ext i; simp [matActHilbert, smul_sub, Finset.sum_sub_distrib]

lemma matActHilbert_neg (A : Matrix ι J ℝ) (z : J → V) :
    matActHilbert A (-z) = -matActHilbert A z := by
  ext i; simp [matActHilbert, Finset.sum_neg_distrib]

lemma matActHilbert_smul (A : Matrix ι J ℝ) (c : ℝ) (z : J → V) :
    matActHilbert A (c • z) = c • matActHilbert A z := by
  ext i; simp only [matActHilbert, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ smul_comm (A i j) c (z j)

lemma matActHilbert_sub_matrix (A B : Matrix ι J ℝ) (z : J → V) :
    matActHilbert (A - B) z = matActHilbert A z - matActHilbert B z := by
  ext i; simp [matActHilbert, sub_smul, Finset.sum_sub_distrib]

lemma matActHilbert_add_matrix (A B : Matrix ι J ℝ) (z : J → V) :
    matActHilbert (A + B) z = matActHilbert A z + matActHilbert B z := by
  ext i; simp [matActHilbert, add_smul, Finset.sum_add_distrib]

lemma matActHilbert_finset_sum {α : Type*} (s : Finset α) (A : Matrix ι J ℝ) (f : α → J → V) :
    matActHilbert A (∑ a ∈ s, f a) = ∑ a ∈ s, matActHilbert A (f a) := by
  ext i; simp only [matActHilbert, Finset.sum_apply, Finset.smul_sum]; exact Finset.sum_comm

@[simp] lemma matActHilbert_one [DecidableEq J] (z : J → V) :
    matActHilbert (1 : Matrix J J ℝ) z = z := by ext i; simp [matActHilbert, Matrix.one_apply]

lemma matActHilbert_single [DecidableEq J] (A : Matrix ι J ℝ) (j : J) (v : V) (i : ι) :
    matActHilbert A (Pi.single j v) i = A i j • v := by simp [matActHilbert, Pi.single_apply]

end MatrixActionBasic

section HilbertNorms

variable {J V : Type*} [Fintype J] [NormedAddCommGroup V]

/-- Hilbert $\ell^2$-norm $\|z\|_{2;V} = \sqrt{\sum_{j \in J} \|z_j\|_V^2}$ of `z : J → V`. -/
noncomputable def hilbertL2Norm (z : J → V) : ℝ := Real.sqrt (∑ j, ‖z j‖ ^ 2)

lemma hilbertL2Norm_nonneg (z : J → V) : 0 ≤ hilbertL2Norm z := Real.sqrt_nonneg _

lemma sq_hilbertL2Norm (z : J → V) : (hilbertL2Norm z) ^ 2 = ∑ j, ‖z j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp] lemma hilbertL2Norm_zero : hilbertL2Norm (0 : J → V) = 0 := by simp [hilbertL2Norm]

@[simp] lemma hilbertL2Norm_neg (z : J → V) : hilbertL2Norm (-z) = hilbertL2Norm z := by
  simp [hilbertL2Norm]

lemma hilbertL2Norm_sub_comm (z₁ z₂ : J → V) :
    hilbertL2Norm (z₁ - z₂) = hilbertL2Norm (z₂ - z₁) := by
  rw [← hilbertL2Norm_neg (z₁ - z₂), neg_sub]

@[simp] lemma hilbertL2Norm_smul [NormedSpace ℝ V] (c : ℝ) (z : J → V) :
    hilbertL2Norm (c • z) = |c| * hilbertL2Norm z := by
  rw [hilbertL2Norm, hilbertL2Norm]
  have h : (∑ j : J, ‖(c • z) j‖ ^ 2) = c ^ 2 * ∑ j : J, ‖z j‖ ^ 2 := by
    simp_rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma hilbertL2Norm_add_le (z₁ z₂ : J → V) :
    hilbertL2Norm (z₁ + z₂) ≤ hilbertL2Norm z₁ + hilbertL2Norm z₂ := by
  refine (sq_le_sq₀ (hilbertL2Norm_nonneg _)
    (add_nonneg (hilbertL2Norm_nonneg _) (hilbertL2Norm_nonneg _))).mp ?_
  rw [sq_hilbertL2Norm, add_sq, sq_hilbertL2Norm, sq_hilbertL2Norm]
  have hcs : ∑ j : J, ‖z₁ j‖ * ‖z₂ j‖ ≤ hilbertL2Norm z₁ * hilbertL2Norm z₂ := by
    have hnn : 0 ≤ ∑ j : J, ‖z₁ j‖ * ‖z₂ j‖ :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    refine (sq_le_sq₀ hnn (mul_nonneg (hilbertL2Norm_nonneg _) (hilbertL2Norm_nonneg _))).mp ?_
    rw [mul_pow, sq_hilbertL2Norm, sq_hilbertL2Norm]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖z₁ j‖) (fun j ↦ ‖z₂ j‖)
  calc
    ∑ j : J, ‖(z₁ + z₂) j‖ ^ 2
        ≤ ∑ j : J, (‖z₁ j‖ + ‖z₂ j‖) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (z₁ j) (z₂ j)) 2
    _ = (∑ j : J, ‖z₁ j‖ ^ 2) + 2 * (∑ j : J, ‖z₁ j‖ * ‖z₂ j‖) + ∑ j : J, ‖z₂ j‖ ^ 2 := by
          have hexp : ∀ j : J, (‖z₁ j‖ + ‖z₂ j‖) ^ 2 =
              ‖z₁ j‖ ^ 2 + 2 * (‖z₁ j‖ * ‖z₂ j‖) + ‖z₂ j‖ ^ 2 := fun _ ↦ by ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (∑ j : J, ‖z₁ j‖ ^ 2) + 2 * hilbertL2Norm z₁ * hilbertL2Norm z₂ +
          ∑ j : J, ‖z₂ j‖ ^ 2 := by linarith

lemma hilbertL2Norm_sub_le (z₁ z₂ : J → V) :
    hilbertL2Norm (z₁ - z₂) ≤ hilbertL2Norm z₁ + hilbertL2Norm z₂ := by
  rw [sub_eq_add_neg]; exact (hilbertL2Norm_add_le z₁ (-z₂)).trans_eq (by rw [hilbertL2Norm_neg])

lemma hilbertL2Norm_finset_sum_le {α : Type*} (s : Finset α) (f : α → J → V) :
    hilbertL2Norm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, hilbertL2Norm (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hilbertL2Norm_add_le _ _).trans (add_le_add_right ih _)

lemma hilbertL2Norm_eq_zero_iff {z : J → V} : hilbertL2Norm z = 0 ↔ z = 0 := by
  rw [hilbertL2Norm, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact ⟨fun h ↦ funext fun j ↦ by simpa using h j (Finset.mem_univ j), fun h j _ ↦ by simp [h]⟩

lemma hilbertL2Norm_single [DecidableEq J] (j : J) (v : V) :
    hilbertL2Norm (Pi.single j v) = ‖v‖ := by
  rw [hilbertL2Norm]
  have h : ∑ k : J, ‖(Pi.single j v : J → V) k‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [h, Real.sqrt_sq (norm_nonneg v)]

lemma hilbertL2Norm_matActHilbert_single {ι : Type*} [Fintype ι] [DecidableEq J] [NormedSpace ℝ V]
    (A : Matrix ι J ℝ) (j : J) (v : V) :
    hilbertL2Norm (matActHilbert A (Pi.single j v)) =
      Real.sqrt (∑ i : ι, (A i j) ^ 2) * ‖v‖ := by
  rw [hilbertL2Norm]
  have h : (∑ i : ι, ‖matActHilbert A (Pi.single j v) i‖ ^ 2) =
      (∑ i : ι, (A i j) ^ 2) * ‖v‖ ^ 2 := by
    simp_rw [matActHilbert_single, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.sum_mul]
  rw [h, Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sqrt_sq (norm_nonneg v)]

/-- Weighted $\ell^1$-norm $\|z\|_{1,w;V} = \sum_{j \in J} w_j \|z_j\|_V$ of `z : J → V`. -/
noncomputable def hilbertWeightedL1Norm (w : J → ℝ) (z : J → V) : ℝ := ∑ j, w j * ‖z j‖

lemma hilbertWeightedL1Norm_nonneg {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (z : J → V) :
    0 ≤ hilbertWeightedL1Norm w z :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (norm_nonneg _)

@[simp] lemma hilbertWeightedL1Norm_zero (w : J → ℝ) :
    hilbertWeightedL1Norm w (0 : J → V) = 0 := by simp [hilbertWeightedL1Norm]

@[simp] lemma hilbertWeightedL1Norm_neg (w : J → ℝ) (z : J → V) :
    hilbertWeightedL1Norm w (-z) = hilbertWeightedL1Norm w z := by simp [hilbertWeightedL1Norm]

lemma hilbertWeightedL1Norm_split [DecidableEq J] (w : J → ℝ) (S : Finset J) (z : J → V) :
    hilbertWeightedL1Norm w z = (∑ j ∈ S, w j * ‖z j‖) + ∑ j ∈ Sᶜ, w j * ‖z j‖ := by
  rw [hilbertWeightedL1Norm, ← Finset.sum_union disjoint_compl_right, Finset.union_compl]

end HilbertNorms

private lemma sum_weighted_norm_le_sqrt_mul {J V : Type*} [NormedAddCommGroup V]
    {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (S : Finset J) (z : J → V) :
    ∑ j ∈ S, w j * ‖z j‖ ≤
      Real.sqrt (∑ j ∈ S, (w j) ^ 2) * Real.sqrt (∑ j ∈ S, ‖z j‖ ^ 2) := by
  have hnn : 0 ≤ ∑ j ∈ S, w j * ‖z j‖ :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (norm_nonneg _)
  refine (sq_le_sq₀ hnn (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_mul_sq_le_sq_mul_sq S w (fun j ↦ ‖z j‖)

private lemma real_sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine (Real.sqrt_le_iff).mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

section HilbertLiftingAndGram

variable {ι J V : Type*} [Fintype J] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma exists_scalar_decomposition [Fintype ι] (A : Matrix ι J ℝ) (z : J → V) :
    ∃ (d : ℕ) (c : Fin d → J → ℝ),
      (∀ r j, z j = 0 → c r j = 0) ∧
      (∑ j, ‖z j‖ ^ 2 = ∑ r, ∑ j, (c r j) ^ 2) ∧
      (∑ i, ‖matActHilbert A z i‖ ^ 2 = ∑ r, ∑ i, (A.mulVec (c r) i) ^ 2) := by
  let W : Submodule ℝ V := Submodule.span ℝ (Set.range z)
  have hfin : FiniteDimensional ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range z)
  let b := stdOrthonormalBasis ℝ W
  let zW : J → W := fun j ↦ ⟨z j, Submodule.subset_span (Set.mem_range_self j)⟩
  let c : Fin (Module.finrank ℝ W) → J → ℝ := fun r j ↦ b.repr (zW j) r
  refine ⟨Module.finrank ℝ W, c, fun r j hzj ↦ ?_, ?_, ?_⟩
  · have hzW : zW j = 0 := Subtype.ext hzj
    simp [c, hzW]
  · have hnorm : ∀ j : J, ‖z j‖ ^ 2 = ∑ r, (c r j) ^ 2 := fun j ↦ by
      rw [show ‖z j‖ = ‖zW j‖ from rfl, ← b.repr.norm_map (zW j), EuclideanSpace.real_norm_sq_eq]
    simp_rw [hnorm]; exact Finset.sum_comm
  · have hact : ∀ i : ι, ‖matActHilbert A z i‖ ^ 2 = ∑ r, (A.mulVec (c r) i) ^ 2 := fun i ↦ by
      let yW : W := ∑ j : J, A i j • zW j
      have hy : (yW : V) = matActHilbert A z i := by simp [yW, zW, matActHilbert]
      rw [show ‖matActHilbert A z i‖ = ‖yW‖ by rw [← hy]; rfl,
        ← b.repr.norm_map yW, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [yW, map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, c]
    simp_rw [hact]; exact Finset.sum_comm

/-- Hilbert-space lifting of a scalar lower sampling discretization bound on a support `S`. -/
theorem hilbert_lift_lower_of_support [Fintype ι] {A : Matrix ι J ℝ} {S : Finset J} {α : ℝ}
    (hlow : ∀ x : J → ℝ, (∀ j ∉ S, x j = 0) →
      α * (∑ j, (x j) ^ 2) ≤ ∑ i, (A.mulVec x i) ^ 2)
    (z : J → V) (hz : ∀ j ∉ S, z j = 0) :
    α * (∑ j, ‖z j‖ ^ 2) ≤ ∑ i, ‖matActHilbert A z i‖ ^ 2 := by
  obtain ⟨d, c, hsupp, hznorm, hAnorm⟩ := exists_scalar_decomposition A z
  rw [hznorm, hAnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ ↦ hlow (c r) fun j hj ↦ hsupp r j (hz j hj)

/-- Hilbert-space lifting of a scalar upper sampling discretization bound on a support `S`. -/
theorem hilbert_lift_upper_of_support [Fintype ι] {A : Matrix ι J ℝ} {S : Finset J} {β : ℝ}
    (hupp : ∀ x : J → ℝ, (∀ j ∉ S, x j = 0) →
      ∑ i, (A.mulVec x i) ^ 2 ≤ β * (∑ j, (x j) ^ 2))
    (z : J → V) (hz : ∀ j ∉ S, z j = 0) :
    ∑ i, ‖matActHilbert A z i‖ ^ 2 ≤ β * (∑ j, ‖z j‖ ^ 2) := by
  obtain ⟨d, c, hsupp, hznorm, hAnorm⟩ := exists_scalar_decomposition A z
  rw [hznorm, hAnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ ↦ hupp (c r) fun j hj ↦ hsupp r j (hz j hj)

/-- Equivalence between scalar and Hilbert-valued two-sided sampling discretizations on a support
`S` (for any nontrivial real inner product space `V`). -/
theorem hilbert_lift_iff_scalar [Fintype ι] [Nontrivial V]
    (A : Matrix ι J ℝ) (S : Finset J) (α β : ℝ) :
    (∀ z : J → V, (∀ j ∉ S, z j = 0) →
      α * (∑ j, ‖z j‖ ^ 2) ≤ ∑ i, ‖matActHilbert A z i‖ ^ 2 ∧
      ∑ i, ‖matActHilbert A z i‖ ^ 2 ≤ β * (∑ j, ‖z j‖ ^ 2)) ↔
    (∀ x : J → ℝ, (∀ j ∉ S, x j = 0) →
      α * (∑ j, (x j) ^ 2) ≤ ∑ i, (A.mulVec x i) ^ 2 ∧
      ∑ i, (A.mulVec x i) ^ 2 ≤ β * (∑ j, (x j) ^ 2)) := by
  constructor
  · intro hV x hx
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    let e : V := (‖v₀‖)⁻¹ • v₀
    have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hv₀).ne']
    let z : J → V := fun j ↦ x j • e
    have hspec := hV z fun j hj ↦ by simp [z, hx j hj]
    have hzn : ∑ j, ‖z j‖ ^ 2 = ∑ j, (x j) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by simp [z, norm_smul, he]
    have hAn : ∑ i, ‖matActHilbert A z i‖ ^ 2 = ∑ i, (A.mulVec x i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : matActHilbert A z i = (A.mulVec x i) • e := by
        simp [matActHilbert, z, Matrix.mulVec, dotProduct, smul_smul, Finset.sum_smul]
      rw [hi, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
    rwa [hzn, hAn] at hspec
  · intro hR z hz
    exact ⟨hilbert_lift_lower_of_support (fun x hx ↦ (hR x hx).1) z hz,
      hilbert_lift_upper_of_support (fun x hx ↦ (hR x hx).2) z hz⟩

/-- Expansion of a coefficient matrix `Z : Matrix J (Fin K) ℝ` in a basis family `φ : Fin K → V`,
producing the `V`-valued vector $z_j = \sum_{k=1}^K Z_{jk} \varphi_k$. -/
def expandInBasis {K : ℕ} (φ : Fin K → V) (Z : Matrix J (Fin K) ℝ) (j : J) : V :=
  ∑ k, Z j k • φ k

omit [Fintype J] in
/-- Squared norm of a basis expansion in terms of the canonical Gram matrix `Matrix.gramMatrix`. -/
theorem norm_sq_expandInBasis {K : ℕ} (φ : Fin K → V) (Z : Matrix J (Fin K) ℝ) (j : J) :
    ‖expandInBasis φ Z j‖ ^ 2 =
      ∑ a, ∑ b, Z j a * Matrix.gramMatrix (𝕜 := ℝ) φ a b * Z j b := by
  rw [← real_inner_self_eq_norm_sq, expandInBasis, sum_inner]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [inner_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [real_inner_smul_left, real_inner_smul_right, Matrix.gramMatrix_apply]; ring

lemma matActHilbert_expandInBasis {K : ℕ} (A : Matrix ι J ℝ) (φ : Fin K → V)
    (Z : Matrix J (Fin K) ℝ) :
    matActHilbert A (expandInBasis φ Z) = expandInBasis φ (A * Z) := by
  ext i
  simp only [matActHilbert, expandInBasis, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul,
    smul_smul]
  exact Finset.sum_comm

/-- Gram-weighted Frobenius identity for the data-fidelity term
$\|A z - f\|_{2;V}^2 = \sum_{i,a,b} (AZ - F)_{ia} G_{ab} (AZ - F)_{ib}$. -/
theorem hilbertL2Norm_sq_matActHilbert_sub_expandInBasis [Fintype ι] {K : ℕ}
    (A : Matrix ι J ℝ) (φ : Fin K → V) (Z : Matrix J (Fin K) ℝ) (F : Matrix ι (Fin K) ℝ) :
    (hilbertL2Norm (matActHilbert A (expandInBasis φ Z) - expandInBasis φ F)) ^ 2 =
      ∑ i, ∑ a, ∑ b, (A * Z - F) i a * Matrix.gramMatrix (𝕜 := ℝ) φ a b * (A * Z - F) i b := by
  rw [sq_hilbertL2Norm, matActHilbert_expandInBasis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (expandInBasis φ (A * Z) - expandInBasis φ F) i = expandInBasis φ (A * Z - F) i by
    simp [expandInBasis, sub_smul, Finset.sum_sub_distrib], norm_sq_expandInBasis]

/-- The Gram matrix of an orthonormal family is the identity matrix. -/
theorem gramMatrix_eq_one_of_orthonormal {K : ℕ} {φ : Fin K → V} (hφ : Orthonormal ℝ φ) :
    Matrix.gramMatrix (𝕜 := ℝ) φ = 1 := by
  ext a b
  rw [Matrix.gramMatrix_apply, Matrix.one_apply, orthonormal_iff_ite.mp hφ]

/-- For an orthonormal basis `φ`, the Hilbert $\ell^2$ residual norm squared equals the squared
Frobenius norm of `A * Z - F`. -/
theorem hilbertL2Norm_sq_matActHilbert_sub_of_orthonormal [Fintype ι] {K : ℕ}
    (A : Matrix ι J ℝ) {φ : Fin K → V} (hφ : Orthonormal ℝ φ)
    (Z : Matrix J (Fin K) ℝ) (F : Matrix ι (Fin K) ℝ) :
    (hilbertL2Norm (matActHilbert A (expandInBasis φ Z) - expandInBasis φ F)) ^ 2 =
      ∑ i, ∑ k, ((A * Z - F) i k) ^ 2 := by
  rw [hilbertL2Norm_sq_matActHilbert_sub_expandInBasis, gramMatrix_eq_one_of_orthonormal hφ]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · simp [sq]
  · intro b _ hba; simp [hba.symm]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- For an orthonormal basis `φ`, the Hilbert weighted $\ell^1$ norm of `expandInBasis φ Z`
equals the mixed $\ell^{2,1}_w$ matrix norm $\sum_j w_j \sqrt{\sum_k Z_{jk}^2}$. -/
theorem hilbertWeightedL1Norm_expandInBasis_of_orthonormal {K : ℕ}
    (w : J → ℝ) {φ : Fin K → V} (hφ : Orthonormal ℝ φ) (Z : Matrix J (Fin K) ℝ) :
    hilbertWeightedL1Norm w (expandInBasis φ Z) =
      ∑ j, w j * Real.sqrt (∑ k, (Z j k) ^ 2) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_expandInBasis, gramMatrix_eq_one_of_orthonormal hφ]
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · simp [sq]
  · intro b _ hba; simp [hba.symm]
  · intro ha; exact absurd (Finset.mem_univ a) ha

end HilbertLiftingAndGram

/-! ### 2. Weighted RIP and Hilbert-valued weighted rNSP -/

section WeightedRIPAndRNSP

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- Hilbert-space lifting of `Matrix.IsWeightedRestrictedIsometry` to any real inner product
space `V`. -/
theorem isWeightedRestrictedIsometry_hilbert_bounds {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {w : J → ℝ} {k δ : ℝ} {A : Matrix ι J ℝ}
    (hRIP : A.IsWeightedRestrictedIsometry w k δ) {S : Finset J}
    (hS : Matrix.weightedSupportCard w S ≤ k) (z : J → V) (hz : ∀ j ∉ S, z j = 0) :
    (1 - δ) * (∑ j, ‖z j‖ ^ 2) ≤ (∑ i, ‖matActHilbert A z i‖ ^ 2) ∧
    (∑ i, ‖matActHilbert A z i‖ ^ 2) ≤ (1 + δ) * (∑ j, ‖z j‖ ^ 2) :=
  ⟨hilbert_lift_lower_of_support
      (fun x hx ↦ by
        simpa only [PaperLib.Matrix.vecL2NormSq_def] using hRIP.lower_bound hS hx) z hz,
    hilbert_lift_upper_of_support
      (fun x hx ↦ by
        simpa only [PaperLib.Matrix.vecL2NormSq_def] using hRIP.upper_bound hS hx) z hz⟩

private lemma isWeightedRestrictedIsometry_hilbertL2Norm_lower {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {w : J → ℝ} {k δ : ℝ} {A : Matrix ι J ℝ}
    (hRIP : A.IsWeightedRestrictedIsometry w k δ) (hδ : δ ≤ 1) {S : Finset J}
    (hS : Matrix.weightedSupportCard w S ≤ k) (z : J → V) (hz : ∀ j ∉ S, z j = 0) :
    Real.sqrt (1 - δ) * hilbertL2Norm z ≤ hilbertL2Norm (matActHilbert A z) := by
  rw [hilbertL2Norm, hilbertL2Norm, ← Real.sqrt_mul (by linarith)]
  exact Real.sqrt_le_sqrt (isWeightedRestrictedIsometry_hilbert_bounds hRIP hS z hz).1

private lemma isWeightedRestrictedIsometry_hilbertL2Norm_upper {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {w : J → ℝ} {k δ : ℝ} {A : Matrix ι J ℝ}
    (hRIP : A.IsWeightedRestrictedIsometry w k δ) {S : Finset J}
    (hS : Matrix.weightedSupportCard w S ≤ k) (z : J → V) (hz : ∀ j ∉ S, z j = 0) :
    hilbertL2Norm (matActHilbert A z) ≤ Real.sqrt (1 + δ) * hilbertL2Norm z := by
  have hδ : 0 ≤ δ := hRIP.delta_nonneg
  rw [hilbertL2Norm, hilbertL2Norm, ← Real.sqrt_mul (by linarith)]
  exact Real.sqrt_le_sqrt (isWeightedRestrictedIsometry_hilbert_bounds hRIP hS z hz).2

/-- Hilbert-valued weighted robust Null Space Property (w-rNSP) of order `k` with parameters
`(ρ, τ)`: for every subset `S` with $|S|_w \le k$ and every `v : J → V`,
$\|v_S\|_{2;V} \le (\rho / \sqrt{k}) \|v_{S^c}\|_{1,w;V} + \tau \|A v\|_{2;V}$. -/
def HasHilbertWeightedRNSP [DecidableEq J] (w : J → ℝ) (k ρ τ : ℝ) (A : Matrix ι J ℝ)
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : Prop :=
  ∀ S : Finset J, Matrix.weightedSupportCard w S ≤ k → ∀ v : J → V,
    Real.sqrt (∑ j ∈ S, ‖v j‖ ^ 2) ≤
      (ρ / Real.sqrt k) * (∑ j ∈ Sᶜ, w j * ‖v j‖) + τ * hilbertL2Norm (matActHilbert A v)

private def restrictVec {V : Type*} [Zero V] [DecidableEq J] (S : Finset J) (v : J → V) (j : J) :
    V := if j ∈ S then v j else 0

omit [Fintype J] in
private lemma restrictVec_eq_zero_of_notMem {V : Type*} [Zero V] [DecidableEq J]
    (S : Finset J) (v : J → V) {j : J} (hj : j ∉ S) : restrictVec S v j = 0 := by
  simp [restrictVec, hj]

private lemma hilbertL2Norm_restrictVec {V : Type*} [NormedAddCommGroup V] [DecidableEq J]
    (S : Finset J) (v : J → V) :
    hilbertL2Norm (restrictVec S v) = Real.sqrt (∑ j ∈ S, ‖v j‖ ^ 2) := by
  rw [hilbertL2Norm]; congr 1
  have hpoint : ∀ j : J, ‖restrictVec S v j‖ ^ 2 = if j ∈ S then ‖v j‖ ^ 2 else 0 := fun j ↦ by
    by_cases hj : j ∈ S <;> simp [restrictVec, hj]
  simp_rw [hpoint, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl

omit [Fintype J] in
private lemma exists_greedy_block_aux [DecidableEq J] (w d : J → ℝ) {M : ℝ} (hM : 0 < M)
    (B : Finset J) (hwB : ∀ j ∈ B, (w j) ^ 2 ≤ M) :
    ∀ (m : ℕ) (T : Finset J), T ⊆ B → (B \ T).card ≤ m → Matrix.weightedSupportCard w T ≤ 2 * M →
      (T.Nonempty ∨ B.Nonempty) → (∀ i ∈ T, ∀ j ∈ B \ T, d j ≤ d i) →
      ∃ T' : Finset J, T' ⊆ B ∧ T'.Nonempty ∧ Matrix.weightedSupportCard w T' ≤ 2 * M ∧
        (T' = B ∨ M ≤ Matrix.weightedSupportCard w T') ∧ (∀ i ∈ T', ∀ j ∈ B \ T', d j ≤ d i) := by
  intro m; induction m with
  | zero =>
    intro T hTB hcard hwt hne hord
    have hEq : T = B := Finset.Subset.antisymm hTB
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)))
    exact ⟨T, hTB, hne.elim id (fun hB ↦ hEq ▸ hB), hwt, Or.inl hEq, hord⟩
  | succ m ih =>
    intro T hTB hcard hwt hne hord
    by_cases hEq : T = B
    · exact ⟨T, hTB, hne.elim id (fun hB ↦ hEq ▸ hB), hwt, Or.inl hEq, hord⟩
    · by_cases hge : M ≤ Matrix.weightedSupportCard w T
      · refine ⟨T, hTB, ?_, hwt, Or.inr hge, hord⟩
        by_contra hEmp
        rw [Finset.not_nonempty_iff_eq_empty] at hEmp
        rw [hEmp, Matrix.weightedSupportCard_empty] at hge; linarith
      · have hsdiffNe : (B \ T).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hEmp ↦
          hEq (Finset.Subset.antisymm hTB (Finset.sdiff_eq_empty_iff_subset.mp hEmp))
        obtain ⟨x, hxMem, hxMax⟩ := Finset.exists_max_image (B \ T) d hsdiffNe
        have hxB : x ∈ B := (Finset.mem_sdiff.mp hxMem).1
        have hxNotT : x ∉ T := (Finset.mem_sdiff.mp hxMem).2
        let T₁ := insert x T
        have hsdiffEq : B \ T₁ = (B \ T).erase x := by
          ext y; simp [T₁, Finset.mem_sdiff, Finset.mem_erase]; tauto
        have hcard₁ : (B \ T₁).card ≤ m := by
          rw [hsdiffEq, Finset.card_erase_of_mem hxMem]; omega
        have hwt₁ : Matrix.weightedSupportCard w T₁ ≤ 2 * M := by
          rw [Matrix.weightedSupportCard_def, Finset.sum_insert hxNotT]
          linarith [hwB x hxB, lt_of_not_ge hge, (Matrix.weightedSupportCard_def w T).symm]
        have hord₁ : ∀ i ∈ T₁, ∀ j ∈ B \ T₁, d j ≤ d i := fun i hi j hj ↦ by
          have hjSdiff : j ∈ B \ T := Finset.mem_of_mem_erase (hsdiffEq ▸ hj)
          exact (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ hxMax j hjSdiff)
            (fun hiT ↦ hord i hiT j hjSdiff)
        exact ih T₁ (Finset.insert_subset_iff.mpr ⟨hxB, hTB⟩) hcard₁ hwt₁
          (Or.inl (Finset.insert_nonempty x T)) hord₁

omit [Fintype J] in
private lemma exists_greedy_partition {J : Type*} (w d : J → ℝ) {M : ℝ} (hM : 0 < M)
    (B : Finset J) (hwB : ∀ j ∈ B, (w j) ^ 2 ≤ M) :
    ∃ L : List (Finset J),
      (∀ t : Fin L.length, Matrix.weightedSupportCard w L[t] ≤ 2 * M) ∧
      (∀ (t : ℕ) (ht : t + 1 < L.length), M ≤ Matrix.weightedSupportCard w L[t]) ∧
      (∀ (t : ℕ) (ht : t + 1 < L.length), ∀ i ∈ L[t], ∀ j ∈ L[t + 1], d j ≤ d i) ∧
      (∀ (t₁ t₂ : Fin L.length), t₁ ≠ t₂ → Disjoint L[t₁] L[t₂]) ∧
      (∀ j : J, j ∈ B ↔ ∃ t : Fin L.length, j ∈ L[t]) := by
  classical
  induction hcard : B.card using Nat.strong_induction_on generalizing B with
  | ind n ih =>
    by_cases hB : B = ∅
    · refine ⟨[], fun t ↦ Fin.elim0 t, fun t ht ↦ by simp at ht, fun t ht ↦ by simp at ht,
        fun t₁ ↦ Fin.elim0 t₁, fun j ↦ by simp [hB]⟩
    · have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB
      obtain ⟨T, hTB, hTne, hTwt, hTcase, hTord⟩ :=
        exists_greedy_block_aux w d hM B hwB B.card ∅ (Finset.empty_subset B)
          (by simp) (by simp; linarith) (Or.inr hBne) (fun _ hi ↦ by simp at hi)
      rcases hTcase with rfl | hTge
      · refine ⟨[T], fun t ↦ ?_, fun t ht ↦ by simp at ht, fun t ht ↦ by simp at ht,
          fun t₁ t₂ hne ↦ ?_, fun j ↦ ?_⟩
        · have ht0 : t = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp t.2)
          simpa [ht0] using hTwt
        · exact absurd (Fin.ext ((Nat.lt_one_iff.mp t₁.2).trans (Nat.lt_one_iff.mp t₂.2).symm)) hne
        · refine ⟨fun hj ↦ ⟨⟨0, by simp⟩, hj⟩, fun ⟨t, ht⟩ ↦ ?_⟩
          have ht0 : t = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp t.2)
          simpa [ht0] using ht
      · have hlt : (B \ T).card < n := by
          rw [← hcard, Finset.card_sdiff, Finset.inter_eq_left.mpr hTB]
          exact Nat.sub_lt (Finset.card_pos.mpr hBne) (Finset.card_pos.mpr hTne)
        have hwRem : ∀ j ∈ B \ T, (w j) ^ 2 ≤ M := fun j hj ↦ hwB j (Finset.mem_sdiff.mp hj).1
        obtain ⟨L', hL'wt, hL'ge, hL'ord, hL'disj, hL'cov⟩ := ih (B \ T).card hlt (B \ T) hwRem rfl
        refine ⟨T :: L', ?_, ?_, ?_, ?_, ?_⟩
        · intro t; cases t using Fin.cases with
          | zero => simpa using hTwt
          | succ t' => simpa using hL'wt t'
        · intro t ht; cases t with
          | zero => simpa using hTge
          | succ t' => exact hL'ge t' (by simp at ht; omega)
        · intro t ht i hi j hj; cases t with
          | zero => exact hTord i hi j ((hL'cov j).mpr ⟨⟨0, by simp at ht; omega⟩, hj⟩)
          | succ t' => exact hL'ord t' (by simp at ht; omega) i hi j hj
        · intro t₁ t₂ hne; cases t₁ using Fin.cases with
          | zero =>
            cases t₂ using Fin.cases with
            | zero => exact absurd rfl hne
            | succ t₂' =>
              rw [Finset.disjoint_left]
              exact fun x hxT hx2 ↦ (Finset.mem_sdiff.mp ((hL'cov x).mpr ⟨t₂', hx2⟩)).2 hxT
          | succ t₁' =>
            cases t₂ using Fin.cases with
            | zero =>
              rw [Finset.disjoint_left]
              exact fun x hx1 hxT ↦ (Finset.mem_sdiff.mp ((hL'cov x).mpr ⟨t₁', hx1⟩)).2 hxT
            | succ t₂' => exact hL'disj t₁' t₂' (fun h ↦ hne (congrArg Fin.succ h))
        · intro j; refine ⟨fun hjB ↦ ?_, ?_⟩
          · by_cases hjT : j ∈ T
            · exact ⟨⟨0, by simp⟩, hjT⟩
            · obtain ⟨t', ht'⟩ := (hL'cov j).mp (Finset.mem_sdiff.mpr ⟨hjB, hjT⟩)
              exact ⟨t'.succ, ht'⟩
          · rintro ⟨t, ht⟩; cases t using Fin.cases with
            | zero => exact hTB ht
            | succ t' => exact (Finset.mem_sdiff.mp ((hL'cov j).mpr ⟨t', ht⟩)).1

private lemma hilbertL2Norm_block_le_prev {V : Type*} [NormedAddCommGroup V]
    [DecidableEq J] {w : J → ℝ} (hw : ∀ j, 0 < w j) {M : ℝ} (hM : 0 < M)
    {Tprev T : Finset J} (hprev : M ≤ Matrix.weightedSupportCard w Tprev)
    (hT : Matrix.weightedSupportCard w T ≤ 2 * M)
    (v : J → V) (hord : ∀ i ∈ Tprev, ∀ j ∈ T, ‖v j‖ / w j ≤ ‖v i‖ / w i) :
    hilbertL2Norm (restrictVec T v) ≤
      (Real.sqrt (2 * M) / M) * ∑ i ∈ Tprev, w i * ‖v i‖ := by
  have hL1nn : 0 ≤ ∑ i ∈ Tprev, w i * ‖v i‖ :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).le (norm_nonneg _)
  have hpoint : ∀ j ∈ T, ‖v j‖ ≤ (w j / M) * ∑ i ∈ Tprev, w i * ‖v i‖ := fun j hj ↦ by
    have hsum : (‖v j‖ / w j) * Matrix.weightedSupportCard w Tprev ≤ ∑ i ∈ Tprev, w i * ‖v i‖ := by
      rw [Matrix.weightedSupportCard_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hwi : 0 < w i := hw i
      have hmul := mul_le_mul_of_nonneg_right (hord i hi j hj) (sq_nonneg (w i))
      have hsimp : ‖v i‖ / w i * (w i) ^ 2 = w i * ‖v i‖ := by field_simp [hwi.ne']
      linarith
    have h1 : (‖v j‖ / w j) * M ≤ ∑ i ∈ Tprev, w i * ‖v i‖ :=
      (mul_le_mul_of_nonneg_left hprev (div_nonneg (norm_nonneg _) (hw j).le)).trans hsum
    have hwj : 0 < w j := hw j
    rw [div_mul_eq_mul_div, le_div_iff₀ hM]
    calc
      ‖v j‖ * M = (‖v j‖ / w j * M) * w j := by field_simp [hwj.ne']
      _ ≤ (∑ i ∈ Tprev, w i * ‖v i‖) * w j := mul_le_mul_of_nonneg_right h1 hwj.le
      _ = w j * ∑ i ∈ Tprev, w i * ‖v i‖ := mul_comm _ _
  rw [hilbertL2Norm_restrictVec]
  have hsq : ∑ j ∈ T, ‖v j‖ ^ 2 ≤
      ((Real.sqrt (2 * M) / M) * ∑ i ∈ Tprev, w i * ‖v i‖) ^ 2 := by
    calc
      ∑ j ∈ T, ‖v j‖ ^ 2
          ≤ ∑ j ∈ T, ((w j / M) * ∑ i ∈ Tprev, w i * ‖v i‖) ^ 2 :=
            Finset.sum_le_sum fun j hj ↦ pow_le_pow_left₀ (norm_nonneg _) (hpoint j hj) 2
      _ = Matrix.weightedSupportCard w T * ((∑ i ∈ Tprev, w i * ‖v i‖) / M) ^ 2 := by
            rw [Matrix.weightedSupportCard_def, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ (2 * M) * ((∑ i ∈ Tprev, w i * ‖v i‖) / M) ^ 2 :=
            mul_le_mul_of_nonneg_right hT (sq_nonneg _)
      _ = ((Real.sqrt (2 * M) / M) * ∑ i ∈ Tprev, w i * ‖v i‖) ^ 2 := by
            rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by linarith)]; ring
  exact (Real.sqrt_le_iff).mpr
    ⟨mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hM.le) hL1nn, hsq⟩

private lemma rnsp_const_small {k δ : ℝ} (hk : 0 < k) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 5) :
    Real.sqrt (1 + δ) * (Real.sqrt (72 * k) / (36 * k)) / Real.sqrt (1 - δ) ≤
      (1 / 2) / Real.sqrt k := by
  have h1mδ : 0 < 1 - δ := by linarith
  have hsqrt1mδ : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.mpr h1mδ
  have hsqrtk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have h72 : Real.sqrt (72 * k) / (36 * k) = Real.sqrt 2 / (6 * Real.sqrt k) := by
    have h1 : Real.sqrt (72 * k) = 6 * Real.sqrt 2 * Real.sqrt k := by
      rw [show 72 * k = 6 ^ 2 * 2 * k by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [h1, div_eq_div_iff (by positivity) (by positivity)]
    calc
      6 * Real.sqrt 2 * Real.sqrt k * (6 * Real.sqrt k)
          = Real.sqrt 2 * (36 * (Real.sqrt k * Real.sqrt k)) := by ring
      _ = Real.sqrt 2 * (36 * k) := by rw [Real.mul_self_sqrt hk.le]
  rw [h72]
  have hratio : Real.sqrt (1 + δ) * Real.sqrt 2 / (6 * Real.sqrt (1 - δ)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by norm_num),
      mul_pow, mul_pow, Real.sq_sqrt h1mδ.le]; linarith
  exact (div_le_div_of_nonneg_right hratio hsqrtk.le).trans_eq'
    (by field_simp [hsqrtk.ne', hsqrt1mδ.ne'])

private lemma hilbertL2Norm_matActHilbert_restrictVec_le_of_col [DecidableEq J] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {A : Matrix ι J ℝ} {B : Finset J} {w : J → ℝ} {c : ℝ}
    (hcol : ∀ j ∈ B, Real.sqrt (∑ i : ι, (A i j) ^ 2) ≤ c * w j) (v : J → V) :
    hilbertL2Norm (matActHilbert A (restrictVec B v)) ≤ c * ∑ j ∈ B, w j * ‖v j‖ := by
  have hdecomp : restrictVec B v = ∑ j ∈ B, Pi.single j (v j) := by
    ext j; rw [Finset.sum_apply]
    by_cases hj : j ∈ B
    · rw [restrictVec, ite_eq_left_iff.mpr (fun h ↦ absurd hj h), Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj.symm]
      · intro h; exact absurd hj h
    · rw [restrictVec, ite_eq_right_iff.mpr (fun h ↦ absurd h hj), Finset.sum_eq_zero]
      exact fun k hkB ↦ by simp [Pi.single_eq_of_ne (fun h : j = k ↦ hj (h ▸ hkB))]
  rw [hdecomp, matActHilbert_finset_sum]
  calc
    hilbertL2Norm (∑ j ∈ B, matActHilbert A (Pi.single j (v j)))
        ≤ ∑ j ∈ B, hilbertL2Norm (matActHilbert A (Pi.single j (v j))) :=
          hilbertL2Norm_finset_sum_le B _
    _ = ∑ j ∈ B, Real.sqrt (∑ i : ι, (A i j) ^ 2) * ‖v j‖ :=
          Finset.sum_congr rfl fun j _ ↦ hilbertL2Norm_matActHilbert_single A j (v j)
    _ ≤ ∑ j ∈ B, (c * w j) * ‖v j‖ :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hcol j hj) (norm_nonneg _)
    _ = c * ∑ j ∈ B, w j * ‖v j‖ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma restrictVec_head_decomp [DecidableEq J] {V : Type*} [AddCommGroup V]
    {S Bsmall Blarge S₁ : Finset J} {Ltail : List (Finset J)}
    (hBdisj : Disjoint Bsmall Blarge) (hBunion : Bsmall ∪ Blarge = Sᶜ)
    (hLdisj : ∀ (t₁ t₂ : Fin (S₁ :: Ltail).length), t₁ ≠ t₂ →
      Disjoint (S₁ :: Ltail)[t₁] (S₁ :: Ltail)[t₂])
    (hLcov : ∀ j : J, j ∈ Bsmall ↔ ∃ t : Fin (S₁ :: Ltail).length, j ∈ (S₁ :: Ltail)[t])
    (v : J → V) :
    restrictVec (S ∪ S₁) v =
      v - (∑ t : Fin Ltail.length, restrictVec Ltail[t] v) - restrictVec Blarge v := by
  have hS₁B : S₁ ⊆ Bsmall := fun j hj ↦ (hLcov j).mpr ⟨⟨0, by simp⟩, hj⟩
  ext j; simp only [Pi.sub_apply, Finset.sum_apply]
  by_cases hjS : j ∈ S
  · have hjSc : j ∉ Sᶜ := by simp [hjS]
    have hjBl : j ∉ Blarge := fun h ↦ hjSc (hBunion ▸ Finset.mem_union.mpr (Or.inr h))
    have hjTail : ∀ t : Fin Ltail.length, j ∉ Ltail[t] := fun t ht ↦
      hjSc (hBunion ▸ Finset.mem_union.mpr (Or.inl ((hLcov j).mpr ⟨t.succ, by simpa using ht⟩)))
    rw [Finset.sum_eq_zero fun t _ ↦ restrictVec_eq_zero_of_notMem _ _ (hjTail t)]
    simp [restrictVec, hjS, hjBl]
  · have hjSc : j ∈ Sᶜ := Finset.mem_compl.mpr hjS
    by_cases hjB : j ∈ Bsmall
    · have hjBl : j ∉ Blarge := Finset.disjoint_left.mp hBdisj hjB
      obtain ⟨t, ht⟩ := (hLcov j).mp hjB
      cases t using Fin.cases with
      | zero =>
        have hjS₁ : j ∈ S₁ := by simpa using ht
        have hjTail : ∀ r : Fin Ltail.length, j ∉ Ltail[r] := fun r hr ↦
          Finset.disjoint_left.mp (hLdisj ⟨0, by simp⟩ r.succ (by simp [Fin.ext_iff]))
            hjS₁ (by simpa using hr)
        rw [Finset.sum_eq_zero fun r _ ↦ restrictVec_eq_zero_of_notMem _ _ (hjTail r)]
        simp [restrictVec, hjS₁, hjBl]
      | succ r =>
        have hjLr : j ∈ Ltail[r] := by simpa using ht
        have hjNotS₁ : j ∉ S₁ := fun hjS₁ ↦
          Finset.disjoint_left.mp (hLdisj ⟨0, by simp⟩ r.succ (by simp [Fin.ext_iff]))
            hjS₁ (by simpa using hjLr)
        have hsumv : ∑ q : Fin Ltail.length, restrictVec Ltail[q] v j = v j := by
          rw [Finset.sum_eq_single r]
          · exact ite_eq_left_iff.mpr fun h ↦ absurd hjLr h
          · intro q _ hqne
            have hdisj := hLdisj q.succ r.succ (fun h ↦ hqne (Fin.succ_injective _ h))
            exact restrictVec_eq_zero_of_notMem _ _ fun hjq ↦
              Finset.disjoint_left.mp hdisj (by simpa using hjq) (by simpa using hjLr)
          · intro h; exact absurd (Finset.mem_univ r) h
        rw [hsumv]; simp [restrictVec, hjS, hjNotS₁, hjBl]
    · have hjBl : j ∈ Blarge := (Finset.mem_union.mp (hBunion ▸ hjSc)).resolve_left hjB
      have hjNotS₁ : j ∉ S₁ := fun h ↦ hjB (hS₁B h)
      have hjTail : ∀ r : Fin Ltail.length, j ∉ Ltail[r] := fun r hr ↦
        hjB ((hLcov j).mpr ⟨r.succ, by simpa using hr⟩)
      rw [Finset.sum_eq_zero fun r _ ↦ restrictVec_eq_zero_of_notMem _ _ (hjTail r)]
      simp [restrictVec, hjS, hjNotS₁, hjBl]

private lemma sum_tail_blocks_le [DecidableEq J] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {w : J → ℝ} {k δ : ℝ} {A : Matrix ι J ℝ}
    {Bsmall S₁ : Finset J} {Ltail : List (Finset J)} {v : J → V}
    (hk : 0 < k) (hw : ∀ j, 0 < w j)
    (hRIP : A.IsWeightedRestrictedIsometry w (74 * k) δ)
    (hLwt : ∀ t : Fin (S₁ :: Ltail).length,
      Matrix.weightedSupportCard w (S₁ :: Ltail)[t] ≤ 2 * (36 * k))
    (hLge : ∀ (t : ℕ) (ht : t + 1 < (S₁ :: Ltail).length),
      36 * k ≤ Matrix.weightedSupportCard w (S₁ :: Ltail)[t])
    (hLord : ∀ (t : ℕ) (ht : t + 1 < (S₁ :: Ltail).length),
      ∀ i ∈ (S₁ :: Ltail)[t], ∀ j ∈ (S₁ :: Ltail)[t + 1], ‖v j‖ / w j ≤ ‖v i‖ / w i)
    (hLdisj : ∀ (t₁ t₂ : Fin (S₁ :: Ltail).length), t₁ ≠ t₂ →
      Disjoint (S₁ :: Ltail)[t₁] (S₁ :: Ltail)[t₂])
    (hLcov : ∀ j : J, j ∈ Bsmall ↔ ∃ t : Fin (S₁ :: Ltail).length, j ∈ (S₁ :: Ltail)[t]) :
    ∑ t : Fin Ltail.length, hilbertL2Norm (matActHilbert A (restrictVec Ltail[t] v)) ≤
      Real.sqrt (1 + δ) * (Real.sqrt (72 * k) / (36 * k)) * ∑ j ∈ Bsmall, w j * ‖v j‖ := by
  let prevBlk : Fin Ltail.length → Finset J := fun t ↦ (S₁ :: Ltail)[t.castSucc]
  have hterm : ∀ t : Fin Ltail.length,
      hilbertL2Norm (matActHilbert A (restrictVec Ltail[t] v)) ≤
        Real.sqrt (1 + δ) * (Real.sqrt (72 * k) / (36 * k)) * ∑ i ∈ prevBlk t, w i * ‖v i‖ :=
    fun t ↦ by
      have ht1 : t.1 + 1 < (S₁ :: Ltail).length := Nat.succ_lt_succ t.2
      have hTwt : Matrix.weightedSupportCard w Ltail[t] ≤ 72 * k := by
        simpa using (hLwt t.succ).trans_eq (by ring)
      have hTwt' : Matrix.weightedSupportCard w Ltail[t] ≤ 74 * k := by linarith
      have hupp := isWeightedRestrictedIsometry_hilbertL2Norm_upper hRIP
        hTwt' (restrictVec Ltail[t] v) (fun j hj ↦ restrictVec_eq_zero_of_notMem _ _ hj)
      have hprev : 36 * k ≤ Matrix.weightedSupportCard w (prevBlk t) := hLge t.1 ht1
      have hord : ∀ i ∈ prevBlk t, ∀ j ∈ Ltail[t], ‖v j‖ / w j ≤ ‖v i‖ / w i :=
        fun i hi j hj ↦ hLord t.1 ht1 i hi j (by simpa using hj)
      have hblk := hilbertL2Norm_block_le_prev hw (show 0 < 36 * k by linarith)
        hprev (by linarith : Matrix.weightedSupportCard w Ltail[t] ≤ 2 * (36 * k)) v hord
      rw [show 2 * (36 * k) = 72 * k by ring] at hblk
      exact hupp.trans ((mul_le_mul_of_nonneg_left hblk (Real.sqrt_nonneg _)).trans_eq (by ring))
  have hsumBlocks : ∑ t : Fin Ltail.length, ∑ i ∈ prevBlk t, w i * ‖v i‖ ≤
      ∑ j ∈ Bsmall, w j * ‖v j‖ := by
    have hcast : ∑ t : Fin Ltail.length, ∑ i ∈ prevBlk t, w i * ‖v i‖ ≤
        ∑ t : Fin (Ltail.length + 1), ∑ i ∈ (S₁ :: Ltail)[t], w i * ‖v i‖ := by
      rw [Fin.sum_univ_castSucc]
      linarith [show 0 ≤ ∑ i ∈ (S₁ :: Ltail)[Fin.last Ltail.length], w i * ‖v i‖ from
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).le (norm_nonneg _)]
    have hpartEq : ∑ t : Fin (S₁ :: Ltail).length, ∑ i ∈ (S₁ :: Ltail)[t], w i * ‖v i‖ =
        ∑ j ∈ Bsmall, w j * ‖v j‖ := by
      rw [← Finset.sum_biUnion (fun t₁ _ t₂ _ hne ↦ hLdisj t₁ t₂ hne)]
      exact Finset.sum_congr (by ext j; simp [hLcov]) fun _ _ ↦ rfl
    exact hcast.trans_eq hpartEq
  have hmul := mul_le_mul_of_nonneg_left hsumBlocks
    (show 0 ≤ Real.sqrt (1 + δ) * (Real.sqrt (72 * k) / (36 * k)) by positivity)
  exact (Finset.sum_le_sum fun t _ ↦ hterm t).trans ((Finset.mul_sum _ _ _).symm.trans_le hmul)

/-- Weighted RIP of order `74 * k` with `δ ≤ 1/5` plus a column-norm bound on heavy indices
(`w_j^2 > 36 * k`) implies the Hilbert-valued weighted rNSP of order `k` with explicit constants
`ρ = 1/2` and `τ = (1 - δ)⁻¹/²` in any real inner product space `V`. -/
theorem hasHilbertWeightedRNSP_of_hasWeightedRIP [DecidableEq J] {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {w : J → ℝ} {k δ : ℝ} {A : Matrix ι J ℝ}
    (hk : 0 < k) (hw : ∀ j, 0 < w j) (hδ1 : δ ≤ 1 / 5)
    (hRIP : A.IsWeightedRestrictedIsometry w (74 * k) δ)
    (hcol : ∀ j : J, 36 * k < (w j) ^ 2 →
      Real.sqrt (∑ i : ι, (A i j) ^ 2) ≤ (1 / 4) * (w j / Real.sqrt k)) :
    HasHilbertWeightedRNSP w k (1 / 2) (1 / Real.sqrt (1 - δ)) A V := by
  intro S hS v
  have hδ0 : 0 ≤ δ := hRIP.delta_nonneg
  have h1mδ : 0 < 1 - δ := by linarith
  have hsqrt1mδ : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.mpr h1mδ
  have hsqrtk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  let Bsmall : Finset J := Sᶜ.filter fun j ↦ (w j) ^ 2 ≤ 36 * k
  let Blarge : Finset J := Sᶜ.filter fun j ↦ 36 * k < (w j) ^ 2
  have hBdisj : Disjoint Bsmall Blarge := by
    rw [Finset.disjoint_left]
    exact fun _ hj1 hj2 ↦ by linarith [(Finset.mem_filter.mp hj1).2, (Finset.mem_filter.mp hj2).2]
  have hBunion : Bsmall ∪ Blarge = Sᶜ := by
    ext j; simp only [Bsmall, Blarge, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦
      if hle : (w j) ^ 2 ≤ 36 * k then Or.inl ⟨h, hle⟩ else Or.inr ⟨h, lt_of_not_ge hle⟩⟩
  have hBlargeBound := hilbertL2Norm_matActHilbert_restrictVec_le_of_col (A := A) (B := Blarge)
    (c := (1 / 4) / Real.sqrt k)
    (fun j hj ↦ (hcol j (Finset.mem_filter.mp hj).2).trans_eq (by ring)) v
  have hconst_large : (1 / 4) / Real.sqrt (1 - δ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hsqrt1mδ]
    refine (sq_le_sq₀ (by norm_num) (mul_nonneg (by norm_num) hsqrt1mδ.le)).mp ?_
    rw [mul_pow, Real.sq_sqrt h1mδ.le]; linarith
  have hlarge_div : (1 / 4) / Real.sqrt k / Real.sqrt (1 - δ) ≤ (1 / 2) / Real.sqrt k := by
    rw [div_right_comm]; exact div_le_div_of_nonneg_right hconst_large hsqrtk.le
  obtain ⟨L, hLwt, hLge, hLord, hLdisj, hLcov⟩ :=
    exists_greedy_partition w (fun j ↦ ‖v j‖ / w j) (show 0 < 36 * k by linarith) Bsmall
      (fun j hj ↦ (Finset.mem_filter.mp hj).2)
  cases hL : L with
  | nil =>
    have hScEq : Sᶜ = Blarge := by
      rw [← hBunion, show Bsmall = ∅ by ext j; simp [hLcov, hL], Finset.empty_union]
    have hvsplit : restrictVec S v = v - restrictVec Blarge v := by
      ext j; by_cases hj : j ∈ S
      · have hjB : j ∉ Blarge := by rw [← hScEq]; simp [hj]
        simp [restrictVec, hj, hjB]
      · have hjB : j ∈ Blarge := by rw [← hScEq]; simp [hj]
        simp [restrictVec, hj, hjB]
    have hSwt' : Matrix.weightedSupportCard w S ≤ 74 * k := by linarith
    have hlow := isWeightedRestrictedIsometry_hilbertL2Norm_lower hRIP (by linarith) hSwt'
      (restrictVec S v) (fun j hj ↦ restrictVec_eq_zero_of_notMem S v hj)
    rw [hilbertL2Norm_restrictVec] at hlow
    have hAv : hilbertL2Norm (matActHilbert A (restrictVec S v)) ≤
        hilbertL2Norm (matActHilbert A v) +
          hilbertL2Norm (matActHilbert A (restrictVec Blarge v)) := by
      rw [hvsplit, matActHilbert_sub]; exact hilbertL2Norm_sub_le _ _
    have hdiv := (le_div_iff₀' hsqrt1mδ).mpr
      (show Real.sqrt (1 - δ) * Real.sqrt (∑ j ∈ S, ‖v j‖ ^ 2) ≤
        ((1 / 4) / Real.sqrt k) * (∑ j ∈ Sᶜ, w j * ‖v j‖) + hilbertL2Norm (matActHilbert A v) by
        rw [hScEq]; linarith)
    have hsum_nn : 0 ≤ ∑ j ∈ Sᶜ, w j * ‖v j‖ :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j).le (norm_nonneg _)
    calc
      Real.sqrt (∑ j ∈ S, ‖v j‖ ^ 2)
          ≤ ((1 / 4) / Real.sqrt k / Real.sqrt (1 - δ)) * (∑ j ∈ Sᶜ, w j * ‖v j‖) +
              (1 / Real.sqrt (1 - δ)) * hilbertL2Norm (matActHilbert A v) :=
            hdiv.trans_eq (by ring)
      _ ≤ ((1 / 2) / Real.sqrt k) * (∑ j ∈ Sᶜ, w j * ‖v j‖) +
            (1 / Real.sqrt (1 - δ)) * hilbertL2Norm (matActHilbert A v) := by
            linarith [mul_le_mul_of_nonneg_right hlarge_div hsum_nn]
  | cons S₁ Ltail =>
    subst hL
    have hS₁B : S₁ ⊆ Bsmall := fun j hj ↦ (hLcov j).mpr ⟨⟨0, by simp⟩, hj⟩
    have hSdisjS₁ : Disjoint S S₁ := by
      rw [Finset.disjoint_left]
      exact fun j hjS hjS₁ ↦ (Finset.mem_compl.mp (Finset.mem_filter.mp (hS₁B hjS₁)).1) hjS
    have hS₁wt : Matrix.weightedSupportCard w S₁ ≤ 72 * k := by
      simpa using (hLwt ⟨0, by simp⟩).trans_eq (by ring)
    have hSS₁wt : Matrix.weightedSupportCard w (S ∪ S₁) ≤ 74 * k := by
      rw [Matrix.weightedSupportCard_union_of_disjoint w hSdisjS₁]
      linarith
    have hTailBound := sum_tail_blocks_le hk hw hRIP hLwt hLge hLord hLdisj hLcov
    have hlow := isWeightedRestrictedIsometry_hilbertL2Norm_lower hRIP (by linarith) hSS₁wt
      (restrictVec (S ∪ S₁) v) (fun j hj ↦ restrictVec_eq_zero_of_notMem _ _ hj)
    have hS_le_SS₁ : Real.sqrt (∑ j ∈ S, ‖v j‖ ^ 2) ≤ hilbertL2Norm (restrictVec (S ∪ S₁) v) := by
      rw [hilbertL2Norm_restrictVec]
      exact Real.sqrt_le_sqrt
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦ sq_nonneg _)
    have hAv : hilbertL2Norm (matActHilbert A (restrictVec (S ∪ S₁) v)) ≤
        hilbertL2Norm (matActHilbert A v) +
          (∑ t : Fin Ltail.length, hilbertL2Norm (matActHilbert A (restrictVec Ltail[t] v))) +
          hilbertL2Norm (matActHilbert A (restrictVec Blarge v)) := by
      rw [restrictVec_head_decomp hBdisj hBunion hLdisj hLcov v,
        matActHilbert_sub, matActHilbert_sub, matActHilbert_finset_sum]
      linarith [hilbertL2Norm_sub_le (matActHilbert A v -
          ∑ t : Fin Ltail.length, matActHilbert A (restrictVec Ltail[t] v))
          (matActHilbert A (restrictVec Blarge v)),
        hilbertL2Norm_sub_le (matActHilbert A v)
          (∑ t : Fin Ltail.length, matActHilbert A (restrictVec Ltail[t] v)),
        hilbertL2Norm_finset_sum_le Finset.univ
          (fun t : Fin Ltail.length ↦ matActHilbert A (restrictVec Ltail[t] v))]
    have hdiv := (le_div_iff₀' hsqrt1mδ).mpr
      (show Real.sqrt (1 - δ) * Real.sqrt (∑ j ∈ S, ‖v j‖ ^ 2) ≤
        Real.sqrt (1 + δ) * (Real.sqrt (72 * k) / (36 * k)) * (∑ j ∈ Bsmall, w j * ‖v j‖) +
        ((1 / 4) / Real.sqrt k) * (∑ j ∈ Blarge, w j * ‖v j‖) +
        hilbertL2Norm (matActHilbert A v) by
        linarith [mul_le_mul_of_nonneg_left hS_le_SS₁ hsqrt1mδ.le])
    have hBsmall_nn : 0 ≤ ∑ j ∈ Bsmall, w j * ‖v j‖ :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j).le (norm_nonneg _)
    have hBlarge_nn : 0 ≤ ∑ j ∈ Blarge, w j * ‖v j‖ :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j).le (norm_nonneg _)
    have hsumSplit : ∑ j ∈ Sᶜ, w j * ‖v j‖ =
        (∑ j ∈ Bsmall, w j * ‖v j‖) + ∑ j ∈ Blarge, w j * ‖v j‖ := by
      rw [← hBunion, Finset.sum_union hBdisj]
    calc
      Real.sqrt (∑ j ∈ S, ‖v j‖ ^ 2)
          ≤ (Real.sqrt (1 + δ) * (Real.sqrt (72 * k) / (36 * k)) / Real.sqrt (1 - δ)) *
              (∑ j ∈ Bsmall, w j * ‖v j‖) +
            ((1 / 4) / Real.sqrt k / Real.sqrt (1 - δ)) * (∑ j ∈ Blarge, w j * ‖v j‖) +
            (1 / Real.sqrt (1 - δ)) * hilbertL2Norm (matActHilbert A v) :=
            hdiv.trans_eq (by ring)
      _ ≤ ((1 / 2) / Real.sqrt k) * (∑ j ∈ Bsmall, w j * ‖v j‖) +
            ((1 / 2) / Real.sqrt k) * (∑ j ∈ Blarge, w j * ‖v j‖) +
            (1 / Real.sqrt (1 - δ)) * hilbertL2Norm (matActHilbert A v) := by
            linarith [mul_le_mul_of_nonneg_right (rnsp_const_small hk hδ0 hδ1) hBsmall_nn,
              mul_le_mul_of_nonneg_right hlarge_div hBlarge_nn]
      _ = ((1 / 2) / Real.sqrt k) * (∑ j ∈ Sᶜ, w j * ‖v j‖) +
            (1 / Real.sqrt (1 - δ)) * hilbertL2Norm (matActHilbert A v) := by
            rw [hsumSplit]; ring

/-- Corollary of `hasHilbertWeightedRNSP_of_hasWeightedRIP` when every index weight satisfies
$w_j^2 \le 36 k$ (no extra column-norm hypothesis is needed). -/
theorem hasHilbertWeightedRNSP_of_hasWeightedRIP_of_le [DecidableEq J] {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {w : J → ℝ} {k δ : ℝ} {A : Matrix ι J ℝ}
    (hk : 0 < k) (hw : ∀ j, 0 < w j) (hδ1 : δ ≤ 1 / 5)
    (hwle : ∀ j : J, (w j) ^ 2 ≤ 36 * k)
    (hRIP : A.IsWeightedRestrictedIsometry w (74 * k) δ) :
    HasHilbertWeightedRNSP w k (1 / 2) (1 / Real.sqrt (1 - δ)) A V :=
  hasHilbertWeightedRNSP_of_hasWeightedRIP hk hw hδ1 hRIP fun j hj ↦
    absurd (hwle j) (not_le.mpr hj)

end WeightedRIPAndRNSP

/-! ### 3. Perturbation stability of Hilbert weighted rNSP -/

section PerturbationStability

variable {ι J V : Type*} [Fintype ι] [Fintype J] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Entrywise perturbation bound in $\ell^1$: if $|A_{ij} - A'_{ij}| \le \delta / \sqrt{|\iota|}$
for all $i, j$, then $\|(A - A') z\|_{2;V} \le \delta \sum_j \|z_j\|_V$. -/
theorem hilbertL2Norm_matActHilbert_sub_le_l1 {A A' : Matrix ι J ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hdiff : ∀ i j, |A i j - A' i j| ≤ δ / Real.sqrt (Fintype.card ι)) (z : J → V) :
    hilbertL2Norm (matActHilbert (A - A') z) ≤ δ * ∑ j, ‖z j‖ := by
  by_cases hm : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hm
    have h0 : hilbertL2Norm (matActHilbert (A - A') z) = 0 := by
      simp only [hilbertL2Norm, Finset.univ_eq_empty, Finset.sum_empty, Real.sqrt_zero]
    rw [h0]
    exact mul_nonneg hδ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  · have hm_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hrow : ∀ i : ι, ‖matActHilbert (A - A') z i‖ ≤
        (δ / Real.sqrt (Fintype.card ι)) * ∑ j, ‖z j‖ := fun i ↦ by
      calc
        ‖matActHilbert (A - A') z i‖ ≤ ∑ j, ‖(A i j - A' i j) • z j‖ := norm_sum_le _ _
        _ = ∑ j, |A i j - A' i j| * ‖z j‖ :=
              Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ j, (δ / Real.sqrt (Fintype.card ι)) * ‖z j‖ :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hdiff i j) (norm_nonneg _)
        _ = (δ / Real.sqrt (Fintype.card ι)) * ∑ j, ‖z j‖ := by rw [← Finset.mul_sum]
    have hsq : ∑ i : ι, ‖matActHilbert (A - A') z i‖ ^ 2 ≤ (δ * ∑ j, ‖z j‖) ^ 2 := by
      calc
        ∑ i : ι, ‖matActHilbert (A - A') z i‖ ^ 2
            ≤ ∑ _i : ι, ((δ / Real.sqrt (Fintype.card ι)) * ∑ j, ‖z j‖) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2
        _ = (Fintype.card ι : ℝ) * ((δ / Real.sqrt (Fintype.card ι)) * ∑ j, ‖z j‖) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (δ * ∑ j, ‖z j‖) ^ 2 := by
              rw [mul_pow, div_pow, Real.sq_sqrt hm_pos.le]; field_simp [hm_pos.ne']
    rw [hilbertL2Norm]
    exact (Real.sqrt_le_iff).mpr
      ⟨mul_nonneg hδ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), hsq⟩

/-- Entrywise perturbation bound in $\ell^2$ (Cauchy–Schwarz operator norm bound): if
$|A_{ij} - A'_{ij}| \le \delta / \sqrt{|\iota|}$ for all $i, j$, then
$\|(A - A') z\|_{2;V} \le \delta \sqrt{|J|}\,\|z\|_{2;V}$. -/
theorem hilbertL2Norm_matActHilbert_sub_le_l2 {A A' : Matrix ι J ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hdiff : ∀ i j, |A i j - A' i j| ≤ δ / Real.sqrt (Fintype.card ι)) (z : J → V) :
    hilbertL2Norm (matActHilbert (A - A') z) ≤
      δ * Real.sqrt (Fintype.card J) * hilbertL2Norm z := by
  have h1 := hilbertL2Norm_matActHilbert_sub_le_l1 hδ hdiff z
  have hcs : ∑ j : J, ‖z j‖ ≤ Real.sqrt (Fintype.card J) * hilbertL2Norm z := by
    have hnn : 0 ≤ ∑ j : J, ‖z j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    refine (sq_le_sq₀ hnn (mul_nonneg (Real.sqrt_nonneg _) (hilbertL2Norm_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), sq_hilbertL2Norm]
    simpa [Finset.card_univ] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset J) (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖z j‖)
  exact h1.trans ((mul_le_mul_of_nonneg_left hcs hδ).trans_eq (by ring))

/-- Perturbation stability of `HasHilbertWeightedRNSP`: if `A` satisfies the Hilbert-valued
weighted rNSP with parameters `(k, ρ, τ)`, weights satisfy $w_j \ge 1$,
$|A_{ij} - A'_{ij}| \le \delta / \sqrt{|\iota|}$, and $\eta = \tau \delta \sqrt{k} < 1$, then
`A'` satisfies `HasHilbertWeightedRNSP` with parameters
`(k, (ρ + η) / (1 - η), τ / (1 - η))`. -/
theorem hasHilbertWeightedRNSP_of_perturb [DecidableEq J] {w : J → ℝ} {k ρ τ δ : ℝ}
    {A A' : Matrix ι J ℝ}
    (hRNSP : HasHilbertWeightedRNSP w k ρ τ A V)
    (hk : 0 < k) (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) (hw : ∀ j, 1 ≤ w j)
    (hdiff : ∀ i j, |A i j - A' i j| ≤ δ / Real.sqrt (Fintype.card ι))
    (hη : τ * δ * Real.sqrt k < 1) :
    HasHilbertWeightedRNSP w k
      ((ρ + τ * δ * Real.sqrt k) / (1 - τ * δ * Real.sqrt k))
      (τ / (1 - τ * δ * Real.sqrt k)) A' V := by
  intro S hS v
  have hsqrtk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have h1mη : 0 < 1 - τ * δ * Real.sqrt k := by linarith
  have hbase := hRNSP S hS v
  have htri : hilbertL2Norm (matActHilbert A v) ≤
      hilbertL2Norm (matActHilbert A' v) + hilbertL2Norm (matActHilbert (A - A') v) := by
    rw [show matActHilbert A v = matActHilbert A' v + matActHilbert (A - A') v by
      rw [matActHilbert_sub_matrix]; abel]
    exact hilbertL2Norm_add_le _ _
  have hpert : hilbertL2Norm (matActHilbert (A - A') v) ≤
      δ * Real.sqrt k * Real.sqrt (∑ j ∈ S, ‖v j‖ ^ 2) + δ * ∑ j ∈ Sᶜ, w j * ‖v j‖ := by
    have h1 := hilbertL2Norm_matActHilbert_sub_le_l1 hδ hdiff v
    have hle_w : ∑ j : J, ‖v j‖ ≤ hilbertWeightedL1Norm w v :=
      Finset.sum_le_sum fun j _ ↦ by simpa using mul_le_mul_of_nonneg_right (hw j) (norm_nonneg _)
    have hw0 : ∀ j : J, 0 ≤ w j := fun j ↦ zero_le_one.trans (hw j)
    have hcsS : ∑ j ∈ S, w j * ‖v j‖ ≤ Real.sqrt k * Real.sqrt (∑ j ∈ S, ‖v j‖ ^ 2) :=
      (sum_weighted_norm_le_sqrt_mul hw0 S v).trans
        (mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt ((Matrix.weightedSupportCard_def w S).symm.trans_le hS))
          (Real.sqrt_nonneg _))
    rw [hilbertWeightedL1Norm_split w S v] at hle_w
    have hle_sum : ∑ j : J, ‖v j‖ ≤
        Real.sqrt k * Real.sqrt (∑ j ∈ S, ‖v j‖ ^ 2) + ∑ j ∈ Sᶜ, w j * ‖v j‖ := by linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left hle_sum hδ).trans_eq (by ring))
  have hstep :
      (1 - τ * δ * Real.sqrt k) * Real.sqrt (∑ j ∈ S, ‖v j‖ ^ 2) ≤
        ((ρ + τ * δ * Real.sqrt k) / Real.sqrt k) * (∑ j ∈ Sᶜ, w j * ‖v j‖) +
          τ * hilbertL2Norm (matActHilbert A' v) := by
    have hcoef : ρ / Real.sqrt k + τ * δ = (ρ + τ * δ * Real.sqrt k) / Real.sqrt k := by
      field_simp [hsqrtk.ne']
    linarith [mul_le_mul_of_nonneg_left htri hτ, mul_le_mul_of_nonneg_left hpert hτ,
      show (ρ / Real.sqrt k) * (∑ j ∈ Sᶜ, w j * ‖v j‖) + (τ * δ) * (∑ j ∈ Sᶜ, w j * ‖v j‖) =
        ((ρ + τ * δ * Real.sqrt k) / Real.sqrt k) * (∑ j ∈ Sᶜ, w j * ‖v j‖) by
        rw [← add_mul, hcoef]]
  exact ((le_div_iff₀' h1mη).mpr hstep).trans_eq (by ring)

end PerturbationStability

/-! ### 4. Weighted square-root LASSO recovery for $\gamma$-minimizers -/

section WeightedSqrtLasso

variable {ι J V : Type*} [Fintype ι] [Fintype J] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Hilbert-valued weighted square-root LASSO objective
$\mathcal{G}(z) = \lambda \|z\|_{1,w;V} + \|A z - f\|_{2;V}$. -/
noncomputable def weightedSqrtLassoObj (w : J → ℝ) (lam : ℝ) (A : Matrix ι J ℝ)
    (f : ι → V) (z : J → V) : ℝ :=
  lam * hilbertWeightedL1Norm w z + hilbertL2Norm (matActHilbert A z - f)

/-- A vector `cHat : J → V` is a `γ`-minimizer of `G` over a subspace `V_h` if every entry lies
in `V_h` and `G cHat ≤ G z + γ` for every `z` with entries in `V_h`. -/
def IsGammaMinimizer (V_h : Submodule ℝ V) (G : (J → V) → ℝ) (γ : ℝ) (cHat : J → V) : Prop :=
  (∀ j, cHat j ∈ V_h) ∧ ∀ z : J → V, (∀ j, z j ∈ V_h) → G cHat ≤ G z + γ

/-- Markov-threshold $\ell^2$ control from Hilbert-valued weighted rNSP: for every `v : J → V`,
$\|v\|_{2;V} \le ((1 + \rho) / \sqrt{k}) \|v\|_{1,w;V} + \tau \|A v\|_{2;V}$. -/
theorem hilbertL2Norm_le_of_hasHilbertWeightedRNSP [DecidableEq J] {w : J → ℝ} {k ρ τ : ℝ}
    {A : Matrix ι J ℝ}
    (hRNSP : HasHilbertWeightedRNSP w k ρ τ A V)
    (hk : 0 < k) (hρ : 0 ≤ ρ) (hw : ∀ j, 0 < w j) (v : J → V) :
    hilbertL2Norm v ≤
      ((1 + ρ) / Real.sqrt k) * hilbertWeightedL1Norm w v +
        τ * hilbertL2Norm (matActHilbert A v) := by
  have hsqrtk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have hL1nn : 0 ≤ hilbertWeightedL1Norm w v :=
    hilbertWeightedL1Norm_nonneg (fun j ↦ (hw j).le) v
  by_cases hL1 : hilbertWeightedL1Norm w v = 0
  · have hv0 : v = 0 := funext fun j ↦
      (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
        mul_nonneg (hw i).le (norm_nonneg (v i)))).mp hL1 j (Finset.mem_univ j))).elim
        (fun hwi ↦ absurd hwi (hw j).ne') norm_eq_zero.mp
    simp only [hv0, hilbertL2Norm_zero, hilbertWeightedL1Norm_zero, matActHilbert_zero,
      mul_zero, add_zero, le_refl]
  · have hL1pos : 0 < hilbertWeightedL1Norm w v := lt_of_le_of_ne hL1nn (Ne.symm hL1)
    let L1 := hilbertWeightedL1Norm w v
    have hL1ne : L1 ≠ 0 := hL1pos.ne'
    let T : Finset J := Finset.univ.filter fun j : J ↦ L1 / k < ‖v j‖ / w j
    have hTwt : Matrix.weightedSupportCard w T ≤ k := by
      have h1 : Matrix.weightedSupportCard w T ≤ (k / L1) * ∑ j ∈ T, w j * ‖v j‖ := by
        rw [Matrix.weightedSupportCard_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hlt : L1 / k < ‖v j‖ / w j := (Finset.mem_filter.mp hj).2
        have hwj : 0 < w j := hw j
        have hmul := mul_le_mul_of_nonneg_right hlt.le (sq_nonneg (w j))
        have hsimp1 : (L1 / k) * (w j) ^ 2 ≤ w j * ‖v j‖ := by
          have : ‖v j‖ / w j * (w j) ^ 2 = w j * ‖v j‖ := by field_simp [hwj.ne']
          linarith
        have hmul2 := mul_le_mul_of_nonneg_left hsimp1 (div_nonneg hk.le hL1pos.le)
        have hsimp2 : (k / L1) * ((L1 / k) * (w j) ^ 2) = (w j) ^ 2 := by
          field_simp [hk.ne', hL1ne]
        linarith
      have hsub : ∑ j ∈ T, w j * ‖v j‖ ≤ L1 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
          (fun j _ _ ↦ mul_nonneg (hw j).le (norm_nonneg _))
      exact h1.trans ((mul_le_mul_of_nonneg_left hsub (div_nonneg hk.le hL1pos.le)).trans_eq
        (div_mul_cancel₀ k hL1ne))
    have hTc : Real.sqrt (∑ j ∈ Tᶜ, ‖v j‖ ^ 2) ≤ L1 / Real.sqrt k := by
      refine (Real.sqrt_le_iff).mpr ⟨div_nonneg hL1pos.le hsqrtk.le, ?_⟩
      calc
        ∑ j ∈ Tᶜ, ‖v j‖ ^ 2
            ≤ ∑ j ∈ Tᶜ, (L1 / k) * (w j * ‖v j‖) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hle : ‖v j‖ / w j ≤ L1 / k :=
                not_lt.mp (by simpa [T] using Finset.mem_compl.mp hj)
              have hwj : 0 < w j := hw j
              have hmul := mul_le_mul_of_nonneg_right hle (mul_nonneg hwj.le (norm_nonneg (v j)))
              have hsimp : ‖v j‖ / w j * (w j * ‖v j‖) = ‖v j‖ ^ 2 := by field_simp [hwj.ne']
              linarith
        _ = (L1 / k) * ∑ j ∈ Tᶜ, w j * ‖v j‖ := by rw [← Finset.mul_sum]
        _ ≤ (L1 / k) * L1 :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Tᶜ)
                  (fun j _ _ ↦ mul_nonneg (hw j).le (norm_nonneg _)))
                (div_nonneg hL1pos.le hk.le)
        _ = (L1 / Real.sqrt k) ^ 2 := by rw [div_pow, Real.sq_sqrt hk.le]; ring
    have hT_le : Real.sqrt (∑ j ∈ T, ‖v j‖ ^ 2) ≤
        (ρ / Real.sqrt k) * L1 + τ * hilbertL2Norm (matActHilbert A v) := by
      have hsub : ∑ j ∈ Tᶜ, w j * ‖v j‖ ≤ L1 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Tᶜ)
          (fun j _ _ ↦ mul_nonneg (hw j).le (norm_nonneg _))
      linarith [hRNSP T hTwt v, mul_le_mul_of_nonneg_left hsub (div_nonneg hρ hsqrtk.le)]
    have hsplit : hilbertL2Norm v ≤
        Real.sqrt (∑ j ∈ T, ‖v j‖ ^ 2) + Real.sqrt (∑ j ∈ Tᶜ, ‖v j‖ ^ 2) := by
      rw [hilbertL2Norm, show ∑ j : J, ‖v j‖ ^ 2 =
        (∑ j ∈ T, ‖v j‖ ^ 2) + ∑ j ∈ Tᶜ, ‖v j‖ ^ 2 by
          rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]]
      exact real_sqrt_add_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith [show ((1 + ρ) / Real.sqrt k) * L1 = (ρ / Real.sqrt k) * L1 + L1 / Real.sqrt k by ring]

/-- Master optimality inequality for any `γ`-minimizer `cHat` of the weighted square-root LASSO
program under `HasHilbertWeightedRNSP` and `0 < lam`. -/
theorem weightedSqrtLasso_master_ineq [DecidableEq J] {w : J → ℝ} {k ρ τ lam γ : ℝ}
    {A : Matrix ι J ℝ} {V_h : Submodule ℝ V} {f : ι → V} {cHat z0 : J → V} {S : Finset J}
    (hRNSP : HasHilbertWeightedRNSP w k ρ τ A V)
    (hk : 0 < k) (hτ : 0 ≤ τ) (hw : ∀ j, 0 ≤ w j) (hlam0 : 0 < lam)
    (hcHat : IsGammaMinimizer V_h (weightedSqrtLassoObj w lam A f) γ cHat)
    (hz0 : ∀ j, z0 j ∈ V_h) (hS : Matrix.weightedSupportCard w S ≤ k) :
    (1 - ρ) * (∑ j ∈ Sᶜ, w j * ‖(cHat - z0) j‖) +
        (1 / lam - τ * Real.sqrt k) * hilbertL2Norm (matActHilbert A cHat - f) ≤
      2 * (∑ j ∈ Sᶜ, w j * ‖z0 j‖) +
        (τ * Real.sqrt k + 1 / lam) * hilbertL2Norm (matActHilbert A z0 - f) + γ / lam := by
  let v : J → V := cHat - z0
  have hopt := hcHat.2 z0 hz0
  have hS_tri : ∑ j ∈ S, w j * ‖z0 j‖ - ∑ j ∈ S, w j * ‖v j‖ ≤ ∑ j ∈ S, w j * ‖cHat j‖ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h2 : ‖z0 j‖ ≤ ‖cHat j‖ + ‖v j‖ := by simpa [v] using norm_sub_le (cHat j) (v j)
    linarith [mul_le_mul_of_nonneg_left (show ‖z0 j‖ - ‖v j‖ ≤ ‖cHat j‖ by linarith) (hw j)]
  have hSc_tri : ∑ j ∈ Sᶜ, w j * ‖v j‖ - ∑ j ∈ Sᶜ, w j * ‖z0 j‖ ≤ ∑ j ∈ Sᶜ, w j * ‖cHat j‖ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h2 : ‖v j‖ ≤ ‖cHat j‖ + ‖z0 j‖ := norm_sub_le (cHat j) (z0 j)
    linarith [mul_le_mul_of_nonneg_left (show ‖v j‖ - ‖z0 j‖ ≤ ‖cHat j‖ by linarith) (hw j)]
  have hcone : ∑ j ∈ Sᶜ, w j * ‖v j‖ ≤ ∑ j ∈ S, w j * ‖v j‖ + 2 * ∑ j ∈ Sᶜ, w j * ‖z0 j‖ +
      (1 / lam) * (hilbertL2Norm (matActHilbert A z0 - f) -
        hilbertL2Norm (matActHilbert A cHat - f) + γ) := by
    have h1 : lam * (hilbertWeightedL1Norm w cHat - hilbertWeightedL1Norm w z0) ≤
        hilbertL2Norm (matActHilbert A z0 - f) - hilbertL2Norm (matActHilbert A cHat - f) + γ := by
      simp only [weightedSqrtLassoObj] at hopt; linarith
    have h2 : hilbertWeightedL1Norm w cHat - hilbertWeightedL1Norm w z0 ≤
        (1 / lam) * (hilbertL2Norm (matActHilbert A z0 - f) -
          hilbertL2Norm (matActHilbert A cHat - f) + γ) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀' hlam0]; exact h1
    rw [hilbertWeightedL1Norm_split w S cHat, hilbertWeightedL1Norm_split w S z0] at h2; linarith
  have hsqrtk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have hvS : ∑ j ∈ S, w j * ‖v j‖ ≤
      ρ * (∑ j ∈ Sᶜ, w j * ‖v j‖) + τ * Real.sqrt k * hilbertL2Norm (matActHilbert A v) := by
    have hcs_k : ∑ j ∈ S, w j * ‖v j‖ ≤ Real.sqrt k * Real.sqrt (∑ j ∈ S, ‖v j‖ ^ 2) :=
      (sum_weighted_norm_le_sqrt_mul hw S v).trans
        (mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt ((Matrix.weightedSupportCard_def w S).symm.trans_le hS))
          (Real.sqrt_nonneg _))
    have hr := mul_le_mul_of_nonneg_left (hRNSP S hS v) hsqrtk.le
    have hsimp : Real.sqrt k * ((ρ / Real.sqrt k) * ∑ j ∈ Sᶜ, w j * ‖v j‖) =
        ρ * ∑ j ∈ Sᶜ, w j * ‖v j‖ := by field_simp [hsqrtk.ne']
    linarith
  have hAv : hilbertL2Norm (matActHilbert A v) ≤
      hilbertL2Norm (matActHilbert A cHat - f) + hilbertL2Norm (matActHilbert A z0 - f) := by
    rw [show matActHilbert A v = (matActHilbert A cHat - f) - (matActHilbert A z0 - f) by
      simp [v, matActHilbert_sub]]
    exact hilbertL2Norm_sub_le _ _
  linarith [mul_le_mul_of_nonneg_left hAv (mul_nonneg hτ hsqrtk.le),
    show (1 / lam) * (hilbertL2Norm (matActHilbert A z0 - f) -
      hilbertL2Norm (matActHilbert A cHat - f) + γ) =
      (1 / lam) * hilbertL2Norm (matActHilbert A z0 - f) -
        (1 / lam) * hilbertL2Norm (matActHilbert A cHat - f) + γ / lam by ring]

private lemma weightedSqrtLasso_core_bounds [DecidableEq J] {w : J → ℝ} {k ρ τ γ : ℝ}
    {A : Matrix ι J ℝ} {V_h : Submodule ℝ V} {f : ι → V} {cHat z0 : J → V} {S : Finset J}
    (hRNSP : HasHilbertWeightedRNSP w k ρ τ A V)
    (hk : 0 < k) (hρ1 : ρ < 1) (hτ : 0 < τ) (hw : ∀ j, 0 ≤ w j)
    (hcHat : IsGammaMinimizer V_h
      (weightedSqrtLassoObj w (1 / (2 * τ * Real.sqrt k)) A f) γ cHat)
    (hz0 : ∀ j, z0 j ∈ V_h) (hS : Matrix.weightedSupportCard w S ≤ k) :
    let R0 := 2 * ((∑ j ∈ Sᶜ, w j * ‖z0 j‖) / Real.sqrt k) +
      3 * τ * hilbertL2Norm (matActHilbert A z0 - f) + 2 * τ * γ
    (∑ j ∈ Sᶜ, w j * ‖(cHat - z0) j‖) / Real.sqrt k ≤ R0 / (1 - ρ) ∧
    τ * hilbertL2Norm (matActHilbert A (cHat - z0)) ≤
      R0 + τ * hilbertL2Norm (matActHilbert A z0 - f) := by
  let v : J → V := cHat - z0
  have hsqrtk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have h1mρ : 0 < 1 - ρ := by linarith
  have hmaster := weightedSqrtLasso_master_ineq hRNSP hk hτ.le hw (by positivity) hcHat hz0 hS
  rw [show 1 / (1 / (2 * τ * Real.sqrt k)) = 2 * τ * Real.sqrt k by field_simp [hτ.ne', hsqrtk.ne'],
    show γ / (1 / (2 * τ * Real.sqrt k)) = 2 * τ * Real.sqrt k * γ by
      field_simp [hτ.ne', hsqrtk.ne']] at hmaster
  let R0 : ℝ := 2 * ((∑ j ∈ Sᶜ, w j * ‖z0 j‖) / Real.sqrt k) +
    3 * τ * hilbertL2Norm (matActHilbert A z0 - f) + 2 * τ * γ
  have hmaster' : (1 - ρ) * ((∑ j ∈ Sᶜ, w j * ‖v j‖) / Real.sqrt k) +
      τ * hilbertL2Norm (matActHilbert A cHat - f) ≤ R0 := by
    refine le_of_mul_le_mul_left ?_ hsqrtk
    have hlhs : Real.sqrt k * ((1 - ρ) * ((∑ j ∈ Sᶜ, w j * ‖v j‖) / Real.sqrt k) +
        τ * hilbertL2Norm (matActHilbert A cHat - f)) =
        (1 - ρ) * (∑ j ∈ Sᶜ, w j * ‖v j‖) +
          (2 * τ * Real.sqrt k - τ * Real.sqrt k) * hilbertL2Norm (matActHilbert A cHat - f) := by
      field_simp [hsqrtk.ne']; ring
    have hrhs : Real.sqrt k * R0 = 2 * (∑ j ∈ Sᶜ, w j * ‖z0 j‖) +
        (τ * Real.sqrt k + 2 * τ * Real.sqrt k) * hilbertL2Norm (matActHilbert A z0 - f) +
        2 * τ * Real.sqrt k * γ := by simp only [R0]; field_simp [hsqrtk.ne']; ring
    linarith
  have hSc_nn : 0 ≤ (∑ j ∈ Sᶜ, w j * ‖v j‖) / Real.sqrt k :=
    div_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (norm_nonneg _)) hsqrtk.le
  have hres_nn : 0 ≤ τ * hilbertL2Norm (matActHilbert A cHat - f) :=
    mul_nonneg hτ.le (hilbertL2Norm_nonneg _)
  refine ⟨(le_div_iff₀' h1mρ).mpr (by linarith), ?_⟩
  have htri : hilbertL2Norm (matActHilbert A v) ≤
      hilbertL2Norm (matActHilbert A cHat - f) + hilbertL2Norm (matActHilbert A z0 - f) := by
    rw [show matActHilbert A v = (matActHilbert A cHat - f) - (matActHilbert A z0 - f) by
      simp [v, matActHilbert_sub]]
    exact hilbertL2Norm_sub_le _ _
  linarith [mul_nonneg h1mρ.le hSc_nn, mul_le_mul_of_nonneg_left htri hτ.le]

/-- Deterministic weighted $\ell^1$ recovery bound for a `γ`-minimizer of weighted square-root
LASSO at the canonical parameter choice $\lambda = 1 / (2 \tau \sqrt{k})$. -/
theorem weightedSqrtLasso_l1_recovery [DecidableEq J] {w : J → ℝ} {k ρ τ γ : ℝ} {A : Matrix ι J ℝ}
    {V_h : Submodule ℝ V} {f : ι → V} {cHat z0 : J → V} {S : Finset J}
    (hRNSP : HasHilbertWeightedRNSP w k ρ τ A V)
    (hk : 0 < k) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hτ : 0 < τ) (hw : ∀ j, 0 ≤ w j)
    (hcHat : IsGammaMinimizer V_h
      (weightedSqrtLassoObj w (1 / (2 * τ * Real.sqrt k)) A f) γ cHat)
    (hz0 : ∀ j, z0 j ∈ V_h) (hS : Matrix.weightedSupportCard w S ≤ k) :
    hilbertWeightedL1Norm w (cHat - z0) / Real.sqrt k ≤
      (4 / (1 - ρ)) * ((∑ j ∈ Sᶜ, w j * ‖z0 j‖) / Real.sqrt k) +
      ((7 - ρ) / (1 - ρ)) * τ * hilbertL2Norm (matActHilbert A z0 - f) +
      (4 / (1 - ρ)) * τ * γ := by
  let v : J → V := cHat - z0
  have hsqrtk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have h1mρ : 0 < 1 - ρ := by linarith
  obtain ⟨hSc_bd, hAv⟩ := weightedSqrtLasso_core_bounds hRNSP hk hρ1 hτ hw hcHat hz0 hS
  let R0 := 2 * ((∑ j ∈ Sᶜ, w j * ‖z0 j‖) / Real.sqrt k) +
    3 * τ * hilbertL2Norm (matActHilbert A z0 - f) + 2 * τ * γ
  have hvS : (∑ j ∈ S, w j * ‖v j‖) / Real.sqrt k ≤
      ρ * ((∑ j ∈ Sᶜ, w j * ‖v j‖) / Real.sqrt k) + τ * hilbertL2Norm (matActHilbert A v) := by
    have hcs_k : (∑ j ∈ S, w j * ‖v j‖) / Real.sqrt k ≤ Real.sqrt (∑ j ∈ S, ‖v j‖ ^ 2) :=
      (div_le_iff₀' hsqrtk).mpr ((sum_weighted_norm_le_sqrt_mul hw S v).trans
        (mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt ((Matrix.weightedSupportCard_def w S).symm.trans_le hS))
          (Real.sqrt_nonneg _)))
    linarith [hRNSP S hS v,
      show (ρ / Real.sqrt k) * (∑ j ∈ Sᶜ, w j * ‖v j‖) =
        ρ * ((∑ j ∈ Sᶜ, w j * ‖v j‖) / Real.sqrt k) by ring]
  rw [hilbertWeightedL1Norm_split w S v, add_div]
  have h1 := mul_le_mul_of_nonneg_left hSc_bd (show 0 ≤ 1 + ρ by linarith)
  have h2 : (1 + ρ) * (R0 / (1 - ρ)) + R0 + τ * hilbertL2Norm (matActHilbert A z0 - f) =
      (4 / (1 - ρ)) * ((∑ j ∈ Sᶜ, w j * ‖z0 j‖) / Real.sqrt k) +
      ((7 - ρ) / (1 - ρ)) * τ * hilbertL2Norm (matActHilbert A z0 - f) +
      (4 / (1 - ρ)) * τ * γ := by simp only [R0]; field_simp [h1mρ.ne']; ring
  linarith

/-- Deterministic $\ell^2$ recovery bound for a `γ`-minimizer of the Hilbert-valued weighted
square-root LASSO program at the canonical parameter choice $\lambda = 1 / (2 \tau \sqrt{k})$. -/
theorem weightedSqrtLasso_l2_recovery [DecidableEq J] {w : J → ℝ} {k ρ τ γ : ℝ} {A : Matrix ι J ℝ}
    {V_h : Submodule ℝ V} {f : ι → V} {cHat z0 : J → V} {S : Finset J}
    (hRNSP : HasHilbertWeightedRNSP w k ρ τ A V)
    (hk : 0 < k) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hτ : 0 < τ) (hw : ∀ j, 0 < w j)
    (hcHat : IsGammaMinimizer V_h
      (weightedSqrtLassoObj w (1 / (2 * τ * Real.sqrt k)) A f) γ cHat)
    (hz0 : ∀ j, z0 j ∈ V_h) (hS : Matrix.weightedSupportCard w S ≤ k) :
    hilbertL2Norm (cHat - z0) ≤
      (2 * (3 + ρ) / (1 - ρ)) * ((∑ j ∈ Sᶜ, w j * ‖z0 j‖) / Real.sqrt k) +
      ((11 + 2 * ρ - ρ ^ 2) / (1 - ρ)) * τ * hilbertL2Norm (matActHilbert A z0 - f) +
      (2 * (3 + ρ) / (1 - ρ)) * τ * γ := by
  let v : J → V := cHat - z0
  have h1mρ : 0 < 1 - ρ := by linarith
  have hl1 := weightedSqrtLasso_l1_recovery hRNSP hk hρ0 hρ1 hτ (fun j ↦ (hw j).le) hcHat hz0 hS
  obtain ⟨_, hAv⟩ :=
    weightedSqrtLasso_core_bounds hRNSP hk hρ1 hτ (fun j ↦ (hw j).le) hcHat hz0 hS
  have hl2 := hilbertL2Norm_le_of_hasHilbertWeightedRNSP hRNSP hk hρ0 hw v
  have hmul_l1 := mul_le_mul_of_nonneg_left hl1 (show 0 ≤ 1 + ρ by linarith)
  have hrew : ((1 + ρ) / Real.sqrt k) * hilbertWeightedL1Norm w v =
      (1 + ρ) * (hilbertWeightedL1Norm w v / Real.sqrt k) := by ring
  have halg :
      (1 + ρ) * ((4 / (1 - ρ)) * ((∑ j ∈ Sᶜ, w j * ‖z0 j‖) / Real.sqrt k) +
        ((7 - ρ) / (1 - ρ)) * τ * hilbertL2Norm (matActHilbert A z0 - f) +
        (4 / (1 - ρ)) * τ * γ) +
      ((2 * ((∑ j ∈ Sᶜ, w j * ‖z0 j‖) / Real.sqrt k) +
        3 * τ * hilbertL2Norm (matActHilbert A z0 - f) + 2 * τ * γ) +
        τ * hilbertL2Norm (matActHilbert A z0 - f)) =
      (2 * (3 + ρ) / (1 - ρ)) * ((∑ j ∈ Sᶜ, w j * ‖z0 j‖) / Real.sqrt k) +
      ((11 + 2 * ρ - ρ ^ 2) / (1 - ρ)) * τ * hilbertL2Norm (matActHilbert A z0 - f) +
      (2 * (3 + ρ) / (1 - ρ)) * τ * γ := by field_simp [h1mρ.ne']; ring
  linarith

end WeightedSqrtLasso

/-! ### 5. Necessity of sampling discretizations -/

section SamplingDiscretizationNecessity

/-- Necessity of lower sampling discretizations: if a reconstruction map `R` is `δ`-accurate on a
subspace `P` (`∀ p ∈ P, ‖p - R (S_op p)‖ ≤ δ * ‖p‖`) and some `p ∈ P` satisfies
`0 < ‖S_op p‖_2 ≤ √α * ‖p‖`, then for every `ε > 0`, any upper bound `L` on the `ε`-Lipschitz
quotients `‖R (S_op f + e) - R (S_op f)‖ / ‖e‖_2` must satisfy `L ≥ (1 - δ) / √α`. -/
theorem sampling_discretization_necessity {ι E : Type*} [Fintype ι]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (S_op : E →ₗ[ℝ] (ι → ℝ)) (R : (ι → ℝ) → E) (P : Submodule ℝ E)
    {δ α ε L : ℝ} (hδ : δ ≤ 1) (hα : 0 < α) (hε : 0 < ε)
    (hacc : ∀ p ∈ P, ‖p - R (S_op p)‖ ≤ δ * ‖p‖)
    (hp : ∃ p ∈ P, 0 < hilbertL2Norm (S_op p) ∧ hilbertL2Norm (S_op p) ≤ Real.sqrt α * ‖p‖)
    (hLip : ∀ (f : E) (e : ι → ℝ), 0 < hilbertL2Norm e → hilbertL2Norm e ≤ ε →
      ‖R (S_op f + e) - R (S_op f)‖ / hilbertL2Norm e ≤ L) :
    (1 - δ) / Real.sqrt α ≤ L := by
  obtain ⟨p, hpP, hSp_pos, hSp_le⟩ := hp
  let t : ℝ := ε / hilbertL2Norm (S_op p)
  have ht_pos : 0 < t := div_pos hε hSp_pos
  let q : E := t • p
  let e : ι → ℝ := S_op q
  have he_norm : hilbertL2Norm e = ε := by
    rw [show e = t • S_op p from map_smul S_op t p, hilbertL2Norm_smul, abs_of_pos ht_pos]
    exact div_mul_cancel₀ ε hSp_pos.ne'
  have hR0 : ‖R (S_op 0)‖ = 0 := by
    have h0 := hacc 0 P.zero_mem
    simp only [zero_sub, norm_neg, norm_zero, mul_zero] at h0
    exact le_antisymm h0 (norm_nonneg _)
  have hRq_low : (1 - δ) * ‖q‖ ≤ ‖R (S_op q)‖ := by
    linarith [hacc q (P.smul_mem t hpP), norm_sub_norm_le q (R (S_op q))]
  have hdiff_low : ‖R (S_op q)‖ ≤ ‖R (S_op 0 + e) - R (S_op 0)‖ := by
    rw [show S_op 0 + e = S_op q by simp [e]]
    linarith [norm_sub_norm_le (R (S_op q)) (R (S_op 0))]
  have hq_norm_low : hilbertL2Norm e / Real.sqrt α ≤ ‖q‖ := by
    rw [div_le_iff₀' (Real.sqrt_pos.mpr hα),
      show hilbertL2Norm e = t * hilbertL2Norm (S_op p) by
        rw [show e = t • S_op p from map_smul S_op t p, hilbertL2Norm_smul, abs_of_pos ht_pos],
      show ‖q‖ = t * ‖p‖ by
        rw [show q = t • p from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]]
    exact (mul_le_mul_of_nonneg_left hSp_le ht_pos.le).trans_eq (by ring)
  have he_pos : 0 < hilbertL2Norm e := by rw [he_norm]; exact hε
  calc
    (1 - δ) / Real.sqrt α
        = ((1 - δ) * (hilbertL2Norm e / Real.sqrt α)) / hilbertL2Norm e := by
          field_simp [he_pos.ne']
    _ ≤ ((1 - δ) * ‖q‖) / hilbertL2Norm e :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hq_norm_low (by linarith)) he_pos.le
    _ ≤ ‖R (S_op 0 + e) - R (S_op 0)‖ / hilbertL2Norm e :=
          div_le_div_of_nonneg_right (hRq_low.trans hdiff_low) he_pos.le
    _ ≤ L := hLip 0 e he_pos (by rw [he_norm])

end SamplingDiscretizationNecessity

/-! ### 6. Concrete non-vacuity witnesses -/

section NonVacuity

/-- Concrete non-vacuity witness on `Fin 2` with `V = EuclideanSpace ℝ (Fin 2)` and non-uniform
weights `w = ![1, 2]`: the identity matrix satisfies `Matrix.IsWeightedRestrictedIsometry`,
`HasHilbertWeightedRNSP` (via `hasHilbertWeightedRNSP_of_hasWeightedRIP_of_le`), and the
square-root LASSO recovery bound, while the zero matrix fails
`Matrix.IsWeightedRestrictedIsometry`. -/
theorem weightedCSCore_nonvacuity_fin2 :
    let w : Fin 2 → ℝ := ![1, 2]
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    A.IsWeightedRestrictedIsometry w (74 * 5) 0 ∧
    HasHilbertWeightedRNSP w 5 (1 / 2) (1 / Real.sqrt (1 - 0)) A (EuclideanSpace ℝ (Fin 2)) ∧
    ¬ (0 : Matrix (Fin 2) (Fin 2) ℝ).IsWeightedRestrictedIsometry w 1 (1 / 2) ∧
    (∃ (z0 : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      z0 ≠ 0 ∧
      IsGammaMinimizer (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
        (weightedSqrtLassoObj w (1 / (2 * 1 * Real.sqrt 5)) A (matActHilbert A z0)) 0 z0) := by
  intro w A
  have hRIP : A.IsWeightedRestrictedIsometry w (74 * 5) 0 := by
    rw [Matrix.isWeightedRestrictedIsometry_iff]
    refine ⟨le_rfl, fun _ _ x _ ↦ ?_⟩
    rw [show A.mulVec x = x from Matrix.one_mulVec x]; simp
  have hw_pos : ∀ j : Fin 2, 0 < w j := fun j ↦ by fin_cases j <;> norm_num [w]
  have hw_le : ∀ j : Fin 2, (w j) ^ 2 ≤ 36 * 5 := fun j ↦ by fin_cases j <;> norm_num [w]
  have hRNSP : HasHilbertWeightedRNSP w 5 (1 / 2) (1 / Real.sqrt (1 - 0)) A
      (EuclideanSpace ℝ (Fin 2)) :=
    hasHilbertWeightedRNSP_of_hasWeightedRIP_of_le (by norm_num) hw_pos (by norm_num) hw_le hRIP
  have hNotRIP : ¬ (0 : Matrix (Fin 2) (Fin 2) ℝ).IsWeightedRestrictedIsometry w 1 (1 / 2) := by
    intro h
    have hS : Matrix.weightedSupportCard w ({0} : Finset (Fin 2)) ≤ 1 := by
      simp [Matrix.weightedSupportCard_singleton, w]
    have hx : ∀ j ∉ ({0} : Finset (Fin 2)), (![1, 0] : Fin 2 → ℝ) j = 0 := fun j hj ↦ by
      fin_cases j
      · exact absurd (by simp) hj
      · simp
    have hlow := h.lower_bound hS hx
    simp [PaperLib.Matrix.vecL2NormSq_def, Fin.sum_univ_two] at hlow; linarith
  refine ⟨hRIP, hRNSP, hNotRIP, ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let z0 : Fin 2 → EuclideanSpace ℝ (Fin 2) := Pi.single 0 e₀
  refine ⟨z0, ?_, fun _ ↦ Submodule.mem_top, ?_⟩
  · intro hz
    have h0 := congrFun hz 0
    have he0 : ‖e₀‖ = 1 := by simp [e₀]
    simp only [z0, Pi.single_eq_same, Pi.zero_apply] at h0
    rw [h0, norm_zero] at he0; norm_num at he0
  · intro z _
    have hlam : 0 < 1 / (2 * (1 : ℝ) * Real.sqrt 5) := by positivity
    have hlam_le : 1 / (2 * (1 : ℝ) * Real.sqrt 5) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [show (1 : ℝ) ≤ Real.sqrt 5 by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)]
    rw [weightedSqrtLassoObj, weightedSqrtLassoObj,
      show matActHilbert A z = z from matActHilbert_one z,
      show matActHilbert A z0 = z0 from matActHilbert_one z0,
      sub_self, hilbertL2Norm_zero, add_zero, add_zero]
    have h2 : hilbertWeightedL1Norm w z0 - hilbertWeightedL1Norm w z ≤ hilbertL2Norm (z - z0) := by
      have hsub : ‖z0 0‖ - ‖z 0‖ ≤ ‖(z - z0) 0‖ := by
        simpa [norm_sub_rev] using norm_sub_norm_le (z0 0) (z 0)
      have hle_l2 : ‖(z - z0) 0‖ ≤ hilbertL2Norm (z - z0) := by
        rw [hilbertL2Norm, ← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt (by simp [Fin.sum_univ_two])
      have hL1z : hilbertWeightedL1Norm w z = ‖z 0‖ + 2 * ‖z 1‖ := by
        simp [hilbertWeightedL1Norm, Fin.sum_univ_two, w]
      have hL1z0 : hilbertWeightedL1Norm w z0 = ‖z0 0‖ := by
        simp [hilbertWeightedL1Norm, Fin.sum_univ_two, w, z0]
      linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg (z 1))]
    have hmul : (1 / (2 * (1 : ℝ) * Real.sqrt 5)) *
        (hilbertWeightedL1Norm w z0 - hilbertWeightedL1Norm w z) ≤ hilbertL2Norm (z - z0) := by
      by_cases hpos : 0 ≤ hilbertWeightedL1Norm w z0 - hilbertWeightedL1Norm w z
      · exact (mul_le_mul_of_nonneg_right hlam_le hpos).trans (by linarith)
      · exact (mul_nonpos_of_nonneg_of_nonpos hlam.le (le_of_not_ge hpos)).trans
          (hilbertL2Norm_nonneg _)
    linarith

end NonVacuity

end Papers.arxiv_2404_03761
