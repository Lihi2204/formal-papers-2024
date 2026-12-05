module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hongbin Chen, Changtao Sheng, and Li-Lian Wang,
"FEM on nonuniform meshes for nonlocal Laplacian: Semi-analytic Implementation in One Dimension",
arXiv:2407.08988 (v1), https://arxiv.org/abs/2407.08988. Original paper copyright (c) 2024 the
author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2407_08988/README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import Papers.arxiv_2407_08988.LimitingKernels
public import Papers.arxiv_2407_08988.MeshRatios

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Stiffness Matrix Conditioning and Smallest Eigenvalue Bounds

Spectral conditioning, Rayleigh quotient comparisons, discrete Poincaré smallest-eigenvalue
bounds, and nonuniform-mesh nonlocal conditioning bound specializations under standard Lean axioms
for Hongbin Chen, Changtao Sheng, and Li-Lian Wang, *FEM on nonuniform meshes for nonlocal
Laplacian: Semi-analytic Implementation in One Dimension* (`arXiv:2407.08988v1`).

## Main declarations
* **Local Stiffness Rayleigh Sandwich, `PosDef`, and Conditioning**:
  `dotProduct_localStiffnessMatrix_eq_sum_elem`, `posDef_localStiffnessMatrix`,
  `dotProduct_localStiffnessMatrix_ge_poissonTridiag`, `localStiffnessMatrix_uniformKnots`,
  `dotProduct_localStiffnessMatrix_le_poissonTridiag`,
  `minEigenvalue_localStiffnessMatrix_ge_poissonTridiag`,
  `minEigenvalue_localStiffnessMatrix_le_poissonTridiag`,
  `maxEigenvalue_localStiffnessMatrix_le_poissonTridiag`,
  `maxEigenvalue_localStiffnessMatrix_le_four_div_meshMinStep`,
  `spectralCond_localStiffnessMatrix_le_stepRatio_mul_poisson`,
  `spectralCond_localStiffnessMatrix_le_stepRatio_mul_sq`,
  `spectralCond_localStiffnessMatrix_le_stepRatio_sq_mul_sq`,
  `spectralCond_localStiffnessMatrix_uniformKnots`,
  `minEigenvalue_localStiffnessMatrix_uniformKnots`.
* **Smallest Eigenvalue `Θ(m⁻¹) = Θ(h_max)` on `boundaryGradedMesh`**:
  `sq_apply_le_diam_mul_dotProduct_localStiffnessMatrix`, `dotProduct_localStiffnessMatrix_ge`,
  `minEigenvalue_localStiffnessMatrix_ge`, `meshMaxStep_boundaryGradedMesh_ge`,
  `meshMaxStep_boundaryGradedMesh_le`, `minEigenvalue_localStiffnessMatrix_boundaryGradedMesh_ge`,
  `meshMaxStep_div_le_minEigenvalue_localStiffnessMatrix_boundaryGradedMesh`,
  `minEigenvalue_localStiffnessMatrix_boundaryGradedMesh_le`,
  `minEigenvalue_localStiffnessMatrix_boundaryGradedMesh_le_mul_meshMaxStep`.
* **Predicted Nonlocal Conditioning Bounds and Mesh Specializations**:
  `uniformCondBound`, `nonuniformNonlocalBranch`, `nonuniformLocalBranch`, `nonuniformCondBound`,
  `spectralCond_localStiffnessMatrix_le_nonuniformLocalBranch`, `uniformCondBound_eq_sq_iff`,
  `nonuniformCondBound_of_meshMaxStep_eq`, `nonuniformCondBound_uniformKnots`,
  `nonuniformCondBound_eq_localBranch_iff`, `eventually_nonuniformCondBound_eq_localBranch`,
  `nonuniformNonlocalBranch_boundaryGradedMesh_ge`,
  `nonuniformNonlocalBranch_boundaryGradedMesh_le`,
  `nonuniformNonlocalBranch_geometricMesh`, `nonuniformNonlocalBranch_geometricMesh_of_ge_half`,
  `nonuniformNonlocalBranch_shishkinMesh_of_le`, `nonuniformNonlocalBranch_shishkinMesh_two_mul`.

## Source correspondence
`arxiv-version-CSW2024.tex` (`arXiv:2407.08988v1`):
- Section 3.1, `\label{cond1}` (compiled lines 1271–1284): conditioning bound
  functions, uniform reduction, small-horizon crossover, and `κ₂(S₀) ≤ (h_max / h_min)² (N + 1)²`.
- Section 3.1(i)–(iii) and `\label{GradedM1}`, `\label{cond1-1}` (compiled
  lines 1287–1372): boundary-graded, geometric, and Shishkin conditioning formulas and two-sided
  `λ_min(S₀) = Θ(m⁻¹) = Θ(h_max)` smallest-eigenvalue bounds on `boundaryGradedMesh`.

## Formalization Notes
- In Section 3.1(ii) (lines 1316 and 1347), substituting `h_max / h_min = (1 / q) ^ (m - 2)` into
  `\label{cond1}` gives `((1 / q) ^ (m - 2)) ^ (α - 1) * (2 * m) ^ α * δ ^ (α - 2)`, retaining
  the `(α - 1)` exponent (`nonuniformNonlocalBranch_geometricMesh_of_ge_half`).
- Sections 2.1–2.2 index an `(N + 2)`-node partition (`N` interior nodes, `N + 1` elements), while
  Section 3.1 writes `N` for element count; functions on `y : Fin (N + 2) → ℝ` use `N + 1`.
-/

public section
noncomputable section

open Matrix Filter Set PaperLib
open scoped BigOperators Topology

namespace Papers.arxiv_2407_08988

/-! ### 1. Nonuniform Local Stiffness Rayleigh Sandwich, `PosDef`, and Conditioning -/

private def zeroPadInterior {N : ℕ} (v : Fin N → ℝ) (i : Fin (N + 2)) : ℝ :=
  if h : 0 < i.val ∧ i.val ≤ N then v ⟨i.val - 1, by omega⟩ else 0
private lemma zeroPadInterior_zero {N : ℕ} (v : Fin N → ℝ) : zeroPadInterior v 0 = 0 := by
  simp [zeroPadInterior]
private lemma zeroPadInterior_last {N : ℕ} (v : Fin N → ℝ) :
    zeroPadInterior v (Fin.last (N + 1)) = 0 := by simp [zeroPadInterior]
private lemma zeroPadInterior_interior {N : ℕ} (v : Fin N → ℝ) (j : Fin N) :
    zeroPadInterior v j.succ.castSucc = v j := by
  dsimp only [zeroPadInterior]; split_ifs with hj; · congr 1
  exfalso; apply hj; simp only [Fin.val_castSucc, Fin.val_succ]; omega
private lemma sum_fin_add_two {N : ℕ} (f : Fin (N + 2) → ℝ) :
    (∑ i : Fin (N + 2), f i) = f 0 + (∑ j : Fin N, f j.succ.castSucc) + f (Fin.last (N + 1)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.succ_last, add_assoc]

private lemma dotProduct_localStiffnessMatrix_eq_p1 {N : ℕ} (y : Fin (N + 2) → ℝ)
    (v : Fin N → ℝ) : v ⬝ᵥ (localStiffnessMatrix y *ᵥ v) =
      zeroPadInterior v ⬝ᵥ (FiniteElement.p1StiffnessMatrix y *ᵥ zeroPadInterior v) := by
  have hinner (j : Fin N) : (localStiffnessMatrix y *ᵥ v) j =
      (FiniteElement.p1StiffnessMatrix y *ᵥ zeroPadInterior v) j.succ.castSucc := by
    simp only [mulVec, dotProduct]; rw [sum_fin_add_two]
    simp only [zeroPadInterior_zero, zeroPadInterior_last, zeroPadInterior_interior, mul_zero,
      zero_add, add_zero, localStiffnessMatrix_apply]
  simp only [dotProduct]; rw [sum_fin_add_two]
  simp only [zeroPadInterior_zero, zeroPadInterior_last, zeroPadInterior_interior, zero_mul,
    zero_add, add_zero]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (v j * ·) (hinner j)
private lemma dotProduct_localStiffnessMatrix_eq_sum_zeroPad {N : ℕ} {y : Fin (N + 2) → ℝ}
    (hy : StrictMono y) (v : Fin N → ℝ) :
    v ⬝ᵥ (localStiffnessMatrix y *ᵥ v) = ∑ e : Fin (N + 1),
      (meshStep y e)⁻¹ * (zeroPadInterior v e.castSucc - zeroPadInterior v e.succ) ^ 2 := by
  rw [dotProduct_localStiffnessMatrix_eq_p1,
    FiniteElement.dotProduct_p1StiffnessMatrix_mulVec_eq_sum_elem hy]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [FiniteElement.dotProduct_elementP1StiffnessMatrix_mulVec (hy e.castSucc_lt_succ).ne]
  simp only [FiniteElement.p1LocalToGlobal_zero, FiniteElement.p1LocalToGlobal_one,
    meshStep_apply]
private lemma dotProduct_poissonTridiag_eq_sum_zeroPad {N : ℕ} (v : Fin N → ℝ) :
    v ⬝ᵥ (Matrix.poissonTridiag N *ᵥ v) =
      ∑ e : Fin (N + 1), (zeroPadInterior v e.castSucc - zeroPadInterior v e.succ) ^ 2 := by
  cases N with
  | zero =>
    have hv : v = 0 := Subsingleton.elim v 0
    subst hv; rw [Fin.sum_univ_one]; simp [zeroPadInterior]
  | succ n =>
    rw [Matrix.dotProduct_mulVec_poissonTridiag_succ n v, sum_fin_add_two]
    have h0 : (zeroPadInterior v (0 : Fin (n + 2)).castSucc -
        zeroPadInterior v (0 : Fin (n + 2)).succ) ^ 2 = v 0 ^ 2 := by
      rw [Fin.castSucc_zero, zeroPadInterior_zero, show (0 : Fin (n + 2)).succ =
        (0 : Fin (n + 1)).succ.castSucc from Fin.ext rfl, zeroPadInterior_interior]; ring
    have hlast : (zeroPadInterior v (Fin.last (n + 1)).castSucc -
        zeroPadInterior v (Fin.last (n + 1)).succ) ^ 2 = v (Fin.last n) ^ 2 := by
      rw [show (Fin.last (n + 1)).castSucc = (Fin.last n).succ.castSucc from Fin.ext (by simp),
        zeroPadInterior_interior, Fin.succ_last, zeroPadInterior_last]; ring
    have hmid : (∑ k : Fin n, (zeroPadInterior v k.succ.castSucc.castSucc -
          zeroPadInterior v k.succ.castSucc.succ) ^ 2) =
        ∑ k : Fin n, (v k.succ - v k.castSucc) ^ 2 := Finset.sum_congr rfl fun k _ ↦ by
      rw [show k.succ.castSucc.castSucc = k.castSucc.succ.castSucc from Fin.ext rfl,
        show k.succ.castSucc.succ = k.succ.succ.castSucc from Fin.ext rfl,
        zeroPadInterior_interior, zeroPadInterior_interior]; ring
    rw [h0, hmid, hlast]

/-- Element-by-element quadratic-form decomposition of `localStiffnessMatrix y`. -/
theorem dotProduct_localStiffnessMatrix_eq_sum_elem {N : ℕ} {y : Fin (N + 2) → ℝ}
    (hy : StrictMono y) (v : Fin N → ℝ) :
    v ⬝ᵥ (localStiffnessMatrix y *ᵥ v) = ∑ e : Fin (N + 1), (meshStep y e)⁻¹ *
      ((if h : 0 < e.val then v ⟨e.val - 1, by omega⟩ else 0) -
        (if h : e.val < N then v ⟨e.val, h⟩ else 0)) ^ 2 := by
  rw [dotProduct_localStiffnessMatrix_eq_sum_zeroPad hy]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  have := e.isLt
  have hc : zeroPadInterior v e.castSucc =
      if h : 0 < e.val then v ⟨e.val - 1, by omega⟩ else 0 := by
    dsimp only [zeroPadInterior, Fin.val_castSucc]; split_ifs <;> first | rfl | (exfalso; omega)
  have hs : zeroPadInterior v e.succ = if h : e.val < N then v ⟨e.val, h⟩ else 0 := by
    dsimp only [zeroPadInterior, Fin.val_succ]; split_ifs <;> first | rfl | (exfalso; omega)
  rw [hc, hs]

/-- Sharp Rayleigh lower bound comparing `localStiffnessMatrix y` with `poissonTridiag N`. -/
theorem dotProduct_localStiffnessMatrix_ge_poissonTridiag {N : ℕ} {y : Fin (N + 2) → ℝ}
    (hy : StrictMono y) (v : Fin N → ℝ) :
    (meshMaxStep y)⁻¹ * (v ⬝ᵥ (Matrix.poissonTridiag N *ᵥ v)) ≤
      v ⬝ᵥ (localStiffnessMatrix y *ᵥ v) := by
  rw [dotProduct_poissonTridiag_eq_sum_zeroPad, dotProduct_localStiffnessMatrix_eq_sum_zeroPad hy,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ ↦
    mul_le_mul_of_nonneg_right (inv_anti₀ (meshStep_pos hy e) (le_meshMaxStep y e)) (sq_nonneg _)

/-- Sharp Rayleigh upper bound comparing `localStiffnessMatrix y` with `poissonTridiag N`. -/
theorem dotProduct_localStiffnessMatrix_le_poissonTridiag {N : ℕ} {y : Fin (N + 2) → ℝ}
    (hy : StrictMono y) (v : Fin N → ℝ) :
    v ⬝ᵥ (localStiffnessMatrix y *ᵥ v) ≤
      (meshMinStep y)⁻¹ * (v ⬝ᵥ (Matrix.poissonTridiag N *ᵥ v)) := by
  rw [dotProduct_poissonTridiag_eq_sum_zeroPad, dotProduct_localStiffnessMatrix_eq_sum_zeroPad hy,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ ↦
    mul_le_mul_of_nonneg_right (inv_anti₀ (meshMinStep_pos hy) (meshMinStep_le y e)) (sq_nonneg _)

private lemma meshMaxStep_pos {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y) :
    0 < meshMaxStep y := (meshMinStep_pos hy).trans_le (meshMinStep_le_meshMaxStep y)

/-- Strict symmetric positive definiteness of `localStiffnessMatrix y` for `StrictMono y`. -/
theorem posDef_localStiffnessMatrix {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y) :
    (localStiffnessMatrix y).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_localStiffnessMatrix y)) fun v hv ↦ ?_
  have hpos : 0 < v ⬝ᵥ (Matrix.poissonTridiag N *ᵥ v) := by
    simpa [star_trivial] using (Matrix.posDef_poissonTridiag N).dotProduct_mulVec_pos hv
  rw [star_trivial]; exact (mul_pos (inv_pos.mpr (meshMaxStep_pos hy)) hpos).trans_le
    (dotProduct_localStiffnessMatrix_ge_poissonTridiag hy v)

/-- Smallest-eigenvalue lower bound for `localStiffnessMatrix y` via `meshMaxStep y`. -/
theorem minEigenvalue_localStiffnessMatrix_ge_poissonTridiag {N : ℕ} [NeZero N]
    {y : Fin (N + 2) → ℝ} (hy : StrictMono y) :
    (meshMaxStep y)⁻¹ * (Matrix.isSymm_poissonTridiag N).minEigenvalue ≤
      (isSymm_localStiffnessMatrix y).minEigenvalue := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  refine (isSymm_localStiffnessMatrix y).le_minEigenvalue_of_forall_dotProduct_le fun v ↦ ?_
  rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left
    ((Matrix.isSymm_poissonTridiag N).minEigenvalue_mul_dotProduct_le v)
    (inv_pos.mpr (meshMaxStep_pos hy)).le).trans
    (dotProduct_localStiffnessMatrix_ge_poissonTridiag hy v)

/-- Smallest-eigenvalue upper bound for `localStiffnessMatrix y` via `meshMinStep y`. -/
theorem minEigenvalue_localStiffnessMatrix_le_poissonTridiag {N : ℕ} [NeZero N]
    {y : Fin (N + 2) → ℝ} (hy : StrictMono y) :
    (isSymm_localStiffnessMatrix y).minEigenvalue ≤
      (meshMinStep y)⁻¹ * (Matrix.isSymm_poissonTridiag N).minEigenvalue := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  obtain ⟨v, hv1, heig⟩ := (Matrix.isSymm_poissonTridiag N).exists_unit_eigenvector_minEigenvalue
  have hlo := (isSymm_localStiffnessMatrix y).minEigenvalue_mul_dotProduct_le v
  have hhi := dotProduct_localStiffnessMatrix_le_poissonTridiag hy v
  rw [hv1, mul_one] at hlo; rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one] at hhi
  exact hlo.trans hhi

/-- Largest-eigenvalue upper bound for `localStiffnessMatrix y` via `meshMinStep y`. -/
theorem maxEigenvalue_localStiffnessMatrix_le_poissonTridiag {N : ℕ} [NeZero N]
    {y : Fin (N + 2) → ℝ} (hy : StrictMono y) :
    (isSymm_localStiffnessMatrix y).maxEigenvalue ≤
      (meshMinStep y)⁻¹ * (Matrix.isSymm_poissonTridiag N).maxEigenvalue := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  refine (isSymm_localStiffnessMatrix y).maxEigenvalue_le_of_forall_le_dotProduct fun v ↦ ?_
  rw [mul_assoc]; exact (dotProduct_localStiffnessMatrix_le_poissonTridiag hy v).trans
    (mul_le_mul_of_nonneg_left
      ((Matrix.isSymm_poissonTridiag N).dotProduct_mulVec_le_maxEigenvalue_mul v)
      (inv_pos.mpr (meshMinStep_pos hy)).le)

/-- Upper bound `4 / meshMinStep y` on the largest eigenvalue of `localStiffnessMatrix y`. -/
theorem maxEigenvalue_localStiffnessMatrix_le_four_div_meshMinStep {N : ℕ} [NeZero N]
    {y : Fin (N + 2) → ℝ} (hy : StrictMono y) :
    (isSymm_localStiffnessMatrix y).maxEigenvalue ≤ 4 / meshMinStep y := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  refine (isSymm_localStiffnessMatrix y).maxEigenvalue_le_of_forall_le_dotProduct fun v ↦ ?_
  exact (dotProduct_localStiffnessMatrix_le_poissonTridiag hy v).trans
    ((mul_le_mul_of_nonneg_left (Matrix.dotProduct_poissonTridiag_le_four_mul N v)
      (inv_pos.mpr (meshMinStep_pos hy)).le).trans_eq (by ring))

/-- Spectral condition number bound for `localStiffnessMatrix y` via `meshStepRatio y`. -/
theorem spectralCond_localStiffnessMatrix_le_stepRatio_mul_poisson {N : ℕ} [NeZero N]
    {y : Fin (N + 2) → ℝ} (hy : StrictMono y) :
    (posDef_localStiffnessMatrix hy).spectralCond ≤
      meshStepRatio y * (Matrix.posDef_poissonTridiag N).spectralCond := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  have hsymP : (Matrix.posDef_poissonTridiag N).isHermitian.isSymm =
      Matrix.isSymm_poissonTridiag N := rfl
  rw [Matrix.PosDef.spectralCond_def, Matrix.PosDef.spectralCond_def,
    show (posDef_localStiffnessMatrix hy).isHermitian.isSymm = isSymm_localStiffnessMatrix y
      from rfl, hsymP]
  refine (div_le_div₀ (mul_nonneg (inv_pos.mpr (meshMinStep_pos hy)).le
      (hsymP ▸ (Matrix.posDef_poissonTridiag N).maxEigenvalue_pos.le))
    (maxEigenvalue_localStiffnessMatrix_le_poissonTridiag hy)
    (mul_pos (inv_pos.mpr (meshMaxStep_pos hy))
      (hsymP ▸ (Matrix.posDef_poissonTridiag N).isSymm_minEigenvalue_pos))
    (minEigenvalue_localStiffnessMatrix_ge_poissonTridiag hy)).trans_eq ?_
  rw [meshStepRatio_def]; field_simp [(meshMinStep_pos hy).ne', (meshMaxStep_pos hy).ne']

/-- Sharp `meshStepRatio y * (N + 1) ^ 2` condition bound for `localStiffnessMatrix y`. -/
theorem spectralCond_localStiffnessMatrix_le_stepRatio_mul_sq {N : ℕ} [NeZero N]
    {y : Fin (N + 2) → ℝ} (hy : StrictMono y) :
    (posDef_localStiffnessMatrix hy).spectralCond ≤ meshStepRatio y * ((N : ℝ) + 1) ^ 2 := by
  have hp : (Matrix.posDef_poissonTridiag N).spectralCond ≤ ((N : ℝ) + 1) ^ 2 := by
    have h1 := Matrix.spectralCond_poissonP1Stiffness_le_one_div_sq N; dsimp only at h1
    have hN : (N : ℝ) + 1 ≠ 0 := by positivity
    rw [Matrix.spectralCond_poissonTridiag_eq N, ← Matrix.spectralCond_poissonP1Stiffness_eq N]
    exact h1.trans_eq (by field_simp [hN])
  exact (spectralCond_localStiffnessMatrix_le_stepRatio_mul_poisson hy).trans
    (mul_le_mul_of_nonneg_left hp (zero_le_one.trans (one_le_meshStepRatio hy)))

/-- Local-branch condition bound `(h_max / h_min) ^ 2 * (N + 1) ^ 2`. -/
theorem spectralCond_localStiffnessMatrix_le_stepRatio_sq_mul_sq {N : ℕ} [NeZero N]
    {y : Fin (N + 2) → ℝ} (hy : StrictMono y) :
    (posDef_localStiffnessMatrix hy).spectralCond ≤ meshStepRatio y ^ 2 * ((N : ℝ) + 1) ^ 2 :=
  (spectralCond_localStiffnessMatrix_le_stepRatio_mul_sq hy).trans
    (mul_le_mul_of_nonneg_right (by nlinarith [one_le_meshStepRatio hy]) (sq_nonneg _))

private lemma minEigenvalue_congr {I : Type*} [Fintype I] {A B : Matrix I I ℝ}
    (hAB : A = B) (hA : A.IsSymm) (hB : B.IsSymm) : hA.minEigenvalue = hB.minEigenvalue := by
  subst hAB; rfl
private lemma spectralCond_congr {I : Type*} [Fintype I] {A B : Matrix I I ℝ}
    (hAB : A = B) (hA : A.PosDef) (hB : B.PosDef) : hA.spectralCond = hB.spectralCond := by
  subst hAB; rfl

/-- Uniform-mesh identity `localStiffnessMatrix (uniformKnots a b N) = (b - a)⁻¹ • ...`. -/
theorem localStiffnessMatrix_uniformKnots {a b : ℝ} (hab : a < b) (N : ℕ) :
    localStiffnessMatrix (FreeKnotSpline.uniformKnots a b N) =
      (b - a)⁻¹ • Matrix.poissonP1Stiffness N := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'; have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  ext j k
  rw [localStiffnessMatrix_eq_tridiag (FreeKnotSpline.strictMono_uniformKnots hab N) j k,
    Matrix.smul_apply, smul_eq_mul, Matrix.poissonP1Stiffness_apply, Matrix.poissonTridiag_apply,
    meshStep_uniformKnots, meshStep_uniformKnots]
  by_cases hjk : j = k; · subst hjk; simp; field_simp [hba, hN]; ring
  have hjkv : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
  by_cases h1 : j.val + 1 = k.val; · simp [hjk, hjkv, h1]; field_simp [hba, hN]; ring
  by_cases h2 : k.val + 1 = j.val <;> simp [hjk, hjkv, h1, h2]; field_simp [hba, hN]; ring

/-- Exact spectral condition number of `localStiffnessMatrix` on `uniformKnots a b N`. -/
theorem spectralCond_localStiffnessMatrix_uniformKnots {a b : ℝ} (hab : a < b) (N : ℕ)
    [NeZero N] :
    (posDef_localStiffnessMatrix (FreeKnotSpline.strictMono_uniformKnots hab N)).spectralCond =
      (Real.cos (Real.pi / (2 * ((N : ℝ) + 1))) /
        Real.sin (Real.pi / (2 * ((N : ℝ) + 1)))) ^ 2 := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  have hs : 0 < (b - a)⁻¹ := inv_pos.mpr (sub_pos.mpr hab)
  rw [spectralCond_congr (localStiffnessMatrix_uniformKnots hab N) _
      ((Matrix.posDef_poissonP1Stiffness N).smul hs),
    Matrix.PosDef.spectralCond_smul (Matrix.posDef_poissonP1Stiffness N) hs,
    Matrix.spectralCond_poissonP1Stiffness_eq N]

/-- Exact smallest eigenvalue of `localStiffnessMatrix` on `uniformKnots a b N`. -/
theorem minEigenvalue_localStiffnessMatrix_uniformKnots {a b : ℝ} (hab : a < b) (N : ℕ)
    [NeZero N] :
    (isSymm_localStiffnessMatrix (FreeKnotSpline.uniformKnots a b N)).minEigenvalue =
      (b - a)⁻¹ * ((N : ℝ) + 1) * (4 * Real.sin (Real.pi / (2 * ((N : ℝ) + 1))) ^ 2) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  have hsmul : localStiffnessMatrix (FreeKnotSpline.uniformKnots a b N) =
      ((b - a)⁻¹ * ((N : ℝ) + 1)) • Matrix.poissonTridiag N := by
    rw [localStiffnessMatrix_uniformKnots hab N, Matrix.poissonP1Stiffness_def, smul_smul]
  rw [minEigenvalue_congr hsmul _ ((Matrix.isSymm_poissonTridiag N).smul _),
    (Matrix.isSymm_poissonTridiag N).minEigenvalue_smul
      (mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hab).le) (by positivity)),
    Matrix.minEigenvalue_poissonTridiag N]

/-! ### 2. Smallest Eigenvalue `Θ(m⁻¹) = Θ(h_max)` on `boundaryGradedMesh` -/

private lemma telescope_fin_prefix {N : ℕ} (f : Fin (N + 2) → ℝ) :
    ∀ (k : ℕ) (hk : k < N + 2),
      (∑ r : Fin k, (f ⟨r.val + 1, by omega⟩ - f ⟨r.val, by omega⟩)) = f ⟨k, hk⟩ - f 0
  | 0, _ => by simp
  | k + 1, hk => by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [telescope_fin_prefix f k (by omega)]; ring

/-- Nodal discrete Cauchy–Schwarz bound `v j ^ 2 ≤ (b - a) * (v ⬝ᵥ (S₀ *ᵥ v))` on `[a, b]`. -/
theorem sq_apply_le_diam_mul_dotProduct_localStiffnessMatrix {N : ℕ} {a b : ℝ}
    {y : Fin (N + 2) → ℝ} (hy : Order.IsStrictIntervalSubdivision y a b) (v : Fin N → ℝ)
    (j : Fin N) : v j ^ 2 ≤ (b - a) * (v ⬝ᵥ (localStiffnessMatrix y *ᵥ v)) := by
  let w := zeroPadInterior v; have hj_lt : j.val + 1 < N + 2 := by omega
  have hvj : v j = ∑ r : Fin (j.val + 1), (w ⟨r.val + 1, by omega⟩ - w ⟨r.val, by omega⟩) := by
    rw [telescope_fin_prefix w (j.val + 1) hj_lt]; dsimp only [w]
    rw [show (⟨j.val + 1, hj_lt⟩ : Fin (N + 2)) = j.succ.castSucc from Fin.ext rfl,
      zeroPadInterior_interior, zeroPadInterior_zero, sub_zero]
  let g : Fin (N + 1) → ℝ := fun e ↦ (meshStep y e)⁻¹ * (w e.castSucc - w e.succ) ^ 2
  have hg_nn : ∀ e : Fin (N + 1), 0 ≤ g e := fun e ↦
    mul_nonneg (inv_nonneg.mpr (meshStep_pos hy.strictMono e).le) (sq_nonneg _)
  have hcs : (∑ r : Fin (j.val + 1), (w ⟨r.val + 1, by omega⟩ - w ⟨r.val, by omega⟩)) ^ 2 ≤
      (∑ r : Fin (j.val + 1), meshStep y ⟨r.val, by omega⟩) *
        (∑ r : Fin (j.val + 1), g ⟨r.val, by omega⟩) := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun _ _ ↦ (meshStep_pos hy.strictMono _).le) (fun _ _ ↦ hg_nn _) fun r _ ↦ ?_
    dsimp only [g]; have hpos := (meshStep_pos hy.strictMono ⟨r.val, by omega⟩).ne'
    rw [show (⟨r.val, by omega⟩ : Fin (N + 1)).castSucc = ⟨r.val, by omega⟩ from Fin.ext rfl,
      show (⟨r.val, by omega⟩ : Fin (N + 1)).succ = ⟨r.val + 1, by omega⟩ from Fin.ext rfl]
    exact le_of_eq (by field_simp [hpos]; ring)
  have hstep_sum : (∑ r : Fin (j.val + 1), meshStep y ⟨r.val, by omega⟩) ≤ b - a := by
    have heq : (∑ r : Fin (j.val + 1), meshStep y ⟨r.val, by omega⟩) =
        y ⟨j.val + 1, hj_lt⟩ - y 0 := by
      simp_rw [meshStep_apply]; exact telescope_fin_prefix y (j.val + 1) hj_lt
    rw [heq, hy.isIntervalSubdivision.apply_zero, ← hy.isIntervalSubdivision.apply_last]
    exact sub_le_sub_right (hy.strictMono.monotone (Fin.le_last _)) _
  let emb : Fin (j.val + 1) ↪ Fin (N + 1) :=
    ⟨fun r ↦ ⟨r.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hg_sum : (∑ r : Fin (j.val + 1), g ⟨r.val, by omega⟩) ≤
      v ⬝ᵥ (localStiffnessMatrix y *ᵥ v) := by
    rw [dotProduct_localStiffnessMatrix_eq_sum_zeroPad hy.strictMono v]
    exact (le_of_eq (Finset.sum_map Finset.univ emb g).symm).trans
      (Finset.sum_le_univ_sum_of_nonneg hg_nn)
  rw [hvj]; exact hcs.trans (mul_le_mul hstep_sum hg_sum (Finset.sum_nonneg fun _ _ ↦ hg_nn _)
    (sub_nonneg.mpr (hy.lt_of_pos (Nat.succ_pos N)).le))

/-- Discrete Poincaré bound `((b - a) * N)⁻¹ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S₀ *ᵥ v)` on `[a, b]`. -/
theorem dotProduct_localStiffnessMatrix_ge {N : ℕ} [NeZero N] {a b : ℝ} {y : Fin (N + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) (v : Fin N → ℝ) :
    ((b - a) * (N : ℝ))⁻¹ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (localStiffnessMatrix y *ᵥ v) := by
  have hc_pos : 0 < (b - a) * (N : ℝ) :=
    mul_pos (sub_pos.mpr (hy.lt_of_pos (Nat.succ_pos N))) (Nat.cast_pos.mpr (NeZero.pos N))
  refine (inv_mul_le_iff₀ hc_pos).mpr ?_
  calc v ⬝ᵥ v = ∑ j : Fin N, v j ^ 2 := by simp [dotProduct, sq]
    _ ≤ ∑ _j : Fin N, (b - a) * (v ⬝ᵥ (localStiffnessMatrix y *ᵥ v)) :=
        Finset.sum_le_sum fun j _ ↦ sq_apply_le_diam_mul_dotProduct_localStiffnessMatrix hy v j
    _ = ((b - a) * (N : ℝ)) * (v ⬝ᵥ (localStiffnessMatrix y *ᵥ v)) := by simp; ring

/-- General smallest-eigenvalue lower bound `((b - a) * N)⁻¹ ≤ λ_min(S₀)` on `[a, b]`. -/
theorem minEigenvalue_localStiffnessMatrix_ge {N : ℕ} [NeZero N] {a b : ℝ} {y : Fin (N + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) :
    ((b - a) * (N : ℝ))⁻¹ ≤ (isSymm_localStiffnessMatrix y).minEigenvalue := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  exact (isSymm_localStiffnessMatrix y).le_minEigenvalue_of_forall_dotProduct_le
    (dotProduct_localStiffnessMatrix_ge hy)

private lemma isStrictIntervalSubdivision_comp_cast {N M : ℕ} (h : N + 2 = M + 1) {a b : ℝ}
    {y : Fin (M + 1) → ℝ} (hy : Order.IsStrictIntervalSubdivision y a b) :
    Order.IsStrictIntervalSubdivision (y ∘ Fin.cast h) a b := by
  rw [Order.isStrictIntervalSubdivision_iff] at hy ⊢
  refine ⟨fun i j hij ↦ hy.1 (Fin.lt_def.mpr (Fin.lt_def.mp hij)), hy.2.1, ?_⟩
  rw [Function.comp_apply, show Fin.cast h (Fin.last (N + 1)) = Fin.last M from
    Fin.ext (by simp only [Fin.val_cast, Fin.val_last]; omega), hy.2.2]
private lemma mul_meshMinStep_boundaryGradedMesh {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m)
    {γ : ℝ} (hγ : 1 ≤ γ) : (m : ℝ) ^ (γ - 1) * meshMinStep
      (boundaryGradedMesh a b m γ ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)) =
      (b - a) / (2 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [meshMinStep_boundaryGradedMesh hab hm hγ, Real.rpow_sub_one hm_pos.ne', one_div,
    Real.inv_rpow hm_pos.le]
  field_simp [hm_pos.ne', (Real.rpow_pos_of_pos hm_pos γ).ne']

/-- Lower bound `(b - a) / (2 * m) ≤ meshMaxStep` on `boundaryGradedMesh`. -/
theorem meshMaxStep_boundaryGradedMesh_ge {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m)
    {γ : ℝ} (hγ : 1 ≤ γ) : (b - a) / (2 * (m : ℝ)) ≤ meshMaxStep
      (boundaryGradedMesh a b m γ ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)) := by
  have hhy := (isStrictIntervalSubdivision_comp_cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)
    (isStrictIntervalSubdivision_boundaryGradedMesh hab hm (by linarith))).strictMono
  rw [← mul_meshMinStep_boundaryGradedMesh hab hm hγ, show meshMaxStep _ =
    meshStepRatio _ * meshMinStep _ by
    rw [meshStepRatio_def, div_mul_cancel₀ _ (meshMinStep_pos hhy).ne']]
  exact mul_le_mul_of_nonneg_right (rpow_sub_one_le_meshStepRatio_boundaryGradedMesh hab hm hγ)
    (meshMinStep_pos hhy).le

/-- Upper bound `meshMaxStep ≤ γ * (b - a) / (2 * m)` on `boundaryGradedMesh`. -/
theorem meshMaxStep_boundaryGradedMesh_le {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m)
    {γ : ℝ} (hγ : 1 ≤ γ) : meshMaxStep
      (boundaryGradedMesh a b m γ ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)) ≤
      γ * (b - a) / (2 * (m : ℝ)) := by
  have hhy := (isStrictIntervalSubdivision_comp_cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)
    (isStrictIntervalSubdivision_boundaryGradedMesh hab hm (by linarith))).strictMono
  rw [show γ * (b - a) / (2 * (m : ℝ)) = γ * ((b - a) / (2 * (m : ℝ))) by ring,
    ← mul_meshMinStep_boundaryGradedMesh hab hm hγ, ← mul_assoc, show meshMaxStep _ =
      meshStepRatio _ * meshMinStep _ by
      rw [meshStepRatio_def, div_mul_cancel₀ _ (meshMinStep_pos hhy).ne']]
  exact mul_le_mul_of_nonneg_right (meshStepRatio_boundaryGradedMesh_le hab hm hγ)
    (meshMinStep_pos hhy).le

/-- Lower bound `((b - a) * (2 * m))⁻¹ ≤ λ_min(S₀)`. -/
theorem minEigenvalue_localStiffnessMatrix_boundaryGradedMesh_ge {a b : ℝ} (hab : a < b) {m : ℕ}
    (hm : 0 < m) {γ : ℝ} (hγ : 1 ≤ γ) : ((b - a) * (2 * (m : ℝ)))⁻¹ ≤
      (isSymm_localStiffnessMatrix (boundaryGradedMesh a b m γ ∘
        Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1))).minEigenvalue := by
  have : NeZero (2 * m - 1) := ⟨by omega⟩
  have hy := isStrictIntervalSubdivision_comp_cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)
    (isStrictIntervalSubdivision_boundaryGradedMesh hab hm (by linarith))
  have hle : ((2 * m - 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; linarith
  have hpos : 0 < (b - a) * ((2 * m - 1 : ℕ) : ℝ) :=
    mul_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (by omega))
  exact (inv_anti₀ hpos (mul_le_mul_of_nonneg_left hle (sub_pos.mpr hab).le)).trans
    (minEigenvalue_localStiffnessMatrix_ge hy)

/-- Step-size lower bound `meshMaxStep y / (γ * (b - a) ^ 2) ≤ λ_min(S₀)`. -/
theorem meshMaxStep_div_le_minEigenvalue_localStiffnessMatrix_boundaryGradedMesh {a b : ℝ}
    (hab : a < b) {m : ℕ} (hm : 0 < m) {γ : ℝ} (hγ : 1 ≤ γ) :
    meshMaxStep (boundaryGradedMesh a b m γ ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)) /
        (γ * (b - a) ^ 2) ≤
      (isSymm_localStiffnessMatrix (boundaryGradedMesh a b m γ ∘
        Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1))).minEigenvalue := by
  have hba : 0 < b - a := sub_pos.mpr hab; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ((div_le_div_iff_of_pos_right (by positivity : 0 < γ * (b - a) ^ 2)).mpr
    (meshMaxStep_boundaryGradedMesh_le hab hm hγ)).trans ?_
  rw [show (γ * (b - a) / (2 * (m : ℝ))) / (γ * (b - a) ^ 2) = ((b - a) * (2 * (m : ℝ)))⁻¹ by
    field_simp [hba.ne', hm_pos.ne', (by linarith : γ ≠ 0)]]
  exact minEigenvalue_localStiffnessMatrix_boundaryGradedMesh_ge hab hm hγ

private lemma sq_tent_sub_le {a b x₁ x₂ : ℝ} (hle : x₁ ≤ x₂) :
    (min (x₁ - a) (b - x₁) - min (x₂ - a) (b - x₂)) ^ 2 ≤ (x₂ - x₁) ^ 2 := by
  have h1 : min (x₁ - a) (b - x₁) - min (x₂ - a) (b - x₂) ≤ x₂ - x₁ := by
    rcases min_cases (x₂ - a) (b - x₂) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      linarith [min_le_left (x₁ - a) (b - x₁), min_le_right (x₁ - a) (b - x₁)]
  have h2 : -(x₂ - x₁) ≤ min (x₁ - a) (b - x₁) - min (x₂ - a) (b - x₂) := by
    rcases min_cases (x₁ - a) (b - x₁) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      linarith [min_le_left (x₂ - a) (b - x₂), min_le_right (x₂ - a) (b - x₂)]
  exact sq_le_sq.mpr (by rw [abs_le, abs_of_nonneg (sub_nonneg.mpr hle)]; exact ⟨h2, h1⟩)

/-- Upper bound `λ_min(S₀) ≤ (8 * 4 ^ γ / (b - a)) * m⁻¹`. -/
theorem minEigenvalue_localStiffnessMatrix_boundaryGradedMesh_le {a b : ℝ} (hab : a < b)
    {m : ℕ} (hm : 0 < m) {γ : ℝ} (hγ : 1 ≤ γ) :
    (isSymm_localStiffnessMatrix (boundaryGradedMesh a b m γ ∘
        Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1))).minEigenvalue ≤
      (8 * (4 : ℝ) ^ γ / (b - a)) * (m : ℝ)⁻¹ := by
  let hcast : 2 * m - 1 + 2 = 2 * m + 1 := by omega
  let y : Fin (2 * m - 1 + 2) → ℝ := boundaryGradedMesh a b m γ ∘ Fin.cast hcast
  have hy : Order.IsStrictIntervalSubdivision y a b := isStrictIntervalSubdivision_comp_cast hcast
    (isStrictIntervalSubdivision_boundaryGradedMesh hab hm (by linarith))
  have hba : 0 < b - a := sub_pos.mpr hab; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let u : Fin (2 * m - 1) → ℝ := fun j ↦ min (y j.succ.castSucc - a) (b - y j.succ.castSucc)
  have hw_eq (i : Fin (2 * m - 1 + 2)) : zeroPadInterior u i = min (y i - a) (b - y i) := by
    by_cases h0 : i.val = 0
    · rw [show i = 0 from Fin.ext h0, zeroPadInterior_zero, hy.isIntervalSubdivision.apply_zero,
        sub_self, min_eq_left hba.le]
    by_cases hl : i.val = 2 * m - 1 + 1
    · rw [show i = Fin.last (2 * m - 1 + 1) from Fin.ext (by simp [hl]), zeroPadInterior_last,
        hy.isIntervalSubdivision.apply_last, sub_self, min_eq_right hba.le]
    let j : Fin (2 * m - 1) := ⟨i.val - 1, by omega⟩
    rw [show i = j.succ.castSucc from Fin.ext (by simp [j]; omega), zeroPadInterior_interior]
  have hquad_le : u ⬝ᵥ (localStiffnessMatrix y *ᵥ u) ≤ b - a := by
    rw [dotProduct_localStiffnessMatrix_eq_sum_zeroPad hy.strictMono u,
      ← sum_meshStep hy.isIntervalSubdivision]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hstep := meshStep_pos hy.strictMono e; rw [hw_eq, hw_eq]
    exact (mul_le_mul_of_nonneg_left (sq_tent_sub_le (hy.strictMono e.castSucc_lt_succ).le)
      (inv_pos.mpr hstep).le).trans_eq (by rw [← meshStep_apply]; field_simp [hstep.ne'])
  let emb : Fin ((m + 1) / 2) ↪ Fin (2 * m - 1) := ⟨fun r ↦ ⟨m - 1 - r.val, by omega⟩,
    fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let c₀ : ℝ := ((b - a) / 2) * (1 / 2 : ℝ) ^ γ
  have hc₀_pos : 0 < c₀ := mul_pos (half_pos hba) (Real.rpow_pos_of_pos (by norm_num) γ)
  have hu_ge (r : Fin ((m + 1) / 2)) : c₀ ^ 2 ≤ u (emb r) ^ 2 := by
    let k : Fin (2 * m + 1) := Fin.cast hcast (emb r).succ.castSucc
    have hk_val : k.val = m - r.val := by have := r.isLt; change (m - 1 - r.val) + 1 = _; omega
    have hk_le : k.val ≤ m := by omega
    have hy_val : y (emb r).succ.castSucc = a + ((b - a) / 2) * ((k.val : ℝ) / m) ^ γ := by
      change boundaryGradedMesh a b m γ k = _
      rcases eq_or_lt_of_le hk_le with hkeq | hklt
      · rw [hkeq, div_self hm_pos.ne', Real.one_rpow, show k = ⟨m, by omega⟩ from Fin.ext hkeq,
          boundaryGradedMesh_midpoint a b hm γ]; ring
      · exact boundaryGradedMesh_of_lt a b γ hklt
    have hrat_le : (k.val : ℝ) / m ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr hk_le)
    have hrat_ge : (1 / 2 : ℝ) ≤ (k.val : ℝ) / m := by
      have : (m : ℝ) ≤ 2 * (k.val : ℝ) := by exact_mod_cast (by have := r.isLt; omega)
      exact (le_div_iff₀ hm_pos).mpr (by linarith)
    have hrpow_le : ((k.val : ℝ) / m) ^ γ ≤ 1 := by
      simpa [Real.one_rpow] using Real.rpow_le_rpow (by linarith) hrat_le (by linarith)
    have hrpow_ge : (1 / 2 : ℝ) ^ γ ≤ ((k.val : ℝ) / m) ^ γ :=
      Real.rpow_le_rpow (by norm_num) hrat_ge (by linarith)
    rw [show u (emb r) = ((b - a) / 2) * ((k.val : ℝ) / m) ^ γ by
      dsimp only [u]; rw [hy_val, min_eq_left (by nlinarith [hrpow_le])]; ring]
    exact pow_le_pow_left₀ hc₀_pos.le (mul_le_mul_of_nonneg_left hrpow_ge (half_pos hba).le) 2
  have hnorm_ge : ((m : ℝ) / 2) * c₀ ^ 2 ≤ u ⬝ᵥ u := by
    have hcard : (m : ℝ) / 2 ≤ (((m + 1) / 2 : ℕ) : ℝ) := by
      have : (m : ℝ) ≤ 2 * (((m + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      linarith
    calc ((m : ℝ) / 2) * c₀ ^ 2
        ≤ (((m + 1) / 2 : ℕ) : ℝ) * c₀ ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = ∑ _r : Fin ((m + 1) / 2), c₀ ^ 2 := by simp
      _ ≤ ∑ r : Fin ((m + 1) / 2), u (emb r) ^ 2 := Finset.sum_le_sum fun r _ ↦ hu_ge r
      _ = ∑ j ∈ Finset.univ.map emb, u j ^ 2 := (Finset.sum_map _ emb fun j ↦ u j ^ 2).symm
      _ ≤ ∑ j : Fin (2 * m - 1), u j ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = u ⬝ᵥ u := by simp [dotProduct, sq]
  have hray := ((isSymm_localStiffnessMatrix y).minEigenvalue_mul_dotProduct_le u).trans hquad_le
  have hc₀_sq : c₀ ^ 2 = (b - a) ^ 2 / (4 * (4 : ℝ) ^ γ) := by
    have h24 : ((1 / 2 : ℝ) ^ γ) ^ 2 = ((4 : ℝ) ^ γ)⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num), mul_comm γ,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
      norm_num; rw [one_div, Real.inv_rpow (by norm_num)]
    dsimp only [c₀]; rw [mul_pow, h24]; ring
  have hpos_eig : 0 ≤ (isSymm_localStiffnessMatrix y).minEigenvalue := by
    have : Nonempty (Fin (2 * m - 1)) := Fin.pos_iff_nonempty.mp (by omega)
    exact (posDef_localStiffnessMatrix hy.strictMono).isSymm_minEigenvalue_pos.le
  have hmul := (mul_le_mul_of_nonneg_left hnorm_ge hpos_eig).trans hray; rw [hc₀_sq] at hmul
  refine ((le_div_iff₀ (by positivity)).mpr hmul).trans_eq ?_
  field_simp [hba.ne', hm_pos.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) γ).ne']; ring

/-- Step-size upper bound `λ_min(S₀) ≤ (16 * 4 ^ γ / (b - a) ^ 2) * meshMaxStep y`. -/
theorem minEigenvalue_localStiffnessMatrix_boundaryGradedMesh_le_mul_meshMaxStep {a b : ℝ}
    (hab : a < b) {m : ℕ} (hm : 0 < m) {γ : ℝ} (hγ : 1 ≤ γ) :
    (isSymm_localStiffnessMatrix (boundaryGradedMesh a b m γ ∘
        Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1))).minEigenvalue ≤
      (16 * (4 : ℝ) ^ γ / (b - a) ^ 2) * meshMaxStep
        (boundaryGradedMesh a b m γ ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)) := by
  have hba : 0 < b - a := sub_pos.mpr hab; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hinv : (m : ℝ)⁻¹ ≤ (2 / (b - a)) * meshMaxStep
      (boundaryGradedMesh a b m γ ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)) := by
    rw [inv_eq_one_div, div_le_iff₀ hm_pos]
    have hmul := mul_le_mul_of_nonneg_left (meshMaxStep_boundaryGradedMesh_ge hab hm hγ)
      (by positivity : 0 ≤ (2 / (b - a)) * (m : ℝ))
    field_simp [hba.ne', hm_pos.ne'] at hmul ⊢; linarith
  exact (minEigenvalue_localStiffnessMatrix_boundaryGradedMesh_le hab hm hγ).trans
    ((mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by field_simp [hba.ne']; ring))

/-! ### 3. Predicted Nonlocal Conditioning Bound Functions and Mesh Specializations -/

/-- Uniform conditioning bound `min (nElem ^ α * δ ^ (α - 2)) (nElem ^ 2)`. -/
def uniformCondBound (nElem : ℕ) (δ α : ℝ) : ℝ :=
  min ((nElem : ℝ) ^ α * δ ^ (α - 2)) ((nElem : ℝ) ^ 2)
/-- Definitional expansion of `uniformCondBound`. -/
theorem uniformCondBound_def : uniformCondBound = fun (nElem : ℕ) (δ α : ℝ) ↦
    min ((nElem : ℝ) ^ α * δ ^ (α - 2)) ((nElem : ℝ) ^ 2) := by rfl
/-- Evaluation formula for `uniformCondBound`. -/
@[simp, grind =] theorem uniformCondBound_apply (nElem : ℕ) (δ α : ℝ) :
    uniformCondBound nElem δ α = min ((nElem : ℝ) ^ α * δ ^ (α - 2)) ((nElem : ℝ) ^ 2) := by rfl

/-- Nonlocal branch `(h_max / h_min) ^ (α - 1) * (N + 1) ^ α * δ ^ (α - 2)` of `\label{cond1}`. -/
def nonuniformNonlocalBranch {N : ℕ} (y : Fin (N + 2) → ℝ) (δ α : ℝ) : ℝ :=
  meshStepRatio y ^ (α - 1) * ((N : ℝ) + 1) ^ α * δ ^ (α - 2)
/-- Definitional expansion of `nonuniformNonlocalBranch`. -/
theorem nonuniformNonlocalBranch_def {N : ℕ} (y : Fin (N + 2) → ℝ) : nonuniformNonlocalBranch y =
    fun δ α ↦ meshStepRatio y ^ (α - 1) * ((N : ℝ) + 1) ^ α * δ ^ (α - 2) := by rfl
/-- Evaluation formula for `nonuniformNonlocalBranch`. -/
@[simp, grind =] theorem nonuniformNonlocalBranch_apply {N : ℕ} (y : Fin (N + 2) → ℝ) (δ α : ℝ) :
    nonuniformNonlocalBranch y δ α =
      meshStepRatio y ^ (α - 1) * ((N : ℝ) + 1) ^ α * δ ^ (α - 2) := by rfl

/-- Local branch `(h_max / h_min) ^ 2 * (N + 1) ^ 2` of `\label{cond1}`. -/
def nonuniformLocalBranch {N : ℕ} (y : Fin (N + 2) → ℝ) : ℝ :=
  meshStepRatio y ^ 2 * ((N : ℝ) + 1) ^ 2
/-- Definitional expansion of `nonuniformLocalBranch`. -/
theorem nonuniformLocalBranch_def {N : ℕ} :
    @nonuniformLocalBranch N = fun y ↦ meshStepRatio y ^ 2 * ((N : ℝ) + 1) ^ 2 := by rfl
/-- Evaluation formula for `nonuniformLocalBranch`. -/
@[simp, grind =] theorem nonuniformLocalBranch_apply {N : ℕ} (y : Fin (N + 2) → ℝ) :
    nonuniformLocalBranch y = meshStepRatio y ^ 2 * ((N : ℝ) + 1) ^ 2 := by rfl

/-- Predicted nonuniform conditioning bound. -/
def nonuniformCondBound {N : ℕ} (y : Fin (N + 2) → ℝ) (δ α : ℝ) : ℝ :=
  min (nonuniformNonlocalBranch y δ α) (nonuniformLocalBranch y)
/-- Definitional expansion of `nonuniformCondBound`. -/
theorem nonuniformCondBound_def {N : ℕ} (y : Fin (N + 2) → ℝ) : nonuniformCondBound y =
    fun δ α ↦ min (nonuniformNonlocalBranch y δ α) (nonuniformLocalBranch y) := by rfl
/-- Evaluation formula for `nonuniformCondBound`. -/
@[simp, grind =] theorem nonuniformCondBound_apply {N : ℕ} (y : Fin (N + 2) → ℝ) (δ α : ℝ) :
    nonuniformCondBound y δ α =
      min (nonuniformNonlocalBranch y δ α) (nonuniformLocalBranch y) := by rfl

/-- `localStiffnessMatrix y` has condition number bounded by `nonuniformLocalBranch y`. -/
theorem spectralCond_localStiffnessMatrix_le_nonuniformLocalBranch {N : ℕ} [NeZero N]
    {y : Fin (N + 2) → ℝ} (hy : StrictMono y) :
    (posDef_localStiffnessMatrix hy).spectralCond ≤ nonuniformLocalBranch y := by
  rw [nonuniformLocalBranch_apply]
  exact spectralCond_localStiffnessMatrix_le_stepRatio_sq_mul_sq hy

/-- Uniform-step reduction `nonuniformCondBound y δ α = uniformCondBound (N + 1) δ α`. -/
theorem nonuniformCondBound_of_meshMaxStep_eq {N : ℕ} {y : Fin (N + 2) → ℝ}
    (hpos : 0 < meshMinStep y) (heq : meshMaxStep y = meshMinStep y) (δ α : ℝ) :
    nonuniformCondBound y δ α = uniformCondBound (N + 1) δ α := by
  have hrat : meshStepRatio y = 1 := by rw [meshStepRatio_def, heq, div_self hpos.ne']
  simp [hrat, Real.one_rpow, Nat.cast_add, Nat.cast_one]

/-- Uniform-mesh reduction of `nonuniformCondBound` on `FreeKnotSpline.uniformKnots a b N`. -/
theorem nonuniformCondBound_uniformKnots {a b : ℝ} (hab : a < b) (N : ℕ) (δ α : ℝ) :
    nonuniformCondBound (FreeKnotSpline.uniformKnots a b N) δ α = uniformCondBound (N + 1) δ α :=
  nonuniformCondBound_of_meshMaxStep_eq
    (meshMinStep_pos (FreeKnotSpline.strictMono_uniformKnots hab N))
    (by rw [meshMaxStep_uniformKnots, meshMinStep_uniformKnots]) δ α

/-- Small-horizon local-regime crossover for `uniformCondBound` (`0 < δ`, `α < 2`). -/
theorem uniformCondBound_eq_sq_iff {nElem : ℕ} (hn : 0 < nElem) {δ α : ℝ} (hδ : 0 < δ)
    (hα : α < 2) : uniformCondBound nElem δ α = (nElem : ℝ) ^ 2 ↔ δ ≤ (nElem : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < nElem := Nat.cast_pos.mpr hn; have hexp : 0 < 2 - α := by linarith
  have hfactor : (nElem : ℝ) ^ α * δ ^ (α - 2) =
      (nElem : ℝ) ^ 2 * ((nElem : ℝ) * δ) ^ (α - 2) := by
    rw [Real.mul_rpow hn_pos.le hδ.le, ← mul_assoc, ← Real.rpow_natCast _ 2,
      ← Real.rpow_add hn_pos]; simp
  have hr1 : ((nElem : ℝ) * δ) ^ (2 - α) ≤ 1 ↔ (nElem : ℝ) * δ ≤ 1 := by
    simpa [Real.one_rpow] using
      Real.rpow_le_rpow_iff (mul_nonneg hn_pos.le hδ.le) zero_le_one hexp
  rw [uniformCondBound_apply, min_eq_right_iff, hfactor,
    le_mul_iff_one_le_right (sq_pos_of_pos hn_pos), show α - 2 = -(2 - α) by ring,
    Real.rpow_neg (mul_nonneg hn_pos.le hδ.le),
    one_le_inv₀ (Real.rpow_pos_of_pos (mul_pos hn_pos hδ) _), hr1, ← le_inv_mul_iff₀ hn_pos,
    mul_one]

/-- Small-horizon local-regime crossover for `nonuniformCondBound` (`0 < δ`, `α < 2`). -/
theorem nonuniformCondBound_eq_localBranch_iff {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    {δ α : ℝ} (hδ : 0 < δ) (hα : α < 2) :
    nonuniformCondBound y δ α = nonuniformLocalBranch y ↔
      δ ≤ (meshStepRatio y ^ ((3 - α) / (2 - α)) * ((N : ℝ) + 1))⁻¹ := by
  let R := meshStepRatio y; let M : ℝ := (N : ℝ) + 1; let B := R ^ ((3 - α) / (2 - α)) * M
  have hR_pos : 0 < R := zero_lt_one.trans_le (one_le_meshStepRatio hy)
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hexp : 0 < 2 - α := by linarith
  have hB_pos : 0 < B := mul_pos (Real.rpow_pos_of_pos hR_pos _) hM_pos
  have hRB : B ^ (α - 2) = R ^ (α - 3) * M ^ (α - 2) := by
    dsimp only [B]; rw [Real.mul_rpow (Real.rpow_nonneg hR_pos.le _) hM_pos.le,
      ← Real.rpow_mul hR_pos.le,
      show (3 - α) / (2 - α) * (α - 2) = α - 3 by field_simp [hexp.ne']; ring]
  have hbranch : nonuniformNonlocalBranch y δ α =
      nonuniformLocalBranch y * (B * δ) ^ (α - 2) := by
    rw [nonuniformNonlocalBranch_apply, nonuniformLocalBranch_apply,
      Real.mul_rpow hB_pos.le hδ.le, hRB]
    have hR2 : R ^ 2 * R ^ (α - 3) = R ^ (α - 1) := by
      rw [← Real.rpow_natCast R 2, ← Real.rpow_add hR_pos]; congr 1; norm_num; ring
    have hM2 : M ^ 2 * M ^ (α - 2) = M ^ α := by
      rw [← Real.rpow_natCast M 2, ← Real.rpow_add hM_pos]; congr 1; norm_num
    rw [← hR2, ← hM2]; ring
  have hloc_pos : 0 < nonuniformLocalBranch y := by
    rw [nonuniformLocalBranch_apply]; exact mul_pos (sq_pos_of_pos hR_pos) (sq_pos_of_pos hM_pos)
  have hr1 : (B * δ) ^ (2 - α) ≤ 1 ↔ B * δ ≤ 1 := by
    simpa [Real.one_rpow] using
      Real.rpow_le_rpow_iff (mul_nonneg hB_pos.le hδ.le) zero_le_one hexp
  rw [nonuniformCondBound_apply, min_eq_right_iff, hbranch, le_mul_iff_one_le_right hloc_pos,
    show α - 2 = -(2 - α) by ring, Real.rpow_neg (mul_nonneg hB_pos.le hδ.le),
    one_le_inv₀ (Real.rpow_pos_of_pos (mul_pos hB_pos hδ) _), hr1, ← le_inv_mul_iff₀ hB_pos,
    mul_one]

/-- As `δ → 0⁺`, `nonuniformCondBound y δ α` eventually equals `nonuniformLocalBranch y`. -/
theorem eventually_nonuniformCondBound_eq_localBranch {N : ℕ} {y : Fin (N + 2) → ℝ}
    (hy : StrictMono y) {α : ℝ} (hα : α < 2) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), nonuniformCondBound y δ α = nonuniformLocalBranch y := by
  have hR_pos : 0 < meshStepRatio y := zero_lt_one.trans_le (one_le_meshStepRatio hy)
  have hδ₀ : 0 < (meshStepRatio y ^ ((3 - α) / (2 - α)) * ((N : ℝ) + 1))⁻¹ :=
    inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos hR_pos _) (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  exact (nonuniformCondBound_eq_localBranch_iff hy hδ.1 hα).mpr hδ.2.le

private lemma cast_two_mul_sub_one_add_one {m : ℕ} (hm : 0 < m) :
    ((2 * m - 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) := by
  rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
private lemma boundaryGraded_base_ident {m : ℕ} (hm : 0 < m) (γ α : ℝ) :
    ((m : ℝ) ^ (γ - 1)) ^ (α - 1) * (2 * (m : ℝ)) ^ α =
      (2 : ℝ) ^ (-(γ - 1) * (α - 1)) * (2 * (m : ℝ)) ^ (γ * (α - 1) + 1) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h2m_pos : 0 < 2 * (m : ℝ) := by positivity
  rw [← Real.rpow_mul hm_pos.le]; nth_rw 1 [show (m : ℝ) = (2 : ℝ)⁻¹ * (2 * (m : ℝ)) by ring]
  rw [Real.mul_rpow (by norm_num) h2m_pos.le, mul_assoc, ← Real.rpow_add h2m_pos,
    Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
  congr 1 <;> [congr 1; congr 1] <;> ring

/-- Lower bound on `nonuniformNonlocalBranch` for `boundaryGradedMesh`. -/
theorem nonuniformNonlocalBranch_boundaryGradedMesh_ge {a b : ℝ} (hab : a < b) {m : ℕ}
    (hm : 0 < m) {γ α δ : ℝ} (hγ : 1 ≤ γ) (hα : 1 ≤ α) (hδ : 0 < δ) :
    (2 : ℝ) ^ (-(γ - 1) * (α - 1)) * ((2 * m : ℝ) ^ (γ * (α - 1) + 1) * δ ^ (α - 2)) ≤
      nonuniformNonlocalBranch
        (boundaryGradedMesh a b m γ ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)) δ α := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [nonuniformNonlocalBranch_apply, cast_two_mul_sub_one_add_one hm, ← mul_assoc,
    ← boundaryGraded_base_ident hm γ α]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (Real.rpow_nonneg hm_pos.le _)
      (rpow_sub_one_le_meshStepRatio_boundaryGradedMesh hab hm hγ) (sub_nonneg.mpr hα))
    (Real.rpow_nonneg (by positivity) α)) (Real.rpow_nonneg hδ.le _)

/-- Upper bound on `nonuniformNonlocalBranch` for `boundaryGradedMesh`. -/
theorem nonuniformNonlocalBranch_boundaryGradedMesh_le {a b : ℝ} (hab : a < b) {m : ℕ}
    (hm : 0 < m) {γ α δ : ℝ} (hγ : 1 ≤ γ) (hα : 1 ≤ α) (hδ : 0 < δ) :
    nonuniformNonlocalBranch
        (boundaryGradedMesh a b m γ ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)) δ α ≤
      (γ / (2 : ℝ) ^ (γ - 1)) ^ (α - 1) *
        ((2 * m : ℝ) ^ (γ * (α - 1) + 1) * δ ^ (α - 2)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hhy := (isStrictIntervalSubdivision_comp_cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)
    (isStrictIntervalSubdivision_boundaryGradedMesh (γ := γ) hab hm (by linarith))).strictMono
  have hconst : γ ^ (α - 1) * (2 : ℝ) ^ (-(γ - 1) * (α - 1)) =
      (γ / (2 : ℝ) ^ (γ - 1)) ^ (α - 1) := by
    rw [Real.div_rpow (by linarith) (Real.rpow_nonneg zero_le_two _), div_eq_mul_inv,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two,
      show -((γ - 1) * (α - 1)) = -(γ - 1) * (α - 1) by ring]
  rw [nonuniformNonlocalBranch_apply, cast_two_mul_sub_one_add_one hm]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (zero_le_one.trans (one_le_meshStepRatio hhy))
      (meshStepRatio_boundaryGradedMesh_le hab hm hγ) (sub_nonneg.mpr hα))
    (Real.rpow_nonneg (by positivity) α)) (Real.rpow_nonneg hδ.le _)).trans_eq ?_
  rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg hm_pos.le _), mul_assoc (γ ^ (α - 1)),
    boundaryGraded_base_ident hm γ α, ← hconst]; ring

/-- General formula for `nonuniformNonlocalBranch` on `geometricMesh`. -/
theorem nonuniformNonlocalBranch_geometricMesh {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 2 ≤ m)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (δ α : ℝ) :
    nonuniformNonlocalBranch
        (geometricMesh a b m q ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)) δ α =
      (max (q ^ (m - 1)) (1 - q) / (q ^ (m - 2) * min q (1 - q))) ^ (α - 1) *
        (2 * m : ℝ) ^ α * δ ^ (α - 2) := by
  rw [nonuniformNonlocalBranch_apply, meshStepRatio_geometricMesh hab hm hq₀ hq₁,
    cast_two_mul_sub_one_add_one (by omega)]

/-- Exact formula `((1 / q) ^ (m - 2)) ^ (α - 1) * (2 * m) ^ α * δ ^ (α - 2)` on `geometricMesh`
(`1 / 2 ≤ q < 1`, `q ^ (m - 1) ≤ 1 - q`). -/
theorem nonuniformNonlocalBranch_geometricMesh_of_ge_half {a b : ℝ} (hab : a < b) {m : ℕ}
    (hm : 2 ≤ m) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hq_half : 1 / 2 ≤ q)
    (hle : q ^ (m - 1) ≤ 1 - q) (δ α : ℝ) :
    nonuniformNonlocalBranch
        (geometricMesh a b m q ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)) δ α =
      ((1 / q) ^ (m - 2)) ^ (α - 1) * (2 * m : ℝ) ^ α * δ ^ (α - 2) := by
  rw [nonuniformNonlocalBranch_apply,
    meshStepRatio_geometricMesh_of_ge_half hab hm hq₀ hq₁ hq_half hle,
    cast_two_mul_sub_one_add_one (by omega)]

/-- Exact formula for `nonuniformNonlocalBranch` on `shishkinMesh` (`N * η ≤ M * (1 - 2 * η)`). -/
theorem nonuniformNonlocalBranch_shishkinMesh_of_le {a b : ℝ} (hab : a < b) {M N : ℕ}
    (hM : 0 < M) (hN : 0 < N) {η : ℝ} (hη : 0 < η)
    (hle : (N : ℝ) * η ≤ (M : ℝ) * (1 - 2 * η)) (δ α : ℝ) :
    nonuniformNonlocalBranch
        (shishkinMesh a b M N η ∘ Fin.cast (by omega : 2 * M + N - 1 + 2 = 2 * M + N + 1)) δ α =
      ((M : ℝ) * (1 - 2 * η) / ((N : ℝ) * η)) ^ (α - 1) * (2 * M + N : ℝ) ^ α * δ ^ (α - 2) := by
  have hcount : ((2 * M + N - 1 : ℕ) : ℝ) + 1 = (2 * M + N : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
  rw [nonuniformNonlocalBranch_apply, meshStepRatio_shishkinMesh_of_le hab hM hN hη hle, hcount]

/-- Specialization of `nonuniformNonlocalBranch` on `shishkinMesh` at `M = 2 * N`. -/
theorem nonuniformNonlocalBranch_shishkinMesh_two_mul {a b : ℝ} (hab : a < b) {N : ℕ}
    (hN : 0 < N) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 2 / 5) (δ α : ℝ) :
    nonuniformNonlocalBranch (shishkinMesh a b (2 * N) N η ∘
        Fin.cast (by omega : 2 * (2 * N) + N - 1 + 2 = 2 * (2 * N) + N + 1)) δ α =
      (2 * (1 - 2 * η) / η) ^ (α - 1) * 5 ^ α * (N : ℝ) ^ α * δ ^ (α - 2) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hle : (N : ℝ) * η ≤ ((2 * N : ℕ) : ℝ) * (1 - 2 * η) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]; nlinarith
  rw [nonuniformNonlocalBranch_shishkinMesh_of_le hab (by omega) hN hη₀ hle]
  have hrat : ((2 * N : ℕ) : ℝ) * (1 - 2 * η) / ((N : ℝ) * η) = 2 * (1 - 2 * η) / η := by
    rw [Nat.cast_mul, Nat.cast_ofNat]; field_simp [hN_pos.ne', hη₀.ne']
  have h5 : (2 * ((2 * N : ℕ) : ℝ) + (N : ℝ)) ^ α = 5 ^ α * (N : ℝ) ^ α := by
    rw [Nat.cast_mul, Nat.cast_ofNat, show 2 * (2 * (N : ℝ)) + (N : ℝ) = 5 * (N : ℝ) by ring,
      Real.mul_rpow (by norm_num) hN_pos.le]
  rw [hrat, h5]; ring

end Papers.arxiv_2407_08988
