module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younes Belkouchi, Jean-Christophe Pesquet,
   Audrey Repetti, Hugues Talbot, "Learning truly monotone operators with applications to
   nonlinear inverse problems", arXiv:2404.00390 (v1), https://arxiv.org/abs/2404.00390v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.BhatiaDavis
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.MonotoneOperator.TsengArmijo
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2404_00390.Defs

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv

/-!
# Jacobian Characterization of Monotone Operators and Training Penalty

Spectral eigenvalue shift identities, Jacobian and reflected-operator characterizations of
Gâteaux-differentiable strongly monotone operators, bijectivity under positive strong
monotonicity, gradient-plus-skew-symmetric decompositions, monotonicity penalty equivalences,
non-closure of monotone operators under composition, and a nonlinear non-gradient witness on
`EuclideanSpace ℝ (Fin 2)` for Belkouchi, Pesquet, Repetti, and Talbot, *Learning truly monotone
operators with applications to nonlinear inverse problems* (`arXiv:2404.00390v1`), Section 3.

## Main declarations

- Spectral identities:
  `Papers.arxiv_2404_00390.isHermitian_smul_one_sub`,
  `Papers.arxiv_2404_00390.maxAbsEigenvalue_eq_max_abs`,
  `Papers.arxiv_2404_00390.maxAbsEigenvalue_eq_maxEigenvalue_of_posSemidef`,
  `Papers.arxiv_2404_00390.minEigenvalue_eq_sub_maxAbsEigenvalue`.
- Jacobian & reflected-operator bridges:
  `Papers.arxiv_2404_00390.inner_eq_dotProduct_jacobianMatrix`,
  `Papers.arxiv_2404_00390.inner_eq_dotProduct_symmJacobian`,
  `Papers.arxiv_2404_00390.smul_one_le_symmJacobian_iff`,
  `Papers.arxiv_2404_00390.smul_one_le_symmJacobian_iff_le_minEigenvalue`,
  `Papers.arxiv_2404_00390.hasGateauxDerivAt_reflectOp`,
  `Papers.arxiv_2404_00390.symmJacobian_gateauxDeriv_reflectOp`.
- Strong monotonicity & invertibility:
  `Papers.arxiv_2404_00390.isStronglyMonotoneOperator_iff_forall_smul_one_le_symmJacobian`,
  `Papers.arxiv_2404_00390.isStronglyMonotoneOperator_tfae_of_gateauxDifferentiable`,
  `Papers.arxiv_2404_00390.isStronglyMonotoneOperator_iff_forall_le_minEigenvalue_symmJacobian`,
  `Papers.arxiv_2404_00390.isStronglyMonotoneOperator_iff_forall_le_minEigenvalue_reflectOp`,
  `Papers.arxiv_2404_00390.bijective_of_gateauxDifferentiable_isStronglyMonotone`,
  `Papers.arxiv_2404_00390.isStronglyMonotoneOperator_gradient_add_antisymm`.
- Monotonicity penalty, penalization set, composition counterexample, and witness:
  `Papers.arxiv_2404_00390.isMonotoneOperator_iff_forall_neg_one_le_minEigenvalue_reflectOp`,
  `Papers.arxiv_2404_00390.monotonePenalty_le_zero_iff`,
  `Papers.arxiv_2404_00390.isMonotoneOperator_iff_forall_monotonePenalty_le_zero`,
  `Papers.arxiv_2404_00390.neg_le_monotonePenalty`,
  `Papers.arxiv_2404_00390.monotonePenalty_eq_neg_iff`,
  `Papers.arxiv_2404_00390.fst_mem_penalSet`,
  `Papers.arxiv_2404_00390.snd_mem_penalSet`,
  `Papers.arxiv_2404_00390.segment_subset_penalSet`,
  `Papers.arxiv_2404_00390.exists_monotone_comp_not_monotone`,
  `Papers.arxiv_2404_00390.exists_nontrivial_stronglyMonotone_jacobian_witness`.

## Source correspondence

Corresponds to `arXiv:2404.00390v1`, Section 3 (`main_learning_monotone.tex`):
- Lemma 3.2 (`\label{lem:eigenvalues}`, `\eqref{e:lambdamin}`):
  `minEigenvalue_eq_sub_maxAbsEigenvalue`.
- Proposition 3.3 (`\label{prop:jacobianmonotony}`, `\eqref{cor:mono-sym:def-lmin}`):
  `isStronglyMonotoneOperator_tfae_of_gateauxDifferentiable`,
  `isStronglyMonotoneOperator_iff_forall_le_minEigenvalue_symmJacobian`,
  `isStronglyMonotoneOperator_iff_forall_le_minEigenvalue_reflectOp`,
  `bijective_of_gateauxDifferentiable_isStronglyMonotone`.
- Remark 3.4(i): `isStronglyMonotoneOperator_gradient_add_antisymm`.
- Section 3.2 (`\eqref{min:loss-const}`, `\eqref{e:penalizationraw}`):
  `isMonotoneOperator_iff_forall_neg_one_le_minEigenvalue_reflectOp`,
  `monotonePenalty_le_zero_iff`, `isMonotoneOperator_iff_forall_monotonePenalty_le_zero`,
  `neg_le_monotonePenalty`, `monotonePenalty_eq_neg_iff`, `fst_mem_penalSet`, `snd_mem_penalSet`,
  `segment_subset_penalSet`.
- Remark 3.5(ii): `exists_monotone_comp_not_monotone`.

## Formalization Notes

None. All results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2404_00390

/-! ### Spectral Identities and Eigenvalue Shift Formula -/

section SpectralIdentities

/-- For a real Hermitian matrix `M` and scalar `ρ`, the shifted matrix `ρ • 1 - M` is
Hermitian. -/
theorem isHermitian_smul_one_sub {ι : Type*} [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (ρ : ℝ) : (ρ • (1 : Matrix ι ι ℝ) - M).IsHermitian := by
  have h1 : (ρ • (1 : Matrix ι ι ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.isHermitian_one.eq]
  exact h1.sub hM

/-- The maximum absolute eigenvalue of a real Hermitian matrix equals the maximum of the absolute
values of its smallest and largest eigenvalues. -/
theorem maxAbsEigenvalue_eq_max_abs {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    maxAbsEigenvalue hM = max |hM.minEigenvalue| |hM.maxEigenvalue| := by
  rw [maxAbsEigenvalue_def]
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    rw [abs_le]
    have hlo := hM.minEigenvalue_le_eigenvalues i
    have hhi := hM.eigenvalues_le_maxEigenvalue i
    exact ⟨by linarith [neg_abs_le hM.minEigenvalue,
        le_max_left |hM.minEigenvalue| |hM.maxEigenvalue|],
      by linarith [le_abs_self hM.maxEigenvalue,
        le_max_right |hM.minEigenvalue| |hM.maxEigenvalue|]⟩
  · obtain ⟨i, hi⟩ := hM.isLeast_range_eigenvalues_minEigenvalue.1
    rw [← hi]
    exact Finset.le_sup' (fun j : ι ↦ |hM.eigenvalues j|) (Finset.mem_univ i)
  · obtain ⟨i, hi⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
    rw [← hi]
    exact Finset.le_sup' (fun j : ι ↦ |hM.eigenvalues j|) (Finset.mem_univ i)

/-- For a positive semidefinite real symmetric matrix, the maximum absolute eigenvalue coincides
with the largest eigenvalue. -/
theorem maxAbsEigenvalue_eq_maxEigenvalue_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (hpsd : M.PosSemidef) :
    maxAbsEigenvalue hM = hM.maxEigenvalue := by
  have hmin : 0 ≤ hM.minEigenvalue := hM.posSemidef_iff_minEigenvalue_nonneg.mp hpsd
  have hle : hM.minEigenvalue ≤ hM.maxEigenvalue := hM.minEigenvalue_le_maxEigenvalue
  rw [maxAbsEigenvalue_eq_max_abs, abs_of_nonneg hmin, abs_of_nonneg (hmin.trans hle),
    max_eq_right hle]

/-- Eigenvalue shift formula: for a real Hermitian matrix `M` and `ρ ≥ maxAbsEigenvalue hM`,
the smallest eigenvalue of `M` equals `ρ - maxAbsEigenvalue (ρ • 1 - M)`. -/
theorem minEigenvalue_eq_sub_maxAbsEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {ρ : ℝ}
    (hρ : maxAbsEigenvalue hM ≤ ρ) (hM' : (ρ • (1 : Matrix ι ι ℝ) - M).IsHermitian) :
    hM.minEigenvalue = ρ - maxAbsEigenvalue hM' := by
  have hM_le_ρ : M ≤ ρ • (1 : Matrix ι ι ℝ) := by
    rw [hM.le_smul_one_iff_spectrum_le, hM.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    exact (le_abs_self _).trans
      ((Finset.le_sup' (fun j : ι ↦ |hM.eigenvalues j|) (Finset.mem_univ i)).trans
        (by rwa [← maxAbsEigenvalue_def]))
  have hpsd' : (ρ • (1 : Matrix ι ι ℝ) - M).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hM_le_ρ)
  rw [maxAbsEigenvalue_eq_maxEigenvalue_of_posSemidef hM' hpsd']
  have hupper : hM'.maxEigenvalue ≤ ρ - hM.minEigenvalue := by
    have hle : ρ • (1 : Matrix ι ι ℝ) - M ≤ (ρ - hM.minEigenvalue) • (1 : Matrix ι ι ℝ) := by
      rw [sub_smul]
      exact sub_le_sub_left hM.minEigenvalue_smul_one_le (ρ • (1 : Matrix ι ι ℝ))
    have hspec := (hM'.le_smul_one_iff_spectrum_le (ρ - hM.minEigenvalue)).mp hle
    rw [hM'.spectrum_real_eq_range_eigenvalues] at hspec
    exact hspec hM'.maxEigenvalue hM'.isGreatest_range_eigenvalues_maxEigenvalue.1
  have hlower : ρ - hM'.maxEigenvalue ≤ hM.minEigenvalue := by
    have hle : (ρ - hM'.maxEigenvalue) • (1 : Matrix ι ι ℝ) ≤ M := by
      rw [sub_smul]
      exact sub_le_comm.mp hM'.le_maxEigenvalue_smul_one
    have hspec := (hM.smul_one_le_iff_le_spectrum (ρ - hM'.maxEigenvalue)).mp hle
    rw [hM.spectrum_real_eq_range_eigenvalues] at hspec
    exact hspec hM.minEigenvalue hM.isLeast_range_eigenvalues_minEigenvalue.1
  linarith

end SpectralIdentities

/-! ### Jacobian Matrix, Symmetric Part, and Reflected Operator Bridges -/

section JacobianBridges

private lemma jacobianMatrix_mulVec {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n)) :
    (jacobianMatrix L).mulVec h.ofLp = (L h).ofLp := by
  have hrepr : ∀ v : EuclideanSpace ℝ (Fin n),
      ⇑((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.repr v) = v.ofLp := fun v ↦ by
    ext i
    simp [EuclideanSpace.basisFun_repr]
  rw [jacobianMatrix_def, ← hrepr h, ← hrepr (L h)]
  exact LinearMap.toMatrix_mulVec_repr
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L.toLinearMap h

private lemma jacobianMatrix_add {n : ℕ}
    (L₁ L₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix (L₁ + L₂) = jacobianMatrix L₁ + jacobianMatrix L₂ := by
  rw [jacobianMatrix_def, jacobianMatrix_def, jacobianMatrix_def, ← map_add]; rfl

private lemma jacobianMatrix_sub {n : ℕ}
    (L₁ L₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix (L₁ - L₂) = jacobianMatrix L₁ - jacobianMatrix L₂ := by
  rw [jacobianMatrix_def, jacobianMatrix_def, jacobianMatrix_def, ← map_sub]; rfl

private lemma jacobianMatrix_smul {n : ℕ} (c : ℝ)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix (c • L) = c • jacobianMatrix L := by
  rw [jacobianMatrix_def, jacobianMatrix_def, ← map_smul]; rfl

private lemma jacobianMatrix_id {n : ℕ} :
    jacobianMatrix (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) = 1 := by
  rw [jacobianMatrix_def]
  exact LinearMap.toMatrix_id (v₁ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)

private lemma symmJacobian_add {n : ℕ}
    (L₁ L₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    symmJacobian (L₁ + L₂) = symmJacobian L₁ + symmJacobian L₂ := by
  ext i j
  simp only [symmJacobian_def, jacobianMatrix_add, Matrix.symmPart_apply, Matrix.add_apply]
  ring

private lemma symmJacobian_sub {n : ℕ}
    (L₁ L₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    symmJacobian (L₁ - L₂) = symmJacobian L₁ - symmJacobian L₂ := by
  ext i j
  simp only [symmJacobian_def, jacobianMatrix_sub, Matrix.symmPart_apply, Matrix.sub_apply]
  ring

private lemma symmJacobian_smul {n : ℕ} (c : ℝ)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    symmJacobian (c • L) = c • symmJacobian L := by
  ext i j
  simp only [symmJacobian_def, jacobianMatrix_smul, Matrix.symmPart_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

private lemma symmJacobian_id {n : ℕ} :
    symmJacobian (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) = 1 := by
  ext i j
  simp only [symmJacobian_def, jacobianMatrix_id, Matrix.symmPart_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; norm_num
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']

/-- Quadratic form representation of a continuous linear operator via its Jacobian matrix. -/
theorem inner_eq_dotProduct_jacobianMatrix {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n)) :
    ⟪h, L h⟫_ℝ = star h.ofLp ⬝ᵥ (jacobianMatrix L).mulVec h.ofLp := by
  rw [jacobianMatrix_mulVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- Quadratic form representation of a continuous linear operator via the symmetric part of its
Jacobian matrix. -/
theorem inner_eq_dotProduct_symmJacobian {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n)) :
    ⟪h, L h⟫_ℝ = star h.ofLp ⬝ᵥ (symmJacobian L).mulVec h.ofLp := by
  rw [inner_eq_dotProduct_jacobianMatrix, symmJacobian_def, Matrix.symmPart_def,
    Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul]
  have htr : star h.ofLp ⬝ᵥ (jacobianMatrix L)ᵀ.mulVec h.ofLp =
      star h.ofLp ⬝ᵥ (jacobianMatrix L).mulVec h.ofLp := by
    simp only [star_trivial]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [htr]
  ring

/-- Loewner lower bound `β • 1 ≤ symmJacobian L` is equivalent to the quadratic coercivity
inequality `β * ‖h‖ ^ 2 ≤ ⟪h, L h⟫_ℝ` for all `h`. -/
theorem smul_one_le_symmJacobian_iff {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    β • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ symmJacobian L ↔
      ∀ h : EuclideanSpace ℝ (Fin n), β * ‖h‖ ^ 2 ≤ ⟪h, L h⟫_ℝ := by
  have hHerm : (symmJacobian L - β • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    have h1 : (β • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.isHermitian_one.eq]
    exact (isHermitian_symmJacobian L).sub h1
  have hquad : ∀ h : EuclideanSpace ℝ (Fin n),
      star h.ofLp ⬝ᵥ (symmJacobian L - β • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec h.ofLp =
        ⟪h, L h⟫_ℝ - β * ‖h‖ ^ 2 := fun h ↦ by
    rw [Matrix.sub_mulVec, dotProduct_sub, ← inner_eq_dotProduct_symmJacobian,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hnorm : star h.ofLp ⬝ᵥ h.ofLp = ‖h‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hnorm]
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro ⟨_, hpsd⟩ h
    have h0 := hpsd h.ofLp
    rw [hquad h] at h0
    linarith
  · intro hcoerc
    refine ⟨hHerm, fun x ↦ ?_⟩
    have h0 := hcoerc (WithLp.toLp 2 x)
    have hq := hquad (WithLp.toLp 2 x)
    rw [WithLp.ofLp_toLp] at hq
    linarith

/-- For `n ≥ 1`, `β • 1 ≤ symmJacobian L` is equivalent to
`β ≤ minEigenvalue (symmJacobian L)`. -/
theorem smul_one_le_symmJacobian_iff_le_minEigenvalue {n : ℕ} [NeZero n]
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    β • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ symmJacobian L ↔
      β ≤ (isHermitian_symmJacobian L).minEigenvalue := by
  rw [(isHermitian_symmJacobian L).smul_one_le_iff_le_spectrum,
    (isHermitian_symmJacobian L).spectrum_real_eq_range_eigenvalues]
  constructor
  · intro h
    exact h _ (isHermitian_symmJacobian L).isLeast_range_eigenvalues_minEigenvalue.1
  · rintro h _ ⟨i, rfl⟩
    exact h.trans ((isHermitian_symmJacobian L).minEigenvalue_le_eigenvalues i)

/-- Gâteaux derivative of the reflected operator `R_T = 2 • T - id`. -/
theorem hasGateauxDerivAt_reflectOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E → E} {L : E →L[ℝ] E} {x : E} (hT : HasGateauxDerivAt T L x) :
    HasGateauxDerivAt (Optimization.reflectOp T)
      ((2 : ℝ) • L - ContinuousLinearMap.id ℝ E) x := by
  have hEq : Optimization.reflectOp T = fun y ↦ (2 : ℝ) • T y - id y :=
    funext fun y ↦ Optimization.reflectOp_apply T y
  rw [hEq]
  exact (hT.const_smul (2 : ℝ)).sub (hasGateauxDerivAt_id x)

private lemma gateauxDeriv_reflectOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E → E} {x : E} (hT : GateauxDifferentiableAt ℝ T x) :
    gateauxDeriv ℝ (Optimization.reflectOp T) x =
      (2 : ℝ) • gateauxDeriv ℝ T x - ContinuousLinearMap.id ℝ E :=
  (hasGateauxDerivAt_reflectOp hT.hasGateauxDerivAt).gateauxDeriv

/-- Symmetric Jacobian identity for the reflected operator:
`symmJacobian (gateauxDeriv ℝ (reflectOp T) x) = 2 • symmJacobian (gateauxDeriv ℝ T x) - 1`. -/
theorem symmJacobian_gateauxDeriv_reflectOp {n : ℕ}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hT : GateauxDifferentiableAt ℝ T x) :
    symmJacobian (gateauxDeriv ℝ (Optimization.reflectOp T) x) =
      (2 : ℝ) • symmJacobian (gateauxDeriv ℝ T x) - 1 := by
  rw [gateauxDeriv_reflectOp hT, symmJacobian_sub, symmJacobian_smul, symmJacobian_id]

end JacobianBridges

/-! ### Jacobian Characterization and Invertibility of Strongly Monotone Operators -/

section JacobianMonotonicity

/-- A globally Gâteaux-differentiable operator `T` on `EuclideanSpace ℝ (Fin n)` is `β`-strongly
monotone if and only if the symmetric part of its Gâteaux Jacobian satisfies
`β • 1 ≤ symmJacobian (gateauxDeriv ℝ T x)` everywhere. -/
theorem isStronglyMonotoneOperator_iff_forall_smul_one_le_symmJacobian {n : ℕ}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hT : ∀ x, GateauxDifferentiableAt ℝ T x) {β : ℝ} :
    IsStronglyMonotoneOperator β T ↔
      ∀ x, β • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ symmJacobian (gateauxDeriv ℝ T x) := by
  constructor
  · intro hstr x
    rw [smul_one_le_symmJacobian_iff]
    intro h
    have hline : HasDerivAt (fun α : ℝ ↦ T (x + α • h)) (gateauxDeriv ℝ T x h) 0 :=
      (hT x).hasGateauxDerivAt h
    have hscal : HasDerivAt (fun α : ℝ ↦ ⟪h, T (x + α • h)⟫_ℝ) ⟪h, gateauxDeriv ℝ T x h⟫_ℝ 0 := by
      simpa only [Function.comp_def, innerSL_apply_apply] using
        (innerSL ℝ h).hasFDerivAt.comp_hasDerivAt 0 hline
    have htend := hscal.tendsto_slope_zero_right
    have hev : ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ),
        β * ‖h‖ ^ 2 ≤ α⁻¹ • (⟪h, T (x + (0 + α) • h)⟫_ℝ - ⟪h, T (x + (0 : ℝ) • h)⟫_ℝ) := by
      refine eventually_nhdsWithin_of_forall fun α hα ↦ ?_
      have hα_pos : 0 < α := hα
      have hm := (isStronglyMonotoneOperator_iff.mp hstr) (x + α • h) x
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hα_pos.le, mul_pow,
        inner_smul_right, real_inner_comm] at hm
      have h1 : α * (β * ‖h‖ ^ 2) ≤ ⟪h, T (x + α • h) - T x⟫_ℝ := by
        have hm' : α * (α * (β * ‖h‖ ^ 2)) ≤ α * ⟪h, T (x + α • h) - T x⟫_ℝ := by
          linarith
        exact le_of_mul_le_mul_left hm' hα_pos
      rw [zero_add, zero_smul, add_zero, ← inner_sub_right, smul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hα_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul] at hmul
    exact ge_of_tendsto htend hev
  · intro hJ
    rw [isStronglyMonotoneOperator_iff]
    intro x y
    set h : EuclideanSpace ℝ (Fin n) := x - y
    let φ : ℝ → ℝ := fun α ↦ ⟪h, T (y + α • h) - T y⟫_ℝ - β * α * ‖h‖ ^ 2
    have hφ : ∀ α : ℝ, HasDerivAt φ (⟪h, gateauxDeriv ℝ T (y + α • h) h⟫_ℝ - β * ‖h‖ ^ 2) α := by
      intro α
      have hline0 : HasDerivAt (fun u : ℝ ↦ T (y + α • h + u • h))
          (gateauxDeriv ℝ T (y + α • h) h) 0 := (hT (y + α • h)).hasGateauxDerivAt h
      have hshift : HasDerivAt (fun t : ℝ ↦ t - α) 1 α := by
        simpa using (hasDerivAt_id α).sub_const α
      have hcomp : HasDerivAt (fun t : ℝ ↦ T (y + t • h))
          (gateauxDeriv ℝ T (y + α • h) h) α := by
        have hc := HasDerivAt.scomp (g₁ := fun u : ℝ ↦ T (y + α • h + u • h))
          (h := fun t : ℝ ↦ t - α) α (by rwa [sub_self]) hshift
        have hcongr : (fun t : ℝ ↦ T (y + α • h + (t - α) • h)) =
            (fun t : ℝ ↦ T (y + t • h)) := by
          funext t; congr 1; rw [sub_smul]; abel
        rw [one_smul] at hc
        rwa [Function.comp_def, hcongr] at hc
      have hsub : HasDerivAt (fun t : ℝ ↦ T (y + t • h) - T y)
          (gateauxDeriv ℝ T (y + α • h) h) α := hcomp.sub_const (T y)
      have hinner : HasDerivAt (fun t : ℝ ↦ ⟪h, T (y + t • h) - T y⟫_ℝ)
          ⟪h, gateauxDeriv ℝ T (y + α • h) h⟫_ℝ α := by
        simpa only [Function.comp_def, innerSL_apply_apply] using
          (innerSL ℝ h).hasFDerivAt.comp_hasDerivAt α hsub
      have hlin : HasDerivAt (fun t : ℝ ↦ β * t * ‖h‖ ^ 2) (β * ‖h‖ ^ 2) α := by
        have h1 : HasDerivAt (fun t : ℝ ↦ β * t) β α := by
          simpa using (hasDerivAt_id α).const_mul β
        simpa using h1.mul_const (‖h‖ ^ 2)
      exact hinner.sub hlin
    have hmono : Monotone φ := by
      refine monotone_of_deriv_nonneg (fun α ↦ (hφ α).differentiableAt) fun α ↦ ?_
      rw [(hφ α).deriv]
      have hcoerc := (smul_one_le_symmJacobian_iff _ β).mp (hJ (y + α • h)) h
      linarith
    have h01 : φ 0 ≤ φ 1 := hmono zero_le_one
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφ1 : φ 1 = ⟪T x - T y, x - y⟫_ℝ - β * ‖x - y‖ ^ 2 := by
      simp only [φ, one_smul, mul_one, h, add_sub_cancel, real_inner_comm]
    linarith

/-- Equivalence of four characterizations of `β`-strong monotonicity for a globally
Gâteaux-differentiable operator `T` on `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`): strong monotonicity,
Loewner lower bound on `symmJacobian (gateauxDeriv ℝ T x)`, Loewner lower bound on the symmetric
Jacobian of `reflectOp T`, and shifted maximum-magnitude eigenvalue bound. -/
theorem isStronglyMonotoneOperator_tfae_of_gateauxDifferentiable {n : ℕ} [NeZero n]
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hT : ∀ x, GateauxDifferentiableAt ℝ T x) {β : ℝ}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : ∀ x, maxAbsEigenvalue
      (isHermitian_symmJacobian (gateauxDeriv ℝ (Optimization.reflectOp T) x)) ≤ ρ x) :
    List.TFAE [
      IsStronglyMonotoneOperator β T,
      ∀ x, β • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ symmJacobian (gateauxDeriv ℝ T x),
      ∀ x, (2 * β - 1) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
        symmJacobian (gateauxDeriv ℝ (Optimization.reflectOp T) x),
      ∀ x, 2 * β - 1 ≤ ρ x - maxAbsEigenvalue
        (isHermitian_smul_one_sub
          (isHermitian_symmJacobian (gateauxDeriv ℝ (Optimization.reflectOp T) x)) (ρ x))
    ] := by
  have h12 : IsStronglyMonotoneOperator β T ↔
      ∀ x, β • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ symmJacobian (gateauxDeriv ℝ T x) :=
    isStronglyMonotoneOperator_iff_forall_smul_one_le_symmJacobian hT
  have h23 : (∀ x, β • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ symmJacobian (gateauxDeriv ℝ T x)) ↔
      ∀ x, (2 * β - 1) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
        symmJacobian (gateauxDeriv ℝ (Optimization.reflectOp T) x) := by
    refine forall_congr' fun x ↦ ?_
    rw [smul_one_le_symmJacobian_iff, smul_one_le_symmJacobian_iff]
    refine forall_congr' fun h ↦ ?_
    rw [gateauxDeriv_reflectOp (hT x), sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    constructor <;> intro hle <;> linarith
  have h34 : (∀ x, (2 * β - 1) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
        symmJacobian (gateauxDeriv ℝ (Optimization.reflectOp T) x)) ↔
      ∀ x, 2 * β - 1 ≤ ρ x - maxAbsEigenvalue
        (isHermitian_smul_one_sub
          (isHermitian_symmJacobian (gateauxDeriv ℝ (Optimization.reflectOp T) x)) (ρ x)) := by
    refine forall_congr' fun x ↦ ?_
    rw [smul_one_le_symmJacobian_iff_le_minEigenvalue,
      minEigenvalue_eq_sub_maxAbsEigenvalue
        (isHermitian_symmJacobian (gateauxDeriv ℝ (Optimization.reflectOp T) x))
        (hρ x)
        (isHermitian_smul_one_sub
          (isHermitian_symmJacobian (gateauxDeriv ℝ (Optimization.reflectOp T) x)) (ρ x))]
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_have 3 ↔ 4 := h34
  tfae_finish

/-- Minimum-eigenvalue characterization of `β`-strong monotonicity via `symmJacobian` of `T`. -/
theorem isStronglyMonotoneOperator_iff_forall_le_minEigenvalue_symmJacobian {n : ℕ} [NeZero n]
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hT : ∀ x, GateauxDifferentiableAt ℝ T x) {β : ℝ} :
    IsStronglyMonotoneOperator β T ↔
      ∀ x, β ≤ (isHermitian_symmJacobian (gateauxDeriv ℝ T x)).minEigenvalue := by
  rw [isStronglyMonotoneOperator_iff_forall_smul_one_le_symmJacobian hT]
  exact forall_congr' fun x ↦ smul_one_le_symmJacobian_iff_le_minEigenvalue _ β

/-- Minimum-eigenvalue characterization of `β`-strong monotonicity via `symmJacobian` of the
reflected operator `R_T = 2 • T - id`. -/
theorem isStronglyMonotoneOperator_iff_forall_le_minEigenvalue_reflectOp {n : ℕ} [NeZero n]
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hT : ∀ x, GateauxDifferentiableAt ℝ T x) {β : ℝ} :
    IsStronglyMonotoneOperator β T ↔
      ∀ x, 2 * β - 1 ≤
        (isHermitian_symmJacobian
          (gateauxDeriv ℝ (Optimization.reflectOp T) x)).minEigenvalue := by
  have hTFAE := isStronglyMonotoneOperator_tfae_of_gateauxDifferentiable hT (β := β)
    (ρ := fun x ↦ maxAbsEigenvalue
      (isHermitian_symmJacobian (gateauxDeriv ℝ (Optimization.reflectOp T) x)))
    (fun _ ↦ le_rfl)
  have h13 : IsStronglyMonotoneOperator β T ↔
      ∀ x, (2 * β - 1) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
        symmJacobian (gateauxDeriv ℝ (Optimization.reflectOp T) x) :=
    hTFAE.out 1 3
  rw [h13]
  exact forall_congr' fun x ↦ smul_one_le_symmJacobian_iff_le_minEigenvalue _ (2 * β - 1)

/-- Every globally Gâteaux-differentiable `β`-strongly monotone operator on
`EuclideanSpace ℝ (Fin n)` with `β > 0` is bijective (hence invertible). -/
theorem bijective_of_gateauxDifferentiable_isStronglyMonotone {n : ℕ}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hT : ∀ x, GateauxDifferentiableAt ℝ T x) {β : ℝ} (hβ : 0 < β)
    (hstr : IsStronglyMonotoneOperator β T) : Function.Bijective T := by
  have hmono : IsMonotoneOperator T := hstr.isMonotoneOperator hβ.le
  have hhemi : ∀ x z : EuclideanSpace ℝ (Fin n),
      Tendsto (fun t : ℝ ↦ T (x - t • z)) (𝓝[>] (0 : ℝ)) (𝓝 (T x)) := by
    intro x z
    have hline : HasDerivAt (fun t : ℝ ↦ T (x + t • (-z))) (gateauxDeriv ℝ T x (-z)) 0 :=
      (hT x).hasGateauxDerivAt (-z)
    have hsub : (fun t : ℝ ↦ T (x + t • (-z))) = fun t : ℝ ↦ T (x - t • z) := by
      funext t; rw [smul_neg, sub_eq_add_neg]
    rw [hsub] at hline
    have ht : Tendsto (fun t : ℝ ↦ T (x - t • z)) (𝓝 0) (𝓝 (T x)) := by
      simpa only [zero_smul, sub_zero] using hline.continuousAt.tendsto
    exact ht.mono_left nhdsWithin_le_nhds
  have hmax : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun T) :=
    MonotoneOperator.isMaximalMonotone_ofFun_of_hemicontinuous hmono hhemi
  have hset : MonotoneOperator.IsSetStronglyMonotone β (MonotoneOperator.ofFun T) :=
    MonotoneOperator.isSetStronglyMonotone_ofFun_iff.mpr hstr
  refine ⟨hstr.injective hβ, fun y ↦ ?_⟩
  obtain ⟨x, hx, _⟩ :=
    VariationalAnalysis.existsUnique_mem_of_isMaximalMonotone_isSetStronglyMonotone
      hmax hβ hset y
  exact ⟨x, (MonotoneOperator.mem_ofFun_iff.mp hx).symm⟩

/-- Adding a Fréchet-differentiable operator with skew-symmetric Jacobian to the gradient of a
`β`-strongly convex function preserves `β`-strong monotonicity. -/
theorem isStronglyMonotoneOperator_gradient_add_antisymm {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ}
    (hf_conv : StrongConvexOn Set.univ β f)
    (hf_diff : Differentiable ℝ f)
    (hgrad_diff : ∀ x, GateauxDifferentiableAt ℝ (gradient f) x)
    {S : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hS_diff : ∀ x, DifferentiableAt ℝ S x)
    (hS_skew : ∀ x, (jacobianMatrix (fderiv ℝ S x))ᵀ = -jacobianMatrix (fderiv ℝ S x)) :
    IsStronglyMonotoneOperator β (fun x ↦ gradient f x + S x) := by
  have hgrad_str : IsStronglyMonotoneOperator β (gradient f) := by
    have h :=
      (PaperLib.Optimization.FirstOrder.strongConvexOn_iff_inner_sub_le_of_hasGradientAt
        convex_univ
      (fun x _ ↦ (hf_diff x).hasGradientAt)).mp hf_conv
    rw [isStronglyMonotoneOperator_iff]
    intro x y
    exact h y (mem_univ y) x (mem_univ x)
  have hgrad_J := (isStronglyMonotoneOperator_iff_forall_smul_one_le_symmJacobian hgrad_diff).mp
    hgrad_str
  have hsum_diff : ∀ x, GateauxDifferentiableAt ℝ (fun y ↦ gradient f y + S y) x := fun x ↦
    (hgrad_diff x).add (hS_diff x).gateauxDifferentiableAt
  rw [isStronglyMonotoneOperator_iff_forall_smul_one_le_symmJacobian hsum_diff]
  intro x
  have hS_symm0 : symmJacobian (fderiv ℝ S x) = 0 := by
    rw [symmJacobian_def, Matrix.symmPart_def, hS_skew x, add_neg_cancel, smul_zero]
  rw [gateauxDeriv_add (hgrad_diff x) (hS_diff x).gateauxDifferentiableAt,
    (hS_diff x).gateauxDeriv_eq_fderiv, symmJacobian_add, hS_symm0, add_zero]
  exact hgrad_J x

end JacobianMonotonicity

/-! ### Monotonicity Penalty and Penalization Set Properties -/

section MonotonicityPenalty

/-- A globally Gâteaux-differentiable operator `T` on `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`) is
monotone if and only if the symmetric Jacobian of `reflectOp T` has minimum eigenvalue at least
`-1` everywhere. -/
theorem isMonotoneOperator_iff_forall_neg_one_le_minEigenvalue_reflectOp {n : ℕ} [NeZero n]
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hT : ∀ x, GateauxDifferentiableAt ℝ T x) :
    IsMonotoneOperator T ↔
      ∀ x, (-1 : ℝ) ≤
        (isHermitian_symmJacobian
          (gateauxDeriv ℝ (Optimization.reflectOp T) x)).minEigenvalue := by
  rw [← isStronglyMonotoneOperator_zero,
    isStronglyMonotoneOperator_iff_forall_le_minEigenvalue_reflectOp hT]
  norm_num

/-- For positive severity `ε > 0`, the monotonicity penalty at `x` is nonpositive if and only if
the symmetric Jacobian of `reflectOp T` at `x` has minimum eigenvalue at least `-1`. -/
theorem monotonePenalty_le_zero_iff {n : ℕ} [NeZero n]
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    monotonePenalty T ε x ≤ 0 ↔
      (-1 : ℝ) ≤
        (isHermitian_symmJacobian
          (gateauxDeriv ℝ (Optimization.reflectOp T) x)).minEigenvalue := by
  rw [monotonePenalty_def, neg_nonpos, le_min_iff]
  exact ⟨fun h ↦ by linarith [h.1], fun h ↦ ⟨by linarith, hε.le⟩⟩

/-- For positive severity `ε > 0`, a globally Gâteaux-differentiable operator `T` on
`EuclideanSpace ℝ (Fin n)` (`n ≥ 1`) is monotone if and only if its monotonicity penalty is
nonpositive everywhere. -/
theorem isMonotoneOperator_iff_forall_monotonePenalty_le_zero {n : ℕ} [NeZero n]
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hT : ∀ x, GateauxDifferentiableAt ℝ T x) {ε : ℝ} (hε : 0 < ε) :
    IsMonotoneOperator T ↔ ∀ x, monotonePenalty T ε x ≤ 0 := by
  rw [isMonotoneOperator_iff_forall_neg_one_le_minEigenvalue_reflectOp hT]
  exact forall_congr' fun x ↦ (monotonePenalty_le_zero_iff hε x).symm

/-- The monotonicity penalty is bounded below by `-ε`. -/
theorem neg_le_monotonePenalty {n : ℕ} [NeZero n]
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    -ε ≤ monotonePenalty T ε x := by
  rw [monotonePenalty_def]
  exact neg_le_neg (min_le_right _ _)

/-- The monotonicity penalty attains its lower bound `-ε` if and only if the symmetric Jacobian
of `reflectOp T` at `x` has minimum eigenvalue at least `ε - 1`. -/
theorem monotonePenalty_eq_neg_iff {n : ℕ} [NeZero n]
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    monotonePenalty T ε x = -ε ↔
      ε - 1 ≤
        (isHermitian_symmJacobian
          (gateauxDeriv ℝ (Optimization.reflectOp T) x)).minEigenvalue := by
  rw [monotonePenalty_def, neg_inj, min_eq_right_iff]
  constructor <;> intro h <;> linarith

/-- The first coordinate of every training pair belongs to `penalSet Dtrain`. -/
theorem fst_mem_penalSet {n : ℕ}
    {Dtrain : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hp : p ∈ Dtrain) :
    p.1 ∈ penalSet Dtrain := by
  rw [mem_penalSet_iff]
  exact ⟨p, hp, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩

/-- The second coordinate of every training pair belongs to `penalSet Dtrain`. -/
theorem snd_mem_penalSet {n : ℕ}
    {Dtrain : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hp : p ∈ Dtrain) :
    p.2 ∈ penalSet Dtrain := by
  rw [mem_penalSet_iff]
  exact ⟨p, hp, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩

/-- The closed line segment joining any training pair `p ∈ Dtrain` is contained in
`penalSet Dtrain`. -/
theorem segment_subset_penalSet {n : ℕ}
    {Dtrain : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hp : p ∈ Dtrain) :
    segment ℝ p.1 p.2 ⊆ penalSet Dtrain := by
  rintro z ⟨a, b, ha, hb, hab, rfl⟩
  rw [mem_penalSet_iff]
  refine ⟨p, hp, a, ⟨ha, by linarith⟩, ?_⟩
  rw [show 1 - a = b by linarith]

end MonotonicityPenalty

/-! ### Non-Closure Under Composition and Nonlinear Non-Gradient Witness -/

section CounterexampleAndWitness

/-- Composition of two continuous linear monotone operators on `EuclideanSpace ℝ (Fin 2)` need
not be monotone. -/
theorem exists_monotone_comp_not_monotone :
    ∃ T₁ T₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      Continuous T₁ ∧ Continuous T₂ ∧
      IsMonotoneOperator T₁ ∧ IsMonotoneOperator T₂ ∧
      ¬ IsMonotoneOperator (T₁ ∘ T₂) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), -1], ![1, (1 / 2 : ℝ)]]
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hL_apply : ∀ x : EuclideanSpace ℝ (Fin 2),
      (L x).ofLp 0 = x.ofLp 0 / 2 - x.ofLp 1 ∧ (L x).ofLp 1 = x.ofLp 0 + x.ofLp 1 / 2 := by
    intro x
    have hmul : (L x).ofLp = A.mulVec x.ofLp := rfl
    rw [hmul]
    constructor <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hL_mono : IsMonotoneOperator (⇑L) := by
    rw [isMonotoneOperator_iff]
    intro x y
    rw [← map_sub L x y, EuclideanSpace.inner_eq_star_dotProduct]
    have h01 := hL_apply (x - y)
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, h01.1, h01.2]
    nlinarith [sq_nonneg ((x - y).ofLp 0), sq_nonneg ((x - y).ofLp 1)]
  refine ⟨⇑L, ⇑L, L.continuous, L.continuous, hL_mono, hL_mono, ?_⟩
  intro hcomp
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hm := (isMonotoneOperator_iff.mp hcomp) e₀ 0
  have he₀ : (L e₀).ofLp 0 = 1 / 2 ∧ (L e₀).ofLp 1 = 1 := by
    have h := hL_apply e₀
    simpa [e₀] using h
  have hLLe₀ : (L (L e₀)).ofLp 0 = -3 / 4 ∧ (L (L e₀)).ofLp 1 = 1 := by
    have h := hL_apply (L e₀)
    rw [he₀.1, he₀.2] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  simp only [Function.comp_apply, map_zero, sub_zero, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fin.sum_univ_two, hLLe₀.1, hLLe₀.2, e₀,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hm
  linarith

/-- Non-vacuity witness: there exists a globally Gâteaux-differentiable, `2`-strongly monotone,
bijective nonlinear operator on `EuclideanSpace ℝ (Fin 2)` whose Jacobian at `0` is not
symmetric. -/
theorem exists_nontrivial_stronglyMonotone_jacobian_witness :
    ∃ T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∀ x, GateauxDifferentiableAt ℝ T x) ∧
      IsStronglyMonotoneOperator 2 T ∧
      jacobianMatrix (gateauxDeriv ℝ T 0) ≠ (jacobianMatrix (gateauxDeriv ℝ T 0))ᵀ ∧
      Function.Bijective T := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let f : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ) :=
    fun x i ↦ if i = 0 then 2 * p₀ x - p₁ x + p₀ x ^ 3 else p₀ x + 2 * p₁ x
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ e.symm (f x)
  let df : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ) :=
    fun x ↦ ContinuousLinearMap.pi fun i ↦
      if i = 0 then ((2 : ℝ) + 3 * p₀ x ^ 2) • p₀ - p₁ else p₀ + (2 : ℝ) • p₁
  let L : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ e.symm.toContinuousLinearMap.comp (df x)
  have hT_fderiv : ∀ x, HasFDerivAt T (L x) x := by
    intro x
    have hf : HasFDerivAt f (df x) x := by
      refine hasFDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i
      · change HasFDerivAt (fun y ↦ 2 * p₀ y - p₁ y + p₀ y ^ 3)
          (((2 : ℝ) + 3 * p₀ x ^ 2) • p₀ - p₁) x
        have h0 : HasFDerivAt (fun y ↦ 2 * p₀ y) ((2 : ℝ) • p₀) x :=
          p₀.hasFDerivAt.const_mul 2
        have hpow : HasFDerivAt (fun y ↦ p₀ y ^ 3) ((3 * p₀ x ^ 2) • p₀) x := by
          have hp := (hasDerivAt_pow 3 (p₀ x)).comp_hasFDerivAt x p₀.hasFDerivAt
          simpa [Function.comp_def, Nat.cast_ofNat] using hp
        have hsum := (h0.sub p₁.hasFDerivAt).add hpow
        convert hsum using 1
        ext v
        simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
        ring
      · change HasFDerivAt (fun y ↦ p₀ y + 2 * p₁ y) (p₀ + (2 : ℝ) • p₁) x
        exact p₀.hasFDerivAt.add (p₁.hasFDerivAt.const_mul 2)
    exact e.symm.toContinuousLinearMap.hasFDerivAt.comp x hf
  have hT_gateaux : ∀ x, HasGateauxDerivAt T (L x) x := fun x ↦
    (hT_fderiv x).hasGateauxDerivAt
  have hT_diff : ∀ x, GateauxDifferentiableAt ℝ T x := fun x ↦
    (hT_gateaux x).gateauxDifferentiableAt
  have hL_apply : ∀ x h : EuclideanSpace ℝ (Fin 2),
      (L x h).ofLp 0 = (2 + 3 * x.ofLp 0 ^ 2) * h.ofLp 0 - h.ofLp 1 ∧
      (L x h).ofLp 1 = h.ofLp 0 + 2 * h.ofLp 1 := by
    intro x h
    constructor <;> simp [L, df, e, p₀, p₁]
  have hT_str : IsStronglyMonotoneOperator 2 T := by
    rw [isStronglyMonotoneOperator_iff_forall_smul_one_le_symmJacobian hT_diff]
    intro x
    rw [(hT_gateaux x).gateauxDeriv, smul_one_le_symmJacobian_iff]
    intro h
    have h01 := hL_apply x h
    have hinner : ⟪h, L x h⟫_ℝ =
        (2 + 3 * x.ofLp 0 ^ 2) * h.ofLp 0 ^ 2 + 2 * h.ofLp 1 ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_two, h01.1, h01.2]
      ring
    have hnorm : ‖h‖ ^ 2 = h.ofLp 0 ^ 2 + h.ofLp 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_two]
      ring
    rw [hinner, hnorm]
    nlinarith [sq_nonneg (x.ofLp 0 * h.ofLp 0)]
  have hnot_symm :
      jacobianMatrix (gateauxDeriv ℝ T 0) ≠ (jacobianMatrix (gateauxDeriv ℝ T 0))ᵀ := by
    rw [(hT_gateaux 0).gateauxDeriv]
    intro hsym
    have hentry := congr_fun (congr_fun hsym 0) 1
    rw [Matrix.transpose_apply] at hentry
    have hcol : ∀ j : Fin 2, ∀ i : Fin 2,
        jacobianMatrix (L 0) i j = (L 0 (WithLp.toLp 2 (Pi.single j 1))).ofLp i := by
      intro j i
      have hm := congr_fun (jacobianMatrix_mulVec (L 0) (WithLp.toLp 2 (Pi.single j 1))) i
      simpa [Matrix.mulVec_single] using hm
    rw [hcol 1 0, hcol 0 1] at hentry
    have h01 := (hL_apply 0 (WithLp.toLp 2 (Pi.single 1 1))).1
    have h10 := (hL_apply 0 (WithLp.toLp 2 (Pi.single 0 1))).2
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), PiLp.zero_apply] at h01 h10
    linarith
  have hbij : Function.Bijective T :=
    bijective_of_gateauxDifferentiable_isStronglyMonotone hT_diff two_pos hT_str
  exact ⟨T, hT_diff, hT_str, hnot_symm, hbij⟩

end CounterexampleAndWitness

end Papers.arxiv_2404_00390
