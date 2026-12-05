module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyoti, Lalit Kumar Vashisht, "Operators for
   matrix-valued Riesz bases over LCA groups", arXiv:2410.09446,
   https://arxiv.org/abs/2410.09446, DOI: https://doi.org/10.1007/s00025-025-02541-z. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.ZMod
public import Papers.arxiv_2410_09446.DualRieszAndExamples
public import Papers.arxiv_2410_09446.RieszConstructions

/-!
# Unconditional Positivity Converse, Sharpness Counterexamples, and Joint Non-Vacuity Witnesses

Sharpness, boundary, and non-vacuity results for operator constructions of matrix-valued Riesz bases
on `MatrixL2 G μ s r` inside `Papers.arxiv_2410_09446`:

1. Unconditional converse `isPositive_of_maps_dual` of the dual-Riesz-basis positivity
   characterization: any matrix-adjointable bounded `ℂ`-linear operator mapping a matrix-valued
   Riesz basis to its dual Riesz basis is positive, without assuming bijectivity or `[Infinite G]`.
2. Totalization-independent (`∀ c : ℂ`) disproofs showing that the unnormalized operator numerators
   in the unitary normalization constructions vanish identically at `T = 0` (self-adjoint),
   `T = 1` (self-adjoint bijection), and `T = I • 1` (skew-adjoint bijection), so no scalar
   rescaling produces a matrix-valued Riesz basis on `MatrixL2 ℝ volume 2 2`.
3. Finite locally compact abelian group counterexample on `G = ZMod 2` equipped with discrete
   topology and counting Haar measure (`Measure.count`), showing that `[Infinite G]` is essential
   for the forward direction of `isPositive_iff_maps_dual`.
4. Explicit non-scalar column-scaling operator `colScaleWitnessOp` on `MatrixL2 ℝ volume 2 2`
   simultaneously inhabiting all operator-class Riesz-basis constructions and positivity
   characterizations on the intended infinite-dimensional non-commutative domain.

## Main declarations

* `isPositive_of_maps_dual`: unconditional converse proving `T.IsPositive` from a dual
  matrix-valued Riesz basis pair mapped by `T`.
* `not_isMatrixRieszBasis_smul_thsa2_numerator_at_zero`,
  `not_isMatrixRieszBasis_smul_clarefii_omega34_numerator_at_one`,
  `not_isMatrixRieszBasis_smul_clarefii_omega12_numerator_at_I`:
  totalization-independent (`∀ c : ℂ`) vanishing-numerator counterexamples on
  `MatrixL2 ℝ volume 2 2`.
* `instBorelSpaceZMod`, `isAddHaarMeasure_count_zmod`,
  `finite_lca_counterexample_mainthmI_zmod_two`: discrete Borel and counting Haar structure on
  `ZMod n` and finite-LCA counterexample on `ZMod 2`.
* `colScaleWitnessDiag`, `colScaleWitnessMatCLM`, `colScaleWitnessOp`, `coeFn_colScaleWitnessOp`,
  `not_eq_smul_one_colScaleWitnessOp`, `isMatrixAdjointable_colScaleWitnessOp`,
  `bijective_colScaleWitnessOp`, `norm_colScaleWitnessOp_lt_one`,
  `joint_nonvacuity_matrixL2_real_two`: explicit non-scalar column-scaling witness and joint
  non-vacuity theorem on `MatrixL2 ℝ volume 2 2`.

## Source correspondence

* `main.tex`:
  * `\label{thpi}`,
    `\label{clarefii}` (lines 227–300 and 374–459): joint intended-domain witness
    `colScaleWitnessOp` and `joint_nonvacuity_matrixL2_real_two`; vanishing-numerator disproofs
    `not_isMatrixRieszBasis_smul_thsa2_numerator_at_zero`,
    `not_isMatrixRieszBasis_smul_clarefii_omega34_numerator_at_one`,
    `not_isMatrixRieszBasis_smul_clarefii_omega12_numerator_at_I`.
  * `\label{mainthmI}` (lines 508–533): unconditional converse `isPositive_of_maps_dual` and
    finite-LCA boundary counterexample `finite_lca_counterexample_mainthmI_zmod_two`.

## Formalization Notes

* Statement discrepancies in `\label{thsa2}` and `\label{clarefii}` (`main.tex`, lines 439–459):
  at `T = 0` in `\label{thsa2}`, `T = 1` in `\Omega_3, \Omega_4` of `\label{clarefii}`, and
  `T = i • 1` in `\Omega_1, \Omega_2` of `\label{clarefii}`, the unnormalized operator numerators
  vanish identically, so for every scalar `c : ℂ` their `c`-multiples fail to map
  `realDiagMatrixOrthonormalBasis` to a matrix-valued Riesz basis.
* Finite-group boundary in `\label{mainthmI}` (`main.tex`, lines 508–533): `G = ZMod 2` with the
  discrete topology and counting measure `Measure.count` is a nontrivial metrizable $\sigma$-compact
  locally compact abelian group with additive Haar measure on which `T = 1` is bijective,
  matrix-adjointable, and positive, yet admits no `ℕ`-indexed dual matrix-valued Riesz basis pair
  on `MatrixL2 (ZMod 2) Measure.count 2 2`.
-/

public section
noncomputable section

namespace Papers.arxiv_2410_09446

open Filter Set Topology ContinuousLinearMap MeasureTheory
open scoped ENNReal NNReal InnerProduct InnerProductSpace ComplexConjugate
open scoped Matrix Matrix.Norms.Frobenius Papers.arxiv_2410_09446

/-- Every discrete `ZMod n` equipped with its discrete `MeasurableSpace` is a `BorelSpace`. -/
scoped instance instBorelSpaceZMod (n : ℕ) : BorelSpace (ZMod n) :=
  ⟨borel_eq_top_of_discrete.symm⟩

/-! ### 1. Unconditional Converse of Dual-Riesz-Basis Positivity Characterization -/

section UnconditionalConverse

/-- Any matrix-adjointable bounded `ℂ`-linear operator `T` on `MatrixL2 G μ s r` that maps a
matrix-valued Riesz basis `F` to its dual matrix-valued Riesz basis `G_` is positive, without
assuming a priori that `T` is bijective or that `(G, μ)` is an infinite locally compact group. -/
theorem isPositive_of_maps_dual {G : Type*} [MeasurableSpace G] {μ : Measure G} {s r : ℕ}
    {ι : Type*} {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r} (hT_adj : IsMatrixAdjointable T)
    (hmaps : ∃ (F G_ : ι → MatrixL2 G μ s r), IsDualMatrixRieszPair F G_ ∧ ∀ k, T (F k) = G_ k) :
    T.IsPositive := by
  rcases hmaps with ⟨F, G_, hpair, hTFG⟩
  rcases isDualMatrixRieszPair_iff.mp hpair with ⟨U, E, hU_bij, hE, hU_adj, hF, hG⟩
  let eU := ContinuousLinearEquiv.ofBijective U (LinearMap.ker_eq_bot.mpr hU_bij.1)
    (LinearMap.range_eq_top.mpr hU_bij.2)
  obtain ⟨hadj_inv, -, -⟩ := isMatrixAdjointable_symm_adjoint hU_bij hU_adj
  have hTU : T.comp U = ((eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)†) :=
    hE.eq_of_isMatrixAdjointable (hT_adj.comp hU_adj) hadj_inv fun k ↦ by
      rw [ContinuousLinearMap.comp_apply, ← hF k, hTFG k, hG k, dualMatrixRieszBasis_def]
  have hT_eq : T = ((eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)†) *
      (eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) := by
    ext1 f
    calc
      T f = (T.comp U) (eU.symm f) := congrArg T (eU.apply_symm_apply f).symm
      _ = (((eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)†) *
            (eU.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)) f := by rw [hTU]; rfl
  rw [hT_eq]
  exact isPositive_adjoint_mul_self _

end UnconditionalConverse

/-! ### 2. Vanishing-Numerator Disproofs on $L^2(\mathbb{R}, \mathbb{C}^{2 \times 2})$ -/

section VanishingNumeratorDisproofs
attribute [local instance 10000] Module.complexToReal NormedSpace.complexToReal
  IsScalarTower.complexToReal SMulCommClass.complexToReal

private lemma realDiagBasis_zero_ne_zero : realDiagMatrixOrthonormalBasis 0 ≠ 0 := fun h0 ↦ by
  have htr := congrArg Matrix.trace
    (h0 ▸ isMatrixOrthonormalBasis_realDiagMatrixOrthonormalBasis.1 0)
  simp at htr

private lemma not_isMatrixRieszBasis_zero_on_real :
    ¬ IsMatrixRieszBasis (fun _ : ℕ ↦ (0 : MatrixL2 ℝ volume 2 2)) := by
  have hzero : (fun _ : ℕ ↦ (0 : MatrixL2 ℝ volume 2 2)) =
      fun k ↦ (0 : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2)
        (realDiagMatrixOrthonormalBasis k) := rfl
  rw [hzero, isMatrixRieszBasis_map_iff_bijective
    isMatrixOrthonormalBasis_realDiagMatrixOrthonormalBasis isMatrixAdjointable_zero]
  exact fun hbij ↦ realDiagBasis_zero_ne_zero (hbij.1 (by simp))

private lemma one_ne_zero_matrixL2_real :
    (1 : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2) ≠ 0 := fun h0 ↦
  realDiagBasis_zero_ne_zero
    (by simpa using congrArg (fun S ↦ S (realDiagMatrixOrthonormalBasis 0)) h0)

/-- At `T = 0` on `MatrixL2 ℝ volume 2 2`, `T` is self-adjoint and matrix-adjointable, yet both
unnormalized operator numerators `T ± I • CFC.sqrt (‖T‖ ^ 2 • 1 - T ^ 2)` vanish identically, so
for every scalar `c : ℂ` neither `c`-rescaled family is a matrix-valued Riesz basis. -/
theorem not_isMatrixRieszBasis_smul_thsa2_numerator_at_zero :
    let T : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2 := 0
    IsSelfAdjoint T ∧ IsMatrixAdjointable T ∧
      ∀ c : ℂ,
        ¬ IsMatrixRieszBasis (fun k ↦
          (c • (T + Complex.I • CFC.sqrt ((‖T‖ : ℂ) ^ 2 • 1 - T ^ 2)))
            (realDiagMatrixOrthonormalBasis k)) ∧
        ¬ IsMatrixRieszBasis (fun k ↦
          (c • (T - Complex.I • CFC.sqrt ((‖T‖ : ℂ) ^ 2 • 1 - T ^ 2)))
            (realDiagMatrixOrthonormalBasis k)) := by
  intro T
  refine ⟨by rw [IsSelfAdjoint, star_eq_adjoint]; exact map_zero _, isMatrixAdjointable_zero,
    fun c ↦ ⟨?_, ?_⟩⟩
  · simpa [T] using not_isMatrixRieszBasis_zero_on_real
  · simpa [T] using not_isMatrixRieszBasis_zero_on_real

/-- At `T = 1` on `MatrixL2 ℝ volume 2 2`, `T` is nonzero, bijective, self-adjoint, and
matrix-adjointable, yet both unnormalized operator numerators
`T - T† ∓ CFC.sqrt (‖T - T†‖ ^ 2 • 1 + (T - T†) ^ 2)` vanish identically, so for every scalar
`c : ℂ` neither `c`-rescaled family is a matrix-valued Riesz basis. -/
theorem not_isMatrixRieszBasis_smul_clarefii_omega34_numerator_at_one :
    let T : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2 := 1
    Function.Bijective T ∧ IsSelfAdjoint T ∧ IsMatrixAdjointable T ∧ T ≠ 0 ∧
      ∀ c : ℂ,
        ¬ IsMatrixRieszBasis (fun k ↦
          (c • (T - T† - CFC.sqrt ((‖T - T†‖ : ℂ) ^ 2 • 1 + (T - T†) ^ 2)))
            (realDiagMatrixOrthonormalBasis k)) ∧
        ¬ IsMatrixRieszBasis (fun k ↦
          (c • (T - T† + CFC.sqrt ((‖T - T†‖ : ℂ) ^ 2 • 1 + (T - T†) ^ 2)))
            (realDiagMatrixOrthonormalBasis k)) := by
  intro T
  refine ⟨Function.bijective_id, IsSelfAdjoint.one _, isMatrixAdjointable_one,
    one_ne_zero_matrixL2_real, fun c ↦ ⟨?_, ?_⟩⟩
  · simpa [T, ContinuousLinearMap.adjoint_one] using not_isMatrixRieszBasis_zero_on_real
  · simpa [T, ContinuousLinearMap.adjoint_one] using not_isMatrixRieszBasis_zero_on_real

/-- At `T = I • 1` on `MatrixL2 ℝ volume 2 2`, `T` is nonzero, bijective, and matrix-adjointable,
yet both unnormalized operator numerators
`T + T† ± I • CFC.sqrt (‖T + T†‖ ^ 2 • 1 - (T + T†) ^ 2)` vanish identically, so for every scalar
`c : ℂ` neither `c`-rescaled family is a matrix-valued Riesz basis. -/
theorem not_isMatrixRieszBasis_smul_clarefii_omega12_numerator_at_I :
    let T : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2 := Complex.I • 1
    Function.Bijective T ∧ IsMatrixAdjointable T ∧ T ≠ 0 ∧
      ∀ c : ℂ,
        ¬ IsMatrixRieszBasis (fun k ↦
          (c • (T + T† + Complex.I • CFC.sqrt ((‖T + T†‖ : ℂ) ^ 2 • 1 - (T + T†) ^ 2)))
            (realDiagMatrixOrthonormalBasis k)) ∧
        ¬ IsMatrixRieszBasis (fun k ↦
          (c • (T + T† - Complex.I • CFC.sqrt ((‖T + T†‖ : ℂ) ^ 2 • 1 - (T + T†) ^ 2)))
            (realDiagMatrixOrthonormalBasis k)) := by
  intro T
  have hbij : Function.Bijective T :=
    Function.bijective_iff_has_inverse.mpr
      ⟨(-Complex.I) • (1 : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2),
        fun f ↦ by simp [T, smul_smul], fun f ↦ by simp [T, smul_smul]⟩
  have hne : T ≠ 0 := smul_ne_zero Complex.I_ne_zero one_ne_zero_matrixL2_real
  have hsum : T + T† = 0 := by simp [T, map_smulₛₗ, ContinuousLinearMap.adjoint_one]
  refine ⟨hbij, isMatrixAdjointable_one.smul Complex.I, hne, fun c ↦ ⟨?_, ?_⟩⟩
  · simpa [hsum] using not_isMatrixRieszBasis_zero_on_real
  · simpa [hsum] using not_isMatrixRieszBasis_zero_on_real

end VanishingNumeratorDisproofs

/-! ### 3. Finite-LCA Boundary Witness on $\mathbb{Z}/2\mathbb{Z}$ (`ZMod 2`) -/

section FiniteLCABoundary

/-- Counting measure `Measure.count` is an additive Haar measure on every finite discrete group
`ZMod n` (`n ≠ 0`). -/
scoped instance isAddHaarMeasure_count_zmod (n : ℕ) [NeZero n] :
    (Measure.count : Measure (ZMod n)).IsAddHaarMeasure where
  open_pos U _ hUne := by
    obtain ⟨x, hx⟩ := hUne
    have h1 : (1 : ℝ≥0∞) ≤ Measure.count U := by
      calc
        (1 : ℝ≥0∞) = Measure.count ({x} : Set (ZMod n)) := (Measure.count_singleton x).symm
        _ ≤ Measure.count U := measure_mono (Set.singleton_subset_iff.mpr hx)
    exact (zero_lt_one.trans_le h1).ne'

/-- On the finite discrete locally compact abelian group `ZMod 2` equipped with counting Haar
measure `Measure.count`, both `ZMod 2` and `MatrixL2 (ZMod 2) Measure.count 2 2` are nontrivial and
`T = 1` is bijective, matrix-adjointable, and positive, yet no `ℕ`-indexed dual matrix-valued Riesz
basis pair exists (`[Infinite G]` cannot be dropped in `isPositive_iff_maps_dual`). -/
theorem finite_lca_counterexample_mainthmI_zmod_two :
    Nontrivial (ZMod 2) ∧
      Nontrivial (MatrixL2 (ZMod 2) Measure.count 2 2) ∧
      IsTopologicalAddGroup (ZMod 2) ∧
      LocallyCompactSpace (ZMod 2) ∧
      TopologicalSpace.MetrizableSpace (ZMod 2) ∧
      SigmaCompactSpace (ZMod 2) ∧
      BorelSpace (ZMod 2) ∧
      (Measure.count : Measure (ZMod 2)).IsAddHaarMeasure ∧
      let T : MatrixL2 (ZMod 2) Measure.count 2 2 →L[ℂ]
        MatrixL2 (ZMod 2) Measure.count 2 2 := 1
      Function.Bijective T ∧ IsMatrixAdjointable T ∧ T.IsPositive ∧
        ¬ ∃ (F G_ : ℕ → MatrixL2 (ZMod 2) Measure.count 2 2),
          IsDualMatrixRieszPair F G_ ∧ ∀ k, T (F k) = G_ k := by
  have hfin : (Measure.count : Measure (ZMod 2)) {(0 : ZMod 2)} ≠ ⊤ := by simp
  let φ : Lp ℂ 2 (Measure.count : Measure (ZMod 2)) :=
    indicatorConstLp 2 (MeasurableSet.singleton (0 : ZMod 2)) hfin (1 : ℂ)
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hnorm : ‖φ‖ = 1 := by
      rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
      simp [Measure.real]
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hnt_mat : Nontrivial (MatrixL2 (ZMod 2) Measure.count 2 2) := by
    refine ⟨matrixSingleLpCLM 0 0 φ, 0, fun h ↦ hφ_ne ?_⟩
    simpa using congrArg (matrixEntryLpCLM 0 0) h
  have htop_grp : IsTopologicalAddGroup (ZMod 2) :=
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  refine ⟨inferInstance, hnt_mat, htop_grp, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Function.bijective_id, isMatrixAdjointable_one,
    ContinuousLinearMap.isPositive_one, ?_⟩
  rintro ⟨F, G_, hpair, -⟩
  rcases isMatrixRieszBasis_iff.mp hpair.isMatrixRieszBasis_fst with ⟨U, E, hE, -⟩
  exact not_isMatrixOrthonormalBasis_of_finite (G := ZMod 2) Measure.count 2 2 E hE

end FiniteLCABoundary

/-! ### 4. Non-Scalar Intended-Domain Witness on $L^2(\mathbb{R}, \mathbb{C}^{2 \times 2})$ -/

section JointNonVacuityWitness
attribute [local instance 10000] Module.complexToReal NormedSpace.complexToReal
  IsScalarTower.complexToReal SMulCommClass.complexToReal

private lemma fin_two_eq_zero_or_one (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> simp

private lemma frobenius_norm_sq_eq (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖M‖ ^ 2 = ∑ i : Fin 2, ∑ j : Fin 2, ‖M i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Real.rpow_two _

private def rightDiagMatCLM (d : Fin 2 → ℂ) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ j : Fin 2, ‖d j‖ ^ 2 ≤ C ^ 2) :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A * Matrix.diagonal d
      map_add' := fun A B ↦ Matrix.add_mul A B (Matrix.diagonal d)
      map_smul' := fun c A ↦ Matrix.smul_mul c A (Matrix.diagonal d) }
    C fun A ↦ by
      refine le_of_sq_le_sq ?_ (mul_nonneg hC0 (norm_nonneg A))
      rw [mul_pow, frobenius_norm_sq_eq, frobenius_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_diagonal, norm_mul, mul_pow]
      nlinarith [hC j, sq_nonneg ‖A i j‖]

private def rightDiagOp (d : Fin 2 → ℂ) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ j : Fin 2, ‖d j‖ ^ 2 ≤ C ^ 2) :
    MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2 :=
  (rightDiagMatCLM d C hC0 hC).compLpL 2 volume

private lemma coeFn_rightDiagOp (d : Fin 2 → ℂ) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ j : Fin 2, ‖d j‖ ^ 2 ≤ C ^ 2) (f : MatrixL2 ℝ volume 2 2) :
    ⇑(rightDiagOp d C hC0 hC f) =ᵐ[volume] fun x ↦ f x * Matrix.diagonal d :=
  (rightDiagMatCLM d C hC0 hC).coeFn_compLpL f

private lemma norm_rightDiagOp_le (d : Fin 2 → ℂ) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ j : Fin 2, ‖d j‖ ^ 2 ≤ C ^ 2) :
    ‖rightDiagOp d C hC0 hC‖ ≤ C :=
  ((rightDiagMatCLM d C hC0 hC).norm_compLpL_le).trans
    (LinearMap.mkContinuous_norm_le _ hC0 _)

private lemma matrixEntryLpCLM_rightDiagOp (d : Fin 2 → ℂ) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ j : Fin 2, ‖d j‖ ^ 2 ≤ C ^ 2) (f : MatrixL2 ℝ volume 2 2) (i j : Fin 2) :
    matrixEntryLpCLM i j (rightDiagOp d C hC0 hC f) = d j • matrixEntryLpCLM i j f := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_matrixEntryLpCLM i j (rightDiagOp d C hC0 hC f),
    coeFn_rightDiagOp d C hC0 hC f,
    Lp.coeFn_smul (d j) (matrixEntryLpCLM i j f),
    coeFn_matrixEntryLpCLM i j f] with x h1 h2 h3 h4
  rw [h1, h2, Matrix.mul_diagonal, h3, Pi.smul_apply, h4, smul_eq_mul, mul_comm]

private lemma isMatrixAdjointable_rightDiagOp (d : Fin 2 → ℂ) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ j : Fin 2, ‖d j‖ ^ 2 ≤ C ^ 2) :
    IsMatrixAdjointable (rightDiagOp d C hC0 hC) := by
  rw [isMatrixAdjointable_iff_map_matrix_smul]
  intro M f
  rw [Lp.ext_iff]
  filter_upwards [coeFn_rightDiagOp d C hC0 hC (M • f), coeFn_matrix_smul M f,
    coeFn_matrix_smul M (rightDiagOp d C hC0 hC f),
    coeFn_rightDiagOp d C hC0 hC f] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, Matrix.mul_assoc]

private lemma adjoint_rightDiagOp (d : Fin 2 → ℂ) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ j : Fin 2, ‖d j‖ ^ 2 ≤ C ^ 2) :
    (rightDiagOp d C hC0 hC)† =
      rightDiagOp (star d) C hC0 (fun j ↦ by simpa using hC j) := by
  ext1 g
  refine ext_inner_left ℂ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_matrixL2EntryEquiv,
    ← inner_matrixL2EntryEquiv]
  simp only [Matrix.frobenius_inner_def, matrixL2EntryEquiv_apply, matrixEntryLpCLM_rightDiagOp,
    Pi.star_apply, inner_smul_left, inner_smul_right, RCLike.star_def]

/-- Distinct non-real complex column multipliers `1/3 + i/4` and `1/2 - i/5` used to construct
`MeasureTheory.colScaleWitnessOp`. -/
@[expose] def colScaleWitnessDiag : Fin 2 → ℂ :=
  ![(1 / 3 : ℂ) + (1 / 4 : ℂ) * Complex.I, (1 / 2 : ℂ) - (1 / 5 : ℂ) * Complex.I]

/-- Definitional equation for `MeasureTheory.colScaleWitnessDiag`. -/
theorem colScaleWitnessDiag_def :
    colScaleWitnessDiag =
      ![(1 / 3 : ℂ) + (1 / 4 : ℂ) * Complex.I, (1 / 2 : ℂ) - (1 / 5 : ℂ) * Complex.I] := rfl

@[simp, grind =]
theorem colScaleWitnessDiag_zero :
    colScaleWitnessDiag 0 = (1 / 3 : ℂ) + (1 / 4 : ℂ) * Complex.I := rfl

@[simp, grind =]
theorem colScaleWitnessDiag_one :
    colScaleWitnessDiag 1 = (1 / 2 : ℂ) - (1 / 5 : ℂ) * Complex.I := rfl

private lemma three_fifths_nonneg : (0 : ℝ) ≤ 3 / 5 := by norm_num

private lemma norm_colScaleWitnessDiag_sq_zero : ‖colScaleWitnessDiag 0‖ ^ 2 = 25 / 144 := by
  rw [← Complex.normSq_eq_norm_sq, colScaleWitnessDiag_zero]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.add_im, Complex.mul_im]
  norm_num

private lemma norm_colScaleWitnessDiag_sq_one : ‖colScaleWitnessDiag 1‖ ^ 2 = 29 / 100 := by
  rw [← Complex.normSq_eq_norm_sq, colScaleWitnessDiag_one]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.sub_im, Complex.mul_im]
  norm_num

private lemma norm_colScaleWitnessDiag_sq_le (j : Fin 2) :
    ‖colScaleWitnessDiag j‖ ^ 2 ≤ (3 / 5 : ℝ) ^ 2 := by
  rcases fin_two_eq_zero_or_one j with rfl | rfl
  · rw [norm_colScaleWitnessDiag_sq_zero]; norm_num
  · rw [norm_colScaleWitnessDiag_sq_one]; norm_num

/-- Continuous `ℂ`-linear right-multiplication on `Matrix (Fin 2) (Fin 2) ℂ` by
`Matrix.diagonal colScaleWitnessDiag`. -/
def colScaleWitnessMatCLM : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  rightDiagMatCLM colScaleWitnessDiag (3 / 5) three_fifths_nonneg norm_colScaleWitnessDiag_sq_le

/-- Definitional formula for `MeasureTheory.colScaleWitnessMatCLM`. -/
theorem colScaleWitnessMatCLM_def (A : Matrix (Fin 2) (Fin 2) ℂ) :
    colScaleWitnessMatCLM A = A * Matrix.diagonal colScaleWitnessDiag := by rfl

@[simp, grind =]
theorem colScaleWitnessMatCLM_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    colScaleWitnessMatCLM A i j = A i j * colScaleWitnessDiag j := by
  rw [colScaleWitnessMatCLM_def, Matrix.mul_diagonal]

/-- Explicit non-scalar bounded `ℂ`-linear operator on `MatrixL2 ℝ volume 2 2` acting by pointwise
right-multiplication by
`Matrix.diagonal ![(1 / 3 : ℂ) + (1 / 4 : ℂ) * Complex.I, (1 / 2 : ℂ) - (1 / 5 : ℂ) * Complex.I]`.
-/
def colScaleWitnessOp : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2 :=
  colScaleWitnessMatCLM.compLpL 2 volume

/-- Definitional equation for `MeasureTheory.colScaleWitnessOp`. -/
theorem colScaleWitnessOp_def : colScaleWitnessOp = colScaleWitnessMatCLM.compLpL 2 volume := by
  rfl

/-- Almost-everywhere pointwise formula for `colScaleWitnessOp` as right-multiplication by
`Matrix.diagonal ![(1 / 3 : ℂ) + (1 / 4 : ℂ) * Complex.I, (1 / 2 : ℂ) - (1 / 5 : ℂ) * Complex.I]`.
-/
theorem coeFn_colScaleWitnessOp (f : MatrixL2 ℝ volume 2 2) :
    ⇑(colScaleWitnessOp f) =ᵐ[volume] fun x ↦
      f x * Matrix.diagonal
        ![(1 / 3 : ℂ) + (1 / 4 : ℂ) * Complex.I, (1 / 2 : ℂ) - (1 / 5 : ℂ) * Complex.I] :=
  coeFn_rightDiagOp colScaleWitnessDiag (3 / 5) three_fifths_nonneg
    norm_colScaleWitnessDiag_sq_le f

@[simp, grind =]
theorem matrixEntryLpCLM_colScaleWitnessOp (f : MatrixL2 ℝ volume 2 2) (i j : Fin 2) :
    matrixEntryLpCLM i j (colScaleWitnessOp f) =
      colScaleWitnessDiag j • matrixEntryLpCLM i j f :=
  matrixEntryLpCLM_rightDiagOp colScaleWitnessDiag (3 / 5) three_fifths_nonneg
    norm_colScaleWitnessDiag_sq_le f i j

private lemma matrixEntryLpCLM_adjoint_colScaleWitnessOp (f : MatrixL2 ℝ volume 2 2)
    (i j : Fin 2) :
    matrixEntryLpCLM i j ((colScaleWitnessOp†) f) =
      star (colScaleWitnessDiag j) • matrixEntryLpCLM i j f := by
  have heq : colScaleWitnessOp =
      rightDiagOp colScaleWitnessDiag (3 / 5) three_fifths_nonneg
        norm_colScaleWitnessDiag_sq_le := rfl
  rw [heq, adjoint_rightDiagOp, matrixEntryLpCLM_rightDiagOp, Pi.star_apply]

/-- `colScaleWitnessOp` is adjointable with respect to the matrix-valued inner product. -/
theorem isMatrixAdjointable_colScaleWitnessOp : IsMatrixAdjointable colScaleWitnessOp :=
  isMatrixAdjointable_rightDiagOp colScaleWitnessDiag (3 / 5) three_fifths_nonneg
    norm_colScaleWitnessDiag_sq_le

/-- `colScaleWitnessOp` is a strict contraction (`‖colScaleWitnessOp‖ < 1`). -/
theorem norm_colScaleWitnessOp_lt_one : ‖colScaleWitnessOp‖ < 1 :=
  (norm_rightDiagOp_le colScaleWitnessDiag (3 / 5) three_fifths_nonneg
    norm_colScaleWitnessDiag_sq_le).trans_lt (by norm_num)

/-- `colScaleWitnessOp` is bijective on `MatrixL2 ℝ volume 2 2`. -/
theorem bijective_colScaleWitnessOp : Function.Bijective colScaleWitnessOp := by
  have hd0 : colScaleWitnessDiag 0 ≠ 0 := by
    intro h0
    have hsq := norm_colScaleWitnessDiag_sq_zero
    rw [h0, norm_zero] at hsq
    norm_num at hsq
  have hd1 : colScaleWitnessDiag 1 ≠ 0 := by
    intro h1
    have hsq := norm_colScaleWitnessDiag_sq_one
    rw [h1, norm_zero] at hsq
    norm_num at hsq
  have hinv_bd : ∀ j : Fin 2, ‖(colScaleWitnessDiag j)⁻¹‖ ^ 2 ≤ (3 : ℝ) ^ 2 := fun j ↦ by
    rw [norm_inv, inv_pow]
    rcases fin_two_eq_zero_or_one j with rfl | rfl
    · rw [norm_colScaleWitnessDiag_sq_zero]; norm_num
    · rw [norm_colScaleWitnessDiag_sq_one]; norm_num
  let invOp := rightDiagOp (fun j ↦ (colScaleWitnessDiag j)⁻¹) 3 (by norm_num) hinv_bd
  refine Function.bijective_iff_has_inverse.mpr ⟨invOp, fun f ↦ ?_, fun f ↦ ?_⟩
  · apply matrixL2EntryEquiv.injective
    ext i j : 2
    rw [matrixL2EntryEquiv_apply, matrixL2EntryEquiv_apply, matrixEntryLpCLM_rightDiagOp,
      matrixEntryLpCLM_colScaleWitnessOp, smul_smul]
    rcases fin_two_eq_zero_or_one j with rfl | rfl
    · rw [inv_mul_cancel₀ hd0, one_smul]
    · rw [inv_mul_cancel₀ hd1, one_smul]
  · apply matrixL2EntryEquiv.injective
    ext i j : 2
    rw [matrixL2EntryEquiv_apply, matrixL2EntryEquiv_apply, matrixEntryLpCLM_colScaleWitnessOp,
      matrixEntryLpCLM_rightDiagOp, smul_smul]
    rcases fin_two_eq_zero_or_one j with rfl | rfl
    · rw [mul_inv_cancel₀ hd0, one_smul]
    · rw [mul_inv_cancel₀ hd1, one_smul]

private lemma col_multiplier_ne_zero_and_nonscalar
    {T : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2} {m : Fin 2 → ℂ}
    (hm_entry : ∀ (f : MatrixL2 ℝ volume 2 2) (i j : Fin 2),
      matrixEntryLpCLM i j (T f) = m j • matrixEntryLpCLM i j f) :
    (m 0 ≠ 0 → T ≠ 0) ∧ (m 0 ≠ m 1 → ∀ c : ℂ, T ≠ c • 1) := by
  have hfin : (volume : Measure ℝ) (Set.Ioo 0 1) ≠ ⊤ := by simp
  let φ : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Ioo hfin 1
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hnorm : ‖φ‖ = 1 := by
      rw [norm_indicatorConstLp (by norm_num) (by norm_num)]; simp [Measure.real]
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  refine ⟨fun hm0 hT0 ↦ ?_, fun hne c hTc ↦ hne ?_⟩
  · have heq := congrArg (matrixEntryLpCLM 0 0)
      (congrArg (fun S ↦ S (matrixSingleLpCLM 0 0 φ)) hT0)
    simp only [hm_entry, matrixEntryLpCLM_matrixSingleLpCLM, and_self, ↓reduceIte, zero_apply,
      map_zero] at heq
    exact smul_ne_zero hm0 hφ_ne heq
  · have heq0 := congrArg (matrixEntryLpCLM 0 0)
      (congrArg (fun S ↦ S (matrixSingleLpCLM 0 0 φ)) hTc)
    have heq1 := congrArg (matrixEntryLpCLM 0 1)
      (congrArg (fun S ↦ S (matrixSingleLpCLM 0 1 φ)) hTc)
    simp only [hm_entry, smul_apply, one_apply_eq_self, map_smul,
      matrixEntryLpCLM_matrixSingleLpCLM, and_self, ↓reduceIte] at heq0 heq1
    have hsub0 : (m 0 - c) • φ = 0 := by rw [sub_smul, heq0, sub_self]
    have hsub1 : (m 1 - c) • φ = 0 := by rw [sub_smul, heq1, sub_self]
    have hc0 : m 0 = c := sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_right hφ_ne)
    have hc1 : m 1 = c := sub_eq_zero.mp ((smul_eq_zero.mp hsub1).resolve_right hφ_ne)
    exact hc0.trans hc1.symm

/-- `colScaleWitnessOp` is not a scalar multiple of the identity operator. -/
theorem not_eq_smul_one_colScaleWitnessOp (c : ℂ) : colScaleWitnessOp ≠ c • 1 := by
  refine (col_multiplier_ne_zero_and_nonscalar matrixEntryLpCLM_colScaleWitnessOp).2 ?_ c
  intro h
  have hre := congrArg Complex.re h
  simp only [colScaleWitnessDiag_zero, colScaleWitnessDiag_one, Complex.add_re, Complex.sub_re,
    Complex.mul_re, Complex.I_re, Complex.I_im] at hre
  norm_num at hre

/-- Joint intended-domain non-vacuity on `MatrixL2 ℝ volume 2 2`: the explicit non-scalar
column-scaling contraction `U = colScaleWitnessOp`, its non-scalar self-adjoint sum `S = U + U†`,
and its non-scalar positive Gram operator `P = U† * U` simultaneously satisfy all hypotheses and
conclusions of the matrix-valued Riesz-basis construction theorems and the dual-Riesz-basis
positivity characterization with respect to `E = realDiagMatrixOrthonormalBasis`. -/
theorem joint_nonvacuity_matrixL2_real_two :
    let E := realDiagMatrixOrthonormalBasis
    let U := colScaleWitnessOp
    let S := U + U†
    let P := U† * U
    IsMatrixOrthonormalBasis E ∧
      (∀ c : ℂ, U ≠ c • 1) ∧ IsMatrixAdjointable U ∧ Function.Bijective U ∧ ‖U‖ < 1 ∧
      S ≠ 0 ∧ U - U† ≠ 0 ∧
      IsMatrixRieszBasis (fun k ↦ U (E k)) ∧
      IsMatrixRieszBasis (fun k ↦ (∑' n : ℕ, U ^ n) (E k)) ∧
      IsMatrixRieszBasis (fun k ↦ CFC.sqrt (U† * U) (E k)) ∧
      (∃ W Q : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2,
        IsMatrixAdjointable W ∧ Function.Bijective W ∧
          W ∈ unitary (MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2) ∧
          IsMatrixAdjointable Q ∧ Q.IsPositive ∧ Function.Bijective Q ∧ U = W ∘L Q ∧
          IsMatrixRieszBasis (fun k ↦ W (E k)) ∧ IsMatrixRieszBasis (fun k ↦ Q (E k))) ∧
      (IsMatrixRieszBasis (fun k ↦ ((1 / (‖U + U†‖ : ℂ)) •
          (U + U† + Complex.I • CFC.sqrt ((‖U + U†‖ : ℂ) ^ 2 • 1 - (U + U†) ^ 2))) (E k)) ∧
        IsMatrixRieszBasis (fun k ↦ ((1 / (‖U + U†‖ : ℂ)) •
          (U + U† - Complex.I • CFC.sqrt ((‖U + U†‖ : ℂ) ^ 2 • 1 - (U + U†) ^ 2))) (E k)) ∧
        IsMatrixRieszBasis (fun k ↦ ((-Complex.I / (‖U - U†‖ : ℂ)) •
          (U - U† - CFC.sqrt ((‖U - U†‖ : ℂ) ^ 2 • 1 + (U - U†) ^ 2))) (E k)) ∧
        IsMatrixRieszBasis (fun k ↦ ((-Complex.I / (‖U - U†‖ : ℂ)) •
          (U - U† + CFC.sqrt ((‖U - U†‖ : ℂ) ^ 2 • 1 + (U - U†) ^ 2))) (E k))) ∧
      ((∀ c : ℂ, S ≠ c • 1) ∧ IsSelfAdjoint S ∧ IsMatrixAdjointable S ∧
        IsMatrixRieszBasis (fun k ↦ (1 + jordanPosPart S) (E k)) ∧
        IsMatrixRieszBasis (fun k ↦ (1 + jordanNegPart S) (E k)) ∧
        IsMatrixRieszBasis (fun k ↦
          ((1 / (‖S‖ : ℂ)) • (S + Complex.I • CFC.sqrt ((‖S‖ : ℂ) ^ 2 • 1 - S ^ 2))) (E k)) ∧
        IsMatrixRieszBasis (fun k ↦
          ((1 / (‖S‖ : ℂ)) • (S - Complex.I • CFC.sqrt ((‖S‖ : ℂ) ^ 2 • 1 - S ^ 2))) (E k))) ∧
      ((∀ c : ℂ, P ≠ c • 1) ∧ P.IsPositive ∧ Function.Bijective P ∧ IsMatrixAdjointable P ∧
        IsMatrixAdjointable (CFC.sqrt P) ∧
        IsMatrixRieszBasis (fun k ↦ (1 + P) (E k)) ∧
        (∀ n : ℕ, IsMatrixRieszBasis (fun k ↦ (∑ j ∈ Finset.range (n + 1), P ^ j) (E k))) ∧
        IsMatrixRieszBasis (fun k ↦ P (E k)) ∧
        IsMatrixRieszBasis (fun k ↦ CFC.sqrt P (E k)) ∧
        (∀ n : ℕ, IsMatrixRieszBasis (fun k ↦ iteratedSqrt n P (E k))) ∧
        (∃ F G_ : ℕ → MatrixL2 ℝ volume 2 2,
          IsDualMatrixRieszPair F G_ ∧ ∀ k, P (F k) = G_ k)) := by
  intro E U S P
  have hE : IsMatrixOrthonormalBasis E := isMatrixOrthonormalBasis_realDiagMatrixOrthonormalBasis
  have hU_adj : IsMatrixAdjointable U := isMatrixAdjointable_colScaleWitnessOp
  have hU_bij : Function.Bijective U := bijective_colScaleWitnessOp
  have hU_norm : ‖U‖ < 1 := norm_colScaleWitnessOp_lt_one
  have hS_entry : ∀ (f : MatrixL2 ℝ volume 2 2) (i j : Fin 2),
      matrixEntryLpCLM i j (S f) =
        (colScaleWitnessDiag j + star (colScaleWitnessDiag j)) • matrixEntryLpCLM i j f := by
    intro f i j
    simp only [S, U, add_apply, map_add, matrixEntryLpCLM_colScaleWitnessOp,
      matrixEntryLpCLM_adjoint_colScaleWitnessOp, add_smul]
  have hD_entry : ∀ (f : MatrixL2 ℝ volume 2 2) (i j : Fin 2),
      matrixEntryLpCLM i j ((U - U†) f) =
        (colScaleWitnessDiag j - star (colScaleWitnessDiag j)) • matrixEntryLpCLM i j f := by
    intro f i j
    simp only [U, sub_apply, map_sub, matrixEntryLpCLM_colScaleWitnessOp,
      matrixEntryLpCLM_adjoint_colScaleWitnessOp, sub_smul]
  have hP_entry : ∀ (f : MatrixL2 ℝ volume 2 2) (i j : Fin 2),
      matrixEntryLpCLM i j (P f) =
        (star (colScaleWitnessDiag j) * colScaleWitnessDiag j) • matrixEntryLpCLM i j f := by
    intro f i j
    simp only [P, U, mul_apply_eq_comp, matrixEntryLpCLM_adjoint_colScaleWitnessOp,
      matrixEntryLpCLM_colScaleWitnessOp, smul_smul]
  have hS_ne : S ≠ 0 :=
    (col_multiplier_ne_zero_and_nonscalar hS_entry).1 fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [colScaleWitnessDiag_zero, RCLike.star_def, Complex.add_re, Complex.conj_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.zero_re] at hre
      norm_num at hre
  have hS_nonscalar : ∀ c : ℂ, S ≠ c • 1 :=
    (col_multiplier_ne_zero_and_nonscalar hS_entry).2 fun h ↦ by
      have hre := congrArg Complex.re h
      simp only [colScaleWitnessDiag_zero, colScaleWitnessDiag_one, RCLike.star_def,
        Complex.add_re, Complex.sub_re, Complex.conj_re, Complex.mul_re, Complex.I_re,
        Complex.I_im] at hre
      norm_num at hre
  have hD_ne : U - U† ≠ 0 :=
    (col_multiplier_ne_zero_and_nonscalar hD_entry).1 fun h0 ↦ by
      have him := congrArg Complex.im h0
      simp only [colScaleWitnessDiag_zero, RCLike.star_def, Complex.sub_im, Complex.add_im,
        Complex.conj_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_im] at him
      norm_num at him
  have hP_nonscalar : ∀ c : ℂ, P ≠ c • 1 :=
    (col_multiplier_ne_zero_and_nonscalar hP_entry).2 fun h ↦ by
      have h0 : star (colScaleWitnessDiag 0) * colScaleWitnessDiag 0 =
          ((‖colScaleWitnessDiag 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have h1 : star (colScaleWitnessDiag 1) * colScaleWitnessDiag 1 =
          ((‖colScaleWitnessDiag 1‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [h0, h1, norm_colScaleWitnessDiag_sq_zero, norm_colScaleWitnessDiag_sq_one] at h
      norm_num at h
  have hS_sa : IsSelfAdjoint S := isSelfAdjoint_add_adjoint U
  have hS_adj : IsMatrixAdjointable S := hU_adj.add (IsMatrixAdjointable.adjoint.mpr hU_adj)
  have hP_pos : P.IsPositive := isPositive_adjoint_mul_self U
  have hP_bij : Function.Bijective P := bijective_adjoint_mul_self hU_bij
  have hP_adj : IsMatrixAdjointable P := (IsMatrixAdjointable.adjoint.mpr hU_adj).mul hU_adj
  have hS_jordan := isMatrixRieszBasis_jordan_pair hS_sa hS_adj hE
  have hS_thsa2 := isMatrixRieszBasis_inv_norm_smul_add_and_sub_I_smul_cfcSqrt hS_sa hS_ne hS_adj hE
  refine ⟨hE, not_eq_smul_one_colScaleWitnessOp, hU_adj, hU_bij, hU_norm, hS_ne, hD_ne,
    hE.isMatrixRieszBasis_map hU_bij hU_adj,
    isMatrixRieszBasis_tsum_pow_of_norm_lt_one hU_adj hU_norm hE,
    isMatrixRieszBasis_cfcSqrt_adjoint_mul_self hE hU_bij hU_adj,
    exists_polar_isMatrixRieszBasis_pair hE hU_bij hU_adj,
    isMatrixRieszBasis_omega_four hE hU_adj hS_ne hD_ne,
    ⟨hS_nonscalar, hS_sa, hS_adj, hS_jordan.1, hS_jordan.2, hS_thsa2.1, hS_thsa2.2⟩,
    ⟨hP_nonscalar, hP_pos, hP_bij, hP_adj, isMatrixAdjointable_cfcSqrt hP_pos hP_adj,
      isMatrixRieszBasis_one_add_of_isPositive hP_pos hP_adj hE,
      isMatrixRieszBasis_geom_sum_of_isPositive hP_pos hP_adj hE,
      hE.isMatrixRieszBasis_adjoint_mul_self hU_bij hU_adj,
      isMatrixRieszBasis_cfcSqrt_of_bijective hP_bij hP_pos hP_adj hE,
      isMatrixRieszBasis_iteratedSqrt hE hP_bij hP_adj hP_pos,
      (isPositive_iff_maps_dual volume 2 2 hP_bij hP_adj).mp hP_pos⟩⟩

end JointNonVacuityWitness

end Papers.arxiv_2410_09446
end
