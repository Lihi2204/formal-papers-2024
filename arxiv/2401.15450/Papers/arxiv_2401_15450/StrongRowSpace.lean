module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akram Aldroubi, Rocio Diaz Martin, Le Gong,
   Javad Mashreghi, Ivan Medri, "Characterization of frames for source recovery from dynamical
   samples", arXiv:2401.15450, https://arxiv.org/abs/2401.15450. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

/-!
# Strong Row-Convergent Operator Space and Reconstruction Operator

Operator-matrix theory of $\mathcal{B}(\ell^2, \ell^\infty)$, its closed subspace
$\mathcal{B}^s(\ell^2, \ell^\infty)$ of operators with norm-convergent rows in $\ell^2(\mathbb{N})$,
optimal Bessel bounds, the Bessel-synthesis characterization of $\mathcal{B}^s(\ell^2, \ell^\infty)$
with its infinite-dimensionality sharpness dichotomy, and the canonical bounded linear
reconstruction operator $\mathcal{R}_{\mathcal{G}} : \mathcal{B}^s(\ell^2, \ell^\infty) \to
\mathcal{H}$.

## Main declarations

- Canonical matrix and row operators (`Papers.arxiv_2401_15450`): `l2LinftyMatrixEntry`,
  `hasSum_l2LinftyMatrixEntry_mul`, `tsum_l2LinftyMatrixEntry_mul`,
  `memℓp_l2LinftyMatrixEntry`, `summable_norm_l2LinftyMatrixEntry_sq`, `l2LinftyRow`,
  `l2LinftyRowCLM`, `norm_l2LinftyRow_le`, `bddAbove_range_norm_l2LinftyRow`,
  `bddAbove_range_sqrt_tsum_l2LinftyMatrixEntry`, `norm_l2_to_linfty_eq_iSup_norm_row`,
  `norm_l2_to_linfty_eq_iSup_row`, `ofBoundedL2Rows`, `constRowCLM`, `norm_constRowCLM`.
- Strong row-convergent subspace (`Papers.arxiv_2401_15450`): `strongRowSubspace`,
  `mem_strongRowSubspace_iff`, `mem_strongRowSubspace_iff_cauchySeq`,
  `constRowCLM_mem_strongRowSubspace`, `ofBoundedL2Rows_mem_strongRowSubspace_of_tendsto`,
  `isClosed_strongRowSubspace`, `instCompleteSpaceStrongRowSubspace`, `strongRowLimit`,
  `tendsto_l2LinftyRow_strongRowLimit`, `strongRowLimit_ofBoundedL2Rows_eq_of_tendsto`,
  `norm_strongRowLimit_le`, `norm_strongRowLimit`.
- Optimal Bessel bound (`Papers.arxiv_2401_15450`): `optimalBesselBound`, `bddBelow_besselBounds`,
  `optimalBesselBound_nonneg`, `isLeast_optimalBesselBound`,
  `isBesselFamily_optimalBesselBound`, `optimalBesselBound_le`,
  `optimalBesselBound_eq_norm_analysisCLM_sq`, `synthesisCLM_eq_of_isBesselFamily`,
  `optimalBesselBound_eq_norm_synthesisCLM_sq`, `norm_synthesisCLM_eq_sqrt_optimalBesselBound`.
- Bessel row-synthesis characterization and sharpness (`Papers.arxiv_2401_15450`):
  `hasSum_l2LinftyMatrixEntry_smul`, `tendsto_sum_range_l2LinftyMatrixEntry_smul`,
  `tendsto_rowSynthesis_of_mem_strongRowSubspace`,
  `mem_strongRowSubspace_iff_forall_bessel_tendsto`, `l2ToLinftyInclusionCLM`,
  `not_mem_strongRowSubspace_l2ToLinftyInclusionCLM`, `IsBesselFamily.summable_norm_sq`,
  `tendsto_rowSynthesis_l2ToLinftyInclusionCLM_zero`,
  `forall_mem_strongRowSubspace_iff_iff_not_finiteDimensional`,
  `not_finiteDimensional_lp_nat_two`.
- Strong-row reconstruction operator (`Papers.arxiv_2401_15450`): `strongRowReconCLM`,
  `strongRowReconCLM_apply_eq_synthesisCLM`, `tendsto_rowSynthesis_strongRowReconCLM`,
  `strongRowReconCLM_ofBoundedL2Rows_eq_of_tendsto`,
  `strongRowReconCLM_eq_of_isBesselFamily`, `norm_strongRowReconCLM`.

## Source correspondence

From `main.tex`:

- Lines 231–238 (Definition 2.3): `Papers.arxiv_2401_15450.strongRowSubspace`,
  `Papers.arxiv_2401_15450.mem_strongRowSubspace_iff`, `Papers.arxiv_2401_15450.strongRowLimit`.
- Lines 317–333, 530–578 (Theorem 3.1):
  `Papers.arxiv_2401_15450.optimalBesselBound`, `Papers.arxiv_2401_15450.strongRowReconCLM`,
  `Papers.arxiv_2401_15450.strongRowReconCLM_apply_eq_synthesisCLM`,
  `Papers.arxiv_2401_15450.tendsto_rowSynthesis_strongRowReconCLM`,
  `Papers.arxiv_2401_15450.strongRowReconCLM_eq_of_isBesselFamily`,
  `Papers.arxiv_2401_15450.norm_strongRowReconCLM`.
- Lines 399–451 (Lemma 4.1): `Papers.arxiv_2401_15450.l2LinftyMatrixEntry`,
  `Papers.arxiv_2401_15450.hasSum_l2LinftyMatrixEntry_mul`,
  `Papers.arxiv_2401_15450.memℓp_l2LinftyMatrixEntry`, `Papers.arxiv_2401_15450.l2LinftyRow`,
  `Papers.arxiv_2401_15450.norm_l2_to_linfty_eq_iSup_row`,
  `Papers.arxiv_2401_15450.norm_l2_to_linfty_eq_iSup_norm_row`,
  `Papers.arxiv_2401_15450.ofBoundedL2Rows`, `Papers.arxiv_2401_15450.constRowCLM`,
  `Papers.arxiv_2401_15450.norm_constRowCLM`.
- Lines 455–493 (Lemma 4.4):
  `Papers.arxiv_2401_15450.hasSum_l2LinftyMatrixEntry_smul`,
  `Papers.arxiv_2401_15450.tendsto_sum_range_l2LinftyMatrixEntry_smul`,
  `Papers.arxiv_2401_15450.tendsto_rowSynthesis_of_mem_strongRowSubspace`,
  `Papers.arxiv_2401_15450.mem_strongRowSubspace_iff_forall_bessel_tendsto`,
  `Papers.arxiv_2401_15450.forall_mem_strongRowSubspace_iff_iff_not_finiteDimensional`.
- Lines 496–526 (Corollary 4.5): `Papers.arxiv_2401_15450.isClosed_strongRowSubspace`,
  `Papers.arxiv_2401_15450.instCompleteSpaceStrongRowSubspace`.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2401_15450

/-! ### 1. Canonical matrix representation and `ℓ² → ℓ^∞` row operators -/

section MatrixAndRows

/-- Canonical `(i, j)` matrix entry `D (lp.single 2 j 1) i` of a bounded linear operator
`D : ℓ²(ℕ, ℂ) →L[ℂ] ℓ^∞(ℕ, ℂ)`. -/
def l2LinftyMatrixEntry (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤) (i j : ℕ) : ℂ :=
  D (lp.single 2 j 1) i

/-- Definitional equation for `Papers.arxiv_2401_15450.l2LinftyMatrixEntry`. -/
theorem l2LinftyMatrixEntry_def (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤)
    (i j : ℕ) : l2LinftyMatrixEntry D i j = D (lp.single 2 j 1) i := by rfl

/-- Evaluation of `InnerProductSpace.l2LinftyMatrixEntry` at `(i, j)`. -/
@[simp, grind =]
theorem l2LinftyMatrixEntry_apply (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤)
    (i j : ℕ) : l2LinftyMatrixEntry D i j = D (lp.single 2 j 1) i := by rfl

/-- Coordinatewise `HasSum` expansion `(D x) i = ∑' j, l2LinftyMatrixEntry D i j * x j` for any
bounded linear operator `D : ℓ²(ℕ, ℂ) →L[ℂ] ℓ^∞(ℕ, ℂ)` and `x : ℓ²(ℕ, ℂ)`. -/
theorem hasSum_l2LinftyMatrixEntry_mul (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (i : ℕ) :
    HasSum (fun j ↦ l2LinftyMatrixEntry D i j * x j) (D x i) := by
  let φ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ℂ := (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) ⊤ i).comp D
  have hs := φ.hasSum (lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num) x)
  have hterm : ∀ j : ℕ, φ (lp.single 2 j (x j)) = l2LinftyMatrixEntry D i j * x j := fun j ↦ by
    have hsingle : lp.single 2 j (x j) = x j • (lp.single 2 j (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2) := by
      ext k; simp [lp.single_apply, Pi.single_apply]
    rw [hsingle, map_smul, smul_eq_mul, mul_comm]; rfl
  simp_rw [hterm] at hs
  exact hs

/-- Coordinatewise series formula `∑' j, l2LinftyMatrixEntry D i j * x j = D x i`. -/
theorem tsum_l2LinftyMatrixEntry_mul (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (i : ℕ) :
    (∑' j : ℕ, l2LinftyMatrixEntry D i j * x j) = D x i :=
  (hasSum_l2LinftyMatrixEntry_mul D x i).tsum_eq

/-- Two operators in `ℓ²(ℕ, ℂ) →L[ℂ] ℓ^∞(ℕ, ℂ)` with identical canonical matrix entries are
equal. -/
theorem eq_of_l2LinftyMatrixEntry_eq {D₁ D₂ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤}
    (h : ∀ i j : ℕ, l2LinftyMatrixEntry D₁ i j = l2LinftyMatrixEntry D₂ i j) : D₁ = D₂ := by
  ext x i
  rw [← tsum_l2LinftyMatrixEntry_mul D₁ x i, ← tsum_l2LinftyMatrixEntry_mul D₂ x i]
  simp_rw [h]

private def rieszRowDual (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤) (i : ℕ) :
    lp (fun _ : ℕ ↦ ℂ) 2 :=
  (InnerProductSpace.toDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).symm
    ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) ⊤ i).comp D)

private lemma conj_rieszRowDual_apply (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤)
    (i j : ℕ) : conj (rieszRowDual D i j) = l2LinftyMatrixEntry D i j := by
  have h : ⟪rieszRowDual D i, (lp.single 2 j 1 : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ =
      ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) ⊤ i).comp D) (lp.single 2 j 1) :=
    InnerProductSpace.toDual_symm_apply
  rw [lp.inner_single_right, RCLike.inner_apply, one_mul] at h
  exact h

private lemma norm_rieszRowDual_apply (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤)
    (i j : ℕ) : ‖rieszRowDual D i j‖ = ‖l2LinftyMatrixEntry D i j‖ := by
  rw [← conj_rieszRowDual_apply, RCLike.norm_conj]

private lemma norm_rieszRowDual_le (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤)
    (i : ℕ) : ‖rieszRowDual D i‖ ≤ ‖D‖ := by
  rw [rieszRowDual, LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D) fun x ↦ ?_
  exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (D x) i).trans (D.le_opNorm x)

/-- Every row `j ↦ l2LinftyMatrixEntry D i j` of `D : ℓ²(ℕ, ℂ) →L[ℂ] ℓ^∞(ℕ, ℂ)` belongs to
`ℓ²(ℕ, ℂ)`. -/
theorem memℓp_l2LinftyMatrixEntry (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤)
    (i : ℕ) : Memℓp (l2LinftyMatrixEntry D i) 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hsum : Summable (fun j ↦ ‖rieszRowDual D i j‖ ^ (2 : ℝ)) := by
    simpa [h2] using (lp.memℓp (rieszRowDual D i)).summable (by rw [h2]; positivity)
  refine memℓp_gen ?_
  rw [h2]
  simp_rw [← norm_rieszRowDual_apply]
  exact hsum

/-- Square-summability `∑' j, ‖l2LinftyMatrixEntry D i j‖ ^ 2 < ∞` of each row of
`D : ℓ²(ℕ, ℂ) →L[ℂ] ℓ^∞(ℕ, ℂ)`. -/
theorem summable_norm_l2LinftyMatrixEntry_sq
    (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤) (i : ℕ) :
    Summable (fun j ↦ ‖l2LinftyMatrixEntry D i j‖ ^ 2) := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  simpa [h2, Real.rpow_two] using
    (memℓp_l2LinftyMatrixEntry D i).summable (by rw [h2]; positivity)

/-- The `i`-th row of `D : ℓ²(ℕ, ℂ) →L[ℂ] ℓ^∞(ℕ, ℂ)` packaged as an element of `ℓ²(ℕ, ℂ)`. -/
def l2LinftyRow (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤) (i : ℕ) :
    lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨l2LinftyMatrixEntry D i, memℓp_l2LinftyMatrixEntry D i⟩

/-- Definitional equation for `Papers.arxiv_2401_15450.l2LinftyRow`. -/
theorem l2LinftyRow_def (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤) (i : ℕ) :
    l2LinftyRow D i = ⟨l2LinftyMatrixEntry D i, memℓp_l2LinftyMatrixEntry D i⟩ := by rfl

/-- Coordinate evaluation `l2LinftyRow D i j = l2LinftyMatrixEntry D i j`. -/
@[simp, grind =]
theorem l2LinftyRow_apply (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤) (i j : ℕ) :
    l2LinftyRow D i j = l2LinftyMatrixEntry D i j := by rfl

/-- The `i`-th row of the zero operator is `0`. -/
@[simp]
theorem l2LinftyRow_zero (i : ℕ) :
    l2LinftyRow (0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤) i = 0 := by
  ext j; simp

/-- Additivity of `l2LinftyRow` in the operator `D`. -/
@[simp]
theorem l2LinftyRow_add (D₁ D₂ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤) (i : ℕ) :
    l2LinftyRow (D₁ + D₂) i = l2LinftyRow D₁ i + l2LinftyRow D₂ i := by
  ext j; simp

/-- Subtraction preservation of `l2LinftyRow` in the operator `D`. -/
@[simp]
theorem l2LinftyRow_sub (D₁ D₂ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤) (i : ℕ) :
    l2LinftyRow (D₁ - D₂) i = l2LinftyRow D₁ i - l2LinftyRow D₂ i := by
  ext j; simp

/-- Negation preservation of `l2LinftyRow` in the operator `D`. -/
@[simp]
theorem l2LinftyRow_neg (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤) (i : ℕ) :
    l2LinftyRow (-D) i = -l2LinftyRow D i := by
  ext j; simp

/-- Scalar-multiplication preservation of `l2LinftyRow` in the operator `D`. -/
@[simp]
theorem l2LinftyRow_smul (c : ℂ) (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤)
    (i : ℕ) : l2LinftyRow (c • D) i = c • l2LinftyRow D i := by
  ext j; simp

/-- Squared `ℓ²` norm of the `i`-th row `l2LinftyRow D i`. -/
theorem norm_l2LinftyRow_sq (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤) (i : ℕ) :
    ‖l2LinftyRow D i‖ ^ 2 = ∑' j : ℕ, ‖l2LinftyMatrixEntry D i j‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (l2LinftyRow D i)
  rw [h2] at h
  simpa [Real.rpow_two, l2LinftyRow_def] using h

/-- Explicit `ℓ²` norm formula `‖l2LinftyRow D i‖ = √(∑' j, ‖l2LinftyMatrixEntry D i j‖ ^ 2)`. -/
theorem norm_l2LinftyRow_eq_sqrt_tsum (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤)
    (i : ℕ) :
    ‖l2LinftyRow D i‖ = Real.sqrt (∑' j : ℕ, ‖l2LinftyMatrixEntry D i j‖ ^ 2) := by
  rw [← norm_l2LinftyRow_sq, Real.sqrt_sq (norm_nonneg _)]

private lemma norm_l2LinftyRow_eq_norm_rieszRowDual
    (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤) (i : ℕ) :
    ‖l2LinftyRow D i‖ = ‖rieszRowDual D i‖ := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (rieszRowDual D i)
  rw [h2] at h
  have hsq : ‖l2LinftyRow D i‖ ^ 2 = ‖rieszRowDual D i‖ ^ 2 := by
    rw [norm_l2LinftyRow_sq]
    simpa [Real.rpow_two, norm_rieszRowDual_apply] using h.symm
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- Uniform row bound `‖l2LinftyRow D i‖ ≤ ‖D‖` for every `i : ℕ`. -/
theorem norm_l2LinftyRow_le (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤) (i : ℕ) :
    ‖l2LinftyRow D i‖ ≤ ‖D‖ := by
  rw [norm_l2LinftyRow_eq_norm_rieszRowDual]
  exact norm_rieszRowDual_le D i

/-- Extraction of the `i`-th row as a continuous linear map
`(ℓ²(ℕ, ℂ) →L[ℂ] ℓ^∞(ℕ, ℂ)) →L[ℂ] ℓ²(ℕ, ℂ)`. -/
def l2LinftyRowCLM (i : ℕ) :
    (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤) →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun D ↦ l2LinftyRow D i
      map_add' := fun D₁ D₂ ↦ l2LinftyRow_add D₁ D₂ i
      map_smul' := fun c D ↦ l2LinftyRow_smul c D i }
    1 (fun D ↦ by simpa using norm_l2LinftyRow_le D i)

/-- Evaluation of `l2LinftyRowCLM i` at `D`. -/
@[simp, grind =]
theorem l2LinftyRowCLM_apply (i : ℕ) (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤) :
    l2LinftyRowCLM i D = l2LinftyRow D i := by rfl

/-- Boundedness above of the family of row norms `i ↦ ‖l2LinftyRow D i‖`. -/
theorem bddAbove_range_norm_l2LinftyRow (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤) :
    BddAbove (Set.range fun i : ℕ ↦ ‖l2LinftyRow D i‖) :=
  ⟨‖D‖, by rintro _ ⟨i, rfl⟩; exact norm_l2LinftyRow_le D i⟩

/-- Boundedness above of `i ↦ √(∑' j, ‖l2LinftyMatrixEntry D i j‖ ^ 2)`. -/
theorem bddAbove_range_sqrt_tsum_l2LinftyMatrixEntry
    (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤) :
    BddAbove (Set.range fun i : ℕ ↦ Real.sqrt (∑' j : ℕ, ‖l2LinftyMatrixEntry D i j‖ ^ 2)) := by
  simp_rw [← norm_l2LinftyRow_eq_sqrt_tsum]
  exact bddAbove_range_norm_l2LinftyRow D

/-- Exact operator norm formula `‖D‖ = ⨆ i, ‖l2LinftyRow D i‖` on `ℓ²(ℕ, ℂ) →L[ℂ] ℓ^∞(ℕ, ℂ)`. -/
theorem norm_l2_to_linfty_eq_iSup_norm_row
    (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤) :
    ‖D‖ = ⨆ i : ℕ, ‖l2LinftyRow D i‖ := by
  refine le_antisymm ?_ (ciSup_le (norm_l2LinftyRow_le D))
  have hsup_nn : 0 ≤ ⨆ i : ℕ, ‖l2LinftyRow D i‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound D hsup_nn fun x ↦ ?_
  refine lp.norm_le_of_forall_le (mul_nonneg hsup_nn (norm_nonneg x)) fun i ↦ ?_
  have heval : ‖D x i‖ ≤ ‖l2LinftyRow D i‖ * ‖x‖ := by
    rw [norm_l2LinftyRow_eq_norm_rieszRowDual, rieszRowDual, LinearIsometryEquiv.norm_map]
    exact ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) ⊤ i).comp D).le_opNorm x
  exact heval.trans
    (mul_le_mul_of_nonneg_right (le_ciSup (bddAbove_range_norm_l2LinftyRow D) i) (norm_nonneg x))

/-- Exact operator norm formula `‖D‖ = ⨆ i, √(∑' j, ‖l2LinftyMatrixEntry D i j‖ ^ 2)` on
`ℓ²(ℕ, ℂ) →L[ℂ] ℓ^∞(ℕ, ℂ)`. -/
theorem norm_l2_to_linfty_eq_iSup_row
    (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤) :
    ‖D‖ = ⨆ i : ℕ, Real.sqrt (∑' j : ℕ, ‖l2LinftyMatrixEntry D i j‖ ^ 2) := by
  simp_rw [← norm_l2LinftyRow_eq_sqrt_tsum]
  exact norm_l2_to_linfty_eq_iSup_norm_row D

private def conjLpTwo (v : lp (fun _ : ℕ ↦ ℂ) 2) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun j ↦ conj (v j), by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    refine memℓp_gen ?_
    simpa [h2] using (lp.memℓp v).summable (by rw [h2]; positivity)⟩

private lemma norm_conjLpTwo (v : lp (fun _ : ℕ ↦ ℂ) 2) : ‖conjLpTwo v‖ = ‖v‖ := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have h1 : ‖conjLpTwo v‖ ^ 2 = ∑' j : ℕ, ‖v j‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (conjLpTwo v)
    rw [h2] at h; simpa [conjLpTwo, Real.rpow_two] using h
  have h2' : ‖v‖ ^ 2 = ∑' j : ℕ, ‖v j‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) v
    rw [h2] at h; simpa [Real.rpow_two] using h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (h1.trans h2'.symm)

/-- Bounded linear operator `ℓ²(ℕ, ℂ) →L[ℂ] ℓ^∞(ℕ, ℂ)` assembled from a uniformly norm-bounded
sequence of rows `r : ℕ → ℓ²(ℕ, ℂ)`. -/
def ofBoundedL2Rows (r : ℕ → lp (fun _ : ℕ ↦ ℂ) 2) (C : ℝ) (hr : ∀ i, ‖r i‖ ≤ C) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨fun i ↦ ⟪conjLpTwo (r i), x⟫_ℂ, by
          refine memℓp_infty ⟨C * ‖x‖, ?_⟩
          rintro _ ⟨i, rfl⟩
          calc ‖⟪conjLpTwo (r i), x⟫_ℂ‖ ≤ ‖conjLpTwo (r i)‖ * ‖x‖ := norm_inner_le_norm _ _
            _ = ‖r i‖ * ‖x‖ := by rw [norm_conjLpTwo]
            _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right (hr i) (norm_nonneg x)⟩
      map_add' := fun x y ↦ by ext i; exact inner_add_right _ x y
      map_smul' := fun c x ↦ by ext i; simp [inner_smul_right] }
    C
    (fun x ↦ by
      have hC : 0 ≤ C := (norm_nonneg (r 0)).trans (hr 0)
      refine lp.norm_le_of_forall_le (mul_nonneg hC (norm_nonneg x)) fun i ↦ ?_
      calc ‖⟪conjLpTwo (r i), x⟫_ℂ‖ ≤ ‖conjLpTwo (r i)‖ * ‖x‖ := norm_inner_le_norm _ _
        _ = ‖r i‖ * ‖x‖ := by rw [norm_conjLpTwo]
        _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right (hr i) (norm_nonneg x))

/-- Coordinatewise series action `(ofBoundedL2Rows r C hr x) i = ∑' j, r i j * x j`. -/
theorem ofBoundedL2Rows_apply (r : ℕ → lp (fun _ : ℕ ↦ ℂ) 2) (C : ℝ) (hr : ∀ i, ‖r i‖ ≤ C)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (i : ℕ) :
    ofBoundedL2Rows r C hr x i = ∑' j : ℕ, r i j * x j := by
  change ⟪conjLpTwo (r i), x⟫_ℂ = _
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun j ↦ ?_
  simp [conjLpTwo, mul_comm]

/-- Operator norm bound `‖ofBoundedL2Rows r C hr‖ ≤ C`. -/
theorem norm_ofBoundedL2Rows_le (r : ℕ → lp (fun _ : ℕ ↦ ℂ) 2) (C : ℝ) (hr : ∀ i, ‖r i‖ ≤ C) :
    ‖ofBoundedL2Rows r C hr‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ ((norm_nonneg (r 0)).trans (hr 0)) _

/-- Action of `ofBoundedL2Rows r C hr` on a basis vector `lp.single 2 j a`. -/
@[simp, grind =]
theorem ofBoundedL2Rows_single_apply (r : ℕ → lp (fun _ : ℕ ↦ ℂ) 2) (C : ℝ)
    (hr : ∀ i, ‖r i‖ ≤ C) (j : ℕ) (a : ℂ) (i : ℕ) :
    ofBoundedL2Rows r C hr (lp.single 2 j a) i = r i j * a := by
  change ⟪conjLpTwo (r i), lp.single 2 j a⟫_ℂ = r i j * a
  rw [lp.inner_single_right]
  simp [conjLpTwo, mul_comm]

/-- The `i`-th matrix row function of `ofBoundedL2Rows r C hr` equals `r i`. -/
@[simp, grind =]
theorem l2LinftyMatrixEntry_ofBoundedL2Rows (r : ℕ → lp (fun _ : ℕ ↦ ℂ) 2) (C : ℝ)
    (hr : ∀ i, ‖r i‖ ≤ C) (i : ℕ) :
    l2LinftyMatrixEntry (ofBoundedL2Rows r C hr) i = r i := by
  ext j; simp

/-- The `i`-th `ℓ²` row of `ofBoundedL2Rows r C hr` equals `r i`. -/
@[simp, grind =]
theorem l2LinftyRow_ofBoundedL2Rows (r : ℕ → lp (fun _ : ℕ ↦ ℂ) 2) (C : ℝ)
    (hr : ∀ i, ‖r i‖ ≤ C) (i : ℕ) :
    l2LinftyRow (ofBoundedL2Rows r C hr) i = r i := by
  ext j; simp

/-- Bounded linear operator `ℓ²(ℕ, ℂ) →L[ℂ] ℓ^∞(ℕ, ℂ)` all of whose rows equal `d : ℓ²(ℕ, ℂ)`. -/
def constRowCLM (d : lp (fun _ : ℕ ↦ ℂ) 2) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤ :=
  ofBoundedL2Rows (fun _ ↦ d) ‖d‖ (fun _ ↦ le_rfl)

/-- Definitional equation for `Papers.arxiv_2401_15450.constRowCLM`. -/
theorem constRowCLM_def (d : lp (fun _ : ℕ ↦ ℂ) 2) :
    constRowCLM d = ofBoundedL2Rows (fun _ ↦ d) ‖d‖ (fun _ ↦ le_rfl) := by rfl

/-- Every `ℓ²` row of `constRowCLM d` equals `d`. -/
@[simp, grind =]
theorem l2LinftyRow_constRowCLM (d : lp (fun _ : ℕ ↦ ℂ) 2) (i : ℕ) :
    l2LinftyRow (constRowCLM d) i = d := by
  simp [constRowCLM_def]

/-- Every matrix row function of `constRowCLM d` equals `d`. -/
@[simp, grind =]
theorem l2LinftyMatrixEntry_constRowCLM (d : lp (fun _ : ℕ ↦ ℂ) 2) (i : ℕ) :
    l2LinftyMatrixEntry (constRowCLM d) i = d := by
  simp [constRowCLM_def]

/-- Exact operator norm `‖constRowCLM d‖ = ‖d‖`. -/
theorem norm_constRowCLM (d : lp (fun _ : ℕ ↦ ℂ) 2) : ‖constRowCLM d‖ = ‖d‖ := by
  rw [norm_l2_to_linfty_eq_iSup_norm_row]
  simp [ciSup_const]

end MatrixAndRows

/-! ### 2. The strong row-convergent subspace `strongRowSubspace` and `strongRowLimit` -/

section StrongRowSubspace

/-- Closed subspace of `ℓ²(ℕ, ℂ) →L[ℂ] ℓ^∞(ℕ, ℂ)` consisting of operators whose rows converge
in the `ℓ²(ℕ, ℂ)` norm as `i → ∞`. -/
def strongRowSubspace : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤) where
  carrier := {D | ∃ t : lp (fun _ : ℕ ↦ ℂ) 2, Tendsto (l2LinftyRow D) atTop (𝓝 t)}
  zero_mem' := ⟨0, (funext l2LinftyRow_zero).symm ▸ tendsto_const_nhds⟩
  add_mem' := fun ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ ↦
    ⟨t₁ + t₂, (funext (l2LinftyRow_add _ _)).symm ▸ ht₁.add ht₂⟩
  smul_mem' := fun c _ ⟨t, ht⟩ ↦
    ⟨c • t, (funext (l2LinftyRow_smul c _)).symm ▸ ht.const_smul c⟩

/-- Membership in `strongRowSubspace` is equivalent to `ℓ²` norm convergence of `l2LinftyRow D`. -/
@[simp, grind =]
theorem mem_strongRowSubspace_iff {D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤} :
    D ∈ strongRowSubspace ↔
      ∃ t : lp (fun _ : ℕ ↦ ℂ) 2, Tendsto (l2LinftyRow D) atTop (𝓝 t) := by rfl

/-- Cauchy-sequence characterization of membership in `strongRowSubspace`. -/
theorem mem_strongRowSubspace_iff_cauchySeq
    {D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤} :
    D ∈ strongRowSubspace ↔ CauchySeq (l2LinftyRow D) :=
  ⟨fun ⟨_, ht⟩ ↦ ht.cauchySeq, cauchySeq_tendsto_of_complete⟩

/-- Every constant-row operator `constRowCLM d` belongs to `strongRowSubspace`. -/
theorem constRowCLM_mem_strongRowSubspace (d : lp (fun _ : ℕ ↦ ℂ) 2) :
    constRowCLM d ∈ strongRowSubspace :=
  ⟨d, (funext (l2LinftyRow_constRowCLM d)).symm ▸ tendsto_const_nhds⟩

/-- Characterization of `ofBoundedL2Rows r C hr ∈ strongRowSubspace` via `ℓ²` convergence of `r`. -/
theorem ofBoundedL2Rows_mem_strongRowSubspace_iff (r : ℕ → lp (fun _ : ℕ ↦ ℂ) 2) (C : ℝ)
    (hr : ∀ i, ‖r i‖ ≤ C) :
    ofBoundedL2Rows r C hr ∈ strongRowSubspace ↔
      ∃ t : lp (fun _ : ℕ ↦ ℂ) 2, Tendsto r atTop (𝓝 t) := by
  rw [mem_strongRowSubspace_iff, funext (l2LinftyRow_ofBoundedL2Rows r C hr)]

/-- If `r : ℕ → ℓ²(ℕ, ℂ)` is bounded and converges in `ℓ²` to `t`, then `ofBoundedL2Rows r C hr`
belongs to `strongRowSubspace`. -/
theorem ofBoundedL2Rows_mem_strongRowSubspace_of_tendsto
    {r : ℕ → lp (fun _ : ℕ ↦ ℂ) 2} {C : ℝ} (hr : ∀ i, ‖r i‖ ≤ C)
    {t : lp (fun _ : ℕ ↦ ℂ) 2} (ht : Tendsto r atTop (𝓝 t)) :
    ofBoundedL2Rows r C hr ∈ strongRowSubspace :=
  (ofBoundedL2Rows_mem_strongRowSubspace_iff r C hr).mpr ⟨t, ht⟩

/-- The strong row-convergent subspace `strongRowSubspace` is closed in the operator norm
topology of `ℓ²(ℕ, ℂ) →L[ℂ] ℓ^∞(ℕ, ℂ)`. -/
theorem isClosed_strongRowSubspace :
    IsClosed (strongRowSubspace : Set (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤)) := by
  rw [← closure_subset_iff_isClosed]
  intro D hD
  rw [SetLike.mem_coe, mem_strongRowSubspace_iff_cauchySeq, Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨D', hD'_mem, hdist⟩ := Metric.mem_closure_iff.mp hD (ε / 3) (by positivity)
  rw [dist_eq_norm] at hdist
  have hcauchy : CauchySeq (l2LinftyRow D') :=
    mem_strongRowSubspace_iff_cauchySeq.mp hD'_mem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy (ε / 3) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hdecomp : l2LinftyRow D m - l2LinftyRow D n =
      l2LinftyRow (D - D') m + (l2LinftyRow D' m - l2LinftyRow D' n) -
        l2LinftyRow (D - D') n := by
    simp only [l2LinftyRow_sub]; abel
  have hm_le : ‖l2LinftyRow (D - D') m‖ < ε / 3 := (norm_l2LinftyRow_le (D - D') m).trans_lt hdist
  have hn_le : ‖l2LinftyRow (D - D') n‖ < ε / 3 := (norm_l2LinftyRow_le (D - D') n).trans_lt hdist
  have hmid : ‖l2LinftyRow D' m - l2LinftyRow D' n‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN m hm n hn
  rw [hdecomp]
  calc ‖l2LinftyRow (D - D') m + (l2LinftyRow D' m - l2LinftyRow D' n) -
          l2LinftyRow (D - D') n‖
      ≤ ‖l2LinftyRow (D - D') m + (l2LinftyRow D' m - l2LinftyRow D' n)‖ +
          ‖l2LinftyRow (D - D') n‖ := norm_sub_le _ _
    _ ≤ ‖l2LinftyRow (D - D') m‖ + ‖l2LinftyRow D' m - l2LinftyRow D' n‖ +
          ‖l2LinftyRow (D - D') n‖ := by gcongr; exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- `strongRowSubspace` inherits the operator-norm `SeminormedAddCommGroup` structure. -/
instance instSeminormedAddCommGroupStrongRowSubspace :
    SeminormedAddCommGroup strongRowSubspace :=
  Submodule.seminormedAddCommGroup strongRowSubspace

/-- `strongRowSubspace` inherits the operator-norm `NormedAddCommGroup` structure. -/
instance instNormedAddCommGroupStrongRowSubspace :
    NormedAddCommGroup strongRowSubspace :=
  Submodule.normedAddCommGroup strongRowSubspace

/-- `strongRowSubspace` inherits the operator-norm `NormedSpace ℂ` structure. -/
instance instNormedSpaceStrongRowSubspace : NormedSpace ℂ strongRowSubspace :=
  Submodule.normedSpace strongRowSubspace

/-- `strongRowSubspace` is a complete Banach space under the inherited operator norm. -/
instance instCompleteSpaceStrongRowSubspace : CompleteSpace strongRowSubspace :=
  isClosed_strongRowSubspace.completeSpace_coe

private def strongRowLimitFun (D : strongRowSubspace) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  D.2.choose

private lemma tendsto_strongRowLimitFun (D : strongRowSubspace) :
    Tendsto (l2LinftyRow D.1) atTop (𝓝 (strongRowLimitFun D)) :=
  D.2.choose_spec

private lemma strongRowLimitFun_eq_of_tendsto {D : strongRowSubspace} {t : lp (fun _ : ℕ ↦ ℂ) 2}
    (ht : Tendsto (l2LinftyRow D.1) atTop (𝓝 t)) : strongRowLimitFun D = t :=
  tendsto_nhds_unique (tendsto_strongRowLimitFun D) ht

private lemma norm_strongRowLimitFun_le (D : strongRowSubspace) :
    ‖strongRowLimitFun D‖ ≤ ‖D‖ :=
  le_of_tendsto (tendsto_strongRowLimitFun D).norm
    (Eventually.of_forall fun i ↦ norm_l2LinftyRow_le D.1 i)

/-- Continuous linear map sending each `D : strongRowSubspace` to the `ℓ²` limit of its rows. -/
def strongRowLimit : strongRowSubspace →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := strongRowLimitFun
      map_add' := fun D₁ D₂ ↦ strongRowLimitFun_eq_of_tendsto <|
        (funext (l2LinftyRow_add D₁.1 D₂.1)).symm ▸
          (tendsto_strongRowLimitFun D₁).add (tendsto_strongRowLimitFun D₂)
      map_smul' := fun c D ↦ strongRowLimitFun_eq_of_tendsto <|
        (funext (l2LinftyRow_smul c D.1)).symm ▸
          (tendsto_strongRowLimitFun D).const_smul c }
    1 (fun D ↦ by simpa using norm_strongRowLimitFun_le D)

/-- The rows `l2LinftyRow D.1` of `D : strongRowSubspace` converge in `ℓ²(ℕ, ℂ)` to
`strongRowLimit D`. -/
theorem tendsto_l2LinftyRow_strongRowLimit (D : strongRowSubspace) :
    Tendsto (l2LinftyRow D.1) atTop (𝓝 (strongRowLimit D)) :=
  tendsto_strongRowLimitFun D

/-- Uniqueness of `strongRowLimit D`: if `l2LinftyRow D.1` converges to `t`, then
`strongRowLimit D = t`. -/
theorem strongRowLimit_eq_of_tendsto {D : strongRowSubspace} {t : lp (fun _ : ℕ ↦ ℂ) 2}
    (ht : Tendsto (l2LinftyRow D.1) atTop (𝓝 t)) : strongRowLimit D = t :=
  strongRowLimitFun_eq_of_tendsto ht

/-- Row limit of `ofBoundedL2Rows r C hr` when `r` converges in `ℓ²` to `t`. -/
theorem strongRowLimit_ofBoundedL2Rows_eq_of_tendsto
    {r : ℕ → lp (fun _ : ℕ ↦ ℂ) 2} {C : ℝ} (hr : ∀ i, ‖r i‖ ≤ C)
    {t : lp (fun _ : ℕ ↦ ℂ) 2} (ht : Tendsto r atTop (𝓝 t)) :
    strongRowLimit ⟨ofBoundedL2Rows r C hr,
      ofBoundedL2Rows_mem_strongRowSubspace_of_tendsto hr ht⟩ = t :=
  strongRowLimit_eq_of_tendsto ((funext (l2LinftyRow_ofBoundedL2Rows r C hr)).symm ▸ ht)

/-- Norm contraction bound `‖strongRowLimit D‖ ≤ ‖D‖` for every `D : strongRowSubspace`. -/
theorem norm_strongRowLimit_le (D : strongRowSubspace) : ‖strongRowLimit D‖ ≤ ‖D‖ :=
  norm_strongRowLimitFun_le D

/-- Row limit of `constRowCLM d` equals `d`. -/
@[simp, grind =]
theorem strongRowLimit_constRowCLM (d : lp (fun _ : ℕ ↦ ℂ) 2) :
    strongRowLimit ⟨constRowCLM d, constRowCLM_mem_strongRowSubspace d⟩ = d :=
  strongRowLimit_eq_of_tendsto ((funext (l2LinftyRow_constRowCLM d)).symm ▸ tendsto_const_nhds)

/-- Exact operator norm `‖strongRowLimit‖ = 1`. -/
theorem norm_strongRowLimit : ‖strongRowLimit‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single]
  let D₀ : strongRowSubspace := ⟨constRowCLM e₀, constRowCLM_mem_strongRowSubspace e₀⟩
  have hD₀ : ‖D₀‖ = 1 := by
    change ‖constRowCLM e₀‖ = 1
    rw [norm_constRowCLM, he₀]
  have hle := strongRowLimit.le_opNorm D₀
  rw [strongRowLimit_constRowCLM, he₀, hD₀, mul_one] at hle
  exact hle

end StrongRowSubspace

/-! ### 3. Optimal Bessel bound -/

section OptimalBesselBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Optimal Bessel bound `sInf {B : ℝ | IsBesselFamily ℂ g B}` of a sequence `g : ℕ → H`. -/
def optimalBesselBound (g : ℕ → H) : ℝ :=
  sInf {B : ℝ | IsBesselFamily ℂ g B}

/-- Definitional equation for `Papers.arxiv_2401_15450.optimalBesselBound`. -/
theorem optimalBesselBound_def (g : ℕ → H) :
    optimalBesselBound g = sInf {B : ℝ | IsBesselFamily ℂ g B} := by rfl

/-- The set of valid Bessel bounds `{B : ℝ | IsBesselFamily ℂ g B}` is bounded below by `0`. -/
theorem bddBelow_besselBounds (g : ℕ → H) : BddBelow {B : ℝ | IsBesselFamily ℂ g B} :=
  ⟨0, fun _ hB ↦ hB.nonneg⟩

/-- Nonnegativity `0 ≤ optimalBesselBound g` for every sequence `g : ℕ → H`. -/
theorem optimalBesselBound_nonneg (g : ℕ → H) : 0 ≤ optimalBesselBound g :=
  Real.sInf_nonneg fun _ hB ↦ hB.nonneg

/-- For any `B`-Bessel sequence `g : ℕ → H`, `optimalBesselBound g` is the least Bessel bound of
`g`. -/
theorem isLeast_optimalBesselBound {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B) :
    IsLeast {B' : ℝ | IsBesselFamily ℂ g B'} (optimalBesselBound g) := by
  refine ⟨isBesselFamily_iff.mpr ⟨optimalBesselBound_nonneg g, fun x ↦ ⟨hg.summable x, ?_⟩⟩,
    fun _ hB' ↦ csInf_le (bddBelow_besselBounds g) hB'⟩
  by_cases hx : ‖x‖ ^ 2 = 0
  · have hx0 : x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
    simp [hx0]
  have hx_pos : 0 < ‖x‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hx)
  rw [← div_le_iff₀ hx_pos, optimalBesselBound_def]
  exact le_csInf ⟨B, hg⟩ fun B' hB' ↦ (div_le_iff₀ hx_pos).mpr (hB'.tsum_le x)

/-- Every Bessel sequence `g : ℕ → H` is an `optimalBesselBound g`-Bessel family. -/
theorem isBesselFamily_optimalBesselBound {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B) :
    IsBesselFamily ℂ g (optimalBesselBound g) :=
  (isLeast_optimalBesselBound hg).1

/-- Minimality `optimalBesselBound g ≤ B` for every `B` with `IsBesselFamily ℂ g B`. -/
theorem optimalBesselBound_le {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B) :
    optimalBesselBound g ≤ B :=
  (isLeast_optimalBesselBound hg).2 hg

/-- The optimal Bessel bound of the zero sequence `0 : ℕ → H` is `0`. -/
@[simp]
theorem optimalBesselBound_zero : optimalBesselBound (0 : ℕ → H) = 0 := by
  have hz : IsBesselFamily ℂ (0 : ℕ → H) 0 :=
    isBesselFamily_iff.mpr ⟨le_rfl, fun x ↦ by simp⟩
  exact le_antisymm (optimalBesselBound_le hz) (optimalBesselBound_nonneg _)

/-- Independence of `IsBesselFamily.analysisCLM` from the chosen Bessel bound `B`. -/
theorem analysisCLM_eq_of_isBesselFamily {g : ℕ → H} {B₁ B₂ : ℝ}
    (hg₁ : IsBesselFamily ℂ g B₁) (hg₂ : IsBesselFamily ℂ g B₂) :
    hg₁.analysisCLM = hg₂.analysisCLM := by
  ext x j; simp

/-- The optimal Bessel bound of `g` equals the squared operator norm `‖hg.analysisCLM‖ ^ 2`. -/
theorem optimalBesselBound_eq_norm_analysisCLM_sq {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) :
    optimalBesselBound g = ‖hg.analysisCLM‖ ^ 2 := by
  refine le_antisymm ?_ ?_
  · refine optimalBesselBound_le (isBesselFamily_iff.mpr ⟨sq_nonneg _, fun x ↦ ⟨hg.summable x, ?_⟩⟩)
    rw [← hg.norm_analysisCLM_apply_sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hg.analysisCLM.le_opNorm x) 2
  · have hg₀ := isBesselFamily_optimalBesselBound hg
    have heq : hg.analysisCLM = hg₀.analysisCLM := analysisCLM_eq_of_isBesselFamily hg hg₀
    calc ‖hg.analysisCLM‖ ^ 2 = ‖hg₀.analysisCLM‖ ^ 2 := by rw [heq]
      _ ≤ (Real.sqrt (optimalBesselBound g)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hg₀.norm_analysisCLM_le 2
      _ = optimalBesselBound g := Real.sq_sqrt (optimalBesselBound_nonneg g)

/-- Exact operator norm `‖hg.analysisCLM‖ = √(optimalBesselBound g)`. -/
theorem norm_analysisCLM_eq_sqrt_optimalBesselBound {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) :
    ‖hg.analysisCLM‖ = Real.sqrt (optimalBesselBound g) := by
  rw [optimalBesselBound_eq_norm_analysisCLM_sq hg, Real.sqrt_sq (norm_nonneg _)]

end OptimalBesselBound

section OptimalBesselBoundComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Independence of `IsBesselFamily.synthesisCLM` from the chosen Bessel bound `B`. -/
theorem synthesisCLM_eq_of_isBesselFamily {g : ℕ → H} {B₁ B₂ : ℝ}
    (hg₁ : IsBesselFamily ℂ g B₁) (hg₂ : IsBesselFamily ℂ g B₂) :
    hg₁.synthesisCLM = hg₂.synthesisCLM := by
  rw [hg₁.synthesisCLM_def, hg₂.synthesisCLM_def, analysisCLM_eq_of_isBesselFamily hg₁ hg₂]

/-- The optimal Bessel bound of `g` equals the squared operator norm `‖hg.synthesisCLM‖ ^ 2`. -/
theorem optimalBesselBound_eq_norm_synthesisCLM_sq {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) :
    optimalBesselBound g = ‖hg.synthesisCLM‖ ^ 2 := by
  rw [optimalBesselBound_eq_norm_analysisCLM_sq hg, hg.synthesisCLM_def,
    LinearIsometryEquiv.norm_map]

/-- Exact operator norm `‖hg.synthesisCLM‖ = √(optimalBesselBound g)`. -/
theorem norm_synthesisCLM_eq_sqrt_optimalBesselBound {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) :
    ‖hg.synthesisCLM‖ = Real.sqrt (optimalBesselBound g) := by
  rw [optimalBesselBound_eq_norm_synthesisCLM_sq hg, Real.sqrt_sq (norm_nonneg _)]

end OptimalBesselBoundComplete

/-! ### 4. Bessel row-synthesis characterization and finite-dimensional sharpness -/

section BesselRowHelper

private lemma infinite_hilbertBasis_index_of_not_finiteDimensional
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hinf : ¬ FiniteDimensional ℂ H) {w : Type*} (b : HilbertBasis w ℂ H) :
    Infinite w := by
  rw [← not_finite_iff_infinite]
  intro hfin
  cases nonempty_fintype w
  let coeLin : lp (fun _ : w ↦ ℂ) 2 →ₗ[ℂ] (w → ℂ) :=
    { toFun := fun f i ↦ f i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective (coeLin.comp b.repr.toLinearEquiv.toLinearMap) := by
    intro x y hxy
    apply b.repr.injective
    ext i
    exact congrFun hxy i
  exact hinf (FiniteDimensional.of_injective _ hinj)

end BesselRowHelper

section BesselRowCharacterization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Unconditional `HasSum` expansion `∑' j, l2LinftyMatrixEntry D i j • g j` for the `i`-th row
synthesized against a Bessel sequence `g : ℕ → H`. -/
theorem hasSum_l2LinftyMatrixEntry_smul
    (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤)
    {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B) (i : ℕ) :
    HasSum (fun j ↦ l2LinftyMatrixEntry D i j • g j) (hg.synthesisCLM (l2LinftyRow D i)) := by
  simpa using hg.hasSum_synthesisCLM (l2LinftyRow D i)

/-- Ordered partial-sum convergence `∑ j ∈ Finset.range N, l2LinftyMatrixEntry D i j • g j →
hg.synthesisCLM (l2LinftyRow D i)` for the `i`-th row synthesized against a Bessel sequence `g`. -/
theorem tendsto_sum_range_l2LinftyMatrixEntry_smul
    (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤)
    {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B) (i : ℕ) :
    Tendsto (fun N ↦ ∑ j ∈ Finset.range N, l2LinftyMatrixEntry D i j • g j) atTop
      (𝓝 (hg.synthesisCLM (l2LinftyRow D i))) :=
  (hasSum_l2LinftyMatrixEntry_smul D hg i).tendsto_sum_nat

/-- If `D ∈ strongRowSubspace`, then for every Bessel sequence `g : ℕ → H`, the synthesized row
sequence `i ↦ hg.synthesisCLM (l2LinftyRow D i)` converges in `H` to
`hg.synthesisCLM (strongRowLimit ⟨D, hD⟩)`. -/
theorem tendsto_rowSynthesis_of_mem_strongRowSubspace
    {D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤} (hD : D ∈ strongRowSubspace)
    {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B) :
    Tendsto (fun i ↦ hg.synthesisCLM (l2LinftyRow D i)) atTop
      (𝓝 (hg.synthesisCLM (strongRowLimit ⟨D, hD⟩))) :=
  (hg.synthesisCLM.continuous.tendsto _).comp (tendsto_l2LinftyRow_strongRowLimit ⟨D, hD⟩)

/-- For an infinite-dimensional Hilbert space `H` (without any separability assumption), an
operator `D : ℓ²(ℕ, ℂ) →L[ℂ] ℓ^∞(ℕ, ℂ)` belongs to `strongRowSubspace` if and only if
`i ↦ hg.synthesisCLM (l2LinftyRow D i)` converges in `H` for every Bessel sequence `g : ℕ → H`. -/
theorem mem_strongRowSubspace_iff_forall_bessel_tendsto
    (hinf : ¬ FiniteDimensional ℂ H)
    (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤) :
    D ∈ strongRowSubspace ↔
      ∀ (g : ℕ → H) (B : ℝ) (hg : IsBesselFamily ℂ g B),
        ∃ h : H, Tendsto (fun i ↦ hg.synthesisCLM (l2LinftyRow D i)) atTop (𝓝 h) := by
  refine ⟨fun hD g B hg ↦ ⟨_, tendsto_rowSynthesis_of_mem_strongRowSubspace hD hg⟩, fun hconv ↦ ?_⟩
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  have : Infinite w := infinite_hilbertBasis_index_of_not_finiteDimensional hinf b
  let e : ℕ ↪ w := Infinite.natEmbedding w
  let g : ℕ → H := fun j ↦ b (e j)
  have hr : IsRieszSequence ℂ g 1 1 := (b.orthonormal.comp e e.injective).isRieszSequence
  obtain ⟨h, hh⟩ := hconv g 1 hr.isBesselFamily
  rw [mem_strongRowSubspace_iff_cauchySeq, Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hh.cauchySeq ε hε
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hlow := hr.le_norm_synthesisCLM_sq (l2LinftyRow D m - l2LinftyRow D n)
  rw [one_mul, map_sub] at hlow
  have hnorm_le : ‖l2LinftyRow D m - l2LinftyRow D n‖ ≤
      ‖hr.isBesselFamily.synthesisCLM (l2LinftyRow D m) -
        hr.isBesselFamily.synthesisCLM (l2LinftyRow D n)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hlow
  exact hnorm_le.trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)

end BesselRowCharacterization

section FiniteDimSharpness

/-- Canonical bounded linear inclusion `ℓ²(ℕ, ℂ) →L[ℂ] ℓ^∞(ℕ, ℂ)`. -/
def l2ToLinftyInclusionCLM : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤ :=
  (lp.linearMapOfLE ℂ (fun _ : ℕ ↦ ℂ) (le_top : (2 : ℝ≥0∞) ≤ ⊤)).mkContinuous 1 fun x ↦ by
    rw [one_mul]
    exact lp.norm_le_of_forall_le (norm_nonneg x) fun i ↦
      lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x i

/-- Coordinate evaluation of `l2ToLinftyInclusionCLM`. -/
@[simp, grind =]
theorem l2ToLinftyInclusionCLM_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (i : ℕ) :
    l2ToLinftyInclusionCLM x i = x i := by rfl

/-- The `i`-th `ℓ²` row of `l2ToLinftyInclusionCLM` is the unit basis vector `lp.single 2 i 1`. -/
@[simp, grind =]
theorem l2LinftyRow_l2ToLinftyInclusionCLM (i : ℕ) :
    l2LinftyRow l2ToLinftyInclusionCLM i = lp.single 2 i 1 := by
  ext j
  simp [lp.single_apply, Pi.single_apply, eq_comm]

/-- The `i`-th matrix row function of `l2ToLinftyInclusionCLM` equals `lp.single 2 i 1`. -/
@[simp, grind =]
theorem l2LinftyMatrixEntry_l2ToLinftyInclusionCLM (i : ℕ) :
    l2LinftyMatrixEntry l2ToLinftyInclusionCLM i = lp.single 2 i 1 := by
  ext j
  simp [lp.single_apply, Pi.single_apply, eq_comm]

/-- The canonical inclusion `l2ToLinftyInclusionCLM` does not belong to `strongRowSubspace`
because its rows `lp.single 2 i 1` do not form a Cauchy sequence in `ℓ²(ℕ, ℂ)`. -/
theorem not_mem_strongRowSubspace_l2ToLinftyInclusionCLM :
    l2ToLinftyInclusionCLM ∉ strongRowSubspace := by
  intro hmem
  have hcauchy := mem_strongRowSubspace_iff_cauchySeq.mp hmem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy 1 zero_lt_one
  have hlt : ‖(lp.single 2 N (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2) - lp.single 2 (N + 1) 1‖ < 1 := by
    simpa [dist_eq_norm] using hN N le_rfl (N + 1) (Nat.le_succ N)
  have hge : (1 : ℝ) ≤
      ‖(lp.single 2 N (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2) - lp.single 2 (N + 1) 1‖ := by
    have heval := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ((lp.single 2 N (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2) - lp.single 2 (N + 1) 1) N
    simpa [lp.single_apply, Pi.single_apply] using heval
  exact lt_irrefl (1 : ℝ) (hge.trans_lt hlt)

/-- In a finite-dimensional inner product space `H` over `ℂ`, every Bessel sequence `g : ℕ → H`
has square-summable norms `Summable (fun j ↦ ‖g j‖ ^ 2)`. -/
theorem IsBesselFamily.summable_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) :
    Summable (fun j ↦ ‖g j‖ ^ 2) := by
  let b := stdOrthonormalBasis ℂ H
  have hsum : Summable (fun j : ℕ ↦ ∑ k : Fin (Module.finrank ℂ H), ‖⟪g j, b k⟫_ℂ‖ ^ 2) :=
    summable_sum fun k _ ↦ hg.summable (b k)
  refine hsum.congr fun j ↦ ?_
  calc ∑ k : Fin (Module.finrank ℂ H), ‖⟪g j, b k⟫_ℂ‖ ^ 2
      = ∑ k : Fin (Module.finrank ℂ H), ‖b.repr (g j) k‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [b.repr_apply_apply, norm_inner_symm]
    _ = ‖b.repr (g j)‖ ^ 2 := (EuclideanSpace.norm_sq_eq (b.repr (g j))).symm
    _ = ‖g j‖ ^ 2 := by rw [b.repr.norm_map]

/-- In a finite-dimensional Hilbert space `H` over `ℂ`, synthesizing the rows of
`l2ToLinftyInclusionCLM` against any Bessel sequence `g : ℕ → H` converges to `0`. -/
theorem tendsto_rowSynthesis_l2ToLinftyInclusionCLM_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) :
    Tendsto (fun i ↦ hg.synthesisCLM (l2LinftyRow l2ToLinftyInclusionCLM i)) atTop (𝓝 0) := by
  have hnorm_sq : Tendsto (fun i ↦ ‖g i‖ ^ 2) atTop (𝓝 0) :=
    (IsBesselFamily.summable_norm_sq hg).tendsto_atTop_zero
  have hnorm : Tendsto (fun i ↦ ‖g i‖) atTop (𝓝 0) := by
    have hs := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
    rw [Real.sqrt_zero] at hs
    exact hs.congr fun i ↦ Real.sqrt_sq (norm_nonneg (g i))
  have hg0 : Tendsto g atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  simpa using hg0

/-- Sharpness equivalence for the Bessel-limit characterization of `strongRowSubspace`: the
equivalence between `D ∈ strongRowSubspace` and convergence of
`i ↦ hg.synthesisCLM (l2LinftyRow D i)` for all Bessel sequences `g : ℕ → H` holds for every
`D : ℓ²(ℕ, ℂ) →L[ℂ] ℓ^∞(ℕ, ℂ)` if and only if `¬ FiniteDimensional ℂ H`. -/
theorem forall_mem_strongRowSubspace_iff_iff_not_finiteDimensional {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    (∀ D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤,
      D ∈ strongRowSubspace ↔
        ∀ (g : ℕ → H) (B : ℝ) (hg : IsBesselFamily ℂ g B),
          ∃ h : H, Tendsto (fun i ↦ hg.synthesisCLM (l2LinftyRow D i)) atTop (𝓝 h)) ↔
      ¬ FiniteDimensional ℂ H := by
  refine ⟨fun hall hfin ↦ not_mem_strongRowSubspace_l2ToLinftyInclusionCLM
    ((hall l2ToLinftyInclusionCLM).mpr fun g B hg ↦
      ⟨0, tendsto_rowSynthesis_l2ToLinftyInclusionCLM_zero hg⟩),
    fun hinf D ↦ mem_strongRowSubspace_iff_forall_bessel_tendsto hinf D⟩

/-- The sequence space `ℓ²(ℕ, ℂ)` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_lp_nat_two :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  intro hfin
  have horth : Orthonormal ℂ (fun n : ℕ ↦ (lp.single 2 n (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2)) := by
    refine ⟨fun n ↦ by simp [lp.norm_single], fun m n hmn ↦ ?_⟩
    dsimp only
    rw [lp.inner_single_left]
    simp [lp.single_apply, Pi.single_eq_of_ne hmn]
  have hli : LinearIndependent ℂ (fun n : ℕ ↦ (lp.single 2 n (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2)) :=
    horth.isRieszSequence.linearIndependent
  exact Infinite.not_finite hli.finite

end FiniteDimSharpness

/-! ### 5. The strong-row reconstruction operator `strongRowReconCLM` -/

section ReconstructionOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Bounded linear reconstruction operator `strongRowSubspace →L[ℂ] H` associated with a Bessel
sequence `g : ℕ → H`, defined as `hg.synthesisCLM.comp strongRowLimit`. -/
def strongRowReconCLM {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B) :
    strongRowSubspace →L[ℂ] H :=
  hg.synthesisCLM.comp strongRowLimit

/-- Definitional equation for `Papers.arxiv_2401_15450.strongRowReconCLM`. -/
theorem strongRowReconCLM_def {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B) :
    strongRowReconCLM hg = hg.synthesisCLM.comp strongRowLimit := by rfl

/-- Evaluation of `strongRowReconCLM hg` at `D : strongRowSubspace` via `hg.synthesisCLM` and
`strongRowLimit`. -/
@[simp, grind =]
theorem strongRowReconCLM_apply_eq_synthesisCLM {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) (D : strongRowSubspace) :
    strongRowReconCLM hg D = hg.synthesisCLM (strongRowLimit D) := by rfl

/-- For every `D : strongRowSubspace` and Bessel sequence `g : ℕ → H`, the synthesized rows
`i ↦ hg.synthesisCLM (l2LinftyRow D.1 i)` converge in `H` to `strongRowReconCLM hg D`. -/
theorem tendsto_rowSynthesis_strongRowReconCLM {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) (D : strongRowSubspace) :
    Tendsto (fun i ↦ hg.synthesisCLM (l2LinftyRow D.1 i)) atTop
      (𝓝 (strongRowReconCLM hg D)) :=
  tendsto_rowSynthesis_of_mem_strongRowSubspace D.2 hg

/-- Uniqueness characterization of `strongRowReconCLM hg D` from row-synthesis convergence. -/
theorem strongRowReconCLM_eq_of_tendsto {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) {D : strongRowSubspace} {h : H}
    (hh : Tendsto (fun i ↦ hg.synthesisCLM (l2LinftyRow D.1 i)) atTop (𝓝 h)) :
    strongRowReconCLM hg D = h :=
  tendsto_nhds_unique (tendsto_rowSynthesis_strongRowReconCLM hg D) hh

/-- Evaluation of `strongRowReconCLM hg` on `ofBoundedL2Rows r C hr` when `r` converges to `t`. -/
theorem strongRowReconCLM_ofBoundedL2Rows_eq_of_tendsto {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) {r : ℕ → lp (fun _ : ℕ ↦ ℂ) 2} {C : ℝ} (hr : ∀ i, ‖r i‖ ≤ C)
    {t : lp (fun _ : ℕ ↦ ℂ) 2} (ht : Tendsto r atTop (𝓝 t)) :
    strongRowReconCLM hg ⟨ofBoundedL2Rows r C hr,
      ofBoundedL2Rows_mem_strongRowSubspace_of_tendsto hr ht⟩ = hg.synthesisCLM t := by
  rw [strongRowReconCLM_apply_eq_synthesisCLM, strongRowLimit_ofBoundedL2Rows_eq_of_tendsto hr ht]

/-- Evaluation of `strongRowReconCLM hg` on a constant-row operator `constRowCLM d`. -/
theorem strongRowReconCLM_constRowCLM {g : ℕ → H} {B : ℝ}
    (hg : IsBesselFamily ℂ g B) (d : lp (fun _ : ℕ ↦ ℂ) 2) :
    strongRowReconCLM hg ⟨constRowCLM d, constRowCLM_mem_strongRowSubspace d⟩ =
      hg.synthesisCLM d := by
  simp

/-- Independence of `strongRowReconCLM hg` from the chosen Bessel bound `B`. -/
theorem strongRowReconCLM_eq_of_isBesselFamily {g : ℕ → H} {B₁ B₂ : ℝ}
    (hg₁ : IsBesselFamily ℂ g B₁) (hg₂ : IsBesselFamily ℂ g B₂) :
    strongRowReconCLM hg₁ = strongRowReconCLM hg₂ := by
  rw [strongRowReconCLM_def, strongRowReconCLM_def, synthesisCLM_eq_of_isBesselFamily hg₁ hg₂]

/-- Exact operator norm formula `‖strongRowReconCLM hg‖ = √(optimalBesselBound g)` for every
Bessel sequence `g : ℕ → H` (including `g = 0`). -/
theorem norm_strongRowReconCLM {g : ℕ → H} {B : ℝ} (hg : IsBesselFamily ℂ g B) :
    ‖strongRowReconCLM hg‖ = Real.sqrt (optimalBesselBound g) := by
  rw [← norm_synthesisCLM_eq_sqrt_optimalBesselBound hg]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg hg.synthesisCLM) fun D ↦ ?_
    calc ‖strongRowReconCLM hg D‖ = ‖hg.synthesisCLM (strongRowLimit D)‖ := rfl
      _ ≤ ‖hg.synthesisCLM‖ * ‖strongRowLimit D‖ := hg.synthesisCLM.le_opNorm _
      _ ≤ ‖hg.synthesisCLM‖ * ‖D‖ :=
          mul_le_mul_of_nonneg_left (norm_strongRowLimit_le D) (norm_nonneg _)
  · refine hg.synthesisCLM.opNorm_le_bound (norm_nonneg (strongRowReconCLM hg)) fun d ↦ ?_
    let D : strongRowSubspace := ⟨constRowCLM d, constRowCLM_mem_strongRowSubspace d⟩
    have hD : ‖D‖ = ‖d‖ := norm_constRowCLM d
    calc ‖hg.synthesisCLM d‖ = ‖strongRowReconCLM hg D‖ := by rw [strongRowReconCLM_constRowCLM]
      _ ≤ ‖strongRowReconCLM hg‖ * ‖D‖ := (strongRowReconCLM hg).le_opNorm D
      _ = ‖strongRowReconCLM hg‖ * ‖d‖ := by rw [hD]

end ReconstructionOperator

end Papers.arxiv_2401_15450
end
