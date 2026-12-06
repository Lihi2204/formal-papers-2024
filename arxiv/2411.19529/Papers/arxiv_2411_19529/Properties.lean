module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Paolo Giudici, and
   Giuseppe Toscani, "How to measure multidimensional variation?", arXiv:2411.19529,
   https://arxiv.org/abs/2411.19529, 2024. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19529.Basic

/-!
# Multivariate Coefficients of Variation, Regularity, and Axiomatic Properties

This module defines the regularity conditions ($\mathcal{P}_2(\mathbb{R}^n)$ and
$\mathcal{P}_q(\mathbb{R}^n)$ with positive-definite covariance and nonzero mean), all seven
multivariate dispersion functionals from Sections 2.2, 4, and 5 of `arXiv:2411.19529`
($\gamma_{VN}, \gamma_R, \gamma_{VV}, \gamma_{AZ}, G_2, G_q, \mathcal{G}$), the six desirable
properties of Section 3 (coherence, scale invariance, splitting uncorrelated features, rising tide,
cloning, and dimension stability), concrete discrete product-measure witnesses, and the Albert–Zhang
exponent / arithmetic errata (`Erratum 3`).

## Main declarations

- **Regularity predicates**: `Papers.arxiv_2411_19529.IsRegular`,
  `Papers.arxiv_2411_19529.IsRegularLp`, and preservation under invertible linear
  maps, rising-tide translations, independent couplings, and dimension-1 identification.
- **Multivariate coefficients of variation and Gini indices**:
  `Papers.arxiv_2411_19529.mcvVN`, `Papers.arxiv_2411_19529.mcvR`,
  `Papers.arxiv_2411_19529.mcvVV`, `Papers.arxiv_2411_19529.mcvAZ`,
  `Papers.arxiv_2411_19529.mcvAZPrinted`,
  `Papers.arxiv_2411_19529.giniMCV`,
  `Papers.arxiv_2411_19529.giniLp`,
  `Papers.arxiv_2411_19529.tCoeff`, and
  `Papers.arxiv_2411_19529.giniLp_two_eq_giniMCV`.
- **Canonical equivalences and discrete product measures**:
  `Papers.arxiv_2411_19529.fin1Equiv`,
  `Papers.arxiv_2411_19529.sumFinEquiv`,
  `Papers.arxiv_2411_19529.cloneMeasure`,
  `Papers.arxiv_2411_19529.projCastSucc`,
  `Papers.arxiv_2411_19529.twoPointMeasure`,
  `Papers.arxiv_2411_19529.indepMeasure`.
- **Desirable properties (Section 3)**: `Papers.arxiv_2411_19529.IsCoherent`,
  `Papers.arxiv_2411_19529.IsScaleInvariant`,
  `Papers.arxiv_2411_19529.IsSUF`,
  `Papers.arxiv_2411_19529.IsRisingTide`,
  `Papers.arxiv_2411_19529.IsCloning`,
  `Papers.arxiv_2411_19529.IsDimensionStable`.
- **Source discrepancies (`Erratum 3`)**:
  `Papers.arxiv_2411_19529.mcvAZ_coherent`,
  `Papers.arxiv_2411_19529.erratum_mcvAZPrinted_not_coherent`,
  `Papers.arxiv_2411_19529.erratum_mcvAZ_example_values`.

## Source correspondence

Corresponds to Sections 2, 2.2, 3, and 5.3 of `arxiv_MCV.tex`
(`lines 292–585` and `lines 1161–1240`):
- Eq. (4) (`line 297`, `line 319`): `IsRegular`, `IsRegularLp`.
- Eq. (7) (`line 389`): `mcvVN`.
- Eq. (8) (`line 393`): `mcvR`.
- Eq. (9) (`line 397`): `mcvVV`.
- Eq. (10) (`line 401`): `mcvAZ`, `mcvAZPrinted`.
- Section 3 definitions (`lines 438–577`): `IsCoherent`, `IsScaleInvariant`, `IsSUF`,
  `IsRisingTide`, `IsCloning`, `IsDimensionStable`.
- Eq. (13) (`line 601`): `giniMCV`.
- Eq. (21) (`line 861`): `giniLp`.
- Section 5.4 (`line 1285`): `tCoeff`.

## Formalization Notes

- Section 2.2 (`line 401`): the printed formula
  $\sqrt{\bm^T \Sigma \bm / \bm^T \bm}$ omits the square on $\bm^T \bm$ in the denominator, which
  breaks coherence (`erratum_mcvAZPrinted_not_coherent`); Section 5.3 uses $(\bm^T \bm)^2$, which
  is coherent (`mcvAZ_coherent`).
- Section 5.3 (`lines 1183, 1191, 1238`): for $\bm = (1, 0.1)$ and $\Sigma = \mathrm{diag}(1, 100)$,
  $\gamma_{AZ}(\bX) = \sqrt{2}/1.01$ rather than $2/(1.001)^2$, and for $\bm = (1, 1)$,
  $\gamma_{AZ}(\bX + \bc) = \sqrt{101}/2$ rather than $101/4$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Filter
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2411_19529

/-! ### 1. Regularity Predicates -/

section Regularity

variable {ι : Type*} [Fintype ι]

/-- A measure `μ` on `EuclideanSpace ℝ ι` is regular if it belongs to `P₂(ℝ^n)` (`MemLp id 2 μ`),
has positive-definite covariance matrix, and has nonzero mean vector. -/
@[expose, nolint defsWithUnderscore]
def IsRegular (μ : Measure (EuclideanSpace ℝ ι)) : Prop :=
  MemLp id 2 μ ∧ (TauCeti.covMatrix μ).PosDef ∧ meanVec μ ≠ 0

/-- Unfolding lemma for `IsRegular`. -/
theorem isRegular_def (μ : Measure (EuclideanSpace ℝ ι)) :
    IsRegular μ ↔ MemLp id 2 μ ∧ (TauCeti.covMatrix μ).PosDef ∧ meanVec μ ≠ 0 :=
  Iff.rfl

/-- Characterization lemma for `IsRegular`. -/
@[simp, grind =]
theorem isRegular_iff (μ : Measure (EuclideanSpace ℝ ι)) :
    IsRegular μ ↔ MemLp id 2 μ ∧ (TauCeti.covMatrix μ).PosDef ∧ meanVec μ ≠ 0 :=
  Iff.rfl

theorem IsRegular.memLp {μ : Measure (EuclideanSpace ℝ ι)} (h : IsRegular μ) :
    MemLp id 2 μ := h.1

theorem IsRegular.covPosDef {μ : Measure (EuclideanSpace ℝ ι)} (h : IsRegular μ) :
    (TauCeti.covMatrix μ).PosDef := h.2.1

theorem IsRegular.meanNeZero {μ : Measure (EuclideanSpace ℝ ι)} (h : IsRegular μ) :
    meanVec μ ≠ 0 := h.2.2

theorem IsRegular.integrable {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (h : IsRegular μ) : Integrable id μ :=
  h.memLp.integrable one_le_two

/-- Every coordinate marginal of a regular probability measure has strictly positive variance. -/
theorem IsRegular.proj_var_pos {μ : Measure (EuclideanSpace ℝ ι)}
    (h : IsRegular μ) (i : ι) :
    0 < Var[fun x : EuclideanSpace ℝ ι ↦ x i; μ] := by
  have hdiag : 0 < TauCeti.covMatrix μ i i := h.covPosDef.diag_pos
  have hcoord : MemLp (fun x : EuclideanSpace ℝ ι ↦ x i) 2 μ := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      h.memLp.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  rwa [TauCeti.covMatrix_apply, covariance_self hcoord.aemeasurable] at hdiag

/-- A regular measure on `EuclideanSpace ℝ ι` forces `ι` to be nonempty (since `meanVec μ ≠ 0`). -/
theorem IsRegular.nonempty {μ : Measure (EuclideanSpace ℝ ι)} (h : IsRegular μ) : Nonempty ι := by
  by_contra h0
  rw [not_nonempty_iff] at h0
  exact h.meanNeZero (Subsingleton.elim _ _)

/-- A measure `μ` belongs to `P_q(ℝ^n)` with regular second-order structure (`IsRegular μ` and
`MemLp id q μ`). -/
@[expose, nolint defsWithUnderscore]
def IsRegularLp (q : ℝ≥0∞) (μ : Measure (EuclideanSpace ℝ ι)) : Prop :=
  MemLp id q μ ∧ IsRegular μ

/-- Unfolding lemma for `IsRegularLp`. -/
theorem isRegularLp_def (q : ℝ≥0∞) (μ : Measure (EuclideanSpace ℝ ι)) :
    IsRegularLp q μ ↔ MemLp id q μ ∧ IsRegular μ :=
  Iff.rfl

@[simp, grind =]
theorem isRegularLp_iff (q : ℝ≥0∞) (μ : Measure (EuclideanSpace ℝ ι)) :
    IsRegularLp q μ ↔ MemLp id q μ ∧ IsRegular μ :=
  Iff.rfl

theorem IsRegularLp.memLp_q {q : ℝ≥0∞} {μ : Measure (EuclideanSpace ℝ ι)}
    (h : IsRegularLp q μ) : MemLp id q μ := h.1

theorem IsRegularLp.isRegular {q : ℝ≥0∞} {μ : Measure (EuclideanSpace ℝ ι)}
    (h : IsRegularLp q μ) : IsRegular μ := h.2

/-- Pushforward along an invertible linear map preserves `IsRegular`. -/
theorem IsRegular.map_linear [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : IsRegular μ) {A : Matrix ι ι ℝ} (hA : IsUnit A.det) :
    IsRegular (μ.map A.toEuclideanLin) := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    A.toEuclideanLin.toContinuousLinearMap
  have hmem : MemLp id 2 (μ.map A.toEuclideanLin) := by
    change MemLp id 2 (μ.map L)
    rw [memLp_map_measure_iff aestronglyMeasurable_id L.continuous.aemeasurable]
    exact hμ.memLp.continuousLinearMap_comp L
  have hcov : (TauCeti.covMatrix (μ.map A.toEuclideanLin)).PosDef := by
    rw [covMatrix_map_linear hμ.memLp A]
    exact posDef_congruence hμ.covPosDef hA
  have hmean : meanVec (μ.map A.toEuclideanLin) ≠ 0 := by
    rw [meanVec_map_linear hμ.integrable A]
    intro h0
    have hinv := congrArg A⁻¹.toEuclideanLin h0
    rw [map_zero, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.nonsing_inv_mul _ hA, Matrix.toLpLin_one, LinearMap.id_apply] at hinv
    exact hμ.meanNeZero hinv
  exact ⟨hmem, hcov, hmean⟩

/-- Translation by `c` preserves `IsRegular` provided `meanVec μ + c ≠ 0`. -/
theorem IsRegular.map_add_const {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (hμ : IsRegular μ) {c : EuclideanSpace ℝ ι} (hc : meanVec μ + c ≠ 0) :
    IsRegular (μ.map (fun x ↦ x + c)) := by
  have hmem : MemLp id 2 (μ.map (fun x ↦ x + c)) := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
    exact hμ.memLp.add (memLp_const c)
  have hcov : (TauCeti.covMatrix (μ.map (fun x ↦ x + c))).PosDef := by
    rw [covMatrix_map_add_const hμ.memLp c]
    exact hμ.covPosDef
  have hmean : meanVec (μ.map (fun x ↦ x + c)) ≠ 0 := by
    rw [meanVec_map_add_const hμ.integrable c]
    exact hc
  exact ⟨hmem, hcov, hmean⟩

/-- Under the rising-tide condition `0 ≤ ⟪c, Σ⁻¹ m⟫`, `m + c ≠ 0` automatically holds whenever
`m ≠ 0` and `Σ.PosDef`, so translation preserves `IsRegular`. -/
theorem IsRegular.map_add_const_of_inner_nonneg [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ)
    {c : EuclideanSpace ℝ ι}
    (hc : 0 ≤ inner ℝ c ((TauCeti.covMatrix μ)⁻¹.toEuclideanLin (meanVec μ))) :
    IsRegular (μ.map (fun x ↦ x + c)) := by
  refine hμ.map_add_const ?_
  intro h0
  have hform : mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ + c) =
      mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ) +
        2 * inner ℝ c ((TauCeti.covMatrix μ)⁻¹.toEuclideanLin (meanVec μ)) +
        mahalanobisForm (TauCeti.covMatrix μ) c := by
    have hsymm : (TauCeti.covMatrix μ)⁻¹.IsSymm := hμ.covPosDef.inv.isHermitian
    have hmc : inner ℝ (meanVec μ) ((TauCeti.covMatrix μ)⁻¹.toEuclideanLin c) =
        inner ℝ c ((TauCeti.covMatrix μ)⁻¹.toEuclideanLin (meanVec μ)) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct]
      calc ∑ i, (∑ j, (TauCeti.covMatrix μ)⁻¹ i j * c j) * meanVec μ i
        _ = ∑ j, c j * ∑ i, (TauCeti.covMatrix μ)⁻¹ i j * meanVec μ i := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ j, (∑ i, (TauCeti.covMatrix μ)⁻¹ j i * meanVec μ i) * c j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hij : (TauCeti.covMatrix μ)⁻¹ i j = (TauCeti.covMatrix μ)⁻¹ j i :=
              (congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hsymm).symm
            rw [hij]; ring
    rw [mahalanobisForm_def, mahalanobisForm_def, mahalanobisForm_def, map_add,
      inner_add_left, inner_add_right, inner_add_right, hmc]
    ring
  have hpos : 0 < mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ) :=
    mahalanobisForm_pos_of_ne_zero hμ.covPosDef hμ.meanNeZero
  have hc_nn : 0 ≤ mahalanobisForm (TauCeti.covMatrix μ) c :=
    mahalanobisForm_nonneg hμ.covPosDef c
  have hsum_pos : 0 < mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ + c) := by linarith
  rw [h0, mahalanobisForm_def, map_zero, inner_zero_right] at hsum_pos
  exact lt_irrefl 0 hsum_pos

/-- Independent coupling of two regular probability measures is regular. -/
theorem isRegular_indepCoupling {κ : Type*} [Fintype κ]
    {μ : Measure (EuclideanSpace ℝ ι)} {ν : Measure (EuclideanSpace ℝ κ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : IsRegular μ) (hν : IsRegular ν) :
    IsRegular (indepCoupling μ ν) := by
  classical
  refine ⟨memLp_indepCoupling hμ.memLp hν.memLp, ?_, ?_⟩
  · rw [covMatrix_indepCoupling hμ.memLp hν.memLp]
    exact fromBlocks_zero_posDef_iff.mpr ⟨hμ.covPosDef, hν.covPosDef⟩
  · rw [meanVec_indepCoupling hμ.integrable hν.integrable]
    intro h0
    have h1 := congrArg (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦
      ((sumProdEquiv ι κ).symm z).1) h0
    simp only [ContinuousLinearEquiv.symm_apply_apply, map_zero] at h1
    exact hμ.meanNeZero h1

end Regularity

/-! ### 2. Multivariate Coefficients of Variation and Gini Indices -/

section MCVDefinitions

variable {ι : Type*} [Fintype ι]

/-- Voinov–Nikulin multivariate coefficient of variation:
`γ_VN(μ) = √(1 / (mᵀ Σ⁻¹ m))`. -/
@[expose, nolint defsWithUnderscore]
def mcvVN [DecidableEq ι] (μ : Measure (EuclideanSpace ℝ ι)) : ℝ :=
  Real.sqrt (1 / mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ))

theorem mcvVN_def [DecidableEq ι] (μ : Measure (EuclideanSpace ℝ ι)) :
    mcvVN μ = Real.sqrt (1 / mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ)) := rfl

theorem mcvVN_nonneg [DecidableEq ι] (μ : Measure (EuclideanSpace ℝ ι)) : 0 ≤ mcvVN μ :=
  Real.sqrt_nonneg _

/-- Reyment multivariate coefficient of variation:
`γ_R(μ) = √(det(Σ)^(1/n) / (mᵀ m))`. -/
@[expose, nolint defsWithUnderscore]
def mcvR [DecidableEq ι] (μ : Measure (EuclideanSpace ℝ ι)) : ℝ :=
  Real.sqrt ((TauCeti.covMatrix μ).det ^ ((Fintype.card ι : ℝ)⁻¹) / ‖meanVec μ‖ ^ 2)

theorem mcvR_def [DecidableEq ι] (μ : Measure (EuclideanSpace ℝ ι)) :
    mcvR μ = Real.sqrt ((TauCeti.covMatrix μ).det ^ ((Fintype.card ι : ℝ)⁻¹) /
      ‖meanVec μ‖ ^ 2) := rfl

theorem mcvR_nonneg [DecidableEq ι] (μ : Measure (EuclideanSpace ℝ ι)) : 0 ≤ mcvR μ :=
  Real.sqrt_nonneg _

/-- Van Valen multivariate coefficient of variation:
`γ_VV(μ) = √(tr(Σ) / (mᵀ m))`. -/
@[expose, nolint defsWithUnderscore]
def mcvVV (μ : Measure (EuclideanSpace ℝ ι)) : ℝ :=
  Real.sqrt ((TauCeti.covMatrix μ).trace / ‖meanVec μ‖ ^ 2)

theorem mcvVV_def (μ : Measure (EuclideanSpace ℝ ι)) :
    mcvVV μ = Real.sqrt ((TauCeti.covMatrix μ).trace / ‖meanVec μ‖ ^ 2) := rfl

theorem mcvVV_nonneg (μ : Measure (EuclideanSpace ℝ ι)) : 0 ≤ mcvVV μ :=
  Real.sqrt_nonneg _

/-- Albert–Zhang multivariate coefficient of variation (canonical coherent definition used in
Section 5.3): `γ_AZ(μ) = √((mᵀ Σ m) / (mᵀ m)²)`. -/
@[expose, nolint defsWithUnderscore]
def mcvAZ [DecidableEq ι] (μ : Measure (EuclideanSpace ℝ ι)) : ℝ :=
  Real.sqrt (inner ℝ (meanVec μ) ((TauCeti.covMatrix μ).toEuclideanLin (meanVec μ)) /
    ‖meanVec μ‖ ^ 4)

theorem mcvAZ_def [DecidableEq ι] (μ : Measure (EuclideanSpace ℝ ι)) :
    mcvAZ μ = Real.sqrt (inner ℝ (meanVec μ) ((TauCeti.covMatrix μ).toEuclideanLin (meanVec μ)) /
      ‖meanVec μ‖ ^ 4) := rfl

theorem mcvAZ_nonneg [DecidableEq ι] (μ : Measure (EuclideanSpace ℝ ι)) : 0 ≤ mcvAZ μ :=
  Real.sqrt_nonneg _

/-- The misprinted Albert–Zhang formula from Section 2.2 eq. (8) of `arXiv:2411.19529`, missing
the square on `mᵀ m` in the denominator: `√((mᵀ Σ m) / (mᵀ m))`. -/
@[expose, nolint defsWithUnderscore]
def mcvAZPrinted [DecidableEq ι] (μ : Measure (EuclideanSpace ℝ ι)) : ℝ :=
  Real.sqrt (inner ℝ (meanVec μ) ((TauCeti.covMatrix μ).toEuclideanLin (meanVec μ)) /
    ‖meanVec μ‖ ^ 2)

theorem mcvAZPrinted_def [DecidableEq ι] (μ : Measure (EuclideanSpace ℝ ι)) :
    mcvAZPrinted μ = Real.sqrt (inner ℝ (meanVec μ)
      ((TauCeti.covMatrix μ).toEuclideanLin (meanVec μ)) / ‖meanVec μ‖ ^ 2) := rfl

/-- Squared Gini multivariate coefficient of variation (`G₂(μ)`):
`√((2 mᵀ Σ⁻¹ m)⁻¹ ∫∫ (x - y)ᵀ Σ⁻¹ (x - y) dμ(x) dμ(y))`. -/
@[expose, nolint defsWithUnderscore]
def giniMCV [DecidableEq ι] (μ : Measure (EuclideanSpace ℝ ι)) : ℝ :=
  Real.sqrt ((2 * mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ))⁻¹ *
    ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      mahalanobisForm (TauCeti.covMatrix μ) (z.1 - z.2) ∂(μ.prod μ))

theorem giniMCV_def [DecidableEq ι] (μ : Measure (EuclideanSpace ℝ ι)) :
    giniMCV μ = Real.sqrt ((2 * mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ))⁻¹ *
      ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        mahalanobisForm (TauCeti.covMatrix μ) (z.1 - z.2) ∂(μ.prod μ)) := rfl

theorem giniMCV_nonneg [DecidableEq ι] (μ : Measure (EuclideanSpace ℝ ι)) : 0 ≤ giniMCV μ :=
  Real.sqrt_nonneg _

/-- Generalized `L^q` Gini multivariate coefficient of variation (`G_q(μ)` for `q ≥ 1`):
`((2 ‖W_μ^{ZCA} m‖_q^q)⁻¹ ∫∫ ‖W_μ^{ZCA}(x - y)‖_q^q dμ(x) dμ(y))^(1/q)`. -/
@[expose, nolint defsWithUnderscore]
def giniLp (q : ℝ) [DecidableEq ι] (μ : Measure (EuclideanSpace ℝ ι)) : ℝ :=
  ((2 * ∑ i : ι,
    |(Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (meanVec μ) i| ^ q)⁻¹ *
    ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      ∑ i : ι,
        |(Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (z.1 - z.2) i| ^ q
      ∂(μ.prod μ)) ^ q⁻¹

theorem giniLp_def (q : ℝ) [DecidableEq ι] (μ : Measure (EuclideanSpace ℝ ι)) :
    giniLp q μ =
      ((2 * ∑ i : ι,
        |(Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (meanVec μ) i| ^ q)⁻¹ *
        ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
          ∑ i : ι,
            |(Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin (z.1 - z.2) i| ^ q
          ∂(μ.prod μ)) ^ q⁻¹ := rfl

theorem giniLp_nonneg (q : ℝ) [DecidableEq ι] (μ : Measure (EuclideanSpace ℝ ι)) :
    0 ≤ giniLp q μ := by
  rw [giniLp_def]
  refine Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr (mul_nonneg (by norm_num) ?_)) ?_) _
  · exact Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  · exact integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _

/-- At `q = 2`, the `L^q` Gini index `giniLp 2 μ` coincides with `giniMCV μ` for every regular
measure `μ`. -/
theorem giniLp_two_eq_giniMCV [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)}
    (hμ : IsRegular μ) : giniLp 2 μ = giniMCV μ := by
  have hW : Matrix.IsWhiteningMatrix (TauCeti.covMatrix μ)
      (Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)) :=
    (hμ.covPosDef.zcaCorrWhiten_spec).1
  have hnorm (v : EuclideanSpace ℝ ι) :
      ∑ i : ι, |(Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin v i| ^ (2 : ℝ) =
        mahalanobisForm (TauCeti.covMatrix μ) v := by
    rw [mahalanobisForm_eq_norm_sq_whitening hμ.covPosDef hW, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [giniLp_def, giniMCV_def, Real.sqrt_eq_rpow, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  congr 1
  simp_rw [hnorm]

/-- Toscani's multivariate `T` coefficient of variation (`\mathcal{G}(μ)`):
`(2 mᵀ Σ⁻¹ m)^(-1/2) ∫∫ √((x - y)ᵀ Σ⁻¹ (x - y)) dμ(x) dμ(y)`. -/
@[expose, nolint defsWithUnderscore]
def tCoeff [DecidableEq ι] (μ : Measure (EuclideanSpace ℝ ι)) : ℝ :=
  (Real.sqrt (2 * mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ)))⁻¹ *
    ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      Real.sqrt (mahalanobisForm (TauCeti.covMatrix μ) (z.1 - z.2)) ∂(μ.prod μ)

theorem tCoeff_def [DecidableEq ι] (μ : Measure (EuclideanSpace ℝ ι)) :
    tCoeff μ =
      (Real.sqrt (2 * mahalanobisForm (TauCeti.covMatrix μ) (meanVec μ)))⁻¹ *
        ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
          Real.sqrt (mahalanobisForm (TauCeti.covMatrix μ) (z.1 - z.2)) ∂(μ.prod μ) := rfl

theorem tCoeff_nonneg [DecidableEq ι] (μ : Measure (EuclideanSpace ℝ ι)) : 0 ≤ tCoeff μ :=
  mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)

end MCVDefinitions

/-! ### 3. Canonical Dimension-1, Cloning, and Prefix-Projection Maps -/

section CanonicalMaps

/-- Canonical isometric equivalence `EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ`. -/
@[expose, nolint defsWithUnderscore]
def fin1Equiv : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ where
  toFun x := x 0
  invFun r := WithLp.toLp 2 (fun _ ↦ r)
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)

@[simp]
theorem fin1Equiv_apply (x : EuclideanSpace ℝ (Fin 1)) : fin1Equiv x = x 0 := rfl

@[simp]
theorem fin1Equiv_symm_apply (r : ℝ) (i : Fin 1) : fin1Equiv.symm r i = r := rfl

/-- Mean of `μ.map fin1Equiv` equals `meanVec μ 0`. -/
theorem integral_id_map_fin1Equiv {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    (hμ : Integrable id μ) :
    ∫ x : ℝ, x ∂(μ.map fin1Equiv) = meanVec μ 0 := by
  rw [show (fun x : ℝ ↦ x) = id from rfl,
    integral_map fin1Equiv.continuous.aemeasurable aestronglyMeasurable_id, meanVec_apply hμ]
  rfl

/-- Variance of `μ.map fin1Equiv` equals `TauCeti.covMatrix μ 0 0`. -/
theorem variance_id_map_fin1Equiv {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    (hμ : MemLp id 2 μ) :
    Var[id; μ.map fin1Equiv] = TauCeti.covMatrix μ 0 0 := by
  have hcoord : MemLp (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) 2 μ := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hμ.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj (0 : Fin 1))
  rw [TauCeti.covMatrix_apply, covariance_self hcoord.aemeasurable,
    variance_map aemeasurable_id fin1Equiv.continuous.aemeasurable]
  rfl

/-- Pulling back a univariate `P₂(ℝ)` measure with positive variance and nonzero mean along
`fin1Equiv.symm` yields a regular measure on `EuclideanSpace ℝ (Fin 1)`. -/
theorem isRegular_map_fin1Equiv_symm {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) (hv : Var[id; ν] ≠ 0) (hm : ∫ x, x ∂ν ≠ 0) :
    IsRegular (ν.map fin1Equiv.symm) := by
  let μ := ν.map fin1Equiv.symm
  have hmap : μ.map fin1Equiv = ν := by
    rw [Measure.map_map fin1Equiv.continuous.measurable fin1Equiv.symm.continuous.measurable]
    simp
  have hmem : MemLp id 2 μ := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id fin1Equiv.symm.continuous.aemeasurable]
    exact hν.continuousLinearMap_comp fin1Equiv.symm.toContinuousLinearMap
  have hvar : Var[id; ν] = TauCeti.covMatrix μ 0 0 := by
    rw [← hmap, variance_id_map_fin1Equiv hmem]
  have hpos_var : 0 < TauCeti.covMatrix μ 0 0 := by
    rw [← hvar]
    exact lt_of_le_of_ne (variance_nonneg id ν) hv.symm
  have hcov : (TauCeti.covMatrix μ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j; fin_cases i; fin_cases j; rfl
    · have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one]
      have hsq : x 0 * (TauCeti.covMatrix μ 0 0 * x 0) = TauCeti.covMatrix μ 0 0 * (x 0) ^ 2 := by
        ring
      rw [hsq]
      exact mul_pos hpos_var (sq_pos_of_ne_zero hx0)
  have hmean : meanVec μ ≠ 0 := by
    intro h0
    have hm0 : ∫ x, x ∂ν = 0 := by
      rw [← hmap, integral_id_map_fin1Equiv (hmem.integrable one_le_two), h0]
      rfl
    exact hm hm0
  exact ⟨hmem, hcov, hmean⟩

/-- Canonical isometric equivalence
`EuclideanSpace ℝ (Fin n ⊕ Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + n))`. -/
@[expose, nolint defsWithUnderscore]
def sumFinEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + n)) where
  toFun z := WithLp.toLp 2 (z.ofLp ∘ finSumFinEquiv.symm)
  invFun w := WithLp.toLp 2 (w.ofLp ∘ finSumFinEquiv)
  left_inv z := by ext x; simp
  right_inv w := by ext i; simp
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  continuous_toFun :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (finSumFinEquiv.symm i)).continuous)
  continuous_invFun :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun x ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (finSumFinEquiv x)).continuous)

@[simp]
theorem sumFinEquiv_apply (n : ℕ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (i : Fin (n + n)) :
    sumFinEquiv n z i = z (finSumFinEquiv.symm i) := rfl

@[simp]
theorem sumFinEquiv_symm_apply (n : ℕ) (w : EuclideanSpace ℝ (Fin (n + n))) (x : Fin n ⊕ Fin n) :
    (sumFinEquiv n).symm w x = w (finSumFinEquiv x) := rfl

/-- The independent cloned measure `(X, X)` on `EuclideanSpace ℝ (Fin (n + n))` associated with
two independent copies of `X ~ μ`. -/
@[expose, nolint defsWithUnderscore]
def cloneMeasure {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    Measure (EuclideanSpace ℝ (Fin (n + n))) :=
  (indepCoupling μ μ).map (sumFinEquiv n)

theorem cloneMeasure_def {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    cloneMeasure μ = (indepCoupling μ μ).map (sumFinEquiv n) := rfl

instance isProbabilityMeasure_cloneMeasure {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (cloneMeasure μ) :=
  ⟨by rw [cloneMeasure_def, Measure.map_apply (sumFinEquiv n).continuous.measurable
    MeasurableSet.univ]; simp⟩

/-- `cloneMeasure μ` equals pushing `indepCoupling μ μ` forward along the permutation matrix
associated to `finSumFinEquiv.symm`. -/
theorem cloneMeasure_eq_map_permMatrix {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    cloneMeasure μ =
      (indepCoupling μ μ).map
        (Matrix.of fun (i : Fin (n + n)) (x : Fin n ⊕ Fin n) ↦
          if finSumFinEquiv.symm i = x then (1 : ℝ) else 0).toEuclideanLin := by
  rw [cloneMeasure_def]
  congr 1
  ext z i
  change sumFinEquiv n z i = _
  rw [sumFinEquiv_apply]
  change z (finSumFinEquiv.symm i) =
    (Matrix.toLpLin 2 2 (Matrix.of fun (i : Fin (n + n)) (x : Fin n ⊕ Fin n) ↦
      if finSumFinEquiv.symm i = x then (1 : ℝ) else 0) z).ofLp i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- `cloneMeasure` preserves `IsRegular`. -/
theorem IsRegular.cloneMeasure {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hμ : IsRegular μ) : IsRegular (cloneMeasure μ) := by
  have hc : IsRegular (indepCoupling μ μ) := isRegular_indepCoupling hμ hμ
  rw [cloneMeasure_def]
  have hmem : MemLp id 2 ((indepCoupling μ μ).map (sumFinEquiv n)) := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id (sumFinEquiv n).continuous.aemeasurable]
    exact hc.memLp.continuousLinearMap_comp (sumFinEquiv n).toContinuousLinearMap
  have hmean : meanVec ((indepCoupling μ μ).map (sumFinEquiv n)) ≠ 0 := by
    rw [meanVec_def, show (fun x : EuclideanSpace ℝ (Fin (n + n)) ↦ x) = id from rfl,
      integral_map (sumFinEquiv n).continuous.aemeasurable aestronglyMeasurable_id]
    have heq := (sumFinEquiv n).toContinuousLinearMap.integral_comp_comm hc.integrable
    change ∫ x, (sumFinEquiv n).toContinuousLinearMap (id x) ∂(indepCoupling μ μ) ≠ 0
    rw [heq]
    intro h0
    apply hc.meanNeZero
    have hinv := congrArg (sumFinEquiv n).symm h0
    simpa [meanVec_def] using hinv
  have hcov : (TauCeti.covMatrix ((indepCoupling μ μ).map (sumFinEquiv n))).PosDef := by
    let P : Matrix (Fin (n + n)) (Fin n ⊕ Fin n) ℝ :=
      Matrix.of fun i x ↦ if finSumFinEquiv.symm i = x then 1 else 0
    have hmap : (indepCoupling μ μ).map (sumFinEquiv n) =
        (indepCoupling μ μ).map P.toEuclideanLin := by
      rw [← cloneMeasure_def, cloneMeasure_eq_map_permMatrix]
    have hsub : P * TauCeti.covMatrix (indepCoupling μ μ) * Pᵀ =
        (TauCeti.covMatrix (indepCoupling μ μ)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := by
      ext i j
      simp [P, Matrix.mul_apply]
    rw [hmap, covMatrix_map_linear hc.memLp P, hsub]
    exact hc.covPosDef.submatrix finSumFinEquiv.symm.injective
  exact ⟨hmem, hcov, hmean⟩

/-- Projection from `EuclideanSpace ℝ (Fin (n + 2))` onto the first `n + 1` coordinates. -/
@[expose, nolint defsWithUnderscore]
def projCastSucc (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin (n + 1) ↦ x i.castSucc)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem projCastSucc_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 2))) (i : Fin (n + 1)) :
    projCastSucc n x i = x i.castSucc := rfl

end CanonicalMaps

/-! ### 4. Desirable Properties of Multivariate Coefficients of Variation (Section 3) -/

section AxiomaticProperties

/-- **Coherence** (`arXiv:2411.19529`, Section 3.1): when applied to a one-dimensional regular
measure `μ`, `γ 1 μ` coincides with the univariate coefficient of variation `univCV`. -/
@[expose, nolint defsWithUnderscore]
def IsCoherent (γ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n)) → ℝ) : Prop :=
  ∀ (μ : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure μ],
    IsRegular μ → γ 1 μ = univCV (μ.map fin1Equiv)

theorem isCoherent_def (γ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n)) → ℝ) :
    IsCoherent γ ↔
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure μ],
        IsRegular μ → γ 1 μ = univCV (μ.map fin1Equiv) := Iff.rfl

/-- Pushing a regular probability measure `μ` on `EuclideanSpace ℝ ι` onto coordinate `i`
and lifting to `EuclideanSpace ℝ (Fin 1)` via `fin1Equiv.symm` yields a regular measure
whenever `meanVec μ i ≠ 0`. -/
theorem isRegular_map_proj_fin1Equiv_symm {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : IsRegular μ)
    {i : ι} (hmean : meanVec μ i ≠ 0) :
    IsRegular ((μ.map (EuclideanSpace.proj (𝕜 := ℝ) i)).map fin1Equiv.symm) := by
  have : IsProbabilityMeasure (μ.map (EuclideanSpace.proj (𝕜 := ℝ) i)) :=
    ⟨by rw [Measure.map_apply (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
      MeasurableSet.univ]; simp⟩
  have hmem : MemLp id 2 (μ.map (EuclideanSpace.proj (𝕜 := ℝ) i)) := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aemeasurable]
    exact hμ.memLp.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hvar : Var[id; μ.map (EuclideanSpace.proj (𝕜 := ℝ) i)] ≠ 0 := by
    rw [variance_map aemeasurable_id
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aemeasurable]
    exact (hμ.proj_var_pos i).ne'
  have hm : ∫ x : ℝ, x ∂(μ.map (EuclideanSpace.proj (𝕜 := ℝ) i)) ≠ 0 := by
    rw [show (fun x : ℝ ↦ x) = id from rfl,
      integral_map (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aemeasurable
        aestronglyMeasurable_id]
    simpa [meanVec_apply hμ.integrable i] using hmean
  exact isRegular_map_fin1Equiv_symm hmem hvar hm

/-- If `γ` is coherent, evaluating `γ 1` on the `i`-th 1D coordinate marginal of a regular measure
`μ` (with `meanVec μ i ≠ 0`) coincides with `univCV`. -/
theorem IsCoherent.proj_fin1Equiv
    {γ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n)) → ℝ} (hγ : IsCoherent γ)
    {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (hμ : IsRegular μ) {i : ι} (hmean : meanVec μ i ≠ 0) :
    γ 1 ((μ.map (EuclideanSpace.proj (𝕜 := ℝ) i)).map fin1Equiv.symm) =
      univCV (μ.map (EuclideanSpace.proj (𝕜 := ℝ) i)) := by
  have hreg := isRegular_map_proj_fin1Equiv_symm hμ hmean
  have : IsProbabilityMeasure (μ.map (EuclideanSpace.proj (𝕜 := ℝ) i)) :=
    ⟨by rw [Measure.map_apply (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
      MeasurableSet.univ]; simp⟩
  have : IsProbabilityMeasure
      ((μ.map (EuclideanSpace.proj (𝕜 := ℝ) i)).map fin1Equiv.symm) :=
    ⟨by rw [Measure.map_apply fin1Equiv.symm.continuous.measurable MeasurableSet.univ]; simp⟩
  rw [hγ _ hreg, Measure.map_map fin1Equiv.continuous.measurable
    fin1Equiv.symm.continuous.measurable]
  simp

/-- **Scale invariance** (`arXiv:2411.19529`, Section 3.2): `γ n (μ_A) = γ n μ` for every
invertible `n × n` matrix `A`. -/
@[expose, nolint defsWithUnderscore]
def IsScaleInvariant (γ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n)) → ℝ) : Prop :=
  ∀ (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ],
    IsRegular μ → ∀ (A : Matrix (Fin n) (Fin n) ℝ), IsUnit A.det →
      γ n (μ.map A.toEuclideanLin) = γ n μ

theorem isScaleInvariant_def (γ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n)) → ℝ) :
    IsScaleInvariant γ ↔
      ∀ (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ],
        IsRegular μ → ∀ (A : Matrix (Fin n) (Fin n) ℝ), IsUnit A.det →
          γ n (μ.map A.toEuclideanLin) = γ n μ := Iff.rfl

/-- **Splitting Uncorrelated Features (SUF)** (`arXiv:2411.19529`, Section 3.3): for every
dimension `n`, there exists `G : (Fin n → ℝ) → [0, ∞)` such that for every regular `μ` with
diagonal covariance matrix and nonzero marginal means,
`γ n μ = G (fun i ↦ γ 1 ((μ.map (EuclideanSpace.proj (𝕜 := ℝ) i)).map fin1Equiv.symm))`. -/
@[expose, nolint defsWithUnderscore]
def IsSUF (γ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n)) → ℝ) : Prop :=
  ∀ n : ℕ, ∃ G : (Fin n → ℝ) → ℝ, (∀ y, 0 ≤ G y) ∧
    ∀ (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ],
      IsRegular μ →
      (∀ i j, i ≠ j → TauCeti.covMatrix μ i j = 0) →
      (∀ i, meanVec μ i ≠ 0) →
      γ n μ = G (fun i ↦ γ 1 ((μ.map (EuclideanSpace.proj (𝕜 := ℝ) i)).map fin1Equiv.symm))

theorem isSUF_def (γ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n)) → ℝ) :
    IsSUF γ ↔
      ∀ n : ℕ, ∃ G : (Fin n → ℝ) → ℝ, (∀ y, 0 ≤ G y) ∧
        ∀ (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ],
          IsRegular μ →
          (∀ i j, i ≠ j → TauCeti.covMatrix μ i j = 0) →
          (∀ i, meanVec μ i ≠ 0) →
          γ n μ =
            G (fun i ↦ γ 1 ((μ.map (EuclideanSpace.proj (𝕜 := ℝ) i)).map fin1Equiv.symm)) :=
  Iff.rfl

/-- **Rising tide** (`arXiv:2411.19529`, Section 3.4, Definition `def:rising`): for every regular
`μ` and constant shift `c` with `cᵀ Σ⁻¹ m ≥ 0`, `γ n (μ_c) ≤ γ n μ`. -/
@[expose, nolint defsWithUnderscore]
def IsRisingTide (γ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n)) → ℝ) : Prop :=
  ∀ (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ],
    IsRegular μ → ∀ (c : EuclideanSpace ℝ (Fin n)),
      0 ≤ inner ℝ c ((TauCeti.covMatrix μ)⁻¹.toEuclideanLin (meanVec μ)) →
      γ n (μ.map (fun x ↦ x + c)) ≤ γ n μ

theorem isRisingTide_def (γ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n)) → ℝ) :
    IsRisingTide γ ↔
      ∀ (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ],
        IsRegular μ → ∀ (c : EuclideanSpace ℝ (Fin n)),
          0 ≤ inner ℝ c ((TauCeti.covMatrix μ)⁻¹.toEuclideanLin (meanVec μ)) →
          γ n (μ.map (fun x ↦ x + c)) ≤ γ n μ := Iff.rfl

/-- **Cloning** (`arXiv:2411.19529`, Section 3.5): `γ (n + n) (cloneMeasure μ) = γ n μ` for every
regular `μ` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose, nolint defsWithUnderscore]
def IsCloning (γ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n)) → ℝ) : Prop :=
  ∀ (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ],
    IsRegular μ → γ (n + n) (cloneMeasure μ) = γ n μ

theorem isCloning_def (γ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n)) → ℝ) :
    IsCloning γ ↔
      ∀ (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ],
        IsRegular μ → γ (n + n) (cloneMeasure μ) = γ n μ := Iff.rfl

/-- **Dimension stability** (`arXiv:2411.19529`, Section 3.6, Definition `def:dimstable`): for any
consistent sequence `{μ^{(n+1)}}_{n ≥ 0}` of regular probability measures with independent
coordinates and nonzero marginal means, if `CV(X_{n+1}^{(n+1)}) → L`, then
`γ (n + 1) (μ n) → L`. -/
@[expose, nolint defsWithUnderscore]
def IsDimensionStable (γ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n)) → ℝ) : Prop :=
  ∀ (μ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin (n + 1))))
    [∀ n, IsProbabilityMeasure (μ n)],
    (∀ n, IsRegular (μ n)) →
    (∀ n, iIndepFun (fun i (x : EuclideanSpace ℝ (Fin (n + 1))) ↦ x i) (μ n)) →
    (∀ n, (μ (n + 1)).map (projCastSucc n) = μ n) →
    (∀ n, meanVec (μ n) (Fin.last n) ≠ 0) →
    ∀ L : ℝ,
      Tendsto (fun n ↦ univCV ((μ n).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n))))
        atTop (𝓝 L) →
      Tendsto (fun n ↦ γ (n + 1) (μ n)) atTop (𝓝 L)

theorem isDimensionStable_def (γ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n)) → ℝ) :
    IsDimensionStable γ ↔
      ∀ (μ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin (n + 1))))
        [∀ n, IsProbabilityMeasure (μ n)],
        (∀ n, IsRegular (μ n)) →
        (∀ n, iIndepFun (fun i (x : EuclideanSpace ℝ (Fin (n + 1))) ↦ x i) (μ n)) →
        (∀ n, (μ (n + 1)).map (projCastSucc n) = μ n) →
        (∀ n, meanVec (μ n) (Fin.last n) ≠ 0) →
        ∀ L : ℝ,
          Tendsto (fun n ↦ univCV ((μ n).map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n))))
            atTop (𝓝 L) →
          Tendsto (fun n ↦ γ (n + 1) (μ n)) atTop (𝓝 L) := Iff.rfl

end AxiomaticProperties

/-! ### 5. Concrete Discrete and Independent Product Witnesses -/

section ConcreteMeasures

/-- Symmetric two-point distribution `(1/2) δ_a + (1/2) δ_b` on `ℝ`. -/
@[expose, nolint defsWithUnderscore]
def twoPointMeasure (a b : ℝ) : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac a + (2 : ℝ≥0∞)⁻¹ • Measure.dirac b

theorem twoPointMeasure_def (a b : ℝ) :
    twoPointMeasure a b = (2 : ℝ≥0∞)⁻¹ • Measure.dirac a + (2 : ℝ≥0∞)⁻¹ • Measure.dirac b := rfl

instance isProbabilityMeasure_twoPointMeasure (a b : ℝ) :
    IsProbabilityMeasure (twoPointMeasure a b) := by
  refine ⟨?_⟩
  rw [twoPointMeasure_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Measure.dirac_apply' _ MeasurableSet.univ]
  simp [ENNReal.inv_two_add_inv_two]

theorem integrable_twoPointMeasure {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) (a b : ℝ) :
    Integrable f (twoPointMeasure a b) := by
  rw [twoPointMeasure_def]
  have hne : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  exact (integrable_dirac (eNorm_lt_top)).smul_measure hne |>.add_measure
    ((integrable_dirac (eNorm_lt_top)).smul_measure hne)

theorem memLp_twoPointMeasure {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) (p : ℝ≥0∞)
    (a b : ℝ) : MemLp f p (twoPointMeasure a b) := by
  rw [twoPointMeasure_def]
  have hne : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  have h1 : MemLp f p ((2 : ℝ≥0∞)⁻¹ • Measure.dirac a) :=
    (memLp_dirac (eNorm_lt_top)).smul_measure hne
  have h2 : MemLp f p ((2 : ℝ≥0∞)⁻¹ • Measure.dirac b) :=
    (memLp_dirac (eNorm_lt_top)).smul_measure hne
  exact h1.add_measure h2

theorem integral_twoPointMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) (a b : ℝ) :
    ∫ x, f x ∂(twoPointMeasure a b) = (1 / 2 : ℝ) • f a + (1 / 2 : ℝ) • f b := by
  have hne : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  rw [twoPointMeasure_def,
    integral_add_measure ((integrable_dirac (eNorm_lt_top)).smul_measure hne)
      ((integrable_dirac (eNorm_lt_top)).smul_measure hne),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]

theorem integral_id_twoPointMeasure (a b : ℝ) :
    ∫ x : ℝ, x ∂(twoPointMeasure a b) = (a + b) / 2 := by
  rw [integral_twoPointMeasure]
  simp only [smul_eq_mul]
  ring

theorem variance_id_twoPointMeasure (a b : ℝ) :
    Var[id; twoPointMeasure a b] = (a - b) ^ 2 / 4 := by
  rw [variance_eq_integral (memLp_twoPointMeasure id 2 a b).aemeasurable]
  simp only [id_eq]
  rw [integral_id_twoPointMeasure, integral_twoPointMeasure]
  simp only [smul_eq_mul]
  ring

/-- Product probability measure on `EuclideanSpace ℝ ι` with independent real marginals `μs i`. -/
@[expose, nolint defsWithUnderscore]
def indepMeasure {ι : Type*} [Fintype ι] (μs : ι → Measure ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  (Measure.pi μs).map (WithLp.toLp 2)

theorem indepMeasure_def {ι : Type*} [Fintype ι] (μs : ι → Measure ℝ) :
    indepMeasure μs = (Measure.pi μs).map (WithLp.toLp 2) := rfl

instance isProbabilityMeasure_indepMeasure {ι : Type*} [Fintype ι] (μs : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μs i)] : IsProbabilityMeasure (indepMeasure μs) :=
  ⟨by rw [indepMeasure_def, Measure.map_apply (PiLp.continuous_toLp 2 _).measurable
    MeasurableSet.univ]; simp⟩

theorem indepMeasure_map_proj {ι : Type*} [Fintype ι] (μs : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μs i)] (i : ι) :
    (indepMeasure μs).map (EuclideanSpace.proj (𝕜 := ℝ) i) = μs i := by
  rw [indepMeasure_def, Measure.map_map (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
    (PiLp.continuous_toLp 2 _).measurable]
  exact (measurePreserving_eval μs i).map_eq

theorem iIndepFun_indepMeasure {ι : Type*} [Fintype ι] (μs : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μs i)] :
    iIndepFun (fun i (x : EuclideanSpace ℝ ι) ↦ x i) (indepMeasure μs) := by
  change iIndepFun (fun i ↦ ⇑(EuclideanSpace.proj (𝕜 := ℝ) i)) (indepMeasure μs)
  rw [iIndepFun_iff_map_fun_eq_pi_map
    (fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aemeasurable)]
  have h1 : (indepMeasure μs).map (fun (ω : EuclideanSpace ℝ ι) (i : ι) ↦
      EuclideanSpace.proj (𝕜 := ℝ) i ω) = Measure.pi μs := by
    rw [indepMeasure_def, Measure.map_map
      (continuous_pi fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).measurable
      (PiLp.continuous_toLp 2 _).measurable]
    exact Measure.map_id
  rw [h1]
  congr 1
  funext i
  exact (indepMeasure_map_proj μs i).symm

theorem memLp_indepMeasure {ι : Type*} [Fintype ι] {μs : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μs i)] {q : ℝ≥0∞}
    (hμs : ∀ i, MemLp id q (μs i)) : MemLp id q (indepMeasure μs) := by
  classical
  rw [indepMeasure_def, memLp_map_measure_iff aestronglyMeasurable_id
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).aemeasurable]
  have hsum : (id ∘ WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) =
      ∑ i : ι, fun x : ι → ℝ ↦ x i • (WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ))) := by
    ext x j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  have hterm (i : ι) :
      MemLp (fun x : ι → ℝ ↦ x i • (WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ)))) q
        (Measure.pi μs) := by
    have hi : MemLp (fun x : ι → ℝ ↦ x i) q (Measure.pi μs) := by
      have hmap : (Measure.pi μs).map (Function.eval i) = μs i :=
        (measurePreserving_eval μs i).map_eq
      have h0 : MemLp id q ((Measure.pi μs).map (Function.eval i)) := by rw [hmap]; exact hμs i
      exact (memLp_map_measure_iff aestronglyMeasurable_id
        (measurable_pi_apply i).aemeasurable).mp h0
    let L : ℝ →L[ℝ] EuclideanSpace ℝ ι :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight
        (WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ)))
    exact hi.continuousLinearMap_comp L
  have hfin (s : Finset ι) :
      MemLp (∑ i ∈ s,
        fun x : ι → ℝ ↦ x i • (WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ)))) q
        (Measure.pi μs) := by
    induction s using Finset.induction_on with
    | empty =>
        simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (hterm a).add ih
  exact hfin Finset.univ

theorem meanVec_indepMeasure {ι : Type*} [Fintype ι] {μs : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μs i)] (hμs : ∀ i, Integrable id (μs i)) (i : ι) :
    meanVec (indepMeasure μs) i = ∫ x, x ∂(μs i) := by
  classical
  have hint : Integrable id (indepMeasure μs) := by
    rw [indepMeasure_def, integrable_map_measure aestronglyMeasurable_id
      (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).aemeasurable]
    have hsum : (id ∘ WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) =
        ∑ k : ι,
          fun x : ι → ℝ ↦ x k • (WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ))) := by
      ext x j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    have hterm (k : ι) :
        Integrable
          (fun x : ι → ℝ ↦ x k • (WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ))))
          (Measure.pi μs) := by
      have hk : Integrable (fun x : ι → ℝ ↦ x k) (Measure.pi μs) :=
        ((measurePreserving_eval μs k).integrable_comp (hμs k).aestronglyMeasurable).mpr (hμs k)
      exact hk.smul_const _
    have hfin (s : Finset ι) :
        Integrable
          (∑ k ∈ s,
            fun x : ι → ℝ ↦ x k • (WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ))))
          (Measure.pi μs) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact (hterm a).add ih
    exact hfin Finset.univ
  rw [meanVec_apply hint]
  have hmap := integral_map (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aemeasurable
    aestronglyMeasurable_id (μ := indepMeasure μs)
  rw [indepMeasure_map_proj μs i] at hmap
  exact hmap.symm

theorem covMatrix_indepMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] {μs : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μs i)] (hμs : ∀ i, MemLp id 2 (μs i)) :
    TauCeti.covMatrix (indepMeasure μs) = Matrix.diagonal (fun i ↦ Var[id; μs i]) := by
  rw [covMatrix_eq_diagonal_of_iIndepFun (memLp_indepMeasure hμs)
    (iIndepFun_indepMeasure μs)]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    have hproj := indepMeasure_map_proj μs i
    rw [← hproj, variance_map aemeasurable_id
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aemeasurable]
    rfl
  · simp [hij]

theorem isRegular_indepMeasure {ι : Type*} [Fintype ι] {μs : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μs i)] (hμs : ∀ i, MemLp id 2 (μs i))
    (hvar : ∀ i, 0 < Var[id; μs i]) (hm : ∃ i, ∫ x, x ∂(μs i) ≠ 0) :
    IsRegular (indepMeasure μs) := by
  classical
  refine ⟨memLp_indepMeasure hμs, ?_, ?_⟩
  · rw [covMatrix_indepMeasure hμs]
    exact Matrix.PosDef.diagonal hvar
  · rcases hm with ⟨i, hi⟩
    intro h0
    have hmean := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) h0
    rw [meanVec_indepMeasure (fun k ↦ (hμs k).integrable one_le_two) i] at hmean
    exact hi hmean

end ConcreteMeasures

/-! ### 6. Albert–Zhang Coherence, Printed Formula Erratum, and Section 5.3 Arithmetic -/

section AlbertZhangErrata

/-- The canonical Albert–Zhang coefficient of variation `mcvAZ` (using `(mᵀ m)²` in the
denominator) is coherent. -/
theorem mcvAZ_coherent : IsCoherent (fun _ μ ↦ mcvAZ μ) := by
  intro μ _ hμ
  dsimp only
  rw [mcvAZ_def, univCV_def, integral_id_map_fin1Equiv hμ.integrable,
    variance_id_map_fin1Equiv hμ.memLp]
  have hm0 : meanVec μ 0 ≠ 0 := by
    intro h0
    exact hμ.meanNeZero (by ext i; fin_cases i; exact h0)
  have hinner : inner ℝ (meanVec μ) ((TauCeti.covMatrix μ).toEuclideanLin (meanVec μ)) =
      meanVec μ 0 ^ 2 * TauCeti.covMatrix μ 0 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    ring
  have hnorm : ‖meanVec μ‖ ^ 4 = meanVec μ 0 ^ 4 := by
    have hnorm4 : ‖meanVec μ‖ ^ 4 = (‖meanVec μ‖ ^ 2) ^ 2 := by ring
    rw [hnorm4, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, sq_abs]
    ring
  rw [hinner, hnorm]
  have hdiv : meanVec μ 0 ^ 2 * TauCeti.covMatrix μ 0 0 / meanVec μ 0 ^ 4 =
      TauCeti.covMatrix μ 0 0 / meanVec μ 0 ^ 2 := by
    field_simp [hm0]
  rw [hdiv, Real.sqrt_div hμ.covPosDef.diag_pos.le, Real.sqrt_sq_eq_abs]

/-- **Erratum 3(a)** (`arXiv:2411.19529`, Section 2.2 eq. (8)): the printed Albert–Zhang formula
`mcvAZPrinted` (missing the square on `mᵀ m`) is not coherent. Witness: symmetric two-point
distribution on `{1, 3}` (mean `2`, variance `1`). -/
theorem erratum_mcvAZPrinted_not_coherent :
    ¬ IsCoherent (fun _ μ ↦ mcvAZPrinted μ) := by
  intro hcoh
  let ν := twoPointMeasure 1 3
  let μ := ν.map fin1Equiv.symm
  have hvar : Var[id; ν] = 1 := by
    rw [variance_id_twoPointMeasure]; norm_num
  have hmean : ∫ x, x ∂ν = 2 := by
    rw [integral_id_twoPointMeasure]; norm_num
  have hreg : IsRegular μ :=
    isRegular_map_fin1Equiv_symm (memLp_twoPointMeasure id 2 1 3) (by rw [hvar]; norm_num)
      (by rw [hmean]; norm_num)
  have heq := hcoh μ hreg
  dsimp only at heq
  have hmap : μ.map fin1Equiv = ν := by
    rw [Measure.map_map fin1Equiv.continuous.measurable fin1Equiv.symm.continuous.measurable]
    simp
  have hcov : TauCeti.covMatrix μ 0 0 = 1 := by
    rw [← variance_id_map_fin1Equiv hreg.memLp, hmap, hvar]
  have hm0 : meanVec μ 0 = 2 := by
    rw [← integral_id_map_fin1Equiv hreg.integrable, hmap, hmean]
  have hL : mcvAZPrinted μ = 1 := by
    rw [mcvAZPrinted_def]
    have hinner : inner ℝ (meanVec μ) ((TauCeti.covMatrix μ).toEuclideanLin (meanVec μ)) = 4 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [hcov, hm0]
      norm_num
    have hnorm : ‖meanVec μ‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, hm0]
      norm_num
    rw [hinner, hnorm]
    norm_num
  have hR : univCV (μ.map fin1Equiv) = 1 / 2 := by
    rw [hmap, univCV_def, hvar, hmean]
    norm_num
  rw [hL, hR] at heq
  norm_num at heq

/-- **Erratum 3(b)** (`arXiv:2411.19529`, Section 5.3, lines 1175–1191): for `m = (1, 0.1)` and
`Σ = diag(1, 100)`, `γ_AZ(m) = √2 / 1.01` rather than `2 / (1.001)²`; the printed shift
`c_printed = (0, 0.99)` yields `m + c_printed = (1, 1.09) ≠ (1, 1)` (while `(1, 1)` requires
`c = (0, 0.9)` and yields `√101 / 2` rather than `101 / 4`). -/
theorem erratum_mcvAZ_example_values :
    let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 10]
    let cPrinted : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 99 / 100]
    let mc : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 100]
    m + cPrinted ≠ mc ∧
      Real.sqrt (inner ℝ m (S.toEuclideanLin m) / ‖m‖ ^ 4) = Real.sqrt 2 / (101 / 100) ∧
      Real.sqrt (inner ℝ mc (S.toEuclideanLin mc) / ‖mc‖ ^ 4) = Real.sqrt 101 / 2 ∧
      Real.sqrt 2 / (101 / 100) ≠ 2 / (1001 / 1000) ^ 2 ∧
      Real.sqrt 101 / 2 ≠ 101 / 4 := by
  intro m cPrinted mc S
  have hneq : m + cPrinted ≠ mc := by
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [m, cPrinted, mc] at h1
    norm_num at h1
  have hm_inner : inner ℝ m (S.toEuclideanLin m) = 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, m, S]
    norm_num
  have hm_norm : ‖m‖ ^ 4 = (101 / 100 : ℝ) ^ 2 := by
    have h2 : ‖m‖ ^ 2 = 101 / 100 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [m]
      norm_num
    rw [show ‖m‖ ^ 4 = (‖m‖ ^ 2) ^ 2 by ring, h2]
  have hmc_inner : inner ℝ mc (S.toEuclideanLin mc) = 101 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mc, S]
    norm_num
  have hmc_norm : ‖mc‖ ^ 4 = 4 := by
    have h2 : ‖mc‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [mc]
      norm_num
    rw [show ‖mc‖ ^ 4 = (‖mc‖ ^ 2) ^ 2 by ring, h2]
    norm_num
  refine ⟨hneq, ?_, ?_, ?_, ?_⟩
  · rw [hm_inner, hm_norm, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  · rw [hmc_inner, hmc_norm, Real.sqrt_div (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  · intro h
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [div_pow, hs] at hsq
    norm_num at hsq
  · intro h
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h
    have hs : Real.sqrt 101 ^ 2 = 101 := Real.sq_sqrt (by norm_num)
    rw [div_pow, hs] at hsq
    norm_num at hsq

end AlbertZhangErrata

end Papers.arxiv_2411_19529
