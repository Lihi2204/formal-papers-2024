module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyuan Lu, Muhammad Hanif, Takumi Shimizu,
   and Takeshi Hatanaka, "Angle-Aware Coverage with Camera Rotational Motion Control",
   arXiv:2404.13915 (v1), https://arxiv.org/abs/2404.13915. Original paper copyright (c) 2024
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13915.Geometry

/-!
# Boolean Point-Coverage Metric, Burst Sampling, and Gimbal Coverage Separation

Formalization under standard Lean axioms of the Boolean point-coverage evaluation metric,
finite-frequency burst-sampled cumulative uncovered-point counting, and the strict geometric
coverage advantage of camera gimbal rotational control over fixed-downward cameras from Zhiyuan Lu,
Muhammad Hanif, Takumi Shimizu, and Takeshi Hatanaka, *Angle-Aware Coverage with Camera Rotational
Motion Control* (`arXiv:2404.13915v1`, Section 5):

1. **Boolean point-coverage criteria and Gaussian performance bridge**: dual-threshold predicates
   `IsPointCoveredBy` and `IsPointCoveredFromAbove` guarding
   `worldRelVec zc p q ≠ 0`, threshold monotonicity, cosine characterizations, and the
   quantitative lower bound `coveragePerf_ge_of_isPointCoveredBy`.
2. **Burst-sampled cumulative coverage and monotone uncovered-point count**: discrete-shoot covered
   sets `coveredCellsUpTo` and `coveredCellsFromAboveUpTo`, uncovered sets
   `uncoveredCellsUpTo` and `uncoveredCellsFromAboveUpTo`, and integer counts
   `uncoveredCountUpTo` and `uncoveredCountFromAboveUpTo`, with monotonicity,
   antitonicity, partition cardinality identities, and single-shoot strict-decrease equivalences.
3. **Spherical angle triangle inequality and strict separation over fixed downward cameras**: unit
   vector spherical triangle inequality `arccos_inner_le_add`, fixed downward pose
   `fixedDownwardState`, global impossibility on shallow-elevation targets ($\theta_j^v =
   \pi/6$) at $\mathrm{fov} = \pi/6$ and $\tau = \pi/16$, exact in-bounds gimbal achievability, and
   strict burst-sampled uncovered-count separation.

## Main declarations

* `IsPointCoveredBy`, `IsPointCoveredFromAbove`,
  `isPointCoveredBy_iff_cos`, `isPointCoveredFromAbove_iff_cos`
* `fovPenalty_le_sq_of_isPointCoveredBy`,
  `anglePenalty_le_sq_of_isPointCoveredBy`,
  `coveragePerf_ge_of_isPointCoveredBy`,
  `viewCosine_lt_cos_viewVert_of_targetZ_lt`,
  `not_isPointCoveredBy_of_targetZ_lt`
* `coveredCellsUpTo`, `uncoveredCellsUpTo`, `uncoveredCountUpTo`,
  `coveredCellsUpTo_mono`, `uncoveredCellsUpTo_antitone`,
  `uncoveredCountUpTo_antitone`, `card_covered_add_uncoveredCountUpTo`,
  `uncoveredCountUpTo_succ_lt_iff`
* `coveredCellsFromAboveUpTo`, `uncoveredCellsFromAboveUpTo`,
  `uncoveredCountFromAboveUpTo`, `coveredCellsFromAboveUpTo_mono`,
  `uncoveredCellsFromAboveUpTo_antitone`, `uncoveredCountFromAboveUpTo_antitone`,
  `card_coveredFromAbove_add_uncoveredCountFromAboveUpTo`,
  `uncoveredCountFromAboveUpTo_succ_lt_iff`
* `arccos_inner_le_add`, `fixedDownwardState`,
  `not_isPointCoveredFromAbove_fixedDownwardState`,
  `not_isPointCoveredBy_fixedDownwardState`,
  `isPointCoveredFromAbove_gimbal_of_targetZ_lt`,
  `exists_inDroneSpace_isPointCoveredFromAbove_shallow`,
  `one_le_uncoveredCountFromAboveUpTo_of_fixedDownward`,
  `uncoveredCountFromAboveUpTo_lt_of_subset_of_fixedDownward`,
  `uncoveredCountUpTo_lt_of_subset_of_fixedDownward`,
  `exists_inDroneSpace_gimbalSeq_uncoveredCountFromAboveUpTo_lt_all_shoots`,
  `exists_inDroneSpace_gimbalSeq_uncoveredCountFromAboveUpTo_lt_of_stopped`

## Source correspondence

* Section 5, simulation domain $[-1, 1]^2 \times [0, 1/2] \times [-\pi, \pi) \times [\pi/6, \pi/2]$,
  altitude $z_c = 1$, $\mathrm{fov} = \pi/6$, and fixed downward pose $\varphi_i = 0, \phi_i =
  \pi/2$: `fixedDownwardState`,
  `exists_inDroneSpace_isPointCoveredFromAbove_shallow`.
* Section 5, Boolean point-coverage standard ($\tau = \pi/16$) and $5\,\mathrm{Hz}$ burst-sampled
  uncovered-point count: `IsPointCoveredBy`, `IsPointCoveredFromAbove`,
  `uncoveredCountUpTo`, `uncoveredCountFromAboveUpTo`,
  `not_isPointCoveredFromAbove_fixedDownwardState`,
  `exists_inDroneSpace_gimbalSeq_uncoveredCountFromAboveUpTo_lt_of_stopped`.

Under equations (2)–(3) and (5), $v_{ij}^w = q_j^{\mathrm{pos}} - p_i^{\mathrm{pos}}$ has negative
vertical component $z_j - z_c < 0$ when $z_c = 1 > z_j \in [0, 1/2]$, whereas $v_j$ has positive
vertical component $\sin\theta_j^v > 0$; `not_isPointCoveredBy_of_targetZ_lt` shows that no state
satisfies $\arccos(v_j \cdot v_{ij}^w / \Vert v_{ij}^w\Vert) \le \pi/16$ on Section 5's domain at
$z_c = 1$. Measuring the viewing ray from target to drone via $-v_{ij}^w / \Vert v_{ij}^w\Vert$
(`IsPointCoveredFromAbove`) resolves the orientation sign; both conventions are formalized and
fixed-camera impossibility holds under each (see also `README.md`, `Formalization Notes`).
-/

@[expose] public section

open Set
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2404_13915

/-! ## 1. Boolean Point-Coverage Criteria and Gaussian Performance Lower Bound -/

/-- Boolean point-coverage criterion under the drone-to-target vector sign convention of equations
(4)–(5): state `p` at altitude `zc` with camera frame `R` covers `q` within `fov` and `τ` when
`worldRelVec zc p q ≠ 0`, `arccos (fovCosine R zc p q) ≤ fov`, and
`arccos (viewCosine zc p q) ≤ τ`. -/
def IsPointCoveredBy (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov τ : ℝ)
    (p : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) : Prop :=
  worldRelVec zc p q ≠ 0 ∧ Real.arccos (fovCosine R zc p q) ≤ fov ∧
    Real.arccos (viewCosine zc p q) ≤ τ

/-- Boolean point-coverage criterion along the upward target-to-drone ray $-v_{ij}^w /
\Vert v_{ij}^w\Vert$: state `p` at altitude `zc` with camera frame `R` covers `q` within `fov` and
`τ` when `worldRelVec zc p q ≠ 0`, `arccos (fovCosine R zc p q) ≤ fov`, and
`arccos (-viewCosine zc p q) ≤ τ`. -/
def IsPointCoveredFromAbove (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov τ : ℝ)
    (p : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) : Prop :=
  worldRelVec zc p q ≠ 0 ∧ Real.arccos (fovCosine R zc p q) ≤ fov ∧
    Real.arccos (-viewCosine zc p q) ≤ τ

theorem isPointCoveredBy_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov τ : ℝ)
    (p : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) :
    IsPointCoveredBy R zc fov τ p q = (worldRelVec zc p q ≠ 0 ∧
      Real.arccos (fovCosine R zc p q) ≤ fov ∧ Real.arccos (viewCosine zc p q) ≤ τ) := rfl

theorem isPointCoveredFromAbove_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov τ : ℝ)
    (p : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) :
    IsPointCoveredFromAbove R zc fov τ p q = (worldRelVec zc p q ≠ 0 ∧
      Real.arccos (fovCosine R zc p q) ≤ fov ∧ Real.arccos (-viewCosine zc p q) ≤ τ) := rfl

@[simp, grind =] theorem isPointCoveredBy_iff {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {zc fov τ : ℝ} {p : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)} :
    IsPointCoveredBy R zc fov τ p q ↔ worldRelVec zc p q ≠ 0 ∧
      Real.arccos (fovCosine R zc p q) ≤ fov ∧ Real.arccos (viewCosine zc p q) ≤ τ := Iff.rfl

@[simp, grind =] theorem isPointCoveredFromAbove_iff
    {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov τ : ℝ}
    {p : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)} :
    IsPointCoveredFromAbove R zc fov τ p q ↔ worldRelVec zc p q ≠ 0 ∧
      Real.arccos (fovCosine R zc p q) ≤ fov ∧ Real.arccos (-viewCosine zc p q) ≤ τ := Iff.rfl

/-- `IsPointCoveredBy` is monotone in `fov` and `τ`. -/
theorem IsPointCoveredBy.mono {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {zc fov₁ fov₂ τ₁ τ₂ : ℝ} {p : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)}
    (h : IsPointCoveredBy R zc fov₁ τ₁ p q) (hfov : fov₁ ≤ fov₂) (hτ : τ₁ ≤ τ₂) :
    IsPointCoveredBy R zc fov₂ τ₂ p q :=
  ⟨h.1, h.2.1.trans hfov, h.2.2.trans hτ⟩

/-- `IsPointCoveredFromAbove` is monotone in `fov` and `τ`. -/
theorem IsPointCoveredFromAbove.mono {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {zc fov₁ fov₂ τ₁ τ₂ : ℝ} {p : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)}
    (h : IsPointCoveredFromAbove R zc fov₁ τ₁ p q) (hfov : fov₁ ≤ fov₂) (hτ : τ₁ ≤ τ₂) :
    IsPointCoveredFromAbove R zc fov₂ τ₂ p q :=
  ⟨h.1, h.2.1.trans hfov, h.2.2.trans hτ⟩

private lemma arccos_le_iff_cos_le {x θ : ℝ} (hx : x ∈ Icc (-1) 1) (hθ : θ ∈ Icc 0 Real.pi) :
    Real.arccos x ≤ θ ↔ Real.cos θ ≤ x :=
  ⟨fun hle ↦ by simpa only [Real.cos_arccos hx.1 hx.2] using
      Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg x) hθ.2 hle,
   fun hcos ↦ by simpa only [Real.arccos_cos hθ.1 hθ.2] using Real.arccos_le_arccos hcos⟩

/-- Cosine characterization of `IsPointCoveredBy` when `fov, τ ∈ [0, π]`. -/
theorem isPointCoveredBy_iff_cos {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov τ : ℝ}
    {p : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)}
    (hfov : fov ∈ Icc 0 Real.pi) (hτ : τ ∈ Icc 0 Real.pi) :
    IsPointCoveredBy R zc fov τ p q ↔ worldRelVec zc p q ≠ 0 ∧
      Real.cos fov ≤ fovCosine R zc p q ∧ Real.cos τ ≤ viewCosine zc p q := by
  rw [isPointCoveredBy_iff, arccos_le_iff_cos_le (fovCosine_mem_Icc R zc p q) hfov,
    arccos_le_iff_cos_le (viewCosine_mem_Icc zc p q) hτ]

/-- Cosine characterization of `IsPointCoveredFromAbove` when `fov, τ ∈ [0, π]`. -/
theorem isPointCoveredFromAbove_iff_cos {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {zc fov τ : ℝ} {p : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)}
    (hfov : fov ∈ Icc 0 Real.pi) (hτ : τ ∈ Icc 0 Real.pi) :
    IsPointCoveredFromAbove R zc fov τ p q ↔ worldRelVec zc p q ≠ 0 ∧
      Real.cos fov ≤ fovCosine R zc p q ∧ Real.cos τ ≤ -viewCosine zc p q := by
  obtain ⟨hl, hu⟩ := viewCosine_mem_Icc zc p q
  rw [isPointCoveredFromAbove_iff, arccos_le_iff_cos_le (fovCosine_mem_Icc R zc p q) hfov,
    arccos_le_iff_cos_le ⟨by linarith, by linarith⟩ hτ]

/-- Under `IsPointCoveredBy R zc fov τ p q`, `fovPenalty R zc fov p q ≤ fov ^ 2`. -/
theorem fovPenalty_le_sq_of_isPointCoveredBy {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {zc fov τ : ℝ} {p : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)}
    (h : IsPointCoveredBy R zc fov τ p q) : fovPenalty R zc fov p q ≤ fov ^ 2 := by
  rw [fovPenalty_def]; nlinarith [Real.arccos_nonneg (fovCosine R zc p q), h.2.1]

/-- Under `IsPointCoveredFromAbove R zc fov τ p q`, `fovPenalty R zc fov p q ≤ fov ^ 2`. -/
theorem fovPenalty_le_sq_of_isPointCoveredFromAbove {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {zc fov τ : ℝ} {p : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)}
    (h : IsPointCoveredFromAbove R zc fov τ p q) : fovPenalty R zc fov p q ≤ fov ^ 2 := by
  rw [fovPenalty_def]; nlinarith [Real.arccos_nonneg (fovCosine R zc p q), h.2.1]

/-- Under `IsPointCoveredBy R zc fov τ p q`, `anglePenalty zc p q ≤ τ ^ 2`. -/
theorem anglePenalty_le_sq_of_isPointCoveredBy {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {zc fov τ : ℝ} {p : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)}
    (h : IsPointCoveredBy R zc fov τ p q) : anglePenalty zc p q ≤ τ ^ 2 := by
  rw [anglePenalty_def]; nlinarith [Real.arccos_nonneg (viewCosine zc p q), h.2.2]

/-- Quantitative Gaussian performance bridge: under `IsPointCoveredBy R zc fov τ p q`,
`coveragePerf R zc fov σ₁ σ₂ p q` is at least
$\exp(-\mathrm{fov}^2 / (2\sigma_1^2)) \exp(-\tau^2 / (2\sigma_2^2))$. -/
theorem coveragePerf_ge_of_isPointCoveredBy {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {zc fov τ : ℝ} (σ₁ σ₂ : ℝ) {p : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)}
    (h : IsPointCoveredBy R zc fov τ p q) :
    Real.exp (-fov ^ 2 / (2 * σ₁ ^ 2)) * Real.exp (-τ ^ 2 / (2 * σ₂ ^ 2)) ≤
      coveragePerf R zc fov σ₁ σ₂ p q := by
  rw [coveragePerf_def]
  exact mul_le_mul
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (fovPenalty_le_sq_of_isPointCoveredBy h)) (by positivity)))
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (anglePenalty_le_sq_of_isPointCoveredBy h)) (by positivity)))
    (Real.exp_nonneg _) (Real.exp_nonneg _)

/-- When `targetZ q < zc` and `viewVert q ∈ (0, π/2]`, `viewCosine zc p q < cos (viewVert q)`. -/
theorem viewCosine_lt_cos_viewVert_of_targetZ_lt {zc : ℝ} (p : EuclideanSpace ℝ (Fin 4))
    {q : EuclideanSpace ℝ (Fin 5)} (hz : targetZ q < zc) (hθv : viewVert q ∈ Ioc 0 (Real.pi / 2)) :
    viewCosine zc p q < Real.cos (viewVert q) := by
  let w := worldRelVec zc p q
  have hw2 : w 2 < 0 := by dsimp only [w]; rw [worldRelVec_two]; linarith
  have hw_norm_sq : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity)]
    simp only [Real.norm_eq_abs, sq_abs]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (worldRelVec_ne_zero_of_targetZ_ne p hz.ne)
  have hcs : (Real.cos (viewHoriz q) * w 0 + Real.sin (viewHoriz q) * w 1) ^ 2 +
      (Real.cos (viewHoriz q) * w 1 - Real.sin (viewHoriz q) * w 0) ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    linear_combination (w 0 ^ 2 + w 1 ^ 2) * Real.cos_sq_add_sin_sq (viewHoriz q)
  have hxy_le : Real.cos (viewHoriz q) * w 0 + Real.sin (viewHoriz q) * w 1 ≤ ‖w‖ := by
    nlinarith [sq_nonneg (Real.cos (viewHoriz q) * w 1 - Real.sin (viewHoriz q) * w 0),
      sq_nonneg (w 2), sq_nonneg (‖w‖ - (Real.cos (viewHoriz q) * w 0 +
        Real.sin (viewHoriz q) * w 1)), hw_pos]
  have hcos_nonneg : 0 ≤ Real.cos (viewVert q) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθv.1, Real.pi_pos], hθv.2⟩
  have hsin_pos : 0 < Real.sin (viewVert q) :=
    Real.sin_pos_of_pos_of_lt_pi hθv.1 (by linarith [hθv.2, Real.pi_pos])
  rw [viewCosine_def, div_lt_iff₀ hw_pos, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, viewDir_zero, viewDir_one, viewDir_two]
  nlinarith [mul_neg_of_pos_of_neg hsin_pos hw2]

/-- Orientation-sign obstruction: when `targetZ q < zc`, `viewVert q ∈ (0, π/2]`, and
`τ ∈ [0, viewVert q]`, no state `p` satisfies `IsPointCoveredBy R zc fov τ p q`. -/
theorem not_isPointCoveredBy_of_targetZ_lt (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {zc : ℝ} (fov : ℝ) {τ : ℝ} (p : EuclideanSpace ℝ (Fin 4)) {q : EuclideanSpace ℝ (Fin 5)}
    (hz : targetZ q < zc) (hθv : viewVert q ∈ Ioc 0 (Real.pi / 2))
    (hτ : τ ∈ Icc 0 (viewVert q)) : ¬ IsPointCoveredBy R zc fov τ p q := fun hcov ↦ by
  have htau_pi : τ ∈ Icc 0 Real.pi := ⟨hτ.1, hτ.2.trans (by linarith [hθv.2, Real.pi_pos])⟩
  have hcos_tau := (arccos_le_iff_cos_le (viewCosine_mem_Icc zc p q) htau_pi).mp hcov.2.2
  have hcos_mono := Real.cos_le_cos_of_nonneg_of_le_pi hτ.1 (by linarith [hθv.2, Real.pi_pos]) hτ.2
  linarith [viewCosine_lt_cos_viewVert_of_targetZ_lt p hz hθv]

/-! ## 2. Burst-Sampled Cumulative Coverage and Monotone Uncovered-Point Count -/

private lemma finset_covered_mono {ι κ : Type*} {C : ℕ → Finset κ}
    {cov : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 5) → Prop}
    {pSeq : ℕ → ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)}
    (hC : ∀ k j, j ∈ C k ↔ ∃ s ≤ k, ∃ i : ι, cov (pSeq s i) (q j)) : Monotone C := by
  intro k₁ k₂ hk j hj
  obtain ⟨s, hs, i, hcov⟩ := (hC k₁ j).mp hj
  exact (hC k₂ j).mpr ⟨s, hs.trans hk, i, hcov⟩

private lemma finset_uncovered_antitone {κ : Type*} {C U : ℕ → Finset κ}
    (hmono : Monotone C) (hU : ∀ k j, j ∈ U k ↔ j ∉ C k) : Antitone U :=
  fun k₁ k₂ hk j hj ↦ (hU k₁ j).mpr fun hc ↦ (hU k₂ j).mp hj (hmono hk hc)

private lemma card_covered_add_uncovered_eq {κ : Type*} [Fintype κ] {C U : ℕ → Finset κ}
    (hU : ∀ k j, j ∈ U k ↔ j ∉ C k) (k : ℕ) : (C k).card + (U k).card = Fintype.card κ := by
  classical
  have hdisj : Disjoint (C k) (U k) := Finset.disjoint_left.mpr fun j hc hu ↦ (hU k j).mp hu hc
  have hunion : C k ∪ U k = Finset.univ := by
    ext j; simp only [Finset.mem_union, hU k j, Finset.mem_univ, iff_true]; exact em _
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

private lemma uncovered_card_succ_lt_iff_aux {ι κ : Type*} {C U : ℕ → Finset κ}
    {cov : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 5) → Prop}
    (pSeq : ℕ → ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5))
    (hC : ∀ k j, j ∈ C k ↔ ∃ s ≤ k, ∃ i : ι, cov (pSeq s i) (q j))
    (hU : ∀ k j, j ∈ U k ↔ j ∉ C k) {k : ℕ} :
    (U (k + 1)).card < (U k).card ↔ ∃ j ∈ U k, ∃ i : ι, cov (pSeq (k + 1) i) (q j) := by
  have hsub : U (k + 1) ⊆ U k := finset_uncovered_antitone (finset_covered_mono hC) hU k.le_succ
  refine ⟨fun hlt ↦ ?_, fun ⟨j, hjU, i, hcov⟩ ↦ ?_⟩
  · obtain ⟨j, hjU, hjNot⟩ :=
      Finset.exists_of_ssubset (ssubset_of_subset_of_ne hsub fun heq ↦ (heq ▸ hlt).false)
    rw [hU (k + 1) j, not_not, hC (k + 1) j] at hjNot
    obtain ⟨s, hs, i, hcov⟩ := hjNot
    have hsk : s = k + 1 := by
      by_contra hne_s
      exact (hU k j).mp hjU ((hC k j).mpr ⟨s, Nat.le_of_lt_succ (lt_of_le_of_ne hs hne_s), i, hcov⟩)
    exact ⟨j, hjU, i, hsk ▸ hcov⟩
  · refine Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩)
    exact (hU (k + 1) j).mp (heq ▸ hjU) ((hC (k + 1) j).mpr ⟨k + 1, le_rfl, i, hcov⟩)

/-- Cumulative `Finset` of cells `j : κ` covered under `IsPointCoveredBy` at some shoot
`s ≤ k`. -/
@[irreducible] noncomputable def coveredCellsUpTo {ι κ : Type*} [Fintype κ]
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov τ : ℝ)
    (pSeq : ℕ → ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5)) (k : ℕ) :
    Finset κ := by
  classical
  exact Finset.univ.filter fun j ↦ ∃ s ≤ k, ∃ i : ι, IsPointCoveredBy R zc fov τ (pSeq s i) (q j)

/-- Complementary `Finset` of cells `j : κ` uncovered under `IsPointCoveredBy` after shoot
`k`. -/
@[irreducible] noncomputable def uncoveredCellsUpTo {ι κ : Type*} [Fintype κ]
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov τ : ℝ)
    (pSeq : ℕ → ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5)) (k : ℕ) :
    Finset κ := by
  classical
  exact Finset.univ \ coveredCellsUpTo R zc fov τ pSeq q k

/-- Number of cells remaining uncovered under `IsPointCoveredBy` after shoot `k`. -/
noncomputable def uncoveredCountUpTo {ι κ : Type*} [Fintype κ]
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov τ : ℝ)
    (pSeq : ℕ → ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5)) (k : ℕ) : ℕ :=
  (uncoveredCellsUpTo R zc fov τ pSeq q k).card

theorem uncoveredCountUpTo_def {ι κ : Type*} [Fintype κ]
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov τ : ℝ)
    (pSeq : ℕ → ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5)) (k : ℕ) :
    uncoveredCountUpTo R zc fov τ pSeq q k = (uncoveredCellsUpTo R zc fov τ pSeq q k).card := rfl

@[simp, grind =] theorem mem_coveredCellsUpTo {ι κ : Type*} [Fintype κ]
    {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov τ : ℝ}
    {pSeq : ℕ → ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)} {k : ℕ} {j : κ} :
    j ∈ coveredCellsUpTo R zc fov τ pSeq q k ↔
      ∃ s ≤ k, ∃ i : ι, IsPointCoveredBy R zc fov τ (pSeq s i) (q j) := by
  unfold coveredCellsUpTo; classical simp

@[simp, grind =] theorem mem_uncoveredCellsUpTo {ι κ : Type*} [Fintype κ]
    {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov τ : ℝ}
    {pSeq : ℕ → ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)} {k : ℕ} {j : κ} :
    j ∈ uncoveredCellsUpTo R zc fov τ pSeq q k ↔ j ∉ coveredCellsUpTo R zc fov τ pSeq q k := by
  unfold uncoveredCellsUpTo; classical simp

/-- `coveredCellsUpTo` is monotone in the shoot index `k`. -/
theorem coveredCellsUpTo_mono {ι κ : Type*} [Fintype κ]
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov τ : ℝ)
    (pSeq : ℕ → ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5)) :
    Monotone (coveredCellsUpTo R zc fov τ pSeq q) :=
  finset_covered_mono fun _ _ ↦ mem_coveredCellsUpTo

/-- `uncoveredCellsUpTo` is antitone in the shoot index `k`. -/
theorem uncoveredCellsUpTo_antitone {ι κ : Type*} [Fintype κ]
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov τ : ℝ)
    (pSeq : ℕ → ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5)) :
    Antitone (uncoveredCellsUpTo R zc fov τ pSeq q) :=
  finset_uncovered_antitone (coveredCellsUpTo_mono R zc fov τ pSeq q)
    fun _ _ ↦ mem_uncoveredCellsUpTo

/-- `uncoveredCountUpTo` is antitone in the shoot index `k`. -/
theorem uncoveredCountUpTo_antitone {ι κ : Type*} [Fintype κ]
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov τ : ℝ)
    (pSeq : ℕ → ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5)) :
    Antitone (uncoveredCountUpTo R zc fov τ pSeq q) :=
  fun _ _ hk ↦ Finset.card_le_card (uncoveredCellsUpTo_antitone R zc fov τ pSeq q hk)

/-- Covered and uncovered cell counts partition `Fintype.card κ` at every shoot `k`. -/
theorem card_covered_add_uncoveredCountUpTo {ι κ : Type*} [Fintype κ]
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov τ : ℝ)
    (pSeq : ℕ → ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5)) (k : ℕ) :
    (coveredCellsUpTo R zc fov τ pSeq q k).card + uncoveredCountUpTo R zc fov τ pSeq q k =
      Fintype.card κ :=
  card_covered_add_uncovered_eq (fun _ _ ↦ mem_uncoveredCellsUpTo) k

/-- `uncoveredCountUpTo` strictly decreases from `k` to `k + 1` iff shoot `k + 1` covers
at least one previously uncovered cell. -/
theorem uncoveredCountUpTo_succ_lt_iff {ι κ : Type*} [Fintype κ]
    {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov τ : ℝ}
    {pSeq : ℕ → ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)} {k : ℕ} :
    uncoveredCountUpTo R zc fov τ pSeq q (k + 1) < uncoveredCountUpTo R zc fov τ pSeq q k ↔
      ∃ j ∈ uncoveredCellsUpTo R zc fov τ pSeq q k,
        ∃ i : ι, IsPointCoveredBy R zc fov τ (pSeq (k + 1) i) (q j) :=
  uncovered_card_succ_lt_iff_aux pSeq q (fun _ _ ↦ mem_coveredCellsUpTo)
    (fun _ _ ↦ mem_uncoveredCellsUpTo)

/-- Cumulative `Finset` of cells `j : κ` covered under `IsPointCoveredFromAbove` at some
shoot `s ≤ k`. -/
@[irreducible] noncomputable def coveredCellsFromAboveUpTo {ι κ : Type*} [Fintype κ]
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov τ : ℝ)
    (pSeq : ℕ → ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5)) (k : ℕ) :
    Finset κ := by
  classical
  exact Finset.univ.filter fun j ↦
    ∃ s ≤ k, ∃ i : ι, IsPointCoveredFromAbove R zc fov τ (pSeq s i) (q j)

/-- Complementary `Finset` of cells `j : κ` uncovered under `IsPointCoveredFromAbove`
after shoot `k`. -/
@[irreducible] noncomputable def uncoveredCellsFromAboveUpTo {ι κ : Type*} [Fintype κ]
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov τ : ℝ)
    (pSeq : ℕ → ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5)) (k : ℕ) :
    Finset κ := by
  classical
  exact Finset.univ \ coveredCellsFromAboveUpTo R zc fov τ pSeq q k

/-- Number of cells remaining uncovered under `IsPointCoveredFromAbove` after shoot `k`. -/
noncomputable def uncoveredCountFromAboveUpTo {ι κ : Type*} [Fintype κ]
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov τ : ℝ)
    (pSeq : ℕ → ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5)) (k : ℕ) : ℕ :=
  (uncoveredCellsFromAboveUpTo R zc fov τ pSeq q k).card

theorem uncoveredCountFromAboveUpTo_def {ι κ : Type*} [Fintype κ]
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov τ : ℝ)
    (pSeq : ℕ → ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5)) (k : ℕ) :
    uncoveredCountFromAboveUpTo R zc fov τ pSeq q k =
      (uncoveredCellsFromAboveUpTo R zc fov τ pSeq q k).card := rfl

@[simp, grind =] theorem mem_coveredCellsFromAboveUpTo {ι κ : Type*} [Fintype κ]
    {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov τ : ℝ}
    {pSeq : ℕ → ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)} {k : ℕ} {j : κ} :
    j ∈ coveredCellsFromAboveUpTo R zc fov τ pSeq q k ↔
      ∃ s ≤ k, ∃ i : ι, IsPointCoveredFromAbove R zc fov τ (pSeq s i) (q j) := by
  unfold coveredCellsFromAboveUpTo; classical simp

@[simp, grind =] theorem mem_uncoveredCellsFromAboveUpTo {ι κ : Type*} [Fintype κ]
    {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov τ : ℝ}
    {pSeq : ℕ → ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)} {k : ℕ} {j : κ} :
    j ∈ uncoveredCellsFromAboveUpTo R zc fov τ pSeq q k ↔
      j ∉ coveredCellsFromAboveUpTo R zc fov τ pSeq q k := by
  unfold uncoveredCellsFromAboveUpTo; classical simp

/-- `coveredCellsFromAboveUpTo` is monotone in the shoot index `k`. -/
theorem coveredCellsFromAboveUpTo_mono {ι κ : Type*} [Fintype κ]
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov τ : ℝ)
    (pSeq : ℕ → ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5)) :
    Monotone (coveredCellsFromAboveUpTo R zc fov τ pSeq q) :=
  finset_covered_mono fun _ _ ↦ mem_coveredCellsFromAboveUpTo

/-- `uncoveredCellsFromAboveUpTo` is antitone in the shoot index `k`. -/
theorem uncoveredCellsFromAboveUpTo_antitone {ι κ : Type*} [Fintype κ]
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov τ : ℝ)
    (pSeq : ℕ → ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5)) :
    Antitone (uncoveredCellsFromAboveUpTo R zc fov τ pSeq q) :=
  finset_uncovered_antitone (coveredCellsFromAboveUpTo_mono R zc fov τ pSeq q)
    fun _ _ ↦ mem_uncoveredCellsFromAboveUpTo

/-- `uncoveredCountFromAboveUpTo` is antitone in the shoot index `k`. -/
theorem uncoveredCountFromAboveUpTo_antitone {ι κ : Type*} [Fintype κ]
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov τ : ℝ)
    (pSeq : ℕ → ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5)) :
    Antitone (uncoveredCountFromAboveUpTo R zc fov τ pSeq q) :=
  fun _ _ hk ↦ Finset.card_le_card (uncoveredCellsFromAboveUpTo_antitone R zc fov τ pSeq q hk)

/-- Covered and uncovered cell counts under `IsPointCoveredFromAbove` partition
`Fintype.card κ` at every shoot `k`. -/
theorem card_coveredFromAbove_add_uncoveredCountFromAboveUpTo {ι κ : Type*} [Fintype κ]
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov τ : ℝ)
    (pSeq : ℕ → ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5)) (k : ℕ) :
    (coveredCellsFromAboveUpTo R zc fov τ pSeq q k).card +
      uncoveredCountFromAboveUpTo R zc fov τ pSeq q k = Fintype.card κ :=
  card_covered_add_uncovered_eq (fun _ _ ↦ mem_uncoveredCellsFromAboveUpTo) k

/-- `uncoveredCountFromAboveUpTo` strictly decreases from `k` to `k + 1` iff shoot `k + 1`
covers at least one previously uncovered cell. -/
theorem uncoveredCountFromAboveUpTo_succ_lt_iff {ι κ : Type*} [Fintype κ]
    {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov τ : ℝ}
    {pSeq : ℕ → ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)} {k : ℕ} :
    uncoveredCountFromAboveUpTo R zc fov τ pSeq q (k + 1) <
      uncoveredCountFromAboveUpTo R zc fov τ pSeq q k ↔
      ∃ j ∈ uncoveredCellsFromAboveUpTo R zc fov τ pSeq q k,
        ∃ i : ι, IsPointCoveredFromAbove R zc fov τ (pSeq (k + 1) i) (q j) :=
  uncovered_card_succ_lt_iff_aux pSeq q (fun _ _ ↦ mem_coveredCellsFromAboveUpTo)
    (fun _ _ ↦ mem_uncoveredCellsFromAboveUpTo)

/-! ## 3. Spherical Triangle Inequality and Strict Advantage of Camera Rotational Control -/

/-- Spherical angle triangle inequality on the unit sphere in $\mathbb{R}^3$: for unit vectors
`u`, `v`, and `w`, $\arccos\langle u, w\rangle \le \arccos\langle u, v\rangle +
\arccos\langle v, w\rangle$. -/
theorem arccos_inner_le_add {u v w : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    Real.arccos ⟪u, w⟫ ≤ Real.arccos ⟪u, v⟫ + Real.arccos ⟪v, w⟫ := by
  let α := Real.arccos ⟪u, v⟫
  let β := Real.arccos ⟪v, w⟫
  by_cases hsum : Real.pi ≤ α + β
  · exact (Real.arccos_le_pi ⟪u, w⟫).trans hsum
  · have hle_pi : α + β ≤ Real.pi := le_of_not_ge hsum
    have hnonneg : 0 ≤ α + β := add_nonneg (Real.arccos_nonneg _) (Real.arccos_nonneg _)
    obtain ⟨huv_lo, huv_hi⟩ := abs_le.mp
      (by simpa only [hu, hv, mul_one] using abs_real_inner_le_norm u v)
    obtain ⟨hvw_lo, hvw_hi⟩ := abs_le.mp
      (by simpa only [hv, hw, mul_one] using abs_real_inner_le_norm v w)
    let u' := u - ⟪u, v⟫ • v
    let w' := w - ⟪v, w⟫ • v
    have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    have hww : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
    have hu'_norm : ‖u'‖ = Real.sin α := by
      have hsq : ‖u'‖ ^ 2 = 1 - ⟪u, v⟫ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [u', inner_sub_left, inner_sub_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_comm v u, huu, hvv]; ring
      rw [← Real.sqrt_sq (norm_nonneg u'), hsq, ← Real.sin_arccos]
    have hw'_norm : ‖w'‖ = Real.sin β := by
      have hsq : ‖w'‖ ^ 2 = 1 - ⟪v, w⟫ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [w', inner_sub_left, inner_sub_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_comm w v, hww, hvv]; ring
      rw [← Real.sqrt_sq (norm_nonneg w'), hsq, ← Real.sin_arccos]
    have hinner_orth : ⟪u', w'⟫ = ⟪u, w⟫ - ⟪u, v⟫ * ⟪v, w⟫ := by
      simp only [u', w', inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, hvv]; ring
    have hcs : -(Real.sin α * Real.sin β) ≤ ⟪u', w'⟫ :=
      neg_le_of_abs_le (by simpa only [hu'_norm, hw'_norm] using abs_real_inner_le_norm u' w')
    have hcos_le : Real.cos (α + β) ≤ ⟪u, w⟫ := by
      rw [Real.cos_add, Real.cos_arccos huv_lo huv_hi, Real.cos_arccos hvw_lo hvw_hi]
      linarith [hinner_orth, hcs]
    simpa only [Real.arccos_cos hnonneg hle_pi] using Real.arccos_le_arccos hcos_le

private lemma norm_mulVec_so3 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    ‖(WithLp.toLp 2 (R.1 *ᵥ u.ofLp) : EuclideanSpace ℝ (Fin 3))‖ = ‖u‖ := by
  have horth : R.1ᵀ * R.1 = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1
  have hsq : ‖(WithLp.toLp 2 (R.1 *ᵥ u.ofLp) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq u]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
    have hdot : dotProduct (R.1 *ᵥ u.ofLp) (R.1 *ᵥ u.ofLp) = dotProduct u.ofLp u.ofLp := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, horth, Matrix.vecMul_one]
    simpa only [dotProduct, Fin.sum_univ_three, mul_comm] using hdot
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma arccos_worldOpticalAxis_le_aux (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (zc : ℝ) {p : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)}
    (hw : worldRelVec zc p q ≠ 0) (v : EuclideanSpace ℝ (Fin 3)) (hv : ‖v‖ = 1) :
    Real.arccos ⟪WithLp.toLp 2 (R.1 *ᵥ (opticalAxis p).ofLp), v⟫ ≤
      Real.arccos (fovCosine R zc p q) +
        Real.arccos (⟪v, worldRelVec zc p q⟫ / ‖worldRelVec zc p q‖) := by
  let ηw : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (R.1 *ᵥ (opticalAxis p).ofLp)
  have hη : ‖ηw‖ = 1 := by rw [norm_mulVec_so3, norm_opticalAxis]
  have hw_pos : 0 < ‖worldRelVec zc p q‖ := norm_pos_iff.mpr hw
  let r : EuclideanSpace ℝ (Fin 3) := (‖worldRelVec zc p q‖)⁻¹ • worldRelVec zc p q
  have hr : ‖r‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  have hfov_eq : ⟪ηw, r⟫ = fovCosine R zc p q := by
    rw [real_inner_smul_right, fovCosine_def, inner_opticalAxis_bodyRelVec_eq, norm_bodyRelVec,
      div_eq_mul_inv, mul_comm]
  have hv_eq : ⟪r, v⟫ = ⟪v, worldRelVec zc p q⟫ / ‖worldRelVec zc p q‖ := by
    rw [real_inner_comm, real_inner_smul_right, div_eq_mul_inv, mul_comm]
  simpa only [hfov_eq, hv_eq] using arccos_inner_le_add hη hr hv

/-- Angular triangle bound under `IsPointCoveredBy`: the angle between $R_i \eta_i$ and
$v_j$ is at most $\mathrm{fov} + \tau$. -/
theorem arccos_worldOpticalAxis_viewDir_le_of_isPointCoveredBy
    {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov τ : ℝ}
    {p : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)}
    (h : IsPointCoveredBy R zc fov τ p q) :
    Real.arccos ⟪WithLp.toLp 2 (R.1 *ᵥ (opticalAxis p).ofLp), viewDir q⟫ ≤ fov + τ := by
  have htri := arccos_worldOpticalAxis_le_aux R zc h.1 (viewDir q) (norm_viewDir q)
  rw [← viewCosine_def] at htri
  exact htri.trans (add_le_add h.2.1 h.2.2)

/-- Angular triangle bound under `IsPointCoveredFromAbove`: the angle between $R_i \eta_i$
and $-v_j$ is at most $\mathrm{fov} + \tau$. -/
theorem arccos_neg_worldOpticalAxis_viewDir_le_of_isPointCoveredFromAbove
    {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov τ : ℝ}
    {p : EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)}
    (h : IsPointCoveredFromAbove R zc fov τ p q) :
    Real.arccos (-⟪WithLp.toLp 2 (R.1 *ᵥ (opticalAxis p).ofLp), viewDir q⟫) ≤ fov + τ := by
  have htri := arccos_worldOpticalAxis_le_aux R zc h.1 (-viewDir q)
    (by rw [norm_neg, norm_viewDir])
  rw [inner_neg_right, inner_neg_left, neg_div, ← viewCosine_def] at htri
  exact htri.trans (add_le_add h.2.1 h.2.2)

/-- Fixed vertically downward 4D drone-gimbal state $[x, y, 0, \pi/2]^\top$ ($\varphi_i = 0$,
$\phi_i = \pi/2$). -/
noncomputable def fixedDownwardState (x y : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  mkDroneState x y 0 (Real.pi / 2)

theorem fixedDownwardState_def (x y : ℝ) :
    fixedDownwardState x y = mkDroneState x y 0 (Real.pi / 2) := rfl

@[simp, grind =] theorem droneX_fixedDownwardState (x y : ℝ) :
    droneX (fixedDownwardState x y) = x := rfl
@[simp, grind =] theorem droneY_fixedDownwardState (x y : ℝ) :
    droneY (fixedDownwardState x y) = y := rfl
@[simp, grind =] theorem gimbalHoriz_fixedDownwardState (x y : ℝ) :
    gimbalHoriz (fixedDownwardState x y) = 0 := rfl
@[simp, grind =] theorem gimbalVert_fixedDownwardState (x y : ℝ) :
    gimbalVert (fixedDownwardState x y) = Real.pi / 2 := rfl
@[simp, grind =] theorem dronePos2D_fixedDownwardState (x y : ℝ) :
    dronePos2D (fixedDownwardState x y) = WithLp.toLp 2 ![x, y] := rfl

/-- `fixedDownwardState x y` has body-frame optical axis $[0, 0, 1]^\top$. -/
@[simp, grind =] theorem opticalAxis_fixedDownwardState (x y : ℝ) :
    opticalAxis (fixedDownwardState x y) = WithLp.toLp 2 ![0, 0, 1] := by
  ext i; fin_cases i <;> simp [fixedDownwardState_def, opticalAxis_def, sphericalUnitVec_def]

/-- Whenever $[x, y]^\top \in P$, `fixedDownwardState x y` lies in
`IsInDroneSpace P` with positive vertical gimbal angle $\pi/2$. -/
theorem isInDroneSpace_fixedDownwardState {P : Set (EuclideanSpace ℝ (Fin 2))} {x y : ℝ}
    (hxy : WithLp.toLp 2 ![x, y] ∈ P) :
    IsInDroneSpace P (fixedDownwardState x y) ∧ 0 < gimbalVert (fixedDownwardState x y) := by
  have hpi := Real.pi_pos
  simp only [isInDroneSpace_iff, dronePos2D_fixedDownwardState, gimbalHoriz_fixedDownwardState,
    gimbalVert_fixedDownwardState]
  exact ⟨⟨hxy, ⟨le_rfl, by positivity⟩, ⟨by positivity, le_rfl⟩⟩, by positivity⟩

private lemma inner_worldOpticalAxis_fixedDownwardState (x y : ℝ)
    (q : EuclideanSpace ℝ (Fin 5)) :
    ⟪(WithLp.toLp 2 (downwardCameraFrame.1 *ᵥ
      (opticalAxis (fixedDownwardState x y)).ofLp) : EuclideanSpace ℝ (Fin 3)), viewDir q⟫ =
      -Real.sin (viewVert q) := by
  rw [opticalAxis_fixedDownwardState, PiLp.inner_apply, Fin.sum_univ_three]
  simp [downwardCameraFrame_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- **Fixed-downward camera impossibility (`IsPointCoveredFromAbove`)**: under
`downwardCameraFrame`, `fov = π/6`, and `τ = π/16`, for any altitude `zc`, any `(x, y)`, and any
target `q` with `viewVert q = π/6`, `fixedDownwardState x y` cannot cover `q`. -/
theorem not_isPointCoveredFromAbove_fixedDownwardState (zc x y : ℝ)
    {q : EuclideanSpace ℝ (Fin 5)} (hθv : viewVert q = Real.pi / 6) :
    ¬ IsPointCoveredFromAbove downwardCameraFrame zc (Real.pi / 6) (Real.pi / 16)
      (fixedDownwardState x y) q := fun hcov ↦ by
  have hpi := Real.pi_pos
  have harc := arccos_neg_worldOpticalAxis_viewDir_le_of_isPointCoveredFromAbove hcov
  rw [inner_worldOpticalAxis_fixedDownwardState, neg_neg, hθv, Real.sin_pi_div_six,
    ← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith)] at harc
  linarith

/-- **Fixed-downward camera impossibility (`IsPointCoveredBy`)**: under `downwardCameraFrame`,
`fov = π/6`, and `τ = π/16`, for any altitude `zc` (including `zc = -1` and `zc = 1`), any `(x, y)`,
and any target `q` with `viewVert q = π/6`, `fixedDownwardState x y` cannot cover `q`. -/
theorem not_isPointCoveredBy_fixedDownwardState (zc x y : ℝ)
    {q : EuclideanSpace ℝ (Fin 5)} (hθv : viewVert q = Real.pi / 6) :
    ¬ IsPointCoveredBy downwardCameraFrame zc (Real.pi / 6) (Real.pi / 16)
      (fixedDownwardState x y) q := fun hcov ↦ by
  have hpi := Real.pi_pos
  have harc := arccos_worldOpticalAxis_viewDir_le_of_isPointCoveredBy hcov
  rw [inner_worldOpticalAxis_fixedDownwardState, hθv, Real.sin_pi_div_six] at harc
  have hcos : -(1 / 2 : ℝ) ≤ Real.cos (Real.pi / 3) := by rw [Real.cos_pi_div_three]; norm_num
  have hge : Real.pi / 3 ≤ Real.arccos (-(1 / 2 : ℝ)) := by
    simpa only [Real.arccos_cos (by positivity : 0 ≤ Real.pi / 3) (by linarith)] using
      Real.arccos_le_arccos hcos
  linarith

/-- **Exact gimbal-aligned coverage above shallow targets**: for
$q = [x_0, y_0, z_0, 0, \pi/6]^\top$ with `z₀ < zc` and `0 ≤ fov, τ`, setting
$(\varphi, \phi) = (\pi, \pi/6)$ at $(x_0 + (z_c - z_0)\sqrt{3}, y_0)$ achieves `fovCosine = 1`,
`viewCosine = -1`, and covers `q`. -/
theorem isPointCoveredFromAbove_gimbal_of_targetZ_lt {zc x₀ y₀ z₀ fov τ : ℝ}
    (hz : z₀ < zc) (hfov : 0 ≤ fov) (hτ : 0 ≤ τ) :
    let p := mkDroneState (x₀ + (zc - z₀) * Real.sqrt 3) y₀ Real.pi (Real.pi / 6)
    let q := mkTargetPoint x₀ y₀ z₀ 0 (Real.pi / 6)
    fovCosine downwardCameraFrame zc p q = 1 ∧ viewCosine zc p q = -1 ∧
      IsPointCoveredFromAbove downwardCameraFrame zc fov τ p q := by
  intro p q
  have hh : 0 < zc - z₀ := sub_pos.mpr hz
  have h2h_ne : 2 * (zc - z₀) ≠ 0 := by positivity
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hw0 : worldRelVec zc p q 0 = -(zc - z₀) * Real.sqrt 3 := by
    simp only [p, q, worldRelVec_zero, targetX_mkTargetPoint, droneX_mkDroneState]; ring
  have hw1 : worldRelVec zc p q 1 = 0 := by
    simp only [p, q, worldRelVec_one, targetY_mkTargetPoint, droneY_mkDroneState]; ring
  have hw2 : worldRelVec zc p q 2 = -(zc - z₀) := by
    simp only [q, worldRelVec_two, targetZ_mkTargetPoint]; ring
  have hw_norm : ‖worldRelVec zc p q‖ = 2 * (zc - z₀) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, hw0, hw1, hw2]
    have hsq : (-(zc - z₀) * Real.sqrt 3) ^ 2 + (0 : ℝ) ^ 2 + (-(zc - z₀)) ^ 2 =
        (2 * (zc - z₀)) ^ 2 := by linear_combination (zc - z₀) ^ 2 * hs3
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hw_ne : worldRelVec zc p q ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hw_norm; exact h2h_ne hw_norm.symm
  have hfov1 : fovCosine downwardCameraFrame zc p q = 1 := by
    have hd2 : (![(1 : ℝ), -1, -1] : Fin 3 → ℝ) 2 = -1 := rfl
    rw [fovCosine_def, inner_opticalAxis_bodyRelVec_eq, norm_bodyRelVec, hw_norm,
      PiLp.inner_apply, Fin.sum_univ_three]
    simp only [p, downwardCameraFrame_def, Matrix.mulVec_diagonal, RCLike.inner_apply,
      conj_trivial, opticalAxis_zero, opticalAxis_one, opticalAxis_two, gimbalHoriz_mkDroneState,
      gimbalVert_mkDroneState, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_six, Real.sin_pi_div_six,
      Matrix.cons_val_zero, Matrix.cons_val_one, hd2, hw0, hw1, hw2]
    have hnum : -(zc - z₀) * Real.sqrt 3 * (1 * (-1 * (Real.sqrt 3 / 2))) +
        0 * (-1 * (0 * (Real.sqrt 3 / 2))) + -(zc - z₀) * (-1 * (1 / 2)) = 2 * (zc - z₀) := by
      linear_combination ((zc - z₀) / 2) * hs3
    rw [hnum, div_self h2h_ne]
  have hview1 : viewCosine zc p q = -1 := by
    rw [viewCosine_def, hw_norm, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [q, RCLike.inner_apply, conj_trivial, viewDir_zero, viewDir_one, viewDir_two,
      viewHoriz_mkTargetPoint, viewVert_mkTargetPoint, Real.cos_zero, Real.sin_zero,
      Real.cos_pi_div_six, Real.sin_pi_div_six, hw0, hw1, hw2]
    have hnum : -(zc - z₀) * Real.sqrt 3 * (1 * (Real.sqrt 3 / 2)) + 0 * (0 * (Real.sqrt 3 / 2)) +
        -(zc - z₀) * (1 / 2) = -(2 * (zc - z₀)) := by
      linear_combination -((zc - z₀) / 2) * hs3
    rw [hnum, neg_div, div_self h2h_ne]
  exact ⟨hfov1, hview1, hw_ne, by rw [hfov1, Real.arccos_one]; exact hfov,
    by rw [hview1, neg_neg, Real.arccos_one]; exact hτ⟩

private lemma shallowGimbalWitness_spec :
    let p₀ := mkDroneState (-1 / 2 + (3 / 4) * Real.sqrt 3) 0 Real.pi (Real.pi / 6)
    let q₀ := mkTargetPoint (-1 / 2) 0 (1 / 4) 0 (Real.pi / 6)
    IsInDroneSpace {v | v 0 ∈ Icc (-1) 1 ∧ v 1 ∈ Icc (-1) 1} p₀ ∧ 0 < gimbalVert p₀ ∧
      IsInVirtualSpace {w | w 0 ∈ Icc (-1) 1 ∧ w 1 ∈ Icc (-1) 1 ∧ w 2 ∈ Icc 0 (1 / 2)} q₀ ∧
      IsPointCoveredFromAbove downwardCameraFrame 1 (Real.pi / 6) (Real.pi / 16) p₀ q₀ := by
  intro p₀ q₀
  have hpi := Real.pi_pos
  have hsqrt3_le : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsqrt3_nonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hp_eq : p₀ = mkDroneState (-1 / 2 + (1 - 1 / 4) * Real.sqrt 3) 0 Real.pi (Real.pi / 6) := by
    dsimp only [p₀]; ring_nf
  have hcov : IsPointCoveredFromAbove downwardCameraFrame 1 (Real.pi / 6) (Real.pi / 16) p₀ q₀ := by
    rw [hp_eq]
    exact (isPointCoveredFromAbove_gimbal_of_targetZ_lt (by norm_num : (1 / 4 : ℝ) < 1)
      (by positivity) (by positivity)).2.2
  refine ⟨?_, by dsimp only [p₀]; rw [gimbalVert_mkDroneState]; positivity, ?_, hcov⟩
  · dsimp only [p₀]
    simp only [isInDroneSpace_iff, dronePos2D_mkDroneState, gimbalHoriz_mkDroneState,
      gimbalVert_mkDroneState, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_Icc, mem_Ico]
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩,
      ⟨by positivity, by linarith⟩, ⟨by positivity, by linarith⟩⟩
  · have hq2 : (![-1 / 2, 0, (1 / 4 : ℝ)] : Fin 3 → ℝ) 2 = 1 / 4 := rfl
    dsimp only [q₀]
    simp only [isInVirtualSpace_iff, targetPos3D_mkTargetPoint, viewHoriz_mkTargetPoint,
      viewVert_mkTargetPoint, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, hq2,
      mem_Icc, mem_Ico, mem_Ioc]
    exact ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
      ⟨by linarith, hpi⟩, ⟨by positivity, by linarith⟩⟩

/-- **In-bounds gimbal achievability vs. global fixed-camera impossibility on Section 5's domain**:
there exist $q \in [-1, 1]^2 \times [0, 1/2] \times [-\pi, \pi) \times [\pi/6, \pi/2]$
(`viewVert q = π/6`) and $p \in [-1, 1]^2 \times [0, 2\pi) \times (0, \pi/2]$ covering `q` at
$z_c = 1$, $\mathrm{fov} = \pi/6$, $\tau = \pi/16$, while no `fixedDownwardState x y` covers `q`. -/
theorem exists_inDroneSpace_isPointCoveredFromAbove_shallow :
    ∃ (p : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)),
      IsInDroneSpace {v | v 0 ∈ Icc (-1) 1 ∧ v 1 ∈ Icc (-1) 1} p ∧ 0 < gimbalVert p ∧
      IsInVirtualSpace {w | w 0 ∈ Icc (-1) 1 ∧ w 1 ∈ Icc (-1) 1 ∧ w 2 ∈ Icc 0 (1 / 2)} q ∧
      viewVert q = Real.pi / 6 ∧
      IsPointCoveredFromAbove downwardCameraFrame 1 (Real.pi / 6) (Real.pi / 16) p q ∧
      ∀ x y : ℝ, ¬ IsPointCoveredFromAbove downwardCameraFrame 1 (Real.pi / 6) (Real.pi / 16)
        (fixedDownwardState x y) q := by
  obtain ⟨hp_in, hp_pos, hq_in, hcov⟩ := shallowGimbalWitness_spec
  exact ⟨_, _, hp_in, hp_pos, hq_in, rfl, hcov,
    fun x y ↦ not_isPointCoveredFromAbove_fixedDownwardState 1 x y rfl⟩

/-- Under any fixed-downward burst sequence, every cell `j₀` with `viewVert (q j₀) = π/6` remains
uncovered at all shoots `k`, forcing `1 ≤ uncoveredCountFromAboveUpTo`. -/
theorem one_le_uncoveredCountFromAboveUpTo_of_fixedDownward {ι κ : Type*} [Fintype κ]
    (zc : ℝ) {pFixed : ℕ → ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)}
    {j₀ : κ} (k : ℕ) (hFixed : ∀ s i, ∃ x y : ℝ, pFixed s i = fixedDownwardState x y)
    (hj₀ : viewVert (q j₀) = Real.pi / 6) :
    j₀ ∈ uncoveredCellsFromAboveUpTo downwardCameraFrame zc (Real.pi / 6) (Real.pi / 16)
      pFixed q k ∧
      1 ≤ uncoveredCountFromAboveUpTo downwardCameraFrame zc (Real.pi / 6) (Real.pi / 16)
        pFixed q k := by
  have hj_mem : j₀ ∈ uncoveredCellsFromAboveUpTo downwardCameraFrame zc (Real.pi / 6)
      (Real.pi / 16) pFixed q k := by
    rw [mem_uncoveredCellsFromAboveUpTo, mem_coveredCellsFromAboveUpTo]
    rintro ⟨s, _, i, hcov⟩; obtain ⟨x, y, hxy⟩ := hFixed s i
    exact not_isPointCoveredFromAbove_fixedDownwardState zc x y hj₀ (hxy ▸ hcov)
  exact ⟨hj_mem, Finset.one_le_card.mpr ⟨j₀, hj_mem⟩⟩

private lemma card_uncovered_lt_of_subset {κ : Type*} {CF CG UF UG : Finset κ}
    (hUF : ∀ j, j ∈ UF ↔ j ∉ CF) (hUG : ∀ j, j ∈ UG ↔ j ∉ CG)
    (hsub : CF ⊆ CG) {j₀ : κ} (hjF : j₀ ∈ UF) (hjG : j₀ ∈ CG) : UG.card < UF.card := by
  have husub : UG ⊆ UF := fun j hj ↦ (hUF j).mpr fun hcf ↦ (hUG j).mp hj (hsub hcf)
  exact Finset.card_lt_card (ssubset_of_subset_of_ne husub fun heq ↦ (hUG j₀).mp (heq ▸ hjF) hjG)

/-- **Burst-level strict uncovered-count separation (`IsPointCoveredFromAbove`)**: on any grid `q`
with `viewVert (q j₀) = π/6`, any sequence `pGimbal` covering at least the cells covered by a
fixed-downward sequence `pFixed` up to shoot `k` plus `q j₀` achieves strictly smaller
`uncoveredCountFromAboveUpTo` at shoot `k`. -/
theorem uncoveredCountFromAboveUpTo_lt_of_subset_of_fixedDownward {ι κ : Type*} [Fintype κ]
    {zc : ℝ} {pFixed pGimbal : ℕ → ι → EuclideanSpace ℝ (Fin 4)}
    {q : κ → EuclideanSpace ℝ (Fin 5)} {j₀ : κ} {k : ℕ}
    (hFixed : ∀ s i, ∃ x y : ℝ, pFixed s i = fixedDownwardState x y)
    (hj₀ : viewVert (q j₀) = Real.pi / 6)
    (hsub : coveredCellsFromAboveUpTo downwardCameraFrame zc (Real.pi / 6) (Real.pi / 16)
      pFixed q k ⊆ coveredCellsFromAboveUpTo downwardCameraFrame zc (Real.pi / 6) (Real.pi / 16)
      pGimbal q k)
    (hcov₀ : ∃ s ≤ k, ∃ i : ι,
      IsPointCoveredFromAbove downwardCameraFrame zc (Real.pi / 6) (Real.pi / 16)
        (pGimbal s i) (q j₀)) :
    uncoveredCountFromAboveUpTo downwardCameraFrame zc (Real.pi / 6) (Real.pi / 16) pGimbal q k <
      uncoveredCountFromAboveUpTo downwardCameraFrame zc (Real.pi / 6) (Real.pi / 16)
        pFixed q k :=
  card_uncovered_lt_of_subset (fun _ ↦ mem_uncoveredCellsFromAboveUpTo)
    (fun _ ↦ mem_uncoveredCellsFromAboveUpTo) hsub
    (one_le_uncoveredCountFromAboveUpTo_of_fixedDownward zc k hFixed hj₀).1
    (mem_coveredCellsFromAboveUpTo.mpr hcov₀)

/-- **Burst-level strict uncovered-count separation (`IsPointCoveredBy`)**: on any grid `q` with
`viewVert (q j₀) = π/6`, any sequence `pGimbal` covering at least the cells covered by a
fixed-downward sequence `pFixed` up to shoot `k` plus `q j₀` achieves strictly smaller
`uncoveredCountUpTo` at shoot `k`. -/
theorem uncoveredCountUpTo_lt_of_subset_of_fixedDownward {ι κ : Type*} [Fintype κ]
    {zc : ℝ} {pFixed pGimbal : ℕ → ι → EuclideanSpace ℝ (Fin 4)}
    {q : κ → EuclideanSpace ℝ (Fin 5)} {j₀ : κ} {k : ℕ}
    (hFixed : ∀ s i, ∃ x y : ℝ, pFixed s i = fixedDownwardState x y)
    (hj₀ : viewVert (q j₀) = Real.pi / 6)
    (hsub : coveredCellsUpTo downwardCameraFrame zc (Real.pi / 6) (Real.pi / 16) pFixed q k ⊆
      coveredCellsUpTo downwardCameraFrame zc (Real.pi / 6) (Real.pi / 16) pGimbal q k)
    (hcov₀ : ∃ s ≤ k, ∃ i : ι,
      IsPointCoveredBy downwardCameraFrame zc (Real.pi / 6) (Real.pi / 16)
        (pGimbal s i) (q j₀)) :
    uncoveredCountUpTo downwardCameraFrame zc (Real.pi / 6) (Real.pi / 16) pGimbal q k <
      uncoveredCountUpTo downwardCameraFrame zc (Real.pi / 6) (Real.pi / 16) pFixed q k := by
  have hj_uncov : j₀ ∈ uncoveredCellsUpTo downwardCameraFrame zc (Real.pi / 6) (Real.pi / 16)
      pFixed q k := by
    rw [mem_uncoveredCellsUpTo, mem_coveredCellsUpTo]
    rintro ⟨s, _, i, hcov⟩; obtain ⟨x, y, hxy⟩ := hFixed s i
    exact not_isPointCoveredBy_fixedDownwardState zc x y hj₀ (hxy ▸ hcov)
  exact card_uncovered_lt_of_subset (fun _ ↦ mem_uncoveredCellsUpTo)
    (fun _ ↦ mem_uncoveredCellsUpTo) hsub hj_uncov (mem_coveredCellsUpTo.mpr hcov₀)

/-- **Uniform every-shoot strict uncovered-count separation on shallow-elevation target grids**:
when every cell of `q` has `viewVert (q j) = π/6` and `q j₀ = [-1/2, 0, 1/4, 0, π/6]^\top`, there
exists an in-bounds gimbal sequence `pGimbal` whose `uncoveredCountFromAboveUpTo` at
$z_c = 1$ is strictly smaller than that of every fixed-downward sequence `pFixed` at all shoots
`k : ℕ`. -/
theorem exists_inDroneSpace_gimbalSeq_uncoveredCountFromAboveUpTo_lt_all_shoots
    {ι κ : Type*} [Nonempty ι] [Fintype κ] {q : κ → EuclideanSpace ℝ (Fin 5)} {j₀ : κ}
    (hq_shallow : ∀ j : κ, viewVert (q j) = Real.pi / 6)
    (hj₀ : q j₀ = mkTargetPoint (-1 / 2) 0 (1 / 4) 0 (Real.pi / 6)) :
    ∃ pGimbal : ℕ → ι → EuclideanSpace ℝ (Fin 4),
      (∀ s i, IsInDroneSpace {v | v 0 ∈ Icc (-1) 1 ∧ v 1 ∈ Icc (-1) 1} (pGimbal s i) ∧
        0 < gimbalVert (pGimbal s i)) ∧
      ∀ (pFixed : ℕ → ι → EuclideanSpace ℝ (Fin 4)),
        (∀ s i, ∃ x y : ℝ, pFixed s i = fixedDownwardState x y) → ∀ k : ℕ,
          uncoveredCountFromAboveUpTo downwardCameraFrame 1 (Real.pi / 6) (Real.pi / 16)
            pGimbal q k <
          uncoveredCountFromAboveUpTo downwardCameraFrame 1 (Real.pi / 6) (Real.pi / 16)
            pFixed q k := by
  let p₀ := mkDroneState (-1 / 2 + (3 / 4) * Real.sqrt 3) 0 Real.pi (Real.pi / 6)
  obtain ⟨hp₀_in, hp₀_pos, _, hcov⟩ := shallowGimbalWitness_spec
  refine ⟨fun (_ : ℕ) (_ : ι) ↦ p₀, fun _ _ ↦ ⟨hp₀_in, hp₀_pos⟩, fun pFixed hFixed k ↦ ?_⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hsub : coveredCellsFromAboveUpTo downwardCameraFrame 1 (Real.pi / 6) (Real.pi / 16)
      pFixed q k ⊆ coveredCellsFromAboveUpTo downwardCameraFrame 1 (Real.pi / 6) (Real.pi / 16)
      (fun (_ : ℕ) (_ : ι) ↦ p₀) q k := fun j hj ↦
    False.elim (mem_uncoveredCellsFromAboveUpTo.mp
      (one_le_uncoveredCountFromAboveUpTo_of_fixedDownward 1 k hFixed (hq_shallow j)).1 hj)
  exact uncoveredCountFromAboveUpTo_lt_of_subset_of_fixedDownward hFixed (hq_shallow j₀) hsub
    ⟨0, Nat.zero_le k, i₀, hj₀.symm ▸ hcov⟩

/-- **Post-stopping strict uncovered-count separation on arbitrary 5D target grids**: for any grid
`q` containing `q j₀ = [-1/2, 0, 1/4, 0, π/6]^\top` and any in-bounds fixed-downward sequence
`pFixed` stationary from shoot `K` onward (`∀ s ≥ K, pFixed s = pFixed K`), there exists an
in-bounds gimbal sequence `pGimbal` matching `pFixed` through shoot `K` and achieving strictly
smaller `uncoveredCountFromAboveUpTo` at every shoot `k ≥ K + 1`. -/
theorem exists_inDroneSpace_gimbalSeq_uncoveredCountFromAboveUpTo_lt_of_stopped
    {ι κ : Type*} [Nonempty ι] [Fintype κ]
    {pFixed : ℕ → ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)}
    {K : ℕ} {j₀ : κ}
    (hFixed : ∀ s i, ∃ x y : ℝ,
      x ∈ Icc (-1) 1 ∧ y ∈ Icc (-1) 1 ∧ pFixed s i = fixedDownwardState x y)
    (hStop : ∀ s, K ≤ s → pFixed s = pFixed K)
    (hj₀ : q j₀ = mkTargetPoint (-1 / 2) 0 (1 / 4) 0 (Real.pi / 6)) :
    ∃ pGimbal : ℕ → ι → EuclideanSpace ℝ (Fin 4),
      (∀ s i, IsInDroneSpace {v | v 0 ∈ Icc (-1) 1 ∧ v 1 ∈ Icc (-1) 1} (pGimbal s i) ∧
        0 < gimbalVert (pGimbal s i)) ∧
      (∀ k ≤ K, uncoveredCountFromAboveUpTo downwardCameraFrame 1 (Real.pi / 6) (Real.pi / 16)
        pGimbal q k =
        uncoveredCountFromAboveUpTo downwardCameraFrame 1 (Real.pi / 6) (Real.pi / 16)
          pFixed q k) ∧
      ∀ k, K + 1 ≤ k →
        uncoveredCountFromAboveUpTo downwardCameraFrame 1 (Real.pi / 6) (Real.pi / 16)
          pGimbal q k <
        uncoveredCountFromAboveUpTo downwardCameraFrame 1 (Real.pi / 6) (Real.pi / 16)
          pFixed q k := by
  let p₀ := mkDroneState (-1 / 2 + (3 / 4) * Real.sqrt 3) 0 Real.pi (Real.pi / 6)
  obtain ⟨hp₀_in, hp₀_pos, _, hcov⟩ := shallowGimbalWitness_spec
  have hp₀_cov : IsPointCoveredFromAbove downwardCameraFrame 1 (Real.pi / 6) (Real.pi / 16)
      p₀ (q j₀) := hj₀.symm ▸ hcov
  let pGimbal : ℕ → ι → EuclideanSpace ℝ (Fin 4) := fun s i ↦ if s ≤ K then pFixed s i else p₀
  refine ⟨pGimbal, ?_, ?_, ?_⟩
  · intro s i; dsimp only [pGimbal]; split_ifs with hs
    · obtain ⟨x, y, hx, hy, hxy⟩ := hFixed s i
      exact hxy ▸ isInDroneSpace_fixedDownwardState ⟨hx, hy⟩
    · exact ⟨hp₀_in, hp₀_pos⟩
  · intro k hk
    have hcov_eq : coveredCellsFromAboveUpTo downwardCameraFrame 1 (Real.pi / 6) (Real.pi / 16)
        pGimbal q k = coveredCellsFromAboveUpTo downwardCameraFrame 1 (Real.pi / 6) (Real.pi / 16)
        pFixed q k := by
      ext j; simp only [mem_coveredCellsFromAboveUpTo]
      refine ⟨fun ⟨s, hs, i, hc⟩ ↦ ⟨s, hs, i, ?_⟩, fun ⟨s, hs, i, hc⟩ ↦ ⟨s, hs, i, ?_⟩⟩ <;>
        (have hsK : s ≤ K := hs.trans hk; simpa only [pGimbal, hsK, ↓reduceIte] using hc)
    have huncov_eq : uncoveredCellsFromAboveUpTo downwardCameraFrame 1 (Real.pi / 6) (Real.pi / 16)
        pGimbal q k = uncoveredCellsFromAboveUpTo downwardCameraFrame 1 (Real.pi / 6)
        (Real.pi / 16) pFixed q k := by ext j; simp only [mem_uncoveredCellsFromAboveUpTo, hcov_eq]
    simp only [uncoveredCountFromAboveUpTo_def, huncov_eq]
  · intro k hk
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hFixed' : ∀ s i, ∃ x y : ℝ, pFixed s i = fixedDownwardState x y := fun s i ↦ by
      obtain ⟨x, y, _, _, hxy⟩ := hFixed s i; exact ⟨x, y, hxy⟩
    have hθv₀ : viewVert (q j₀) = Real.pi / 6 := by rw [hj₀, viewVert_mkTargetPoint]
    have hsub : coveredCellsFromAboveUpTo downwardCameraFrame 1 (Real.pi / 6) (Real.pi / 16)
        pFixed q k ⊆ coveredCellsFromAboveUpTo downwardCameraFrame 1 (Real.pi / 6) (Real.pi / 16)
        pGimbal q k := by
      intro j hj
      obtain ⟨s, hs, i, hc⟩ := mem_coveredCellsFromAboveUpTo.mp hj
      by_cases hsK : s ≤ K
      · exact mem_coveredCellsFromAboveUpTo.mpr
          ⟨s, hs, i, by simpa only [pGimbal, hsK, ↓reduceIte] using hc⟩
      · have hcK : IsPointCoveredFromAbove downwardCameraFrame 1 (Real.pi / 6) (Real.pi / 16)
            (pFixed K i) (q j) := by rwa [← hStop s (Nat.le_of_not_ge hsK)]
        have hKK : K ≤ K := le_rfl
        exact mem_coveredCellsFromAboveUpTo.mpr ⟨K, Nat.le_trans (Nat.le_succ K) hk, i,
          by simpa only [pGimbal, hKK, ↓reduceIte] using hcK⟩
    have hnot : ¬ K + 1 ≤ K := Nat.not_succ_le_self K
    exact uncoveredCountFromAboveUpTo_lt_of_subset_of_fixedDownward hFixed' hθv₀ hsub
      ⟨K + 1, hk, i₀, by simpa only [pGimbal, hnot, ↓reduceIte] using hp₀_cov⟩

end Papers.arxiv_2404_13915
