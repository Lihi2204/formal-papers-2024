module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, Lutz Kämmerer,
   Kateryna Pozharska, Martin Schäfer, Tino Ullrich, "Exact discretization, tight
   frames and recovery via D-optimal designs", arXiv:2412.02489 (v1),
   https://arxiv.org/abs/2412.02489, DOI: https://doi.org/10.5802/smai-jcm.136.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import Papers.arxiv_2412_02489.RescaledDesigns

import Mathlib.Analysis.Matrix.Hermitian

/-!
# Discrete Orthogonality, Parseval Frames, and Conic Reduction (Section 3.0)

This module builds on `Papers.arxiv_2412_02489.RescaledDesigns` to formalize the constructive
algorithms and remarks of Section 3.0 of Bartel, Kämmerer,
Pozharska, Schäfer, and Ullrich (`arXiv:2412.02489v1`), and re-exports the Proposition 3.1 API:

1. **Constructive algorithms (Algorithms 1 & 2)**:
   `Papers.arxiv_2412_02489.dOptimalParsevalDesign`,
   `Papers.arxiv_2412_02489.dOptimalParsevalDesign_spec`,
   `Papers.arxiv_2412_02489.dOptimalRescaledDesign`,
   `Papers.arxiv_2412_02489.dOptimalRescaledDesign_spec`,
   `Papers.arxiv_2412_02489.frobeniusParsevalDesign`, and
   `Papers.arxiv_2412_02489.frobeniusParsevalDesign_spec`.
2. **Finite discrete specialization (Remark 3.2)**:
   `Papers.arxiv_2412_02489.discr_orth_finite_four_tfae` and
   `Papers.arxiv_2412_02489.discr_orth_finite_tfae`.
3. **Continuous and discrete Parseval frames (Remark 3.3)**:
   `Papers.arxiv_2412_02489.continuous_parseval_iff_measure_orthonormal`,
   `Papers.arxiv_2412_02489.discrete_parseval_iff_discreteGramian_eq_one`,
   `Papers.arxiv_2412_02489.isParseval_sqrt_smul_iff_discreteGramian_eq_one`, and
   `Papers.arxiv_2412_02489.exists_discrete_parseval_frame_of_continuous_parseval` producing
   `FiniteFrame.IsParseval ℂ` vectors.
4. **Conic hull equivalence and $N$-point reduction when $\mathbf{1}_\Omega \in V_n$
   (Remark 3.4)**:
   `Papers.arxiv_2412_02489.exists_sum_smul_eq_one_norm_sq_eq_one_of_one_mem`,
   `Papers.arxiv_2412_02489.one_mem_convexHull_gramianRange_iff_mem_pointedCone_hull`,
   `Papers.arxiv_2412_02489.exists_discrete_orthonormal_card_eq_finrank_of_sum_smul_eq_one`,
   `Papers.arxiv_2412_02489.exists_discrete_orthonormal_card_eq_finrank_of_one_mem`, and the
   sharpness counterexample
   `Papers.arxiv_2412_02489.exists_mem_pointedCone_hull_notMem_convexHull_without_unit_norm`.

## Main declarations

* `Papers.arxiv_2412_02489.dOptimalParsevalDesign`,
  `Papers.arxiv_2412_02489.dOptimalParsevalDesign_spec`,
  `Papers.arxiv_2412_02489.dOptimalRescaledDesign`,
  `Papers.arxiv_2412_02489.dOptimalRescaledDesign_spec`,
  `Papers.arxiv_2412_02489.frobeniusParsevalDesign`,
  `Papers.arxiv_2412_02489.frobeniusParsevalDesign_spec`.
* `Papers.arxiv_2412_02489.discr_orth_finite_four_tfae`,
  `Papers.arxiv_2412_02489.discr_orth_finite_tfae`.
* `Papers.arxiv_2412_02489.continuous_parseval_iff_measure_orthonormal`,
  `Papers.arxiv_2412_02489.discrete_parseval_iff_discreteGramian_eq_one`,
  `Papers.arxiv_2412_02489.isParseval_sqrt_smul_iff_discreteGramian_eq_one`,
  `Papers.arxiv_2412_02489.exists_discrete_parseval_frame_of_continuous_parseval`.
* `Papers.arxiv_2412_02489.exists_sum_smul_eq_one_norm_sq_eq_one_of_one_mem`,
  `Papers.arxiv_2412_02489.one_mem_convexHull_gramianRange_iff_mem_pointedCone_hull`,
  `Papers.arxiv_2412_02489.exists_discrete_orthonormal_card_eq_finrank_of_sum_smul_eq_one`,
  `Papers.arxiv_2412_02489.exists_discrete_orthonormal_card_eq_finrank_of_one_mem`,
  `Papers.arxiv_2412_02489.exists_mem_pointedCone_hull_notMem_convexHull_without_unit_norm`.

## Source correspondence

* Section 3.0 (`\label{Sect:discrete_orth}`, `arXiv:2412.02489v1`, lines 636--748; see
  `RescaledDesigns.lean` for lines 472--635):
  * Algorithm 1: `Papers.arxiv_2412_02489.dOptimalParsevalDesign`,
    `Papers.arxiv_2412_02489.dOptimalParsevalDesign_spec`,
    `Papers.arxiv_2412_02489.dOptimalRescaledDesign`,
    `Papers.arxiv_2412_02489.dOptimalRescaledDesign_spec`.
  * Algorithm 2: `Papers.arxiv_2412_02489.frobeniusParsevalDesign`,
    `Papers.arxiv_2412_02489.frobeniusParsevalDesign_spec`.
  * Remark 3.2: `Papers.arxiv_2412_02489.discr_orth_finite_four_tfae`,
    `Papers.arxiv_2412_02489.discr_orth_finite_tfae`.
  * Remark 3.3:
    `Papers.arxiv_2412_02489.continuous_parseval_iff_measure_orthonormal`,
    `Papers.arxiv_2412_02489.discrete_parseval_iff_discreteGramian_eq_one`,
    `Papers.arxiv_2412_02489.isParseval_sqrt_smul_iff_discreteGramian_eq_one`,
    `Papers.arxiv_2412_02489.exists_discrete_parseval_frame_of_continuous_parseval`.
  * Remark 3.4 and rescaling note (line 536):
    `Papers.arxiv_2412_02489.exists_sum_smul_eq_one_norm_sq_eq_one_of_one_mem`,
    `Papers.arxiv_2412_02489.one_mem_convexHull_gramianRange_iff_mem_pointedCone_hull`,
    `Papers.arxiv_2412_02489.exists_discrete_orthonormal_card_eq_finrank_of_sum_smul_eq_one`,
    `Papers.arxiv_2412_02489.exists_discrete_orthonormal_card_eq_finrank_of_one_mem`,
    `Papers.arxiv_2412_02489.exists_mem_pointedCone_hull_notMem_convexHull_without_unit_norm`.

## Formalization Notes

See `Papers/arxiv_2412_02489/RescaledDesigns.lean` for the Case 2 ($\mathbf{1}_\Omega \notin V_n$)
discrepancy in Step 2 of Proposition 3.1.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2412_02489

section QuadraticFormHelpers

private lemma euclidean_eq_one_of_quad_eq {n : ℕ} {G : Matrix (Fin n) (Fin n) ℂ}
    (hG_herm : G.IsHermitian)
    (hquad : ∀ a : EuclideanSpace ℂ (Fin n),
      (star a.ofLp ⬝ᵥ (G *ᵥ a.ofLp)).re = ‖a‖ ^ 2) : G = 1 := by
  have hquad_zero : ∀ a : EuclideanSpace ℂ (Fin n),
      @inner ℂ (EuclideanSpace ℂ (Fin n)) _ (Matrix.toEuclideanLin (G - 1) a) a = 0 := by
    intro a
    have hself : star a.ofLp ⬝ᵥ (G *ᵥ a.ofLp) = (‖a‖ ^ 2 : ℂ) := by
      have him := hG_herm.im_star_dotProduct_mulVec_self a.ofLp
      apply Complex.ext
      · rw [← Complex.ofReal_pow, Complex.ofReal_re]
        exact hquad a
      · rw [← Complex.ofReal_pow, Complex.ofReal_im]
        exact him
    have hnorm : star a.ofLp ⬝ᵥ a.ofLp = (‖a‖ ^ 2 : ℂ) := by
      have hinner := (EuclideanSpace.inner_eq_star_dotProduct a a).symm.trans
        (inner_self_eq_norm_sq_to_K a)
      simpa [dotProduct, mul_comm] using hinner
    have hsub : star a.ofLp ⬝ᵥ ((G - 1) *ᵥ a.ofLp) = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hself, hnorm, sub_self]
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    have hstar : star (star a.ofLp ⬝ᵥ ((G - 1) *ᵥ a.ofLp)) = 0 := by rw [hsub, star_zero]
    rw [star_dotProduct, star_star, dotProduct_comm] at hstar
    exact hstar
  have hlin0 : Matrix.toEuclideanLin (G - 1) = 0 :=
    (inner_map_self_eq_zero (Matrix.toEuclideanLin (G - 1))).mp hquad_zero
  exact sub_eq_zero.mp (Matrix.toEuclideanLin.injective (by simpa using hlin0))

private lemma sum_weight_norm_inner_sq_eq_of_discreteGramian_eq_one {Ω : Type*} {n M : ℕ}
    {φ : Fin n → Ω → ℂ} {x : Fin M → Ω} {w : Fin M → ℝ}
    (hgram : discreteGramian φ w x = 1) (a : EuclideanSpace ℂ (Fin n)) :
    ∑ i : Fin M, w i *
      ‖@inner ℂ (EuclideanSpace ℂ (Fin n)) _ a (WithLp.toLp 2 fun k ↦ φ k (x i))‖ ^ 2 =
      ‖a‖ ^ 2 := by
  have hquad : star a.ofLp ⬝ᵥ (discreteGramian φ w x *ᵥ a.ofLp) =
      ∑ i : Fin M, (w i : ℂ) *
        (‖@inner ℂ (EuclideanSpace ℂ (Fin n)) _ a
          (WithLp.toLp 2 fun k ↦ φ k (x i))‖ ^ 2 : ℂ) := by
    rw [star_dotProduct_discreteGramian_mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp]
    simp [dotProduct, mul_comm]
  rw [hgram, Matrix.one_mulVec] at hquad
  have hnorm : star a.ofLp ⬝ᵥ a.ofLp = (‖a‖ ^ 2 : ℂ) := by
    have hinner := (EuclideanSpace.inner_eq_star_dotProduct a a).symm.trans
      (inner_self_eq_norm_sq_to_K a)
    simpa [dotProduct, mul_comm] using hinner
  rw [hnorm] at hquad
  have hre := congrArg Complex.re hquad
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, ← Complex.ofReal_pow] at hre
  simpa only [Complex.ofReal_re] using hre.symm

end QuadraticFormHelpers

/-! ### Constructive algorithms (Algorithms 1 & 2) and Remarks 3.2--3.4 -/

section AlgorithmsAndRemarks

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω]

/-- **Algorithm 1 (`\label{algo0}`, Section 3)**: given a Borel probability measure `μ` on a
compact space `Ω` and a `μ`-orthonormal continuous system `φ : Fin n → C(Ω, ℂ)`, produces `N + 1`
nodes `x : Fin (N + 1) → Ω` and nonnegative weights `w : Fin (N + 1) → ℝ` summing to `1` via the
D-optimal design and Carathéodory subsampling construction. -/
noncomputable def dOptimalParsevalDesign {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (φ : Fin n → C(Ω, ℂ))
    (horth : ∀ k l, ∫ y, φ k y * star (φ l y) ∂μ = if k = l then 1 else 0) :
    (Fin (Module.finrank ℂ (Submodule.span ℂ
      (Set.range fun p : Fin n × Fin n ↦ fun y : Ω ↦ φ p.1 y * star (φ p.2 y))) + 1) → Ω) ×
    (Fin (Module.finrank ℂ (Submodule.span ℂ
      (Set.range fun p : Fin n × Fin n ↦ fun y : Ω ↦ φ p.1 y * star (φ p.2 y))) + 1) → ℝ) :=
  let h := exists_discrete_orthonormal_of_measure μ φ horth
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

/-- Correctness specification for `Papers.arxiv_2412_02489.dOptimalParsevalDesign` (Algorithm 1):
the weights are nonnegative and sum to `1`, the discrete Gramian equals `1`, and the discrete
Parseval identity holds on `EuclideanSpace ℂ (Fin n)`. -/
theorem dOptimalParsevalDesign_spec {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (φ : Fin n → C(Ω, ℂ))
    (horth : ∀ k l, ∫ y, φ k y * star (φ l y) ∂μ = if k = l then 1 else 0) :
    let d := dOptimalParsevalDesign μ φ horth
    (∀ i, 0 ≤ d.2 i) ∧ ∑ i, d.2 i = 1 ∧
      discreteGramian (fun k y ↦ φ k y) d.2 d.1 = 1 ∧
      ∀ a : EuclideanSpace ℂ (Fin n),
        ∑ i, d.2 i * ‖@inner ℂ (EuclideanSpace ℂ (Fin n)) _ a
          (WithLp.toLp 2 fun k ↦ φ k (d.1 i))‖ ^ 2 = ‖a‖ ^ 2 := by
  have hspec := Classical.choose_spec (Classical.choose_spec
    (exists_discrete_orthonormal_of_measure μ φ horth))
  exact ⟨hspec.1, hspec.2.1, hspec.2.2,
    fun a ↦ sum_weight_norm_inner_sq_eq_of_discreteGramian_eq_one hspec.2.2 a⟩

/-- **D-optimal rescaled Gramian witness (`\label{algo0}`, Steps 5--8)**: when `extBasis φ` is
`L_2(μ)`-orthonormal (`0 < n`, `φ` linearly independent), produces nodes `z`, weights `α` summing
to `1`, and rescaled weights `w i = α i / christoffelEta φ (z i)` such that the rescaled Gramian
has maximal determinant `1` and `discreteGramian (fun k y ↦ φ k y) w z = 1`. -/
noncomputable def dOptimalRescaledDesign {n : ℕ} (hn : 0 < n) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (φ : Fin n → C(Ω, ℂ)) (hφ : LinearIndependent ℂ φ)
    (horth : ∀ k l : Fin (extDim φ),
      ∫ y, extBasis φ k y * star (extBasis φ l y) ∂μ = if k = l then 1 else 0) :
    let Ntilde := Module.finrank ℂ (Submodule.span ℂ
      (Set.range fun p : Fin (extDim φ) × Fin (extDim φ) ↦
        fun y : Ω ↦ rescaledBasis φ p.1 y * star (rescaledBasis φ p.2 y)))
    (Fin (Ntilde + 1) → Ω) × (Fin (Ntilde + 1) → ℝ) × (Fin (Ntilde + 1) → ℝ) :=
  let h := exists_convex_caratheodory_mem_convexHull_gramianRange
    (fun k y ↦ rescaledBasis φ k y)
    (show (1 : Matrix (Fin (extDim φ)) (Fin (extDim φ)) ℂ) ∈
        convexHull ℝ (gramianRange fun k y ↦ rescaledBasis φ k y) by
      obtain ⟨A, hA_mem, -, hdet⟩ := rescaledGramian_max_det_one_of_extBasis_orthonormal hn φ hφ μ
        horth
      rwa [eq_one_of_det_eq_one_mem_convexHull_rescaledGramian φ hA_mem hdet] at hA_mem)
  let z := Classical.choose h
  let α := Classical.choose (Classical.choose_spec h)
  (z, α, fun i ↦ α i / christoffelEta φ (z i))

/-- Correctness specification for `Papers.arxiv_2412_02489.dOptimalRescaledDesign` (Algorithm 1
inner D-optimal maximization and measure-change reweighting). -/
theorem dOptimalRescaledDesign_spec {n : ℕ} (hn : 0 < n) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (φ : Fin n → C(Ω, ℂ)) (hφ : LinearIndependent ℂ φ)
    (horth : ∀ k l : Fin (extDim φ),
      ∫ y, extBasis φ k y * star (extBasis φ l y) ∂μ = if k = l then 1 else 0) :
    let d := dOptimalRescaledDesign hn μ φ hφ horth
    let Mres := convexHull ℝ (gramianRange fun k y ↦ rescaledBasis φ k y)
    (∀ i, 0 ≤ d.2.1 i) ∧ ∑ i, d.2.1 i = 1 ∧
      discreteGramian (fun k y ↦ rescaledBasis φ k y) d.2.1 d.1 ∈ Mres ∧
      IsMaxOn (fun M : Matrix (Fin (extDim φ)) (Fin (extDim φ)) ℂ ↦ M.det.re) Mres
        (discreteGramian (fun k y ↦ rescaledBasis φ k y) d.2.1 d.1) ∧
      (discreteGramian (fun k y ↦ rescaledBasis φ k y) d.2.1 d.1).det = 1 ∧
      (∀ i, 0 ≤ d.2.2 i) ∧ ∑ i, d.2.2 i = 1 ∧
      discreteGramian (fun k y ↦ φ k y) d.2.2 d.1 = 1 := by
  have h1_mem : (1 : Matrix (Fin (extDim φ)) (Fin (extDim φ)) ℂ) ∈
      convexHull ℝ (gramianRange fun k y ↦ rescaledBasis φ k y) := by
    obtain ⟨A, hA_mem, -, hdet⟩ := rescaledGramian_max_det_one_of_extBasis_orthonormal hn φ hφ μ
      horth
    rwa [eq_one_of_det_eq_one_mem_convexHull_rescaledGramian φ hA_mem hdet] at hA_mem
  let h := exists_convex_caratheodory_mem_convexHull_gramianRange
    (fun k y ↦ rescaledBasis φ k y) h1_mem
  have hspec := Classical.choose_spec (Classical.choose_spec h)
  have hd_eq : discreteGramian (fun k y ↦ rescaledBasis φ k y)
      (dOptimalRescaledDesign hn μ φ hφ horth).2.1
      (dOptimalRescaledDesign hn μ φ hφ horth).1 = 1 :=
    hspec.2.2.symm
  have hw_nonneg : ∀ i, 0 ≤ (dOptimalRescaledDesign hn μ φ hφ horth).2.2 i := fun i ↦
    div_nonneg (hspec.1 i) (christoffelEta_pos φ _).le
  have hgram_ext : discreteGramian (fun k y ↦ extBasis φ k y)
      (dOptimalRescaledDesign hn μ φ hφ horth).2.2
      (dOptimalRescaledDesign hn μ φ hφ horth).1 = 1 := by
    change discreteGramian (fun k y ↦ extBasis φ k y)
      (fun i ↦ (dOptimalRescaledDesign hn μ φ hφ horth).2.1 i /
        christoffelEta φ ((dOptimalRescaledDesign hn μ φ hφ horth).1 i))
      (dOptimalRescaledDesign hn μ φ hφ horth).1 = 1
    rw [discreteGramian_div_eta_eq (fun k y ↦ extBasis φ k y) (christoffelEta φ)
      (christoffelEta_pos φ)]
    exact hd_eq
  have hgram_φ : discreteGramian (fun k y ↦ φ k y)
      (dOptimalRescaledDesign hn μ φ hφ horth).2.2
      (dOptimalRescaledDesign hn μ φ hφ horth).1 = 1 := by
    ext k l
    rw [discreteGramian_apply]
    have hentry := congrArg (fun M : Matrix (Fin (extDim φ)) (Fin (extDim φ)) ℂ ↦
      M (Fin.castLE (le_extDim φ) k) (Fin.castLE (le_extDim φ) l)) hgram_ext
    rw [discreteGramian_apply] at hentry
    simp only [extBasis_castLE, Matrix.one_apply] at hentry ⊢
    refine hentry.trans ?_
    by_cases hkl : k = l
    · subst hkl; simp
    · have hne : Fin.castLE (le_extDim φ) k ≠ Fin.castLE (le_extDim φ) l := by
        simpa [Fin.ext_iff] using hkl
      simp [hkl, hne]
  obtain ⟨γ, hγ_span, hγ_norm⟩ := exists_gamma_norm_sq_eq_one_of_extBasis_orthonormal μ φ horth
  have hw_sum : ∑ i, (dOptimalRescaledDesign hn μ φ hφ horth).2.2 i = 1 :=
    sum_weights_eq_one_of_discreteGramian_eq_one hγ_norm
      (fun i ↦ by
        have hx := congrFun (congrArg DFunLike.coe hγ_span)
          ((dOptimalRescaledDesign hn μ φ hφ horth).1 i)
        simpa only [ContinuousMap.one_apply, ContinuousMap.coe_sum, Finset.sum_apply,
          ContinuousMap.smul_apply, smul_eq_mul] using hx.symm)
      hgram_ext
  refine ⟨hspec.1, hspec.2.1, ?_, ?_, ?_, hw_nonneg, hw_sum, hgram_φ⟩
  · rw [hd_eq]; exact h1_mem
  · intro M hM
    change M.det.re ≤ (discreteGramian (fun k y ↦ rescaledBasis φ k y)
      (dOptimalRescaledDesign hn μ φ hφ horth).2.1
      (dOptimalRescaledDesign hn μ φ hφ horth).1).det.re
    rw [hd_eq, det_one, Complex.one_re]
    exact (det_re_le_one_of_mem_convexHull_rescaledGramian φ hM).2.1
  · rw [hd_eq, det_one]

/-- **Algorithm 2 (`\label{algo1}`, Section 3)**: given a Borel probability measure `μ` on a
compact space `Ω` and a `μ`-orthonormal continuous system `φ : Fin n → C(Ω, ℂ)`, produces `N + 1`
nodes `x : Fin (N + 1) → Ω` and nonnegative weights `w : Fin (N + 1) → ℝ` summing to `1` as a
global minimizer of the squared Frobenius residual `‖discreteGramian φ w x - 1‖ ^ 2`. -/
noncomputable def frobeniusParsevalDesign {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (φ : Fin n → C(Ω, ℂ))
    (horth : ∀ k l, ∫ y, φ k y * star (φ l y) ∂μ = if k = l then 1 else 0) :
    (Fin (Module.finrank ℂ (Submodule.span ℂ
      (Set.range fun p : Fin n × Fin n ↦ fun y : Ω ↦ φ p.1 y * star (φ p.2 y))) + 1) → Ω) ×
    (Fin (Module.finrank ℂ (Submodule.span ℂ
      (Set.range fun p : Fin n × Fin n ↦ fun y : Ω ↦ φ p.1 y * star (φ p.2 y))) + 1) → ℝ) :=
  let h := ((discr_orth_four_tfae φ).out 4 3).mp
    (⟨μ, ‹IsProbabilityMeasure μ›, horth⟩ :
      ∃ (μ : Measure Ω), IsProbabilityMeasure μ ∧
        ∀ k l : Fin n, ∫ y, φ k y * star (φ l y) ∂μ = if k = l then 1 else 0)
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

/-- Correctness specification for `Papers.arxiv_2412_02489.frobeniusParsevalDesign` (Algorithm 2):
the output achieves Frobenius residual `0` (`‖discreteGramian φ w x - 1‖ ^ 2 = 0`), minimizes the
Frobenius residual over all `(N + 1)`-point probability designs, satisfies `discreteGramian = 1`,
and induces a discrete Parseval frame identity. -/
theorem frobeniusParsevalDesign_spec {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (φ : Fin n → C(Ω, ℂ))
    (horth : ∀ k l, ∫ y, φ k y * star (φ l y) ∂μ = if k = l then 1 else 0) :
    let d := frobeniusParsevalDesign μ φ horth
    let N := Module.finrank ℂ (Submodule.span ℂ
      (Set.range fun p : Fin n × Fin n ↦ fun y : Ω ↦ φ p.1 y * star (φ p.2 y)))
    let S : Set ((Fin (N + 1) → Ω) × (Fin (N + 1) → ℝ)) := {p | (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i = 1}
    (d.1, d.2) ∈ S ∧
      IsMinOn (fun p : (Fin (N + 1) → Ω) × (Fin (N + 1) → ℝ) ↦
        ‖discreteGramian (fun k y ↦ φ k y) p.2 p.1 - 1‖) S (d.1, d.2) ∧
      ‖discreteGramian (fun k y ↦ φ k y) d.2 d.1 - 1‖ ^ 2 = 0 ∧
      discreteGramian (fun k y ↦ φ k y) d.2 d.1 = 1 ∧
      ∀ a : EuclideanSpace ℂ (Fin n),
        ∑ i, d.2 i * ‖@inner ℂ (EuclideanSpace ℂ (Fin n)) _ a
          (WithLp.toLp 2 fun k ↦ φ k (d.1 i))‖ ^ 2 = ‖a‖ ^ 2 := by
  let h := ((discr_orth_four_tfae φ).out 4 3).mp
    (⟨μ, ‹IsProbabilityMeasure μ›, horth⟩ :
      ∃ (μ : Measure Ω), IsProbabilityMeasure μ ∧
        ∀ k l : Fin n, ∫ y, φ k y * star (φ l y) ∂μ = if k = l then 1 else 0)
  have hspec := Classical.choose_spec (Classical.choose_spec h)
  have hgram : discreteGramian (fun k y ↦ φ k y) (frobeniusParsevalDesign μ φ horth).2
      (frobeniusParsevalDesign μ φ horth).1 = 1 :=
    sub_eq_zero.mp (norm_eq_zero.mp hspec.2.2)
  refine ⟨hspec.1, hspec.2.1, ?_, hgram,
    fun a ↦ sum_weight_norm_inner_sq_eq_of_discreteGramian_eq_one hgram a⟩
  change ‖discreteGramian (fun k y ↦ φ k y) (Classical.choose (Classical.choose_spec h))
    (Classical.choose h) - 1‖ ^ 2 = 0
  rw [hspec.2.2, zero_pow two_ne_zero]

end AlgorithmsAndRemarks

section FiniteDomain

/-- **Remark 3.2**: on a finite discrete space `[Finite Ω]` with discrete
topology and discrete measurable space, `discr_orth_four_tfae` applies directly to any family
`φ : Fin n → Ω → ℂ`. -/
theorem discr_orth_finite_four_tfae {Ω : Type*} [Finite Ω] [TopologicalSpace Ω]
    [DiscreteTopology Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {n : ℕ}
    (φ : Fin n → Ω → ℂ) :
    let N := Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun p : Fin n × Fin n ↦ fun y : Ω ↦ φ p.1 y * star (φ p.2 y)))
    let S : Set ((Fin (N + 1) → Ω) × (Fin (N + 1) → ℝ)) := {p | (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i = 1}
    List.TFAE
      [ (1 : Matrix (Fin n) (Fin n) ℂ) ∈ convexHull ℝ (gramianRange φ)
      , ∃ (x : Fin (N + 1) → Ω) (w : Fin (N + 1) → ℝ),
          (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ discreteGramian φ w x = 1
      , ∃ x₀ w₀, (x₀, w₀) ∈ S ∧
          IsMinOn (fun p : (Fin (N + 1) → Ω) × (Fin (N + 1) → ℝ) ↦
            ‖discreteGramian φ p.2 p.1 - 1‖) S (x₀, w₀) ∧
          ‖discreteGramian φ w₀ x₀ - 1‖ = 0
      , ∃ (μ : Measure Ω), IsProbabilityMeasure μ ∧
          ∀ k l : Fin n, ∫ y, φ k y * star (φ l y) ∂μ = if k = l then 1 else 0 ] := by
  have hcomp : CompactSpace Ω := Finite.compactSpace
  exact discr_orth_four_tfae (fun k ↦ ⟨φ k, continuous_of_discreteTopology⟩)

/-- **Remark 3.2, Case 1 / sharp general specialization** to a finite
discrete domain `[Finite Ω]`. -/
theorem discr_orth_finite_tfae {Ω : Type*} [Finite Ω] [TopologicalSpace Ω]
    [DiscreteTopology Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (φ : Fin n → Ω → ℂ) (hφ : LinearIndependent ℂ φ) :
    let φC : Fin n → C(Ω, ℂ) := fun k ↦ ⟨φ k, continuous_of_discreteTopology⟩
    let Mres := convexHull ℝ (gramianRange fun k y ↦ rescaledBasis φC k y)
    List.TFAE
      [ ∃ (μ : Measure Ω), IsProbabilityMeasure μ ∧
          ∀ k l : Fin (extDim φC), ∫ y, extBasis φC k y * star (extBasis φC l y) ∂μ =
            if k = l then 1 else 0
      , (∃ γ : Fin (extDim φC) → ℂ, (1 : C(Ω, ℂ)) = ∑ k, γ k • extBasis φC k ∧
            ∑ k, ‖γ k‖ ^ 2 = 1) ∧
          ∃ A ∈ Mres,
            IsMaxOn (fun M : Matrix (Fin (extDim φC)) (Fin (extDim φC)) ℂ ↦ M.det.re) Mres A ∧
            A.det = 1
      , (∃ γ : Fin (extDim φC) → ℂ, (1 : C(Ω, ℂ)) = ∑ k, γ k • extBasis φC k ∧
            ∑ k, ‖γ k‖ ^ 2 = 1) ∧
          ∃ A ∈ Mres,
            IsMaxOn (fun M : Matrix (Fin (extDim φC)) (Fin (extDim φC)) ℂ ↦ M.det.re) Mres A ∧
            A = 1 ] := by
  intro φC
  have hcomp : CompactSpace Ω := Finite.compactSpace
  have hφC : LinearIndependent ℂ φC := by
    rw [Fintype.linearIndependent_iff] at hφ ⊢
    intro c hc
    refine hφ c ?_
    ext x
    simpa [φC] using congrFun (congrArg DFunLike.coe hc) x
  exact discr_orth_tfae hn φC hφC

end FiniteDomain

section AlgorithmsAndRemarksCont

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω]

/-- **Remark 3.3**: a continuous family `φ : Fin n → C(Ω, ℂ)` forms a
continuous Parseval frame with respect to a probability measure `μ` if and only if `(φ k)` is
orthonormal in `L_2(μ)`. -/
theorem continuous_parseval_iff_measure_orthonormal {n : ℕ} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (φ : Fin n → C(Ω, ℂ)) :
    (∀ a : EuclideanSpace ℂ (Fin n),
      ∫ y, ‖@inner ℂ (EuclideanSpace ℂ (Fin n)) _ a (WithLp.toLp 2 fun k ↦ φ k y)‖ ^ 2 ∂μ =
        ‖a‖ ^ 2) ↔
    (∀ k l : Fin n, ∫ y, φ k y * star (φ l y) ∂μ = if k = l then 1 else 0) := by
  have hint_prod : ∀ k l : Fin n, Integrable (fun y : Ω ↦ φ k y * star (φ l y)) μ :=
    fun k l ↦ integrable_mul_star_of_continuous_compact (φ k) (φ l)
  let G : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun k l ↦ ∫ y, φ k y * star (φ l y) ∂μ
  have hG_quad : ∀ a : EuclideanSpace ℂ (Fin n),
      (star a.ofLp ⬝ᵥ (G *ᵥ a.ofLp)).re =
        ∫ y, ‖@inner ℂ (EuclideanSpace ℂ (Fin n)) _ a (WithLp.toLp 2 fun k ↦ φ k y)‖ ^ 2 ∂μ := by
    intro a
    have hfun : (fun y : Ω ↦
        ((‖@inner ℂ (EuclideanSpace ℂ (Fin n)) _ a (WithLp.toLp 2 fun k ↦ φ k y)‖ ^ 2 : ℝ) :
          ℂ)) =
        fun y ↦ ∑ k : Fin n, ∑ l : Fin n, (star (a k) * a l) * (φ k y * star (φ l y)) := by
      funext y
      have hin : @inner ℂ (EuclideanSpace ℂ (Fin n)) _ a (WithLp.toLp 2 fun k ↦ φ k y) =
          ∑ k : Fin n, star (a k) * φ k y := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp]
        simp [dotProduct, mul_comm]
      have hsq : ((‖∑ k : Fin n, star (a k) * φ k y‖ ^ 2 : ℝ) : ℂ) =
          (∑ k : Fin n, star (a k) * φ k y) * star (∑ l : Fin n, star (a l) * φ l y) := by
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [hin, hsq, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [star_mul', star_star]; ring
    have hC : ∫ y, ((‖@inner ℂ (EuclideanSpace ℂ (Fin n)) _ a
        (WithLp.toLp 2 fun k ↦ φ k y)‖ ^ 2 : ℝ) : ℂ) ∂μ = star a.ofLp ⬝ᵥ (G *ᵥ a.ofLp) := by
      rw [hfun, integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
        (hint_prod k l).const_mul _]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, G, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_finsetSum _ fun l _ ↦ (hint_prod k l).const_mul _, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul]; ring
    have hnorm_int_C : Integrable (fun y : Ω ↦
        ((‖@inner ℂ (EuclideanSpace ℂ (Fin n)) _ a (WithLp.toLp 2 fun k ↦ φ k y)‖ ^ 2 : ℝ) :
          ℂ)) μ := by
      rw [hfun]
      exact integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
        (hint_prod k l).const_mul _
    have hre := congrArg Complex.re hC
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hnorm_int_C] at hre
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using hre.symm
  have hG_herm : G.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext l k
    simp only [Matrix.conjTranspose_apply, G, Matrix.of_apply]
    have hc : star (∫ y, φ k y * star (φ l y) ∂μ) = ∫ y, star (φ k y * star (φ l y)) ∂μ := by
      simpa only [RCLike.star_def] using
        (integral_conj (μ := μ) (f := fun y ↦ φ k y * star (φ l y))).symm
    rw [hc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    change star (φ k y * star (φ l y)) = φ l y * star (φ k y)
    rw [star_mul', star_star, mul_comm]
  constructor
  · intro hparseval
    have hG_id : G = 1 :=
      euclidean_eq_one_of_quad_eq hG_herm fun a ↦ by rw [hG_quad a, hparseval a]
    intro k l
    simpa [G, Matrix.one_apply] using congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M k l) hG_id
  · intro horth a
    have hG_id : G = 1 := by ext k l; simpa [G, Matrix.one_apply] using horth k l
    rw [← hG_quad a, hG_id, Matrix.one_mulVec]
    have hinner := (EuclideanSpace.inner_eq_star_dotProduct a a).symm.trans
      (inner_self_eq_norm_sq_to_K a)
    have hnorm : star a.ofLp ⬝ᵥ a.ofLp = (‖a‖ ^ 2 : ℂ) := by
      simpa [dotProduct, mul_comm] using hinner
    have hre := congrArg Complex.re hnorm
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    exact hre

omit [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] in
/-- **Remark 3.3**: for weights `w : Fin M → ℝ`
and points `x : Fin M → Ω`, the discrete Parseval identity holds for `φ` if and only if
`discreteGramian (fun k y ↦ φ k y) w x = 1`. -/
theorem discrete_parseval_iff_discreteGramian_eq_one {n M : ℕ} (φ : Fin n → Ω → ℂ)
    (x : Fin M → Ω) (w : Fin M → ℝ) :
    (∀ a : EuclideanSpace ℂ (Fin n),
      ∑ i : Fin M, w i * ‖@inner ℂ (EuclideanSpace ℂ (Fin n)) _ a
        (WithLp.toLp 2 fun k ↦ φ k (x i))‖ ^ 2 = ‖a‖ ^ 2) ↔
    discreteGramian φ w x = 1 := by
  let G := discreteGramian φ w x
  have hG_herm : G.IsHermitian := isHermitian_discreteGramian φ w x
  constructor
  · intro hparseval
    refine euclidean_eq_one_of_quad_eq hG_herm fun a ↦ ?_
    have hquad : star a.ofLp ⬝ᵥ (G *ᵥ a.ofLp) =
        ∑ i : Fin M, (w i : ℂ) *
          (‖@inner ℂ (EuclideanSpace ℂ (Fin n)) _ a
            (WithLp.toLp 2 fun k ↦ φ k (x i))‖ ^ 2 : ℂ) := by
      rw [star_dotProduct_discreteGramian_mulVec]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp]
      simp [dotProduct, mul_comm]
    rw [hquad]
    have hre : (∑ i : Fin M, (w i : ℂ) *
        (‖@inner ℂ (EuclideanSpace ℂ (Fin n)) _ a
          (WithLp.toLp 2 fun k ↦ φ k (x i))‖ ^ 2 : ℂ)).re = ‖a‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (hparseval a)
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← Complex.ofReal_pow, Complex.ofReal_re]
    exact hre
  · exact fun hG a ↦ sum_weight_norm_inner_sq_eq_of_discreteGramian_eq_one hG a

omit [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] in
/-- **Remark 3.3, bridge to `FiniteFrame.IsParseval ℂ`**:
scaling `fun i ↦ Real.sqrt (w i) • WithLp.toLp 2 (fun k ↦ φ k (x i))` produces a discrete
Parseval frame in `EuclideanSpace ℂ (Fin n)` iff `discreteGramian φ w x = 1`. -/
theorem isParseval_sqrt_smul_iff_discreteGramian_eq_one {n M : ℕ} (φ : Fin n → Ω → ℂ)
    (x : Fin M → Ω) {w : Fin M → ℝ} (hw : ∀ i, 0 ≤ w i) :
    FiniteFrame.IsParseval ℂ (fun i : Fin M ↦
      (Real.sqrt (w i) : ℂ) • WithLp.toLp 2 (fun k ↦ φ k (x i))) ↔
    discreteGramian φ w x = 1 := by
  rw [FiniteFrame.isParseval_iff, ← discrete_parseval_iff_discreteGramian_eq_one φ x w]
  refine forall_congr' fun a ↦ ?_
  have hsum : ∑ i : Fin M, ‖@inner ℂ (EuclideanSpace ℂ (Fin n)) _
      ((Real.sqrt (w i) : ℂ) • WithLp.toLp 2 fun k ↦ φ k (x i)) a‖ ^ 2 =
      ∑ i : Fin M, w i * ‖@inner ℂ (EuclideanSpace ℂ (Fin n)) _ a
        (WithLp.toLp 2 fun k ↦ φ k (x i))‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [inner_smul_left, norm_mul, Complex.conj_ofReal, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw i), norm_inner_symm]
  rw [hsum]

/-- **Remark 3.3** main statement:
any continuous Parseval frame `(φ(x))_{x ∈ Ω}` with respect to a Borel probability measure `μ`
admits `(N + 1)` points `x : Fin (N + 1) → Ω` and nonnegative probability weights
`w : Fin (N + 1) → ℝ` (`∑ i, w i = 1`) satisfying both the discrete Parseval identity
`∑ i, w i * ‖⟪a, φ(x i)⟫‖^2 = ‖a‖^2` and `FiniteFrame.IsParseval ℂ` for the scaled vectors
`√(w i) • φ(x i)`. -/
theorem exists_discrete_parseval_frame_of_continuous_parseval {n : ℕ} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (φ : Fin n → C(Ω, ℂ))
    (hparseval : ∀ a : EuclideanSpace ℂ (Fin n),
      ∫ y, ‖@inner ℂ (EuclideanSpace ℂ (Fin n)) _ a (WithLp.toLp 2 fun k ↦ φ k y)‖ ^ 2 ∂μ =
        ‖a‖ ^ 2) :
    let N := Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun p : Fin n × Fin n ↦ fun y : Ω ↦ φ p.1 y * star (φ p.2 y)))
    ∃ (x : Fin (N + 1) → Ω) (w : Fin (N + 1) → ℝ),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (∀ a : EuclideanSpace ℂ (Fin n),
        ∑ i, w i * ‖@inner ℂ (EuclideanSpace ℂ (Fin n)) _ a
          (WithLp.toLp 2 fun k ↦ φ k (x i))‖ ^ 2 = ‖a‖ ^ 2) ∧
      FiniteFrame.IsParseval ℂ (fun i : Fin (N + 1) ↦
        (Real.sqrt (w i) : ℂ) • WithLp.toLp 2 (fun k ↦ φ k (x i))) := by
  intro N
  have horth := (continuous_parseval_iff_measure_orthonormal μ φ).mp hparseval
  obtain ⟨x, w, hw, hw_sum, hgram⟩ := exists_discrete_orthonormal_of_measure μ φ horth
  exact ⟨x, w, hw, hw_sum,
    (discrete_parseval_iff_discreteGramian_eq_one (fun k y ↦ φ k y) x w).mpr hgram,
    (isParseval_sqrt_smul_iff_discreteGramian_eq_one (fun k y ↦ φ k y) x hw).mpr hgram⟩

/-- **Remark 3.4 (automatic unit-norm coefficient identity)**: whenever `φ : Fin n → C(Ω, ℂ)` is
orthonormal with respect to a probability measure `μ` and `1 ∈ span ℂ (range φ)`, there exist
coefficients `γ : Fin n → ℂ` with `(1 : C(Ω, ℂ)) = ∑ k, γ k • φ k` and
`∑ k, ‖γ k‖ ^ 2 = 1`. -/
theorem exists_sum_smul_eq_one_norm_sq_eq_one_of_one_mem {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : Fin n → C(Ω, ℂ))
    (horth : ∀ k l, ∫ y, φ k y * star (φ l y) ∂μ = if k = l then 1 else 0)
    (h1 : (1 : C(Ω, ℂ)) ∈ Submodule.span ℂ (Set.range φ)) :
    ∃ γ : Fin n → ℂ, (1 : C(Ω, ℂ)) = ∑ k, γ k • φ k ∧ ∑ k, ‖γ k‖ ^ 2 = 1 := by
  have hdim : extDim φ = n := extDim_eq_of_mem h1
  have hext_orth : ∀ k l : Fin (extDim φ),
      ∫ y, extBasis φ k y * star (extBasis φ l y) ∂μ = if k = l then 1 else 0 := fun k l ↦ by
    have hk_lt : k.1 < n := by omega
    have hl_lt : l.1 < n := by omega
    have hk_eq : extBasis φ k = φ ⟨k.1, hk_lt⟩ := by simp [extBasis_def, hk_lt]
    have hl_eq : extBasis φ l = φ ⟨l.1, hl_lt⟩ := by simp [extBasis_def, hl_lt]
    rw [hk_eq, hl_eq, horth ⟨k.1, hk_lt⟩ ⟨l.1, hl_lt⟩]
    simp [Fin.ext_iff]
  obtain ⟨γ, hγ_span, hγ_norm⟩ :=
    exists_gamma_norm_sq_eq_one_of_extBasis_orthonormal μ φ hext_orth
  refine ⟨fun j ↦ γ (Fin.castLE (le_extDim φ) j), ?_, ?_⟩
  · rw [hγ_span]
    refine (Finset.sum_bij (fun (j : Fin n) _ ↦ Fin.castLE (le_extDim φ) j)
      (fun _ _ ↦ Finset.mem_univ _) (fun a _ b _ hab ↦ by simpa [Fin.ext_iff] using hab)
      (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_univ _, by ext; rfl⟩)
      (fun j _ ↦ by rw [extBasis_castLE])).symm
  · rw [← hγ_norm]
    refine Finset.sum_bij (fun (j : Fin n) _ ↦ Fin.castLE (le_extDim φ) j)
      (fun _ _ ↦ Finset.mem_univ _) (fun a _ b _ hab ↦ by simpa [Fin.ext_iff] using hab)
      (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_univ _, by ext; rfl⟩)
      (fun _ _ ↦ rfl)

omit [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] in
/-- **Remark 3.4, conic-hull equivalence**:
when `(1 : C(Ω, ℂ)) = ∑ k : Fin n, γ k • φ k` with `∑ k, ‖γ k‖ ^ 2 = 1`, membership of `1`
in `convexHull ℝ (gramianRange φ)` is equivalent to membership of `1` in the pointed cone
`PointedCone.hull ℝ (gramianRange φ)` (i.e., weight normalization `∑ w_i = 1` holds automatically
from the quadratic identity!). -/
theorem one_mem_convexHull_gramianRange_iff_mem_pointedCone_hull {n : ℕ} (φ : Fin n → C(Ω, ℂ))
    {γ : Fin n → ℂ} (hγ_span : (1 : C(Ω, ℂ)) = ∑ k, γ k • φ k) (hγ_norm : ∑ k, ‖γ k‖ ^ 2 = 1) :
    (1 : Matrix (Fin n) (Fin n) ℂ) ∈ convexHull ℝ (gramianRange fun k y ↦ φ k y) ↔
    (1 : Matrix (Fin n) (Fin n) ℂ) ∈
      (PointedCone.hull ℝ (gramianRange fun k y ↦ φ k y) : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  constructor
  · exact fun h ↦ convexHull_min PointedCone.subset_hull
      (PointedCone.convex (PointedCone.hull ℝ _)) h
  · intro hcone
    by_cases hne : Nonempty Ω
    · obtain ⟨z, w, hw, hgram⟩ := exists_conic_caratheodory_mem_hull_gramianRange
        (fun k y ↦ φ k y) hcone
      have hw_sum : ∑ i, w i = 1 := sum_weights_eq_one_of_discreteGramian_eq_one hγ_norm
        (fun i ↦ by
          have hx := congrFun (congrArg DFunLike.coe hγ_span) (z i)
          simpa only [ContinuousMap.one_apply, ContinuousMap.coe_sum, Finset.sum_apply,
            ContinuousMap.smul_apply, smul_eq_mul] using hx.symm) hgram.symm
      rw [hgram, discreteGramian_def]
      exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw i) hw_sum
        fun i _ ↦ subset_convexHull ℝ _ ((mem_gramianRange_iff _ _).mpr ⟨z i, rfl⟩)
    · rw [not_nonempty_iff] at hne
      exfalso
      rw [SetLike.mem_coe, PointedCone.mem_hull_set] at hcone
      rcases hcone with ⟨f, hf_supp, -, hf_sum⟩
      have hf0 : f = 0 := by
        ext M
        by_contra hne0
        rcases (mem_gramianRange_iff _ _).mp
          (hf_supp (Finsupp.mem_support_iff.mpr hne0)) with ⟨x, -⟩
        exact hne.false x
      rw [hf0, Finsupp.sum_zero_index] at hf_sum
      have hn_pos : 0 < n := by
        by_contra hn0
        have : n = 0 := by omega
        subst this
        exact one_ne_zero (by simpa using hγ_norm.symm : (1 : ℝ) = 0)
      have h0eq1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M ⟨0, hn_pos⟩ ⟨0, hn_pos⟩)
        hf_sum
      simp at h0eq1

omit [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] in
/-- **Remark 3.4, conic Carathéodory reduction to `N` points**:
when `(1 : C(Ω, ℂ)) = ∑ k : Fin n, γ k • φ k` with `∑ k, ‖γ k‖ ^ 2 = 1` and
`(1 : Matrix (Fin n) (Fin n) ℂ) ∈ convexHull ℝ (gramianRange φ)` (on a nonempty domain `Ω`),
there exist `N` points `x : Fin N → Ω` and nonnegative weights `w : Fin N → ℝ` summing to `1` with
`discreteGramian (fun k y ↦ φ k y) w x = 1`. -/
theorem exists_discrete_orthonormal_card_eq_finrank_of_sum_smul_eq_one {n : ℕ} [Nonempty Ω]
    (φ : Fin n → C(Ω, ℂ)) {γ : Fin n → ℂ} (hγ_span : (1 : C(Ω, ℂ)) = ∑ k, γ k • φ k)
    (hγ_norm : ∑ k, ‖γ k‖ ^ 2 = 1)
    (h1 : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ convexHull ℝ (gramianRange fun k y ↦ φ k y)) :
    let N := Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun p : Fin n × Fin n ↦ fun y : Ω ↦ φ p.1 y * star (φ p.2 y)))
    ∃ (x : Fin N → Ω) (w : Fin N → ℝ),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ discreteGramian (fun k y ↦ φ k y) w x = 1 := by
  intro N
  have hcone : (1 : Matrix (Fin n) (Fin n) ℂ) ∈
      (PointedCone.hull ℝ (gramianRange fun k y ↦ φ k y) : Set (Matrix (Fin n) (Fin n) ℂ)) :=
    (one_mem_convexHull_gramianRange_iff_mem_pointedCone_hull φ hγ_span hγ_norm).mp h1
  obtain ⟨x, w, hw, hgram⟩ := exists_conic_caratheodory_mem_hull_gramianRange
    (fun k y ↦ φ k y) hcone
  have hw_sum : ∑ i : Fin N, w i = 1 := sum_weights_eq_one_of_discreteGramian_eq_one hγ_norm
    (fun i ↦ by
      have hx := congrFun (congrArg DFunLike.coe hγ_span) (x i)
      simpa only [ContinuousMap.one_apply, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.smul_apply, smul_eq_mul] using hx.symm) hgram.symm
  exact ⟨x, w, hw, hw_sum, hgram.symm⟩

/-- **Remark 3.4, measure-orthonormal `N`-point reduction**:
for a Borel probability measure `μ` on a compact space `Ω` and a `μ`-orthonormal continuous
system `φ : Fin n → C(Ω, ℂ)` with `(1 : C(Ω, ℂ)) ∈ Submodule.span ℂ (Set.range φ)`, there exist
`N` points `x : Fin N → Ω` and nonnegative weights `w : Fin N → ℝ` summing to `1` such that
`discreteGramian (fun k y ↦ φ k y) w x = 1`. -/
theorem exists_discrete_orthonormal_card_eq_finrank_of_one_mem {n : ℕ} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (φ : Fin n → C(Ω, ℂ))
    (horth : ∀ k l, ∫ y, φ k y * star (φ l y) ∂μ = if k = l then 1 else 0)
    (h1 : (1 : C(Ω, ℂ)) ∈ Submodule.span ℂ (Set.range φ)) :
    let N := Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun p : Fin n × Fin n ↦ fun y : Ω ↦ φ p.1 y * star (φ p.2 y)))
    ∃ (x : Fin N → Ω) (w : Fin N → ℝ),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ discreteGramian (fun k y ↦ φ k y) w x = 1 := by
  obtain ⟨γ, hγ_span, hγ_norm⟩ := exists_sum_smul_eq_one_norm_sq_eq_one_of_one_mem μ φ horth h1
  have hne : Nonempty Ω := MeasureTheory.Measure.nonempty_of_neZero μ
  exact exists_discrete_orthonormal_card_eq_finrank_of_sum_smul_eq_one φ hγ_span hγ_norm
    (exists_convexHull_one_of_measure_orthonormal_aux μ φ horth)

/-- **Sharpness benchmark for the unit-norm coefficient hypothesis (Section 3, line 536 /
Remark 3.4)**: for `Ω = Unit`, `n = 1`, and constant function `φ 0 _ = 2` (so
`1 = (1 / 2) • φ 0` with `‖1 / 2‖^2 = 1 / 4 ≠ 1`), the identity matrix `1` lies in
`PointedCone.hull ℝ (gramianRange φ)` (`1 = (1 / 4) • 4`) yet `1 ∉ convexHull ℝ (gramianRange φ)`
(`convexHull ℝ {4} = {4}`). -/
theorem exists_mem_pointedCone_hull_notMem_convexHull_without_unit_norm :
    let φ : Fin 1 → C(Unit, ℂ) := fun _ ↦ ⟨fun _ ↦ 2, continuous_const⟩
    (1 : Matrix (Fin 1) (Fin 1) ℂ) ∈
        (PointedCone.hull ℝ (gramianRange fun k y ↦ φ k y) : Set (Matrix (Fin 1) (Fin 1) ℂ)) ∧
      (1 : Matrix (Fin 1) (Fin 1) ℂ) ∉ convexHull ℝ (gramianRange fun k y ↦ φ k y) := by
  intro φ
  have hsingle : gramianRange (fun k y ↦ φ k y) = {((4 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))} := by
    ext M
    simp only [mem_gramianRange_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, rfl⟩; ext k l; fin_cases k; fin_cases l; simp [φ]; norm_num
    · rintro rfl; refine ⟨(), ?_⟩; ext k l; fin_cases k; fin_cases l; simp [φ]; norm_num
  refine ⟨?_, ?_⟩
  · rw [SetLike.mem_coe, PointedCone.mem_hull_set]
    refine ⟨Finsupp.single ((4 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) ((1 : ℝ) / 4), ?_, ?_, ?_⟩
    · intro M hM
      have hMeq : M = (4 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        by_contra hne
        exact Finsupp.mem_support_iff.mp hM (Finsupp.single_eq_of_ne hne)
      rw [hMeq, hsingle]; exact Set.mem_singleton _
    · intro M
      by_cases h : M = (4 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
      · subst h; simp
      · simp [Finsupp.single_eq_of_ne h]
    · simp only [Finsupp.sum_single_index, zero_smul]
      ext k l; fin_cases k; fin_cases l; simp [Complex.real_smul]
  · rw [hsingle, convexHull_singleton]
    intro hmem
    rw [Set.mem_singleton_iff] at hmem
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) hmem
    simp at h00

end AlgorithmsAndRemarksCont

end Papers.arxiv_2412_02489
