module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Tsiamis, Mohamed Abdalmoaty, Roy
   S. Smith, John Lygeros, "Finite Sample Frequency Domain Identification", arXiv:2404.01100
   (v2), https://arxiv.org/abs/2404.01100. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2404_01100.Defs
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Martingale.Convergence
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Semi-Infinite Sequence Space, Well-Posedness Extension, and Filtered Noise Convergence

Formalizes the sequence space $\mathcal{L}_2(p)$, finite-horizon truncations, and almost-sure /
$L^2$ convergence of the semi-infinite extension $\mathcal{A}(z)$ and filtered noise $v_t$:

1. **Sequence space and truncations**: `L2Seq p`, canonical Hilbert basis `l2Basis p`,
   Hilbert–Schmidt norm formulas (`sq_hilbertSchmidtNorm_eq_tsum`), `truncOp A k`,
   `partialSum A z k ω`, `semiInfiniteExt A z ω`, and the matrix-filter operator `filterOp`.
2. **Well-posedness (Appendix A)**: almost-sure convergence of partial sums
   (`ae_tendsto_partialSum`) via coordinatewise $L^2$-bounded martingale convergence,
   $L^2$ convergence (`tendsto_eLpNorm_partialSum`, `memLp_semiInfiniteExt`), zero mean
   (`integral_semiInfiniteExt_eq_zero`), and second-moment convergence
   (`tendsto_integral_sq_norm_partialSum`, `integral_sq_norm_semiInfiniteExt`).
3. **Filtered noise convergence**: almost-sure and $L^2$ convergence of `filteredNoise` under
   `IsSquareSummableFilter h` and `IsSubgaussianNoise P e σ_e K`
   (`ae_tendsto_filteredNoise`, `memLp_filteredNoise`, `tendsto_eLpNorm_filteredNoise`,
   `integral_filteredNoise_eq_zero`).

## Main declarations

* `Papers.«arxiv-2404.01100».L2Seq`, `Papers.«arxiv-2404.01100».l2Basis`,
  `Papers.«arxiv-2404.01100».truncOp`, `Papers.«arxiv-2404.01100».partialSum`,
  `Papers.«arxiv-2404.01100».semiInfiniteExt`, `Papers.«arxiv-2404.01100».filterOp`.
* `Papers.«arxiv-2404.01100».iIndepFun_time_of_prod`,
  `Papers.«arxiv-2404.01100».ae_tendsto_partialSum`,
  `Papers.«arxiv-2404.01100».tendsto_eLpNorm_partialSum`,
  `Papers.«arxiv-2404.01100».memLp_semiInfiniteExt`,
  `Papers.«arxiv-2404.01100».integral_semiInfiniteExt_eq_zero`,
  `Papers.«arxiv-2404.01100».tendsto_integral_sq_norm_partialSum`,
  `Papers.«arxiv-2404.01100».integral_sq_norm_semiInfiniteExt`.
* `Papers.«arxiv-2404.01100».ae_tendsto_filteredNoise`,
  `Papers.«arxiv-2404.01100».memLp_filteredNoise`,
  `Papers.«arxiv-2404.01100».tendsto_eLpNorm_filteredNoise`,
  `Papers.«arxiv-2404.01100».integral_filteredNoise_eq_zero`.

## Source correspondence

From `arXiv:2404.01100v2` (`sections/appendix.tex`): Appendix A, `\label{lem:well_posed}`,
`\label{eq:extension_of_A}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2404_01100

/-! ### 1. Hilbert sequence space `L2Seq`, orthonormal basis, and finite truncations -/

section SequenceSpace

/-- The Hilbert space $\ell^2(\mathbb{N}; \mathbb{R}^p)$ of square-summable
$\mathbb{R}^p$-valued sequences. -/
noncomputable abbrev L2Seq (p : ℕ) := lp (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin p)) 2

private noncomputable def l2BasisVec (p : ℕ) (tq : ℕ × Fin p) : L2Seq p :=
  lp.single 2 tq.1 (EuclideanSpace.single tq.2 (1 : ℝ))

private lemma orthonormal_l2BasisVec (p : ℕ) : Orthonormal ℝ (l2BasisVec p) := by
  rw [orthonormal_iff_ite]
  intro u v
  rw [l2BasisVec, l2BasisVec, lp.inner_single_left]
  by_cases ht : u.1 = v.1
  · rw [ht, lp.single_apply_self, EuclideanSpace.inner_single_left, map_one, one_mul,
      PiLp.single_apply]
    by_cases hq : u.2 = v.2 <;> simp [Prod.ext_iff, ht, hq]
  · rw [lp.single_apply_ne 2 v.1 _ ht, inner_zero_right]
    simp [Prod.ext_iff, ht]

private lemma orthogonal_eq_bot_l2BasisVec (p : ℕ) :
    (Submodule.span ℝ (Set.range (l2BasisVec p)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  ext t q
  have h0 := Submodule.inner_right_of_mem_orthogonal
    (K := Submodule.span ℝ (Set.range (l2BasisVec p)))
    (Submodule.subset_span ⟨(t, q), rfl⟩) hx
  simp only [l2BasisVec, lp.inner_single_left, EuclideanSpace.inner_single_left, map_one,
    one_mul] at h0
  simpa using h0

/-- The canonical orthonormal Hilbert basis of `L2Seq p`, indexed by `(t, q) : ℕ × Fin p`. -/
noncomputable def l2Basis (p : ℕ) : HilbertBasis (ℕ × Fin p) ℝ (L2Seq p) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_l2BasisVec p) (orthogonal_eq_bot_l2BasisVec p)

/-- Evaluation of `l2Basis p` at `(t, q) : ℕ × Fin p`. -/
theorem l2Basis_apply (p : ℕ) (t : ℕ) (q : Fin p) :
    l2Basis p (t, q) = lp.single 2 t (EuclideanSpace.single q (1 : ℝ)) := by
  simp [l2Basis, l2BasisVec]

/-- Coordinate representation of an element of `L2Seq p` in `l2Basis p`. -/
@[simp]
theorem l2Basis_repr_apply (p : ℕ) (x : L2Seq p) (t : ℕ) (q : Fin p) :
    (l2Basis p).repr x (t, q) = x t q := by
  rw [HilbertBasis.repr_apply_apply, l2Basis_apply, lp.inner_single_left,
    EuclideanSpace.inner_single_left, map_one, one_mul]

/-- Squared Euclidean norm of `A (l2Basis p (t, q))` expanded over output coordinates. -/
theorem sq_norm_apply_l2Basis {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d)) (t : ℕ) (q : Fin p) :
    ‖A (l2Basis p (t, q))‖ ^ 2 =
      ∑ i : Fin d, ⟪EuclideanSpace.single i (1 : ℝ), A (l2Basis p (t, q))⟫_ℝ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [EuclideanSpace.inner_single_left]

private lemma summable_iff_tsum_ofReal_ne_top {g : ℕ → ℝ} (hg : ∀ t, 0 ≤ g t) :
    Summable g ↔ (∑' t : ℕ, ENNReal.ofReal (g t)) ≠ ⊤ := by
  constructor
  · intro hs
    rw [← ENNReal.ofReal_tsum_of_nonneg hg hs]
    exact ENNReal.ofReal_ne_top
  · intro htop
    exact (ENNReal.summable_toReal htop).congr fun t ↦ ENNReal.toReal_ofReal (hg t)

private lemma toReal_tsum_ofReal {g : ℕ → ℝ} (hg : ∀ t, 0 ≤ g t) :
    (∑' t : ℕ, ENNReal.ofReal (g t)).toReal = ∑' t : ℕ, g t := by
  by_cases hs : Summable g
  · rw [← ENNReal.ofReal_tsum_of_nonneg hg hs, ENNReal.toReal_ofReal (tsum_nonneg hg)]
  · have htop : (∑' t : ℕ, ENNReal.ofReal (g t)) = ⊤ := by
      by_contra hne
      exact hs ((summable_iff_tsum_ofReal_ne_top hg).mpr hne)
    rw [htop, ENNReal.toReal_top, tsum_eq_zero_of_not_summable hs]

private lemma hilbertSchmidtEnergy_eq_tsum_ofReal {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    A.hilbertSchmidtEnergy (l2Basis p) =
      ∑' t : ℕ, ENNReal.ofReal (∑ q : Fin p, ‖A (l2Basis p (t, q))‖ ^ 2) := by
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_prod']
  refine tsum_congr fun t ↦ ?_
  rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- Finiteness of Hilbert–Schmidt energy of `A` is equivalent to summability of the per-time
squared column norms. -/
theorem hilbertSchmidtEnergy_ne_top_iff_summable {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    A.hilbertSchmidtEnergy (l2Basis p) ≠ ⊤ ↔
      Summable (fun t : ℕ ↦ ∑ q : Fin p, ‖A (l2Basis p (t, q))‖ ^ 2) := by
  rw [hilbertSchmidtEnergy_eq_tsum_ofReal]
  exact (summable_iff_tsum_ofReal_ne_top
    fun t ↦ Finset.sum_nonneg fun q _ ↦ sq_nonneg _).symm

/-- Squared Hilbert–Schmidt norm of `A` as the triple sum over time, output coordinate, and input
coordinate in `l2Basis p`. -/
theorem sq_hilbertSchmidtNorm_eq_tsum {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    A.hilbertSchmidtNorm ^ 2 =
      ∑' t : ℕ, ∑ i : Fin d, ∑ q : Fin p,
        ⟪EuclideanSpace.single i (1 : ℝ), A (l2Basis p (t, q))⟫_ℝ ^ 2 := by
  rw [A.sq_hilbertSchmidtNorm (l2Basis p), hilbertSchmidtEnergy_eq_tsum_ofReal,
    toReal_tsum_ofReal fun t ↦ Finset.sum_nonneg fun q _ ↦ sq_nonneg _]
  refine tsum_congr fun t ↦ ?_
  simp_rw [sq_norm_apply_l2Basis]
  exact Finset.sum_comm

/-- Hilbert–Schmidt norm of `A` as the square root of the triple sum over time, output coordinate,
and input coordinate in `l2Basis p`. -/
theorem hilbertSchmidtNorm_eq_sqrt_tsum {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    A.hilbertSchmidtNorm =
      √(∑' t : ℕ, ∑ i : Fin d, ∑ q : Fin p,
        ⟪EuclideanSpace.single i (1 : ℝ), A (l2Basis p (t, q))⟫_ℝ ^ 2) := by
  rw [← sq_hilbertSchmidtNorm_eq_tsum A, Real.sqrt_sq A.hilbertSchmidtNorm_nonneg]

private def projSeqFun (p k : ℕ) (x : L2Seq p) : ℕ → EuclideanSpace ℝ (Fin p) :=
  fun t ↦ if t < k then x t else 0

private lemma memℓp_projSeqFun (p k : ℕ) (x : L2Seq p) : Memℓp (projSeqFun p k x) 2 := by
  refine (lp.memℓp x).norm.mono fun t ↦ ?_
  dsimp [projSeqFun]
  split_ifs <;> simp

private noncomputable def projSeq (p k : ℕ) : L2Seq p →L[ℝ] L2Seq p :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨projSeqFun p k x, memℓp_projSeqFun p k x⟩
      map_add' := fun x y ↦ by
        ext t q
        change (if t < k then (x + y) t else 0).ofLp q =
          (projSeqFun p k x t + projSeqFun p k y t).ofLp q
        dsimp [projSeqFun]; split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext t q
        change (if t < k then (c • x) t else 0).ofLp q =
          (c • projSeqFun p k x t).ofLp q
        dsimp [projSeqFun]; split_ifs <;> simp }
    1
    (fun x ↦ by
      rw [one_mul]
      have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      refine lp.norm_le_of_forall_sum_le hp (norm_nonneg x) fun s ↦ ?_
      refine (Finset.sum_le_sum fun t _ ↦ ?_).trans (lp.sum_rpow_le_norm_rpow hp x s)
      dsimp [projSeqFun]
      split_ifs
      · exact le_rfl
      · norm_num)

@[simp]
private lemma projSeq_apply (p k : ℕ) (x : L2Seq p) (t : ℕ) :
    projSeq p k x t = if t < k then x t else 0 := by
  rfl

private lemma norm_projSeq_le (p k : ℕ) : ‖projSeq p k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma projSeq_eq_sum (p k : ℕ) (x : L2Seq p) :
    projSeq p k x = ∑ t ∈ Finset.range k, ∑ q : Fin p, x t q • l2Basis p (t, q) := by
  ext t' q'
  rw [projSeq_apply]
  simp only [lp.coeFn_sum, lp.coeFn_smul, l2Basis_apply, lp.coeFn_single, Finset.sum_apply,
    Pi.smul_apply, Pi.single_apply]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp_rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  by_cases ht' : t' < k
  · rw [ite_eq_left ht']
    have hsum_t : (∑ t ∈ Finset.range k,
        ∑ q : Fin p, (x t).ofLp q *
          (if t' = t then EuclideanSpace.single q (1 : ℝ) else 0).ofLp q') =
        ∑ q : Fin p, (x t').ofLp q * (EuclideanSpace.single q (1 : ℝ)).ofLp q' := by
      rw [Finset.sum_eq_single t']
      · simp
      · intro t _ htt'
        simp [htt'.symm]
      · intro h
        exact absurd (Finset.mem_range.mpr ht') h
    rw [hsum_t, Finset.sum_eq_single q']
    · simp
    · intro q _ hqq'
      simp [hqq'.symm]
    · intro h
      exact absurd (Finset.mem_univ q') h
  · rw [ite_eq_right ht']
    symm
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hne : t' ≠ t := fun h ↦ ht' (h ▸ Finset.mem_range.mp ht)
    simp [hne]

private lemma tendsto_projSeq (p : ℕ) (x : L2Seq p) :
    Tendsto (fun k ↦ projSeq p k x) atTop (𝓝 x) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hs : Summable (fun t : ℕ ↦ ‖x t‖ ^ (2 : ℝ≥0∞).toReal) := (lp.memℓp x).summable hp
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htend : Tendsto (fun k ↦ ∑ t ∈ Finset.range k, ‖x t‖ ^ (2 : ℝ≥0∞).toReal)
      atTop (𝓝 (∑' t : ℕ, ‖x t‖ ^ (2 : ℝ≥0∞).toReal)) := hs.hasSum.tendsto_sum_nat
  have hsub : Tendsto (fun k ↦ ‖x‖ ^ (2 : ℝ≥0∞).toReal -
      ∑ t ∈ Finset.range k, ‖x t‖ ^ (2 : ℝ≥0∞).toReal) atTop (𝓝 0) := by
    rw [lp.norm_rpow_eq_tsum hp x, ← sub_self (∑' t : ℕ, ‖x t‖ ^ (2 : ℝ≥0∞).toReal)]
    exact tendsto_const_nhds.sub htend
  filter_upwards [(Metric.tendsto_nhds.mp hsub) (ε ^ (2 : ℝ≥0∞).toReal)
    (Real.rpow_pos_of_pos hε _)] with k hk
  rw [dist_comm, dist_eq_norm]
  have hnorm : ‖x - projSeq p k x‖ ^ (2 : ℝ≥0∞).toReal =
      ‖x‖ ^ (2 : ℝ≥0∞).toReal - ∑ t ∈ Finset.range k, ‖x t‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [projSeq_eq_sum]
    have hsum : (∑ t ∈ Finset.range k, ∑ q : Fin p, x t q • l2Basis p (t, q)) =
        ∑ t ∈ Finset.range k, lp.single 2 t (x t) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ext t' q'
      simp only [lp.coeFn_sum, lp.coeFn_smul, l2Basis_apply, lp.coeFn_single, Finset.sum_apply,
        Pi.smul_apply, Pi.single_apply]
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp_rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      by_cases htt' : t' = t
      · subst htt'
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single q']
        · simp
        · intro q _ hqq'
          simp [hqq'.symm]
        · intro h
          exact absurd (Finset.mem_univ q') h
      · simp [htt']
    rw [hsum]
    exact lp.norm_compl_sum_single hp x (Finset.range k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnorm ▸ Real.rpow_nonneg (norm_nonneg _) _),
    ← hnorm] at hk
  exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hp).mp hk

/-- Finite-horizon truncation of a bounded operator `A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d)`
obtained by zeroing sequence coordinates at times `t ≥ k`. -/
noncomputable def truncOp {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  A.comp (projSeq p k)

/-- Coordinate expansion of `truncOp A k x`. -/
theorem truncOp_apply {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d)) (k : ℕ) (x : L2Seq p) :
    truncOp A k x = ∑ t ∈ Finset.range k, ∑ q : Fin p, x t q • A (l2Basis p (t, q)) := by
  change A (projSeq p k x) = _
  rw [projSeq_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp_rw [map_sum, map_smul]

/-- Action of `truncOp A k` on the canonical orthonormal basis `l2Basis p`. -/
@[simp]
theorem truncOp_apply_l2Basis {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d)) (k t : ℕ) (q : Fin p) :
    truncOp A k (l2Basis p (t, q)) = if t < k then A (l2Basis p (t, q)) else 0 := by
  change A (projSeq p k (l2Basis p (t, q))) = _
  by_cases ht : t < k
  · rw [ite_eq_left ht]
    congr 1
    ext t' q'
    rw [projSeq_apply]
    split_ifs with h1
    · rfl
    · rw [l2Basis_apply, lp.coeFn_single]
      have hne : t' ≠ t := fun h ↦ h1 (h ▸ ht)
      simp [Pi.single_eq_of_ne hne]
  · rw [ite_eq_right ht]
    have h0 : projSeq p k (l2Basis p (t, q)) = 0 := by
      ext t' q'
      simp only [projSeq_apply, l2Basis_apply, lp.coeFn_single, lp.coeFn_zero, Pi.zero_apply]
      split_ifs with h1
      · have hne : t' ≠ t := fun h ↦ ht (h ▸ h1)
        simp [Pi.single_eq_of_ne hne]
      · rfl
    rw [h0, map_zero]

/-- Truncating to horizon `0` yields the zero operator. -/
@[simp]
theorem truncOp_zero {p d : ℕ} (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    truncOp A 0 = 0 := by
  ext x i
  simp [truncOp_apply]

/-- Truncation does not increase the operator norm: `‖truncOp A k‖ ≤ ‖A‖`. -/
theorem norm_truncOp_le {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ‖truncOp A k‖ ≤ ‖A‖ :=
  (A.opNorm_comp_le (projSeq p k)).trans
    (mul_le_of_le_one_right (norm_nonneg A) (norm_projSeq_le p k))

/-- Truncation does not increase the Hilbert–Schmidt norm for finite-energy operators. -/
theorem hilbertSchmidtNorm_truncOp_le {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hA : A.hilbertSchmidtEnergy (l2Basis p) ≠ ⊤) (k : ℕ) :
    (truncOp A k).hilbertSchmidtNorm ≤ A.hilbertSchmidtNorm := by
  rw [ContinuousLinearMap.hilbertSchmidtNorm_eq_sqrt _ (l2Basis p),
    ContinuousLinearMap.hilbertSchmidtNorm_eq_sqrt _ (l2Basis p)]
  refine Real.sqrt_le_sqrt (ENNReal.toReal_mono hA ?_)
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, ContinuousLinearMap.hilbertSchmidtEnergy_def]
  refine tsum_le_tsum fun ⟨t, q⟩ ↦ ?_
  rw [truncOp_apply_l2Basis]
  split_ifs
  · exact le_rfl
  · simp

/-- The Hilbert–Schmidt norm of the tail operator `A - truncOp A k` converges to `0` as
`k → ∞`. -/
theorem tendsto_hilbertSchmidtNorm_sub_truncOp {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hA : A.hilbertSchmidtEnergy (l2Basis p) ≠ ⊤) :
    Tendsto (fun k ↦ (A - truncOp A k).hilbertSchmidtNorm) atTop (𝓝 0) := by
  let g : ℕ → ℝ := fun t ↦ ∑ q : Fin p, ‖A (l2Basis p (t, q))‖ ^ 2
  have hg_nonneg : ∀ t, 0 ≤ g t := fun t ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hg_sum : Summable g := (hilbertSchmidtEnergy_ne_top_iff_summable A).mp hA
  have hsq : ∀ k : ℕ, (A - truncOp A k).hilbertSchmidtNorm ^ 2 =
      (∑' t : ℕ, g t) - ∑ t ∈ Finset.range k, g t := by
    intro k
    rw [ContinuousLinearMap.sq_hilbertSchmidtNorm _ (l2Basis p),
      hilbertSchmidtEnergy_eq_tsum_ofReal,
      toReal_tsum_ofReal fun t ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
    have hterm : ∀ t : ℕ,
        (∑ q : Fin p, ‖(A - truncOp A k) (l2Basis p (t, q))‖ ^ 2) =
          if t < k then 0 else g t := by
      intro t
      simp only [sub_apply, truncOp_apply_l2Basis]
      split_ifs <;> simp [g]
    simp_rw [hterm]
    let h : ℕ → ℝ := fun t ↦ if t < k then 0 else g t
    have hh_sum : Summable h :=
      hg_sum.of_nonneg_of_le (fun t ↦ by dsimp [h]; split_ifs <;> positivity)
        (fun t ↦ by dsimp [h]; split_ifs; exacts [hg_nonneg t, le_rfl])
    have h1 := hh_sum.sum_add_tsum_nat_add k
    have h2 := hg_sum.sum_add_tsum_nat_add k
    have hzero : ∑ t ∈ Finset.range k, h t = 0 :=
      Finset.sum_eq_zero fun t ht ↦ ite_eq_left (Finset.mem_range.mp ht)
    have hshift : (fun t : ℕ ↦ h (t + k)) = fun t : ℕ ↦ g (t + k) := by
      ext t; simp [h]
    rw [hzero, zero_add, hshift] at h1
    change ∑' t : ℕ, h t = _
    linarith
  have htend_sq : Tendsto (fun k ↦ (A - truncOp A k).hilbertSchmidtNorm ^ 2) atTop (𝓝 0) := by
    simp_rw [hsq]
    rw [← sub_self (∑' t : ℕ, g t)]
    exact tendsto_const_nhds.sub hg_sum.hasSum.tendsto_sum_nat
  have htend_sqrt : Tendsto (fun k ↦ √((A - truncOp A k).hilbertSchmidtNorm ^ 2))
      atTop (𝓝 (√0)) := (Real.continuous_sqrt.tendsto 0).comp htend_sq
  simpa only [Real.sqrt_zero,
    Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)] using htend_sqrt

/-- Finite-horizon partial sum `∑ t < k, ∑ q, z t q ω • A (l2Basis p (t, q))`. -/
noncomputable def partialSum {Ω : Type*} {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (z : ℕ → Fin p → Ω → ℝ) (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  ∑ t ∈ Finset.range k, ∑ q : Fin p, z t q ω • A (l2Basis p (t, q))

/-- Definitional unfolding of `partialSum`. -/
lemma partialSum_def {Ω : Type*} {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (z : ℕ → Fin p → Ω → ℝ) (k : ℕ) (ω : Ω) :
    partialSum A z k ω =
      ∑ t ∈ Finset.range k, ∑ q : Fin p, z t q ω • A (l2Basis p (t, q)) := by
  rfl

/-- The `0`-th partial sum vanishes identically. -/
@[simp]
lemma partialSum_zero {Ω : Type*} {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (z : ℕ → Fin p → Ω → ℝ) (ω : Ω) :
    partialSum A z 0 ω = 0 := by
  simp [partialSum_def]

/-- Successor recurrence for `partialSum`. -/
lemma partialSum_succ {Ω : Type*} {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (z : ℕ → Fin p → Ω → ℝ) (k : ℕ) (ω : Ω) :
    partialSum A z (k + 1) ω =
      partialSum A z k ω + ∑ q : Fin p, z k q ω • A (l2Basis p (k, q)) := by
  simp [partialSum_def, Finset.sum_range_succ]

/-- Semi-infinite extension `lim_{k → ∞} partialSum A z k ω` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def semiInfiniteExt {Ω : Type*} {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (z : ℕ → Fin p → Ω → ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  limUnder atTop (fun k ↦ partialSum A z k ω)

/-- Definitional unfolding of `semiInfiniteExt`. -/
lemma semiInfiniteExt_def {Ω : Type*} {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (z : ℕ → Fin p → Ω → ℝ) (ω : Ω) :
    semiInfiniteExt A z ω = limUnder atTop (fun k ↦ partialSum A z k ω) := by
  rfl

/-- On any deterministic sequence `x : L2Seq p`, `semiInfiniteExt A` agrees with `A x`. -/
theorem semiInfiniteExt_of_memℓp {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d)) (x : L2Seq p) :
    semiInfiniteExt A (fun t q (_ : Unit) ↦ x t q) () = A x := by
  have hlim : Tendsto (fun k ↦ partialSum A (fun t q (_ : Unit) ↦ x t q) k ())
      atTop (𝓝 (A x)) := by
    have h1 : (fun k ↦ partialSum A (fun t q (_ : Unit) ↦ x t q) k ()) =
        fun k ↦ A (projSeq p k x) := by
      ext k i
      have hp : partialSum A (fun t q (_ : Unit) ↦ x t q) k () =
          truncOp A k x := by
        rw [partialSum_def, truncOp_apply]
      rw [hp]
      rfl
    rw [h1]
    exact (A.continuous.tendsto x).comp (tendsto_projSeq p x)
  exact hlim.limUnder_eq

private lemma memℓp_rowSeq {d_y d_e : ℕ} {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ}
    (hh : IsSquareSummableFilter h) (r : Fin d_y) :
    Memℓp (fun s : ℕ ↦ WithLp.toLp 2 (fun q : Fin d_e ↦ h s r q)) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have hbound : ∀ s : ℕ, ‖WithLp.toLp 2 (fun q : Fin d_e ↦ h s r q)‖ ^ (2 : ℝ≥0∞).toReal ≤
      ∑ r' : Fin d_y, ∑ q : Fin d_e, h s r' q ^ 2 := by
    intro s
    have hp : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
    rw [hp, Real.rpow_natCast, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (fun r' _ ↦ Finset.sum_nonneg fun q _ ↦ sq_nonneg _)
      (Finset.mem_univ r)
  exact Summable.of_nonneg_of_le (fun s ↦ by positivity) hbound
    ((isSquareSummableFilter_iff h).1 hh)

private noncomputable def filterRowSeq {d_y d_e : ℕ} {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ}
    (hh : IsSquareSummableFilter h) (r : Fin d_y) : L2Seq d_e :=
  ⟨fun s ↦ WithLp.toLp 2 (fun q ↦ h s r q), memℓp_rowSeq hh r⟩

/-- Bounded Hilbert–Schmidt linear operator `L2Seq d_e →L[ℝ] EuclideanSpace ℝ (Fin d_y)`
representing convolution with a square-summable impulse response `h`. -/
noncomputable def filterOp {d_y d_e : ℕ} {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ}
    (hh : IsSquareSummableFilter h) : L2Seq d_e →L[ℝ] EuclideanSpace ℝ (Fin d_y) :=
  (EuclideanSpace.equiv (Fin d_y) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun r : Fin d_y ↦ innerSL ℝ (filterRowSeq hh r))

/-- Coordinate evaluation of `filterOp hh` on `l2Basis d_e (s, q)`. -/
@[simp]
theorem filterOp_apply_l2Basis {d_y d_e : ℕ} {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ}
    (hh : IsSquareSummableFilter h) (s : ℕ) (q : Fin d_e) (r : Fin d_y) :
    (filterOp hh (l2Basis d_e (s, q))).ofLp r = h s r q := by
  change (innerSL ℝ (filterRowSeq hh r)) (l2Basis d_e (s, q)) = h s r q
  rw [innerSL_apply_apply, l2Basis_apply, lp.inner_single_right]
  simp [filterRowSeq, EuclideanSpace.inner_single_right]

/-- `filterOp hh` has finite Hilbert–Schmidt energy. -/
theorem filterOp_hilbertSchmidtEnergy_ne_top {d_y d_e : ℕ}
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h) :
    (filterOp hh).hilbertSchmidtEnergy (l2Basis d_e) ≠ ⊤ := by
  rw [hilbertSchmidtEnergy_ne_top_iff_summable]
  have hterm : ∀ s : ℕ, (∑ q : Fin d_e, ‖filterOp hh (l2Basis d_e (s, q))‖ ^ 2) =
      ∑ r : Fin d_y, ∑ q : Fin d_e, h s r q ^ 2 := by
    intro s
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, filterOp_apply_l2Basis]
  simp_rw [hterm]
  exact (isSquareSummableFilter_iff h).1 hh

/-- Squared Hilbert–Schmidt norm of `filterOp hh`. -/
theorem sq_hilbertSchmidtNorm_filterOp {d_y d_e : ℕ}
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h) :
    (filterOp hh).hilbertSchmidtNorm ^ 2 =
      ∑' s : ℕ, ∑ r : Fin d_y, ∑ q : Fin d_e, h s r q ^ 2 := by
  rw [sq_hilbertSchmidtNorm_eq_tsum]
  refine tsum_congr fun s ↦ Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, filterOp_apply_l2Basis]

/-- Coordinate evaluation of `partialSum (filterOp hh)` on shifted innovations. -/
theorem partialSum_filterOp_apply {Ω : Type*} {d_u d_y d_e : ℕ}
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ) (i : Fin d_u) (t : ℤ) (M : ℕ) (ω : Ω) (r : Fin d_y) :
    (partialSum (filterOp hh) (fun s q ω' ↦ e i (t - (s : ℤ)) q ω') M ω).ofLp r =
      ∑ s ∈ Finset.range M, (h s).mulVec (fun q ↦ e i (t - (s : ℤ)) q ω) r := by
  rw [partialSum_def, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, filterOp_apply_l2Basis,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

end SequenceSpace

/-! ### 2. Well-posedness of `semiInfiniteExt` and `L²` convergence -/

section WellPosedness

/-- Grouping an independent family indexed by `ℕ × Fin p` into an independent sequence of random
vectors in `Fin p → ℝ`. -/
theorem iIndepFun_time_of_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {z : ℕ → Fin p → Ω → ℝ}
    (hmeas : ∀ t q, AEMeasurable (z t q) P)
    (hind : iIndepFun (fun idx : ℕ × Fin p ↦ fun ω ↦ z idx.1 idx.2 ω) P) :
    iIndepFun (fun t ω ↦ fun q : Fin p ↦ z t q ω) P := by
  classical
  let z' : ℕ → Fin p → Ω → ℝ := fun t q ↦ (hmeas t q).mk (z t q)
  have hmz' : ∀ t q, Measurable (z' t q) := fun t q ↦ (hmeas t q).measurable_mk
  have hae : ∀ t q, z t q =ᵐ[P] z' t q := fun t q ↦ (hmeas t q).ae_eq_mk
  have hind' : iIndepFun (fun idx : ℕ × Fin p ↦ fun ω ↦ z' idx.1 idx.2 ω) P :=
    hind.congr fun idx ↦ hae idx.1 idx.2
  have hres : iIndepFun (fun t ω ↦ fun q : Fin p ↦ z' t q ω) P := by
    let π : ℕ → Set (Set Ω) := fun t ↦
      {s : Set Ω | ∃ u : Fin p → Set ℝ, (∀ q, MeasurableSet (u q)) ∧
        s = ⋂ q : Fin p, z' t q ⁻¹' u q}
    have hπ_pi : ∀ t, IsPiSystem (π t) := by
      intro t s₁ hs₁ s₂ hs₂ _
      rcases hs₁ with ⟨u₁, hu₁, rfl⟩
      rcases hs₂ with ⟨u₂, hu₂, rfl⟩
      refine ⟨fun q ↦ u₁ q ∩ u₂ q, fun q ↦ (hu₁ q).inter (hu₂ q), ?_⟩
      ext ω; simp [forall_and]
    have hπ_gen : ∀ t, (MeasurableSpace.pi.comap (fun ω (q : Fin p) ↦ z' t q ω)) =
        MeasurableSpace.generateFrom (π t) := by
      intro t
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
      · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
        refine iSup_le fun q ↦ ?_
        rw [MeasurableSpace.comap_comp]
        refine MeasurableSpace.comap_le_iff_le_map.2 fun A hA ↦ ?_
        refine MeasurableSpace.measurableSet_generateFrom ⟨fun r ↦ if r = q then A else Set.univ,
          fun r ↦ by dsimp only; split_ifs <;> simp [hA], ?_⟩
        ext ω; simp
      · rintro s ⟨u, hu, rfl⟩
        exact MeasurableSet.iInter fun q ↦
          ⟨(fun x : Fin p → ℝ ↦ x q) ⁻¹' u q, (measurable_pi_apply q) (hu q), rfl⟩
    refine iIndepSets.iIndep (fun t ↦ (measurable_pi_iff.2 (hmz' t)).comap_le) π hπ_pi hπ_gen
      fun S f hf ↦ ae_of_all _ fun _ ↦ ?_
    let u (t : ℕ) : Fin p → Set ℝ :=
      if ht : t ∈ S then (hf t ht).choose else fun _ ↦ Set.univ
    have hu : ∀ t q, MeasurableSet (u t q) := fun t q ↦ by
      dsimp only [u]; split_ifs with ht
      · exact (hf t ht).choose_spec.1 q
      · exact MeasurableSet.univ
    have hf_eq : ∀ t ∈ S, f t = ⋂ q : Fin p, z' t q ⁻¹' u t q := fun t ht ↦ by
      dsimp only [u]; split_ifs; exact (hf t ht).choose_spec.2
    have hinter : (⋂ t ∈ S, f t) =
        ⋂ idx ∈ S ×ˢ (Finset.univ : Finset (Fin p)), z' idx.1 idx.2 ⁻¹' u idx.1 idx.2 := by
      ext ω
      simp only [Set.mem_iInter, Finset.mem_product, Finset.mem_univ, and_true]
      constructor
      · intro h idx hidx
        have h1 := h idx.1 hidx
        rw [hf_eq idx.1 hidx] at h1
        exact (Set.mem_iInter.1 h1) idx.2
      · intro h t ht
        rw [hf_eq t ht]
        exact Set.mem_iInter.2 fun q ↦ h (t, q) ht
    have hprod_all := hind'.measure_inter_preimage_eq_mul (S ×ˢ Finset.univ)
      (sets := fun idx ↦ u idx.1 idx.2) (fun idx _ ↦ hu idx.1 idx.2)
    change P (⋂ t ∈ S, f t) = ∏ t ∈ S, P (f t)
    rw [hinter, hprod_all, Finset.prod_product]
    refine Finset.prod_congr rfl fun t ht ↦ ?_
    have hprod_t := hind'.measure_inter_preimage_eq_mul ({t} ×ˢ Finset.univ)
      (sets := fun idx ↦ u idx.1 idx.2) (fun idx _ ↦ hu idx.1 idx.2)
    have ht_eq : (⋂ idx ∈ ({t} : Finset ℕ) ×ˢ (Finset.univ : Finset (Fin p)),
        z' idx.1 idx.2 ⁻¹' u idx.1 idx.2) = f t := by
      ext ω
      simp only [Set.mem_iInter, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
        and_true, hf_eq t ht]
      exact ⟨fun h q ↦ h (t, q) rfl, fun h idx hidx ↦ by rw [hidx]; exact h idx.2⟩
    rw [ht_eq, Finset.prod_product, Finset.prod_singleton] at hprod_t
    exact hprod_t.symm
  refine hres.congr fun t ↦ ?_
  filter_upwards [ae_all_iff.2 fun q ↦ (hae t q).symm] with ω hω
  ext q; exact hω q

private noncomputable def incVec {Ω : Type*} {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (z : ℕ → Fin p → Ω → ℝ) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  ∑ q : Fin p, z t q ω • A (l2Basis p (t, q))

private lemma partialSum_sub_eq_sum_incVec {Ω : Type*} {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (z : ℕ → Fin p → Ω → ℝ) {m n : ℕ} (hmn : m ≤ n) (ω : Ω) :
    partialSum A z n ω - partialSum A z m ω = ∑ t ∈ Finset.Ico m n, incVec A z t ω := by
  simp only [partialSum_def, incVec]
  rw [← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left]

private lemma memLp_incVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p d : ℕ} (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    {z : ℕ → Fin p → Ω → ℝ} (hz : ∀ t q, MemLp (z t q) 2 P) (t : ℕ) :
    MemLp (incVec A z t) 2 P := by
  have hsum : incVec A z t = ∑ q : Fin p, fun ω ↦ z t q ω • A (l2Basis p (t, q)) := by
    ext ω i
    rw [incVec, Finset.sum_apply]
  rw [hsum]
  refine memLp_finsetSum' Finset.univ fun q _ ↦ ?_
  exact ((hz t q).norm.const_smul ‖A (l2Basis p (t, q))‖).mono'
    ((hz t q).aestronglyMeasurable.smul_const _)
    (ae_of_all _ fun ω ↦ by simp [norm_smul, mul_comm])

private lemma memLp_partialSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p d : ℕ} (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    {z : ℕ → Fin p → Ω → ℝ} (hz : ∀ t q, MemLp (z t q) 2 P) (k : ℕ) :
    MemLp (partialSum A z k) 2 P := by
  have hsum : partialSum A z k = ∑ t ∈ Finset.range k, incVec A z t := by
    ext ω
    simp only [partialSum_def, incVec, Finset.sum_apply]
  rw [hsum]
  exact memLp_finsetSum' (Finset.range k) fun t _ ↦ memLp_incVec A hz t

private lemma integral_incVec_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {p d : ℕ} (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    {z : ℕ → Fin p → Ω → ℝ} (hz : ∀ t q, MemLp (z t q) 2 P)
    (hmean : ∀ t q, ∫ ω, z t q ω ∂P = 0) (t : ℕ) :
    ∫ ω, incVec A z t ω ∂P = 0 := by
  simp only [incVec]
  rw [integral_finsetSum Finset.univ fun q _ ↦
    ((hz t q).integrable one_le_two).smul_const _]
  exact Finset.sum_eq_zero fun q _ ↦ by
    rw [integral_smul_const, hmean t q, zero_smul]

private lemma integral_partialSum_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {p d : ℕ} (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    {z : ℕ → Fin p → Ω → ℝ} (hz : ∀ t q, MemLp (z t q) 2 P)
    (hmean : ∀ t q, ∫ ω, z t q ω ∂P = 0) (k : ℕ) :
    ∫ ω, partialSum A z k ω ∂P = 0 := by
  have hsum : ∀ ω, partialSum A z k ω = ∑ t ∈ Finset.range k, incVec A z t ω := fun _ ↦ rfl
  simp_rw [hsum]
  rw [integral_finsetSum (Finset.range k) fun t _ ↦
    (memLp_incVec A hz t).integrable one_le_two]
  exact Finset.sum_eq_zero fun t _ ↦ integral_incVec_eq_zero A hz hmean t

private lemma integral_sq_norm_sum_incVec_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    {z : ℕ → Fin p → Ω → ℝ} (hz : ∀ t q, MemLp (z t q) 2 P)
    (hind : iIndepFun (fun t ω ↦ fun q : Fin p ↦ z t q ω) P)
    (hmean : ∀ t q, ∫ ω, z t q ω ∂P = 0) (s : Finset ℕ) :
    ∫ ω, ‖∑ t ∈ s, incVec A z t ω‖ ^ 2 ∂P = ∑ t ∈ s, ∫ ω, ‖incVec A z t ω‖ ^ 2 ∂P := by
  let φ : ℕ → Fin d → (Fin p → ℝ) → ℝ := fun t i v ↦
    ∑ q : Fin p, v q * (A (l2Basis p (t, q))).ofLp i
  have hφ_cont : ∀ t i, Continuous (φ t i) := fun t i ↦ by fun_prop
  have hcoord : ∀ t i ω, (incVec A z t ω).ofLp i = φ t i (fun q ↦ z t q ω) := fun t i ω ↦ by
    simp only [incVec, φ, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul]
  have hmem_coord : ∀ t i, MemLp (fun ω ↦ (incVec A z t ω).ofLp i) 2 P := fun t i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (memLp_incVec A hz t)
  have hint_coord_zero : ∀ t i, ∫ ω, (incVec A z t ω).ofLp i ∂P = 0 := fun t i ↦ by
    simp_rw [hcoord, φ]
    rw [integral_finsetSum Finset.univ fun q _ ↦
      ((hz t q).integrable one_le_two).mul_const _]
    exact Finset.sum_eq_zero fun q _ ↦ by
      rw [integral_mul_const, hmean t q, zero_mul]
  have hind_coord : ∀ {t₁ t₂ : ℕ} (hne : t₁ ≠ t₂) (i : Fin d),
      IndepFun (fun ω ↦ (incVec A z t₁ ω).ofLp i) (fun ω ↦ (incVec A z t₂ ω).ofLp i) P := by
    intro t₁ t₂ hne i
    simp_rw [hcoord]
    exact (hind.indepFun hne).comp (hφ_cont t₁ i).measurable (hφ_cont t₂ i).measurable
  have hsq_sum : ∀ i : Fin d,
      ∫ ω, (∑ t ∈ s, (incVec A z t ω).ofLp i) ^ 2 ∂P =
        ∑ t ∈ s, ∫ ω, ((incVec A z t ω).ofLp i) ^ 2 ∂P := by
    intro i
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [integral_finsetSum
      (f := fun t₁ ω ↦ ∑ t₂ ∈ s, (incVec A z t₁ ω).ofLp i * (incVec A z t₂ ω).ofLp i)
      s fun t₁ _ ↦ integrable_finsetSum s fun t₂ _ ↦
        (hmem_coord t₁ i).integrable_mul (hmem_coord t₂ i)]
    refine Finset.sum_congr rfl fun t₁ ht₁ ↦ ?_
    rw [integral_finsetSum
      (f := fun t₂ ω ↦ (incVec A z t₁ ω).ofLp i * (incVec A z t₂ ω).ofLp i)
      s fun t₂ _ ↦ (hmem_coord t₁ i).integrable_mul (hmem_coord t₂ i),
      Finset.sum_eq_single t₁]
    · intro t₂ _ ht₂₁
      rw [(hind_coord ht₂₁.symm i).integral_fun_mul_eq_mul_integral
        (hmem_coord t₁ i).aestronglyMeasurable (hmem_coord t₂ i).aestronglyMeasurable,
        hint_coord_zero t₁ i, zero_mul]
    · intro h
      exact absurd ht₁ h
  have hnorm_eq : ∀ ω, ‖∑ t ∈ s, incVec A z t ω‖ ^ 2 =
      ∑ i : Fin d, (∑ t ∈ s, (incVec A z t ω).ofLp i) ^ 2 := fun ω ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, WithLp.ofLp_sum, Finset.sum_apply]
  have hnorm_t : ∀ t ω, ‖incVec A z t ω‖ ^ 2 =
      ∑ i : Fin d, ((incVec A z t ω).ofLp i) ^ 2 := fun t ω ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm_eq, hnorm_t]
  rw [integral_finsetSum Finset.univ fun i _ ↦ by
    have hs_mem : MemLp (fun ω ↦ ∑ t ∈ s, (incVec A z t ω).ofLp i) 2 P :=
      memLp_finsetSum s fun t _ ↦ hmem_coord t i
    exact hs_mem.integrable_sq]
  simp_rw [hsq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hmem_coord t i).integrable_sq]

private lemma integral_sq_norm_incVec_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p d : ℕ} (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    {z : ℕ → Fin p → Ω → ℝ} (hz : ∀ t q, MemLp (z t q) 2 P)
    {C : ℝ} (hC : ∀ t q, ∫ ω, z t q ω ^ 2 ∂P ≤ C) (t : ℕ) :
    ∫ ω, ‖incVec A z t ω‖ ^ 2 ∂P ≤
      ((p : ℝ) * C) * ∑ q : Fin p, ‖A (l2Basis p (t, q))‖ ^ 2 := by
  have hpt : ∀ ω, ‖incVec A z t ω‖ ^ 2 ≤
      (∑ q : Fin p, z t q ω ^ 2) * ∑ q : Fin p, ‖A (l2Basis p (t, q))‖ ^ 2 := by
    intro ω
    have hnorm : ‖incVec A z t ω‖ ≤ ∑ q : Fin p, |z t q ω| * ‖A (l2Basis p (t, q))‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
    have hsq1 : ‖incVec A z t ω‖ ^ 2 ≤
        (∑ q : Fin p, |z t q ω| * ‖A (l2Basis p (t, q))‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p))
      (fun q ↦ |z t q ω|) (fun q ↦ ‖A (l2Basis p (t, q))‖)
    simp_rw [sq_abs] at hcs
    exact hsq1.trans hcs
  have hint_lhs : Integrable (fun ω ↦ ‖incVec A z t ω‖ ^ 2) P :=
    (memLp_incVec A hz t).norm.integrable_sq
  have hint_rhs : Integrable (fun ω ↦ ∑ q : Fin p, z t q ω ^ 2) P :=
    integrable_finsetSum Finset.univ fun q _ ↦ (hz t q).integrable_sq
  calc ∫ ω, ‖incVec A z t ω‖ ^ 2 ∂P
      ≤ ∫ ω, (∑ q : Fin p, z t q ω ^ 2) * ∑ q : Fin p, ‖A (l2Basis p (t, q))‖ ^ 2 ∂P :=
        integral_mono hint_lhs (hint_rhs.mul_const _) hpt
    _ = (∫ ω, ∑ q : Fin p, z t q ω ^ 2 ∂P) * ∑ q : Fin p, ‖A (l2Basis p (t, q))‖ ^ 2 :=
        integral_mul_const _ _
    _ = (∑ q : Fin p, ∫ ω, z t q ω ^ 2 ∂P) * ∑ q : Fin p, ‖A (l2Basis p (t, q))‖ ^ 2 := by
        rw [integral_finsetSum Finset.univ fun q _ ↦ (hz t q).integrable_sq]
    _ ≤ ((p : ℝ) * C) * ∑ q : Fin p, ‖A (l2Basis p (t, q))‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        calc ∑ q : Fin p, ∫ ω, z t q ω ^ 2 ∂P
            ≤ ∑ _q : Fin p, C := Finset.sum_le_sum fun q _ ↦ hC t q
          _ = (p : ℝ) * C := by simp [Finset.sum_const, Finset.card_univ]

private lemma integral_sq_norm_partialSum_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hA : A.hilbertSchmidtEnergy (l2Basis p) ≠ ⊤)
    {z : ℕ → Fin p → Ω → ℝ} (hz : ∀ t q, MemLp (z t q) 2 P)
    (hind : iIndepFun (fun t ω ↦ fun q : Fin p ↦ z t q ω) P)
    (hmean : ∀ t q, ∫ ω, z t q ω ∂P = 0)
    {C : ℝ} (hC_nonneg : 0 ≤ C) (hC : ∀ t q, ∫ ω, z t q ω ^ 2 ∂P ≤ C)
    {m k : ℕ} (hmk : m ≤ k) :
    ∫ ω, ‖partialSum A z k ω - partialSum A z m ω‖ ^ 2 ∂P ≤
      ((p : ℝ) * C) * ∑' t : ℕ, ∑ q : Fin p, ‖A (l2Basis p (t + m, q))‖ ^ 2 := by
  have hsum_hs : Summable fun t : ℕ ↦ ∑ q : Fin p, ‖A (l2Basis p (t, q))‖ ^ 2 :=
    (hilbertSchmidtEnergy_ne_top_iff_summable A).1 hA
  have hsum_shift : Summable fun t : ℕ ↦ ∑ q : Fin p, ‖A (l2Basis p (t + m, q))‖ ^ 2 :=
    (summable_nat_add_iff m).2 hsum_hs
  simp_rw [partialSum_sub_eq_sum_incVec A z hmk]
  rw [integral_sq_norm_sum_incVec_eq A hz hind hmean]
  calc ∑ t ∈ Finset.Ico m k, ∫ ω, ‖incVec A z t ω‖ ^ 2 ∂P
      ≤ ∑ t ∈ Finset.Ico m k, ((p : ℝ) * C) * ∑ q : Fin p, ‖A (l2Basis p (t, q))‖ ^ 2 :=
        Finset.sum_le_sum fun t _ ↦ integral_sq_norm_incVec_le A hz hC t
    _ = ((p : ℝ) * C) * ∑ t ∈ Finset.Ico m k, ∑ q : Fin p, ‖A (l2Basis p (t, q))‖ ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ ((p : ℝ) * C) * ∑' t : ℕ, ∑ q : Fin p, ‖A (l2Basis p (t + m, q))‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg p) hC_nonneg)
        have hIco : Finset.Ico m k = (Finset.range (k - m)).image (· + m) := by
          ext t
          simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨ht1, ht2⟩
            exact ⟨t - m, by omega, by omega⟩
          · rintro ⟨s, hs, rfl⟩
            omega
        rw [hIco, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
        exact hsum_shift.sum_le_tsum (Finset.range (k - m)) fun t _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Well-posedness of `semiInfiniteExt`** (`\label{lem:well_posed}`): for any Hilbert–Schmidt
operator `A` and independent zero-mean innovations `z_t ∈ ℝ^p` with uniformly bounded second
moments, `partialSum A z k ω` converges almost surely to `semiInfiniteExt A z ω`. -/
theorem ae_tendsto_partialSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hA : A.hilbertSchmidtEnergy (l2Basis p) ≠ ⊤)
    {z : ℕ → Fin p → Ω → ℝ}
    (hz : ∀ t q, MemLp (z t q) 2 P)
    (hind : iIndepFun (fun t ω ↦ fun q : Fin p ↦ z t q ω) P)
    (hmean : ∀ t q, ∫ ω, z t q ω ∂P = 0)
    {C : ℝ} (hC_nonneg : 0 ≤ C) (hC : ∀ t q, ∫ ω, z t q ω ^ 2 ∂P ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ partialSum A z k ω) atTop (𝓝 (semiInfiniteExt A z ω)) := by
  let z' : ℕ → Fin p → Ω → ℝ := fun t q ↦ (hz t q).aemeasurable.mk (z t q)
  have hmz' : ∀ t q, Measurable (z' t q) := fun t q ↦ (hz t q).aemeasurable.measurable_mk
  have hae_z : ∀ t q, z t q =ᵐ[P] z' t q := fun t q ↦ (hz t q).aemeasurable.ae_eq_mk
  have hz' : ∀ t q, MemLp (z' t q) 2 P := fun t q ↦ (hz t q).ae_eq (hae_z t q)
  have hind' : iIndepFun (fun t ω ↦ fun q : Fin p ↦ z' t q ω) P := by
    refine hind.congr fun t ↦ ?_
    filter_upwards [ae_all_iff.2 fun q ↦ hae_z t q] with ω hω
    ext q; exact hω q
  have hmean' : ∀ t q, ∫ ω, z' t q ω ∂P = 0 := fun t q ↦ by
    rw [← integral_congr_ae (hae_z t q), hmean t q]
  have hC' : ∀ t q, ∫ ω, z' t q ω ^ 2 ∂P ≤ C := fun t q ↦ by
    have hsq_ae : (fun ω ↦ z t q ω ^ 2) =ᵐ[P] fun ω ↦ z' t q ω ^ 2 :=
      (hae_z t q).mono fun ω hω ↦ by dsimp only; rw [hω]
    rw [← integral_congr_ae hsq_ae]
    exact hC t q
  let Z' : ℕ → Ω → (Fin p → ℝ) := fun t ω q ↦ z' t q ω
  have hZ'_meas : ∀ t, Measurable (Z' t) := fun t ↦ measurable_pi_iff.2 (hmz' t)
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    { seq := fun k ↦ TauCeti.Probability.blockSigma Z' (Set.Iio k)
      mono' := fun _ _ hmn ↦ TauCeti.Probability.blockSigma_mono
        fun _ ht ↦ lt_of_lt_of_le ht hmn
      le' := fun _ ↦ TauCeti.Probability.blockSigma_le _ fun t _ ↦ hZ'_meas t }
  have hae_coord : ∀ i : Fin d,
      ∀ᵐ ω ∂P, ∃ c : ℝ, Tendsto (fun k ↦ (partialSum A z' k ω).ofLp i) atTop (𝓝 c) := by
    intro i
    let X : ℕ → Ω → ℝ := fun k ω ↦ (partialSum A z' k ω).ofLp i
    have hX_adapt : StronglyAdapted ℱ X := by
      intro k
      have hX_eq : X k = fun ω ↦
          ∑ t ∈ Finset.range k, ∑ q : Fin p, z' t q ω * (A (l2Basis p (t, q))).ofLp i := by
        ext ω
        simp only [X, partialSum_def, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul]
      have hm : Measurable[ℱ k] (X k) := by
        rw [hX_eq]
        refine Finset.measurable_sum (Finset.range k) fun t ht ↦
          Finset.measurable_sum Finset.univ fun q _ ↦ ?_
        exact ((measurable_pi_apply q).comp
          (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z')
            (Set.mem_Iio.2 (Finset.mem_range.1 ht)))).mul_const _
      exact hm.stronglyMeasurable
    have hX_mart : Martingale X ℱ P := by
      refine martingale_of_condExp_sub_eq_zero_nat hX_adapt (fun k ↦ ?_) fun k ↦ ?_
      · have hm : MemLp (X k) 2 P :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (memLp_partialSum A hz' k)
        exact hm.integrable one_le_two
      · have hdiff : X (k + 1) - X k = fun ω ↦ (incVec A z' k ω).ofLp i := by
          ext ω
          simp [X, partialSum_succ, incVec]
        rw [hdiff]
        have hdisj : Disjoint ({k} : Set ℕ) (Set.Iio k) :=
          Set.disjoint_singleton_left.2 (lt_irrefl k)
        have hind_σ : Indep (TauCeti.Probability.blockSigma Z' {k}) (ℱ k) P :=
          TauCeti.Probability.indep_blockSigma_of_disjoint hind' hZ'_meas hdisj
        have hm1 : StronglyMeasurable[TauCeti.Probability.blockSigma Z' {k}]
            (fun ω ↦ (incVec A z' k ω).ofLp i) := by
          have hinc_eq : (fun ω ↦ (incVec A z' k ω).ofLp i) = fun ω ↦
              ∑ q : Fin p, z' k q ω * (A (l2Basis p (k, q))).ofLp i := by
            ext ω
            simp only [incVec, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
              Pi.smul_apply, smul_eq_mul]
          have hmeas1 : Measurable[TauCeti.Probability.blockSigma Z' {k}]
              (fun ω ↦ (incVec A z' k ω).ofLp i) := by
            rw [hinc_eq]
            refine Finset.measurable_sum Finset.univ fun q _ ↦ ?_
            exact ((measurable_pi_apply q).comp
              (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z')
                (Set.mem_singleton k))).mul_const _
          exact hmeas1.stronglyMeasurable
        have hce := condExp_indep_eq
          (TauCeti.Probability.blockSigma_le _ fun t _ ↦ hZ'_meas t) (ℱ.le k) hm1 hind_σ
        refine hce.trans (ae_of_all _ fun _ ↦ ?_)
        have hint0 : ∫ ω, (incVec A z' k ω).ofLp i ∂P = 0 := by
          have h0 := integral_incVec_eq_zero A hz' hmean' k
          change ∫ ω, EuclideanSpace.proj (𝕜 := ℝ) i (incVec A z' k ω) ∂P = 0
          rw [(EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
            ((memLp_incVec A hz' k).integrable one_le_two), h0, map_zero]
        rw [hint0]; rfl
    have hsum_hs : Summable fun t : ℕ ↦ ∑ q : Fin p, ‖A (l2Basis p (t, q))‖ ^ 2 :=
      (hilbertSchmidtEnergy_ne_top_iff_summable A).1 hA
    let R : ℝ≥0 := ⟨√(((p : ℝ) * C) * ∑' t : ℕ, ∑ q : Fin p, ‖A (l2Basis p (t, q))‖ ^ 2),
      Real.sqrt_nonneg _⟩
    have hbdd : ∀ k : ℕ, eLpNorm (X k) 1 P ≤ (R : ℝ≥0∞) := by
      intro k
      have hX_mem : MemLp (X k) 2 P :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (memLp_partialSum A hz' k)
      have h12 : eLpNorm (X k) 1 P ≤ eLpNorm (X k) 2 P :=
        eLpNorm_le_eLpNorm_of_exponent_le one_le_two
      have hmono : eLpNorm (X k) 2 P ≤ eLpNorm (partialSum A z' k) 2 P :=
        eLpNorm_mono hX_mem.aestronglyMeasurable fun ω ↦ PiLp.norm_apply_le (partialSum A z' k ω) i
      have hps_sq : eLpNorm (partialSum A z' k) 2 P ^ (2 : ℝ) ≤ (R : ℝ≥0∞) ^ (2 : ℝ) := by
        have hp_mem := memLp_partialSum A hz' k
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            hp_mem.aestronglyMeasurable,
          ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),
          ENNReal.rpow_one]
        have hlint_eq : ∫⁻ ω, ‖partialSum A z' k ω‖ₑ ^ (2 : ℝ) ∂P =
            ENNReal.ofReal (∫ ω, ‖partialSum A z' k ω‖ ^ 2 ∂P) := by
          rw [ofReal_integral_eq_lintegral_ofReal hp_mem.norm.integrable_sq
            (ae_of_all _ fun _ ↦ sq_nonneg _)]
          refine lintegral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          dsimp only
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
            Real.rpow_two]
        rw [hlint_eq]
        have hint_le : ∫ ω, ‖partialSum A z' k ω‖ ^ 2 ∂P ≤ (R : ℝ) ^ 2 := by
          have hsub := integral_sq_norm_partialSum_sub_le A hA hz' hind' hmean' hC_nonneg hC'
            (Nat.zero_le k)
          simp only [partialSum_zero, sub_zero, add_zero] at hsub
          refine hsub.trans_eq ?_
          have hR : (R : ℝ) =
              √(((p : ℝ) * C) * ∑' t : ℕ, ∑ q : Fin p, ‖A (l2Basis p (t, q))‖ ^ 2) := rfl
          rw [hR, Real.sq_sqrt (mul_nonneg (mul_nonneg (Nat.cast_nonneg p) hC_nonneg)
            (tsum_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
        calc ENNReal.ofReal (∫ ω, ‖partialSum A z' k ω‖ ^ 2 ∂P)
            ≤ ENNReal.ofReal ((R : ℝ) ^ 2) := ENNReal.ofReal_le_ofReal hint_le
          _ = (R : ℝ≥0∞) ^ (2 : ℝ) := by
            rw [← ENNReal.ofReal_coe_nnreal,
              ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg R) (by norm_num), Real.rpow_two]
      have hps : eLpNorm (partialSum A z' k) 2 P ≤ (R : ℝ≥0∞) :=
        (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1 hps_sq
      exact h12.trans (hmono.trans hps)
    exact hX_mart.submartingale.exists_ae_tendsto_of_bdd
      ((iSup_le hbdd).trans_lt ENNReal.coe_lt_top)
  have hae_z_all : ∀ᵐ ω ∂P, ∀ t q, z t q ω = z' t q ω :=
    ae_all_iff.2 fun t ↦ ae_all_iff.2 fun q ↦ hae_z t q
  have hae_vec' : ∀ᵐ ω ∂P, ∃ v : EuclideanSpace ℝ (Fin d),
      Tendsto (fun k ↦ partialSum A z' k ω) atTop (𝓝 v) := by
    filter_upwards [ae_all_iff.2 hae_coord] with ω hω
    let v : EuclideanSpace ℝ (Fin d) :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ (hω i).choose)
    refine ⟨v, ?_⟩
    have hv_tend : Tendsto (fun k ↦ (EuclideanSpace.equiv (Fin d) ℝ) (partialSum A z' k ω))
        atTop (𝓝 (fun i ↦ (hω i).choose)) :=
      tendsto_pi_nhds.2 fun i ↦ (hω i).choose_spec
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
      ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.tendsto _).comp hv_tend
  filter_upwards [hae_z_all, hae_vec'] with ω hωz ⟨v, hv⟩
  have hps_eq : (fun k ↦ partialSum A z k ω) = fun k ↦ partialSum A z' k ω := by
    ext k i
    simp only [partialSum_def, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hωz t q]
  rw [semiInfiniteExt_def, hps_eq, hv.limUnder_eq]
  exact hv

/-- Tail $L^2$ error bound for finite-horizon partial sums `partialSum A z m`. -/
theorem eLpNorm_sub_semiInfiniteExt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hA : A.hilbertSchmidtEnergy (l2Basis p) ≠ ⊤)
    {z : ℕ → Fin p → Ω → ℝ}
    (hz : ∀ t q, MemLp (z t q) 2 P)
    (hind : iIndepFun (fun t ω ↦ fun q : Fin p ↦ z t q ω) P)
    (hmean : ∀ t q, ∫ ω, z t q ω ∂P = 0)
    {C : ℝ} (hC_nonneg : 0 ≤ C) (hC : ∀ t q, ∫ ω, z t q ω ^ 2 ∂P ≤ C)
    (m : ℕ) :
    eLpNorm (fun ω ↦ partialSum A z m ω - semiInfiniteExt A z ω) 2 P ^ (2 : ℝ) ≤
      ENNReal.ofReal (((p : ℝ) * C) * ∑' t : ℕ, ∑ q : Fin p, ‖A (l2Basis p (t + m, q))‖ ^ 2) := by
  have hae_lim := ae_tendsto_partialSum A hA hz hind hmean hC_nonneg hC
  have hasm_ext : AEStronglyMeasurable (semiInfiniteExt A z) P :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ (memLp_partialSum A hz k).aestronglyMeasurable) hae_lim
  have hasm_diff : AEStronglyMeasurable (fun ω ↦ partialSum A z m ω - semiInfiniteExt A z ω) P :=
    (memLp_partialSum A hz m).aestronglyMeasurable.sub hasm_ext
  let R_m : ℝ := ((p : ℝ) * C) * ∑' t : ℕ, ∑ q : Fin p, ‖A (l2Basis p (t + m, q))‖ ^ 2
  let F : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ ENNReal.ofReal (‖partialSum A z m ω - partialSum A z k ω‖ ^ 2)
  let G : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (‖partialSum A z m ω - semiInfiniteExt A z ω‖ ^ 2)
  have hF_meas : ∀ k : ℕ, AEMeasurable (F k) P := fun k ↦ by
    have hm := ((memLp_partialSum A hz m).sub (memLp_partialSum A hz k)).aestronglyMeasurable
    exact (hm.norm.pow 2).aemeasurable.ennreal_ofReal
  have hae_liminf : ∀ᵐ ω ∂P, G ω = Filter.liminf (fun k ↦ F k ω) atTop := by
    filter_upwards [hae_lim] with ω hω
    have htend : Tendsto (fun k ↦ F k ω) atTop (𝓝 (G ω)) := by
      have hsub : Tendsto (fun k ↦ partialSum A z m ω - partialSum A z k ω) atTop
          (𝓝 (partialSum A z m ω - semiInfiniteExt A z ω)) := tendsto_const_nhds.sub hω
      exact (ENNReal.continuous_ofReal.comp ((continuous_norm.pow 2))).continuousAt.tendsto.comp
        hsub
    exact htend.liminf_eq.symm
  have hfatou : ∫⁻ ω, G ω ∂P ≤ Filter.liminf (fun k ↦ ∫⁻ ω, F k ω ∂P) atTop := by
    calc ∫⁻ ω, G ω ∂P
        = ∫⁻ ω, Filter.liminf (fun k ↦ F k ω) atTop ∂P := lintegral_congr_ae hae_liminf
      _ ≤ Filter.liminf (fun k ↦ ∫⁻ ω, F k ω ∂P) atTop := lintegral_liminf_le' hF_meas
  have hliminf_le : Filter.liminf (fun k ↦ ∫⁻ ω, F k ω ∂P) atTop ≤ ENNReal.ofReal R_m := by
    refine Filter.liminf_le_of_frequently_le' (Filter.Eventually.frequently ?_)
    rw [Filter.eventually_atTop]
    refine ⟨m, fun k hmk ↦ ?_⟩
    have hmem_diff : MemLp (fun ω ↦ partialSum A z k ω - partialSum A z m ω) 2 P :=
      (memLp_partialSum A hz k).sub (memLp_partialSum A hz m)
    have hint_sq : Integrable (fun ω ↦ ‖partialSum A z m ω - partialSum A z k ω‖ ^ 2) P := by
      simpa only [norm_sub_rev] using hmem_diff.norm.integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa only [norm_sub_rev] using
      integral_sq_norm_partialSum_sub_le A hA hz hind hmean hC_nonneg hC hmk
  have heLp : eLpNorm (fun ω ↦ partialSum A z m ω - semiInfiniteExt A z ω) 2 P ^ (2 : ℝ) =
      ∫⁻ ω, G ω ∂P := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hasm_diff,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),
      ENNReal.rpow_one]
    refine lintegral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only [G]
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  exact heLp.trans_le (hfatou.trans hliminf_le)

/-- `semiInfiniteExt A z` belongs to `L²(P)`. -/
theorem memLp_semiInfiniteExt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hA : A.hilbertSchmidtEnergy (l2Basis p) ≠ ⊤)
    {z : ℕ → Fin p → Ω → ℝ}
    (hz : ∀ t q, MemLp (z t q) 2 P)
    (hind : iIndepFun (fun t ω ↦ fun q : Fin p ↦ z t q ω) P)
    (hmean : ∀ t q, ∫ ω, z t q ω ∂P = 0)
    {C : ℝ} (hC_nonneg : 0 ≤ C) (hC : ∀ t q, ∫ ω, z t q ω ^ 2 ∂P ≤ C) :
    MemLp (semiInfiniteExt A z) 2 P := by
  have hae_lim := ae_tendsto_partialSum A hA hz hind hmean hC_nonneg hC
  have hlt : eLpNorm (semiInfiniteExt A z) 2 P < ⊤ := by
    have h0 := eLpNorm_sub_semiInfiniteExt_le A hA hz hind hmean hC_nonneg hC 0
    have heq : (fun ω ↦ partialSum A z 0 ω - semiInfiniteExt A z ω) = -semiInfiniteExt A z := by
      ext ω i; simp
    rw [heq, eLpNorm_neg] at h0
    have hsq_lt : eLpNorm (semiInfiniteExt A z) 2 P ^ (2 : ℝ) < ⊤ :=
      lt_of_le_of_lt h0 ENNReal.ofReal_lt_top
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hsq_lt
    exact lt_irrefl ⊤ hsq_lt
  exact hlt

/-- $L^2$ convergence of `partialSum A z k` to `semiInfiniteExt A z`. -/
theorem tendsto_eLpNorm_partialSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hA : A.hilbertSchmidtEnergy (l2Basis p) ≠ ⊤)
    {z : ℕ → Fin p → Ω → ℝ}
    (hz : ∀ t q, MemLp (z t q) 2 P)
    (hind : iIndepFun (fun t ω ↦ fun q : Fin p ↦ z t q ω) P)
    (hmean : ∀ t q, ∫ ω, z t q ω ∂P = 0)
    {C : ℝ} (hC_nonneg : 0 ≤ C) (hC : ∀ t q, ∫ ω, z t q ω ^ 2 ∂P ≤ C) :
    Tendsto (fun k ↦ eLpNorm (fun ω ↦ partialSum A z k ω - semiInfiniteExt A z ω) 2 P)
      atTop (𝓝 0) := by
  let g : ℕ → ℝ := fun t ↦ ∑ q : Fin p, ‖A (l2Basis p (t, q))‖ ^ 2
  have hg_sum : Summable g := (hilbertSchmidtEnergy_ne_top_iff_summable A).1 hA
  have htail : Tendsto (fun k : ℕ ↦ ∑' t : ℕ, g (t + k)) atTop (𝓝 0) := by
    have heq : ∀ k : ℕ, ∑' t : ℕ, g (t + k) = (∑' t : ℕ, g t) - ∑ t ∈ Finset.range k, g t := by
      intro k
      linarith [hg_sum.sum_add_tsum_nat_add k]
    simp_rw [heq]
    rw [← sub_self (∑' t : ℕ, g t)]
    exact tendsto_const_nhds.sub hg_sum.hasSum.tendsto_sum_nat
  have hR_tend : Tendsto (fun k : ℕ ↦
      (ENNReal.ofReal (((p : ℝ) * C) * ∑' t : ℕ, g (t + k))) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k : ℕ ↦ ((p : ℝ) * C) * ∑' t : ℕ, g (t + k)) atTop (𝓝 0) := by
      simpa only [mul_zero] using htail.const_mul ((p : ℝ) * C)
    have hofReal : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (((p : ℝ) * C) * ∑' t : ℕ, g (t + k)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.tendsto 0 |>.comp hmul
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
      (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp hofReal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR_tend
    (fun _ ↦ zero_le) (fun k ↦ ?_)
  have hle := eLpNorm_sub_semiInfiniteExt_le A hA hz hind hmean hC_nonneg hC k
  have hrpow := ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0),
    ENNReal.rpow_one] at hrpow

/-- The semi-infinite extension `semiInfiniteExt A z` has zero expectation. -/
theorem integral_semiInfiniteExt_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hA : A.hilbertSchmidtEnergy (l2Basis p) ≠ ⊤)
    {z : ℕ → Fin p → Ω → ℝ}
    (hz : ∀ t q, MemLp (z t q) 2 P)
    (hind : iIndepFun (fun t ω ↦ fun q : Fin p ↦ z t q ω) P)
    (hmean : ∀ t q, ∫ ω, z t q ω ∂P = 0)
    {C : ℝ} (hC_nonneg : 0 ≤ C) (hC : ∀ t q, ∫ ω, z t q ω ^ 2 ∂P ≤ C) :
    ∫ ω, semiInfiniteExt A z ω ∂P = 0 := by
  have hext_mem := memLp_semiInfiniteExt A hA hz hind hmean hC_nonneg hC
  have hext_int := hext_mem.integrable one_le_two
  have htend_eLp := tendsto_eLpNorm_partialSum A hA hz hind hmean hC_nonneg hC
  have hnorm_le : ∀ k : ℕ, ‖∫ ω, semiInfiniteExt A z ω ∂P‖ ≤
      (eLpNorm (fun ω ↦ partialSum A z k ω - semiInfiniteExt A z ω) 2 P).toReal := by
    intro k
    have hdiff_mem : MemLp (fun ω ↦ partialSum A z k ω - semiInfiniteExt A z ω) 2 P :=
      (memLp_partialSum A hz k).sub hext_mem
    have hsub0 : ∫ ω, partialSum A z k ω - semiInfiniteExt A z ω ∂P =
        -∫ ω, semiInfiniteExt A z ω ∂P := by
      rw [integral_sub ((memLp_partialSum A hz k).integrable one_le_two) hext_int,
        integral_partialSum_eq_zero A hz hmean k, zero_sub]
    calc ‖∫ ω, semiInfiniteExt A z ω ∂P‖
        = ‖-∫ ω, semiInfiniteExt A z ω ∂P‖ := (norm_neg _).symm
      _ = ‖∫ ω, partialSum A z k ω - semiInfiniteExt A z ω ∂P‖ := by rw [hsub0]
      _ ≤ ∫ ω, ‖partialSum A z k ω - semiInfiniteExt A z ω‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ (P Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal *
            (eLpNorm (fun ω ↦ partialSum A z k ω - semiInfiniteExt A z ω) 2 P).toReal :=
          hdiff_mem.integral_norm_le_mul_eLpNorm one_le_two
      _ = (eLpNorm (fun ω ↦ partialSum A z k ω - semiInfiniteExt A z ω) 2 P).toReal := by
          simp
  have htend_toReal : Tendsto (fun k ↦
      (eLpNorm (fun ω ↦ partialSum A z k ω - semiInfiniteExt A z ω) 2 P).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_eLp
  exact norm_eq_zero.1 (le_antisymm (ge_of_tendsto htend_toReal (Eventually.of_forall hnorm_le))
    (norm_nonneg _))

/-- Convergence of second moments `E ‖partialSum A z k‖² → E ‖semiInfiniteExt A z‖²`. -/
theorem tendsto_integral_sq_norm_partialSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hA : A.hilbertSchmidtEnergy (l2Basis p) ≠ ⊤)
    {z : ℕ → Fin p → Ω → ℝ}
    (hz : ∀ t q, MemLp (z t q) 2 P)
    (hind : iIndepFun (fun t ω ↦ fun q : Fin p ↦ z t q ω) P)
    (hmean : ∀ t q, ∫ ω, z t q ω ∂P = 0)
    {C : ℝ} (hC_nonneg : 0 ≤ C) (hC : ∀ t q, ∫ ω, z t q ω ^ 2 ∂P ≤ C) :
    Tendsto (fun k ↦ ∫ ω, ‖partialSum A z k ω‖ ^ 2 ∂P) atTop
      (𝓝 (∫ ω, ‖semiInfiniteExt A z ω‖ ^ 2 ∂P)) :=
  tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub
    (memLp_semiInfiniteExt A hA hz hind hmean hC_nonneg hC)
    (memLp_partialSum A hz)
    (tendsto_eLpNorm_partialSum A hA hz hind hmean hC_nonneg hC)

/-- Second-moment series identity for `semiInfiniteExt A z`. -/
theorem integral_sq_norm_semiInfiniteExt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hA : A.hilbertSchmidtEnergy (l2Basis p) ≠ ⊤)
    {z : ℕ → Fin p → Ω → ℝ}
    (hz : ∀ t q, MemLp (z t q) 2 P)
    (hind : iIndepFun (fun t ω ↦ fun q : Fin p ↦ z t q ω) P)
    (hmean : ∀ t q, ∫ ω, z t q ω ∂P = 0)
    {C : ℝ} (hC_nonneg : 0 ≤ C) (hC : ∀ t q, ∫ ω, z t q ω ^ 2 ∂P ≤ C) :
    ∫ ω, ‖semiInfiniteExt A z ω‖ ^ 2 ∂P =
      ∑' t : ℕ, ∫ ω, ‖∑ q : Fin p, z t q ω • A (l2Basis p (t, q))‖ ^ 2 ∂P := by
  have htend_int := tendsto_integral_sq_norm_partialSum A hA hz hind hmean hC_nonneg hC
  have hsum_hs : Summable fun t : ℕ ↦ ∑ q : Fin p, ‖A (l2Basis p (t, q))‖ ^ 2 :=
    (hilbertSchmidtEnergy_ne_top_iff_summable A).1 hA
  have hinc_sum : Summable fun t : ℕ ↦ ∫ ω, ‖incVec A z t ω‖ ^ 2 ∂P :=
    Summable.of_nonneg_of_le (fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_sq_norm_incVec_le A hz hC) (hsum_hs.mul_left ((p : ℝ) * C))
  have hps_eq : ∀ k : ℕ, ∫ ω, ‖partialSum A z k ω‖ ^ 2 ∂P =
      ∑ t ∈ Finset.range k, ∫ ω, ‖incVec A z t ω‖ ^ 2 ∂P := fun k ↦
    integral_sq_norm_sum_incVec_eq A hz hind hmean (Finset.range k)
  simp_rw [hps_eq] at htend_int
  exact tendsto_nhds_unique htend_int hinc_sum.hasSum.tendsto_sum_nat

/-- Isotropic second-moment formula `E ‖semiInfiniteExt A z‖² = σ² ‖A‖_F²` when
`E[z_t z_tᵀ] = σ² I_p`. -/
theorem integral_sq_norm_semiInfiniteExt_of_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p d : ℕ}
    (A : L2Seq p →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hA : A.hilbertSchmidtEnergy (l2Basis p) ≠ ⊤)
    {z : ℕ → Fin p → Ω → ℝ}
    (hz : ∀ t q, MemLp (z t q) 2 P)
    (hind : iIndepFun (fun t ω ↦ fun q : Fin p ↦ z t q ω) P)
    (hmean : ∀ t q, ∫ ω, z t q ω ∂P = 0)
    {σ : ℝ} (hvar : ∀ t q, ∫ ω, z t q ω ^ 2 ∂P = σ ^ 2)
    (hcov : ∀ t q₁ q₂, q₁ ≠ q₂ → ∫ ω, z t q₁ ω * z t q₂ ω ∂P = 0) :
    ∫ ω, ‖semiInfiniteExt A z ω‖ ^ 2 ∂P = σ ^ 2 * A.hilbertSchmidtNorm ^ 2 := by
  rw [integral_sq_norm_semiInfiniteExt A hA hz hind hmean (sq_nonneg σ)
    (fun t q ↦ (hvar t q).le)]
  have hterm : ∀ t : ℕ,
      ∫ ω, ‖∑ q : Fin p, z t q ω • A (l2Basis p (t, q))‖ ^ 2 ∂P =
        σ ^ 2 * ∑ q : Fin p, ‖A (l2Basis p (t, q))‖ ^ 2 := by
    intro t
    have hpt : ∀ ω, ‖∑ q : Fin p, z t q ω • A (l2Basis p (t, q))‖ ^ 2 =
        ∑ q₁ : Fin p, ∑ q₂ : Fin p,
          ((z t q₁ * z t q₂) ω) * ⟪A (l2Basis p (t, q₁)), A (l2Basis p (t, q₂))⟫_ℝ := by
      intro ω
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right, Pi.mul_apply]
      ring
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ fun q₁ _ ↦ integrable_finsetSum Finset.univ fun q₂ _ ↦
      ((hz t q₁).integrable_mul (hz t q₂)).mul_const _]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun q₂ _ ↦
      ((hz t q₁).integrable_mul (hz t q₂)).mul_const _,
      Finset.sum_eq_single q₁]
    · rw [integral_mul_const]
      have hsq : (z t q₁ * z t q₁) = fun ω ↦ z t q₁ ω ^ 2 := by ext ω; simp [sq]
      rw [hsq, hvar t q₁, real_inner_self_eq_norm_sq]
    · intro q₂ _ hq₂₁
      rw [integral_mul_const]
      change (∫ ω, z t q₁ ω * z t q₂ ω ∂P) * _ = 0
      rw [hcov t q₁ q₂ hq₂₁.symm, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ q₁) h
  simp_rw [hterm, tsum_mul_left]
  congr 1
  rw [A.sq_hilbertSchmidtNorm (l2Basis p), hilbertSchmidtEnergy_eq_tsum_ofReal,
    toReal_tsum_ofReal fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]

end WellPosedness

/-! ### 3. Almost-Sure and $L^2$ Convergence of Filtered Noise -/

section FilteredNoise

private lemma iIndepFun_shifted_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_e : ℕ} {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ}
    (he : IsSubgaussianNoise P e σ_e K) (i : Fin d_u) (t : ℤ) :
    iIndepFun (fun (s : ℕ) ω ↦ fun q : Fin d_e ↦ e i (t - (s : ℤ)) q ω) P := by
  have he' := (isSubgaussianNoise_iff P e σ_e K).1 he
  have hinj : Function.Injective (fun idx : ℕ × Fin d_e ↦ (i, t - (idx.1 : ℤ), idx.2)) := by
    intro a b hab
    have h1 : t - (a.1 : ℤ) = t - (b.1 : ℤ) := congrArg (fun x ↦ x.2.1) hab
    have h2 : a.2 = b.2 := congrArg (fun x ↦ x.2.2) hab
    have h1' : a.1 = b.1 := Nat.cast_injective (sub_right_inj.mp h1)
    exact Prod.ext h1' h2
  have hind_prod : iIndepFun
      (fun idx : ℕ × Fin d_e ↦ fun ω ↦ e i (t - (idx.1 : ℤ)) idx.2 ω) P :=
    he'.2.2.1.precomp hinj
  exact iIndepFun_time_of_prod (fun s q ↦ (he'.2.2.2.2.2 i (t - (s : ℤ)) q).aemeasurable)
    hind_prod

private lemma shifted_noise_props {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_e : ℕ} {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ}
    (he : IsSubgaussianNoise P e σ_e K) (i : Fin d_u) (t : ℤ) :
    IsProbabilityMeasure P ∧
      (∀ (s : ℕ) (q : Fin d_e), MemLp (fun ω ↦ e i (t - (s : ℤ)) q ω) 2 P) ∧
      iIndepFun (fun (s : ℕ) ω ↦ fun q : Fin d_e ↦ e i (t - (s : ℤ)) q ω) P ∧
      (∀ (s : ℕ) (q : Fin d_e), ∫ ω, e i (t - (s : ℤ)) q ω ∂P = 0) ∧
      (∀ (s : ℕ) (q : Fin d_e), ∫ ω, e i (t - (s : ℤ)) q ω ^ 2 ∂P ≤ σ_e ^ 2) := by
  have he' := (isSubgaussianNoise_iff P e σ_e K).1 he
  exact ⟨he'.2.2.1.isProbabilityMeasure,
    fun s q ↦ (he'.2.2.2.2.2 i (t - (s : ℤ)) q).memLp 2,
    iIndepFun_shifted_noise he i t,
    fun s q ↦ he'.2.2.2.1 i (t - (s : ℤ)) q,
    fun s q ↦ (he'.2.2.2.2.1 i (t - (s : ℤ)) q).le⟩

/-- Almost-sure agreement between `filteredNoise h e i t ω r` and the coordinate of
`semiInfiniteExt (filterOp hh)`. -/
theorem filteredNoise_ae_eq_semiInfiniteExt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e : ℕ} {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    (i : Fin d_u) (t : ℤ) :
    ∀ᵐ ω ∂P, ∀ r : Fin d_y, filteredNoise h e i t ω r =
      (semiInfiniteExt (filterOp hh) (fun s q ω' ↦ e i (t - (s : ℤ)) q ω') ω).ofLp r := by
  have ⟨hprob, hmem, hind, hmean, hvar⟩ := shifted_noise_props he i t
  have hae := ae_tendsto_partialSum (filterOp hh) (filterOp_hilbertSchmidtEnergy_ne_top hh)
    hmem hind hmean (sq_nonneg σ_e) hvar
  filter_upwards [hae] with ω hω r
  have htend_r : Tendsto
      (fun M ↦ (partialSum (filterOp hh) (fun s q ω' ↦ e i (t - (s : ℤ)) q ω') M ω).ofLp r)
      atTop
      (𝓝 ((semiInfiniteExt (filterOp hh) (fun s q ω' ↦ e i (t - (s : ℤ)) q ω') ω).ofLp r)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.continuousAt.tendsto.comp hω
  simp_rw [partialSum_filterOp_apply hh] at htend_r
  rw [filteredNoise_def]
  exact htend_r.limUnder_eq

/-- Almost-sure convergence of the truncated filtered-noise series to `filteredNoise`. -/
theorem ae_tendsto_filteredNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e : ℕ} {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    (i : Fin d_u) (t : ℤ) (r : Fin d_y) :
    ∀ᵐ ω ∂P, Tendsto
      (fun M : ℕ ↦ ∑ s ∈ Finset.range M, (h s).mulVec (fun q ↦ e i (t - (s : ℤ)) q ω) r)
      atTop (𝓝 (filteredNoise h e i t ω r)) := by
  have ⟨hprob, hmem, hind, hmean, hvar⟩ := shifted_noise_props he i t
  have hae := ae_tendsto_partialSum (filterOp hh) (filterOp_hilbertSchmidtEnergy_ne_top hh)
    hmem hind hmean (sq_nonneg σ_e) hvar
  filter_upwards [hae, filteredNoise_ae_eq_semiInfiniteExt hh he i t] with ω hω heq
  rw [heq r]
  have htend_r := (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.continuousAt.tendsto.comp hω
  change Tendsto (fun M ↦
    (partialSum (filterOp hh) (fun s q ω' ↦ e i (t - (s : ℤ)) q ω') M ω).ofLp r) atTop _ at htend_r
  simp_rw [partialSum_filterOp_apply hh] at htend_r
  exact htend_r

/-- Each coordinate of `filteredNoise` belongs to `L²(P)`. -/
theorem memLp_filteredNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e : ℕ} {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    (i : Fin d_u) (t : ℤ) (r : Fin d_y) :
    MemLp (fun ω ↦ filteredNoise h e i t ω r) 2 P := by
  have ⟨hprob, hmem, hind, hmean, hvar⟩ := shifted_noise_props he i t
  have hmem_vec := memLp_semiInfiniteExt (filterOp hh) (filterOp_hilbertSchmidtEnergy_ne_top hh)
    hmem hind hmean (sq_nonneg σ_e) hvar
  have hmem_coord := (EuclideanSpace.proj (𝕜 := ℝ) r).comp_memLp' hmem_vec
  exact hmem_coord.ae_eq ((filteredNoise_ae_eq_semiInfiniteExt hh he i t).mono fun ω hω ↦
    (hω r).symm)

/-- $L^2$ convergence of the truncated filtered-noise series to `filteredNoise`. -/
theorem tendsto_eLpNorm_filteredNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e : ℕ} {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    (i : Fin d_u) (t : ℤ) (r : Fin d_y) :
    Tendsto (fun M : ℕ ↦ eLpNorm (fun ω ↦
      (∑ s ∈ Finset.range M, (h s).mulVec (fun q ↦ e i (t - (s : ℤ)) q ω) r) -
        filteredNoise h e i t ω r) 2 P) atTop (𝓝 0) := by
  have ⟨hprob, hmem, hind, hmean, hvar⟩ := shifted_noise_props he i t
  have htend_vec := tendsto_eLpNorm_partialSum (filterOp hh)
    (filterOp_hilbertSchmidtEnergy_ne_top hh) hmem hind hmean (sq_nonneg σ_e) hvar
  have heq : ∀ M : ℕ, eLpNorm (fun ω ↦
      (∑ s ∈ Finset.range M, (h s).mulVec (fun q ↦ e i (t - (s : ℤ)) q ω) r) -
        filteredNoise h e i t ω r) 2 P ≤
      eLpNorm (fun ω ↦
        partialSum (filterOp hh) (fun s q ω' ↦ e i (t - (s : ℤ)) q ω') M ω -
          semiInfiniteExt (filterOp hh) (fun s q ω' ↦ e i (t - (s : ℤ)) q ω') ω) 2 P := by
    intro M
    have hps_coord : (fun ω ↦
        ∑ s ∈ Finset.range M, (h s).mulVec (fun q ↦ e i (t - (s : ℤ)) q ω) r) =
        fun ω ↦ (partialSum (filterOp hh) (fun s q ω' ↦ e i (t - (s : ℤ)) q ω') M ω).ofLp r := by
      ext ω; exact (partialSum_filterOp_apply hh e i t M ω r).symm
    have hm1 : MemLp (fun ω ↦
        ∑ s ∈ Finset.range M, (h s).mulVec (fun q ↦ e i (t - (s : ℤ)) q ω) r) 2 P := by
      rw [hps_coord]
      exact (EuclideanSpace.proj (𝕜 := ℝ) r).comp_memLp' (memLp_partialSum (filterOp hh) hmem M)
    have hasm : AEStronglyMeasurable (fun ω ↦
        (∑ s ∈ Finset.range M, (h s).mulVec (fun q ↦ e i (t - (s : ℤ)) q ω) r) -
          filteredNoise h e i t ω r) P :=
      hm1.aestronglyMeasurable.sub (memLp_filteredNoise hh he i t r).aestronglyMeasurable
    refine eLpNorm_mono_ae hasm ?_
    filter_upwards [filteredNoise_ae_eq_semiInfiniteExt hh he i t] with ω hω
    rw [← partialSum_filterOp_apply hh e i t M ω r, hω r]
    change ‖(partialSum (filterOp hh) (fun s q ω' ↦ e i (t - (s : ℤ)) q ω') M ω -
        semiInfiniteExt (filterOp hh) (fun s q ω' ↦ e i (t - (s : ℤ)) q ω') ω).ofLp r‖ ≤ _
    exact PiLp.norm_apply_le _ r
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_vec
    (fun _ ↦ zero_le) heq

/-- Each coordinate of `filteredNoise` has zero expectation. -/
theorem integral_filteredNoise_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e : ℕ} {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    (i : Fin d_u) (t : ℤ) (r : Fin d_y) :
    ∫ ω, filteredNoise h e i t ω r ∂P = 0 := by
  have ⟨hprob, hmem, hind, hmean, hvar⟩ := shifted_noise_props he i t
  have hint_vec := integral_semiInfiniteExt_eq_zero (filterOp hh)
    (filterOp_hilbertSchmidtEnergy_ne_top hh) hmem hind hmean (sq_nonneg σ_e) hvar
  have hmem_vec := memLp_semiInfiniteExt (filterOp hh) (filterOp_hilbertSchmidtEnergy_ne_top hh)
    hmem hind hmean (sq_nonneg σ_e) hvar
  rw [integral_congr_ae ((filteredNoise_ae_eq_semiInfiniteExt hh he i t).mono fun ω hω ↦ hω r)]
  change ∫ ω, EuclideanSpace.proj (𝕜 := ℝ) r
    (semiInfiniteExt (filterOp hh) (fun s q ω' ↦ e i (t - (s : ℤ)) q ω') ω) ∂P = 0
  rw [(EuclideanSpace.proj (𝕜 := ℝ) r).integral_comp_comm (hmem_vec.integrable one_le_two),
    hint_vec, map_zero]

end FilteredNoise

end Papers.arxiv_2404_01100
