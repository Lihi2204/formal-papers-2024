module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng-Yi Liao, Lijun Ding, Yang Zheng,
   "Inexact Augmented Lagrangian Methods for Conic Programs: Quadratic Growth and Linear
   Convergence", arXiv:2410.22683v1, https://arxiv.org/abs/2410.22683v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import PaperLib.Analysis.Matrix.SymmetricNuclearDuality
public import PaperLib.Optimization.Conic.DualityGap
public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.Minimax.CompactDanskinSubdiff
public import PaperLib.Optimization.MonotoneOperator.Yosida
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Papers.arxiv_2410_22683.ProblemSetup

/-!
# Exact Penalty Functions, Overton Subdifferential, and Preimage Equivalence

This module formalizes Appendix B.1–B.2 and Section 3.1 (`eq:exact-penalty-function`,
`eq:exact-penalty-function-cone`, `eq:equivalence-penalty`, `prop:preimage-conek`, `Example B.1`,
`prop:exact-penalty-fucntion`, `remark:exact-penalty`, `eq:subdiff-snp`, `prop:inverse-g`) of
Liao–Ding–Zheng (`arXiv:2410.22683v1`):

1. **Exact penalty functional `exactPenalty`**: defined as `ρ * max 0 (λ_max(-X))` (`0` when `n`
   is empty), proved equal to the compact support envelope over the spectrahedron ball
   `spectrahedronBall n = {S ∈ S^n_+ | tr(S) ≤ 1}`, yielding global convexity, continuity,
   `nonnegNegMaxEig X ≤ dist(X, S^n_+)`, and `‖X - Π_{S^n_+}(X)‖^2 ≤ n · nonnegNegMaxEig(X)^2`.
2. **Subdifferential characterization (`eq:subdiff-snp`)**: exact active-spectrahedron formula via
   `Optimization.subdifferential_innerₗ_supEnvelope_eq_convexHull`, together with the three spectral
   cases (`λ_min(X) > 0`, `λ_min(X) = 0`, `λ_min(X) < 0`) in terms of the orthonormal
   `λ_max(-X)`-eigenspace compression map.
3. **Subdifferential preimage equivalence (`prop:preimage-conek`, `prop:inverse-g`,
   `Example B.1`)**: `(∂l)⁻¹(0) = S^n_+` for `ρ > 0`, and
   `(∂l)⁻¹(-S) = (∂δ_{S^n_+})⁻¹(-S) = N_{(S^n_+)°}(-S)` for `S ∈ S^n_+` with `tr(S) < ρ`, plus the
   1D scalar `Example B.1` (`l(x) = 2 max(0, -x)`).
4. **Companion reformulation (`ExactPenaltyEquivalence`)**: penalized conic programs `(P_g)` and
   `(D_h)`, bounded-trace dual `(D_2)`, `prop:exact-penalty-fucntion`, `remark:exact-penalty`,
   and `eq:equivalence-penalty` live in `Papers.arxiv_2410_22683.ExactPenaltyEquivalence`.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped BigOperators Pointwise RealInnerProductSpace

namespace Papers.arxiv_2410_22683

/-! ### Exact Penalty Functionals and Variational Support Representation -/

section ExactPenaltyCone

/-- The truncated spectrahedron `{S ∈ S^n_+ | tr(S) ≤ 1}` used in the variational
representation of `nonnegNegMaxEig`. -/
def spectrahedronBall (n : Type*) [Fintype n] : Set (Matrix.SymmFrobenius n) :=
  {S : Matrix.SymmFrobenius n | S ∈ ProperCone.psdCone n ∧ S.toMatrix.trace ≤ 1}

variable {n : Type*} [Fintype n]

/-- Spectral penalty baseline `X ↦ max 0 (λ_max(-X))` on `Matrix.SymmFrobenius n`
(vanishing identically when `n` is empty). -/
noncomputable def nonnegNegMaxEig (X : Matrix.SymmFrobenius n) : ℝ := by
  classical
  exact if h : Nonempty n then max 0 (-X).isHermitian_toMatrix.maxEigenvalue else 0

/-- Exact penalty function `l(X) = ρ * max 0 (λ_max(-X))` (`eq:exact-penalty-function`). -/
noncomputable def exactPenalty (ρ : ℝ) (X : Matrix.SymmFrobenius n) : ℝ :=
  ρ * nonnegNegMaxEig X

lemma nonnegNegMaxEig_def (X : Matrix.SymmFrobenius n) :
    nonnegNegMaxEig X =
      (by classical exact if h : Nonempty n then max 0 (-X).isHermitian_toMatrix.maxEigenvalue
        else 0) :=
  rfl

lemma exactPenalty_def (ρ : ℝ) (X : Matrix.SymmFrobenius n) :
    exactPenalty ρ X = ρ * nonnegNegMaxEig X :=
  rfl

lemma mem_spectrahedronBall_iff {S : Matrix.SymmFrobenius n} :
    S ∈ spectrahedronBall n ↔ S ∈ ProperCone.psdCone n ∧ S.toMatrix.trace ≤ 1 :=
  Iff.rfl

@[simp] lemma zero_mem_spectrahedronBall : (0 : Matrix.SymmFrobenius n) ∈ spectrahedronBall n :=
  ⟨(ProperCone.psdCone n).zero_mem, by simp⟩

lemma nonempty_spectrahedronBall : (spectrahedronBall n).Nonempty :=
  ⟨0, zero_mem_spectrahedronBall⟩

lemma nonnegNegMaxEig_nonneg (X : Matrix.SymmFrobenius n) : 0 ≤ nonnegNegMaxEig X := by
  classical
  dsimp only [nonnegNegMaxEig]
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

lemma nonnegNegMaxEig_eq_zero_iff {X : Matrix.SymmFrobenius n} :
    nonnegNegMaxEig X = 0 ↔ X ∈ ProperCone.psdCone n := by
  classical
  by_cases hn : Nonempty n
  · have hpos : X ∈ ProperCone.psdCone n ↔ 0 ≤ X.isHermitian_toMatrix.minEigenvalue :=
      X.isHermitian_toMatrix.posSemidef_iff_minEigenvalue_nonneg
    have hneg : (-X).isHermitian_toMatrix.maxEigenvalue =
        -X.isHermitian_toMatrix.minEigenvalue := by
      simpa using X.isHermitian_toMatrix.maxEigenvalue_neg
    simp only [nonnegNegMaxEig, hn, ↓reduceDIte, hneg, hpos]
    constructor
    · intro h
      have hle : -X.isHermitian_toMatrix.minEigenvalue ≤ 0 := (le_max_right _ _).trans_eq h
      linarith
    · intro hmin
      exact max_eq_left (by linarith)
  · have hEmpty : IsEmpty n := not_nonempty_iff.mp hn
    simp only [nonnegNegMaxEig, hn, ↓reduceDIte, ProperCone.mem_psdCone_iff]
    refine ⟨fun _ ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr X.isSymm_toMatrix) fun x ↦ ?_, fun _ ↦ trivial⟩
    simp [Subsingleton.elim x 0]

lemma nonnegNegMaxEig_of_mem_psdCone {X : Matrix.SymmFrobenius n}
    (hX : X ∈ ProperCone.psdCone n) : nonnegNegMaxEig X = 0 :=
  nonnegNegMaxEig_eq_zero_iff.mpr hX

lemma exactPenalty_of_mem_psdCone (ρ : ℝ) {X : Matrix.SymmFrobenius n}
    (hX : X ∈ ProperCone.psdCone n) : exactPenalty ρ X = 0 := by
  rw [exactPenalty_def, nonnegNegMaxEig_of_mem_psdCone hX, mul_zero]

lemma exactPenalty_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (X : Matrix.SymmFrobenius n) :
    0 ≤ exactPenalty ρ X :=
  mul_nonneg hρ (nonnegNegMaxEig_nonneg X)

private noncomputable def symmId : Matrix.SymmFrobenius n := by
  classical
  exact Matrix.SymmFrobenius.ofIsSymm (1 : Matrix n n ℝ) Matrix.isSymm_one

private lemma symmId_mem_psdCone : (symmId (n := n)) ∈ ProperCone.psdCone n := by
  classical
  rw [ProperCone.mem_psdCone_iff]
  change (1 : Matrix n n ℝ).PosSemidef
  exact Matrix.PosSemidef.one

private lemma inner_symmId_eq_trace (S : Matrix.SymmFrobenius n) :
    inner ℝ (symmId (n := n)) S = S.toMatrix.trace := by
  classical
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul]
  change ((1 : Matrix n n ℝ) * S.toMatrix).trace = S.toMatrix.trace
  rw [Matrix.one_mul]

lemma trace_nonneg_of_mem_psdCone {S : Matrix.SymmFrobenius n}
    (hS : S ∈ ProperCone.psdCone n) : 0 ≤ S.toMatrix.trace := by
  rw [← inner_symmId_eq_trace S]
  exact ProperCone.inner_nonneg_of_mem_psdCone (symmId_mem_psdCone (n := n)) hS

/-- Spectral norm bound for positive semidefinite matrices: `‖S‖ ≤ tr(S)` for `S ∈ S^n_+`. -/
theorem norm_le_trace_of_mem_psdCone {S : Matrix.SymmFrobenius n}
    (hS : S ∈ ProperCone.psdCone n) : ‖S‖ ≤ S.toMatrix.trace := by
  classical
  have htr_nn : 0 ≤ S.toMatrix.trace := trace_nonneg_of_mem_psdCone hS
  refine (sq_le_sq₀ (norm_nonneg S) htr_nn).mp ?_
  rw [S.norm_sq_eq_trace_sq]
  let hH := S.isHermitian_toMatrix
  let b := hH.eigenvectorBasis
  have htr_S : S.toMatrix.trace = ∑ i : n, hH.eigenvalues i := hH.trace_eq_sum_eigenvalues
  have hsq_tr : (S.toMatrix * S.toMatrix).trace = ∑ i : n, hH.eigenvalues i ^ 2 := by
    have htr_lin : (S.toMatrix * S.toMatrix).trace =
        ∑ i : n, inner ℝ (b i) ((S.toMatrix * S.toMatrix).toEuclideanLin (b i)) := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
      have htr_b := Matrix.trace_toLin_eq (S.toMatrix * S.toMatrix)
        (EuclideanSpace.basisFun n ℝ).toBasis
      rw [← htr_b, LinearMap.trace_eq_sum_inner _ b]
    rw [htr_lin]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : (S.toMatrix * S.toMatrix).toEuclideanLin (b i) =
        (hH.eigenvalues i ^ 2) • b i := by
      apply WithLp.ofLp_injective 2
      change (S.toMatrix * S.toMatrix) *ᵥ (b i).ofLp = (hH.eigenvalues i ^ 2) • (b i).ofLp
      have hbi : S.toMatrix *ᵥ (b i).ofLp = hH.eigenvalues i • (b i).ofLp := by
        simpa [b, RCLike.real_smul_eq_coe_smul] using hH.mulVec_eigenvectorBasis i
      rw [← Matrix.mulVec_mulVec, hbi, Matrix.mulVec_smul, hbi, smul_smul, ← sq]
    rw [hmul, real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one i, one_pow,
      mul_one]
  rw [hsq_tr, htr_S]
  have hev_nn : ∀ i ∈ Finset.univ, 0 ≤ hH.eigenvalues i := fun i _ ↦
    (hH.posSemidef_iff_eigenvalues_nonneg.mp hS) i
  have hsum_sq : ∑ i : n, hH.eigenvalues i ^ 2 ≤ (∑ i : n, hH.eigenvalues i) ^ 2 := by
    have hle := Finset.sum_le_sum fun i (hi : i ∈ Finset.univ) ↦
      show hH.eigenvalues i * hH.eigenvalues i ≤
          hH.eigenvalues i * ∑ j ∈ Finset.univ, hH.eigenvalues j from
        mul_le_mul_of_nonneg_left (Finset.single_le_sum hev_nn hi) (hev_nn i hi)
    simp_rw [← sq] at hle
    rw [← Finset.sum_mul, ← sq] at hle
    exact hle
  exact hsum_sq

lemma norm_le_one_of_mem_spectrahedronBall {S : Matrix.SymmFrobenius n}
    (hS : S ∈ spectrahedronBall n) : ‖S‖ ≤ 1 :=
  (norm_le_trace_of_mem_psdCone hS.1).trans hS.2

lemma isClosed_spectrahedronBall : IsClosed (spectrahedronBall n) := by
  have htr_cont : Continuous fun S : Matrix.SymmFrobenius n ↦ S.toMatrix.trace :=
    (Matrix.traceLinearMap n ℝ ℝ).continuous_of_finiteDimensional.comp
      Matrix.SymmFrobenius.continuous_toMatrix
  exact (ProperCone.psdCone n).isClosed.inter (isClosed_Iic.preimage htr_cont)

lemma isCompact_spectrahedronBall : IsCompact (spectrahedronBall n) := by
  refine (isCompact_closedBall (0 : Matrix.SymmFrobenius n) 1).of_isClosed_subset
    isClosed_spectrahedronBall fun S hS ↦ ?_
  simpa [Metric.mem_closedBall, dist_zero_right] using norm_le_one_of_mem_spectrahedronBall hS

lemma convex_spectrahedronBall : Convex ℝ (spectrahedronBall n) := by
  refine fun S₁ hS₁ S₂ hS₂ a b ha hb hab ↦ ⟨?_, ?_⟩
  · exact (ProperCone.psdCone n).convex hS₁.1 hS₂.1 ha hb hab
  · simp only [map_add, map_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    nlinarith [hS₁.2, hS₂.2]

private lemma trace_eq_zero_iff_eq_zero_of_mem_psdCone {S : Matrix.SymmFrobenius n}
    (hS : S ∈ ProperCone.psdCone n) : S.toMatrix.trace = 0 ↔ S = 0 := by
  refine ⟨fun htr ↦ norm_le_zero_iff.mp ?_, fun h ↦ by simp [h]⟩
  calc ‖S‖ ≤ S.toMatrix.trace := norm_le_trace_of_mem_psdCone hS
    _ = 0 := htr

private lemma inner_neg_eq_sum_eigenvalues [DecidableEq n] (X S : Matrix.SymmFrobenius n) :
    let b := (-X).isHermitian_toMatrix.eigenvectorBasis
    inner ℝ S (-X) =
      ∑ i : n, (-X).isHermitian_toMatrix.eigenvalues i *
        ((b i).ofLp ⬝ᵥ S.toMatrix *ᵥ (b i).ofLp) := by
  intro b
  rw [real_inner_comm, Matrix.SymmFrobenius.inner_eq_trace_mul]
  have htr_lin : ((-X).toMatrix * S.toMatrix).trace =
      ∑ i : n, inner ℝ (b i) (((-X).toMatrix * S.toMatrix).toEuclideanLin (b i)) := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    have htr_b := Matrix.trace_toLin_eq ((-X).toMatrix * S.toMatrix)
      (EuclideanSpace.basisFun n ℝ).toBasis
    rw [← htr_b, LinearMap.trace_eq_sum_inner _ b]
  rw [htr_lin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul : (-X).toMatrix *ᵥ (b i).ofLp =
      (-X).isHermitian_toMatrix.eigenvalues i • (b i).ofLp := by
    simpa [b, RCLike.real_smul_eq_coe_smul] using
      (-X).isHermitian_toMatrix.mulVec_eigenvectorBasis i
  have hdot : inner ℝ (b i) (((-X).toMatrix * S.toMatrix).toEuclideanLin (b i)) =
      inner ℝ (WithLp.toLp 2 ((-X).toMatrix *ᵥ (b i).ofLp))
        (WithLp.toLp 2 (S.toMatrix *ᵥ (b i).ofLp)) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    rw [(-X).toMatrix_apply_comm j k]
    ring
  rw [hdot, hmul, WithLp.toLp_smul, real_inner_smul_left]
  congr 1
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma trace_eq_sum_quad_eigenvectorBasis [DecidableEq n] (X S : Matrix.SymmFrobenius n) :
    let b := (-X).isHermitian_toMatrix.eigenvectorBasis
    S.toMatrix.trace = ∑ i : n, ((b i).ofLp ⬝ᵥ S.toMatrix *ᵥ (b i).ofLp) := by
  intro b
  have htr_lin : S.toMatrix.trace = ∑ i : n, inner ℝ (b i) (S.toMatrix.toEuclideanLin (b i)) := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    have htr_b := Matrix.trace_toLin_eq S.toMatrix (EuclideanSpace.basisFun n ℝ).toBasis
    rw [← htr_b, LinearMap.trace_eq_sum_inner _ b]
  rw [htr_lin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    dotProduct, mul_comm]

/-- Upper bound `⟪S, -X⟫ ≤ max 0 (λ_max(-X)) * tr(S)` for any `S ∈ S^n_+`. -/
lemma inner_neg_le_nonnegNegMaxEig_mul_trace (X : Matrix.SymmFrobenius n)
    {S : Matrix.SymmFrobenius n} (hS : S ∈ ProperCone.psdCone n) :
    inner ℝ S (-X) ≤ nonnegNegMaxEig X * S.toMatrix.trace := by
  classical
  by_cases hn : Nonempty n
  · have hmax_le : (-X).isHermitian_toMatrix.maxEigenvalue ≤ nonnegNegMaxEig X := by
      simp only [nonnegNegMaxEig, hn, ↓reduceDIte]
      exact le_max_right _ _
    let b := (-X).isHermitian_toMatrix.eigenvectorBasis
    rw [inner_neg_eq_sum_eigenvalues X S, trace_eq_sum_quad_eigenvectorBasis X S, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hqi : 0 ≤ (b i).ofLp ⬝ᵥ S.toMatrix *ᵥ (b i).ofLp := by
      simpa only [star_trivial] using (ProperCone.mem_psdCone_iff.mp hS).dotProduct_mulVec_nonneg _
    exact mul_le_mul_of_nonneg_right
      (((-X).isHermitian_toMatrix.eigenvalues_le_maxEigenvalue i).trans hmax_le) hqi
  · have hEmpty : IsEmpty n := not_nonempty_iff.mp hn
    have hS0 : S = 0 := Subsingleton.elim S 0
    simp [hS0]

/-- Variational representation `nonnegNegMaxEig X = sup_{S ∈ spectrahedronBall n} ⟪S, -X⟫`. -/
theorem nonnegNegMaxEig_eq_supEnvelope (X : Matrix.SymmFrobenius n) :
    nonnegNegMaxEig X =
      Optimization.supEnvelope (spectrahedronBall n)
        (fun S Y : Matrix.SymmFrobenius n ↦ inner ℝ S (-Y)) X := by
  classical
  have hcont : ContinuousOn (fun S : Matrix.SymmFrobenius n ↦ inner ℝ S (-X))
      (spectrahedronBall n) :=
    (continuous_id.inner continuous_const).continuousOn
  by_cases hn : Nonempty n
  · refine le_antisymm ?_ ?_
    · simp only [nonnegNegMaxEig, hn, ↓reduceDIte]
      by_cases hpos : 0 < (-X).isHermitian_toMatrix.maxEigenvalue
      · rw [max_eq_right hpos.le]
        obtain ⟨i₀, hi₀⟩ := (-X).isHermitian_toMatrix.isGreatest_range_eigenvalues_maxEigenvalue.1
        let v : EuclideanSpace ℝ n := (-X).isHermitian_toMatrix.eigenvectorBasis i₀
        let S₀ : Matrix.SymmFrobenius n := Matrix.SymmFrobenius.outerSelf v
        have hv1 : ‖v‖ = 1 := (-X).isHermitian_toMatrix.eigenvectorBasis.norm_eq_one i₀
        have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
          have hnorm := real_inner_self_eq_norm_sq v
          rw [hv1, one_pow, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hnorm
          exact hnorm
        have hS₀_mem : S₀ ∈ spectrahedronBall n := by
          refine ⟨ProperCone.outerSelf_mem_psdCone v, ?_⟩
          rw [← inner_symmId_eq_trace S₀, Matrix.SymmFrobenius.inner_outerSelf_right]
          change v.ofLp ⬝ᵥ (1 : Matrix n n ℝ) *ᵥ v.ofLp ≤ 1
          rw [Matrix.one_mulVec, hv_dot]
        have hinner : inner ℝ S₀ (-X) = (-X).isHermitian_toMatrix.maxEigenvalue := by
          rw [Matrix.SymmFrobenius.inner_outerSelf_left]
          have hmul : (-X).toMatrix *ᵥ v.ofLp =
              ((-X).isHermitian_toMatrix.eigenvalues i₀) • v.ofLp := by
            simpa [v, RCLike.real_smul_eq_coe_smul] using
              (-X).isHermitian_toMatrix.mulVec_eigenvectorBasis i₀
          rw [hmul, dotProduct_smul, smul_eq_mul, hv_dot, mul_one, hi₀]
        rw [← hinner]
        exact Optimization.le_supEnvelope isCompact_spectrahedronBall hcont hS₀_mem
      · rw [max_eq_left (not_lt.mp hpos)]
        have hle := Optimization.le_supEnvelope
          (Φ := fun S Y : Matrix.SymmFrobenius n ↦ inner ℝ S (-Y))
          isCompact_spectrahedronBall hcont (zero_mem_spectrahedronBall (n := n))
        simpa only [inner_zero_left] using hle
    · refine (Optimization.supEnvelope_le_iff nonempty_spectrahedronBall
        isCompact_spectrahedronBall hcont).mpr fun S hS ↦ ?_
      exact (inner_neg_le_nonnegNegMaxEig_mul_trace X hS.1).trans
        (mul_le_of_le_one_right (nonnegNegMaxEig_nonneg X) hS.2)
  · have hEmpty : IsEmpty n := not_nonempty_iff.mp hn
    simp only [nonnegNegMaxEig, hn, ↓reduceDIte]
    have hX0 : X = 0 := Subsingleton.elim X 0
    subst hX0
    symm
    refine IsGreatest.csSup_eq ⟨⟨0, zero_mem_spectrahedronBall, by simp⟩, ?_⟩
    rintro _ ⟨S, _, rfl⟩
    simp

theorem convexOn_nonnegNegMaxEig : ConvexOn ℝ Set.univ (nonnegNegMaxEig (n := n)) := by
  have hconv : ∀ S ∈ spectrahedronBall n,
      ConvexOn ℝ Set.univ (fun X : Matrix.SymmFrobenius n ↦ inner ℝ S (-X)) := fun S _ ↦
    ⟨convex_univ, fun X _ Y _ a b _ _ _ ↦ by
      simp only [smul_eq_mul, neg_add, inner_add_right, inner_neg_right, real_inner_smul_right]
      linarith⟩
  have hcont : ∀ X : Matrix.SymmFrobenius n,
      ContinuousOn (fun S : Matrix.SymmFrobenius n ↦ inner ℝ S (-X)) (spectrahedronBall n) :=
    fun _ ↦ (continuous_id.inner continuous_const).continuousOn
  have heq : (nonnegNegMaxEig (n := n)) =
      Optimization.supEnvelope (spectrahedronBall n)
        (fun S Y : Matrix.SymmFrobenius n ↦ inner ℝ S (-Y)) :=
    funext nonnegNegMaxEig_eq_supEnvelope
  rw [heq]
  exact Optimization.convexOn_supEnvelope convex_univ nonempty_spectrahedronBall
    isCompact_spectrahedronBall hconv fun X _ ↦ hcont X

theorem convexOn_exactPenalty {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ConvexOn ℝ Set.univ (exactPenalty (n := n) ρ) := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
  have h := convexOn_nonnegNegMaxEig.2 (Set.mem_univ X) (Set.mem_univ Y) ha hb hab
  simp only [smul_eq_mul, exactPenalty_def] at h ⊢
  nlinarith

theorem continuous_nonnegNegMaxEig : Continuous (nonnegNegMaxEig (n := n)) :=
  convexOn_nonnegNegMaxEig.locallyLipschitz.continuous

theorem continuous_exactPenalty (ρ : ℝ) : Continuous (exactPenalty (n := n) ρ) :=
  continuous_const.mul continuous_nonnegNegMaxEig

/-- Exact penalty baseline is dominated by distance to `psdCone n`:
`max 0 (λ_max(-X)) ≤ dist(X, S^n_+)` (used in `Theorem 1` and `Theorem 2`). -/
theorem nonnegNegMaxEig_le_infDist_psdCone (X : Matrix.SymmFrobenius n) :
    nonnegNegMaxEig X ≤ Metric.infDist X (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) := by
  rw [Metric.infDist_eq_iInf]
  refine le_ciInf fun Y ↦ ?_
  rw [nonnegNegMaxEig_eq_supEnvelope]
  have hcont : ContinuousOn (fun S : Matrix.SymmFrobenius n ↦ inner ℝ S (-X))
      (spectrahedronBall n) :=
    (continuous_id.inner continuous_const).continuousOn
  refine (Optimization.supEnvelope_le_iff nonempty_spectrahedronBall
    isCompact_spectrahedronBall hcont).mpr fun S hS ↦ ?_
  have hSY : 0 ≤ inner ℝ S Y.1 := ProperCone.inner_nonneg_of_mem_psdCone hS.1 Y.2
  have hXY : inner ℝ S (-X) ≤ inner ℝ S (Y.1 - X) := by
    rw [inner_sub_right, inner_neg_right]
    linarith
  have hcs := (hXY.trans (real_inner_le_norm S (Y.1 - X))).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_mem_spectrahedronBall hS))
  simpa only [dist_eq_norm, norm_sub_rev] using hcs

/-- Orthogonal projection error bound (`‖X - Π_{S^n_+}(X)‖^2 ≤ n * nonnegNegMaxEig(X)^2`,
matching lines 1163 and 1197). -/
theorem norm_sub_psdCone_proj_sq_le (X : Matrix.SymmFrobenius n) :
    ‖X - (ProperCone.psdCone n).proj X‖ ^ 2 ≤ (Fintype.card n : ℝ) * nonnegNegMaxEig X ^ 2 := by
  classical
  rw [ProperCone.norm_sub_psdCone_proj]
  by_cases hn : Nonempty n
  · have hneg_psd : -X.negPart ∈ ProperCone.psdCone n := X.neg_negPart_mem_psdCone
    have hHerm_neg : (-X.negPart).toMatrix.IsHermitian := (-X.negPart).isHermitian_toMatrix
    have hop_le : @Norm.norm (Matrix n n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm
        (-X.negPart).toMatrix ≤ nonnegNegMaxEig X := by
      rw [Matrix.PosSemidef.l2_opNorm_eq_maxEigenvalue hneg_psd]
      obtain ⟨i₀, hi₀⟩ := hHerm_neg.isGreatest_range_eigenvalues_maxEigenvalue.1
      let v : EuclideanSpace ℝ n := hHerm_neg.eigenvectorBasis i₀
      have hv1 : ‖v‖ = 1 := hHerm_neg.eigenvectorBasis.norm_eq_one i₀
      set μ : ℝ := hHerm_neg.maxEigenvalue
      have hμ_nn : 0 ≤ μ := by
        rw [← hi₀]
        exact (hHerm_neg.posSemidef_iff_eigenvalues_nonneg.mp hneg_psd) i₀
      rcases eq_or_lt_of_le hμ_nn with h0 | hpos
      · rw [← h0]
        exact nonnegNegMaxEig_nonneg X
      · have hv_eig : (-X.negPart).toMatrix *ᵥ v.ofLp = μ • v.ofLp := by
          have h := hHerm_neg.mulVec_eigenvectorBasis i₀
          change (-X.negPart).toMatrix *ᵥ v.ofLp = hHerm_neg.eigenvalues i₀ • v.ofLp at h
          rwa [hi₀] at h
        have hmul_eq : (-X).toMatrix * (-X.negPart).toMatrix =
            (-X.negPart).toMatrix * (-X.negPart).toMatrix := by
          have hpos_neg : X.posPart.toMatrix * X.negPart.toMatrix = 0 :=
            X.toMatrix_posPart_mul_toMatrix_negPart
          have hX_split : (-X).toMatrix = -X.posPart.toMatrix + -X.negPart.toMatrix := by
            conv_lhs => rw [← X.posPart_add_negPart]
            rw [map_neg, map_add, neg_add]
          rw [hX_split, add_mul, map_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hpos_neg,
            zero_add]
        have hv_norm : v.ofLp ⬝ᵥ v.ofLp = 1 := by
          have h := real_inner_self_eq_norm_sq v
          rw [hv1, one_pow, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
          exact h
        have hquad : μ ^ 2 = μ * (v.ofLp ⬝ᵥ ((-X).toMatrix *ᵥ v.ofLp)) := by
          have h1 : v.ofLp ⬝ᵥ ((-X).toMatrix *ᵥ ((-X.negPart).toMatrix *ᵥ v.ofLp)) =
              μ * (v.ofLp ⬝ᵥ ((-X).toMatrix *ᵥ v.ofLp)) := by
            rw [hv_eig, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
          have h2 : v.ofLp ⬝ᵥ ((-X).toMatrix *ᵥ ((-X.negPart).toMatrix *ᵥ v.ofLp)) = μ ^ 2 := by
            rw [Matrix.mulVec_mulVec, hmul_eq, ← Matrix.mulVec_mulVec, hv_eig, Matrix.mulVec_smul,
              hv_eig, smul_smul, dotProduct_smul, smul_eq_mul, hv_norm, mul_one, sq]
          exact h2.symm.trans h1
        have hray : v.ofLp ⬝ᵥ ((-X).toMatrix *ᵥ v.ofLp) ≤
            (-X).isHermitian_toMatrix.maxEigenvalue := by
          have h := (-X).isHermitian_toMatrix.dotProduct_le_maxEigenvalue_mul v.ofLp
          rwa [hv_norm, mul_one] at h
        have hμ_le : μ ≤ (-X).isHermitian_toMatrix.maxEigenvalue := by
          nlinarith
        have hmax_le : (-X).isHermitian_toMatrix.maxEigenvalue ≤ nonnegNegMaxEig X := by
          simp only [nonnegNegMaxEig, hn, ↓reduceDIte]
          exact le_max_right _ _
        exact hμ_le.trans hmax_le
    have hfrob_le : ‖X.negPart‖ ≤
        Real.sqrt (Fintype.card n : ℝ) *
          @Norm.norm (Matrix n n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm
            (-X.negPart).toMatrix := by
      have h1 : ‖X.negPart‖ = @Norm.norm (Matrix n n ℝ)
          Matrix.frobeniusNormedAddCommGroup.toNorm (-X.negPart).toMatrix := by
        rw [← norm_neg X.negPart]
        rfl
      rw [h1]
      exact Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm (-X.negPart).toMatrix
    have hle : ‖X.negPart‖ ≤ Real.sqrt (Fintype.card n : ℝ) * nonnegNegMaxEig X :=
      hfrob_le.trans (mul_le_mul_of_nonneg_left hop_le (Real.sqrt_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  · rw [not_nonempty_iff] at hn
    have h0 : X.negPart = 0 := Subsingleton.elim _ 0
    simp [h0]

lemma subdifferential_neg_inner_eq (S X : Matrix.SymmFrobenius n) :
    TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius n))
      (fun Y ↦ ((inner ℝ S (-Y) : ℝ) : EReal)) X = {-S} := by
  ext G
  rw [TauCeti.mem_subdifferential_coe_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun hG Y ↦ ?_⟩
  · have h1 := h (X + (G + S))
    rw [innerₗ_apply_apply, add_sub_cancel_left] at h1
    have hid : inner ℝ S (-X) + inner ℝ (G + S) G ≤ inner ℝ S (-(X + (G + S))) ↔
        inner ℝ (G + S) (G + S) ≤ 0 := by
      rw [neg_add, inner_add_right, inner_neg_right, inner_neg_right, inner_add_right,
        inner_add_left, inner_add_left, inner_add_right, inner_add_right, real_inner_comm S G]
      constructor <;> intro h' <;> linarith
    have hnorm0 : G + S = 0 := real_inner_self_nonpos.mp (hid.mp h1)
    exact eq_neg_of_add_eq_zero_left hnorm0
  · subst hG
    rw [innerₗ_apply_apply]
    simp only [inner_neg_right, inner_sub_left]
    have hxs := real_inner_comm S X
    have hys := real_inner_comm S Y
    linarith

/-- Active-spectrahedron characterization of `∂ nonnegNegMaxEig(X)`. -/
theorem subdifferential_nonnegNegMaxEig_eq (X : Matrix.SymmFrobenius n) :
    TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius n))
      (fun Y ↦ (nonnegNegMaxEig Y : EReal)) X =
      {-S | S ∈ Optimization.activeSupSet (spectrahedronBall n)
        (fun S Y ↦ inner ℝ S (-Y)) X} := by
  have heq : (fun Y : Matrix.SymmFrobenius n ↦ (nonnegNegMaxEig Y : EReal)) =
      fun Y ↦ (Optimization.supEnvelope (spectrahedronBall n)
        (fun S Z : Matrix.SymmFrobenius n ↦ inner ℝ S (-Z)) Y : EReal) :=
    funext fun Y ↦ congrArg Real.toEReal (nonnegNegMaxEig_eq_supEnvelope Y)
  have hconv : ∀ S ∈ spectrahedronBall n,
      ConvexOn ℝ Set.univ (fun Y : Matrix.SymmFrobenius n ↦ inner ℝ S (-Y)) := fun S _ ↦
    ⟨convex_univ, fun Y₁ _ Y₂ _ a b _ _ _ ↦ by
      simp only [smul_eq_mul, neg_add, inner_add_right, inner_neg_right, real_inner_smul_right]
      linarith⟩
  have hcont : ∀ Y : Matrix.SymmFrobenius n,
      ContinuousOn (fun S : Matrix.SymmFrobenius n ↦ inner ℝ S (-Y)) (spectrahedronBall n) :=
    fun _ ↦ (continuous_id.inner continuous_const).continuousOn
  rw [heq, Optimization.subdifferential_innerₗ_supEnvelope_eq_convexHull
    nonempty_spectrahedronBall isCompact_spectrahedronBall hconv hcont X]
  have hbi : (⋃ S ∈ Optimization.activeSupSet (spectrahedronBall n)
      (fun S Y ↦ inner ℝ S (-Y)) X,
      TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius n))
        (fun Y ↦ ((inner ℝ S (-Y) : ℝ) : EReal)) X) =
      {G : Matrix.SymmFrobenius n | ∃ S ∈ Optimization.activeSupSet (spectrahedronBall n)
        (fun S Y ↦ inner ℝ S (-Y)) X, -S = G} := by
    ext G
    simp only [Set.mem_iUnion, exists_prop, subdifferential_neg_inner_eq, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨S, hS, hG⟩ ↦ ⟨S, hS, hG.symm⟩, fun ⟨S, hS, hG⟩ ↦ ⟨S, hS, hG.symm⟩⟩
  rw [hbi]
  have hconv_set : Convex ℝ {G : Matrix.SymmFrobenius n |
      ∃ S ∈ Optimization.activeSupSet (spectrahedronBall n)
        (fun S Y ↦ inner ℝ S (-Y)) X, -S = G} := by
    rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩ a b ha hb hab
    refine ⟨a • S₁ + b • S₂, ⟨convex_spectrahedronBall hS₁.1 hS₂.1 ha hb hab, ?_⟩,
      by module⟩
    simp only [Optimization.mem_activeSupSet_iff] at hS₁ hS₂ ⊢
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hS₁.2, hS₂.2,
      ← add_mul, hab, one_mul]
  exact hconv_set.convexHull_eq

/-- Active-spectrahedron characterization of `∂(exactPenalty ρ)(X)` for `ρ ≥ 0`. -/
theorem subdifferential_exactPenalty_eq {ρ : ℝ} (hρ : 0 ≤ ρ) (X : Matrix.SymmFrobenius n) :
    TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius n))
      (fun Y ↦ (exactPenalty ρ Y : EReal)) X =
      {-((ρ • S : Matrix.SymmFrobenius n)) |
        S ∈ Optimization.activeSupSet (spectrahedronBall n)
          (fun S Y ↦ inner ℝ S (-Y)) X} := by
  have heq : (fun Y : Matrix.SymmFrobenius n ↦ (exactPenalty ρ Y : EReal)) =
      fun Y ↦ ((ρ * nonnegNegMaxEig Y : ℝ) : EReal) := rfl
  rw [heq, Optimization.subdifferential_innerₗ_const_mul hρ convexOn_nonnegNegMaxEig
    continuous_nonnegNegMaxEig.continuousAt, subdifferential_nonnegNegMaxEig_eq]
  ext G
  simp only [Set.mem_smul_set, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
    exact ⟨S, hS, (smul_neg ρ S).symm⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨-S, ⟨S, hS, rfl⟩, smul_neg ρ S⟩

end ExactPenaltyCone

/-! ### Overton Subdifferential (`eq:subdiff-snp`) -/

section OvertonSubdifferential

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Index type for eigenvalues of `-X` attaining `λ_max(-X)`. -/
abbrev MaxNegEigIdx [Nonempty n] (X : Matrix.SymmFrobenius n) : Type _ :=
  {i : n // (-X).isHermitian_toMatrix.eigenvalues i =
    (-X).isHermitian_toMatrix.maxEigenvalue}

lemma maxNegEigIdx_nonempty [Nonempty n] (X : Matrix.SymmFrobenius n) :
    Nonempty (MaxNegEigIdx X) := by
  obtain ⟨i, hi⟩ := (-X).isHermitian_toMatrix.isGreatest_range_eigenvalues_maxEigenvalue.1
  exact ⟨⟨i, hi⟩⟩

/-- Matrix whose columns are the orthonormal eigenvectors of `-X` attaining `λ_max(-X)`. -/
noncomputable def maxNegEigBasisMat [Nonempty n] (X : Matrix.SymmFrobenius n) :
    Matrix n (MaxNegEigIdx X) ℝ :=
  Matrix.of fun i j ↦ ((-X).isHermitian_toMatrix.eigenvectorBasis j.1).ofLp i

private lemma transpose_maxNegEigBasisMat_mul [Nonempty n] (X : Matrix.SymmFrobenius n) :
    (maxNegEigBasisMat X)ᵀ * maxNegEigBasisMat X = 1 := by
  classical
  let b := (-X).isHermitian_toMatrix.eigenvectorBasis
  ext r s
  have horth : inner ℝ (b r.1) (b s.1) = if r.1 = s.1 then (1 : ℝ) else 0 :=
    (orthonormal_iff_ite.mp b.orthonormal) r.1 s.1
  rw [PiLp.inner_apply] at horth
  simp only [Matrix.mul_apply, Matrix.transpose_apply, maxNegEigBasisMat, Matrix.of_apply,
    Matrix.one_apply]
  have hval : ∑ j, (b r.1).ofLp j * (b s.1).ofLp j = if r.1 = s.1 then (1 : ℝ) else 0 := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using horth
  rw [hval]
  by_cases hrs : r.1 = s.1
  · have hrs' : r = s := Subtype.ext hrs
    conv_lhs => simp only [hrs, ↓reduceIte]
    conv_rhs => simp only [hrs', ↓reduceIte]
  · have hrs' : r ≠ s := fun h ↦ hrs (congrArg Subtype.val h)
    conv_lhs => simp only [hrs, ↓reduceIte]
    conv_rhs => simp only [hrs', ↓reduceIte]

private lemma neg_toMatrix_mul_maxNegEigBasisMat [Nonempty n] (X : Matrix.SymmFrobenius n) :
    (-X).toMatrix * maxNegEigBasisMat X =
      (-X).isHermitian_toMatrix.maxEigenvalue • maxNegEigBasisMat X := by
  ext i j
  have hcol : ((-X).toMatrix * maxNegEigBasisMat X) i j =
      ((-X).toMatrix *ᵥ (fun k ↦ maxNegEigBasisMat X k j)) i := rfl
  have hmul : (-X).toMatrix *ᵥ (fun k ↦ maxNegEigBasisMat X k j) =
      (-X).isHermitian_toMatrix.eigenvalues j.1 • (fun k ↦ maxNegEigBasisMat X k j) :=
    (-X).isHermitian_toMatrix.mulVec_eigenvectorBasis j.1
  rw [hcol, hmul, j.2]
  rfl

/-- Spectral embedding `S_t ↦ P S_t Pᵀ` from symmetric matrices on the `λ_max(-X)` eigenspace
`MaxNegEigIdx X` into `Matrix.SymmFrobenius n`. -/
noncomputable def maxNegEigLift [Nonempty n] (X : Matrix.SymmFrobenius n)
    (St : Matrix.SymmFrobenius (MaxNegEigIdx X)) : Matrix.SymmFrobenius n :=
  Matrix.SymmFrobenius.ofIsSymm
    (maxNegEigBasisMat X * St.toMatrix * (maxNegEigBasisMat X)ᵀ)
    (by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        St.transpose_toMatrix, Matrix.mul_assoc])

@[simp] lemma toMatrix_maxNegEigLift [Nonempty n] (X : Matrix.SymmFrobenius n)
    (St : Matrix.SymmFrobenius (MaxNegEigIdx X)) :
    (maxNegEigLift X St).toMatrix =
      maxNegEigBasisMat X * St.toMatrix * (maxNegEigBasisMat X)ᵀ :=
  rfl

lemma maxNegEigLift_mem_psdCone [Nonempty n] {X : Matrix.SymmFrobenius n}
    {St : Matrix.SymmFrobenius (MaxNegEigIdx X)}
    (hSt : St ∈ ProperCone.psdCone (MaxNegEigIdx X)) :
    maxNegEigLift X St ∈ ProperCone.psdCone n := by
  rw [ProperCone.mem_psdCone_iff, toMatrix_maxNegEigLift]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hSt.mul_mul_conjTranspose_same (maxNegEigBasisMat X)

lemma trace_maxNegEigLift [Nonempty n] {X : Matrix.SymmFrobenius n}
    (St : Matrix.SymmFrobenius (MaxNegEigIdx X)) :
    (maxNegEigLift X St).toMatrix.trace = St.toMatrix.trace := by
  rw [toMatrix_maxNegEigLift, Matrix.trace_mul_cycle, transpose_maxNegEigBasisMat_mul,
    Matrix.one_mul]

lemma inner_maxNegEigLift_neg [Nonempty n] {X : Matrix.SymmFrobenius n}
    (St : Matrix.SymmFrobenius (MaxNegEigIdx X)) :
    inner ℝ (maxNegEigLift X St) (-X) =
      (-X).isHermitian_toMatrix.maxEigenvalue * St.toMatrix.trace := by
  let P := maxNegEigBasisMat X
  let μ := (-X).isHermitian_toMatrix.maxEigenvalue
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul, toMatrix_maxNegEigLift]
  calc (P * St.toMatrix * Pᵀ * (-X).toMatrix).trace
      = (P * (St.toMatrix * (Pᵀ * (-X).toMatrix))).trace := by simp only [Matrix.mul_assoc]
    _ = ((St.toMatrix * (Pᵀ * (-X).toMatrix)) * P).trace := Matrix.trace_mul_comm _ _
    _ = (St.toMatrix * (Pᵀ * ((-X).toMatrix * P))).trace := by simp only [Matrix.mul_assoc]
    _ = (St.toMatrix * (Pᵀ * (μ • P))).trace := by rw [neg_toMatrix_mul_maxNegEigBasisMat]
    _ = (μ • St.toMatrix).trace := by
        rw [Matrix.mul_smul, transpose_maxNegEigBasisMat_mul, Matrix.mul_smul, Matrix.mul_one]
    _ = μ * St.toMatrix.trace := by rw [Matrix.trace_smul, smul_eq_mul]

private lemma exists_maxNegEigLift_of_eigZero [Nonempty n] (X : Matrix.SymmFrobenius n)
    {S : Matrix.SymmFrobenius n} (hS : S ∈ ProperCone.psdCone n)
    (hzero : ∀ k : n,
      (-X).isHermitian_toMatrix.eigenvalues k ≠ (-X).isHermitian_toMatrix.maxEigenvalue →
      ((-X).isHermitian_toMatrix.eigenvectorBasis k).ofLp ⬝ᵥ S.toMatrix *ᵥ
        ((-X).isHermitian_toMatrix.eigenvectorBasis k).ofLp = 0) :
    ∃ St ∈ ProperCone.psdCone (MaxNegEigIdx X),
      St.toMatrix.trace = S.toMatrix.trace ∧ maxNegEigLift X St = S := by
  classical
  let P := maxNegEigBasisMat X
  let b := (-X).isHermitian_toMatrix.eigenvectorBasis
  let St : Matrix.SymmFrobenius (MaxNegEigIdx X) :=
    Matrix.SymmFrobenius.ofIsSymm (Pᵀ * S.toMatrix * P) (by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        S.transpose_toMatrix, Matrix.mul_assoc])
  have hSt_psd : St ∈ ProperCone.psdCone (MaxNegEigIdx X) := by
    rw [ProperCone.mem_psdCone_iff]
    change (Pᵀ * S.toMatrix * P).PosSemidef
    have hmul := (ProperCone.mem_psdCone_iff.mp hS).mul_mul_conjTranspose_same Pᵀ
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using hmul
  have hSmul0 : ∀ k : n,
      (-X).isHermitian_toMatrix.eigenvalues k ≠ (-X).isHermitian_toMatrix.maxEigenvalue →
      S.toMatrix *ᵥ (b k).ofLp = 0 := fun k hk ↦
    (ProperCone.mem_psdCone_iff.mp hS).dotProduct_mulVec_zero_iff.mp
      (by simpa only [star_trivial] using hzero k hk)
  have hPtk_single (k : n)
      (hk : (-X).isHermitian_toMatrix.eigenvalues k = (-X).isHermitian_toMatrix.maxEigenvalue) :
      Pᵀ *ᵥ (b k).ofLp = Pi.single (⟨k, hk⟩ : MaxNegEigIdx X) (1 : ℝ) := by
    ext q
    have horth : inner ℝ (b q.1) (b k) = if q.1 = k then (1 : ℝ) else 0 :=
      (orthonormal_iff_ite.mp b.orthonormal) q.1 k
    rw [PiLp.inner_apply] at horth
    have hrow : (Pᵀ *ᵥ (b k).ofLp) q = ∑ j, (b k).ofLp j * (b q.1).ofLp j := by
      simp only [Matrix.mulVec, Matrix.transpose_apply, P, maxNegEigBasisMat, Matrix.of_apply,
        dotProduct, b]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hrow]
    have hval : ∑ j, (b k).ofLp j * (b q.1).ofLp j = if q.1 = k then (1 : ℝ) else 0 := by
      simpa only [RCLike.inner_apply, conj_trivial] using horth
    rw [hval, Pi.single_apply]
    by_cases hqk : q.1 = k
    · have hqp : q = ⟨k, hk⟩ := Subtype.ext hqk
      conv_lhs => simp only [hqk, ↓reduceIte]
      conv_rhs => simp only [hqp, ↓reduceIte]
    · have hqp : q ≠ ⟨k, hk⟩ := fun h ↦ hqk (congrArg Subtype.val h)
      conv_lhs => simp only [hqk, ↓reduceIte]
      conv_rhs => simp only [hqp, ↓reduceIte]
  have hPsingle (k : n)
      (hk : (-X).isHermitian_toMatrix.eigenvalues k = (-X).isHermitian_toMatrix.maxEigenvalue) :
      P *ᵥ (Pi.single (⟨k, hk⟩ : MaxNegEigIdx X) (1 : ℝ)) = (b k).ofLp := by
    ext i
    simp [P, maxNegEigBasisMat, b]
  have hLift : maxNegEigLift X St = S := by
    apply Matrix.SymmFrobenius.toMatrix_injective
    rw [toMatrix_maxNegEigLift]
    change P * (Pᵀ * S.toMatrix * P) * Pᵀ = S.toMatrix
    suffices hvec : ∀ v : EuclideanSpace ℝ n,
        ((P * (Pᵀ * S.toMatrix * P) * Pᵀ) *ᵥ v.ofLp) = S.toMatrix *ᵥ v.ofLp by
      ext i j
      have hv := congrFun (hvec (EuclideanSpace.single j (1 : ℝ))) i
      simpa [EuclideanSpace.single, Matrix.mulVec_single, mul_one] using hv
    intro v
    have hv_exp : v = ∑ k : n, inner ℝ (b k) v • b k := (b.sum_repr' v).symm
    have hlin (M : Matrix n n ℝ) :
        M *ᵥ v.ofLp = ∑ k : n, inner ℝ (b k) v • (M *ᵥ (b k).ofLp) := by
      conv_lhs => rw [hv_exp]
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul]
    rw [hlin, hlin]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    by_cases hk :
        (-X).isHermitian_toMatrix.eigenvalues k = (-X).isHermitian_toMatrix.maxEigenvalue
    · have hproj : P *ᵥ (Pᵀ *ᵥ (S.toMatrix *ᵥ (b k).ofLp)) = S.toMatrix *ᵥ (b k).ofLp := by
        let xvec : EuclideanSpace ℝ n := WithLp.toLp 2 (S.toMatrix *ᵥ (b k).ofLp)
        have hxb_exp : xvec = ∑ r : n, inner ℝ (b r) xvec • b r := (b.sum_repr' xvec).symm
        have hcoeff_zero : ∀ r : n,
            (-X).isHermitian_toMatrix.eigenvalues r ≠ (-X).isHermitian_toMatrix.maxEigenvalue →
            inner ℝ (b r) xvec = 0 := fun r hr ↦ by
          have hSr := hSmul0 r hr
          have hsym : inner ℝ (b r) xvec =
              inner ℝ (WithLp.toLp 2 (S.toMatrix *ᵥ (b r).ofLp)) (b k) := by
            simp only [xvec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec,
              dotProduct, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
            rw [S.toMatrix_apply_comm c a]
            ring
          rw [hsym, hSr, PiLp.inner_apply]
          simp
        calc P *ᵥ (Pᵀ *ᵥ (S.toMatrix *ᵥ (b k).ofLp))
            = ∑ r : n, inner ℝ (b r) xvec • (P *ᵥ (Pᵀ *ᵥ (b r).ofLp)) := by
                conv_lhs =>
                  rw [show S.toMatrix *ᵥ (b k).ofLp = xvec.ofLp from rfl, hxb_exp]
                simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul]
          _ = ∑ r : n, inner ℝ (b r) xvec • (b r).ofLp := by
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                by_cases hrm :
                    (-X).isHermitian_toMatrix.eigenvalues r =
                      (-X).isHermitian_toMatrix.maxEigenvalue
                · rw [hPtk_single r hrm, hPsingle r hrm]
                · rw [hcoeff_zero r hrm, zero_smul, zero_smul]
          _ = (∑ r : n, inner ℝ (b r) xvec • b r).ofLp := by
                simp [WithLp.ofLp_sum, WithLp.ofLp_smul]
          _ = S.toMatrix *ᵥ (b k).ofLp := by rw [← hxb_exp]
      simp only [← Matrix.mulVec_mulVec]
      rw [hPtk_single k hk, hPsingle k hk, hproj]
    · have hPtk : Pᵀ *ᵥ (b k).ofLp = 0 := by
        ext q
        have hne : q.1 ≠ k := fun h ↦ hk (h ▸ q.2)
        have horth : inner ℝ (b q.1) (b k) = 0 := b.orthonormal.2 hne
        rw [PiLp.inner_apply] at horth
        simpa only [Matrix.mulVec, Matrix.transpose_apply, P, maxNegEigBasisMat, Matrix.of_apply,
          dotProduct, Pi.zero_apply, RCLike.inner_apply, conj_trivial, mul_comm] using horth
      simp only [← Matrix.mulVec_mulVec]
      rw [hPtk, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero,
        hSmul0 k hk]
  refine ⟨St, hSt_psd, ?_, hLift⟩
  rw [← trace_maxNegEigLift St, hLift]

/-- **Overton subdifferential formula (`eq:subdiff-snp`)**: for `ρ ≥ 0` and nonempty `n`,
`∂(exactPenalty ρ)(X)` equals:
1. `{0}` if `λ_min(X) > 0`;
2. `{-ρ • (P S_t Pᵀ) | S_t ∈ S^t_+, tr(S_t) ≤ 1}` if `λ_min(X) = 0`;
3. `{-ρ • (P S_t Pᵀ) | S_t ∈ S^t_+, tr(S_t) = 1}` if `λ_min(X) < 0`. -/
theorem subdifferential_exactPenalty_eq_overton [Nonempty n] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (X : Matrix.SymmFrobenius n) :
    TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius n))
      (fun Y ↦ (exactPenalty ρ Y : EReal)) X =
      if 0 < X.isHermitian_toMatrix.minEigenvalue then {0}
      else if X.isHermitian_toMatrix.minEigenvalue = 0 then
        {-((ρ • maxNegEigLift X St : Matrix.SymmFrobenius n)) |
          (St : Matrix.SymmFrobenius (MaxNegEigIdx X))
          (_ : St ∈ ProperCone.psdCone (MaxNegEigIdx X) ∧ St.toMatrix.trace ≤ 1)}
      else
        {-((ρ • maxNegEigLift X St : Matrix.SymmFrobenius n)) |
          (St : Matrix.SymmFrobenius (MaxNegEigIdx X))
          (_ : St ∈ ProperCone.psdCone (MaxNegEigIdx X) ∧ St.toMatrix.trace = 1)} := by
  classical
  rw [subdifferential_exactPenalty_eq hρ X]
  let M : ℝ := (-X).isHermitian_toMatrix.maxEigenvalue
  have hM : M = -X.isHermitian_toMatrix.minEigenvalue := by
    simpa [M] using X.isHermitian_toMatrix.maxEigenvalue_neg
  let b := (-X).isHermitian_toMatrix.eigenvectorBasis
  by_cases hgt : 0 < X.isHermitian_toMatrix.minEigenvalue
  · simp only [hgt, ↓reduceIte]
    have hMneg : M < 0 := by linarith
    have hnonneg0 : nonnegNegMaxEig X = 0 := by
      rw [nonnegNegMaxEig_eq_zero_iff, ProperCone.mem_psdCone_iff]
      exact (X.isHermitian_toMatrix.posSemidef_iff_minEigenvalue_nonneg).mpr hgt.le
    ext G
    simp only [Set.mem_ofPred_eq, Optimization.mem_activeSupSet_iff,
      ← nonnegNegMaxEig_eq_supEnvelope, mem_spectrahedronBall_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hG ↦ ?_⟩
    · rintro ⟨S, ⟨⟨hS_psd, _⟩, hact⟩, rfl⟩
      rw [hnonneg0, inner_neg_eq_sum_eigenvalues] at hact
      have hterm_nn : ∀ i ∈ Finset.univ, 0 ≤ -((-X).isHermitian_toMatrix.eigenvalues i *
          ((b i).ofLp ⬝ᵥ S.toMatrix *ᵥ (b i).ofLp)) := fun i _ ↦ by
        have hqi : 0 ≤ (b i).ofLp ⬝ᵥ S.toMatrix *ᵥ (b i).ofLp := by
          simpa only [star_trivial] using
            (ProperCone.mem_psdCone_iff.mp hS_psd).dotProduct_mulVec_nonneg _
        have hμ : (-X).isHermitian_toMatrix.eigenvalues i < 0 :=
          ((-X).isHermitian_toMatrix.eigenvalues_le_maxEigenvalue i).trans_lt hMneg
        nlinarith
      have hsum0 : ∑ i : n, -((-X).isHermitian_toMatrix.eigenvalues i *
          ((b i).ofLp ⬝ᵥ S.toMatrix *ᵥ (b i).ofLp)) = 0 := by
        rw [Finset.sum_neg_distrib, hact, neg_zero]
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0
      have htr0 : S.toMatrix.trace = 0 := by
        rw [trace_eq_sum_quad_eigenvectorBasis X S]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hmi := hterm0 i (Finset.mem_univ i)
        have hμ : (-X).isHermitian_toMatrix.eigenvalues i ≠ 0 :=
          (((-X).isHermitian_toMatrix.eigenvalues_le_maxEigenvalue i).trans_lt hMneg).ne
        have : (-X).isHermitian_toMatrix.eigenvalues i *
            ((b i).ofLp ⬝ᵥ S.toMatrix *ᵥ (b i).ofLp) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hμ
      have hS0 : S = 0 := (trace_eq_zero_iff_eq_zero_of_mem_psdCone hS_psd).mp htr0
      simp [hS0]
    · subst hG
      refine ⟨0, ⟨⟨(ProperCone.psdCone n).zero_mem, by simp⟩, ?_⟩, by simp⟩
      rw [hnonneg0, inner_zero_left]
  · simp only [hgt, ↓reduceIte]
    by_cases heq0 : X.isHermitian_toMatrix.minEigenvalue = 0
    · simp only [heq0, ↓reduceIte]
      have hM0 : M = 0 := by linarith
      have hnonneg0 : nonnegNegMaxEig X = 0 := by
        rw [nonnegNegMaxEig_eq_zero_iff, ProperCone.mem_psdCone_iff]
        exact X.isHermitian_toMatrix.posSemidef_iff_minEigenvalue_nonneg.mpr heq0.symm.le
      ext G
      simp only [Set.mem_ofPred_eq, Optimization.mem_activeSupSet_iff,
        ← nonnegNegMaxEig_eq_supEnvelope, mem_spectrahedronBall_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨S, ⟨⟨hS_psd, hStr⟩, hact⟩, rfl⟩
        rw [hnonneg0, inner_neg_eq_sum_eigenvalues] at hact
        have hterm_nn : ∀ i ∈ Finset.univ, 0 ≤ -((-X).isHermitian_toMatrix.eigenvalues i *
            ((b i).ofLp ⬝ᵥ S.toMatrix *ᵥ (b i).ofLp)) := fun i _ ↦ by
          have hqi : 0 ≤ (b i).ofLp ⬝ᵥ S.toMatrix *ᵥ (b i).ofLp := by
            simpa only [star_trivial] using
              (ProperCone.mem_psdCone_iff.mp hS_psd).dotProduct_mulVec_nonneg _
          have hμ : (-X).isHermitian_toMatrix.eigenvalues i ≤ 0 :=
            ((-X).isHermitian_toMatrix.eigenvalues_le_maxEigenvalue i).trans_eq hM0
          nlinarith
        have hsum0 : ∑ i : n, -((-X).isHermitian_toMatrix.eigenvalues i *
            ((b i).ofLp ⬝ᵥ S.toMatrix *ᵥ (b i).ofLp)) = 0 := by
          rw [Finset.sum_neg_distrib, hact, neg_zero]
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0
        obtain ⟨St, hSt_psd, hSt_tr, hLift⟩ :=
          exists_maxNegEigLift_of_eigZero X hS_psd fun k hk ↦ by
          have hk' := hterm0 k (Finset.mem_univ k)
          have hμ : (-X).isHermitian_toMatrix.eigenvalues k ≠ 0 := by rwa [← hM0]
          have : (-X).isHermitian_toMatrix.eigenvalues k *
              ((b k).ofLp ⬝ᵥ S.toMatrix *ᵥ (b k).ofLp) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left hμ
        exact ⟨St, ⟨hSt_psd, hSt_tr.symm ▸ hStr⟩, by rw [hLift]⟩
      · rintro ⟨St, ⟨hSt_psd, hSt_tr⟩, rfl⟩
        refine ⟨maxNegEigLift X St,
          ⟨⟨maxNegEigLift_mem_psdCone hSt_psd, by rw [trace_maxNegEigLift]; exact hSt_tr⟩, ?_⟩,
          rfl⟩
        have h_in := inner_maxNegEigLift_neg St
        have hM' : (-X).isHermitian_toMatrix.maxEigenvalue = 0 := by convert hM0
        rw [h_in, hnonneg0]
        exact mul_eq_zero_of_left hM' _
    · simp only [heq0, ↓reduceIte]
      have hmin_lt : X.isHermitian_toMatrix.minEigenvalue < 0 :=
        lt_of_le_of_ne (not_lt.mp hgt) heq0
      have hM_pos : 0 < M := by linarith
      have hnonnegM : nonnegNegMaxEig X = M := by
        simp only [nonnegNegMaxEig, ‹Nonempty n›, ↓reduceDIte]
        convert max_eq_right hM_pos.le
      ext G
      simp only [Set.mem_ofPred_eq, Optimization.mem_activeSupSet_iff,
        ← nonnegNegMaxEig_eq_supEnvelope, mem_spectrahedronBall_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨S, ⟨⟨hS_psd, hStr⟩, hact⟩, rfl⟩
        rw [hnonnegM, inner_neg_eq_sum_eigenvalues] at hact
        have hgap_nn : ∀ i ∈ Finset.univ, 0 ≤ (M - (-X).isHermitian_toMatrix.eigenvalues i) *
            ((b i).ofLp ⬝ᵥ S.toMatrix *ᵥ (b i).ofLp) := fun i _ ↦ by
          have hqi : 0 ≤ (b i).ofLp ⬝ᵥ S.toMatrix *ᵥ (b i).ofLp := by
            simpa only [star_trivial] using
              (ProperCone.mem_psdCone_iff.mp hS_psd).dotProduct_mulVec_nonneg _
          have hle := (-X).isHermitian_toMatrix.eigenvalues_le_maxEigenvalue i
          exact mul_nonneg (sub_nonneg.mpr hle) hqi
        have hsum_id : (∑ i : n, (M - (-X).isHermitian_toMatrix.eigenvalues i) *
            ((b i).ofLp ⬝ᵥ S.toMatrix *ᵥ (b i).ofLp)) + M * (1 - S.toMatrix.trace) = 0 := by
          have htr := trace_eq_sum_quad_eigenvectorBasis X S
          dsimp only at htr
          simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [← htr]
          linarith
        have hrest_nn : 0 ≤ M * (1 - S.toMatrix.trace) :=
          mul_nonneg hM_pos.le (sub_nonneg.mpr hStr)
        have hsum_zero : ∑ i : n, (M - (-X).isHermitian_toMatrix.eigenvalues i) *
            ((b i).ofLp ⬝ᵥ S.toMatrix *ᵥ (b i).ofLp) = 0 := by
          linarith [Finset.sum_nonneg hgap_nn]
        have htr_eq : S.toMatrix.trace = 1 := by
          have hMtr : M * (1 - S.toMatrix.trace) = 0 := by linarith
          linarith [(mul_eq_zero.mp hMtr).resolve_left hM_pos.ne']
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hgap_nn).mp hsum_zero
        obtain ⟨St, hSt_psd, hSt_tr, hLift⟩ :=
          exists_maxNegEigLift_of_eigZero X hS_psd fun k hk ↦ by
          have hk' := hterm0 k (Finset.mem_univ k)
          exact (mul_eq_zero.mp hk').resolve_left (sub_ne_zero.mpr (Ne.symm hk))
        exact ⟨St, ⟨hSt_psd, hSt_tr.trans htr_eq⟩, by rw [hLift]⟩
      · rintro ⟨St, ⟨hSt_psd, hSt_tr⟩, rfl⟩
        refine ⟨maxNegEigLift X St,
          ⟨⟨maxNegEigLift_mem_psdCone hSt_psd,
            by rw [trace_maxNegEigLift]; exact hSt_tr.le⟩, ?_⟩, rfl⟩
        have h_in := inner_maxNegEigLift_neg St
        rw [h_in, hnonnegM, hSt_tr, mul_one]

end OvertonSubdifferential

/-! ### Subdifferential Preimages (`prop:preimage-conek`, `prop:inverse-g`, `Example B.1`) -/

section PreimageEquivalence

variable {n : Type*} [Fintype n]

/-- **Preimage characterization (`prop:preimage-conek`, `eq:preimage-normal-coneK`)**:
for any `S ∈ S^n_+` and `ρ > tr(S)`,
`(∂l)⁻¹(-S) = (∂δ_{S^n_+})⁻¹(-S) = N_{(S^n_+)°}(-S)`. -/
theorem preimage_subdifferential_exactPenalty_eq {ρ : ℝ} {S : Matrix.SymmFrobenius n}
    (hS : S ∈ ProperCone.psdCone n) (hρ : S.toMatrix.trace < ρ) :
    {X : Matrix.SymmFrobenius n |
        -S ∈ TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius n))
          (fun Y ↦ (exactPenalty ρ Y : EReal)) X} =
      {X : Matrix.SymmFrobenius n |
        -S ∈ TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius n))
          (MonotoneOperator.indicatorEReal (ProperCone.psdCone n : Set _)) X} ∧
      {X : Matrix.SymmFrobenius n |
        -S ∈ TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius n))
          (MonotoneOperator.indicatorEReal (ProperCone.psdCone n : Set _)) X} =
        VariationalAnalysis.convexNormalCone ((ProperCone.psdCone n).polar : Set _) (-S) := by
  have htr_nn : 0 ≤ S.toMatrix.trace := trace_nonneg_of_mem_psdCone hS
  have hρ_pos : 0 < ρ := htr_nn.trans_lt hρ
  have hN_eq :
      {X : Matrix.SymmFrobenius n |
        -S ∈ TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius n))
          (MonotoneOperator.indicatorEReal (ProperCone.psdCone n : Set _)) X} =
        VariationalAnalysis.convexNormalCone ((ProperCone.psdCone n).polar : Set _) (-S) := by
    rw [MonotoneOperator.subdifferential_indicatorEReal_eq_convexNormalCone,
      convexNormalCone_polar_psdCone_eq hS]
    ext X
    exact neg_mem_convexNormalCone_psdCone_iff hS
  refine ⟨?_, hN_eq⟩
  rw [hN_eq, convexNormalCone_polar_psdCone_eq hS]
  ext X
  simp only [Set.mem_ofPred_eq, subdifferential_exactPenalty_eq hρ_pos.le X,
    Optimization.mem_activeSupSet_iff, ← nonnegNegMaxEig_eq_supEnvelope, mem_spectrahedronBall_iff]
  constructor
  · rintro ⟨T, ⟨⟨hT_psd, hT_tr⟩, hT_act⟩, hTS⟩
    have hT_eq : T = ρ⁻¹ • S := by
      have h1 : ρ • T = S := neg_inj.mp hTS
      rw [← h1, inv_smul_smul₀ hρ_pos.ne']
    have hT_tr_lt : T.toMatrix.trace < 1 := by
      rw [hT_eq, map_smul, Matrix.trace_smul, smul_eq_mul]
      exact (mul_lt_mul_of_pos_left hρ (inv_pos.mpr hρ_pos)).trans_eq
        (inv_mul_cancel₀ hρ_pos.ne')
    have hnonneg0 : nonnegNegMaxEig X = 0 := by
      rcases eq_or_ne T 0 with rfl | hT0
      · simpa only [inner_zero_left] using hT_act.symm
      · have hTtr_pos : 0 < T.toMatrix.trace :=
          lt_of_le_of_ne (trace_nonneg_of_mem_psdCone hT_psd)
            (Ne.symm (mt (trace_eq_zero_iff_eq_zero_of_mem_psdCone hT_psd).mp hT0))
        let r : ℝ := (T.toMatrix.trace)⁻¹
        have hr_gt : 1 < r := one_lt_inv₀ hTtr_pos |>.mpr hT_tr_lt
        have hrT_psd : r • T ∈ ProperCone.psdCone n :=
          (ProperCone.psdCone n).smul_mem hT_psd (by positivity)
        have hrT_le : inner ℝ (r • T) (-X) ≤ nonnegNegMaxEig X := by
          have hle := inner_neg_le_nonnegNegMaxEig_mul_trace X hrT_psd
          have htr1 : (r • T).toMatrix.trace = 1 := by
            rw [map_smul, Matrix.trace_smul, smul_eq_mul]
            exact inv_mul_cancel₀ hTtr_pos.ne'
          rwa [htr1, mul_one] at hle
        rw [real_inner_smul_left, hT_act] at hrT_le
        have hle0 : (r - 1) * nonnegNegMaxEig X ≤ 0 := by linarith
        exact le_antisymm (nonpos_of_mul_nonpos_right hle0 (sub_pos.mpr hr_gt))
          (nonnegNegMaxEig_nonneg X)
    refine ⟨nonnegNegMaxEig_eq_zero_iff.mp hnonneg0, ?_⟩
    rw [hT_eq, real_inner_smul_left, inner_neg_right, hnonneg0] at hT_act
    have hmul0 : -(ρ⁻¹ * inner ℝ S X) = 0 := by linarith
    have hSX : inner ℝ S X = 0 := by
      have : ρ⁻¹ * inner ℝ S X = 0 := neg_eq_zero.mp hmul0
      exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hρ_pos.ne')
    rwa [real_inner_comm] at hSX
  · rintro ⟨hX, hXS⟩
    refine ⟨ρ⁻¹ • S, ⟨⟨(ProperCone.psdCone n).smul_mem hS (inv_nonneg.mpr hρ_pos.le), ?_⟩, ?_⟩, ?_⟩
    · rw [map_smul, Matrix.trace_smul, smul_eq_mul]
      exact ((mul_lt_mul_of_pos_left hρ (inv_pos.mpr hρ_pos)).trans_eq
        (inv_mul_cancel₀ hρ_pos.ne')).le
    · rw [real_inner_comm] at hXS
      rw [real_inner_smul_left, inner_neg_right, hXS, neg_zero, mul_zero,
        nonnegNegMaxEig_of_mem_psdCone hX]
    · rw [smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul]

/-- Zero-subgradient preimage `(∂l)⁻¹(0) = S^n_+` for `ρ > 0` (`prop:inverse-g`, part 1). -/
theorem preimage_subdifferential_exactPenalty_zero {ρ : ℝ} (hρ : 0 < ρ) :
    {X : Matrix.SymmFrobenius n |
        (0 : Matrix.SymmFrobenius n) ∈
          TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius n))
            (fun Y ↦ (exactPenalty ρ Y : EReal)) X} =
      (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) := by
  have hpre := preimage_subdifferential_exactPenalty_eq (n := n) (ρ := ρ)
    (ProperCone.psdCone n).zero_mem (by simpa using hρ)
  simp only [neg_zero] at hpre
  rw [hpre.1, hpre.2, ← neg_zero,
    convexNormalCone_polar_psdCone_eq (ProperCone.psdCone n).zero_mem]
  ext X
  simp

/-- Block-compression preimage equivalence (`prop:inverse-g`, part 2):
for `Z ∈ S^n_+` with `ρ > tr(Z)`, `(∂l)⁻¹(-Z) = (∂δ_{S^n_+})⁻¹(-Z) = Φ(S^{n-r}_+)`. -/
theorem preimage_subdifferential_exactPenalty_eq_image_eigCompressionMap [DecidableEq n]
    {ρ : ℝ} {Z : Matrix.SymmFrobenius n} (hZ : Z ∈ ProperCone.psdCone n)
    (hρ : Z.toMatrix.trace < ρ) :
    {X : Matrix.SymmFrobenius n |
        -Z ∈ TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius n))
          (fun Y ↦ (exactPenalty ρ Y : EReal)) X} =
      {X : Matrix.SymmFrobenius n |
        -Z ∈ VariationalAnalysis.convexNormalCone (ProperCone.psdCone n : Set _) X} ∧
      {X : Matrix.SymmFrobenius n |
        -Z ∈ TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius n))
          (fun Y ↦ (exactPenalty ρ Y : EReal)) X} =
        eigCompressionMap Z '' (ProperCone.psdCone (ZeroEigIdx Z) : Set _) := by
  have hpre := preimage_subdifferential_exactPenalty_eq hZ hρ
  rw [MonotoneOperator.subdifferential_indicatorEReal_eq_convexNormalCone] at hpre
  exact ⟨hpre.1, hpre.1.trans (hpre.2.trans (image_eigCompressionMap_psdCone_eq hZ).symm)⟩

/-- Scalar 1D penalty `l₁(x) = 2 * max 0 (-x)` from `Example B.1` (Appendix B.1). -/
def scalarExamplePenalty (x : ℝ) : ℝ := 2 * max 0 (-x)

private lemma scalarExamplePenalty_subdiff (x : ℝ) :
    TauCeti.subdifferential (innerₗ ℝ) (fun y : ℝ ↦ (scalarExamplePenalty y : EReal)) x =
      if 0 < x then {0} else if x = 0 then Set.Icc (-2 : ℝ) 0 else {-2} := by
  ext g
  rw [TauCeti.mem_subdifferential_coe_iff]
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
  by_cases hx_pos : 0 < x
  · simp only [hx_pos, ↓reduceIte, Set.mem_singleton_iff]
    have hlx : scalarExamplePenalty x = 0 := by
      simp [scalarExamplePenalty, max_eq_left (by linarith : -x ≤ 0)]
    refine ⟨fun h ↦ ?_, fun hg y ↦ ?_⟩
    · have h1 := h (2 * x)
      have h2 := h (x / 2)
      have hl1 : scalarExamplePenalty (2 * x) = 0 := by
        simp [scalarExamplePenalty, max_eq_left (by linarith : -(2 * x) ≤ 0)]
      have hl2 : scalarExamplePenalty (x / 2) = 0 := by
        simp [scalarExamplePenalty, max_eq_left (by linarith : -(x / 2) ≤ 0)]
      rw [hlx, hl1] at h1
      rw [hlx, hl2] at h2
      nlinarith
    · subst hg
      have hnn : 0 ≤ scalarExamplePenalty y := by
        dsimp [scalarExamplePenalty]
        exact mul_nonneg zero_le_two (le_max_left _ _)
      linarith
  · simp only [hx_pos, ↓reduceIte]
    by_cases hx0 : x = 0
    · simp only [hx0, ↓reduceIte, Set.mem_Icc]
      subst hx0
      have hl0 : scalarExamplePenalty 0 = 0 := by simp [scalarExamplePenalty]
      refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hg1, hg2⟩ y ↦ ?_⟩
      · have h1 := h (-1)
        have hl1 : scalarExamplePenalty (-1) = 2 := by norm_num [scalarExamplePenalty]
        rw [hl0, hl1] at h1
        linarith
      · have h1 := h 1
        have hl1 : scalarExamplePenalty 1 = 0 := by norm_num [scalarExamplePenalty]
        rw [hl0, hl1] at h1
        linarith
      · rw [hl0, sub_zero, zero_add]
        rcases le_total 0 y with hy | hy
        · have hl : scalarExamplePenalty y = 0 := by
            simp [scalarExamplePenalty, max_eq_left (by linarith : -y ≤ 0)]
          rw [hl]
          nlinarith
        · have hl : scalarExamplePenalty y = -2 * y := by
            have : max 0 (-y) = -y := max_eq_right (by linarith)
            dsimp [scalarExamplePenalty]
            linarith
          rw [hl]
          nlinarith
    · simp only [hx0, ↓reduceIte, Set.mem_singleton_iff]
      have hx_neg : x < 0 := lt_of_le_of_ne (not_lt.mp hx_pos) hx0
      have hlx : scalarExamplePenalty x = -2 * x := by
        have : max 0 (-x) = -x := max_eq_right (by linarith)
        dsimp [scalarExamplePenalty]
        linarith
      refine ⟨fun h ↦ ?_, fun hg y ↦ ?_⟩
      · have h1 := h (x / 2)
        have h2 := h (2 * x)
        have hl1 : scalarExamplePenalty (x / 2) = -2 * (x / 2) := by
          have : max 0 (-(x / 2)) = -(x / 2) := max_eq_right (by linarith)
          dsimp [scalarExamplePenalty]
          linarith
        have hl2 : scalarExamplePenalty (2 * x) = -2 * (2 * x) := by
          have : max 0 (-(2 * x)) = -(2 * x) := max_eq_right (by linarith)
          dsimp [scalarExamplePenalty]
          linarith
        rw [hlx, hl1] at h1
        rw [hlx, hl2] at h2
        nlinarith
      · subst hg
        rcases le_total 0 y with hy | hy
        · have hl : scalarExamplePenalty y = 0 := by
            simp [scalarExamplePenalty, max_eq_left (by linarith : -y ≤ 0)]
          rw [hl, hlx]
          nlinarith
        · have hl : scalarExamplePenalty y = -2 * y := by
            have : max 0 (-y) = -y := max_eq_right (by linarith)
            dsimp [scalarExamplePenalty]
            linarith
          rw [hl, hlx]
          linarith

private lemma scalarIndicator_subdiff (x : ℝ) :
    TauCeti.subdifferential (innerₗ ℝ)
      (MonotoneOperator.indicatorEReal (Set.Ici (0 : ℝ))) x =
      if 0 < x then {0} else if x = 0 then Set.Iic (0 : ℝ) else ∅ := by
  rw [MonotoneOperator.subdifferential_indicatorEReal_eq_convexNormalCone]
  ext g
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  simp only [Set.mem_Ici, RCLike.inner_apply, conj_trivial]
  by_cases hx_pos : 0 < x
  · simp only [hx_pos, ↓reduceIte, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hg ↦ ⟨hx_pos.le, fun y _ ↦ by simp [hg]⟩⟩
    have h1 := h (2 * x) (by linarith)
    have h2 := h (x / 2) (by linarith)
    nlinarith
  · simp only [hx_pos, ↓reduceIte]
    by_cases hx0 : x = 0
    · simp only [hx0, ↓reduceIte, Set.mem_Iic]
      subst hx0
      refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hg ↦ ⟨le_rfl, fun y hy ↦ ?_⟩⟩
      · have h1 := h 1 zero_le_one
        linarith
      · rw [sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos hy hg
    · simp only [hx0, ↓reduceIte]
      simp only [Set.mem_empty_iff_false, iff_false, not_and]
      intro hx_nn
      exact False.elim (hx0 (le_antisymm (not_lt.mp hx_pos) hx_nn))

/-- **`Example B.1` (Appendix B.1)**: explicit subdifferentials and preimage sets for the scalar
exact penalty `l₁(x) = 2 max(0, -x)` and `δ_{ℝ_+}(x)`, showing `(∂l₁)⁻¹(-z) = (∂δ_{ℝ_+})⁻¹(-z)`
holds if and only if `z < 2`. -/
theorem scalarExamplePenalty_subdifferential_and_preimage :
    (∀ x : ℝ,
      TauCeti.subdifferential (innerₗ ℝ) (fun y : ℝ ↦ (scalarExamplePenalty y : EReal)) x =
        if 0 < x then {0} else if x = 0 then Set.Icc (-2 : ℝ) 0 else {-2}) ∧
    (∀ x : ℝ,
      TauCeti.subdifferential (innerₗ ℝ)
        (MonotoneOperator.indicatorEReal (Set.Ici (0 : ℝ))) x =
        if 0 < x then {0} else if x = 0 then Set.Iic (0 : ℝ) else ∅) ∧
    (∀ z : ℝ,
      ({x : ℝ | -z ∈ TauCeti.subdifferential (innerₗ ℝ)
          (fun y : ℝ ↦ (scalarExamplePenalty y : EReal)) x} =
        if 2 < z then ∅
        else if z = 2 then Set.Iic (0 : ℝ)
        else if 0 < z then {0}
        else if z = 0 then Set.Ici (0 : ℝ)
        else ∅) ∧
      ({x : ℝ | -z ∈ TauCeti.subdifferential (innerₗ ℝ)
          (MonotoneOperator.indicatorEReal (Set.Ici (0 : ℝ))) x} =
        if 0 < z then {0} else if z = 0 then Set.Ici (0 : ℝ) else ∅)) ∧
    (∀ z : ℝ,
      ({x : ℝ | -z ∈ TauCeti.subdifferential (innerₗ ℝ)
          (fun y : ℝ ↦ (scalarExamplePenalty y : EReal)) x} =
        {x : ℝ | -z ∈ TauCeti.subdifferential (innerₗ ℝ)
          (MonotoneOperator.indicatorEReal (Set.Ici (0 : ℝ))) x}) ↔ z < 2) := by
  have h_l_iff (z x : ℝ) :
      x ∈ {y : ℝ | -z ∈ TauCeti.subdifferential (innerₗ ℝ)
          (fun w : ℝ ↦ (scalarExamplePenalty w : EReal)) y} ↔
        (z = 2 ∧ x ≤ 0) ∨ (0 < z ∧ z < 2 ∧ x = 0) ∨ (z = 0 ∧ 0 ≤ x) := by
    rw [Set.mem_ofPred_eq, scalarExamplePenalty_subdiff]
    rcases lt_trichotomy x 0 with hx_lt | rfl | hx_pos
    · rw [ite_eq_right (not_lt.mpr hx_lt.le), ite_eq_right hx_lt.ne, Set.mem_singleton_iff]
      refine ⟨fun h ↦ Or.inl ⟨by linarith, hx_lt.le⟩, ?_⟩
      rintro (⟨rfl, _⟩ | ⟨_, _, hx0⟩ | ⟨_, hx0⟩)
      · norm_num
      · exact absurd hx0 hx_lt.ne
      · exact absurd hx0 (not_le.mpr hx_lt)
    · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, Set.mem_Icc]
      constructor
      · intro ⟨hlo, hhi⟩
        rcases eq_or_lt_of_le (show 0 ≤ z by linarith) with rfl | hz0
        · exact Or.inr (Or.inr ⟨rfl, le_rfl⟩)
        · rcases eq_or_lt_of_le (show z ≤ 2 by linarith) with rfl | hz2
          · exact Or.inl ⟨rfl, le_rfl⟩
          · exact Or.inr (Or.inl ⟨hz0, hz2, rfl⟩)
      · rintro (⟨rfl, _⟩ | ⟨hz0, hz2, _⟩ | ⟨rfl, _⟩) <;> constructor <;> linarith
    · rw [ite_eq_left hx_pos, Set.mem_singleton_iff]
      refine ⟨fun h ↦ Or.inr (Or.inr ⟨by linarith, hx_pos.le⟩), ?_⟩
      rintro (⟨_, hxle⟩ | ⟨_, _, hx0⟩ | ⟨rfl, _⟩)
      · exact absurd (hx_pos.trans_le hxle) (lt_irrefl _)
      · exact absurd hx0 hx_pos.ne'
      · norm_num
  have h_i_iff (z x : ℝ) :
      x ∈ {y : ℝ | -z ∈ TauCeti.subdifferential (innerₗ ℝ)
          (MonotoneOperator.indicatorEReal (Set.Ici (0 : ℝ))) y} ↔
        (0 < z ∧ x = 0) ∨ (z = 0 ∧ 0 ≤ x) := by
    rw [Set.mem_ofPred_eq, scalarIndicator_subdiff]
    rcases lt_trichotomy x 0 with hx_lt | rfl | hx_pos
    · rw [ite_eq_right (not_lt.mpr hx_lt.le), ite_eq_right hx_lt.ne]
      simp only [Set.mem_empty_iff_false, false_iff]
      rintro (⟨_, hx0⟩ | ⟨_, hx0⟩)
      · exact hx_lt.ne hx0
      · exact (not_le.mpr hx_lt) hx0
    · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, Set.mem_Iic]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases eq_or_lt_of_le (show 0 ≤ z by linarith) with rfl | hz0
        · exact Or.inr ⟨rfl, le_rfl⟩
        · exact Or.inl ⟨hz0, rfl⟩
      · rcases h with ⟨hz0, _⟩ | ⟨rfl, _⟩ <;> linarith
    · rw [ite_eq_left hx_pos, Set.mem_singleton_iff]
      refine ⟨fun h ↦ Or.inr ⟨by linarith, hx_pos.le⟩, ?_⟩
      rintro (⟨_, hx0⟩ | ⟨rfl, _⟩)
      · exact absurd hx0 hx_pos.ne'
      · norm_num
  refine ⟨scalarExamplePenalty_subdiff, scalarIndicator_subdiff, fun z ↦ ⟨?_, ?_⟩, fun z ↦ ?_⟩
  · ext x
    rw [h_l_iff z x]
    rcases lt_trichotomy z 2 with hz2 | rfl | hz2
    · have h2 : ¬ (2 < z) := not_lt.mpr hz2.le
      have hne2 : z ≠ 2 := hz2.ne
      rcases lt_trichotomy z 0 with hz0 | rfl | hz0
      · have h0 : ¬ (0 < z) := not_lt.mpr hz0.le
        rw [ite_eq_right h2, ite_eq_right hne2, ite_eq_right h0, ite_eq_right hz0.ne]
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro (⟨rfl, _⟩ | ⟨hpos, _, _⟩ | ⟨rfl, _⟩) <;> linarith
      · rw [ite_eq_right h2, ite_eq_right hne2, ite_eq_right (lt_irrefl _),
          ite_eq_left rfl, Set.mem_Ici]
        refine ⟨?_, fun hx ↦ Or.inr (Or.inr ⟨rfl, hx⟩)⟩
        rintro (⟨h20, _⟩ | ⟨hpos, _, _⟩ | ⟨_, hx⟩) <;> linarith
      · rw [ite_eq_right h2, ite_eq_right hne2, ite_eq_left hz0, Set.mem_singleton_iff]
        refine ⟨?_, fun hx ↦ Or.inr (Or.inl ⟨hz0, hz2, hx⟩)⟩
        rintro (⟨rfl, _⟩ | ⟨_, _, hx⟩ | ⟨rfl, _⟩) <;> linarith
    · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, Set.mem_Iic]
      refine ⟨?_, fun hx ↦ Or.inl ⟨rfl, hx⟩⟩
      rintro (⟨_, hx⟩ | ⟨_, h2, _⟩ | ⟨h2, _⟩) <;> linarith
    · rw [ite_eq_left hz2]
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro (⟨rfl, _⟩ | ⟨_, h2, _⟩ | ⟨rfl, _⟩) <;> linarith
  · ext x
    rw [h_i_iff z x]
    rcases lt_trichotomy z 0 with hz0 | rfl | hz0
    · rw [ite_eq_right (not_lt.mpr hz0.le), ite_eq_right hz0.ne]
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro (⟨hpos, _⟩ | ⟨rfl, _⟩) <;> linarith
    · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, Set.mem_Ici]
      refine ⟨?_, fun hx ↦ Or.inr ⟨rfl, hx⟩⟩
      rintro (⟨hpos, _⟩ | ⟨_, hx⟩) <;> linarith
    · rw [ite_eq_left hz0, Set.mem_singleton_iff]
      refine ⟨?_, fun hx ↦ Or.inl ⟨hz0, hx⟩⟩
      rintro (⟨_, hx⟩ | ⟨rfl, _⟩) <;> linarith
  · refine ⟨fun heq ↦ ?_, fun hz2 ↦ ?_⟩
    · by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · have hmem_l : (-1 : ℝ) ∈ {y : ℝ | -2 ∈ TauCeti.subdifferential (innerₗ ℝ)
            (fun w : ℝ ↦ (scalarExamplePenalty w : EReal)) y} :=
          (h_l_iff 2 (-1)).mpr (Or.inl ⟨rfl, by norm_num⟩)
        have hmem_i : (-1 : ℝ) ∈ {y : ℝ | -2 ∈ TauCeti.subdifferential (innerₗ ℝ)
            (MonotoneOperator.indicatorEReal (Set.Ici (0 : ℝ))) y} := heq ▸ hmem_l
        rcases (h_i_iff 2 (-1)).mp hmem_i with ⟨_, h0⟩ | ⟨h0, _⟩ <;> norm_num at h0
      · have hmem_i : (0 : ℝ) ∈ {y : ℝ | -z ∈ TauCeti.subdifferential (innerₗ ℝ)
            (MonotoneOperator.indicatorEReal (Set.Ici (0 : ℝ))) y} :=
          (h_i_iff z 0).mpr (Or.inl ⟨by linarith, rfl⟩)
        have hmem_l : (0 : ℝ) ∈ {y : ℝ | -z ∈ TauCeti.subdifferential (innerₗ ℝ)
            (fun w : ℝ ↦ (scalarExamplePenalty w : EReal)) y} := heq.symm ▸ hmem_i
        rcases (h_l_iff z 0).mp hmem_l with ⟨h2, _⟩ | ⟨_, h2, _⟩ | ⟨h0, _⟩ <;> linarith
    · ext x
      rw [h_l_iff z x, h_i_iff z x]
      refine ⟨?_, ?_⟩
      · rintro (⟨rfl, _⟩ | ⟨hz0, _, hx⟩ | ⟨rfl, hx⟩)
        · exact absurd hz2 (lt_irrefl _)
        · exact Or.inl ⟨hz0, hx⟩
        · exact Or.inr ⟨rfl, hx⟩
      · rintro (⟨hz0, hx⟩ | ⟨rfl, hx⟩)
        · exact Or.inr (Or.inl ⟨hz0, hz2, hx⟩)
        · exact Or.inr (Or.inr ⟨rfl, hx⟩)

end PreimageEquivalence

end Papers.arxiv_2410_22683
