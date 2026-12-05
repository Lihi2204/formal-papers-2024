module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Purevdorj Tuvaandorj, "A Combinatorial
   Central Limit Theorem for Stratified Randomization", arXiv:2402.14764,
   https://arxiv.org/abs/2402.14764. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14764.ImbensRosenbaumIV
public import Papers.arxiv_2402_14764.RankScores
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Modified Andrews–Marmer Rank-Based Anderson–Rubin Statistic

Formalizes Section 4.2 and Appendix E of Purevdorj Tuvaandorj's
paper on the combinatorial central limit theorem for stratified randomization, developed under
standard Lean axioms:

1. **Andrews–Marmer Linear Statistic and Covariance Matrices (Eqs. 4.8–4.11)**:
   `stratumIVMean`, `centeredStratumIV`, `discreteScore`, `andrewsMarmerLinearStat`,
   `vecOuter`, `andrewsMarmerCov`, `andrewsMarmerModCov`, and `andrewsMarmerModStat`.
2. **Null Asymptotic Distributions (Proposition 4.3, Appendix E)**:
   `andrewsMarmer_whitened_clt` (`Ω_n^{*-1/2} n^{1/2} A_n →^d N(0, I_k)`) and
   `andrewsMarmerModStat_tendstoInDistribution_chiSquared` (`B_n^* →^d χ^2_k` as `(n - S) → ∞`).
-/

@[expose] public section

namespace Papers.arxiv_2402_14764

open Filter MeasureTheory ProbabilityTheory Set Finset WithLp
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology MatrixOrder
open scoped Papers.arxiv_2402_14764

local instance instIsProbabilityMeasureChiSquaredAndrews {k : ℕ} :
    IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure k) :=
  TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg k)

private lemma uniformOn_univ_singleton {α : Type*} [Fintype α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (x : α) :
    ProbabilityTheory.uniformOn (Set.univ : Set α) {x} = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  classical
  rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ x) h), Finset.card_univ]

private lemma uniformOn_univ_apply_finset {α : Type*} [Fintype α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (s : Finset α) :
    ProbabilityTheory.uniformOn (Set.univ : Set α) (s : Set α) =
      (Fintype.card α : ℝ≥0∞)⁻¹ * (s.card : ℝ≥0∞) := by
  classical
  rw [← Finset.coe_univ, ProbabilityTheory.uniformOn_apply_finset, Finset.univ_inter,
    Finset.card_univ, ENNReal.div_eq_inv_mul, mul_comm]


/-! ### 5. Modified Andrews–Marmer (2008) Rank-Based AR Statistic (Section 4.2 & Appendix E) -/

/-- Within-stratum arithmetic mean of instrumental variables `Z̄_s = n_s⁻¹ ∑_{i=1}^{n_s} Z_{si}`. -/
noncomputable def stratumIVMean {S k : ℕ} {n : Fin S → ℕ}
    (Z : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k)) (s : Fin S) :
    EuclideanSpace ℝ (Fin k) :=
  (n s : ℝ)⁻¹ • ∑ i : Fin (n s), Z s i

/-- Definitional unfolding of `stratumIVMean`. -/
theorem stratumIVMean_def {S k : ℕ} {n : Fin S → ℕ}
    (Z : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k)) (s : Fin S) :
    stratumIVMean Z s = (n s : ℝ)⁻¹ • ∑ i : Fin (n s), Z s i := rfl

/-- Within-stratum centered instrumental variable `Z̃_{si} = Z_{si} - Z̄_s`. -/
noncomputable def centeredStratumIV {S k : ℕ} {n : Fin S → ℕ}
    (Z : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k)) (s : Fin S) (i : Fin (n s)) :
    EuclideanSpace ℝ (Fin k) :=
  Z s i - stratumIVMean Z s

/-- Definitional unfolding of `centeredStratumIV`. -/
theorem centeredStratumIV_def {S k : ℕ} {n : Fin S → ℕ}
    (Z : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k)) (s : Fin S) (i : Fin (n s)) :
    centeredStratumIV Z s i = Z s i - stratumIVMean Z s := rfl

theorem sum_centeredStratumIV {S k : ℕ} {n : Fin S → ℕ}
    (Z : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k)) {s : Fin S} (hns : 1 ≤ n s) :
    ∑ i : Fin (n s), centeredStratumIV Z s i = 0 := by
  have hpos : (n s : ℝ) ≠ 0 := by exact_mod_cast (by omega : n s ≠ 0)
  simp only [centeredStratumIV_def, stratumIVMean_def, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ hpos, one_smul, sub_self]

/-- Discrete grid score `g_{si} = g(i / (n_s + 1))` indexed by zero-based `j : Fin m`. -/
noncomputable def discreteScore (g : ℝ → ℝ) (m : ℕ) (j : Fin m) : ℝ :=
  g (((j.1 : ℝ) + 1) / ((m : ℝ) + 1))

/-- Definitional unfolding of `discreteScore`. -/
theorem discreteScore_def (g : ℝ → ℝ) (m : ℕ) (j : Fin m) :
    discreteScore g m j = g (((j.1 : ℝ) + 1) / ((m : ℝ) + 1)) := rfl

/-- Rank-based Anderson–Rubin linear statistic
`A_n = n⁻¹ ∑_{s=1}^S ∑_{i=1}^{n_s} (Z_{si} - Z̄_s) g(R_{si} / (n_s + 1))` (Eq. 4.8). -/
noncomputable def andrewsMarmerLinearStat {S k : ℕ} {n : Fin S → ℕ}
    (Z : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k))
    (g : ℝ → ℝ) (R : (s : Fin S) → Fin (n s) → Fin (n s)) :
    EuclideanSpace ℝ (Fin k) :=
  (∑ s : Fin S, (n s : ℝ))⁻¹ •
    ∑ s : Fin S, ∑ i : Fin (n s), discreteScore g (n s) (R s i) • centeredStratumIV Z s i

/-- Definitional unfolding of `andrewsMarmerLinearStat`. -/
theorem andrewsMarmerLinearStat_def {S k : ℕ} {n : Fin S → ℕ}
    (Z : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k))
    (g : ℝ → ℝ) (R : (s : Fin S) → Fin (n s) → Fin (n s)) :
    andrewsMarmerLinearStat Z g R =
      (∑ s : Fin S, (n s : ℝ))⁻¹ •
        ∑ s : Fin S, ∑ i : Fin (n s), discreteScore g (n s) (R s i) • centeredStratumIV Z s i := rfl

/-- Rank-one outer product matrix `v vᵀ` on `EuclideanSpace ℝ (Fin k)`. -/
def vecOuter {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b ↦ v.ofLp a * v.ofLp b

/-- Original Andrews–Marmer (2008) covariance estimator
`Ω_n = n⁻¹ ∑_{s,i} (Z_{si} - Z̄_s)(Z_{si} - Z̄_s)' ∫_0^1 (g(x) - ḡ)^2 dx` (Eq. 4.9). -/
noncomputable def andrewsMarmerCov {S k : ℕ} {n : Fin S → ℕ}
    (Z : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k)) (g : ℝ → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  let barPhi := ∫ x in (0 : ℝ)..1, g x
  let varPhi := ∫ x in (0 : ℝ)..1, (g x - barPhi) ^ 2
  ((∑ s : Fin S, (n s : ℝ))⁻¹ * varPhi) •
    ∑ s : Fin S, ∑ i : Fin (n s), vecOuter (centeredStratumIV Z s i)

/-- Definitional unfolding of `andrewsMarmerCov`. -/
theorem andrewsMarmerCov_def {S k : ℕ} {n : Fin S → ℕ}
    (Z : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k)) (g : ℝ → ℝ) :
    andrewsMarmerCov Z g =
      let barPhi := ∫ x in (0 : ℝ)..1, g x
      let varPhi := ∫ x in (0 : ℝ)..1, (g x - barPhi) ^ 2
      ((∑ s : Fin S, (n s : ℝ))⁻¹ * varPhi) •
        ∑ s : Fin S, ∑ i : Fin (n s), vecOuter (centeredStratumIV Z s i) := rfl

/-- Modified finite-sample permutation covariance matrix
`Ω_n^* = n⁻¹ ∑_{s : n_s ≥ 2} {∑_i Z̃_{si} Z̃_{si}'} {(n_s - 1)⁻¹ ∑_j (g_{sj} - ḡ_s)^2}`
(Eq. 4.11). -/
noncomputable def andrewsMarmerModCov {S k : ℕ} (n : Fin S → ℕ)
    (Z : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k)) (g : ℝ → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (∑ s : Fin S, (n s : ℝ))⁻¹ •
    ∑ s ∈ activeStrataIdx n,
      (((n s : ℝ) - 1)⁻¹ *
        ∑ j : Fin (n s), (centeredStratumScore (fun s' j' ↦ discreteScore g (n s') j') s j) ^ 2) •
      ∑ i : Fin (n s), vecOuter (centeredStratumIV Z s i)

/-- Definitional unfolding of `andrewsMarmerModCov`. -/
theorem andrewsMarmerModCov_def {S k : ℕ} (n : Fin S → ℕ)
    (Z : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k)) (g : ℝ → ℝ) :
    andrewsMarmerModCov n Z g =
      (∑ s : Fin S, (n s : ℝ))⁻¹ •
        ∑ s ∈ activeStrataIdx n,
          (((n s : ℝ) - 1)⁻¹ *
            ∑ j : Fin (n s),
              (centeredStratumScore (fun s' j' ↦ discreteScore g (n s') j') s j) ^ 2) •
          ∑ i : Fin (n s), vecOuter (centeredStratumIV Z s i) := rfl

/-- Modified rank-based Anderson–Rubin test statistic `B_n^* = n A_n' Ω_n^{*-1} A_n`
(Eq. 4.10). -/
noncomputable def andrewsMarmerModStat {S k : ℕ} (n : Fin S → ℕ)
    (Z : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k))
    (g : ℝ → ℝ) (R : (s : Fin S) → Fin (n s) → Fin (n s)) : ℝ :=
  (∑ s : Fin S, (n s : ℝ)) *
    ProbabilityTheory.mahalanobisForm (andrewsMarmerModCov n Z g)
      (andrewsMarmerLinearStat Z g R)

/-- Definitional unfolding of `andrewsMarmerModStat`. -/
theorem andrewsMarmerModStat_def {S k : ℕ} (n : Fin S → ℕ)
    (Z : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k))
    (g : ℝ → ℝ) (R : (s : Fin S) → Fin (n s) → Fin (n s)) :
    andrewsMarmerModStat n Z g R =
      (∑ s : Fin S, (n s : ℝ)) *
        ProbabilityTheory.mahalanobisForm (andrewsMarmerModCov n Z g)
          (andrewsMarmerLinearStat Z g R) := rfl

/-- Symmetry of `andrewsMarmerModCov n Z g`. -/
theorem andrewsMarmerModCov_isSymm {S k : ℕ} (n : Fin S → ℕ)
    (Z : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k)) (g : ℝ → ℝ) :
    (andrewsMarmerModCov n Z g).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply, andrewsMarmerModCov_def]
  simp only [Matrix.smul_apply, Matrix.sum_apply, vecOuter, Matrix.of_apply, smul_eq_mul]
  exact congrArg _ (Finset.sum_congr rfl fun s _ ↦
    congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring))

/-- Hermitian structure on `andrewsMarmerModCov n Z g`. -/
theorem andrewsMarmerModCov_isHermitian {S k : ℕ} (n : Fin S → ℕ)
    (Z : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k)) (g : ℝ → ℝ) :
    (andrewsMarmerModCov n Z g).IsHermitian := by
  ext a b
  simpa [Matrix.conjTranspose_apply] using
    congrFun (congrFun (andrewsMarmerModCov_isSymm n Z g) a) b

private lemma inner_vecOuter_apply {k : ℕ} (v w : EuclideanSpace ℝ (Fin k)) :
    ⟪w, (vecOuter v).toEuclideanLin w⟫ = ⟪v, w⟫ ^ 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, vecOuter, Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma inner_andrewsMarmerModCov_apply {S k : ℕ} (n : Fin S → ℕ)
    (Z : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k)) (g : ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin k)) :
    ⟪w, (andrewsMarmerModCov n Z g).toEuclideanLin w⟫ =
      (∑ s : Fin S, (n s : ℝ))⁻¹ *
        ∑ s ∈ activeStrataIdx n,
          ((n s : ℝ) - 1)⁻¹ *
            (∑ i : Fin (n s), ⟪centeredStratumIV Z s i, w⟫ ^ 2) *
            (∑ j : Fin (n s),
              (centeredStratumScore (fun s' j' ↦ discreteScore g (n s') j') s j) ^ 2) := by
  rw [andrewsMarmerModCov_def, map_smul, LinearMap.smul_apply, real_inner_smul_right,
    map_sum, LinearMap.sum_apply, inner_sum]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, real_inner_smul_right,
    map_sum, LinearMap.sum_apply, inner_sum]
  simp_rw [inner_vecOuter_apply]; ring

private lemma symm_matrix_inner_swap {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm)
    (x y : EuclideanSpace ℝ (Fin k)) :
    ⟪A.toEuclideanLin x, y⟫ = ⟪x, A.toEuclideanLin y⟫ := by
  have h1 : ⟪A.toEuclideanLin x, y⟫ = ⟪x, A.conjTranspose.toEuclideanLin y⟫ := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hA.eq] at h1

private lemma cfcSqrt_inv_apply {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    (u : EuclideanSpace ℝ (Fin k)) :
    (CFC.sqrt S).toEuclideanLin (((CFC.sqrt S)⁻¹).toEuclideanLin u) = u := by
  have hu : IsUnit (CFC.sqrt S).det := isUnit_iff_ne_zero.mpr fun h ↦ by
    have hp := hS.det_pos
    rw [← CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg, Matrix.det_mul, h, mul_zero] at hp
    exact lt_irrefl 0 hp
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul, Matrix.mul_nonsing_inv _ hu]; simp

private lemma cfcSqrt_isSymm {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) : (CFC.sqrt S).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq

private lemma norm_sq_inv_cfcSqrt_le_of_eigenvalues_ge {k : ℕ}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) {lam : ℝ} (hlam : 0 < lam)
    (heig : ∀ i : Fin k, lam ≤ hS.isHermitian.eigenvalues i) (u : EuclideanSpace ℝ (Fin k)) :
    ‖((CFC.sqrt S)⁻¹).toEuclideanLin u‖ ^ 2 ≤ lam⁻¹ * ‖u‖ ^ 2 := by
  let v := ((CFC.sqrt S)⁻¹).toEuclideanLin u
  have hunorm : ‖u‖ ^ 2 = ⟪v, S.toEuclideanLin v⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← cfcSqrt_inv_apply hS u,
      symm_matrix_inner_swap (cfcSqrt_isSymm S) v, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul, CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
  let b := hS.isHermitian.eigenvectorBasis
  have hv_norm : ‖v‖ ^ 2 = ∑ i : Fin k, (b.repr v i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.repr.inner_map_map v v]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq]
  have hSv_inner : ⟪v, S.toEuclideanLin v⟫ =
      ∑ i : Fin k, hS.isHermitian.eigenvalues i * (b.repr v i) ^ 2 := by
    have hSv_sum : S.toEuclideanLin v =
        ∑ i : Fin k, (b.repr v i * hS.isHermitian.eigenvalues i) • b i := by
      conv_lhs => rw [← b.sum_repr v]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, show S.toEuclideanLin (b i) = hS.isHermitian.eigenvalues i • b i from by
        ext j; simpa [Matrix.toLpLin_apply, PiLp.smul_apply, smul_eq_mul] using
          congrFun (hS.isHermitian.mulVec_eigenvectorBasis i) j, smul_smul]
    rw [hSv_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_right, real_inner_comm (b i) v, ← b.repr_apply_apply]; ring
  rw [inv_mul_eq_div, le_div_iff₀' hlam, hunorm, hSv_inner, hv_norm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (heig i) (sq_nonneg _)

private lemma measurable_rankOfStrata {S : ℕ} {n : Fin S → ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {rC : (s : Fin S) → Fin (n s) → Ω → ℝ}
    (hmeas : ∀ s i, Measurable (rC s i)) :
    Measurable (fun ω (s : Fin S) ↦ rankOf (fun i ↦ rC s i ω)) :=
  Measurable.of_eval fun s ↦ Measurable.of_eval fun i ↦ measurable_rankOf (hmeas s) i

private noncomputable def oneQuadForm (k : ℕ) (u : EuclideanSpace ℝ (Fin k)) : ℝ≥0 :=
  ⟨u.ofLp ⬝ᵥ (1 : Matrix (Fin k) (Fin k) ℝ).mulVec u.ofLp,
    Matrix.PosDef.one.posSemidef.dotProduct_mulVec_nonneg u.ofLp⟩

private lemma oneQuadForm_coe {k : ℕ} (u : EuclideanSpace ℝ (Fin k)) :
    (oneQuadForm k u : ℝ) = ‖u‖ ^ 2 := by
  change u.ofLp ⬝ᵥ (1 : Matrix (Fin k) (Fin k) ℝ).mulVec u.ofLp = ‖u‖ ^ 2
  rw [Matrix.one_mulVec, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [dotProduct, sq]

private lemma measurable_toEuclideanLin {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    Measurable M.toEuclideanLin :=
  (LinearMap.continuous_of_finiteDimensional M.toEuclideanLin).measurable

private lemma measurable_andrewsMarmerLinearStat {S k : ℕ} {n : Fin S → ℕ}
    (Z : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k)) (g : ℝ → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {rC : (s : Fin S) → Fin (n s) → Ω → ℝ}
    (hrC_meas : ∀ s i, Measurable (rC s i)) :
    Measurable (fun ω ↦ andrewsMarmerLinearStat Z g (fun s ↦ rankOf (fun i ↦ rC s i ω))) :=
  (Measurable.of_discrete (f := andrewsMarmerLinearStat Z g)).comp
    (measurable_rankOfStrata hrC_meas)

private lemma measurable_andrewsMarmerWhitened {S k : ℕ} {n : Fin S → ℕ}
    (Z : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k)) (g : ℝ → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {rC : (s : Fin S) → Fin (n s) → Ω → ℝ}
    (hrC_meas : ∀ s i, Measurable (rC s i)) :
    Measurable (fun ω ↦ ((CFC.sqrt (andrewsMarmerModCov n Z g))⁻¹).toEuclideanLin
      ((Real.sqrt (∑ s : Fin S, (n s : ℝ))) •
        andrewsMarmerLinearStat Z g (fun s ↦ rankOf (fun i ↦ rC s i ω)))) :=
  (measurable_toEuclideanLin _).comp ((measurable_const_smul _).comp
    (measurable_andrewsMarmerLinearStat Z g hrC_meas))

private lemma andrewsMarmer_directional_var {S k : ℕ} {n : Fin S → ℕ}
    (Z : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k)) (g : ℝ → ℝ)
    (hS : (andrewsMarmerModCov n Z g).PosDef) (u : EuclideanSpace ℝ (Fin k)) :
    ((∑ s : Fin S, (n s : ℝ)))⁻¹ *
      imbensRosenbaumVar
        (fun s i ↦ ⟪((CFC.sqrt (andrewsMarmerModCov n Z g))⁻¹).toEuclideanLin (Z s i), u⟫)
        (fun s j ↦ discreteScore g (n s) j) = ‖u‖ ^ 2 := by
  let S_mat := andrewsMarmerModCov n Z g
  let v := ((CFC.sqrt S_mat)⁻¹).toEuclideanLin u
  have hsymm := ProbabilityTheory.isSymm_inv_cfcSqrt hS
  have hq_tilde : ∀ s i,
      centeredStratumScore
        (fun s' i' ↦ ⟪((CFC.sqrt (andrewsMarmerModCov n Z g))⁻¹).toEuclideanLin (Z s' i'), u⟫) s i =
      ⟪centeredStratumIV Z s i, ((CFC.sqrt (andrewsMarmerModCov n Z g))⁻¹).toEuclideanLin u⟫ := by
    intro s i; symm
    rw [centeredStratumScore_def, stratumScoreMean_def, centeredStratumIV_def, stratumIVMean_def]
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, sum_inner]
    simp_rw [symm_matrix_inner_swap hsymm]
  rw [imbensRosenbaumVar_def, ← activeStrataIdx_def]
  simp_rw [hq_tilde]; rw [← inner_andrewsMarmerModCov_apply n Z g v]
  have hSv : S_mat.toEuclideanLin v = (CFC.sqrt S_mat).toEuclideanLin u := by
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self S_mat hS.posSemidef.nonneg]
    rw [Matrix.toLpLin_mul, LinearMap.comp_apply, cfcSqrt_inv_apply hS u]
  rw [hSv, ← symm_matrix_inner_swap (cfcSqrt_isSymm S_mat) v u, cfcSqrt_inv_apply hS u,
    real_inner_self_eq_norm_sq]

private lemma directional_imbensRosenbaum_eq_inner
    {S k : ℕ} {n : Fin S → ℕ} (hn : ∀ s, 1 ≤ n s)
    (Z : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k)) (g : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin k)) (x : (s : Fin S) → Fin (n s) → ℝ)
    (hx : ∀ s, Function.Injective (x s)) :
    let S_mat := andrewsMarmerModCov n Z g
    let q := fun s i ↦ ⟪((CFC.sqrt S_mat)⁻¹).toEuclideanLin (Z s i), u⟫
    let ρ := fun s j ↦ discreteScore g (n s) j
    let π : StratifiedPerm n := fun s ↦ (rankPerm (x s))⁻¹
    imbensRosenbaumStat ρ q π - imbensRosenbaumMean ρ q =
      (∑ s : Fin S, (n s : ℝ)) *
        ⟪((CFC.sqrt S_mat)⁻¹).toEuclideanLin
          (andrewsMarmerLinearStat Z g (fun s ↦ rankOf (x s))), u⟫ := by
  dsimp only
  set S_mat := andrewsMarmerModCov n Z g
  set q := fun s i ↦ ⟪((CFC.sqrt S_mat)⁻¹).toEuclideanLin (Z s i), u⟫
  set ρ := fun s j ↦ discreteScore g (n s) j
  set R := fun s ↦ rankOf (x s)
  set π : StratifiedPerm n := fun s ↦ (rankPerm (x s))⁻¹
  have hsymm_rank : ∀ s j, (π s).symm j = R s j := fun s j ↦ by
    dsimp only [π, R]; rw [Equiv.Perm.inv_def, Equiv.symm_symm, rankPerm_apply_of_injective (hx s)]
  rw [imbensRosenbaumStat_sub_mean hn]
  have hstratum : ∀ s : Fin S,
      (∑ i : Fin (n s), centeredStratumScore ρ s i * centeredStratumScore q s (π s i)) =
      ∑ j : Fin (n s), ρ s (R s j) *
        ⟪((CFC.sqrt S_mat)⁻¹).toEuclideanLin (centeredStratumIV Z s j), u⟫ := by
    intro s; rw [← Equiv.sum_comp (π s).symm]
    have hcent_q : ∀ j, centeredStratumScore q s j =
        ⟪((CFC.sqrt S_mat)⁻¹).toEuclideanLin (centeredStratumIV Z s j), u⟫ := fun j ↦ by
      symm
      rw [centeredStratumScore_def, stratumScoreMean_def, centeredStratumIV_def, stratumIVMean_def]
      dsimp only [q]
      rw [map_sub, map_smul, map_sum, inner_sub_left, real_inner_smul_left, sum_inner]
    have hdrop : (∑ j : Fin (n s), centeredStratumScore ρ s (R s j) * centeredStratumScore q s j) =
        ∑ j : Fin (n s), ρ s (R s j) * centeredStratumScore q s j := by
      simp_rw [centeredStratumScore_def ρ, sub_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, sum_centeredStratumScore q (hn s), mul_zero, sub_zero]
    rw [Finset.sum_congr rfl (fun j _ ↦ by rw [Equiv.apply_symm_apply, hsymm_rank] :
      ∀ j ∈ Finset.univ, centeredStratumScore ρ s ((π s).symm j) *
        centeredStratumScore q s ((π s) ((π s).symm j)) =
        centeredStratumScore ρ s (R s j) * centeredStratumScore q s j), hdrop]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hcent_q j]
  simp_rw [hstratum]
  rw [andrewsMarmerLinearStat_def, map_smul, map_sum, real_inner_smul_left, sum_inner]
  simp_rw [map_sum, map_smul, sum_inner, real_inner_smul_left]
  rcases eq_or_ne (∑ s : Fin S, (n s : ℝ)) 0 with hN0 | hN_ne
  · rcases Nat.eq_zero_or_pos S with rfl | hS_pos
    · simp
    · exfalso
      have hpos : (0 : ℝ) < ∑ s : Fin S, (n s : ℝ) :=
        Finset.sum_pos (fun s _ ↦ Nat.cast_pos.mpr (hn s)) ⟨⟨0, hS_pos⟩, Finset.mem_univ _⟩
      linarith
  · rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul]

private lemma tendstoInDistribution_pushforward {ι : Type*} {l : Filter ι}
    {α β : ι → Type*} {γ : Type*} [∀ r, MeasurableSpace (α r)] [∀ r, MeasurableSpace (β r)]
    [MeasurableSpace γ] [TopologicalSpace γ] [OpensMeasurableSpace γ]
    {X : ∀ r, α r → β r} {Y : ∀ r, β r → γ} {P : ∀ r, Measure (α r)} {Q : ∀ r, Measure (β r)}
    {μ ν : Measure γ} [∀ r, IsProbabilityMeasure (P r)] [∀ r, IsProbabilityMeasure (Q r)]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hX : ∀ r, Measurable (X r)) (hY : ∀ r, Measurable (Y r))
    (hmap : ∀ r, (P r).map (X r) = Q r) (hlim : μ.map id = ν)
    (ht : TendstoInDistribution Y l id Q μ) :
    TendstoInDistribution (fun r ω ↦ Y r (X r ω)) l id P ν := by
  refine ⟨fun r ↦ ((hY r).comp (hX r)).aemeasurable, aemeasurable_id, ?_⟩
  have h1 := ht.tendsto
  have hseq : (fun r ↦ (⟨(P r).map (fun ω ↦ Y r (X r ω)), inferInstance⟩ :
      MeasureTheory.ProbabilityMeasure γ)) =
      fun r ↦ ⟨(Q r).map (Y r), inferInstance⟩ :=
    funext fun r ↦ Subtype.ext (by
      dsimp only
      have hc : (fun ω ↦ Y r (X r ω)) = Y r ∘ X r := rfl
      rw [hc, ← Measure.map_map (hY r) (hX r), hmap r])
  have hl : (⟨μ.map id, inferInstance⟩ : MeasureTheory.ProbabilityMeasure γ) =
      ⟨ν.map id, inferInstance⟩ := Subtype.ext (by dsimp only; rw [hlim, Measure.map_id])
  rw [hseq, ← hl]; exact h1

private lemma posDef_eventually_of_eigenvalues_ge {k : ℕ} {S : ℕ → ℕ}
    {n : (r : ℕ) → Fin (S r) → ℕ}
    {Z : (r : ℕ) → (s : Fin (S r)) → Fin (n r s) → EuclideanSpace ℝ (Fin k)}
    {g : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (heig_ev : ∀ᶠ r in atTop, ∀ i : Fin k,
      lam ≤ (andrewsMarmerModCov_isHermitian (n r) (Z r) g).eigenvalues i) :
    ∀ᶠ r in atTop, (andrewsMarmerModCov (n r) (Z r) g).PosDef := by
  filter_upwards [heig_ev] with r hr
  exact (andrewsMarmerModCov_isHermitian (n r) (Z r) g).posDef_iff_eigenvalues_pos.mpr
    fun i ↦ lt_of_lt_of_le hlam (hr i)

private lemma andrewsMarmer_whitened_clt_dir
    {k : ℕ} {S : ℕ → ℕ} {n : (r : ℕ) → Fin (S r) → ℕ}
    {Z : (r : ℕ) → (s : Fin (S r)) → Fin (n r s) → EuclideanSpace ℝ (Fin k)} {g : ℝ → ℝ}
    {Ω : ℕ → Type*} [∀ r, MeasurableSpace (Ω r)]
    {P : (r : ℕ) → Measure (Ω r)} [∀ r, IsProbabilityMeasure (P r)]
    {rC : (r : ℕ) → (s : Fin (S r)) → Fin (n r s) → Ω r → ℝ}
    (hn1 : ∀ r s, 1 ≤ n r s)
    (heff : Tendsto (fun r ↦ (∑ s : Fin (S r), n r s) - S r) atTop atTop)
    {lam : ℝ} (hlam : 0 < lam)
    (heig_ev : ∀ᶠ r in atTop, ∀ i : Fin k,
      lam ≤ (andrewsMarmerModCov_isHermitian (n r) (Z r) g).eigenvalues i)
    {C₀ δ : ℝ} (hC₀ : 0 < C₀) (hδ : 0 < δ)
    (hZ_max : ∀ η : ℝ, 0 < η → ∀ᶠ r in atTop, ∀ s i,
      (Real.sqrt (∑ s' : Fin (S r), (n r s' : ℝ)))⁻¹ * ‖Z r s i‖ < η)
    (hZ_sq : ∀ r, ((∑ s : Fin (S r), (n r s : ℝ)))⁻¹ *
      ∑ s : Fin (S r), ∑ i : Fin (n r s), ‖Z r s i‖ ^ 2 < C₀)
    (hg_mono : MonotoneOn g (Set.Ioo 0 1))
    (hg_int : IntervalIntegrable (fun x ↦ |g x| ^ (2 + δ)) volume 0 1)
    (hg_bd : (∫ x in (0 : ℝ)..1, |g x| ^ (2 + δ)) < C₀)
    (hrC_indep : ∀ r, iIndepFun (fun p : Σ s : Fin (S r), Fin (n r s) ↦ rC r p.1 p.2) (P r))
    (hrC_meas : ∀ r s i, Measurable (rC r s i))
    (hrC_ident : ∀ r s i j, (P r).map (rC r s i) = (P r).map (rC r s j))
    (hrC_null : ∀ r s i, NullSingletonClass ((P r).map (rC r s i)))
    (u : EuclideanSpace ℝ (Fin k)) (hu : u ≠ 0) :
    TendstoInDistribution
      (fun r ω ↦ ⟪((CFC.sqrt (andrewsMarmerModCov (n r) (Z r) g))⁻¹).toEuclideanLin
        ((Real.sqrt (∑ s : Fin (S r), (n r s : ℝ))) •
          andrewsMarmerLinearStat (Z r) g (fun s ↦ rankOf (fun i ↦ rC r s i ω))), u⟫)
      atTop (id : ℝ → ℝ) (fun r ↦ P r)
      (ProbabilityTheory.gaussianReal 0 (oneQuadForm k u)) := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hN_atTop := tendsto_totalSampleSize_of_sub_tendsto heff
  have hPosDef_ev := posDef_eventually_of_eigenvalues_ge hlam heig_ev
  let q : ∀ r s, Fin (n r s) → ℝ := fun r s i ↦
    ⟪((CFC.sqrt (andrewsMarmerModCov (n r) (Z r) g))⁻¹).toEuclideanLin (Z r s i), u⟫
  let ρ : ∀ r s, Fin (n r s) → ℝ := fun r s j ↦ discreteScore g (n r s) j
  have hvar_eq : ∀ᶠ r in atTop,
      ((∑ s : Fin (S r), (n r s : ℝ)))⁻¹ * imbensRosenbaumVar (q r) (ρ r) = ‖u‖ ^ 2 := by
    filter_upwards [hPosDef_ev] with r hS; exact andrewsMarmer_directional_var (Z r) g hS u
  have hq_bound : ∀ᶠ r in atTop, ∀ s i, |q r s i| ≤ ‖Z r s i‖ * Real.sqrt (lam⁻¹ * ‖u‖ ^ 2) := by
    filter_upwards [hPosDef_ev, heig_ev] with r hS heig_r s i
    have hv_norm : ‖((CFC.sqrt (andrewsMarmerModCov (n r) (Z r) g))⁻¹).toEuclideanLin u‖ ≤
        Real.sqrt (lam⁻¹ * ‖u‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (norm_sq_inv_cfcSqrt_le_of_eigenvalues_ge hS hlam heig_r u)
    dsimp only [q]; rw [symm_matrix_inner_swap (ProbabilityTheory.isSymm_inv_cfcSqrt hS)]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _))
  let M₁ : ℝ := max (2 * C₀) (lam⁻¹ * ‖u‖ ^ 2 * C₀) + 1
  have hclt_scalar := imbensRosenbaumCLT_of_max_bound (S := S) (n := n) (q := ρ) (ρ := q)
    hn1 heff ⟨‖u‖ ^ 2 / 2, by positivity, by
      filter_upwards [hvar_eq] with r hr
      have hcomm : imbensRosenbaumVar (ρ r) (q r) = imbensRosenbaumVar (q r) (ρ r) := by
        rw [imbensRosenbaumVar_def, imbensRosenbaumVar_def]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hcomm, hr]; exact half_le_self (sq_nonneg _)⟩ (by positivity : 0 < M₁) hδ
    (fun η hη ↦ by
      let η' := η / (Real.sqrt (lam⁻¹ * ‖u‖ ^ 2) + 1)
      filter_upwards [hq_bound, hZ_max η' (by positivity)] with r hqb hZ_r s i
      calc (Real.sqrt (∑ s' : Fin (S r), (n r s' : ℝ)))⁻¹ * |q r s i|
          ≤ ((Real.sqrt (∑ s' : Fin (S r), (n r s' : ℝ)))⁻¹ * ‖Z r s i‖) *
              Real.sqrt (lam⁻¹ * ‖u‖ ^ 2) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hqb s i) (by positivity)
        _ < η' * (Real.sqrt (lam⁻¹ * ‖u‖ ^ 2) + 1) :=
            mul_lt_mul_of_nonneg_of_pos (hZ_r s i) (lt_add_one _).le (by positivity) (by positivity)
        _ = η := by dsimp only [η']; field_simp)
    (by
      filter_upwards [hq_bound, hN_atTop.eventually (eventually_gt_atTop 0)] with r hqb hN_pos
      set N : ℝ := ∑ s : Fin (S r), (n r s : ℝ)
      have hZ_sum : (∑ s : Fin (S r), ∑ i : Fin (n r s), ‖Z r s i‖ ^ 2) ≤ N * C₀ := by
        have := hZ_sq r; rw [inv_mul_lt_iff₀ hN_pos] at this; linarith
      have hq_sq : (∑ s : Fin (S r), ∑ i : Fin (n r s), |q r s i| ^ 2) ≤
          (lam⁻¹ * ‖u‖ ^ 2) * (N * C₀) := by
        calc (∑ s : Fin (S r), ∑ i : Fin (n r s), |q r s i| ^ 2)
            ≤ ∑ s : Fin (S r), ∑ i : Fin (n r s), (‖Z r s i‖ * Real.sqrt (lam⁻¹ * ‖u‖ ^ 2)) ^ 2 :=
              Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun i _ ↦
                pow_le_pow_left₀ (abs_nonneg _) (hqb s i) 2
          _ = (lam⁻¹ * ‖u‖ ^ 2) * ∑ s : Fin (S r), ∑ i : Fin (n r s), ‖Z r s i‖ ^ 2 := by
              simp_rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ lam⁻¹ * ‖u‖ ^ 2),
                ← Finset.sum_mul, mul_comm _ (lam⁻¹ * ‖u‖ ^ 2)]
          _ ≤ (lam⁻¹ * ‖u‖ ^ 2) * (N * C₀) := mul_le_mul_of_nonneg_left hZ_sum (by positivity)
      calc N⁻¹ * ∑ s : Fin (S r), ∑ i : Fin (n r s), |q r s i| ^ 2
          ≤ N⁻¹ * ((lam⁻¹ * ‖u‖ ^ 2) * (N * C₀)) := mul_le_mul_of_nonneg_left hq_sq (by positivity)
        _ = lam⁻¹ * ‖u‖ ^ 2 * C₀ := by field_simp
        _ < M₁ := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))
    (fun r s ↦ by
      let m := n r s
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by have := hn1 r s; omega)
      have hriem := riemann_sum_rpow_abs_le_intervalIntegral_of_monotoneOn (m := m)
        hg_mono (by positivity) hg_int
      calc (m : ℝ)⁻¹ * ∑ i : Fin m, |ρ r s i| ^ (2 + δ)
          = (((m : ℝ) + 1) / (m : ℝ)) * (((m : ℝ) + 1)⁻¹ *
              ∑ i : Fin m, |g (((i.1 : ℝ) + 1) / ((m : ℝ) + 1))| ^ (2 + δ)) := by
            change ((m : ℝ)⁻¹ * ∑ i : Fin m, |g (((i.1 : ℝ) + 1) / ((m : ℝ) + 1))| ^ (2 + δ)) = _
            field_simp
        _ ≤ 2 * C₀ :=
            mul_le_mul (ratio_succ_div_le_two (hn1 r s)) (hriem.trans hg_bd.le)
              (by positivity) zero_le_two
        _ < M₁ := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))
  let invPerm : ∀ r, StratifiedPerm (n r) → StratifiedPerm (n r) := fun _ π s ↦ (π s)⁻¹
  have hmap_inv : ∀ r, (uniformStratifiedPermMeasure (n r)).map (invPerm r) =
      uniformStratifiedPermMeasure (n r) := fun r ↦ by
    refine Measure.ext_of_singleton fun π ↦ ?_
    have hpre : invPerm r ⁻¹' {π} = (({invPerm r π} : Finset (StratifiedPerm (n r))) : Set _) := by
      ext σ; simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_singleton,
        funext_iff, invPerm]
      exact ⟨fun h s ↦ inv_eq_iff_eq_inv.mp (h s), fun h s ↦ by rw [h s, inv_inv]⟩
    rw [Measure.map_apply .of_discrete (measurableSet_singleton π),
      uniformStratifiedPermMeasure_def,
      uniformOn_univ_singleton, hpre, uniformOn_univ_apply_finset, Finset.card_singleton,
      Nat.cast_one, mul_one]
  let g_stat : ∀ r, StratifiedPerm (n r) → ℝ := fun r π ↦
    ‖u‖ * ((imbensRosenbaumStat (ρ r) (q r) π - imbensRosenbaumMean (ρ r) (q r)) /
      Real.sqrt (imbensRosenbaumVar (ρ r) (q r)))
  have hgauss_eq : ((ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ ↦ ‖u‖ * x)).map id =
      ProbabilityTheory.gaussianReal 0 (oneQuadForm k u) := by
    rw [Measure.map_id, ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1; apply NNReal.coe_injective
    calc ((‖u‖₊ ^ 2 : ℝ≥0) : ℝ) = (‖u‖₊ : ℝ) ^ 2 := NNReal.coe_pow _ 2
      _ = ‖u‖ ^ 2 := by rw [coe_nnNorm]
      _ = (oneQuadForm k u : ℝ) := (oneQuadForm_coe u).symm
  have h1 : TendstoInDistribution g_stat atTop (id : ℝ → ℝ)
      (fun r ↦ uniformStratifiedPermMeasure (n r))
      ((ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ ↦ ‖u‖ * x)) := by
    refine ⟨fun r ↦ .of_discrete, aemeasurable_id, ?_⟩
    have ht0 := (hclt_scalar.continuous_comp (continuous_const_mul ‖u‖)).tendsto
    dsimp only [g_stat] at ht0 ⊢
    have hlim : (⟨(ProbabilityTheory.gaussianReal 0 1).map ((fun x : ℝ ↦ ‖u‖ * x) ∘ id),
        inferInstance⟩ : MeasureTheory.ProbabilityMeasure ℝ) =
        ⟨((ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ ↦ ‖u‖ * x)).map id,
        inferInstance⟩ := Subtype.ext (by dsimp only; rw [Function.comp_id, Measure.map_id])
    rwa [hlim] at ht0
  have hmap_rankInv : ∀ r,
      (P r).map (fun ω (s : Fin (S r)) ↦ (rankPerm (fun i ↦ rC r s i ω))⁻¹) =
        uniformStratifiedPermMeasure (n r) := fun r ↦ by
    have hc : (fun ω (s : Fin (S r)) ↦ (rankPerm (fun i ↦ rC r s i ω))⁻¹) =
        invPerm r ∘ (fun ω s ↦ rankPerm (fun i ↦ rC r s i ω)) := rfl
    rw [hc, ← Measure.map_map .of_discrete (measurable_rankPermStrata (hrC_meas r)),
      map_rankPermStrata_eq_uniformStratifiedPermMeasure (hrC_indep r) (hrC_meas r)
        (hrC_ident r) (hrC_null r), hmap_inv r]
  have hclt_scaled := tendstoInDistribution_pushforward
    (fun r ↦ (Measurable.of_discrete (f := invPerm r)).comp
      (measurable_rankPermStrata (hrC_meas r)))
    (fun _ ↦ .of_discrete) hmap_rankInv hgauss_eq h1
  have hae_eq : ∀ᶠ r in atTop,
      (fun ω ↦ g_stat r (fun s ↦ (rankPerm (fun i ↦ rC r s i ω))⁻¹)) =ᵐ[P r]
      (fun ω ↦ ⟪((CFC.sqrt (andrewsMarmerModCov (n r) (Z r) g))⁻¹).toEuclideanLin
        ((Real.sqrt (∑ s : Fin (S r), (n r s : ℝ))) •
          andrewsMarmerLinearStat (Z r) g (fun s ↦ rankOf (fun i ↦ rC r s i ω))), u⟫) := by
    filter_upwards [hvar_eq, hN_atTop.eventually (eventually_gt_atTop 0)] with r hvar_r hN_pos
    have hinj_ae : ∀ᵐ ω ∂P r, ∀ s : Fin (S r), Function.Injective (fun i ↦ rC r s i ω) := by
      rw [ae_all_iff]; intro s
      exact ae_injective_of_iIndepFun_nullSingleton
        ((hrC_indep r).precomp (g := fun i : Fin (n r s) ↦ (⟨s, i⟩ : Σ s', Fin (n r s')))
          fun _ _ h ↦ (Sigma.mk.inj_iff.mp h |> fun h' ↦ eq_of_heq h'.2))
        (hrC_meas r s) (hrC_null r s)
    filter_upwards [hinj_ae] with ω hinj
    dsimp only [g_stat]; set N : ℝ := ∑ s : Fin (S r), (n r s : ℝ)
    have hnum := directional_imbensRosenbaum_eq_inner (hn1 r) (Z r) g u
      (fun s i ↦ rC r s i ω) hinj
    have hden : Real.sqrt (imbensRosenbaumVar (ρ r) (q r)) = Real.sqrt N * ‖u‖ := by
      have hcomm : imbensRosenbaumVar (ρ r) (q r) = imbensRosenbaumVar (q r) (ρ r) := by
        rw [imbensRosenbaumVar_def, imbensRosenbaumVar_def]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hvar_val : imbensRosenbaumVar (q r) (ρ r) = N * ‖u‖ ^ 2 := by
        have := hvar_r; rw [inv_mul_eq_iff_eq_mul₀ hN_pos.ne'] at this; exact this
      rw [hcomm, hvar_val, Real.sqrt_mul hN_pos.le, Real.sqrt_sq (norm_nonneg u)]
    rw [hnum, hden]
    change ‖u‖ * (N * ⟪((CFC.sqrt (andrewsMarmerModCov (n r) (Z r) g))⁻¹).toEuclideanLin
          (andrewsMarmerLinearStat (Z r) g (fun s ↦ rankOf (fun i ↦ rC r s i ω))), u⟫ /
        (Real.sqrt N * ‖u‖)) =
      ⟪((CFC.sqrt (andrewsMarmerModCov (n r) (Z r) g))⁻¹).toEuclideanLin
        ((Real.sqrt N) • andrewsMarmerLinearStat (Z r) g
          (fun s ↦ rankOf (fun i ↦ rC r s i ω))), u⟫
    rw [map_smul, inner_smul_left, RCLike.conj_to_real]
    have hsqrt_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    have hu_ne : ‖u‖ ≠ 0 := hu_pos.ne'
    calc ‖u‖ * (N * ⟪((CFC.sqrt (andrewsMarmerModCov (n r) (Z r) g))⁻¹).toEuclideanLin
            (andrewsMarmerLinearStat (Z r) g (fun s ↦ rankOf (fun i ↦ rC r s i ω))), u⟫ /
          (Real.sqrt N * ‖u‖))
        = (N / Real.sqrt N) *
            ⟪((CFC.sqrt (andrewsMarmerModCov (n r) (Z r) g))⁻¹).toEuclideanLin
              (andrewsMarmerLinearStat (Z r) g (fun s ↦ rankOf (fun i ↦ rC r s i ω))), u⟫ := by
          field_simp
      _ = Real.sqrt N *
            ⟪((CFC.sqrt (andrewsMarmerModCov (n r) (Z r) g))⁻¹).toEuclideanLin
              (andrewsMarmerLinearStat (Z r) g (fun s ↦ rankOf (fun i ↦ rC r s i ω))), u⟫ := by
          rw [Real.div_sqrt]
  refine ⟨fun r ↦ ((continuous_id.inner continuous_const).measurable.comp
      (measurable_andrewsMarmerWhitened (Z r) g (hrC_meas r))).aemeasurable,
    aemeasurable_id, hclt_scaled.tendsto.congr' ?_⟩
  filter_upwards [hae_eq] with r hr; exact Subtype.ext (Measure.map_congr hr)

/-- **Proposition 4.3 (`\label{prop: AMstat}`, Appendix E — whitened vector Gaussian CLT)**:
under the regularity conditions on the instruments `Z_{si}`, score function `g`, and continuous
within-stratum i.i.d. errors `{r_{Csi}}`, the whitened vector
`Ω_n^{*-1/2} n^{1/2} A_n` converges in distribution to `N(0, I_k)` as `(n - S) → ∞`. -/
theorem andrewsMarmer_whitened_clt
    {k : ℕ} {S : ℕ → ℕ} {n : (r : ℕ) → Fin (S r) → ℕ}
    {Z : (r : ℕ) → (s : Fin (S r)) → Fin (n r s) → EuclideanSpace ℝ (Fin k)} {g : ℝ → ℝ}
    {Ω : ℕ → Type*} [∀ r, MeasurableSpace (Ω r)]
    {P : (r : ℕ) → Measure (Ω r)} [∀ r, IsProbabilityMeasure (P r)]
    {rC : (r : ℕ) → (s : Fin (S r)) → Fin (n r s) → Ω r → ℝ}
    (hn1 : ∀ r s, 1 ≤ n r s)
    (heff : Tendsto (fun r ↦ (∑ s : Fin (S r), n r s) - S r) atTop atTop)
    (heig : ∃ lam > 0, ∀ᶠ r in atTop, ∀ i : Fin k,
      lam ≤ (andrewsMarmerModCov_isHermitian (n r) (Z r) g).eigenvalues i)
    {C₀ δ : ℝ} (hC₀ : 0 < C₀) (hδ : 0 < δ)
    (hZ_max : ∀ η : ℝ, 0 < η → ∀ᶠ r in atTop, ∀ s i,
      (Real.sqrt (∑ s' : Fin (S r), (n r s' : ℝ)))⁻¹ * ‖Z r s i‖ < η)
    (hZ_sq : ∀ r, ((∑ s : Fin (S r), (n r s : ℝ)))⁻¹ *
      ∑ s : Fin (S r), ∑ i : Fin (n r s), ‖Z r s i‖ ^ 2 < C₀)
    (hg_mono : MonotoneOn g (Set.Ioo 0 1))
    (hg_int : IntervalIntegrable (fun x ↦ |g x| ^ (2 + δ)) volume 0 1)
    (hg_bd : (∫ x in (0 : ℝ)..1, |g x| ^ (2 + δ)) < C₀)
    (hrC_indep : ∀ r, iIndepFun (fun p : Σ s : Fin (S r), Fin (n r s) ↦ rC r p.1 p.2) (P r))
    (hrC_meas : ∀ r s i, Measurable (rC r s i))
    (hrC_ident : ∀ r s i j, (P r).map (rC r s i) = (P r).map (rC r s j))
    (hrC_null : ∀ r s i, NullSingletonClass ((P r).map (rC r s i))) :
    TendstoInDistribution
      (fun r ω ↦ ((CFC.sqrt (andrewsMarmerModCov (n r) (Z r) g))⁻¹).toEuclideanLin
        ((Real.sqrt (∑ s : Fin (S r), (n r s : ℝ))) •
          andrewsMarmerLinearStat (Z r) g (fun s ↦ rankOf (fun i ↦ rC r s i ω))))
      atTop (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
      (fun r ↦ P r) (ProbabilityTheory.multivariateGaussian 0 1) := by
  obtain ⟨lam, hlam, heig_ev⟩ := heig
  rw [ProbabilityTheory.tendstoInDistribution_multivariateGaussian_iff
    Matrix.PosDef.one.posSemidef
    (fun r ↦ (measurable_andrewsMarmerWhitened (Z r) g (hrC_meas r)).aemeasurable)
    (HasLaw.id (μ := ProbabilityTheory.multivariateGaussian 0 1))]
  intro u
  by_cases hu : u = 0
  · subst hu
    have hv0 : NNReal.mk ((0 : EuclideanSpace ℝ (Fin k)).ofLp ⬝ᵥ
        (1 : Matrix (Fin k) (Fin k) ℝ).mulVec (0 : EuclideanSpace ℝ (Fin k)).ofLp)
        (Matrix.PosDef.one.posSemidef.dotProduct_mulVec_nonneg _) = 0 :=
      NNReal.coe_injective (by simp)
    simp_rw [inner_zero_right, hv0, ProbabilityTheory.gaussianReal_zero_var]
    refine ⟨fun _ ↦ aemeasurable_const, aemeasurable_id, ?_⟩
    have hconst : (fun r : ℕ ↦ (⟨(P r).map (fun _ : Ω r ↦ (0 : ℝ)), inferInstance⟩ :
        MeasureTheory.ProbabilityMeasure ℝ)) =
        fun _ ↦ ⟨(Measure.dirac (0 : ℝ)).map id, inferInstance⟩ :=
      funext fun r ↦ Subtype.ext (by simp)
    rw [hconst]; exact tendsto_const_nhds
  · simp_rw [inner_zero_left]
    exact andrewsMarmer_whitened_clt_dir hn1 heff hlam heig_ev hC₀ hδ
      hZ_max hZ_sq hg_mono hg_int hg_bd hrC_indep hrC_meas hrC_ident hrC_null u hu

/-- **Proposition 4.3 (`\label{prop: AMstat}`, Appendix E — chi-squared null limit)**:
under the regularity conditions on the instruments `Z_{si}`, score function `g`, and continuous
within-stratum i.i.d. errors `{r_{Csi}}`, the modified rank-based Anderson–Rubin statistic
`B_n^* = n A_n' Ω_n^{*-1} A_n` converges in distribution to `χ^2_k` as `(n - S) → ∞`. -/
theorem andrewsMarmerModStat_tendstoInDistribution_chiSquared
    {k : ℕ} {S : ℕ → ℕ} {n : (r : ℕ) → Fin (S r) → ℕ}
    {Z : (r : ℕ) → (s : Fin (S r)) → Fin (n r s) → EuclideanSpace ℝ (Fin k)} {g : ℝ → ℝ}
    {Ω : ℕ → Type*} [∀ r, MeasurableSpace (Ω r)]
    {P : (r : ℕ) → Measure (Ω r)} [∀ r, IsProbabilityMeasure (P r)]
    {rC : (r : ℕ) → (s : Fin (S r)) → Fin (n r s) → Ω r → ℝ}
    (hn1 : ∀ r s, 1 ≤ n r s)
    (heff : Tendsto (fun r ↦ (∑ s : Fin (S r), n r s) - S r) atTop atTop)
    (heig : ∃ lam > 0, ∀ᶠ r in atTop, ∀ i : Fin k,
      lam ≤ (andrewsMarmerModCov_isHermitian (n r) (Z r) g).eigenvalues i)
    {C₀ δ : ℝ} (hC₀ : 0 < C₀) (hδ : 0 < δ)
    (hZ_max : ∀ η : ℝ, 0 < η → ∀ᶠ r in atTop, ∀ s i,
      (Real.sqrt (∑ s' : Fin (S r), (n r s' : ℝ)))⁻¹ * ‖Z r s i‖ < η)
    (hZ_sq : ∀ r, ((∑ s : Fin (S r), (n r s : ℝ)))⁻¹ *
      ∑ s : Fin (S r), ∑ i : Fin (n r s), ‖Z r s i‖ ^ 2 < C₀)
    (hg_mono : MonotoneOn g (Set.Ioo 0 1))
    (hg_int : IntervalIntegrable (fun x ↦ |g x| ^ (2 + δ)) volume 0 1)
    (hg_bd : (∫ x in (0 : ℝ)..1, |g x| ^ (2 + δ)) < C₀)
    (hrC_indep : ∀ r, iIndepFun (fun p : Σ s : Fin (S r), Fin (n r s) ↦ rC r p.1 p.2) (P r))
    (hrC_meas : ∀ r s i, Measurable (rC r s i))
    (hrC_ident : ∀ r s i j, (P r).map (rC r s i) = (P r).map (rC r s j))
    (hrC_null : ∀ r s i, NullSingletonClass ((P r).map (rC r s i))) :
    TendstoInDistribution
      (fun r ω ↦ andrewsMarmerModStat (n r) (Z r) g (fun s ↦ rankOf (fun i ↦ rC r s i ω)))
      atTop (id : ℝ → ℝ) (fun r ↦ P r) (TauCeti.Probability.chiSquaredMeasure k) := by
  obtain ⟨lam, hlam, heig_ev⟩ := heig
  have hPosDef_ev := posDef_eventually_of_eigenvalues_ge hlam heig_ev
  have hw := andrewsMarmer_whitened_clt hn1 heff ⟨lam, hlam, heig_ev⟩ hC₀ hδ
    hZ_max hZ_sq hg_mono hg_int hg_bd hrC_indep hrC_meas hrC_ident hrC_null
  have hcont : Continuous (ProbabilityTheory.mahalanobisForm (1 : Matrix (Fin k) (Fin k) ℝ)) := by
    have hfun : ProbabilityTheory.mahalanobisForm (1 : Matrix (Fin k) (Fin k) ℝ) =
        fun x : EuclideanSpace ℝ (Fin k) ↦ ‖x‖ ^ 2 := by
      ext x; exact ProbabilityTheory.mahalanobisForm_one x
    rw [hfun]; exact continuous_norm.pow 2
  have hquad : TendstoInDistribution
      (fun r ω ↦ ProbabilityTheory.mahalanobisForm (1 : Matrix (Fin k) (Fin k) ℝ)
        (((CFC.sqrt (andrewsMarmerModCov (n r) (Z r) g))⁻¹).toEuclideanLin
          ((Real.sqrt (∑ s : Fin (S r), (n r s : ℝ))) •
            andrewsMarmerLinearStat (Z r) g (fun s ↦ rankOf (fun i ↦ rC r s i ω)))))
      atTop (id : ℝ → ℝ) (fun r ↦ P r) (TauCeti.Probability.chiSquaredMeasure k) := by
    have ht1 := (hw.continuous_comp hcont).tendsto
    have hmap_target :
        (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) 1).map
          (ProbabilityTheory.mahalanobisForm (1 : Matrix (Fin k) (Fin k) ℝ) ∘ id) =
        (TauCeti.Probability.chiSquaredMeasure k).map id := by
      have hcard_k : ((Fintype.card (Fin k) : ℕ) : ℝ) = (k : ℝ) := by simp
      rw [Function.comp_id, Measure.map_id, ← hcard_k]
      exact @ProbabilityTheory.map_mahalanobisForm_multivariateGaussian_zero
        (Fin k) _ _ 1 Matrix.PosDef.one
    refine ⟨fun r ↦ (hcont.measurable.comp
      (measurable_andrewsMarmerWhitened (Z r) g (hrC_meas r))).aemeasurable, aemeasurable_id, ?_⟩
    have hsub : (⟨(ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) 1).map
        (ProbabilityTheory.mahalanobisForm (1 : Matrix (Fin k) (Fin k) ℝ) ∘ id),
        inferInstance⟩ : MeasureTheory.ProbabilityMeasure ℝ) =
        ⟨(TauCeti.Probability.chiSquaredMeasure k).map id, inferInstance⟩ :=
      Subtype.ext hmap_target
    rwa [hsub] at ht1
  have hae_quad : ∀ᶠ r in atTop,
      (fun ω ↦ ProbabilityTheory.mahalanobisForm (1 : Matrix (Fin k) (Fin k) ℝ)
        (((CFC.sqrt (andrewsMarmerModCov (n r) (Z r) g))⁻¹).toEuclideanLin
          ((Real.sqrt (∑ s : Fin (S r), (n r s : ℝ))) •
            andrewsMarmerLinearStat (Z r) g (fun s ↦ rankOf (fun i ↦ rC r s i ω))))) =ᵐ[P r]
      (fun ω ↦ andrewsMarmerModStat (n r) (Z r) g (fun s ↦ rankOf (fun i ↦ rC r s i ω))) := by
    filter_upwards [hPosDef_ev] with r hS
    refine Eventually.of_forall fun ω ↦ ?_
    dsimp only; set N : ℝ := ∑ s : Fin (S r), (n r s : ℝ)
    rw [ProbabilityTheory.mahalanobisForm_one, map_smul, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg N), mul_pow, Real.sq_sqrt (by positivity),
      ← ProbabilityTheory.mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS, andrewsMarmerModStat_def]
  refine ⟨fun r ↦
      (Measurable.of_discrete (f := andrewsMarmerModStat (n r) (Z r) g)).comp_aemeasurable
        (measurable_rankOfStrata (hrC_meas r)).aemeasurable,
    aemeasurable_id, hquad.tendsto.congr' ?_⟩
  filter_upwards [hae_quad] with r hr; exact Subtype.ext (Measure.map_congr hr)

end Papers.arxiv_2402_14764
