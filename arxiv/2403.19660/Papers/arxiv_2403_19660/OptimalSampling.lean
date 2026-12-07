module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Zhang, Bing-Zhao Li, "Discrete Linear
   Canonical Transform on Graphs: Uncertainty Principle and Sampling", arXiv:2403.19660 (v3),
   https://arxiv.org/abs/2403.19660. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.NumericalAnalysis.PseudoinverseConditioning
public import Papers.arxiv_2403_19660.SamplingRecovery
public import Papers.arxiv_2403_19660.UncertaintyPrinciple

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Optimal Sampling Operators and Greedy Node Selection in the GLCT Domain

Perturbation analysis of noisy Moore–Penrose sampling recovery, reduced bandlimited Gram
operators, A/D/E/T-optimal experimental design objectives across all seven GLCT sampling
strategies (MinFro, MaxVertex, MaxSpec, MaxVol, MinPinv, MaxSigMin, and MaxSig), Remark 5,
and greedy subset selection on `EuclideanSpace ℂ ι`, proved under standard Lean axioms.

## Main declarations

- **Noisy sampling and perturbation bounds**: `noisySampledSignal`, `noisyInterpRecovery`,
  `noisyInterpRecovery_eq_add`, `norm_noisyInterpRecovery_sub_eq`, `l2_opNorm_iglctSubmatrix`,
  `norm_noisyInterpRecovery_sub_le`, and `norm_noisyInterpRecovery_sub_le_pinv`.
- **Reduced Gram matrix (`sampledGramMatrix`)**: `sampledGramMatrix_samplingMatrix_eq`,
  `posSemidef_sampledGramMatrix`, `isUnit_sampledGramMatrix`, `posDef_sampledGramMatrix`, and
  `eigenvalues₀_sampledGramMatrix_eq_sq_singularValues`.
- **A-, D-, E-, and T-optimal design functionals**: `aOptimalTraceInv`, `minFroPinvSq`,
  `minPinvSumSq`, `aOptimalTraceInv_eq_minFroPinvSq`, `aOptimalTraceInv_eq_minPinvSumSq`,
  `maxVolProdEig`, `dOptimalDetInv`, `dOptimalDetInv_le_iff_maxVolProdEig_le`, `eOptimalOpNorm`,
  `maxSigMinVal`, `eOptimalOpNorm_le_iff_maxSigMinVal_le`, `tOptimalTrace`, `maxSigSumSq`,
  `tOptimalTrace_eq_maxSigSumSq`, and `tOptimalTrace_eq_sum_norm_sq_spectralDiag_mul`.
- **MaxVertex, MaxSpec, and Remark 5**: `maxVertexEnergy`, `maxSpecEnergy`,
  `maxSpecPrefixEnergy`, `maxVertexEnergy_vertexProj_eq_norm_sq_iff`,
  `maxSpecPrefixEnergy_eq_norm_sq_iff`, `maxSpecEnergy_eq_maxVertexEnergy`,
  `maxVertexEnergy_vertexProj_spectralProj_le_localizationMaxEig`,
  `l2_opNorm_glct_mul_vertexProj_mul_spectralProj`,
  `sum_maxVertexEnergy_samplingMatrix_basis_eq_tOptimalTrace`,
  `frobenius_norm_sq_vertexProj_mul_spectralProj`, and
  `frobenius_norm_sq_glct_mul_vertexProj_mul_spectralProj`.
- **Greedy subset selection**: `subsetSamplingMatrix`, `iglctRowSubmatrix`, `maxSigSetObj`,
  `maxSigMinSetObj`, `maxVolSetObj`, `greedySamplingStep`, `greedySamplingSet`,
  `subset_greedySamplingStep`, `greedySamplingStep_max`, `card_greedySamplingSet`,
  `maxSigSetObj_mono`, `maxSigMinSetObj_mono`, `maxVolSetObj_mono`, and
  `greedySamplingSet_mono_of_monotone`.

## Source correspondence

Corresponds to `elsarticle-template.tex` (`arXiv:2403.19660v3`),
Section 4, Subsection 4.4 (Optimal Sampling Operator, `L543–630`):
- Noisy sampling recovery and spectral error bound (`L544–551`): `noisySampledSignal`,
  `noisyInterpRecovery`, `noisyInterpRecovery_eq_add`, `norm_noisyInterpRecovery_sub_eq`,
  `norm_noisyInterpRecovery_sub_le`, `norm_noisyInterpRecovery_sub_le_pinv`.
- Strategies 1–7 (Eqs. (26)–(32), `L554–592`), Remark 5 (`L590–592`), and Table 1 (`L595–613`):
  `sampledGramMatrix`, `aOptimalTraceInv`, `minFroPinvSq`, `minPinvSumSq`,
  `maxVertexEnergy`, `maxSpecEnergy`, `maxSpecPrefixEnergy`, `maxVolProdEig`, `dOptimalDetInv`,
  `eOptimalOpNorm`, `maxSigMinVal`, `tOptimalTrace`, `maxSigSumSq`, and their equivalence and
  localization theorems (preceding the numerical comparison in Figure 5).
- Algorithm 1 (`L616–630`): `subsetSamplingMatrix`, `iglctRowSubmatrix`,
  `maxSigSetObj`, `maxSigMinSetObj`, `maxVolSetObj`, `greedySamplingStep`, `greedySamplingSet`,
  cardinality, local optimality, and subset monotonicity.

## Formalization Notes

- Subsection 4.4, Strategy 1 Eq. (26), Strategy 5 Eq. (30), and Table 1 Rows 1 and 5
  (`elsarticle-template.tex:554–577, 604, 608`): Eq. (26) and Table 1 Row 1 equate minimizing
  `‖P‖_F` (`P = (D O^{-M}_{|F|})^†`) with minimizing `‖Σ_F O^M D_S‖_F`, while Strategy 5 Eq. (30)
  writes `σ_i^2(Σ_F O^M D) = σ_i^2(P)` and Table 1 Row 5 pairs `min ∑ σ_i^2(Σ_F O^M D)` with
  `E-optimal` (`min ‖(D B^M)^†‖_2`). For qualified sampling, `‖P‖_F^2 = ∑ σ_i^2(P)` equals the
  A-optimal inverse-Gram trace `tr((O^M_F D_S O^{-M}_F)^{-1})` (`aOptimalTraceInv_eq_minFroPinvSq`
  and `minFroPinvSq_eq_minPinvSumSq`), whereas `‖Σ_F O^M D_S‖_F^2` equals the T-optimal / MaxSig
  objective `tr(B^M_F D_S B^M_F) = ∑ σ_i^2(D O^{-M}_{|F|})`
  (`tOptimalTrace_eq_sum_norm_sq_spectralDiag_mul` and `tOptimalTrace_eq_maxSigSumSq`); see
  `Counterexamples.lean` and `README.md#formalization-notes`.
- Subsection 4.4, Strategy 3 Eq. (28), Remark 5, and Table 1 Rows 2–3
  (`elsarticle-template.tex:564–567, 590–592, 605–606`): in Eq. (28), the spectral prefix energy
  `∑_{i ∈ F₀} |(O^M x)_i|^2` depends only on `|F₀|` rather than the sampled vertex subset `S`,
  whereas by unitarity of `O^M`, `‖O^M D_S x‖^2 = ‖D_S x‖^2` (`maxSpecEnergy_eq_maxVertexEnergy`)
  identically. Moreover, for `x = B^M y`, `‖D_S B^M‖_F^2 = ‖O^M D_S B^M‖_F^2 = tr(B^M D_S B^M)`
  corresponds to the T-optimal trace rather than A-optimal or D-optimal rankings in Table 1
  Rows 2–3; see `Counterexamples.lean` and `README.md#formalization-notes`.
-/

public section
noncomputable section

open Complex Matrix
open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2403_19660

section InternalHelpers
private lemma toEuclideanLin_mul_apply {l m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix l m ℂ) (B : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul 2 2 2]; rfl

private lemma toEuclideanLin_apply_coord {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (x : EuclideanSpace ℂ n) (i : m) :
    A.toEuclideanLin x i = (A *ᵥ x.ofLp) i := rfl

private lemma toEuclideanLin_injective_of_mulVec {m n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix m n ℂ} (hA : Function.Injective A.mulVec) :
    Function.Injective A.toEuclideanLin := fun _ _ huv ↦
  WithLp.ofLp_injective 2 (hA (congrArg WithLp.ofLp huv))

private lemma re_trace_conjTranspose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : RCLike.re (Aᴴ * A).trace = ∑ j : n, ∑ i : m, ‖A i j‖ ^ 2 := by
  rw [Matrix.trace, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]; exact RCLike.ofReal_re _

private lemma re_trace_mul_conjTranspose_self {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : RCLike.re (A * Aᴴ).trace = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  rw [Matrix.trace_mul_comm, re_trace_conjTranspose_mul_self, Finset.sum_comm]

private lemma unitarilyInvariant_frobenius_toEuclideanLin_sq {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) :
    TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ (EuclideanSpace ℂ n) (EuclideanSpace ℂ m)
      A.toEuclideanLin ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  classical
  let b := EuclideanSpace.basisFun n ℂ; let c := EuclideanSpace.basisFun m ℂ
  rw [TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply_eq_sum_norm_inner_sq b c,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hinner : ⟪c i, A.toEuclideanLin (b j)⟫_ℂ = A i j := by
    rw [EuclideanSpace.basisFun_inner, toEuclideanLin_apply_coord, EuclideanSpace.basisFun_apply]
    simp [Matrix.mulVec, dotProduct]
  rw [hinner]
end InternalHelpers

/-! ### 1. Noisy Sampling Recovery and Perturbation Error Bounds -/

section NoisySamplingDefs
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
/-- Noisy sampled graph signal `x_S = D x + e` corrupted by additive measurement noise `e`. -/
def noisySampledSignal (D : Matrix κ ι ℂ) (x : EuclideanSpace ℂ ι) (e : EuclideanSpace ℂ κ) :
    EuclideanSpace ℂ κ := sampledSignal D x + e
theorem noisySampledSignal_def (D : Matrix κ ι ℂ) (x : EuclideanSpace ℂ ι)
    (e : EuclideanSpace ℂ κ) : noisySampledSignal D x e = sampledSignal D x + e := by rfl

variable [Fintype κ] [DecidableEq κ]
/-- Linearly interpolated graph signal `x_R = R (D x + e)` reconstructed from noisy samples. -/
def noisyInterpRecovery (R : Matrix ι κ ℂ) (D : Matrix κ ι ℂ) (x : EuclideanSpace ℂ ι)
    (e : EuclideanSpace ℂ κ) : EuclideanSpace ℂ ι := R.toEuclideanLin (noisySampledSignal D x e)
theorem noisyInterpRecovery_def (R : Matrix ι κ ℂ) (D : Matrix κ ι ℂ) (x : EuclideanSpace ℂ ι)
    (e : EuclideanSpace ℂ κ) :
    noisyInterpRecovery R D x e = R.toEuclideanLin (noisySampledSignal D x e) := by rfl
/-- Additive decomposition `noisyInterpRecovery R D x e = interpRecovery R D x + R e`. -/
theorem noisyInterpRecovery_eq_interpRecovery_add (R : Matrix ι κ ℂ) (D : Matrix κ ι ℂ)
    (x : EuclideanSpace ℂ ι) (e : EuclideanSpace ℂ κ) :
    noisyInterpRecovery R D x e = interpRecovery R D x + R.toEuclideanLin e := by
  rw [noisyInterpRecovery_def, noisySampledSignal_def, map_add, ← interpRecovery_def]
/-- Qualified noisy recovery yields `x + (recoveryMatrix D O F) e` on bandlimited signals. -/
theorem noisyInterpRecovery_eq_add {D : Matrix κ ι ℂ} {O : unitaryGroup ι ℂ} {F : Finset ι}
    (hD : IsQualifiedSampling D O F) {x : EuclideanSpace ℂ ι} (hx : x ∈ bandlimitedSubspace O F)
    (e : EuclideanSpace ℂ κ) : noisyInterpRecovery (recoveryMatrix D O F) D x e =
      x + (recoveryMatrix D O F).toEuclideanLin e := by
  rw [noisyInterpRecovery_eq_interpRecovery_add, interpRecovery_recoveryMatrix_eq_self hD hx]
/-- `recoveryMatrix D O F` and `recoveryPinv D O F` induce equal Euclidean perturbation norms. -/
@[simp] theorem norm_recoveryMatrix_toEuclideanLin (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ)
    (F : Finset ι) (e : EuclideanSpace ℂ κ) :
    ‖(recoveryMatrix D O F).toEuclideanLin e‖ = ‖(recoveryPinv D O F).toEuclideanLin e‖ := by
  rw [recoveryMatrix_def, toEuclideanLin_mul_apply, norm_iglctSubmatrix_toEuclideanLin]
/-- Error identity `‖x_R - x‖ = ‖(recoveryMatrix D O F) e‖` on `bandlimitedSubspace O F`. -/
theorem norm_noisyInterpRecovery_sub_eq_recoveryMatrix {D : Matrix κ ι ℂ} {O : unitaryGroup ι ℂ}
    {F : Finset ι} (hD : IsQualifiedSampling D O F) {x : EuclideanSpace ℂ ι}
    (hx : x ∈ bandlimitedSubspace O F) (e : EuclideanSpace ℂ κ) :
    ‖noisyInterpRecovery (recoveryMatrix D O F) D x e - x‖ =
      ‖(recoveryMatrix D O F).toEuclideanLin e‖ := by
  rw [noisyInterpRecovery_eq_add hD hx e, add_sub_cancel_left]
/-- Spectral error identity `‖x_R - x‖ = ‖(recoveryPinv D O F) e‖` on bandlimited inputs. -/
theorem norm_noisyInterpRecovery_sub_eq {D : Matrix κ ι ℂ} {O : unitaryGroup ι ℂ} {F : Finset ι}
    (hD : IsQualifiedSampling D O F) {x : EuclideanSpace ℂ ι} (hx : x ∈ bandlimitedSubspace O F)
    (e : EuclideanSpace ℂ κ) : ‖noisyInterpRecovery (recoveryMatrix D O F) D x e - x‖ =
      ‖(recoveryPinv D O F).toEuclideanLin e‖ := by
  rw [norm_noisyInterpRecovery_sub_eq_recoveryMatrix hD hx e, norm_recoveryMatrix_toEuclideanLin]
end NoisySamplingDefs

section NoisySamplingBounds
open scoped Matrix.Norms.L2Operator
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
private lemma l2_opNorm_toEuclideanLin_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (u : EuclideanSpace ℂ n) : ‖A.toEuclideanLin u‖ ≤ ‖A‖ * ‖u‖ :=
  ContinuousLinearMap.le_opNorm ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n)).trans
    LinearMap.toContinuousLinearMap A) u
/-- Exact `L2Operator` norm of `iglctSubmatrix O F` (`1` when `F.Nonempty`, `0` otherwise). -/
theorem l2_opNorm_iglctSubmatrix (O : unitaryGroup ι ℂ) (F : Finset ι) :
    ‖iglctSubmatrix O F‖ = if F.Nonempty then 1 else 0 := by
  split_ifs with hF
  · have : Nonempty F := Finset.nonempty_coe_sort.mpr hF
    have hsq : ‖iglctSubmatrix O F‖ * ‖iglctSubmatrix O F‖ = 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self (iglctSubmatrix O F),
        iglctSubmatrix_conjTranspose_mul_self, Matrix.l2_opNorm_one]
    nlinarith [norm_nonneg (iglctSubmatrix O F)]
  · rw [Finset.not_nonempty_iff_eq_empty] at hF; subst hF
    have h0 : iglctSubmatrix O (∅ : Finset ι) = 0 := by
      ext i j; exact (Finset.notMem_empty j.1 j.2).elim
    rw [h0, norm_zero]
/-- Submultiplicative bound `‖x_R - x‖ ≤ ‖iglctSubmatrix O F‖ * ‖recoveryPinv D O F‖ * ‖e‖`. -/
theorem norm_noisyInterpRecovery_sub_le {D : Matrix κ ι ℂ} {O : unitaryGroup ι ℂ} {F : Finset ι}
    (hD : IsQualifiedSampling D O F) {x : EuclideanSpace ℂ ι} (hx : x ∈ bandlimitedSubspace O F)
    (e : EuclideanSpace ℂ κ) : ‖noisyInterpRecovery (recoveryMatrix D O F) D x e - x‖ ≤
      ‖iglctSubmatrix O F‖ * ‖recoveryPinv D O F‖ * ‖e‖ := by
  rw [norm_noisyInterpRecovery_sub_eq_recoveryMatrix hD hx e, recoveryMatrix_def,
    toEuclideanLin_mul_apply]
  exact (l2_opNorm_toEuclideanLin_le (iglctSubmatrix O F) _).trans
    ((mul_le_mul_of_nonneg_left (l2_opNorm_toEuclideanLin_le (recoveryPinv D O F) e)
      (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
/-- Spectral recovery bound `‖x_R - x‖ ≤ ‖recoveryPinv D O F‖ * ‖e‖` on bandlimited inputs. -/
theorem norm_noisyInterpRecovery_sub_le_pinv {D : Matrix κ ι ℂ} {O : unitaryGroup ι ℂ}
    {F : Finset ι} (hD : IsQualifiedSampling D O F) {x : EuclideanSpace ℂ ι}
    (hx : x ∈ bandlimitedSubspace O F) (e : EuclideanSpace ℂ κ) :
    ‖noisyInterpRecovery (recoveryMatrix D O F) D x e - x‖ ≤ ‖recoveryPinv D O F‖ * ‖e‖ := by
  rw [norm_noisyInterpRecovery_sub_eq hD hx e]
  exact l2_opNorm_toEuclideanLin_le (recoveryPinv D O F) e
end NoisySamplingBounds

/-! ### 2. Reduced Bandlimited Gram Matrix and Spectral Calculus -/

section SampledGramMatrix
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
/-- Reduced `|F| × |F|` Gram matrix `(D * iglctSubmatrix O F)ᴴ * (D * iglctSubmatrix O F)`. -/
def sampledGramMatrix (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ) (F : Finset ι) : Matrix F F ℂ :=
  (D * iglctSubmatrix O F)ᴴ * (D * iglctSubmatrix O F)
theorem sampledGramMatrix_def (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ) (F : Finset ι) :
    sampledGramMatrix D O F = (D * iglctSubmatrix O F)ᴴ * (D * iglctSubmatrix O F) := by rfl
/-- Projector factorization of `sampledGramMatrix (samplingMatrix s) O F` for injective `s`. -/
theorem sampledGramMatrix_samplingMatrix_eq {s : κ → ι} (hs : Function.Injective s)
    (O : unitaryGroup ι ℂ) (F : Finset ι) : sampledGramMatrix (samplingMatrix s) O F =
      glctSubmatrix O F * vertexProj (Finset.univ.image s) * iglctSubmatrix O F := by
  calc sampledGramMatrix (samplingMatrix s) O F
      = (iglctSubmatrix O F)ᴴ * ((samplingMatrix s)ᴴ * samplingMatrix s) *
          iglctSubmatrix O F := by
        simp only [sampledGramMatrix_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = glctSubmatrix O F * vertexProj (Finset.univ.image s) * iglctSubmatrix O F := by
        rw [← glctSubmatrix_eq_conjTranspose_iglctSubmatrix,
          samplingMatrix_conjTranspose_mul_self hs]
/-- `sampledGramMatrix D O F` is unconditionally positive semidefinite. -/
theorem posSemidef_sampledGramMatrix (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ) (F : Finset ι) :
    (sampledGramMatrix D O F).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self (D * iglctSubmatrix O F)
/-- `sampledGramMatrix D O F` is unconditionally Hermitian. -/
theorem isHermitian_sampledGramMatrix (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ) (F : Finset ι) :
    (sampledGramMatrix D O F).IsHermitian := (posSemidef_sampledGramMatrix D O F).isHermitian
/-- Under `IsQualifiedSampling D O F`, `sampledGramMatrix D O F` is invertible. -/
theorem isUnit_sampledGramMatrix {D : Matrix κ ι ℂ} {O : unitaryGroup ι ℂ} {F : Finset ι}
    (hD : IsQualifiedSampling D O F) : IsUnit (sampledGramMatrix D O F) :=
  (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card (D * iglctSubmatrix O F)).mpr
    (isQualifiedSampling_iff.mp hD)
/-- Under `IsQualifiedSampling D O F`, `sampledGramMatrix D O F` is strictly positive definite. -/
theorem posDef_sampledGramMatrix {D : Matrix κ ι ℂ} {O : unitaryGroup ι ℂ} {F : Finset ι}
    (hD : IsQualifiedSampling D O F) : (sampledGramMatrix D O F).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_sampledGramMatrix D O F)
    fun x hx ↦ ?_
  let C : Matrix κ F ℂ := D * iglctSubmatrix O F
  have hy_ne : C *ᵥ x ≠ 0 := fun h0 ↦ hx (hD.mulVec_injective (h0.trans (mulVec_zero C).symm))
  rw [show star x ⬝ᵥ (sampledGramMatrix D O F *ᵥ x) = star (C *ᵥ x) ⬝ᵥ (C *ᵥ x) by
    rw [sampledGramMatrix_def, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose,
      star_star]]
  exact Matrix.dotProduct_star_self_pos_iff.mpr hy_ne
/-- Sorted eigenvalues of `sampledGramMatrix D O F` match squared singular values. -/
theorem eigenvalues₀_sampledGramMatrix_eq_sq_singularValues (D : Matrix κ ι ℂ)
    (O : unitaryGroup ι ℂ) (F : Finset ι) (k : Fin (Fintype.card F)) :
    (posSemidef_sampledGramMatrix D O F).isHermitian.eigenvalues₀ k =
      ((D * iglctSubmatrix O F).toEuclideanLin.singularValues k) ^ 2 := by
  classical
  set T := (D * iglctSubmatrix O F).toEuclideanLin
  have hF : Module.finrank ℂ (EuclideanSpace ℂ F) = Fintype.card F := finrank_euclideanSpace
  let w := T.rightSingularBasis.reindex (finCongr hF)
  let μ : Fin (Fintype.card F) → ℝ := fun j ↦ T.singularValues j ^ 2
  have hcomp : (sampledGramMatrix D O F).toEuclideanLin = LinearMap.adjoint T ∘ₗ T := by
    ext x; rw [sampledGramMatrix_def, toEuclideanLin_mul_apply,
      toEuclideanLin_conjTranspose_eq_adjoint]; rfl
  have hw (j : Fin (Fintype.card F)) :
      (sampledGramMatrix D O F).toEuclideanLin (w j) = (μ j : ℝ) • w j := by
    rw [hcomp]
    have heig := T.adjoint_comp_self_rightSingularBasis ((finCongr hF).symm j)
    simp only [w, μ, OrthonormalBasis.reindex_apply]
    rw [heig, show (((finCongr hF).symm j : Fin _) : ℕ) = j from rfl]
    ext i; simp [Complex.real_smul]
  have hSymm : (sampledGramMatrix D O F).toEuclideanLin.IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr (posSemidef_sampledGramMatrix D O F).isHermitian
  exact congr_fun
    (hSymm.eigenvalues_eq_of_eigenbasis hF w (fun _ _ h ↦ T.sq_singularValues_antitone h) hw) k
end SampledGramMatrix

/-! ### 3. Optimal Experimental Design Criteria and Sampling Strategies -/

section AOptimalAndMinFro
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
/-- A-optimal design criterion: real trace of `(sampledGramMatrix D O F)⁻¹`. -/
def aOptimalTraceInv (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ) (F : Finset ι) : ℝ :=
  RCLike.re ((sampledGramMatrix D O F)⁻¹.trace)
theorem aOptimalTraceInv_def (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ) (F : Finset ι) :
    aOptimalTraceInv D O F = RCLike.re ((sampledGramMatrix D O F)⁻¹.trace) := by rfl
/-- Squared Frobenius norm `∑ i, ∑ j, ‖recoveryPinv D O F i j‖ ^ 2` of `recoveryPinv D O F`. -/
def minFroPinvSq (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ) (F : Finset ι) : ℝ :=
  ∑ i : F, ∑ j : κ, ‖recoveryPinv D O F i j‖ ^ 2
theorem minFroPinvSq_def (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ) (F : Finset ι) :
    minFroPinvSq D O F = ∑ i : F, ∑ j : κ, ‖recoveryPinv D O F i j‖ ^ 2 := by rfl

section FrobeniusNormBridge
open scoped Matrix.Norms.Frobenius
/-- Under `Matrix.Norms.Frobenius`, `minFroPinvSq D O F` equals `‖recoveryPinv D O F‖ ^ 2`. -/
theorem minFroPinvSq_eq_frobenius_norm_sq (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ)
    (F : Finset ι) : minFroPinvSq D O F = ‖recoveryPinv D O F‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, minFroPinvSq_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    (Complex.normSq_eq_norm_sq (recoveryPinv D O F i j)).symm
end FrobeniusNormBridge

/-- Under `IsQualifiedSampling D O F`, `P * Pᴴ = (sampledGramMatrix D O F)⁻¹`. -/
theorem recoveryPinv_mul_conjTranspose_eq_inv_sampledGramMatrix {D : Matrix κ ι ℂ}
    {O : unitaryGroup ι ℂ} {F : Finset ι} (hD : IsQualifiedSampling D O F) :
    recoveryPinv D O F * (recoveryPinv D O F)ᴴ = (sampledGramMatrix D O F)⁻¹ := by
  set C : Matrix κ F ℂ := D * iglctSubmatrix O F; set G := sampledGramMatrix D O F
  have hdet : IsUnit G.det := G.isUnit_iff_isUnit_det.mp (isUnit_sampledGramMatrix hD)
  have hGinvH : (G⁻¹)ᴴ = G⁻¹ := (isHermitian_sampledGramMatrix D O F).inv.eq
  have hpinv : recoveryPinv D O F = G⁻¹ * Cᴴ := by
    rw [recoveryPinv_def, Matrix.pinv_eq_of_mulVec_injective hD.mulVec_injective]; rfl
  calc recoveryPinv D O F * (recoveryPinv D O F)ᴴ
      = (G⁻¹ * Cᴴ) * (C * (G⁻¹)ᴴ) := by
        rw [hpinv, Matrix.conjTranspose_mul G⁻¹ Cᴴ, Matrix.conjTranspose_conjTranspose]
    _ = (G⁻¹ * G) * G⁻¹ := by
        rw [hGinvH]; simp only [G, C, sampledGramMatrix_def, Matrix.mul_assoc]
    _ = G⁻¹ := by rw [G.nonsing_inv_mul hdet, Matrix.one_mul]
/-- Under `IsQualifiedSampling D O F`, `aOptimalTraceInv D O F = minFroPinvSq D O F`. -/
theorem aOptimalTraceInv_eq_minFroPinvSq {D : Matrix κ ι ℂ} {O : unitaryGroup ι ℂ} {F : Finset ι}
    (hD : IsQualifiedSampling D O F) : aOptimalTraceInv D O F = minFroPinvSq D O F := by
  rw [aOptimalTraceInv_def, ← recoveryPinv_mul_conjTranspose_eq_inv_sampledGramMatrix hD,
    re_trace_mul_conjTranspose_self, minFroPinvSq_def]

variable [DecidableEq κ]
/-- Sum of squared singular values of `(recoveryPinv D O F).toEuclideanLin`. -/
def minPinvSumSq (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ) (F : Finset ι) : ℝ :=
  ∑ i : Fin (Module.finrank ℂ (EuclideanSpace ℂ κ)),
    ((recoveryPinv D O F).toEuclideanLin.singularValues i) ^ 2
theorem minPinvSumSq_def (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ) (F : Finset ι) :
    minPinvSumSq D O F = ∑ i : Fin (Module.finrank ℂ (EuclideanSpace ℂ κ)),
      ((recoveryPinv D O F).toEuclideanLin.singularValues i) ^ 2 := by rfl
/-- Exact equality `minFroPinvSq D O F = minPinvSumSq D O F`. -/
theorem minFroPinvSq_eq_minPinvSumSq (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ) (F : Finset ι) :
    minFroPinvSq D O F = minPinvSumSq D O F := by
  rw [minFroPinvSq_def, ← unitarilyInvariant_frobenius_toEuclideanLin_sq,
    LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues, minPinvSumSq_def]
/-- `minPinvSumSq D O F` reduces to `∑ i : Fin (Fintype.card F), σ_i(recoveryPinv D O F) ^ 2`. -/
theorem minPinvSumSq_eq_sum_card_singularValues (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ)
    (F : Finset ι) : minPinvSumSq D O F = ∑ i : Fin (Fintype.card F),
      ((recoveryPinv D O F).toEuclideanLin.singularValues i) ^ 2 := by
  let T := (recoveryPinv D O F).toEuclideanLin
  have hsum₁ : minPinvSumSq D O F = T.singularValues.sum fun _ s ↦ s ^ 2 := by
    rw [minPinvSumSq_def]; exact T.sum_fin_singularValues (fun s ↦ s ^ 2) (zero_pow two_ne_zero)
  have hsum₂ : (∑ i : Fin (Module.finrank ℂ (EuclideanSpace ℂ F)),
      (LinearMap.adjoint T).singularValues i ^ 2) = (LinearMap.adjoint T).singularValues.sum
        fun _ s ↦ s ^ 2 := (LinearMap.adjoint T).sum_fin_singularValues _ (zero_pow two_ne_zero)
  rw [hsum₁, ← T.singularValues_adjoint, ← hsum₂]
  exact Finset.sum_equiv (finCongr finrank_euclideanSpace) (by simp) (by simp)
/-- Under `IsQualifiedSampling D O F`, `aOptimalTraceInv D O F = minPinvSumSq D O F`. -/
theorem aOptimalTraceInv_eq_minPinvSumSq {D : Matrix κ ι ℂ} {O : unitaryGroup ι ℂ} {F : Finset ι}
    (hD : IsQualifiedSampling D O F) : aOptimalTraceInv D O F = minPinvSumSq D O F := by
  rw [aOptimalTraceInv_eq_minFroPinvSq hD, minFroPinvSq_eq_minPinvSumSq]
end AOptimalAndMinFro

section DOptimalAndMaxVol
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
section SingleSampling
variable {κ : Type*} [Fintype κ]
/-- MaxVol criterion: product of the eigenvalues of `sampledGramMatrix D O F`. -/
def maxVolProdEig (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ) (F : Finset ι) : ℝ :=
  ∏ i : F, (posSemidef_sampledGramMatrix D O F).isHermitian.eigenvalues i
theorem maxVolProdEig_def (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ) (F : Finset ι) :
    maxVolProdEig D O F =
      ∏ i : F, (posSemidef_sampledGramMatrix D O F).isHermitian.eigenvalues i := by rfl
/-- D-optimal design criterion: real determinant of `(sampledGramMatrix D O F)⁻¹`. -/
def dOptimalDetInv (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ) (F : Finset ι) : ℝ :=
  RCLike.re ((sampledGramMatrix D O F)⁻¹.det)
theorem dOptimalDetInv_def (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ) (F : Finset ι) :
    dOptimalDetInv D O F = RCLike.re ((sampledGramMatrix D O F)⁻¹.det) := by rfl
private lemma det_sampledGramMatrix_eq_ofReal (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ)
    (F : Finset ι) : (sampledGramMatrix D O F).det = (maxVolProdEig D O F : ℂ) := by
  rw [(posSemidef_sampledGramMatrix D O F).isHermitian.det_eq_prod_eigenvalues, maxVolProdEig_def]
  push_cast; rfl
/-- `maxVolProdEig D O F` equals the real part of `(sampledGramMatrix D O F).det`. -/
theorem maxVolProdEig_eq_re_det (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ) (F : Finset ι) :
    maxVolProdEig D O F = RCLike.re (sampledGramMatrix D O F).det := by
  rw [det_sampledGramMatrix_eq_ofReal]; exact (Complex.ofReal_re _).symm
/-- `maxVolProdEig D O F` equals the product of squared singular values of `D * O^{-M}_F`. -/
theorem maxVolProdEig_eq_prod_sq_singularValues (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ)
    (F : Finset ι) : maxVolProdEig D O F = ∏ i : Fin (Module.finrank ℂ (EuclideanSpace ℂ F)),
      ((D * iglctSubmatrix O F).toEuclideanLin.singularValues i) ^ 2 := by
  classical
  let hH := (posSemidef_sampledGramMatrix D O F).isHermitian
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card F))).symm
  rw [maxVolProdEig_def, show (∏ i : F, hH.eigenvalues i) = ∏ k, hH.eigenvalues₀ k from
    Equiv.prod_comp e hH.eigenvalues₀]
  exact (Finset.prod_congr rfl fun k _ ↦
    eigenvalues₀_sampledGramMatrix_eq_sq_singularValues D O F k).trans
      (Finset.prod_equiv (finCongr finrank_euclideanSpace) (by simp) (by simp)).symm
/-- Under `IsQualifiedSampling D O F`, `maxVolProdEig D O F` is strictly positive. -/
theorem maxVolProdEig_pos {D : Matrix κ ι ℂ} {O : unitaryGroup ι ℂ} {F : Finset ι}
    (hD : IsQualifiedSampling D O F) : 0 < maxVolProdEig D O F := by
  have hnn : 0 ≤ maxVolProdEig D O F := Finset.prod_nonneg fun i _ ↦
    (posSemidef_sampledGramMatrix D O F).eigenvalues_nonneg i
  have hdet : (sampledGramMatrix D O F).det ≠ 0 :=
    ((sampledGramMatrix D O F).isUnit_iff_isUnit_det.mp (isUnit_sampledGramMatrix hD)).ne_zero
  rw [det_sampledGramMatrix_eq_ofReal, ne_eq, Complex.ofReal_eq_zero] at hdet
  exact lt_of_le_of_ne hnn (Ne.symm hdet)
/-- Exact reciprocal relation `dOptimalDetInv D O F = (maxVolProdEig D O F)⁻¹`. -/
theorem dOptimalDetInv_eq_inv_maxVolProdEig (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ)
    (F : Finset ι) : dOptimalDetInv D O F = (maxVolProdEig D O F)⁻¹ := by
  rw [dOptimalDetInv_def, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
    det_sampledGramMatrix_eq_ofReal, ← Complex.ofReal_inv]; exact Complex.ofReal_re _
end SingleSampling
/-- Order-reversing equivalence between D-optimality and MaxVol across qualified operators. -/
theorem dOptimalDetInv_le_iff_maxVolProdEig_le {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    {D₁ : Matrix κ₁ ι ℂ} {D₂ : Matrix κ₂ ι ℂ} {O : unitaryGroup ι ℂ} {F : Finset ι}
    (hD₁ : IsQualifiedSampling D₁ O F) (hD₂ : IsQualifiedSampling D₂ O F) :
    dOptimalDetInv D₁ O F ≤ dOptimalDetInv D₂ O F ↔
      maxVolProdEig D₂ O F ≤ maxVolProdEig D₁ O F := by
  rw [dOptimalDetInv_eq_inv_maxVolProdEig, dOptimalDetInv_eq_inv_maxVolProdEig,
    inv_le_inv₀ (maxVolProdEig_pos hD₁) (maxVolProdEig_pos hD₂)]
end DOptimalAndMaxVol

section EOptimalAndMaxSigMin
open scoped Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
section MaxSigMinBasic
variable {κ : Type*} [Fintype κ]
/-- MaxSigMin criterion: domain-minimum singular value of `D * iglctSubmatrix O F`. -/
def maxSigMinVal (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ) (F : Finset ι) : ℝ :=
  (D * iglctSubmatrix O F).minSingularValue
theorem maxSigMinVal_def (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ) (F : Finset ι) :
    maxSigMinVal D O F = (D * iglctSubmatrix O F).minSingularValue := by rfl
/-- Under `IsQualifiedSampling D O F` and `F.Nonempty`, `0 < maxSigMinVal D O F`. -/
theorem maxSigMinVal_pos {D : Matrix κ ι ℂ} {O : unitaryGroup ι ℂ} {F : Finset ι}
    (hD : IsQualifiedSampling D O F) (hF : F.Nonempty) : 0 < maxSigMinVal D O F := by
  rw [maxSigMinVal_def, Matrix.minSingularValue_pos_iff]
  exact ⟨Finset.nonempty_coe_sort.mpr hF, toEuclideanLin_injective_of_mulVec hD.mulVec_injective⟩

variable [DecidableEq κ]
/-- E-optimal design criterion: spectral operator norm `‖(D * spectralProj O F).pinv‖`. -/
def eOptimalOpNorm (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ) (F : Finset ι) : ℝ :=
  ‖(D * spectralProj O F).pinv‖
theorem eOptimalOpNorm_def (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ) (F : Finset ι) :
    eOptimalOpNorm D O F = ‖(D * spectralProj O F).pinv‖ := by rfl
/-- `eOptimalOpNorm D O F` equals the spectral operator norm `‖recoveryPinv D O F‖`. -/
theorem eOptimalOpNorm_eq_norm_recoveryPinv (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ)
    (F : Finset ι) : eOptimalOpNorm D O F = ‖recoveryPinv D O F‖ := by
  rw [eOptimalOpNorm_def, pinv_mul_spectralProj_eq_recoveryMatrix]
  let L₁ := (Matrix.toEuclideanLin (𝕜 := ℂ) (m := ι) (n := κ)).trans
    LinearMap.toContinuousLinearMap (recoveryMatrix D O F)
  let L₂ := (Matrix.toEuclideanLin (𝕜 := ℂ) (m := F) (n := κ)).trans
    LinearMap.toContinuousLinearMap (recoveryPinv D O F)
  change ‖L₁‖ = ‖L₂‖
  have hnorm (e) : ‖L₁ e‖ = ‖L₂ e‖ := norm_recoveryMatrix_toEuclideanLin D O F e
  exact le_antisymm
    (L₁.opNorm_le_bound (norm_nonneg L₂) fun e ↦ (hnorm e).trans_le (L₂.le_opNorm e))
    (L₂.opNorm_le_bound (norm_nonneg L₁) fun e ↦ (hnorm e).symm.trans_le (L₁.le_opNorm e))
/-- Under `IsQualifiedSampling D O F`, `‖recoveryPinv D O F‖ = (maxSigMinVal D O F)⁻¹`. -/
theorem norm_recoveryPinv_eq_inv_maxSigMinVal {D : Matrix κ ι ℂ} {O : unitaryGroup ι ℂ}
    {F : Finset ι} (hD : IsQualifiedSampling D O F) :
    ‖recoveryPinv D O F‖ = (maxSigMinVal D O F)⁻¹ := by
  rw [recoveryPinv_def, Matrix.l2_opNorm_pinv, maxSigMinVal_def,
    Matrix.minPosSingularValue_eq_minSingularValue_of_injective
      (toEuclideanLin_injective_of_mulVec hD.mulVec_injective)]
/-- Under `IsQualifiedSampling D O F`, `eOptimalOpNorm D O F = (maxSigMinVal D O F)⁻¹`. -/
theorem eOptimalOpNorm_eq_inv_maxSigMinVal {D : Matrix κ ι ℂ} {O : unitaryGroup ι ℂ}
    {F : Finset ι} (hD : IsQualifiedSampling D O F) :
    eOptimalOpNorm D O F = (maxSigMinVal D O F)⁻¹ := by
  rw [eOptimalOpNorm_eq_norm_recoveryPinv, norm_recoveryPinv_eq_inv_maxSigMinVal hD]
end MaxSigMinBasic
/-- Order-reversing equivalence between E-optimality and MaxSigMin across qualified operators. -/
theorem eOptimalOpNorm_le_iff_maxSigMinVal_le {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁]
    [Fintype κ₂] [DecidableEq κ₂] {D₁ : Matrix κ₁ ι ℂ} {D₂ : Matrix κ₂ ι ℂ}
    {O : unitaryGroup ι ℂ} {F : Finset ι} (hD₁ : IsQualifiedSampling D₁ O F)
    (hD₂ : IsQualifiedSampling D₂ O F) : eOptimalOpNorm D₁ O F ≤ eOptimalOpNorm D₂ O F ↔
      maxSigMinVal D₂ O F ≤ maxSigMinVal D₁ O F := by
  rw [eOptimalOpNorm_eq_inv_maxSigMinVal hD₁, eOptimalOpNorm_eq_inv_maxSigMinVal hD₂]
  rcases F.eq_empty_or_nonempty with rfl | hF
  · have : IsEmpty (∅ : Finset ι) := Finset.isEmpty_coe_sort.mpr rfl; simp [maxSigMinVal_def]
  · exact inv_le_inv₀ (maxSigMinVal_pos hD₁ hF) (maxSigMinVal_pos hD₂ hF)
end EOptimalAndMaxSigMin

section TOptimalAndMaxSig
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- T-optimal criterion: real trace of `spectralProj O F * vertexProj S * spectralProj O F`. -/
def tOptimalTrace (O : unitaryGroup ι ℂ) (S F : Finset ι) : ℝ :=
  RCLike.re (spectralProj O F * vertexProj S * spectralProj O F).trace
theorem tOptimalTrace_def (O : unitaryGroup ι ℂ) (S F : Finset ι) : tOptimalTrace O S F =
    RCLike.re (spectralProj O F * vertexProj S * spectralProj O F).trace := by rfl
/-- MaxSig criterion: sum of squared singular values of `D * iglctSubmatrix O F`. -/
def maxSigSumSq {κ : Type*} [Fintype κ] (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ)
    (F : Finset ι) : ℝ := ∑ i : Fin (Module.finrank ℂ (EuclideanSpace ℂ F)),
      ((D * iglctSubmatrix O F).toEuclideanLin.singularValues i) ^ 2
theorem maxSigSumSq_def {κ : Type*} [Fintype κ] (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ)
    (F : Finset ι) : maxSigSumSq D O F = ∑ i : Fin (Module.finrank ℂ (EuclideanSpace ℂ F)),
      ((D * iglctSubmatrix O F).toEuclideanLin.singularValues i) ^ 2 := by rfl
/-- `maxSigSumSq D O F` equals the real trace of `sampledGramMatrix D O F`. -/
theorem maxSigSumSq_eq_re_trace_sampledGramMatrix {κ : Type*} [Fintype κ] (D : Matrix κ ι ℂ)
    (O : unitaryGroup ι ℂ) (F : Finset ι) :
    maxSigSumSq D O F = RCLike.re (sampledGramMatrix D O F).trace := by
  classical
  rw [maxSigSumSq_def, ← LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues,
    unitarilyInvariant_frobenius_toEuclideanLin_sq, sampledGramMatrix_def,
    re_trace_conjTranspose_mul_self, Finset.sum_comm]
/-- Trace-to-singular-value identity between `tOptimalTrace` and `maxSigSumSq`. -/
theorem tOptimalTrace_eq_maxSigSumSq {κ : Type*} [Fintype κ] {s : κ → ι}
    (hs : Function.Injective s) (O : unitaryGroup ι ℂ) (F : Finset ι) :
    tOptimalTrace O (Finset.univ.image s) F = maxSigSumSq (samplingMatrix s) O F := by
  let S : Finset ι := Finset.univ.image s
  have htr : (spectralProj O F * vertexProj S * spectralProj O F).trace =
      (sampledGramMatrix (samplingMatrix s) O F).trace := by
    calc (spectralProj O F * vertexProj S * spectralProj O F).trace
        = ((iglctSubmatrix O F * glctSubmatrix O F) * vertexProj S).trace := by
          rw [Matrix.trace_mul_comm (spectralProj O F * vertexProj S) (spectralProj O F),
            ← Matrix.mul_assoc, spectralProj_mul_self, iglctSubmatrix_mul_glctSubmatrix]
      _ = (sampledGramMatrix (samplingMatrix s) O F).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm (iglctSubmatrix O F),
            sampledGramMatrix_samplingMatrix_eq hs]
  rw [tOptimalTrace_def, htr, maxSigSumSq_eq_re_trace_sampledGramMatrix]
/-- `tOptimalTrace O S F` equals `∑ i, ∑ j, ‖(spectralDiag F * O * vertexProj S) i j‖ ^ 2`. -/
theorem tOptimalTrace_eq_sum_norm_sq_spectralDiag_mul (O : unitaryGroup ι ℂ) (S F : Finset ι) :
    tOptimalTrace O S F =
      ∑ i : ι, ∑ j : ι, ‖(spectralDiag F * (O : Matrix ι ι ℂ) * vertexProj S) i j‖ ^ 2 := by
  set M : Matrix ι ι ℂ := spectralDiag F * (O : Matrix ι ι ℂ) * vertexProj S
  have hMH : Mᴴ = vertexProj S * (O : Matrix ι ι ℂ)ᴴ * spectralDiag F := by
    simp only [M, Matrix.conjTranspose_mul, (isHermitian_vertexProj S).eq,
      (isHermitian_spectralDiag F).eq, Matrix.mul_assoc]
  have hF_idem : spectralDiag F * spectralDiag F = spectralDiag F := by
    rw [spectralDiag_def, ← vertexProj_def, vertexProj_mul_self]
  have hMM : Mᴴ * M = vertexProj S * spectralProj O F * vertexProj S := by
    have h1 : Mᴴ * M = vertexProj S * ((O : Matrix ι ι ℂ)ᴴ * (spectralDiag F * spectralDiag F) *
        (O : Matrix ι ι ℂ)) * vertexProj S := by rw [hMH]; simp only [M, Matrix.mul_assoc]
    rw [h1, hF_idem, ← spectralProj_def]
  have htr : (spectralProj O F * vertexProj S * spectralProj O F).trace = (Mᴴ * M).trace := by
    calc (spectralProj O F * vertexProj S * spectralProj O F).trace
        = ((vertexProj S * vertexProj S) * spectralProj O F).trace := by
          rw [Matrix.trace_mul_comm (spectralProj O F * vertexProj S) (spectralProj O F),
            ← Matrix.mul_assoc, spectralProj_mul_self, Matrix.trace_mul_comm, vertexProj_mul_self]
      _ = (Mᴴ * M).trace := by
          rw [hMM, Matrix.trace_mul_comm (vertexProj S * spectralProj O F) (vertexProj S),
            ← Matrix.mul_assoc]
  rw [tOptimalTrace_def, htr, re_trace_conjTranspose_mul_self, Finset.sum_comm]
/-- Singular-value invariance between `spectralProj O F * vertexProj S` and `Σ_F * O * D_S`. -/
theorem singularValues_spectralProj_mul_vertexProj (O : unitaryGroup ι ℂ) (S F : Finset ι) :
    (spectralProj O F * vertexProj S).toEuclideanLin.singularValues =
      (spectralDiag F * (O : Matrix ι ι ℂ) * vertexProj S).toEuclideanLin.singularValues := by
  let U := UnitaryGroup.toLinearIsometryEquiv (star O)
  let M : Matrix ι ι ℂ := spectralDiag F * (O : Matrix ι ι ℂ) * vertexProj S
  have hcomp : (spectralProj O F * vertexProj S).toEuclideanLin =
      (U : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) ∘ₗ M.toEuclideanLin := by
    ext x i
    rw [show spectralProj O F * vertexProj S = (O : Matrix ι ι ℂ)ᴴ * M by
      simp only [spectralProj_def, M, Matrix.mul_assoc], toEuclideanLin_mul_apply]
    change (((O : Matrix ι ι ℂ)ᴴ).toEuclideanLin (M.toEuclideanLin x)).ofLp i =
      (U (M.toEuclideanLin x)).ofLp i
    rw [UnitaryGroup.toLinearIsometryEquiv_apply]; rfl
  rw [hcomp, LinearMap.singularValues_linearIsometryEquiv_comp]
end TOptimalAndMaxSig

section MaxVertexAndMaxSpec

section EnergyDefs
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- MaxVertex objective (Strategy 2, Eq. (27)): sampled signal energy `‖D x‖ ^ 2`. -/
def maxVertexEnergy (D : Matrix κ ι ℂ) (x : EuclideanSpace ℂ ι) : ℝ :=
  ‖sampledSignal D x‖ ^ 2

theorem maxVertexEnergy_def (D : Matrix κ ι ℂ) (x : EuclideanSpace ℂ ι) :
    maxVertexEnergy D x = ‖sampledSignal D x‖ ^ 2 := by rfl

/-- MaxSpec objective (Strategy 3, Eq. (28) RHS): GLCT energy `‖O^M (D x)‖ ^ 2` for a square
vertex-sampling operator `D : Matrix ι ι ℂ`. -/
def maxSpecEnergy (O : unitaryGroup ι ℂ) (D : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) : ℝ :=
  ‖glctTransform O (sampledSignal D x)‖ ^ 2

theorem maxSpecEnergy_def (O : unitaryGroup ι ℂ) (D : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    maxSpecEnergy O D x = ‖glctTransform O (sampledSignal D x)‖ ^ 2 := by rfl

/-- Spectral energy `∑ i ∈ F₀, ‖(O^M x) i‖ ^ 2` on a spectral index subset `F₀ : Finset ι`
(cf. Eq. (28) LHS `∑_{i=1}^{|S|} |(O^M x)_i|^2`). -/
def maxSpecPrefixEnergy (O : unitaryGroup ι ℂ) (F₀ : Finset ι) (x : EuclideanSpace ℂ ι) : ℝ :=
  ∑ i ∈ F₀, ‖glctTransform O x i‖ ^ 2

theorem maxSpecPrefixEnergy_def (O : unitaryGroup ι ℂ) (F₀ : Finset ι)
    (x : EuclideanSpace ℂ ι) :
    maxSpecPrefixEnergy O F₀ x = ∑ i ∈ F₀, ‖glctTransform O x i‖ ^ 2 := by rfl

end EnergyDefs

section MaxVertexAndMaxSpecProperties
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinate sum formula `maxVertexEnergy (samplingMatrix s) x = ∑ k, ‖x (s k)‖ ^ 2`. -/
theorem maxVertexEnergy_samplingMatrix_eq_sum {κ : Type*} [Fintype κ] (s : κ → ι)
    (x : EuclideanSpace ℂ ι) :
    maxVertexEnergy (samplingMatrix s) x = ∑ k : κ, ‖x (s k)‖ ^ 2 := by
  rw [maxVertexEnergy_def, sampledSignal_def, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change ‖((samplingMatrix s).toEuclideanLin x).ofLp k‖ ^ 2 = ‖x.ofLp (s k)‖ ^ 2
  rw [toEuclideanLin_apply_coord, samplingMatrix_mulVec]

/-- Subset sum formula for injective sampling sequences `s : κ → ι`. -/
theorem maxVertexEnergy_samplingMatrix_eq_sum_image {κ : Type*} [Fintype κ] {s : κ → ι}
    (hs : Function.Injective s) (x : EuclideanSpace ℂ ι) :
    maxVertexEnergy (samplingMatrix s) x = ∑ i ∈ Finset.univ.image s, ‖x i‖ ^ 2 := by
  rw [maxVertexEnergy_samplingMatrix_eq_sum,
    Finset.sum_image (fun a _ b _ h ↦ hs h)]

/-- Subset sum formula `maxVertexEnergy (vertexProj S) x = ∑ i ∈ S, ‖x i‖ ^ 2`. -/
theorem maxVertexEnergy_vertexProj_eq_sum (S : Finset ι) (x : EuclideanSpace ℂ ι) :
    maxVertexEnergy (vertexProj S) x = ∑ i ∈ S, ‖x i‖ ^ 2 := by
  rw [maxVertexEnergy_def, sampledSignal_def, EuclideanSpace.norm_sq_eq]
  have hcoord (i : ι) : ‖((vertexProj S).toEuclideanLin x).ofLp i‖ ^ 2 =
      if i ∈ S then ‖x i‖ ^ 2 else 0 := by
    rw [toEuclideanLin_apply_coord, vertexProj_def, Matrix.mulVec_diagonal]
    by_cases hi : i ∈ S <;> simp [hi]
  simp_rw [hcoord, Finset.sum_ite_mem, Finset.univ_inter]

/-- `maxVertexEnergy (vertexProj S) x` equals `vertexSpread S x ^ 2`. -/
theorem maxVertexEnergy_vertexProj_eq_vertexSpread_sq (S : Finset ι) (x : EuclideanSpace ℂ ι) :
    maxVertexEnergy (vertexProj S) x = vertexSpread S x ^ 2 := by
  rw [maxVertexEnergy_def, sampledSignal_def, vertexSpread_def]

/-- Equivalence of `maxVertexEnergy` for `samplingMatrix s` (injective `s`) and `vertexProj`. -/
theorem maxVertexEnergy_samplingMatrix_eq_vertexProj {κ : Type*} [Fintype κ] {s : κ → ι}
    (hs : Function.Injective s) (x : EuclideanSpace ℂ ι) :
    maxVertexEnergy (samplingMatrix s) x =
      maxVertexEnergy (vertexProj (Finset.univ.image s)) x := by
  rw [maxVertexEnergy_samplingMatrix_eq_sum_image hs, maxVertexEnergy_vertexProj_eq_sum]

/-- Localization equivalence for Strategy 2 (Eq. (27) ↔ Eq. (12)): `maxVertexEnergy` attains
`‖x‖ ^ 2` if and only if `x` is perfectly localized on `S`. -/
theorem maxVertexEnergy_vertexProj_eq_norm_sq_iff (S : Finset ι) (x : EuclideanSpace ℂ ι) :
    maxVertexEnergy (vertexProj S) x = ‖x‖ ^ 2 ↔ IsVertexLocalized S x := by
  rw [maxVertexEnergy_def, sampledSignal_def, isVertexLocalized_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hpyth := norm_sq_vertexProj_add_compl S x
  have hc0 : ‖(vertexProj Sᶜ).toEuclideanLin x‖ ^ 2 = 0 := by linarith
  have hc : (vertexProj Sᶜ).toEuclideanLin x = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hc0)
  have hsum : (vertexProj S).toEuclideanLin x + (vertexProj Sᶜ).toEuclideanLin x = x := by
    rw [← LinearMap.add_apply, ← map_add, vertexProj_add_compl]
    simp [Matrix.toEuclideanLin]
  simpa [hc] using hsum

/-- Localization equivalence for `samplingMatrix s` when `s` is injective. -/
theorem maxVertexEnergy_samplingMatrix_eq_norm_sq_iff {κ : Type*} [Fintype κ] {s : κ → ι}
    (hs : Function.Injective s) (x : EuclideanSpace ℂ ι) :
    maxVertexEnergy (samplingMatrix s) x = ‖x‖ ^ 2 ↔
      IsVertexLocalized (Finset.univ.image s) x := by
  rw [maxVertexEnergy_samplingMatrix_eq_vertexProj hs, maxVertexEnergy_vertexProj_eq_norm_sq_iff]

/-- Unitary invariance of `maxSpecEnergy` (Eq. (28) RHS): by Plancherel's identity for `O^M`,
`maxSpecEnergy O D x = maxVertexEnergy D x` for every `D : Matrix ι ι ℂ` and `x`. -/
theorem maxSpecEnergy_eq_maxVertexEnergy (O : unitaryGroup ι ℂ) (D : Matrix ι ι ℂ)
    (x : EuclideanSpace ℂ ι) :
    maxSpecEnergy O D x = maxVertexEnergy D x := by
  rw [maxSpecEnergy_def, norm_glctTransform, maxVertexEnergy_def]

/-- Matrix-product expression `maxSpecEnergy O D x = ‖((O : Matrix ι ι ℂ) * D) x‖ ^ 2`. -/
theorem maxSpecEnergy_eq_norm_sq_mul (O : unitaryGroup ι ℂ) (D : Matrix ι ι ℂ)
    (x : EuclideanSpace ℂ ι) :
    maxSpecEnergy O D x = ‖((O : Matrix ι ι ℂ) * D).toEuclideanLin x‖ ^ 2 := by
  rw [maxSpecEnergy_def, glctTransform_def, sampledSignal_def, toEuclideanLin_mul_apply]

/-- `maxSpecEnergy O (vertexProj S) x` equals `vertexSpread S x ^ 2`. -/
theorem maxSpecEnergy_vertexProj_eq_vertexSpread_sq (O : unitaryGroup ι ℂ) (S : Finset ι)
    (x : EuclideanSpace ℂ ι) :
    maxSpecEnergy O (vertexProj S) x = vertexSpread S x ^ 2 := by
  rw [maxSpecEnergy_eq_maxVertexEnergy, maxVertexEnergy_vertexProj_eq_vertexSpread_sq]

/-- `maxSpecPrefixEnergy O F₀ x` equals the squared spectral projection norm
`‖(spectralProj O F₀).toEuclideanLin x‖ ^ 2` (and `spectralSpread O F₀ x ^ 2`). -/
theorem maxSpecPrefixEnergy_eq_norm_sq_spectralProj (O : unitaryGroup ι ℂ) (F₀ : Finset ι)
    (x : EuclideanSpace ℂ ι) :
    maxSpecPrefixEnergy O F₀ x = ‖(spectralProj O F₀).toEuclideanLin x‖ ^ 2 := by
  rw [← iglctTransform_spectralDiag_glctTransform_eq_spectralProj]
  have hnorm : ‖iglctTransform O ((spectralDiag F₀).toEuclideanLin (glctTransform O x))‖ =
      ‖(spectralDiag F₀).toEuclideanLin (glctTransform O x)‖ := by
    have heq : iglctTransform O ((spectralDiag F₀).toEuclideanLin (glctTransform O x)) =
        glctTransform (star O) ((spectralDiag F₀).toEuclideanLin (glctTransform O x)) := by
      simp only [iglctTransform_def, glctTransform_def]; rfl
    rw [heq, norm_glctTransform]
  have hSD : spectralDiag F₀ = vertexProj F₀ := by rw [spectralDiag_def, vertexProj_def]
  rw [hnorm, hSD, ← sampledSignal_def, ← maxVertexEnergy_def,
    maxVertexEnergy_vertexProj_eq_sum, maxSpecPrefixEnergy_def]

/-- Localization equivalence for spectral energy on `F₀` (Eq. (13)):
`maxSpecPrefixEnergy O F₀ x = ‖x‖ ^ 2` if and only if `x` is spectrally localized on `F₀`. -/
theorem maxSpecPrefixEnergy_eq_norm_sq_iff (O : unitaryGroup ι ℂ) (F₀ : Finset ι)
    (x : EuclideanSpace ℂ ι) :
    maxSpecPrefixEnergy O F₀ x = ‖x‖ ^ 2 ↔ IsSpectrallyLocalized O F₀ x := by
  rw [maxSpecPrefixEnergy_eq_norm_sq_spectralProj, isSpectrallyLocalized_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hpyth := norm_sq_spectralProj_add_compl O F₀ x
  have hc0 : ‖(spectralProj O F₀ᶜ).toEuclideanLin x‖ ^ 2 = 0 := by linarith
  have hc : (spectralProj O F₀ᶜ).toEuclideanLin x = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hc0)
  have hsum : (spectralProj O F₀).toEuclideanLin x + (spectralProj O F₀ᶜ).toEuclideanLin x = x := by
    rw [← LinearMap.add_apply, ← map_add, spectralProj_add_compl]
    simp [Matrix.toEuclideanLin]
  simpa [hc] using hsum

/-- Remark 5 bandlimited reduction for MaxVertex: for `x = B^M y`,
`maxVertexEnergy D (B^M y) = ‖(D * B^M) y‖ ^ 2`. -/
theorem maxVertexEnergy_spectralProj_eq {κ : Type*} [Fintype κ] (D : Matrix κ ι ℂ)
    (O : unitaryGroup ι ℂ) (F : Finset ι) (y : EuclideanSpace ℂ ι) :
    maxVertexEnergy D ((spectralProj O F).toEuclideanLin y) =
      ‖(D * spectralProj O F).toEuclideanLin y‖ ^ 2 := by
  rw [maxVertexEnergy_def, sampledSignal_def, toEuclideanLin_mul_apply]

/-- Remark 5 bandlimited reduction for MaxSpec: for `x = B^M y`,
`maxSpecEnergy O D (B^M y) = ‖(O^M * D * B^M) y‖ ^ 2`. -/
theorem maxSpecEnergy_spectralProj_eq (O : unitaryGroup ι ℂ) (D : Matrix ι ι ℂ)
    (F : Finset ι) (y : EuclideanSpace ℂ ι) :
    maxSpecEnergy O D ((spectralProj O F).toEuclideanLin y) =
      ‖((O : Matrix ι ι ℂ) * D * spectralProj O F).toEuclideanLin y‖ ^ 2 := by
  rw [maxSpecEnergy_eq_norm_sq_mul, ← toEuclideanLin_mul_apply]

/-- Quadratic-form identity for Remark 5:
`maxVertexEnergy (vertexProj S) (B^M y) = re ⟪(localizationOp O S F) y, y⟫_ℂ`. -/
theorem maxVertexEnergy_vertexProj_spectralProj_eq_re_inner_localizationOp
    (O : unitaryGroup ι ℂ) (S F : Finset ι) (y : EuclideanSpace ℂ ι) :
    maxVertexEnergy (vertexProj S) ((spectralProj O F).toEuclideanLin y) =
      RCLike.re ⟪(localizationOp O S F).toEuclideanLin y, y⟫_ℂ := by
  rw [maxVertexEnergy_spectralProj_eq]
  let A : Matrix ι ι ℂ := vertexProj S * spectralProj O F
  have hnorm_sq :
      ‖A.toEuclideanLin y‖ ^ 2 = RCLike.re ⟪A.toEuclideanLin y, A.toEuclideanLin y⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  have hinner : ⟪A.toEuclideanLin y, A.toEuclideanLin y⟫_ℂ =
      ⟪(Aᴴ * A).toEuclideanLin y, y⟫_ℂ := by
    calc ⟪A.toEuclideanLin y, A.toEuclideanLin y⟫_ℂ
        = ⟪y, (Matrix.toEuclideanCLM (𝕜 := ℂ) A).adjoint (A.toEuclideanLin y)⟫_ℂ := by
          simpa [Matrix.toEuclideanCLM_apply] using
            (ContinuousLinearMap.adjoint_inner_right
              (Matrix.toEuclideanCLM (𝕜 := ℂ) A) y (A.toEuclideanLin y)).symm
      _ = ⟪y, (Aᴴ * A).toEuclideanLin y⟫_ℂ := by
          rw [Matrix.adjoint_toEuclideanCLM, Matrix.toEuclideanCLM_apply,
            ← toEuclideanLin_mul_apply]
      _ = ⟪(Aᴴ * A).toEuclideanLin y, y⟫_ℂ := by
          have hH : (Aᴴ * A).IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
          exact (isSymmetric_toEuclideanLin_iff.mpr hH y y).symm
  change ‖A.toEuclideanLin y‖ ^ 2 = RCLike.re ⟪(localizationOp O S F).toEuclideanLin y, y⟫_ℂ
  rw [hnorm_sq, hinner, localizationOp_eq_conjTranspose_mul_self]

/-- Sharp upper bound in Remark 5: for any unit vector `y`,
`maxVertexEnergy (vertexProj S) (B^M y) ≤ localizationMaxEig O S F`. -/
theorem maxVertexEnergy_vertexProj_spectralProj_le_localizationMaxEig [Nonempty ι]
    (O : unitaryGroup ι ℂ) (S F : Finset ι) {y : EuclideanSpace ℂ ι} (hy : ‖y‖ = 1) :
    maxVertexEnergy (vertexProj S) ((spectralProj O F).toEuclideanLin y) ≤
      localizationMaxEig O S F := by
  open scoped Matrix.Norms.L2Operator in
  rw [maxVertexEnergy_spectralProj_eq, (localizationMaxEig_eq_sq_opNorm_mul O S F).1]
  have hle : ‖(vertexProj S * spectralProj O F).toEuclideanLin y‖ ≤
      ‖vertexProj S * spectralProj O F‖ * ‖y‖ :=
    ContinuousLinearMap.le_opNorm ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := ι) (n := ι)).trans
      LinearMap.toContinuousLinearMap (vertexProj S * spectralProj O F)) y
  rw [hy, mul_one] at hle
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Sharp upper bound for MaxSpec in Remark 5: for any unit vector `y`,
`maxSpecEnergy O (vertexProj S) (B^M y) ≤ localizationMaxEig O S F`. -/
theorem maxSpecEnergy_vertexProj_spectralProj_le_localizationMaxEig [Nonempty ι]
    (O : unitaryGroup ι ℂ) (S F : Finset ι) {y : EuclideanSpace ℂ ι} (hy : ‖y‖ = 1) :
    maxSpecEnergy O (vertexProj S) ((spectralProj O F).toEuclideanLin y) ≤
      localizationMaxEig O S F := by
  rw [maxSpecEnergy_eq_maxVertexEnergy]
  exact maxVertexEnergy_vertexProj_spectralProj_le_localizationMaxEig O S F hy

section Remark5OperatorNorm
open scoped Matrix.Norms.L2Operator

/-- Operator-norm invariance in Remark 5: `‖O^M * D_S * B^M‖ = ‖D_S * B^M‖`. -/
theorem l2_opNorm_glct_mul_vertexProj_mul_spectralProj (O : unitaryGroup ι ℂ) (S F : Finset ι) :
    ‖(O : Matrix ι ι ℂ) * vertexProj S * spectralProj O F‖ =
      ‖vertexProj S * spectralProj O F‖ := by
  let L₁ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    LinearMap.toContinuousLinearMap
      ((O : Matrix ι ι ℂ) * vertexProj S * spectralProj O F).toEuclideanLin
  let L₂ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    LinearMap.toContinuousLinearMap (vertexProj S * spectralProj O F).toEuclideanLin
  change ‖L₁‖ = ‖L₂‖
  have hnorm (x : EuclideanSpace ℂ ι) : ‖L₁ x‖ = ‖L₂ x‖ := by
    have hL₁ :
        L₁ x = ((O : Matrix ι ι ℂ) * (vertexProj S * spectralProj O F)).toEuclideanLin x := by
      rw [← Matrix.mul_assoc]; rfl
    rw [hL₁, toEuclideanLin_mul_apply]
    change ‖(O : Matrix ι ι ℂ).toEuclideanLin (L₂ x)‖ = ‖L₂ x‖
    rw [← glctTransform_def, norm_glctTransform]
  exact le_antisymm
    (L₁.opNorm_le_bound (norm_nonneg L₂) fun x ↦ (hnorm x).trans_le (L₂.le_opNorm x))
    (L₂.opNorm_le_bound (norm_nonneg L₁) fun x ↦ (hnorm x).symm.trans_le (L₁.le_opNorm x))

end Remark5OperatorNorm

/-- Singular-value invariance in Remark 5: `O^M * D_S * B^M` and `D_S * B^M` have identical
singular values. -/
theorem singularValues_glct_mul_vertexProj_mul_spectralProj (O : unitaryGroup ι ℂ)
    (S F : Finset ι) :
    ((O : Matrix ι ι ℂ) * vertexProj S * spectralProj O F).toEuclideanLin.singularValues =
      (vertexProj S * spectralProj O F).toEuclideanLin.singularValues := by
  let U := UnitaryGroup.toLinearIsometryEquiv O
  let M : Matrix ι ι ℂ := vertexProj S * spectralProj O F
  have hcomp : ((O : Matrix ι ι ℂ) * vertexProj S * spectralProj O F).toEuclideanLin =
      (U : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) ∘ₗ M.toEuclideanLin := by
    ext x i
    rw [Matrix.mul_assoc, toEuclideanLin_mul_apply]
    change (((O : Matrix ι ι ℂ)).toEuclideanLin (M.toEuclideanLin x)).ofLp i =
      (U (M.toEuclideanLin x)).ofLp i
    rw [UnitaryGroup.toLinearIsometryEquiv_apply]; rfl
  rw [hcomp, LinearMap.singularValues_linearIsometryEquiv_comp]

/-- `tOptimalTrace O S F` equals the real trace of `localizationOp O S F`. -/
theorem tOptimalTrace_eq_re_trace_localizationOp (O : unitaryGroup ι ℂ) (S F : Finset ι) :
    tOptimalTrace O S F = RCLike.re (localizationOp O S F).trace := by
  rw [tOptimalTrace_def, localizationOp_def]

/-- Summing MaxVertex energies `maxVertexEnergy (vertexProj S) (B^M e_j)` over the standard
orthonormal basis yields `tOptimalTrace O S F` (connecting Remark 5 to T-optimality / MaxSig). -/
theorem sum_maxVertexEnergy_vertexProj_basis_eq_tOptimalTrace (O : unitaryGroup ι ℂ)
    (S F : Finset ι) :
    ∑ j : ι, maxVertexEnergy (vertexProj S)
        ((spectralProj O F).toEuclideanLin (EuclideanSpace.single j 1)) =
      tOptimalTrace O S F := by
  let A : Matrix ι ι ℂ := vertexProj S * spectralProj O F
  have hterm (j : ι) :
      maxVertexEnergy (vertexProj S)
          ((spectralProj O F).toEuclideanLin (EuclideanSpace.single j 1)) =
        ∑ i : ι, ‖A i j‖ ^ 2 := by
    rw [maxVertexEnergy_spectralProj_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖(A.toEuclideanLin (EuclideanSpace.single j 1)).ofLp i‖ ^ 2 = ‖A i j‖ ^ 2
    rw [toEuclideanLin_apply_coord, Matrix.mulVec, dotProduct]
    have hcoord : (∑ k : ι, A i k * (EuclideanSpace.single j (1 : ℂ)).ofLp k) = A i j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [EuclideanSpace.single, hk]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hcoord]
  simp_rw [hterm]
  rw [← re_trace_conjTranspose_mul_self A, localizationOp_eq_conjTranspose_mul_self,
    tOptimalTrace_eq_re_trace_localizationOp]

/-- Summing MaxSpec energies `maxSpecEnergy O (vertexProj S) (B^M e_j)` over the standard
orthonormal basis yields `tOptimalTrace O S F`. -/
theorem sum_maxSpecEnergy_vertexProj_basis_eq_tOptimalTrace (O : unitaryGroup ι ℂ)
    (S F : Finset ι) :
    ∑ j : ι, maxSpecEnergy O (vertexProj S)
        ((spectralProj O F).toEuclideanLin (EuclideanSpace.single j 1)) =
      tOptimalTrace O S F := by
  simp_rw [maxSpecEnergy_eq_maxVertexEnergy]
  exact sum_maxVertexEnergy_vertexProj_basis_eq_tOptimalTrace O S F

/-- Summing MaxVertex energies `maxVertexEnergy (samplingMatrix s) (B^M e_j)` for injective `s`
over the standard orthonormal basis yields `tOptimalTrace O (Finset.univ.image s) F`
(= `maxSigSumSq (samplingMatrix s) O F`). -/
theorem sum_maxVertexEnergy_samplingMatrix_basis_eq_tOptimalTrace {κ : Type*} [Fintype κ]
    {s : κ → ι} (hs : Function.Injective s) (O : unitaryGroup ι ℂ) (F : Finset ι) :
    ∑ j : ι, maxVertexEnergy (samplingMatrix s)
        ((spectralProj O F).toEuclideanLin (EuclideanSpace.single j 1)) =
      tOptimalTrace O (Finset.univ.image s) F := by
  simp_rw [maxVertexEnergy_samplingMatrix_eq_vertexProj hs]
  exact sum_maxVertexEnergy_vertexProj_basis_eq_tOptimalTrace O (Finset.univ.image s) F

section Remark5Frobenius
open scoped Matrix.Norms.Frobenius

/-- Under `Matrix.Norms.Frobenius`, `‖D_S * B^M_F‖ ^ 2 = tOptimalTrace O S F` (Remark 5). -/
theorem frobenius_norm_sq_vertexProj_mul_spectralProj (O : unitaryGroup ι ℂ) (S F : Finset ι) :
    ‖vertexProj S * spectralProj O F‖ ^ 2 = tOptimalTrace O S F := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp_rw [Complex.normSq_eq_norm_sq]
  rw [Finset.sum_comm, ← re_trace_conjTranspose_mul_self (vertexProj S * spectralProj O F),
    localizationOp_eq_conjTranspose_mul_self, tOptimalTrace_eq_re_trace_localizationOp]

/-- Under `Matrix.Norms.Frobenius`, `‖O^M * D_S * B^M_F‖ ^ 2 = tOptimalTrace O S F` (Remark 5). -/
theorem frobenius_norm_sq_glct_mul_vertexProj_mul_spectralProj (O : unitaryGroup ι ℂ)
    (S F : Finset ι) :
    ‖(O : Matrix ι ι ℂ) * vertexProj S * spectralProj O F‖ ^ 2 = tOptimalTrace O S F := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp_rw [Complex.normSq_eq_norm_sq]
  rw [Finset.sum_comm,
    ← re_trace_conjTranspose_mul_self ((O : Matrix ι ι ℂ) * vertexProj S * spectralProj O F)]
  have hO : (O : Matrix ι ι ℂ)ᴴ * (O : Matrix ι ι ℂ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp O.2
  have hgram :
      ((O : Matrix ι ι ℂ) * vertexProj S * spectralProj O F)ᴴ *
          ((O : Matrix ι ι ℂ) * vertexProj S * spectralProj O F) =
        localizationOp O S F := by
    rw [Matrix.mul_assoc ((O : Matrix ι ι ℂ)) (vertexProj S) (spectralProj O F),
      Matrix.conjTranspose_mul,
      Matrix.mul_assoc (vertexProj S * spectralProj O F)ᴴ (O : Matrix ι ι ℂ)ᴴ,
      ← Matrix.mul_assoc (O : Matrix ι ι ℂ)ᴴ (O : Matrix ι ι ℂ),
      hO, Matrix.one_mul, localizationOp_eq_conjTranspose_mul_self]
  rw [hgram, tOptimalTrace_eq_re_trace_localizationOp]

end Remark5Frobenius

end MaxVertexAndMaxSpecProperties

end MaxVertexAndMaxSpec

/-! ### 4. Greedy Subset Selection and Subset Monotonicity -/

section SubsetSamplingBasic
variable {ι : Type*} [DecidableEq ι]
/-- Canonical `|S| × |ι|` vertex-subset sampling matrix associated to `S : Finset ι`. -/
def subsetSamplingMatrix (S : Finset ι) : Matrix S ι ℂ := samplingMatrix Subtype.val
theorem subsetSamplingMatrix_def (S : Finset ι) :
    subsetSamplingMatrix S = samplingMatrix Subtype.val := by rfl
end SubsetSamplingBasic

section GreedySelection
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Row-restricted `|S| × |F|` submatrix `subsetSamplingMatrix S * iglctSubmatrix O F`. -/
def iglctRowSubmatrix (O : unitaryGroup ι ℂ) (S F : Finset ι) : Matrix S F ℂ :=
  subsetSamplingMatrix S * iglctSubmatrix O F
theorem iglctRowSubmatrix_def (O : unitaryGroup ι ℂ) (S F : Finset ι) :
    iglctRowSubmatrix O S F = subsetSamplingMatrix S * iglctSubmatrix O F := by rfl
@[simp] theorem iglctRowSubmatrix_apply (O : unitaryGroup ι ℂ) (S F : Finset ι) (i : S) (j : F) :
    iglctRowSubmatrix O S F i j = iglctSubmatrix O F i.1 j := by
  simp [iglctRowSubmatrix_def, subsetSamplingMatrix_def, Matrix.mul_apply, samplingMatrix_apply]
/-- Gram identity relating `iglctRowSubmatrix O S F` and `sampledGramMatrix`. -/
theorem iglctRowSubmatrix_conjTranspose_mul_self (O : unitaryGroup ι ℂ) (S F : Finset ι) :
    (iglctRowSubmatrix O S F)ᴴ * iglctRowSubmatrix O S F =
      sampledGramMatrix (subsetSamplingMatrix S) O F := by rfl
/-- Set-level MaxSig objective `S ↦ maxSigSumSq (subsetSamplingMatrix S) O F`. -/
def maxSigSetObj (O : unitaryGroup ι ℂ) (F S : Finset ι) : ℝ :=
  maxSigSumSq (subsetSamplingMatrix S) O F
theorem maxSigSetObj_def (O : unitaryGroup ι ℂ) (F S : Finset ι) :
    maxSigSetObj O F S = maxSigSumSq (subsetSamplingMatrix S) O F := by rfl
/-- `maxSigSetObj O F S` agrees with `tOptimalTrace O S F`. -/
theorem maxSigSetObj_eq_tOptimalTrace (O : unitaryGroup ι ℂ) (F S : Finset ι) :
    maxSigSetObj O F S = tOptimalTrace O S F := by
  have himg : Finset.univ.image (Subtype.val : S → ι) = S := by ext x; simp
  rw [maxSigSetObj_def, subsetSamplingMatrix_def,
    ← tOptimalTrace_eq_maxSigSumSq Subtype.val_injective O F, himg]
/-- Set-level MaxSigMin objective `S ↦ maxSigMinVal (subsetSamplingMatrix S) O F`. -/
def maxSigMinSetObj (O : unitaryGroup ι ℂ) (F S : Finset ι) : ℝ :=
  maxSigMinVal (subsetSamplingMatrix S) O F
theorem maxSigMinSetObj_def (O : unitaryGroup ι ℂ) (F S : Finset ι) :
    maxSigMinSetObj O F S = maxSigMinVal (subsetSamplingMatrix S) O F := by rfl
/-- Set-level MaxVol objective `S ↦ maxVolProdEig (subsetSamplingMatrix S) O F`. -/
def maxVolSetObj (O : unitaryGroup ι ℂ) (F S : Finset ι) : ℝ :=
  maxVolProdEig (subsetSamplingMatrix S) O F
theorem maxVolSetObj_def (O : unitaryGroup ι ℂ) (F S : Finset ι) :
    maxVolSetObj O F S = maxVolProdEig (subsetSamplingMatrix S) O F := by rfl
/-- Single greedy step augmenting `S` by `j ∈ Finset.univ \ S` maximizing `obj (insert j S)`. -/
def greedySamplingStep (obj : Finset ι → ℝ) (S : Finset ι) : Finset ι :=
  if h : (Finset.univ \ S).Nonempty then
    insert (Classical.choose
      (Finset.exists_max_image (Finset.univ \ S) (fun j ↦ obj (insert j S)) h)) S
  else S
theorem greedySamplingStep_def (obj : Finset ι → ℝ) (S : Finset ι) :
    greedySamplingStep obj S = if h : (Finset.univ \ S).Nonempty then
      insert (Classical.choose
        (Finset.exists_max_image (Finset.univ \ S) (fun j ↦ obj (insert j S)) h)) S
    else S := by rfl
/-- Iterated greedy subset selection starting from `∅` for `M` steps. -/
def greedySamplingSet (obj : Finset ι → ℝ) : ℕ → Finset ι
  | 0 => ∅
  | k + 1 => greedySamplingStep obj (greedySamplingSet obj k)
@[simp] theorem greedySamplingSet_zero (obj : Finset ι → ℝ) :
    greedySamplingSet obj 0 = ∅ := by rfl
@[simp] theorem greedySamplingSet_succ (obj : Finset ι → ℝ) (k : ℕ) :
    greedySamplingSet obj (k + 1) = greedySamplingStep obj (greedySamplingSet obj k) := by rfl
@[simp] theorem greedySamplingStep_univ (obj : Finset ι → ℝ) :
    greedySamplingStep obj Finset.univ = Finset.univ := by simp [greedySamplingStep_def]
/-- Every greedy augmentation step preserves all previously selected vertices. -/
theorem subset_greedySamplingStep (obj : Finset ι → ℝ) (S : Finset ι) :
    S ⊆ greedySamplingStep obj S := by
  rw [greedySamplingStep_def]; split_ifs
  exacts [Finset.subset_insert _ _, Finset.Subset.refl S]
/-- For `j ∈ Finset.univ \ S`, `obj (insert j S) ≤ obj (greedySamplingStep obj S)`. -/
theorem greedySamplingStep_max (obj : Finset ι → ℝ) {S : Finset ι} {j : ι}
    (hj : j ∈ Finset.univ \ S) : obj (insert j S) ≤ obj (greedySamplingStep obj S) := by
  have hne : (Finset.univ \ S).Nonempty := ⟨j, hj⟩
  rw [greedySamplingStep_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact (Classical.choose_spec
    (Finset.exists_max_image (Finset.univ \ S) (fun k ↦ obj (insert k S)) hne)).2 j hj
/-- For every sample budget `M ≤ Fintype.card ι`, `(greedySamplingSet obj M).card = M`. -/
theorem card_greedySamplingSet (obj : Finset ι → ℝ) {M : ℕ} (hM : M ≤ Fintype.card ι) :
    (greedySamplingSet obj M).card = M := by
  induction M with
  | zero => simp
  | succ k ih =>
    have hcard : (greedySamplingSet obj k).card = k := ih (Nat.le_of_succ_le hM)
    have hne : (Finset.univ \ greedySamplingSet obj k).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
      intro hsub; have hle := Finset.card_le_card hsub; rw [Finset.card_univ, hcard] at hle; omega
    rw [greedySamplingSet_succ, greedySamplingStep_def, dite_eq_left_of_eq_true (eq_true hne)]
    have hmem := (Classical.choose_spec (Finset.exists_max_image (Finset.univ \
      greedySamplingSet obj k) (fun j ↦ obj (insert j (greedySamplingSet obj k))) hne)).1
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hmem).2, hcard]
private lemma norm_sq_subsetSamplingMatrix_toEuclideanLin (U : Finset ι)
    (y : EuclideanSpace ℂ ι) :
    ‖(subsetSamplingMatrix U).toEuclideanLin y‖ ^ 2 = ∑ v ∈ U, ‖y v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_coe_sort U (fun v ↦ ‖y v‖ ^ 2)]
  exact Finset.sum_congr rfl fun u _ ↦ by
    rw [subsetSamplingMatrix_def, toEuclideanLin_apply_coord, samplingMatrix_mulVec]
private lemma singularValues_iglctRowSubmatrix_mono (O : unitaryGroup ι ℂ) (F : Finset ι)
    {S T : Finset ι} (hST : S ⊆ T) (i : ℕ) :
    (iglctRowSubmatrix O S F).toEuclideanLin.singularValues i ≤
      (iglctRowSubmatrix O T F).toEuclideanLin.singularValues i := by
  have hnorm (c : EuclideanSpace ℂ F) : ‖(iglctRowSubmatrix O S F).toEuclideanLin c‖ ≤
      1 * ‖(iglctRowSubmatrix O T F).toEuclideanLin c‖ := by
    rw [one_mul, iglctRowSubmatrix_def, iglctRowSubmatrix_def, toEuclideanLin_mul_apply,
      toEuclideanLin_mul_apply]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_subsetSamplingMatrix_toEuclideanLin, norm_sq_subsetSamplingMatrix_toEuclideanLin]
    exact Finset.sum_le_sum_of_subset_of_nonneg hST fun _ _ _ ↦ sq_nonneg _
  simpa only [one_mul] using LinearMap.singularValues_le_mul_of_norm_apply_le hnorm i
/-- Subset monotonicity: `S ⊆ T → maxSigSetObj O F S ≤ maxSigSetObj O F T`. -/
theorem maxSigSetObj_mono (O : unitaryGroup ι ℂ) (F : Finset ι) {S T : Finset ι}
    (hST : S ⊆ T) : maxSigSetObj O F S ≤ maxSigSetObj O F T := by
  rw [maxSigSetObj_def, maxSigSetObj_def, maxSigSumSq_def, maxSigSumSq_def,
    ← iglctRowSubmatrix_def, ← iglctRowSubmatrix_def]
  exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀
    ((iglctRowSubmatrix O S F).toEuclideanLin.singularValues_nonneg i)
    (singularValues_iglctRowSubmatrix_mono O F hST i) 2
/-- Subset monotonicity: `S ⊆ T → maxSigMinSetObj O F S ≤ maxSigMinSetObj O F T`. -/
theorem maxSigMinSetObj_mono (O : unitaryGroup ι ℂ) (F : Finset ι) {S T : Finset ι}
    (hST : S ⊆ T) : maxSigMinSetObj O F S ≤ maxSigMinSetObj O F T := by
  rw [maxSigMinSetObj_def, maxSigMinSetObj_def, maxSigMinVal_def, maxSigMinVal_def,
    ← iglctRowSubmatrix_def, ← iglctRowSubmatrix_def, Matrix.minSingularValue_def,
    Matrix.minSingularValue_def]
  exact singularValues_iglctRowSubmatrix_mono O F hST (Fintype.card F - 1)
/-- Subset monotonicity: `S ⊆ T → maxVolSetObj O F S ≤ maxVolSetObj O F T`. -/
theorem maxVolSetObj_mono (O : unitaryGroup ι ℂ) (F : Finset ι) {S T : Finset ι}
    (hST : S ⊆ T) : maxVolSetObj O F S ≤ maxVolSetObj O F T := by
  rw [maxVolSetObj_def, maxVolSetObj_def, maxVolProdEig_eq_prod_sq_singularValues,
    maxVolProdEig_eq_prod_sq_singularValues, ← iglctRowSubmatrix_def, ← iglctRowSubmatrix_def]
  gcongr with i
  exacts [(iglctRowSubmatrix O S F).toEuclideanLin.singularValues_nonneg i,
    singularValues_iglctRowSubmatrix_mono O F hST i]
/-- For subset-monotone `obj`, `k ↦ obj (greedySamplingSet obj k)` is nondecreasing. -/
theorem greedySamplingSet_mono_of_monotone {obj : Finset ι → ℝ} (hobj : Monotone obj) :
    Monotone (fun k ↦ obj (greedySamplingSet obj k)) :=
  monotone_nat_of_le_succ fun k ↦ hobj (subset_greedySamplingStep obj (greedySamplingSet obj k))
end GreedySelection

end Papers.arxiv_2403_19660
