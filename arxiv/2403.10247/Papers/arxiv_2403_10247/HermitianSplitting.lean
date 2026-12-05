module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermina Fongi, María Celeste Gonzalez,
   "Proper splittings of Hilbert space operators", arXiv:2403.10247 (v1),
   https://arxiv.org/abs/2403.10247, DOI: https://doi.org/10.1016/j.jmaa.2024.129093.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MoorePenroseOrder
public import PaperLib.Analysis.InnerProductSpace.OperatorOrder
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2403_10247.Defs
import PaperLib.Analysis.InnerProductSpace.BlockPositivity
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Papers.arxiv_2403_10247.Preliminaries
import Papers.arxiv_2403_10247.SplitAndInduced

/-!
# Proper Splittings for Hermitian Operators and Induced Splittings

Theory of the Moore–Penrose proper splitting `T = T⁺ - W` and the projection proper splitting
`T = P_T - Z` for closed-range self-adjoint Hilbert-space operators, comparison with the polar
proper splitting, induced proper splittings in the product classes `𝒫 · ℒ^h` and `𝒫 · ℒ^+`, and
operator-order convergence inheritance for *Proper splittings of Hilbert space operators* by
Guillermina Fongi and María Celeste Gonzalez (`arXiv:2403.10247v1`), proved under standard Lean
axioms.

## Main declarations

- `groupInverse_eq_moorePenrose_of_isSelfAdjoint`,
  `groupSplittingConverges_iff_mpSplittingConverges_of_isSelfAdjoint`,
  `rangeKerProj_eq_rangeProj_of_isSelfAdjoint`,
  `qSplittingConverges_iff_projSplittingConverges_of_isSelfAdjoint`,
  `polarFactor_eq_rangeProj_of_nonneg`,
  `polarSplittingConverges_iff_projSplittingConverges_of_nonneg`: specializations identifying the
  MP-proper and projection proper splittings of Hermitian and positive operators with the group,
  `Q_T`, and polar proper splittings.
- `isProperSplitting_modulus`, `nonneg_and_eq_modulus_of_modulus_properSplittingConverges`:
  positivity rigidity of the modulus proper splitting `T = |T| - (|T| - T)` via the
  Baksalary–Liski–Trenkler criterion.
- `mpSplittingConverges_iff_opNorm_sub_sq_lt_one`,
  `projSplittingConverges_iff_opNorm_sub_lt_one`,
  `opSpectralRadius_polarSplitting_le_projSplitting`,
  `opSpectralRadius_polarSplitting_le_mpSplitting_of_opNorm_le_one`,
  `opSpectralRadius_mpSplitting_le_projSplitting_of_opNorm_add_le_one`,
  `polarSplittingConverges_iff_projSplittingConverges_modulus`: norm characterizations, spectral
  radius comparisons among polar, MP, and projection splittings, and equivalence between the polar
  proper splitting of `T` and the projection proper splitting of `|T|`.
- `MemProjMulHermitian.existsUnique_isSelfAdjoint_ker_eq_comp`,
  `MemProjMulHermitian.adjoint_rangeKerProj_comp_properties`,
  `isProperSplitting_rangeProj_comp_adjoint`,
  `properSplittingConverges_rangeProj_comp_adjoint_iff`,
  `projSplittingConverges_iff_induced_rangeProj_comp`: unique kernel-preserving Hermitian
  factorization and induced `P_S P_{S*}` proper splitting in `𝒫 · ℒ^h`.
- `MemProjMulPositive.exists_nonneg_ker_eq_and_induced_splitting`,
  `opSpectralRadius_induced_rangeProj_comp_le_polarSplitting`,
  `induced_rangeProj_comp_lt_polarSplitting_finTwo_example`: induced splittings in `𝒫 · ℒ^+`,
  faster convergence than the polar proper splitting for positive contractions, and the `2 × 2`
  strict-inequality witness (`3 / 4 < 1 - √2 / 8`).
- `qSplittingConverges_of_starOrder_projSplittingConverges`,
  `qSplittingConverges_of_sharpOrder_projSplittingConverges`,
  `qSplittingConverges_of_adjoint_eq_idempotent_comp_mul_lt_one`,
  `qSplittingConverges_of_adjoint_eq_idempotent_comp_lt_one_div`,
  `minusOrder_iff_exists_idempotent_comp_of_isSplitOperator_isSelfAdjoint`,
  `qSplittingConverges_of_minusOrder_mul_lt_one`,
  `qSplittingConverges_of_minusOrder_lt_one_div`,
  `mpSplittingConverges_of_starOrder`: inheritance of splitting convergence under the star, sharp,
  and minus operator orders.

## Source correspondence

- `main.tex`, Section 6 (*Splittings for Hermitian operators*,
  lines 662–880): Definition 6.1 (lines 666–671, in `Defs.lean`), Remark 6.2 (lines 674–676),
  Remark 6.3 (lines 678–681), Proposition 6.4 (`\label{convergencia MP y projection spl}`,
  lines 685–699), Proposition 6.5 (`\label{comp-PS,MPS,proS}`, lines 704–720), Proposition 6.6
  (lines 725–731), Theorem 6.7 (`\label{inducido en PLh}`, lines 736–742), Remark 6.8
  (lines 745–747), Corollary 6.9 (`\label{inducido-PA}`, lines 751–758), Corollary 6.10
  (`\label{inducido en PA para S contraccion}`, lines 766–772), Remark 6.11 (lines 775–840),
  Proposition 6.12 (`\label{acotados por Hermitiano1}`, lines 843–856), Proposition 6.13
  (`\label{minus para projection de T y QS de S}`, lines 860–866), Remark 6.14
  (`\label{extension a minus order}`, lines 868–870), and Proposition 6.15
  (`\label{acotacion para MP}`, lines 872–880).
-/

public section

open scoped ComplexOrder InnerProduct InnerProductSpace ENNReal NNReal Topology

namespace Papers.arxiv_2403_10247

private lemma comp_one_local {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) : A ∘L (1 : E →L[ℂ] E) = A := by
  rw [← ContinuousLinearMap.mul_def, mul_one]

private lemma one_comp_local {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) : (1 : E →L[ℂ] E) ∘L A = A := by
  rw [← ContinuousLinearMap.mul_def, one_mul]

private lemma starProjection_congr_h {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U V : Submodule ℂ E} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (h : U = V) :
    U.starProjection = V.starProjection := by
  subst h; rfl

section HermitianSplittings

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma adjoint_eq_of_isSelfAdjoint {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    A.adjoint = A := by
  rw [← ContinuousLinearMap.star_eq_adjoint, hA.star_eq]

private lemma adjoint_polarFactor_comp_polarSplittingRest (T : H →L[ℂ] H) :
    T.polarFactor.adjoint ∘L polarSplittingRest T = rangeProj T.adjoint - T.modulus := by
  rw [polarSplittingRest_def, ContinuousLinearMap.comp_sub,
    T.adjoint_polarFactor_comp_polarFactor, T.adjoint_polarFactor_comp,
    rangeProj_adjoint_eq_starProjection_ker_orthogonal]

private lemma rangeProj_apply_of_mem_range_h {T : H →L[ℂ] H} {y : H} (hy : y ∈ T.range) :
    rangeProj T y = y := by
  rw [rangeProj_def]
  exact Submodule.starProjection_eq_self_iff.mpr (T.range.le_topologicalClosure hy)

private lemma self_comp_rangeProj_of_isSelfAdjoint {T : H →L[ℂ] H} (hsa : IsSelfAdjoint T) :
    T ∘L rangeProj T = T := by
  rw [← rangeProj_eq_of_isSelfAdjoint hsa, self_comp_rangeProj_adjoint]

private lemma rangeProj_adjoint_comp_modulus_local (T : H →L[ℂ] H) :
    rangeProj T.adjoint ∘L T.modulus = T.modulus := by
  have hright : T.modulus ∘L rangeProj T.adjoint = T.modulus := by
    rw [← T.adjoint_polarFactor_comp, ContinuousLinearMap.comp_assoc, self_comp_rangeProj_adjoint]
  have hadj := congrArg ContinuousLinearMap.adjoint hright
  rwa [ContinuousLinearMap.adjoint_comp, T.adjoint_modulus, adjoint_rangeProj] at hadj

private lemma rangeProj_comp_of_range_le_local {A B : H →L[ℂ] H} (h : A.range ≤ B.range) :
    rangeProj A ∘L rangeProj B = rangeProj A := by
  have hcl : A.range.topologicalClosure ≤ B.range.topologicalClosure :=
    Submodule.topologicalClosure_mono h
  have hleft : rangeProj B ∘L rangeProj A = rangeProj A := by
    ext x
    rw [ContinuousLinearMap.comp_apply, rangeProj_def, rangeProj_def]
    exact Submodule.starProjection_eq_self_iff.mpr
      (hcl (Submodule.starProjection_apply_mem _ x))
  have hadj := congrArg ContinuousLinearMap.adjoint hleft
  rwa [ContinuousLinearMap.adjoint_comp, adjoint_rangeProj, adjoint_rangeProj] at hadj

/-! ### 1. Specializations to group, `Q_T`, and polar proper splittings -/

/-- For a closed-range self-adjoint operator `T`, the bounded group inverse coincides with the
Moore–Penrose pseudoinverse. -/
theorem groupInverse_eq_moorePenrose_of_isSelfAdjoint {T : H →L[ℂ] H}
    (hsa : IsSelfAdjoint T) (hT : IsClosed (T.range : Set H)) :
    T.groupInverse (ContinuousLinearMap.IsSelfAdjoint.isSplitOperator_of_isClosed_range hsa hT) =
      T.moorePenrose hT :=
  (T.groupInverse_eq_moorePenrose_iff
    (ContinuousLinearMap.IsSelfAdjoint.isSplitOperator_of_isClosed_range hsa hT)).mpr
    (by rw [adjoint_eq_of_isSelfAdjoint hsa])

/-- For a closed-range self-adjoint operator `T`, the remainder of the group proper splitting
coincides with the remainder of the MP-proper splitting. -/
theorem groupSplittingRest_eq_mpSplittingRest_of_isSelfAdjoint {T : H →L[ℂ] H}
    (hsa : IsSelfAdjoint T) (hT : IsClosed (T.range : Set H)) :
    groupSplittingRest T
      (ContinuousLinearMap.IsSelfAdjoint.isSplitOperator_of_isClosed_range hsa hT) =
      mpSplittingRest T hT := by
  rw [groupSplittingRest_def, mpSplittingRest_def,
    groupInverse_eq_moorePenrose_of_isSelfAdjoint hsa hT]

/-- For a closed-range self-adjoint operator `T`, convergence of the group proper splitting is
equivalent to convergence of the MP-proper splitting. -/
theorem groupSplittingConverges_iff_mpSplittingConverges_of_isSelfAdjoint {T : H →L[ℂ] H}
    (hsa : IsSelfAdjoint T) (hT : IsClosed (T.range : Set H)) :
    GroupSplittingConverges T
      (ContinuousLinearMap.IsSelfAdjoint.isSplitOperator_of_isClosed_range hsa hT) ↔
      MPSplittingConverges T hsa hT := by
  let hsplit := ContinuousLinearMap.IsSelfAdjoint.isSplitOperator_of_isClosed_range hsa hT
  rw [groupSplittingConverges_iff, mpSplittingConverges_iff]
  have hmp : (T.groupInverse hsplit).moorePenrose
      ((isProperSplitting_groupSplitting hsplit).isClosed_range hsplit.isClosed_range) = T := by
    have hcongr : (T.groupInverse hsplit).moorePenrose
        ((isProperSplitting_groupSplitting hsplit).isClosed_range hsplit.isClosed_range) =
        (T.moorePenrose hT).moorePenrose (T.isClosed_range_moorePenrose hT) := by
      congr 1
      exact groupInverse_eq_moorePenrose_of_isSelfAdjoint hsa hT
    rw [hcongr, T.moorePenrose_moorePenrose hT]
  rw [hmp, groupSplittingRest_eq_mpSplittingRest_of_isSelfAdjoint hsa hT]

/-- For a closed-range self-adjoint operator `T`, the oblique projection `T.rangeKerProj` onto
`T.range` along `T.ker` coincides with the orthogonal range projection `rangeProj T`. -/
theorem rangeKerProj_eq_rangeProj_of_isSelfAdjoint {T : H →L[ℂ] H}
    (hsa : IsSelfAdjoint T) (hT : IsClosed (T.range : Set H)) :
    T.rangeKerProj (ContinuousLinearMap.IsSelfAdjoint.isSplitOperator_of_isClosed_range hsa hT) =
      rangeProj T := by
  rw [← T.comp_groupInverse_eq_rangeKerProj
      (ContinuousLinearMap.IsSelfAdjoint.isSplitOperator_of_isClosed_range hsa hT),
    groupInverse_eq_moorePenrose_of_isSelfAdjoint hsa hT, comp_moorePenrose_eq_rangeProj hT]

/-- For a closed-range self-adjoint operator `T`, the remainder of the `Q_T`-proper splitting
coincides with the remainder of the projection proper splitting. -/
theorem qSplittingRest_eq_projSplittingRest_of_isSelfAdjoint {T : H →L[ℂ] H}
    (hsa : IsSelfAdjoint T) (hT : IsClosed (T.range : Set H)) :
    qSplittingRest T
      (ContinuousLinearMap.IsSelfAdjoint.isSplitOperator_of_isClosed_range hsa hT) =
      projSplittingRest T := by
  rw [qSplittingRest_def, projSplittingRest_def,
    rangeKerProj_eq_rangeProj_of_isSelfAdjoint hsa hT]

/-- For a closed-range self-adjoint operator `T`, convergence of the `Q_T`-proper splitting is
equivalent to convergence of the projection proper splitting. -/
theorem qSplittingConverges_iff_projSplittingConverges_of_isSelfAdjoint {T : H →L[ℂ] H}
    (hsa : IsSelfAdjoint T) (hT : IsClosed (T.range : Set H)) :
    QSplittingConverges T
      (ContinuousLinearMap.IsSelfAdjoint.isSplitOperator_of_isClosed_range hsa hT) ↔
      ProjSplittingConverges T hsa hT := by
  let hsplit := ContinuousLinearMap.IsSelfAdjoint.isSplitOperator_of_isClosed_range hsa hT
  rw [qSplittingConverges_iff, projSplittingConverges_iff]
  have hmp : (T.rangeKerProj hsplit).moorePenrose
      ((isProperSplitting_qSplitting hsplit).isClosed_range hsplit.isClosed_range) =
      rangeProj T := by
    have hcl : IsClosed ((rangeProj T).range : Set H) :=
      (isProperSplitting_proj hsa hT).isClosed_range hT
    have hcongr : (T.rangeKerProj hsplit).moorePenrose
        ((isProperSplitting_qSplitting hsplit).isClosed_range hsplit.isClosed_range) =
        (rangeProj T).moorePenrose hcl := by
      congr 1
      exact rangeKerProj_eq_rangeProj_of_isSelfAdjoint hsa hT
    rw [hcongr, moorePenrose_rangeProj T hcl]
  rw [hmp, qSplittingRest_eq_projSplittingRest_of_isSelfAdjoint hsa hT]

/-- For a positive operator `T` (`0 ≤ T`), the polar partial isometry `T.polarFactor` coincides
with the orthogonal range projection `rangeProj T`. -/
theorem polarFactor_eq_rangeProj_of_nonneg {T : H →L[ℂ] H} (hT0 : 0 ≤ T) :
    T.polarFactor = rangeProj T := by
  symm
  rw [ContinuousLinearMap.eq_polarFactor_iff]
  have hmod : T.modulus = T := (ContinuousLinearMap.nonneg_iff_isPositive.mp hT0).modulus_eq
  refine ⟨by rw [hmod, rangeProj_comp_self], fun x hx ↦ ?_⟩
  rw [← rangeProj_eq_of_isSelfAdjoint (IsSelfAdjoint.of_nonneg hT0),
    rangeProj_adjoint_eq_starProjection_ker_orthogonal]
  exact (Submodule.starProjection_apply_eq_zero_iff T.kerᗮ).mpr
    (T.ker.orthogonal_orthogonal.symm ▸ hx)

/-- For a positive operator `T` (`0 ≤ T`), the remainder of the polar proper splitting coincides
with the remainder of the projection proper splitting. -/
theorem polarSplittingRest_eq_projSplittingRest_of_nonneg {T : H →L[ℂ] H} (hT0 : 0 ≤ T) :
    polarSplittingRest T = projSplittingRest T := by
  rw [polarSplittingRest_def, projSplittingRest_def, polarFactor_eq_rangeProj_of_nonneg hT0]

/-- For a closed-range positive operator `T` (`0 ≤ T`), convergence of the polar proper splitting
is equivalent to convergence of the projection proper splitting. -/
theorem polarSplittingConverges_iff_projSplittingConverges_of_nonneg {T : H →L[ℂ] H}
    (hT0 : 0 ≤ T) (hT : IsClosed (T.range : Set H)) :
    PolarSplittingConverges T hT ↔ ProjSplittingConverges T (IsSelfAdjoint.of_nonneg hT0) hT := by
  rw [polarSplittingConverges_iff, projSplittingConverges_iff,
    polarFactor_eq_rangeProj_of_nonneg hT0, adjoint_rangeProj,
    polarSplittingRest_eq_projSplittingRest_of_nonneg hT0]

/-! ### 2. Positivity rigidity of the modulus proper splitting -/

/-- For any closed-range self-adjoint operator `T`, the decomposition
`T = T.modulus - (T.modulus - T)` is a proper splitting of `T`. -/
theorem isProperSplitting_modulus {T : H →L[ℂ] H} (hsa : IsSelfAdjoint T)
    (hT : IsClosed (T.range : Set H)) :
    IsProperSplitting T T.modulus (T.modulus - T) := by
  rw [isProperSplitting_iff]
  refine ⟨(sub_sub_cancel T.modulus T).symm, ?_, T.ker_modulus⟩
  rw [T.range_modulus_eq_orthogonal_ker_of_isClosed_range hT, T.orthogonal_ker,
    adjoint_eq_of_isSelfAdjoint hsa, hT.submodule_topologicalClosure_eq]

/-- If `T` is a closed-range self-adjoint operator whose modulus proper splitting
`T = T.modulus - (T.modulus - T)` converges, then `0 ≤ T` and `T = T.modulus`. -/
theorem nonneg_and_eq_modulus_of_modulus_properSplittingConverges {T : H →L[ℂ] H}
    (hsa : IsSelfAdjoint T) (hT : IsClosed (T.range : Set H))
    (hconv : ProperSplittingConverges T T.modulus (T.modulus - T) hT
      (isProperSplitting_modulus hsa hT)) :
    0 ≤ T ∧ T = T.modulus := by
  let Y := T.modulus - T
  have hY0 : 0 ≤ Y := sub_nonneg.mpr (self_le_modulus_of_isSelfAdjoint hsa)
  let hsplit := isProperSplitting_modulus hsa hT
  let hmod_cl : IsClosed (T.modulus.range : Set H) := hsplit.isClosed_range hT
  rw [properSplittingConverges_iff] at hconv
  let RY := CFC.sqrt Y
  have hRY_sq : RY ∘L RY = Y := by
    rw [← ContinuousLinearMap.mul_def]
    exact CFC.sqrt_mul_sqrt_self Y hY0
  have hRY_adj : RY.adjoint = RY :=
    adjoint_eq_of_isSelfAdjoint (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg Y))
  have hrho_le : opSpectralRadius (RY ∘L T.modulus.moorePenrose hmod_cl ∘L RY) ≤ 1 := by
    have hcomm : opSpectralRadius (RY ∘L T.modulus.moorePenrose hmod_cl ∘L RY) =
        opSpectralRadius (T.modulus.moorePenrose hmod_cl ∘L Y) := by
      rw [opSpectralRadius_comp_comm RY (T.modulus.moorePenrose hmod_cl ∘L RY),
        ContinuousLinearMap.comp_assoc, hRY_sq]
    exact (hcomm.trans_lt hconv).le
  have hY_range_le : Y.range ≤ T.modulus.range := hsplit.range_sub_le
  have hRY_ker_ge : Y.ker ≤ RY.ker := by
    intro x hx
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
    have hsq := DFunLike.congr_fun hRY_sq x
    simp only [ContinuousLinearMap.comp_apply] at hsq
    have h0 : ⟪RY x, RY x⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hRY_adj, hsq, hx, inner_zero_left]
    exact inner_self_eq_zero.mp h0
  have hRY_range_le : RY.range ≤ T.modulus.range := by
    have h1 : RY.range ≤ RY.range.topologicalClosure := RY.range.le_topologicalClosure
    have h2 : RY.range.topologicalClosure = RY.kerᗮ := by
      simpa only [hRY_adj] using RY.orthogonal_ker.symm
    have h3 : RY.kerᗮ ≤ Y.kerᗮ := Submodule.orthogonal_le hRY_ker_ge
    have h4 : Y.kerᗮ = Y.range.topologicalClosure := by
      have hY_adj : Y.adjoint = Y := adjoint_eq_of_isSelfAdjoint (IsSelfAdjoint.of_nonneg hY0)
      simpa only [hY_adj] using Y.orthogonal_ker
    have h5 : Y.range.topologicalClosure ≤ T.modulus.range :=
      Y.range.topologicalClosure_minimal hY_range_le hmod_cl
    exact h1.trans (h2.trans_le (h3.trans (h4.trans_le h5)))
  have hY_le_mod : T.modulus - T ≤ T.modulus :=
    (le_iff_opSpectralRadius_sqrt_moorePenrose hY0 T.modulus_nonneg hmod_cl).mpr
      ⟨hrho_le, hRY_range_le⟩
  have hT0 : 0 ≤ T := by
    have hadd := add_le_add_right hY_le_mod T
    rw [add_sub_cancel] at hadd
    exact (le_add_iff_nonneg_left T.modulus).mp hadd
  exact ⟨hT0, (ContinuousLinearMap.nonneg_iff_isPositive.mp hT0).modulus_eq.symm⟩

/-! ### 3. Operator-norm characterizations of MP and projection splittings -/

/-- For a closed-range operator `T`, `T ∘L mpSplittingRest T hT = rangeProj T - T ^ 2`. -/
theorem comp_mpSplittingRest_eq {T : H →L[ℂ] H} (hT : IsClosed (T.range : Set H)) :
    T ∘L mpSplittingRest T hT = rangeProj T - T ^ 2 := by
  rw [mpSplittingRest_def, ContinuousLinearMap.comp_sub, comp_moorePenrose_eq_rangeProj hT,
    sq, ContinuousLinearMap.mul_def]

/-- For a closed-range self-adjoint operator `T`, the spectral radius of the MP-proper splitting
iteration operator `T ∘L mpSplittingRest T hT` equals `‖rangeProj T - T ^ 2‖`. -/
theorem opSpectralRadius_mpSplitting_eq_opNorm {T : H →L[ℂ] H} (hsa : IsSelfAdjoint T)
    (hT : IsClosed (T.range : Set H)) :
    opSpectralRadius (T ∘L mpSplittingRest T hT) = ‖rangeProj T - T ^ 2‖ := by
  rw [comp_mpSplittingRest_eq hT]
  exact opSpectralRadius_eq_opNorm_of_isSelfAdjoint ((isSelfAdjoint_rangeProj T).sub (hsa.pow 2))

/-- The MP-proper splitting of a closed-range self-adjoint operator `T` converges if and only if
`‖rangeProj T - T ^ 2‖ < 1`. -/
theorem mpSplittingConverges_iff_opNorm_sub_sq_lt_one {T : H →L[ℂ] H} (hsa : IsSelfAdjoint T)
    (hT : IsClosed (T.range : Set H)) :
    MPSplittingConverges T hsa hT ↔ ‖rangeProj T - T ^ 2‖ < 1 := by
  rw [mpSplittingConverges_iff, opSpectralRadius_mpSplitting_eq_opNorm hsa hT]

/-- For any bounded operator `T`, `rangeProj T ∘L projSplittingRest T = rangeProj T - T`. -/
@[simp] theorem rangeProj_comp_projSplittingRest_eq (T : H →L[ℂ] H) :
    rangeProj T ∘L projSplittingRest T = rangeProj T - T := by
  rw [projSplittingRest_def, ContinuousLinearMap.comp_sub, rangeProj_comp_rangeProj,
    rangeProj_comp_self]

/-- For a self-adjoint operator `T`, the spectral radius of the projection proper splitting
iteration operator `rangeProj T ∘L projSplittingRest T` equals `‖rangeProj T - T‖`. -/
theorem opSpectralRadius_projSplitting_eq_opNorm {T : H →L[ℂ] H} (hsa : IsSelfAdjoint T) :
    opSpectralRadius (rangeProj T ∘L projSplittingRest T) = ‖rangeProj T - T‖ := by
  rw [rangeProj_comp_projSplittingRest_eq]
  exact opSpectralRadius_eq_opNorm_of_isSelfAdjoint ((isSelfAdjoint_rangeProj T).sub hsa)

/-- The projection proper splitting of a closed-range self-adjoint operator `T` converges if and
only if `‖rangeProj T - T‖ < 1`. -/
theorem projSplittingConverges_iff_opNorm_sub_lt_one {T : H →L[ℂ] H} (hsa : IsSelfAdjoint T)
    (hT : IsClosed (T.range : Set H)) :
    ProjSplittingConverges T hsa hT ↔ ‖rangeProj T - T‖ < 1 := by
  rw [projSplittingConverges_iff, opSpectralRadius_projSplitting_eq_opNorm hsa]

/-! ### 4. Comparison criteria and modulus equivalence -/

/-- For any self-adjoint operator `T`, the spectral radius of the polar splitting iteration
operator is at most the spectral radius of the projection splitting iteration operator. -/
theorem opSpectralRadius_polarSplitting_le_projSplitting {T : H →L[ℂ] H} (hsa : IsSelfAdjoint T) :
    opSpectralRadius (T.polarFactor.adjoint ∘L polarSplittingRest T) ≤
      opSpectralRadius (rangeProj T ∘L projSplittingRest T) := by
  rw [adjoint_polarFactor_comp_polarSplittingRest, rangeProj_eq_of_isSelfAdjoint hsa,
    opSpectralRadius_eq_opNorm_of_isSelfAdjoint
      ((isSelfAdjoint_rangeProj T).sub T.isSelfAdjoint_modulus),
    opSpectralRadius_projSplitting_eq_opNorm hsa]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have hPT : rangeProj T (T x) = T x := DFunLike.congr_fun (rangeProj_comp_self T) x
  have hPM : rangeProj T (T.modulus x) = T.modulus x := by
    have hcomp : rangeProj T ∘L T.modulus = T.modulus := by
      rw [← rangeProj_eq_of_isSelfAdjoint hsa]
      exact rangeProj_adjoint_comp_modulus_local T
    exact DFunLike.congr_fun hcomp x
  have hPT_inner : ⟪rangeProj T x, T x⟫_ℂ = ⟪x, T x⟫_ℂ := by
    rw [← (rangeProj T).adjoint_inner_right, adjoint_rangeProj, hPT]
  have hPM_inner : ⟪rangeProj T x, T.modulus x⟫_ℂ = ⟪x, T.modulus x⟫_ℂ := by
    rw [← (rangeProj T).adjoint_inner_right, adjoint_rangeProj, hPM]
  have hsq_M : ‖(rangeProj T - T.modulus) x‖ ^ 2 =
      ‖rangeProj T x‖ ^ 2 - 2 * RCLike.re ⟪x, T.modulus x⟫_ℂ + ‖T x‖ ^ 2 := by
    rw [sub_apply, norm_sub_sq (𝕜 := ℂ), hPM_inner, T.norm_modulus_apply x]
  have hsq_T : ‖(rangeProj T - T) x‖ ^ 2 =
      ‖rangeProj T x‖ ^ 2 - 2 * RCLike.re ⟪x, T x⟫_ℂ + ‖T x‖ ^ 2 := by
    rw [sub_apply, norm_sub_sq (𝕜 := ℂ), hPT_inner]
  have hre_le : RCLike.re ⟪x, T x⟫_ℂ ≤ RCLike.re ⟪x, T.modulus x⟫_ℂ :=
    ContinuousLinearMap.re_inner_right_le_of_le (self_le_modulus_of_isSelfAdjoint hsa) x
  have hle_pt : ‖(rangeProj T - T.modulus) x‖ ^ 2 ≤ ‖(rangeProj T - T) x‖ ^ 2 := by linarith
  have hle_op : ‖(rangeProj T - T) x‖ ≤ ‖rangeProj T - T‖ * ‖x‖ := (rangeProj T - T).le_opNorm x
  have hsq_op : ‖(rangeProj T - T.modulus) x‖ ^ 2 ≤ (‖rangeProj T - T‖ * ‖x‖) ^ 2 :=
    hle_pt.trans (by nlinarith [norm_nonneg ((rangeProj T - T) x)])
  have hprod_nonneg : 0 ≤ ‖rangeProj T - T‖ * ‖x‖ := by positivity
  nlinarith [norm_nonneg ((rangeProj T - T.modulus) x)]

/-- If the projection proper splitting of a closed-range self-adjoint operator `T` converges, then
the polar proper splitting of `T` also converges. -/
theorem polarSplittingConverges_of_projSplittingConverges {T : H →L[ℂ] H}
    (hsa : IsSelfAdjoint T) (hT : IsClosed (T.range : Set H))
    (hconv : ProjSplittingConverges T hsa hT) :
    PolarSplittingConverges T hT := by
  rw [projSplittingConverges_iff] at hconv
  rw [polarSplittingConverges_iff]
  exact (opSpectralRadius_polarSplitting_le_projSplitting hsa).trans_lt hconv

/-- For a closed-range self-adjoint contraction `T` (`‖T‖ ≤ 1`), the spectral radius of the polar
proper splitting iteration operator is at most the spectral radius of the MP-proper splitting
iteration operator. -/
theorem opSpectralRadius_polarSplitting_le_mpSplitting_of_opNorm_le_one {T : H →L[ℂ] H}
    (hsa : IsSelfAdjoint T) (hT : IsClosed (T.range : Set H)) (hnorm : ‖T‖ ≤ 1) :
    opSpectralRadius (T.polarFactor.adjoint ∘L polarSplittingRest T) ≤
      opSpectralRadius (T ∘L mpSplittingRest T hT) := by
  rw [adjoint_polarFactor_comp_polarSplittingRest, rangeProj_eq_of_isSelfAdjoint hsa,
    opSpectralRadius_eq_opNorm_of_isSelfAdjoint
      ((isSelfAdjoint_rangeProj T).sub T.isSelfAdjoint_modulus),
    opSpectralRadius_mpSplitting_eq_opNorm hsa hT]
  have hM_le_one : T.modulus ≤ 1 := ContinuousLinearMap.modulus_le_one_of_norm_le_one hnorm
  have hPM : rangeProj T ∘L T.modulus = T.modulus := by
    rw [← rangeProj_eq_of_isSelfAdjoint hsa]
    exact rangeProj_adjoint_comp_modulus_local T
  have hMP : T.modulus ∘L rangeProj T = T.modulus := by
    have hadj := congrArg ContinuousLinearMap.adjoint hPM
    rwa [ContinuousLinearMap.adjoint_comp, T.adjoint_modulus, adjoint_rangeProj] at hadj
  have hM_le_P : T.modulus ≤ rangeProj T := by
    have hconj := ContinuousLinearMap.conj_le_conj_of_le hM_le_one (rangeProj T)
    rwa [adjoint_rangeProj, one_comp_local, rangeProj_comp_rangeProj, hMP, hPM] at hconj
  let RM := CFC.sqrt T.modulus
  have hRM_adj : RM.adjoint = RM :=
    adjoint_eq_of_isSelfAdjoint (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T.modulus))
  have hRM_sq : RM ∘L RM = T.modulus := by
    rw [← ContinuousLinearMap.mul_def]
    exact CFC.sqrt_mul_sqrt_self T.modulus T.modulus_nonneg
  have hM2_eq_T2 : T.modulus ∘L T.modulus = T ^ 2 := by
    rw [T.modulus_comp_modulus, adjoint_eq_of_isSelfAdjoint hsa, sq, ContinuousLinearMap.mul_def]
  have hT2_le_M : T ^ 2 ≤ T.modulus := by
    have hconj := ContinuousLinearMap.conj_le_conj_of_le hM_le_one RM
    have hLHS : RM.adjoint ∘L T.modulus ∘L RM = T ^ 2 := by
      calc
        RM.adjoint ∘L T.modulus ∘L RM = RM ∘L ((RM ∘L RM) ∘L RM) := by rw [hRM_adj, hRM_sq]
        _ = (RM ∘L RM) ∘L (RM ∘L RM) := by simp only [ContinuousLinearMap.comp_assoc]
        _ = T ^ 2 := by rw [hRM_sq, hM2_eq_T2]
    have hRHS : RM.adjoint ∘L (1 : H →L[ℂ] H) ∘L RM = T.modulus := by
      rw [hRM_adj, one_comp_local, hRM_sq]
    rwa [hLHS, hRHS] at hconj
  exact ContinuousLinearMap.norm_le_norm_of_nonneg_le (sub_nonneg.mpr hM_le_P)
    (sub_le_sub_left hT2_le_M (rangeProj T))

/-- If `T` is a closed-range self-adjoint contraction (`‖T‖ ≤ 1`) whose MP-proper splitting
converges, then the polar proper splitting of `T` also converges. -/
theorem polarSplittingConverges_of_mpSplittingConverges_of_opNorm_le_one {T : H →L[ℂ] H}
    (hsa : IsSelfAdjoint T) (hT : IsClosed (T.range : Set H)) (hnorm : ‖T‖ ≤ 1)
    (hconv : MPSplittingConverges T hsa hT) :
    PolarSplittingConverges T hT := by
  rw [mpSplittingConverges_iff] at hconv
  rw [polarSplittingConverges_iff]
  exact (opSpectralRadius_polarSplitting_le_mpSplitting_of_opNorm_le_one hsa hT hnorm).trans_lt
    hconv

/-- For a closed-range self-adjoint operator `T` satisfying `‖rangeProj T + T‖ ≤ 1`, the spectral
radius of the MP-proper splitting iteration operator is at most the spectral radius of the
projection proper splitting iteration operator. -/
theorem opSpectralRadius_mpSplitting_le_projSplitting_of_opNorm_add_le_one {T : H →L[ℂ] H}
    (hsa : IsSelfAdjoint T) (hT : IsClosed (T.range : Set H)) (hnorm : ‖rangeProj T + T‖ ≤ 1) :
    opSpectralRadius (T ∘L mpSplittingRest T hT) ≤
      opSpectralRadius (rangeProj T ∘L projSplittingRest T) := by
  rw [opSpectralRadius_mpSplitting_eq_opNorm hsa hT, opSpectralRadius_projSplitting_eq_opNorm hsa]
  have hfac : rangeProj T - T ^ 2 = (rangeProj T - T) ∘L (rangeProj T + T) := by
    ext x
    have hPP := DFunLike.congr_fun (rangeProj_comp_rangeProj T) x
    have hPT := DFunLike.congr_fun (rangeProj_comp_self T) x
    have hTP := DFunLike.congr_fun (self_comp_rangeProj_of_isSelfAdjoint hsa) x
    simp only [ContinuousLinearMap.comp_apply] at hPP hPT hTP
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, sq,
      ContinuousLinearMap.mul_def, map_add, hPP, hPT, hTP]
    abel
  rw [hfac]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans_eq (mul_one _))

/-- If `T` is a closed-range self-adjoint operator satisfying `‖rangeProj T + T‖ ≤ 1` whose
projection proper splitting converges, then the MP-proper splitting of `T` also converges. -/
theorem mpSplittingConverges_of_projSplittingConverges_of_opNorm_add_le_one {T : H →L[ℂ] H}
    (hsa : IsSelfAdjoint T) (hT : IsClosed (T.range : Set H)) (hnorm : ‖rangeProj T + T‖ ≤ 1)
    (hconv : ProjSplittingConverges T hsa hT) :
    MPSplittingConverges T hsa hT := by
  rw [projSplittingConverges_iff] at hconv
  rw [mpSplittingConverges_iff]
  exact (opSpectralRadius_mpSplitting_le_projSplitting_of_opNorm_add_le_one hsa hT hnorm).trans_lt
    hconv

/-- For a closed-range self-adjoint operator `T`, the spectral radius of the polar proper splitting
iteration operator of `T` equals the spectral radius of the projection proper splitting iteration
operator of `T.modulus`. -/
theorem opSpectralRadius_polarSplitting_eq_projSplitting_modulus {T : H →L[ℂ] H}
    (hsa : IsSelfAdjoint T) (hT : IsClosed (T.range : Set H)) :
    opSpectralRadius (T.polarFactor.adjoint ∘L polarSplittingRest T) =
      opSpectralRadius (rangeProj T.modulus ∘L projSplittingRest T.modulus) := by
  rw [adjoint_polarFactor_comp_polarSplittingRest, rangeProj_eq_of_isSelfAdjoint hsa,
    rangeProj_comp_projSplittingRest_eq, (isProperSplitting_modulus hsa hT).rangeProj_eq]

/-- For a closed-range self-adjoint operator `T`, the polar proper splitting of `T` converges if
and only if the projection proper splitting of `T.modulus` converges. -/
theorem polarSplittingConverges_iff_projSplittingConverges_modulus {T : H →L[ℂ] H}
    (hsa : IsSelfAdjoint T) (hT : IsClosed (T.range : Set H)) :
    PolarSplittingConverges T hT ↔
      ProjSplittingConverges T.modulus T.isSelfAdjoint_modulus
        (T.isClosed_range_modulus_of_isClosed_range hT) := by
  rw [polarSplittingConverges_iff, projSplittingConverges_iff,
    opSpectralRadius_polarSplitting_eq_projSplitting_modulus hsa hT]

/-! ### 5. Induced proper splittings in `𝒫 · ℒ^h` -/

private lemma adjoint_rangeKerProj_comp_eq_of_selfAdjoint_factor {S B : H →L[ℂ] H}
    (hS : S.IsSplitOperator) (hB : IsSelfAdjoint B) (hker : B.ker = S.ker)
    (hSB : S = rangeProj S ∘L B) :
    (S.rangeKerProj hS).adjoint ∘L S = B ∧
      (S + S.adjoint - rangeProj S ∘L S.adjoint) ∘L S.rangeKerProj hS = B ∧
      B.range = S.adjoint.range ∧
      IsClosed (B.range : Set H) ∧
      rangeProj B = rangeProj S.adjoint := by
  let Q := S.rangeKerProj hS
  have hBadj : B.adjoint = B := adjoint_eq_of_isSelfAdjoint hB
  have hPQ : rangeProj S ∘L Q = Q := by
    ext x
    exact rangeProj_apply_of_mem_range_h (S.rangeKerProj_apply_mem_range hS x)
  have hQaP : Q.adjoint ∘L rangeProj S = Q.adjoint := by
    have hadj := congrArg ContinuousLinearMap.adjoint hPQ
    rwa [ContinuousLinearMap.adjoint_comp, adjoint_rangeProj] at hadj
  have hBQ : B ∘L Q = B := by
    ext x
    have hidem : Q (Q x) = Q x := DFunLike.congr_fun (S.isIdempotentElem_rangeKerProj hS).eq x
    have hmem : x - Q x ∈ B.ker := by
      rw [hker, ← S.ker_rangeKerProj hS, LinearMap.mem_ker, map_sub]
      change Q x - Q (Q x) = 0
      rw [hidem, sub_self]
    have h0 : B (x - Q x) = 0 := LinearMap.mem_ker.mp hmem
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  have hQaB : Q.adjoint ∘L B = B := by
    have hadj := congrArg ContinuousLinearMap.adjoint hBQ
    rwa [ContinuousLinearMap.adjoint_comp, hBadj] at hadj
  have hQaS : Q.adjoint ∘L S = B := by
    calc
      Q.adjoint ∘L S = (Q.adjoint ∘L rangeProj S) ∘L B := by
        conv_lhs => rhs; rw [hSB]
        rw [← ContinuousLinearMap.comp_assoc]
      _ = B := by rw [hQaP, hQaB]
  have hSadj : S.adjoint = B ∘L rangeProj S := by
    have hadj := congrArg ContinuousLinearMap.adjoint hSB
    rwa [ContinuousLinearMap.adjoint_comp, adjoint_rangeProj, hBadj] at hadj
  have hSadjQ : S.adjoint ∘L Q = B := by
    rw [hSadj, ContinuousLinearMap.comp_assoc, hPQ, hBQ]
  have halt : (S + S.adjoint - rangeProj S ∘L S.adjoint) ∘L Q = B := by
    calc
      (S + S.adjoint - rangeProj S ∘L S.adjoint) ∘L Q
          = S ∘L Q + S.adjoint ∘L Q - rangeProj S ∘L (S.adjoint ∘L Q) := by
            rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.add_comp,
              ContinuousLinearMap.comp_assoc]
      _ = S + B - S := by rw [S.comp_rangeKerProj hS, hSadjQ, ← hSB]
      _ = B := by abel
  have hSadj_cl : IsClosed (S.adjoint.range : Set H) :=
    S.isClosed_range_adjoint_of_isClosed_range hS.isClosed_range
  have hBrange : B.range = S.adjoint.range := by
    refine le_antisymm ?_ ?_
    · have h1 : B.range ≤ B.range.topologicalClosure := B.range.le_topologicalClosure
      have h2 : B.range.topologicalClosure = S.adjoint.range := by
        rw [← Submodule.orthogonal_orthogonal_eq_closure, B.orthogonal_range, hBadj, hker,
          ← S.range_adjoint_eq_orthogonal_ker_of_isClosed_range hS.isClosed_range]
      exact h2 ▸ h1
    · rw [hSadj]
      rintro _ ⟨x, rfl⟩
      exact ⟨rangeProj S x, rfl⟩
  have hBcl : IsClosed (B.range : Set H) := hBrange ▸ hSadj_cl
  have hrpB : rangeProj B = rangeProj S.adjoint := by
    rw [rangeProj_def, rangeProj_def, hBrange]
  exact ⟨hQaS, halt, hBrange, hBcl, hrpB⟩

/-- For any split operator `S` in `MemProjMulHermitian`, there exists a unique self-adjoint
operator `T` with `T.ker = S.ker` satisfying `S = rangeProj S ∘L T`. -/
theorem MemProjMulHermitian.existsUnique_isSelfAdjoint_ker_eq_comp {S : H →L[ℂ] H}
    (hmem : MemProjMulHermitian S) (hS : S.IsSplitOperator) :
    ∃! T : H →L[ℂ] H, IsSelfAdjoint T ∧ T.ker = S.ker ∧ S = rangeProj S ∘L T := by
  obtain ⟨B, hB, hBker, hSB⟩ :=
    (hmem.exists_ker_eq_iff_isSplitOperator hS.isClosed_range).mpr hS
  refine ⟨B, ⟨hB, hBker, hSB⟩, fun T ⟨hT, hTker, hST⟩ ↦ ?_⟩
  have h1 := (adjoint_rangeKerProj_comp_eq_of_selfAdjoint_factor hS hB hBker hSB).1
  have h2 := (adjoint_rangeKerProj_comp_eq_of_selfAdjoint_factor hS hT hTker hST).1
  exact h2.symm.trans h1

/-- Explicit formulas and range properties for the unique kernel-preserving self-adjoint factor
`T = (S.rangeKerProj hS).adjoint ∘L S` of a split operator `S` in `MemProjMulHermitian`. -/
theorem MemProjMulHermitian.adjoint_rangeKerProj_comp_properties {S : H →L[ℂ] H}
    (hmem : MemProjMulHermitian S) (hS : S.IsSplitOperator) :
    let T := (S.rangeKerProj hS).adjoint ∘L S
    IsSelfAdjoint T ∧ T.ker = S.ker ∧ S = rangeProj S ∘L T ∧
      T = (S + S.adjoint - rangeProj S ∘L S.adjoint) ∘L S.rangeKerProj hS ∧
      T.range = S.adjoint.range ∧ IsClosed (T.range : Set H) ∧
      rangeProj T = rangeProj S.adjoint := by
  dsimp only
  obtain ⟨B, hB, hBker, hSB⟩ :=
    (hmem.exists_ker_eq_iff_isSplitOperator hS.isClosed_range).mpr hS
  obtain ⟨hQaS, halt, hBrange, hBcl, hrpB⟩ :=
    adjoint_rangeKerProj_comp_eq_of_selfAdjoint_factor hS hB hBker hSB
  rw [hQaS]
  exact ⟨hB, hBker, hSB, halt.symm, hBrange, hBcl, hrpB⟩

private lemma moorePenrose_rangeProj_comp_adjoint_of_isSplitOperator {S : H →L[ℂ] H}
    (hS : S.IsSplitOperator)
    (hcl : IsClosed ((rangeProj S ∘L rangeProj S.adjoint).range : Set H)) :
    (rangeProj S ∘L rangeProj S.adjoint).moorePenrose hcl = (S.rangeKerProj hS).adjoint := by
  let Q := S.rangeKerProj hS
  have hQ : IsIdempotentElem Q := S.isIdempotentElem_rangeKerProj hS
  have : Q.range.HasOrthogonalProjection :=
    ContinuousLinearMap.hasOrthogonalProjection_range_of_isIdempotentElem hQ
  have : S.range.HasOrthogonalProjection := hS.hasOrthogonalProjection_range
  have hrp_ran : Q.range.starProjection = rangeProj S := by
    rw [rangeProj_eq_starProjection_of_hasOrthogonalProjection hS.isClosed_range]
    exact starProjection_congr_h (S.range_rangeKerProj hS)
  have hrp_ker : Q.kerᗮ.starProjection = rangeProj S.adjoint := by
    rw [rangeProj_adjoint_eq_starProjection_ker_orthogonal]
    exact starProjection_congr_h (congrArg Submodule.orthogonal (S.ker_rangeKerProj hS))
  have hclQ :=
    ContinuousLinearMap.isClosed_range_starProjection_comp_starProjection_of_isIdempotentElem hQ
  have hcongr : (rangeProj S ∘L rangeProj S.adjoint).moorePenrose hcl =
      (Q.range.starProjection ∘L Q.kerᗮ.starProjection).moorePenrose hclQ := by
    congr 1
    rw [hrp_ran, hrp_ker]
  rw [hcongr,
    ContinuousLinearMap.moorePenrose_starProjection_range_comp_ker_orthogonal_of_isIdempotentElem
      hQ]

/-- If `S` has closed range and factors as `S = rangeProj S ∘L T` for a closed-range self-adjoint
operator `T` with `T.ker = S.ker`, then `S = (rangeProj S ∘L rangeProj T) -
(rangeProj S ∘L projSplittingRest T)` is a proper splitting of `S`. -/
theorem isProperSplitting_induced_rangeProj_comp {S T : H →L[ℂ] H}
    (hclS : IsClosed (S.range : Set H)) (hsaT : IsSelfAdjoint T) (hker : T.ker = S.ker)
    (hclT : IsClosed (T.range : Set H)) (hST : S = rangeProj S ∘L T) :
    IsProperSplitting S (rangeProj S ∘L rangeProj T) (rangeProj S ∘L projSplittingRest T) := by
  have hmem : MemProjMulHermitian S :=
    (memProjMulHermitian_iff S).mpr ⟨rangeProj S, T, isStarProjection_rangeProj S, hsaT, hST⟩
  have hS : S.IsSplitOperator :=
    (hmem.exists_ker_eq_iff_isSplitOperator hclS).mp ⟨T, hsaT, hker, hST⟩
  have hT_adj : T.adjoint = T := adjoint_eq_of_isSelfAdjoint hsaT
  have hT_orth : T.ker = T.rangeᗮ := by simpa only [hT_adj] using T.orthogonal_range.symm
  rw [isProperSplitting_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [← ContinuousLinearMap.comp_sub, projSplittingRest_def, sub_sub_cancel]
    exact hST
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      have hx : rangeProj T x ∈ T.range := by
        rw [← range_rangeProj_of_isClosed_range hclT]
        exact ⟨x, rfl⟩
      rcases hx with ⟨z, hz⟩
      have hz' : T z = rangeProj T x := hz
      refine ⟨z, ?_⟩
      change S z = rangeProj S (rangeProj T x)
      rw [← hz']
      exact DFunLike.congr_fun hST z
    · rintro _ ⟨x, rfl⟩
      refine ⟨T x, ?_⟩
      change rangeProj S (rangeProj T (T x)) = S x
      have hPTx : rangeProj T (T x) = T x := rangeProj_apply_of_mem_range_h ⟨x, rfl⟩
      rw [hPTx]
      exact (DFunLike.congr_fun hST x).symm
  · ext x
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hPT_ran : rangeProj T x ∈ T.range := by
        rw [← range_rangeProj_of_isClosed_range hclT]
        exact ⟨x, rfl⟩
      have hPT_kerS_orth : rangeProj T x ∈ S.kerᗮ := by
        rw [← hker, hT_orth, Submodule.orthogonal_orthogonal_eq_closure,
          hclT.submodule_topologicalClosure_eq]
        exact hPT_ran
      have hPT_ranS_orth : rangeProj T x ∈ S.rangeᗮ := by
        rw [← ker_rangeProj_of_isClosed_range hclS]
        exact LinearMap.mem_ker.mpr hx
      have hPT_zero : rangeProj T x = 0 := by
        have hsum_top : S.range ⊔ S.ker = ⊤ := ((S.isSplitOperator_iff).mp hS).sup_eq_top
        have hu : rangeProj T x ∈ S.range ⊔ S.ker := hsum_top ▸ Submodule.mem_top
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hu
        have ha0 : ⟪a, rangeProj T x⟫_ℂ = 0 := hPT_ranS_orth a ha
        have hb0 : ⟪b, rangeProj T x⟫_ℂ = 0 := hPT_kerS_orth b hb
        have hself : ⟪rangeProj T x, rangeProj T x⟫_ℂ = 0 := by
          conv_lhs => lhs; rw [← hab]
          rw [inner_add_left, ha0, hb0, add_zero]
        exact inner_self_eq_zero.mp hself
      have hx_kerT : x ∈ T.ker := by
        rw [hT_orth, ← ker_rangeProj_of_isClosed_range hclT]
        exact LinearMap.mem_ker.mpr hPT_zero
      exact LinearMap.mem_ker.mp (hker ▸ hx_kerT)
    · have hxT : x ∈ (rangeProj T).ker := by
        rw [ker_rangeProj_of_isClosed_range hclT, ← hT_orth, hker]
        exact LinearMap.mem_ker.mpr hx
      have hxT0 : rangeProj T x = 0 := LinearMap.mem_ker.mp hxT
      change rangeProj S (rangeProj T x) = 0
      rw [hxT0, map_zero]

/-- Under the hypotheses of `isProperSplitting_induced_rangeProj_comp`, the iteration operator of
`S = (rangeProj S ∘L rangeProj T) - (rangeProj S ∘L projSplittingRest T)` equals `rangeProj T - T`
and its spectral radius equals `‖rangeProj T - T‖ = opSpectralRadius (rangeProj T ∘L
projSplittingRest T)`. -/
theorem opSpectralRadius_induced_rangeProj_comp_eq {S T : H →L[ℂ] H}
    (hclS : IsClosed (S.range : Set H)) (hsaT : IsSelfAdjoint T) (hker : T.ker = S.ker)
    (hclT : IsClosed (T.range : Set H)) (hST : S = rangeProj S ∘L T) :
    let hsplit := isProperSplitting_induced_rangeProj_comp hclS hsaT hker hclT hST
    (rangeProj S ∘L rangeProj T).moorePenrose (hsplit.isClosed_range hclS) ∘L
        (rangeProj S ∘L projSplittingRest T) = rangeProj T - T ∧
      opSpectralRadius ((rangeProj S ∘L rangeProj T).moorePenrose (hsplit.isClosed_range hclS) ∘L
        (rangeProj S ∘L projSplittingRest T)) =
        opSpectralRadius (rangeProj T ∘L projSplittingRest T) := by
  dsimp only
  let hsplit := isProperSplitting_induced_rangeProj_comp hclS hsaT hker hclT hST
  have hmem : MemProjMulHermitian S :=
    (memProjMulHermitian_iff S).mpr ⟨rangeProj S, T, isStarProjection_rangeProj S, hsaT, hST⟩
  have hS : S.IsSplitOperator :=
    (hmem.exists_ker_eq_iff_isSplitOperator hclS).mp ⟨T, hsaT, hker, hST⟩
  obtain ⟨hQaS, -, -, -, hrpT⟩ :=
    adjoint_rangeKerProj_comp_eq_of_selfAdjoint_factor hS hsaT hker hST
  let Q := S.rangeKerProj hS
  have hclU' : IsClosed ((rangeProj S ∘L rangeProj S.adjoint).range : Set H) := by
    rw [← hrpT]
    exact hsplit.isClosed_range hclS
  have hmpU : (rangeProj S ∘L rangeProj T).moorePenrose (hsplit.isClosed_range hclS) =
      Q.adjoint := by
    have hcongr : (rangeProj S ∘L rangeProj T).moorePenrose (hsplit.isClosed_range hclS) =
        (rangeProj S ∘L rangeProj S.adjoint).moorePenrose hclU' := by congr 1; rw [hrpT]
    rw [hcongr, moorePenrose_rangeProj_comp_adjoint_of_isSplitOperator hS hclU']
  have hPQ : rangeProj S ∘L Q = Q :=
    ContinuousLinearMap.ext fun x ↦
      rangeProj_apply_of_mem_range_h (S.rangeKerProj_apply_mem_range hS x)
  have hQaP : Q.adjoint ∘L rangeProj S = Q.adjoint := by
    have hadj := congrArg ContinuousLinearMap.adjoint hPQ
    rwa [ContinuousLinearMap.adjoint_comp, adjoint_rangeProj] at hadj
  have hPSadj_Q : rangeProj S.adjoint ∘L Q = rangeProj S.adjoint := by
    rw [← moorePenrose_comp_eq_rangeProj_adjoint hclS, ContinuousLinearMap.comp_assoc,
      S.comp_rangeKerProj hS]
  have hQa_PT : Q.adjoint ∘L rangeProj T = rangeProj T := by
    rw [hrpT]
    have hadj := congrArg ContinuousLinearMap.adjoint hPSadj_Q
    rwa [ContinuousLinearMap.adjoint_comp, adjoint_rangeProj] at hadj
  have hid : (rangeProj S ∘L rangeProj T).moorePenrose (hsplit.isClosed_range hclS) ∘L
      (rangeProj S ∘L projSplittingRest T) = rangeProj T - T := calc
    (rangeProj S ∘L rangeProj T).moorePenrose (hsplit.isClosed_range hclS) ∘L
        (rangeProj S ∘L projSplittingRest T)
        = (Q.adjoint ∘L rangeProj S) ∘L (rangeProj T - T) := by
          rw [hmpU, projSplittingRest_def, ← ContinuousLinearMap.comp_assoc]
    _ = Q.adjoint ∘L rangeProj T - Q.adjoint ∘L T := by rw [hQaP, ContinuousLinearMap.comp_sub]
    _ = rangeProj T - T := by rw [hQa_PT, ← hQaP, ContinuousLinearMap.comp_assoc, ← hST, hQaS]
  refine ⟨hid, ?_⟩
  rw [hid, rangeProj_comp_projSplittingRest_eq]

/-- Under the hypotheses of `isProperSplitting_induced_rangeProj_comp`, the projection proper
splitting of `T` converges if and only if the induced proper splitting
`S = (rangeProj S ∘L rangeProj T) - (rangeProj S ∘L projSplittingRest T)` converges. -/
theorem projSplittingConverges_iff_induced_rangeProj_comp {S T : H →L[ℂ] H}
    (hclS : IsClosed (S.range : Set H)) (hsaT : IsSelfAdjoint T) (hker : T.ker = S.ker)
    (hclT : IsClosed (T.range : Set H)) (hST : S = rangeProj S ∘L T) :
    ProjSplittingConverges T hsaT hclT ↔
      ProperSplittingConverges S (rangeProj S ∘L rangeProj T) (rangeProj S ∘L projSplittingRest T)
        hclS (isProperSplitting_induced_rangeProj_comp hclS hsaT hker hclT hST) := by
  rw [projSplittingConverges_iff, properSplittingConverges_iff,
    (opSpectralRadius_induced_rangeProj_comp_eq hclS hsaT hker hclT hST).2]

/-- For any split operator `S` in `MemProjMulHermitian`,
`S = (rangeProj S ∘L rangeProj S.adjoint) - (rangeProj S ∘L rangeProj S.adjoint - S)` is a proper
splitting of `S`. -/
theorem isProperSplitting_rangeProj_comp_adjoint {S : H →L[ℂ] H}
    (hmem : MemProjMulHermitian S) (hS : S.IsSplitOperator) :
    IsProperSplitting S (rangeProj S ∘L rangeProj S.adjoint)
      (rangeProj S ∘L rangeProj S.adjoint - S) := by
  obtain ⟨hsaT, hker, hST, -, -, hclT, hrpT⟩ := hmem.adjoint_rangeKerProj_comp_properties hS
  have hsplit := isProperSplitting_induced_rangeProj_comp hS.isClosed_range hsaT hker hclT hST
  have hrest : rangeProj S ∘L projSplittingRest ((S.rangeKerProj hS).adjoint ∘L S) =
      rangeProj S ∘L rangeProj S.adjoint - S := by
    rw [projSplittingRest_def, ContinuousLinearMap.comp_sub, hrpT, ← hST]
  rwa [hrpT, hrest] at hsplit

/-- For a split operator `S` in `MemProjMulHermitian`, the proper splitting
`S = (rangeProj S ∘L rangeProj S.adjoint) - (rangeProj S ∘L rangeProj S.adjoint - S)` converges if
and only if `‖rangeProj S.adjoint - (S.rangeKerProj hS).adjoint ∘L S‖ < 1`. -/
theorem properSplittingConverges_rangeProj_comp_adjoint_iff {S : H →L[ℂ] H}
    (hmem : MemProjMulHermitian S) (hS : S.IsSplitOperator) :
    ProperSplittingConverges S (rangeProj S ∘L rangeProj S.adjoint)
      (rangeProj S ∘L rangeProj S.adjoint - S) hS.isClosed_range
      (isProperSplitting_rangeProj_comp_adjoint hmem hS) ↔
      ‖rangeProj S.adjoint - (S.rangeKerProj hS).adjoint ∘L S‖ < 1 := by
  let T := (S.rangeKerProj hS).adjoint ∘L S
  obtain ⟨hsaT, hker, hST, -, -, hclT, hrpT⟩ := hmem.adjoint_rangeKerProj_comp_properties hS
  have hrest : rangeProj S ∘L projSplittingRest T = rangeProj S ∘L rangeProj S.adjoint - S := by
    rw [projSplittingRest_def, ContinuousLinearMap.comp_sub, hrpT, ← hST]
  have hmp : (rangeProj S ∘L rangeProj S.adjoint).moorePenrose
      ((isProperSplitting_rangeProj_comp_adjoint hmem hS).isClosed_range hS.isClosed_range) =
      (rangeProj S ∘L rangeProj T).moorePenrose
      ((isProperSplitting_induced_rangeProj_comp hS.isClosed_range hsaT hker hclT
        hST).isClosed_range hS.isClosed_range) := by congr 1; rw [hrpT]
  have hop_eq :
      (rangeProj S ∘L rangeProj S.adjoint).moorePenrose
        ((isProperSplitting_rangeProj_comp_adjoint hmem hS).isClosed_range hS.isClosed_range) ∘L
        (rangeProj S ∘L rangeProj S.adjoint - S) =
      (rangeProj S ∘L rangeProj T).moorePenrose
        ((isProperSplitting_induced_rangeProj_comp hS.isClosed_range hsaT hker hclT
          hST).isClosed_range hS.isClosed_range) ∘L
        (rangeProj S ∘L projSplittingRest T) :=
    congrArg₂ ContinuousLinearMap.comp hmp hrest.symm
  let hsplitT := isProperSplitting_induced_rangeProj_comp hS.isClosed_range hsaT hker hclT hST
  rw [properSplittingConverges_iff, hop_eq,
    ← properSplittingConverges_iff S _ _ hS.isClosed_range hsplitT,
    ← projSplittingConverges_iff_induced_rangeProj_comp hS.isClosed_range hsaT hker hclT hST,
    projSplittingConverges_iff_opNorm_sub_lt_one hsaT hclT, hrpT]

/-! ### 6. Induced proper splittings in `𝒫 · ℒ^+` and strict inequality witness -/

/-- Every closed-range operator `S` in `MemProjMulPositive` admits a closed-range positive factor
`T` (`0 ≤ T`) with `T.ker = S.ker` and `S = rangeProj S ∘L T` whose projection proper splitting
induces a proper splitting of `S` with equivalent convergence. -/
theorem MemProjMulPositive.exists_nonneg_ker_eq_and_induced_splitting {S : H →L[ℂ] H}
    (hpos : MemProjMulPositive S) (hclS : IsClosed (S.range : Set H)) :
    ∃ (T : H →L[ℂ] H) (hT0 : 0 ≤ T) (hker : T.ker = S.ker) (hclT : IsClosed (T.range : Set H))
      (hST : S = rangeProj S ∘L T),
      (ProjSplittingConverges T (IsSelfAdjoint.of_nonneg hT0) hclT ↔
        ProperSplittingConverges S (rangeProj S ∘L rangeProj T)
          (rangeProj S ∘L projSplittingRest T) hclS
          (isProperSplitting_induced_rangeProj_comp hclS (IsSelfAdjoint.of_nonneg hT0) hker hclT
            hST)) := by
  obtain ⟨hS, hSP_nonneg⟩ := (memProjMulPositive_iff_isSplitOperator_and_nonneg hclS).mp hpos
  let Q := S.rangeKerProj hS
  let T := Q.adjoint ∘L S
  obtain ⟨-, hker, hST, -, -, hclT, -⟩ :=
    hpos.memProjMulHermitian.adjoint_rangeKerProj_comp_properties hS
  have hPQ : rangeProj S ∘L Q = Q :=
    ContinuousLinearMap.ext fun x ↦
      rangeProj_apply_of_mem_range_h (S.rangeKerProj_apply_mem_range hS x)
  have hSP_Q : (S ∘L rangeProj S) ∘L Q = S := by
    rw [ContinuousLinearMap.comp_assoc, hPQ, S.comp_rangeKerProj hS]
  have hT_eq : T = Q.adjoint ∘L (S ∘L rangeProj S) ∘L Q := by
    dsimp [T]; conv_lhs => rhs; rw [← hSP_Q]
  have hT0 : 0 ≤ T := by
    rw [hT_eq]
    have hconj := ContinuousLinearMap.conj_le_conj_of_le hSP_nonneg Q
    simpa only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp] using hconj
  exact ⟨T, hT0, hker, hclT, hST,
    projSplittingConverges_iff_induced_rangeProj_comp hclS (IsSelfAdjoint.of_nonneg hT0) hker hclT
      hST⟩

/-- If `S` has closed range and factors as `S = rangeProj S ∘L T` for a closed-range positive
contraction `T` (`0 ≤ T`, `‖T‖ ≤ 1`) with `T.ker = S.ker`, then the proper splitting of `S`
induced by the projection proper splitting of `T` has spectral radius at most that of the polar
proper splitting of `S`. -/
theorem opSpectralRadius_induced_rangeProj_comp_le_polarSplitting {S T : H →L[ℂ] H}
    (hclS : IsClosed (S.range : Set H)) (hT0 : 0 ≤ T) (hTnorm : ‖T‖ ≤ 1) (hker : T.ker = S.ker)
    (hclT : IsClosed (T.range : Set H)) (hST : S = rangeProj S ∘L T) :
    let hsplit :=
      isProperSplitting_induced_rangeProj_comp hclS (IsSelfAdjoint.of_nonneg hT0) hker hclT hST
    opSpectralRadius ((rangeProj S ∘L rangeProj T).moorePenrose (hsplit.isClosed_range hclS) ∘L
        (rangeProj S ∘L projSplittingRest T)) ≤
      opSpectralRadius (S.polarFactor.adjoint ∘L polarSplittingRest S) := by
  dsimp only
  have hsaT : IsSelfAdjoint T := IsSelfAdjoint.of_nonneg hT0
  have hT_adj : T.adjoint = T := adjoint_eq_of_isSelfAdjoint hsaT
  have hmem : MemProjMulHermitian S :=
    (memProjMulHermitian_iff S).mpr ⟨rangeProj S, T, isStarProjection_rangeProj S, hsaT, hST⟩
  have hS : S.IsSplitOperator :=
    (hmem.exists_ker_eq_iff_isSplitOperator hclS).mp ⟨T, hsaT, hker, hST⟩
  obtain ⟨-, -, -, -, hrpT⟩ :=
    adjoint_rangeKerProj_comp_eq_of_selfAdjoint_factor hS hsaT hker hST
  rw [(opSpectralRadius_induced_rangeProj_comp_eq hclS hsaT hker hclT hST).2,
    opSpectralRadius_projSplitting_eq_opNorm hsaT, hrpT,
    adjoint_polarFactor_comp_polarSplittingRest,
    opSpectralRadius_eq_opNorm_of_isSelfAdjoint
      ((isSelfAdjoint_rangeProj S.adjoint).sub S.isSelfAdjoint_modulus)]
  have hT_le_one : T ≤ 1 := by
    have hmod : T.modulus = T := (ContinuousLinearMap.nonneg_iff_isPositive.mp hT0).modulus_eq
    rw [← hmod]; exact ContinuousLinearMap.modulus_le_one_of_norm_le_one hTnorm
  have hT_PT : T ∘L rangeProj T = T := self_comp_rangeProj_of_isSelfAdjoint hsaT
  have hT_le_PSadj : T ≤ rangeProj S.adjoint := by
    rw [← hrpT]
    have hconj := ContinuousLinearMap.conj_le_conj_of_le hT_le_one (rangeProj T)
    rwa [adjoint_rangeProj, one_comp_local, rangeProj_comp_rangeProj, hT_PT,
      rangeProj_comp_self] at hconj
  have hPS_le_one : rangeProj S ≤ 1 := by
    rw [← (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (isStarProjection_rangeProj S).nonneg).modulus_eq]
    exact ContinuousLinearMap.modulus_le_one_of_norm_le_one (opNorm_rangeProj_le_one S)
  have hGram_le : S.adjoint ∘L S ≤ T * T := by
    have hGram : S.adjoint ∘L S = T.adjoint ∘L rangeProj S ∘L T := calc
      S.adjoint ∘L S = (T.adjoint ∘L rangeProj S) ∘L (rangeProj S ∘L T) := by
        conv_lhs => rw [hST, ContinuousLinearMap.adjoint_comp, adjoint_rangeProj]
      _ = T.adjoint ∘L ((rangeProj S ∘L rangeProj S) ∘L T) := by
        simp only [ContinuousLinearMap.comp_assoc]
      _ = T.adjoint ∘L rangeProj S ∘L T := by rw [rangeProj_comp_rangeProj]
    rw [hGram, ContinuousLinearMap.mul_def]
    have hconj := ContinuousLinearMap.conj_le_conj_of_le hPS_le_one T
    simpa only [one_comp_local, hT_adj] using hconj
  have hmodS_le_T : S.modulus ≤ T := by
    have hsqrt := CFC.sqrt_le_sqrt (S.adjoint ∘L S) (T * T) hGram_le
    rwa [← S.modulus_eq_sqrt, CFC.sqrt_mul_self T hT0] at hsqrt
  exact ContinuousLinearMap.norm_le_norm_of_nonneg_le (sub_nonneg.mpr hT_le_PSadj)
    (sub_le_sub_left hmodS_le_T (rangeProj S.adjoint))

end HermitianSplittings

section StrictInequalityWitness

private abbrev E₂ := EuclideanSpace ℂ (Fin 2)

private lemma rangeProj_eq_of_isStarProjection_range_eq {A P : E₂ →L[ℂ] E₂}
    (hP : IsStarProjection P) (hr : P.range = A.range) :
    rangeProj A = P := by
  have hclA : IsClosed (A.range : Set E₂) := Submodule.isClosed_of_finiteDimensional _
  have h1 : rangeProj A ∘L P = P := ContinuousLinearMap.ext fun x ↦
    rangeProj_apply_of_mem_range_h (hr ▸ ⟨x, rfl⟩)
  have h2 : P ∘L rangeProj A = P := by
    have hPadj : P.adjoint = P := by
      rw [← ContinuousLinearMap.star_eq_adjoint, hP.isSelfAdjoint.star_eq]
    have hadj := congrArg ContinuousLinearMap.adjoint h1
    rwa [ContinuousLinearMap.adjoint_comp, adjoint_rangeProj, hPadj] at hadj
  have h3 : P ∘L rangeProj A = rangeProj A := ContinuousLinearMap.ext fun x ↦ by
    have hmem : rangeProj A x ∈ P.range := by
      rw [hr, ← range_rangeProj_of_isClosed_range hclA]
      exact ⟨x, rfl⟩
    rcases hmem with ⟨z, hz⟩
    have hz' : P z = rangeProj A x := hz
    rw [ContinuousLinearMap.comp_apply, ← hz']
    exact DFunLike.congr_fun hP.isIdempotentElem z
  exact h3.symm.trans h2

/-- Explicit `2 × 2` witness on `EuclideanSpace ℂ (Fin 2)` (`P_S = (1/2) [[1, 1], [1, 1]]`,
`T = [[1/4, 0], [0, 0]]`, `S = P_S ∘L T`) satisfying all hypotheses of
`opSpectralRadius_induced_rangeProj_comp_le_polarSplitting` with strict inequality
`3 / 4 < 1 - Real.sqrt 2 / 8`. -/
theorem induced_rangeProj_comp_lt_polarSplitting_finTwo_example :
    ∃ (S T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (hclS : IsClosed (S.range : Set (EuclideanSpace ℂ (Fin 2))))
      (hT0 : 0 ≤ T) (hker : T.ker = S.ker)
      (hclT : IsClosed (T.range : Set (EuclideanSpace ℂ (Fin 2))))
      (hST : S = rangeProj S ∘L T),
      (∀ x : EuclideanSpace ℂ (Fin 2),
        rangeProj S x 0 = (1 / 2 : ℂ) * x 0 + (1 / 2 : ℂ) * x 1 ∧
        rangeProj S x 1 = (1 / 2 : ℂ) * x 0 + (1 / 2 : ℂ) * x 1 ∧
        T x 0 = (1 / 4 : ℂ) * x 0 ∧ T x 1 = 0) ∧
      ‖T‖ ≤ 1 ∧ MemProjMulPositive S ∧
      opSpectralRadius
        ((rangeProj S ∘L rangeProj T).moorePenrose
          ((isProperSplitting_induced_rangeProj_comp hclS (IsSelfAdjoint.of_nonneg hT0) hker hclT
            hST).isClosed_range hclS) ∘L (rangeProj S ∘L projSplittingRest T)) = 3 / 4 ∧
      opSpectralRadius (S.polarFactor.adjoint ∘L polarSplittingRest S) = 1 - Real.sqrt 2 / 8 ∧
      opSpectralRadius
        ((rangeProj S ∘L rangeProj T).moorePenrose
          ((isProperSplitting_induced_rangeProj_comp hclS (IsSelfAdjoint.of_nonneg hT0) hker hclT
            hST).isClosed_range hclS) ∘L (rangeProj S ∘L projSplittingRest T)) <
        opSpectralRadius (S.polarFactor.adjoint ∘L polarSplittingRest S) := by
  let e₀ : E₂ := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  let e₁ : E₂ := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have he₀_1 : e₀ 1 = 0 := by simp [e₀]
  have he₁_0 : e₁ 0 = 0 := by simp [e₁]
  have he₁_1 : e₁ 1 = 1 := by simp [e₁]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_inner : ⟪e₀, e₀⟫_ℂ = 1 := by simp [e₀]
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt2_pos.ne'
  have hsqrt2_sq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    norm_cast; exact Real.mul_self_sqrt (by norm_num)
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hs_conj : starRingEnd ℂ s = s := Complex.conj_ofReal _
  have hs_sq : s * s = (1 / 2 : ℂ) := by
    dsimp [s]; push_cast; rw [← mul_inv, hsqrt2_sq, one_div]
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hsqrt2_pos.ne')
  let w : E₂ := s • (e₀ + e₁)
  have hw_0 : w 0 = s := by simp [w, he₀_0, he₁_0]
  have hw_1 : w 1 = s := by simp [w, he₀_1, he₁_1]
  have hw_ne : w ≠ 0 := fun h0 ↦ hs_ne (by simpa [hw_0] using congrArg (fun v : E₂ ↦ v 0) h0)
  have hw_inner_x (x : E₂) : ⟪w, x⟫_ℂ = s * (x 0 + x 1) := by
    dsimp [w]
    rw [inner_smul_left, inner_add_left, hs_conj, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_left]
    simp [mul_add]
  have hw_inner : ⟪w, w⟫_ℂ = 1 := by
    rw [hw_inner_x, hw_0, hw_1]
    calc s * (s + s) = (s * s) * 2 := by ring
      _ = 1 := by rw [hs_sq]; norm_num
  let P_S : E₂ →L[ℂ] E₂ := InnerProductSpace.rankOne ℂ w w
  let P_T : E₂ →L[ℂ] E₂ := InnerProductSpace.rankOne ℂ e₀ e₀
  let T : E₂ →L[ℂ] E₂ := (1 / 4 : ℂ) • P_T
  let S : E₂ →L[ℂ] E₂ := P_S ∘L T
  have hPS_apply (x : E₂) : P_S x = (s * (x 0 + x 1)) • w := by
    change ⟪w, x⟫_ℂ • w = _; rw [hw_inner_x]
  have hPS_coords (x : E₂) :
      P_S x 0 = (1 / 2 : ℂ) * x 0 + (1 / 2 : ℂ) * x 1 ∧
      P_S x 1 = (1 / 2 : ℂ) * x 0 + (1 / 2 : ℂ) * x 1 := by
    rw [hPS_apply]; simp only [PiLp.smul_apply, hw_0, hw_1, smul_eq_mul]
    have hmul : (s * (x 0 + x 1)) * s = (s * s) * (x 0 + x 1) := by ring
    rw [hmul, hs_sq]; exact ⟨by ring, by ring⟩
  have hPT_apply (x : E₂) : P_T x = (x 0) • e₀ := by
    change ⟪e₀, x⟫_ℂ • e₀ = _; rw [EuclideanSpace.inner_single_left]; simp
  have hT_apply (x : E₂) : T x = ((1 / 4 : ℂ) * x 0) • e₀ := by
    dsimp [T]; rw [smul_apply, hPT_apply, smul_smul]
  have hT_coords (x : E₂) : T x 0 = (1 / 4 : ℂ) * x 0 ∧ T x 1 = 0 := by
    rw [hT_apply]; simp [he₀_0, he₀_1]
  have hPS_star : IsStarProjection P_S :=
    ⟨ContinuousLinearMap.ext fun x ↦ by
        change ⟪w, ⟪w, x⟫_ℂ • w⟫_ℂ • w = ⟪w, x⟫_ℂ • w
        rw [inner_smul_right, hw_inner, mul_one],
      by rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
         exact InnerProductSpace.adjoint_rankOne w w⟩
  have hPT_star : IsStarProjection P_T :=
    ⟨ContinuousLinearMap.ext fun x ↦ by
        change ⟪e₀, ⟪e₀, x⟫_ℂ • e₀⟫_ℂ • e₀ = ⟪e₀, x⟫_ℂ • e₀
        rw [inner_smul_right, he₀_inner, mul_one],
      by rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
         exact InnerProductSpace.adjoint_rankOne e₀ e₀⟩
  have hPT_norm : ‖P_T‖ = 1 := by
    dsimp [P_T]; rw [InnerProductSpace.norm_rankOne, he₀_norm, mul_one]
  have hT0 : 0 ≤ T := by
    let R : E₂ →L[ℂ] E₂ := (1 / 2 : ℂ) • P_T
    have hsq : star R * R = T := by
      change star ((1 / 2 : ℂ) • P_T) * ((1 / 2 : ℂ) • P_T) = (1 / 4 : ℂ) • P_T
      rw [star_smul, hPT_star.isSelfAdjoint.star_eq, smul_mul_smul_comm,
        hPT_star.isIdempotentElem.eq]
      norm_num
    rw [← hsq]; exact star_mul_self_nonneg R
  have hTnorm : ‖T‖ ≤ 1 := by dsimp [T]; rw [norm_smul, hPT_norm]; norm_num
  have hS_apply (x : E₂) : S x = ((1 / 4 : ℂ) * s * x 0) • w := by
    change P_S (T x) = _
    rw [hT_apply, map_smul, hPS_apply, he₀_0, he₀_1, add_zero, smul_smul]; ring_nf
  have hPS_range : P_S.range = S.range := by
    refine le_antisymm ?_ (fun _ ⟨x, hx⟩ ↦ ⟨T x, hx⟩)
    rintro _ ⟨x, rfl⟩
    refine ⟨((4 : ℂ) * s⁻¹ * (s * (x 0 + x 1))) • e₀, ?_⟩
    change S (((4 : ℂ) * s⁻¹ * (s * (x 0 + x 1))) • e₀) = P_S x
    rw [hS_apply, hPS_apply]; simp only [PiLp.smul_apply, he₀_0, smul_eq_mul]
    congr 1; field_simp [hs_ne]
  have hPT_range : P_T.range = T.range := by
    refine le_antisymm (fun _ ⟨x, hx⟩ ↦ ⟨(4 : ℂ) • x, ?_⟩)
      (fun _ ⟨x, hx⟩ ↦ ⟨(1 / 4 : ℂ) • x, by rw [← hx, map_smul]; dsimp [T]⟩)
    rw [← hx]; change ((1 / 4 : ℂ) • P_T) ((4 : ℂ) • x) = P_T x
    rw [smul_apply, map_smul, smul_smul]; norm_num
  have hrpS : rangeProj S = P_S := rangeProj_eq_of_isStarProjection_range_eq hPS_star hPS_range
  have hrpT : rangeProj T = P_T := rangeProj_eq_of_isStarProjection_range_eq hPT_star hPT_range
  have hST : S = rangeProj S ∘L T := by rw [hrpS]
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simpa [he₀_0] using congrArg (fun v : E₂ ↦ v 0) h0
  have hc14_ne : (1 / 4 : ℂ) ≠ 0 := by norm_num
  have hker : T.ker = S.ker := by
    ext x
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hT_apply, hS_apply,
      smul_eq_zero, he₀_ne, hw_ne, or_false, mul_eq_zero, hc14_ne, hs_ne, false_or]
  have hclS : IsClosed (S.range : Set E₂) := Submodule.isClosed_of_finiteDimensional _
  have hclT : IsClosed (T.range : Set E₂) := Submodule.isClosed_of_finiteDimensional _
  have hmemS : MemProjMulPositive S :=
    (memProjMulPositive_iff S).mpr ⟨P_S, T, hPS_star, hT0, rfl⟩
  let c : ℝ := Real.sqrt 2 / 8
  have hc_pos : 0 ≤ c := by positivity
  have hc_cast : (c : ℂ) = (1 / 4 : ℂ) * s := by
    dsimp [c, s]; push_cast; field_simp [hsqrt2_ne]; rw [sq, hsqrt2_sq]; norm_num
  have hS_rankOne : S = (c : ℂ) • InnerProductSpace.rankOne ℂ w e₀ :=
    ContinuousLinearMap.ext fun x ↦ by
      rw [hS_apply, smul_apply, InnerProductSpace.rankOne_apply,
        EuclideanSpace.inner_single_left, map_one, one_mul, hc_cast]
      dsimp [w]; simp only [smul_smul]; congr 1; ring
  have hmodS : S.modulus = (c : ℂ) • P_T := by
    symm; rw [ContinuousLinearMap.eq_modulus_iff]
    have hnonneg : 0 ≤ (c : ℂ) • P_T := by
      let R : E₂ →L[ℂ] E₂ := (Real.sqrt c : ℂ) • P_T
      have hsq : star R * R = (c : ℂ) • P_T := by
        change star ((Real.sqrt c : ℂ) • P_T) * ((Real.sqrt c : ℂ) • P_T) = (c : ℂ) • P_T
        rw [star_smul, Complex.star_def, Complex.conj_ofReal, hPT_star.isSelfAdjoint.star_eq,
          smul_mul_smul_comm, hPT_star.isIdempotentElem.eq]
        congr 1; norm_cast; exact Real.mul_self_sqrt hc_pos
      rw [← hsq]; exact star_mul_self_nonneg R
    refine ⟨ContinuousLinearMap.nonneg_iff_isPositive.mp hnonneg, ?_⟩
    have hSadj : S.adjoint = (c : ℂ) • InnerProductSpace.rankOne ℂ e₀ w := by
      rw [hS_rankOne, map_smulₛₗ, Complex.conj_ofReal, InnerProductSpace.adjoint_rankOne]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [hSadj, hS_rankOne]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, InnerProductSpace.rankOne_apply,
      map_smul, hw_inner, he₀_inner, mul_one, P_T, smul_smul]
  have hsaT : IsSelfAdjoint T := IsSelfAdjoint.of_nonneg hT0
  have hS_split : S.IsSplitOperator :=
    ((memProjMulPositive_iff_isSplitOperator_and_nonneg hclS).mp hmemS).1
  have hrpSadj : rangeProj S.adjoint = P_T := by
    rw [← (adjoint_rangeKerProj_comp_eq_of_selfAdjoint_factor hS_split hsaT hker hST).2.2.2.2,
      hrpT]
  have hrho_ind :
      opSpectralRadius
        ((rangeProj S ∘L rangeProj T).moorePenrose
          ((isProperSplitting_induced_rangeProj_comp hclS hsaT hker hclT hST).isClosed_range
            hclS) ∘L (rangeProj S ∘L projSplittingRest T)) = 3 / 4 := by
    rw [(opSpectralRadius_induced_rangeProj_comp_eq hclS hsaT hker hclT hST).2,
      opSpectralRadius_projSplitting_eq_opNorm hsaT, hrpT]
    have hdiff : P_T - T = (3 / 4 : ℂ) • P_T := by
      dsimp [T]; nth_rw 1 [← one_smul ℂ P_T]; rw [← sub_smul]; norm_num
    rw [hdiff, norm_smul, hPT_norm, mul_one]; norm_num
  have hsqrt2_lt_two : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hrho_pol :
      opSpectralRadius (S.polarFactor.adjoint ∘L polarSplittingRest S) =
        1 - Real.sqrt 2 / 8 := by
    rw [adjoint_polarFactor_comp_polarSplittingRest,
      opSpectralRadius_eq_opNorm_of_isSelfAdjoint
        ((isSelfAdjoint_rangeProj S.adjoint).sub S.isSelfAdjoint_modulus),
      hrpSadj, hmodS]
    have hdiff : P_T - (c : ℂ) • P_T = ((1 - c : ℝ) : ℂ) • P_T := by
      push_cast; rw [sub_smul, one_smul]
    have h1c_nonneg : 0 ≤ 1 - c := by dsimp [c]; linarith
    rw [hdiff, norm_smul, hPT_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg h1c_nonneg]
  refine ⟨S, T, hclS, hT0, hker, hclT, hST, ?_, hTnorm, hmemS, hrho_ind, hrho_pol, ?_⟩
  · intro x; rw [hrpS]
    exact ⟨(hPS_coords x).1, (hPS_coords x).2, (hT_coords x).1, (hT_coords x).2⟩
  · rw [hrho_ind, hrho_pol]; linarith

end StrictInequalityWitness

/-! ### 7. Operator-order convergence inheritance -/

section OrderConvergenceInheritance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `S` is a split operator, `T` is a closed-range self-adjoint operator with `S.StarOrder T`,
and the projection proper splitting of `T` converges, then the `Q_S`-proper splitting of `S`
converges. -/
theorem qSplittingConverges_of_starOrder_projSplittingConverges {S T : H →L[ℂ] H}
    (hS : S.IsSplitOperator) (hsaT : IsSelfAdjoint T) (hT : IsClosed (T.range : Set H))
    (hST : S.StarOrder T) (hconv : ProjSplittingConverges T hsaT hT) :
    QSplittingConverges S hS := by
  rw [projSplittingConverges_iff_opNorm_sub_lt_one hsaT hT] at hconv
  have hnorm : ‖rangeProj T.adjoint ∘L (1 - T)‖ < 1 := by
    rwa [rangeProj_eq_of_isSelfAdjoint hsaT, ContinuousLinearMap.comp_sub, comp_one_local,
      rangeProj_comp_self]
  exact (qSplittingConverges_of_starOrder hS
    (ContinuousLinearMap.IsSelfAdjoint.isSplitOperator_of_isClosed_range hsaT hT) hnorm hST).2

/-- If `S` is a split operator, `T` is a closed-range self-adjoint operator with `S.SharpOrder T`,
and the projection proper splitting of `T` converges, then the `Q_S`-proper splitting of `S`
converges. -/
theorem qSplittingConverges_of_sharpOrder_projSplittingConverges {S T : H →L[ℂ] H}
    (hS : S.IsSplitOperator) (hsaT : IsSelfAdjoint T) (hT : IsClosed (T.range : Set H))
    (hST : S.SharpOrder T) (hconv : ProjSplittingConverges T hsaT hT) :
    QSplittingConverges S hS := by
  rw [projSplittingConverges_iff_opNorm_sub_lt_one hsaT hT] at hconv
  have hnorm : ‖rangeProj T.adjoint ∘L (1 - T)‖ < 1 := by
    rwa [rangeProj_eq_of_isSelfAdjoint hsaT, ContinuousLinearMap.comp_sub, comp_one_local,
      rangeProj_comp_self]
  exact (qSplittingConverges_of_sharpOrder hS
    (ContinuousLinearMap.IsSelfAdjoint.isSplitOperator_of_isClosed_range hsaT hT) hnorm hST).2

/-- If `S` is a split operator, `T` is a closed-range self-adjoint operator with
`S.adjoint.range ≤ T.range`, and `S.adjoint = Q ∘L T` for a bounded idempotent `Q` with
`Q.range = S.adjoint.range` satisfying `‖Q‖ * ‖rangeProj T - T‖ < 1`, then the `Q_S`-proper
splitting of `S` converges. -/
theorem qSplittingConverges_of_adjoint_eq_idempotent_comp_mul_lt_one {S T Q : H →L[ℂ] H}
    (hS : S.IsSplitOperator) (hsaT : IsSelfAdjoint T) (hT : IsClosed (T.range : Set H))
    (hrange : S.adjoint.range ≤ T.range) (hQ : IsIdempotentElem Q)
    (hQrange : Q.range = S.adjoint.range) (hSadj : S.adjoint = Q ∘L T)
    (hbound : ‖Q‖ * ‖rangeProj T - T‖ < 1) :
    QSplittingConverges S hS := by
  apply qSplittingConverges_of_opNorm_lt_one hS
  have hSadj_cl : IsClosed (S.adjoint.range : Set H) :=
    S.isClosed_range_adjoint_of_isClosed_range hS.isClosed_range
  have hPSa_range : (rangeProj S.adjoint).range = S.adjoint.range :=
    range_rangeProj_of_isClosed_range hSadj_cl
  have hQ_PSa : Q ∘L rangeProj S.adjoint = rangeProj S.adjoint := by
    ext x
    have hmem : rangeProj S.adjoint x ∈ Q.range := by rw [hQrange, ← hPSa_range]; exact ⟨x, rfl⟩
    rcases hmem with ⟨z, hz⟩
    change Q (rangeProj S.adjoint x) = rangeProj S.adjoint x
    rw [← hz]; exact DFunLike.congr_fun hQ z
  have hPT_PSa : rangeProj T ∘L rangeProj S.adjoint = rangeProj S.adjoint := by
    ext x
    have hmem : rangeProj S.adjoint x ∈ T.range := hrange (hPSa_range ▸ ⟨x, rfl⟩)
    rw [ContinuousLinearMap.comp_apply, rangeProj_def]
    exact Submodule.starProjection_eq_self_iff.mpr
      (hT.submodule_topologicalClosure_eq.symm ▸ hmem)
  have h1T_PT : (1 - T) ∘L rangeProj T = rangeProj T - T := by
    rw [ContinuousLinearMap.sub_comp, one_comp_local, self_comp_rangeProj_of_isSelfAdjoint hsaT]
  have hadj_eq : (rangeProj S.adjoint ∘L (1 - S)).adjoint =
      Q ∘L ((rangeProj T - T) ∘L rangeProj S.adjoint) := by
    calc
      (rangeProj S.adjoint ∘L (1 - S)).adjoint
          = (1 - S.adjoint) ∘L rangeProj S.adjoint := by
            rw [ContinuousLinearMap.adjoint_comp, map_sub, ContinuousLinearMap.adjoint_one,
              adjoint_rangeProj]
      _ = rangeProj S.adjoint - S.adjoint ∘L rangeProj S.adjoint := by
            rw [ContinuousLinearMap.sub_comp, one_comp_local]
      _ = Q ∘L rangeProj S.adjoint - Q ∘L (T ∘L rangeProj S.adjoint) := by
            conv_lhs => lhs; rw [← hQ_PSa]
            conv_lhs => rhs; lhs; rw [hSadj]
            rw [ContinuousLinearMap.comp_assoc]
      _ = Q ∘L ((1 - T) ∘L (rangeProj T ∘L rangeProj S.adjoint)) := by
            rw [← ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, one_comp_local,
              hPT_PSa]
      _ = Q ∘L ((rangeProj T - T) ∘L rangeProj S.adjoint) := by
            rw [← ContinuousLinearMap.comp_assoc (1 - T), h1T_PT]
  have hnorm_eq : ‖rangeProj S.adjoint ∘L (1 - S)‖ =
      ‖Q ∘L ((rangeProj T - T) ∘L rangeProj S.adjoint)‖ := by
    rw [← ContinuousLinearMap.adjoint.norm_map (rangeProj S.adjoint ∘L (1 - S)), hadj_eq]
  rw [hnorm_eq]
  have hle1 : ‖Q ∘L ((rangeProj T - T) ∘L rangeProj S.adjoint)‖ ≤
      ‖Q‖ * (‖rangeProj T - T‖ * ‖rangeProj S.adjoint‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
  have hle2 : ‖Q‖ * (‖rangeProj T - T‖ * ‖rangeProj S.adjoint‖) ≤ ‖Q‖ * ‖rangeProj T - T‖ := by
    have hstep : ‖rangeProj T - T‖ * ‖rangeProj S.adjoint‖ ≤ ‖rangeProj T - T‖ * 1 :=
      mul_le_mul_of_nonneg_left (opNorm_rangeProj_le_one S.adjoint) (norm_nonneg _)
    nlinarith [norm_nonneg Q]
  exact (hle1.trans hle2).trans_lt hbound

/-- Guarded reciprocal-bound form of `qSplittingConverges_of_adjoint_eq_idempotent_comp_mul_lt_one`
under `0 < ‖rangeProj T - T‖` and `‖Q‖ < 1 / ‖rangeProj T - T‖`. -/
theorem qSplittingConverges_of_adjoint_eq_idempotent_comp_lt_one_div {S T Q : H →L[ℂ] H}
    (hS : S.IsSplitOperator) (hsaT : IsSelfAdjoint T) (hT : IsClosed (T.range : Set H))
    (hrange : S.adjoint.range ≤ T.range) (hQ : IsIdempotentElem Q)
    (hQrange : Q.range = S.adjoint.range) (hSadj : S.adjoint = Q ∘L T)
    (hpos : 0 < ‖rangeProj T - T‖) (hbound : ‖Q‖ < 1 / ‖rangeProj T - T‖) :
    QSplittingConverges S hS :=
  qSplittingConverges_of_adjoint_eq_idempotent_comp_mul_lt_one hS hsaT hT hrange hQ hQrange hSadj
    ((lt_div_iff₀ hpos).mp hbound)

/-- For a split operator `S` and a self-adjoint operator `T`, `S.MinusOrder T` holds if and only if
there exist bounded idempotents `Q₁, Q₂` with `Q₁.range = S.range` and `Q₂.range = S.adjoint.range`
such that `S = Q₁ ∘L T` and `S.adjoint = Q₂ ∘L T`. -/
theorem minusOrder_iff_exists_idempotent_comp_of_isSplitOperator_isSelfAdjoint {S T : H →L[ℂ] H}
    (hS : S.IsSplitOperator) (hsaT : IsSelfAdjoint T) :
    S.MinusOrder T ↔
      ∃ Q₁ Q₂ : H →L[ℂ] H,
        IsIdempotentElem Q₁ ∧ Q₁.range = S.range ∧
          IsIdempotentElem Q₂ ∧ Q₂.range = S.adjoint.range ∧
          S = Q₁ ∘L T ∧ S.adjoint = Q₂ ∘L T := by
  have hSadj_cl : IsClosed (S.adjoint.range : Set H) :=
    S.isClosed_range_adjoint_of_isClosed_range hS.isClosed_range
  rw [minusOrder_iff_exists_idempotent_range_closure,
    hS.isClosed_range.submodule_topologicalClosure_eq,
    hSadj_cl.submodule_topologicalClosure_eq, adjoint_eq_of_isSelfAdjoint hsaT]

/-- Minus-order extension of `Q_S`-splitting convergence inheritance: if `S` is a split operator,
`T` is a closed-range self-adjoint operator with `S.MinusOrder T`, and `Q₂` is a bounded idempotent
with `Q₂.range = S.adjoint.range`, `S.adjoint = Q₂ ∘L T`, and `‖Q₂‖ * ‖rangeProj T - T‖ < 1`, then
the `Q_S`-proper splitting of `S` converges. -/
theorem qSplittingConverges_of_minusOrder_mul_lt_one {S T Q₂ : H →L[ℂ] H}
    (hS : S.IsSplitOperator) (hsaT : IsSelfAdjoint T) (hT : IsClosed (T.range : Set H))
    (hST : S.MinusOrder T) (hQ₂ : IsIdempotentElem Q₂)
    (hQ₂range : Q₂.range = S.adjoint.range) (hSadj : S.adjoint = Q₂ ∘L T)
    (hbound : ‖Q₂‖ * ‖rangeProj T - T‖ < 1) :
    QSplittingConverges S hS := by
  have hrange : S.adjoint.range ≤ T.range := by
    simpa only [adjoint_eq_of_isSelfAdjoint hsaT] using hST.range_adjoint_le
  exact qSplittingConverges_of_adjoint_eq_idempotent_comp_mul_lt_one hS hsaT hT hrange hQ₂
    hQ₂range hSadj hbound

/-- Guarded reciprocal-bound form of `qSplittingConverges_of_minusOrder_mul_lt_one` under
`0 < ‖rangeProj T - T‖` and `‖Q₂‖ < 1 / ‖rangeProj T - T‖`. -/
theorem qSplittingConverges_of_minusOrder_lt_one_div {S T Q₂ : H →L[ℂ] H}
    (hS : S.IsSplitOperator) (hsaT : IsSelfAdjoint T) (hT : IsClosed (T.range : Set H))
    (hST : S.MinusOrder T) (hQ₂ : IsIdempotentElem Q₂)
    (hQ₂range : Q₂.range = S.adjoint.range) (hSadj : S.adjoint = Q₂ ∘L T)
    (hpos : 0 < ‖rangeProj T - T‖) (hbound : ‖Q₂‖ < 1 / ‖rangeProj T - T‖) :
    QSplittingConverges S hS :=
  qSplittingConverges_of_minusOrder_mul_lt_one hS hsaT hT hST hQ₂ hQ₂range hSadj
    ((lt_div_iff₀ hpos).mp hbound)

/-- For closed-range self-adjoint operators `S, T` satisfying `S.StarOrder T`, the spectral radius
of the MP-proper splitting iteration operator of `S` is at most that of `T`. -/
theorem opSpectralRadius_mpSplitting_le_of_starOrder {S T : H →L[ℂ] H}
    (hsaS : IsSelfAdjoint S) (hsaT : IsSelfAdjoint T)
    (hS : IsClosed (S.range : Set H)) (hT : IsClosed (T.range : Set H))
    (hST : S.StarOrder T) :
    opSpectralRadius (S ∘L mpSplittingRest S hS) ≤
      opSpectralRadius (T ∘L mpSplittingRest T hT) := by
  rw [opSpectralRadius_mpSplitting_eq_opNorm hsaS hS,
    opSpectralRadius_mpSplitting_eq_opNorm hsaT hT]
  obtain ⟨hS_left, hS_right_adj⟩ := (starOrder_iff_rangeProj S T).mp hST
  have hS_right : S = T ∘L rangeProj S := by
    have hadj : S.adjoint = rangeProj S ∘L T := by
      simpa only [rangeProj_eq_of_isSelfAdjoint hsaS, adjoint_eq_of_isSelfAdjoint hsaT] using
        hS_right_adj
    simpa only [adjoint_eq_of_isSelfAdjoint hsaS, ContinuousLinearMap.adjoint_comp,
      adjoint_rangeProj, adjoint_eq_of_isSelfAdjoint hsaT] using
      congrArg ContinuousLinearMap.adjoint hadj
  have hS2 : S ^ 2 = rangeProj S ∘L (T ^ 2) ∘L rangeProj S := by
    calc
      S ^ 2 = (rangeProj S ∘L T) ∘L (T ∘L rangeProj S) := by
        rw [sq, ContinuousLinearMap.mul_def]
        conv_lhs => lhs; rw [hS_left]
        conv_lhs => rhs; rw [hS_right]
      _ = rangeProj S ∘L (T ^ 2) ∘L rangeProj S := by
        rw [sq, ContinuousLinearMap.mul_def]
        simp only [ContinuousLinearMap.comp_assoc]
  have hPT_T2 : rangeProj T ∘L (T ^ 2) = T ^ 2 := by
    rw [sq, ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc, rangeProj_comp_self]
  have habsorb : rangeProj S ∘L rangeProj T = rangeProj S :=
    rangeProj_comp_of_range_le_local hST.range_le
  have hid : rangeProj S - S ^ 2 =
      rangeProj S ∘L ((rangeProj T - T ^ 2) ∘L rangeProj S) := by
    calc
      rangeProj S - S ^ 2
          = (rangeProj S ∘L rangeProj T) ∘L rangeProj S -
              (rangeProj S ∘L rangeProj T) ∘L ((T ^ 2) ∘L rangeProj S) := by
            rw [habsorb, rangeProj_comp_rangeProj, hS2]
      _ = rangeProj S ∘L ((rangeProj T - rangeProj T ∘L (T ^ 2)) ∘L rangeProj S) := by
            simp only [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_sub,
              ContinuousLinearMap.sub_comp]
      _ = rangeProj S ∘L ((rangeProj T - T ^ 2) ∘L rangeProj S) := by rw [hPT_T2]
  rw [hid]
  have hle1 : ‖rangeProj S ∘L ((rangeProj T - T ^ 2) ∘L rangeProj S)‖ ≤
      ‖rangeProj S‖ * (‖rangeProj T - T ^ 2‖ * ‖rangeProj S‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
  have hPS_le : ‖rangeProj S‖ ≤ 1 := opNorm_rangeProj_le_one S
  have hle2 : ‖rangeProj S‖ * (‖rangeProj T - T ^ 2‖ * ‖rangeProj S‖) ≤
      ‖rangeProj T - T ^ 2‖ := by
    have hstep : ‖rangeProj T - T ^ 2‖ * ‖rangeProj S‖ ≤ ‖rangeProj T - T ^ 2‖ * 1 :=
      mul_le_mul_of_nonneg_left hPS_le (norm_nonneg _)
    nlinarith [norm_nonneg (rangeProj S), norm_nonneg (rangeProj T - T ^ 2)]
  exact hle1.trans hle2

/-- If `S` and `T` are closed-range self-adjoint operators with `S.StarOrder T` and the MP-proper
splitting of `T` converges, then the MP-proper splitting of `S` also converges. -/
theorem mpSplittingConverges_of_starOrder {S T : H →L[ℂ] H}
    (hsaS : IsSelfAdjoint S) (hsaT : IsSelfAdjoint T)
    (hS : IsClosed (S.range : Set H)) (hT : IsClosed (T.range : Set H))
    (hST : S.StarOrder T) (hconv : MPSplittingConverges T hsaT hT) :
    MPSplittingConverges S hsaS hS := by
  rw [mpSplittingConverges_iff] at hconv ⊢
  exact (opSpectralRadius_mpSplitting_le_of_starOrder hsaS hsaT hS hT hST).trans_lt hconv

end OrderConvergenceInheritance

end Papers.arxiv_2403_10247
