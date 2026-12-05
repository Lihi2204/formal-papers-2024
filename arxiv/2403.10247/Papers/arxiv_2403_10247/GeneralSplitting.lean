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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2403_10247.Defs
import PaperLib.Analysis.InnerProductSpace.BlockPositivity
import PaperLib.Analysis.InnerProductSpace.MoorePenroseOrder
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# General Proper Splittings of Hilbert Space Operators and Iterative Convergence

Operator-theoretic properties, iterative convergence characterizations, Loewner-order positivity
relations, compactness equivalences, and spectral-radius convergence criteria for general proper
splittings `T = U - V` of closed-range Hilbert space operators in *Proper splittings of Hilbert
space operators* by Guillermina Fongi and María Celeste Gonzalez (`arXiv:2403.10247v1`), proved
under standard Lean axioms:

## Main declarations

- `eq_reducedSolution_of_tendsto_splittingIter`,
  `splittingIter_tendsto_iff_opSpectralRadius_lt_one`, `opSpectralRadius_reducedSolution_eq`,
  `exists_closedCompl_tendsto_iff_forall_closedCompl_tendsto`,
  `splittingIter_tendsto_iff_properSplittingConverges`: identification of any operator-norm limit
  of `X_{k+1} = Y_M ∘L X_k + Z_M` with the reduced solution `X_M`, equivalence between convergence
  for all initial operators `X₀` and `ρ(Y_M) < 1`, invariance `ρ(Y_M) = ρ(U⁺ ∘L V)` across all
  closed complements `M` of `T.ker`, and equivalence with `ProperSplittingConverges`.
- `isClosed_range_moorePenrose_comp_of_isProperSplitting`, `moorePenrose_moorePenrose_comp_eq`,
  `ker_moorePenrose_comp_eq_ker`, `isUnit_one_sub_moorePenrose_comp`,
  `moorePenrose_eq_inv_one_sub_comp`: closedness of `ran(U⁺ ∘L T)`, the pseudoinverse identity
  `(U⁺ ∘L T)⁺ = T⁺ ∘L U`, kernel preservation `ker(U⁺ ∘L V) = ker(V)`, invertibility of
  `1 - U⁺ ∘L V`, and the resolvent formula `T⁺ = (1 - U⁺ ∘L V)⁻¹ ∘L U⁺`.
- `prop_3_5_and_thm_3_7_erratum_counterexample`, `properSplitting_pos_upper_tfae`,
  `properSplitting_pos_lower_tfae`, `properSplitting_pos_imp_lower`,
  `properSplitting_pos_all_six_tfae_of_nonneg_moorePenrose_comp`: separation of the stronger
  three-way equivalence around `0 ≤ T⁺ ∘L V` from the weaker three-way equivalence around
  `0 ≤ U⁺ ∘L V` via an explicit counterexample on `EuclideanSpace ℂ (Fin 1)`, one-way implication
  `(0 ≤ T⁺ ∘L V) → (0 ≤ U⁺ ∘L V)`, and full six-way equivalence when `0 ≤ U⁺ ∘L T`.
- `properSplitting_isCompactOperator_tfae`,
  `properSplittingConverges_of_nonneg_moorePenrose_comp_of_isCompactOperator`,
  `properSplittingConverges_of_nonneg_of_isCompactOperator`: equivalence of compactness of
  `T⁺ ∘L V`, `U⁺ ∘L V`, and `V`, together with convergence and the exact spectral-radius formula
  `ρ(U⁺ ∘L V) = ρ(T⁺ ∘L V) / (1 + ρ(T⁺ ∘L V)) < 1` under compactness and positivity.

## Source correspondence

- `main.tex`, Section 3 (`Proper splittings of operators and an
  iterative process`, lines 287–396): iterative process `\label{proceso iterativo}` and limit
  identification (lines 297–304), `\label{convergencia}` (lines 307–309), `\label{corrho}`
  (lines 311–313), `\label{propiedades generales splitting}` (lines 316–330),
  `\label{polarpositivo}` (lines 335–363), `\label{polarcompacto}` (lines 365–377), and
  `\label{condiciones suficientes de convergencia}` (lines 383–394).

## Formalization Notes

- In `main.tex`, `\label{polarpositivo}` (lines 335–345) claims
  equivalence of all six conditions `(1)–(6)` without assuming `0 ≤ U⁺ ∘L T`, and
  `\label{condiciones suficientes de convergencia}` (lines 383–385) assumes only
  `U⁺ ∘L V ∈ ℒ⁺ ∩ 𝒦`. On `EuclideanSpace ℂ (Fin 1)` with `T = 1`, `U = -1`, and `V = -2 • 1`,
  `T = U - V` is a proper splitting satisfying `(2)`, `(5)`, `(6)`, and compactness of
  `U⁺ ∘L V = 2 • 1`, while `(1)`, `(3)`, and `(4)` fail and `ρ(U⁺ ∘L V) = 2 > 1`
  (`prop_3_5_and_thm_3_7_erratum_counterexample`). The sharp splittings `(1) ↔ (3) ↔ (4)` and
  `(2) ↔ (5) ↔ (6)`, full six-way equivalence under `0 ≤ U⁺ ∘L T`, and convergence under
  `0 ≤ T⁺ ∘L V` (or `0 ≤ U⁺ ∘L T` and `0 ≤ U⁺ ∘L V`) are proved below.
-/

public section

open scoped InnerProduct InnerProductSpace ENNReal NNReal Topology

namespace Papers.arxiv_2403_10247

private lemma starProjection_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U V : Submodule ℂ E} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (h : U = V) :
    U.starProjection = V.starProjection := by
  subst h; rfl

section GeneralSplitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### 1. Iterative convergence and independence of closed complements -/

private lemma rightFactorThru_eq_moorePenrose_comp {S T : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hS : S.range ≤ T.range) :
    S.rightFactorThru T = T.moorePenrose hT ∘L S := by
  symm
  refine (ContinuousLinearMap.eq_rightFactorThru_iff hS).mpr ⟨?_, ?_⟩
  · rw [← ContinuousLinearMap.comp_assoc, comp_moorePenrose_eq_rangeProj hT]
    ext x
    rw [ContinuousLinearMap.comp_apply, rangeProj_def]
    exact Submodule.starProjection_eq_self_iff.mpr
      (T.range.le_topologicalClosure (hS (LinearMap.mem_range_self (S : H →ₗ[ℂ] H) x)))
  · rintro _ ⟨x, rfl⟩
    exact T.moorePenrose_apply_mem_ker_orthogonal hT (S x)

private lemma reducedSolution_eq_projectionL_comp_moorePenrose {S T : H →L[ℂ] H}
    {M : Submodule ℂ H} (hT : IsClosed (T.range : Set H)) (hS : S.range ≤ T.range)
    (hMcl : IsClosed (M : Set H)) (hMc : IsCompl M T.ker) :
    reducedSolution S T M hMcl hMc =
      M.projectionL T.ker (isTopCompl_of_isClosed_isCompl T hMcl hMc) ∘L
        (T.moorePenrose hT ∘L S) := by
  rw [reducedSolution_def, rightFactorThru_eq_moorePenrose_comp hT hS]

private lemma projectionL_congr_ker {M : Submodule ℂ H} {T U : H →L[ℂ] H}
    (hMcl : IsClosed (M : Set H)) (hMcT : IsCompl M T.ker) (hker : U.ker = T.ker) :
    M.projectionL U.ker (isTopCompl_of_isClosed_isCompl U hMcl (hker.symm ▸ hMcT)) =
      M.projectionL T.ker (isTopCompl_of_isClosed_isCompl T hMcl hMcT) := by
  ext x
  let htcU := isTopCompl_of_isClosed_isCompl U hMcl (hker.symm ▸ hMcT)
  let htcT := isTopCompl_of_isClosed_isCompl T hMcl hMcT
  have hdiff_M : (M.projectionL U.ker htcU x - M.projectionL T.ker htcT x) ∈ M :=
    M.sub_mem (Submodule.projectionL_apply_mem htcU x) (Submodule.projectionL_apply_mem htcT x)
  have hdiff_ker : (M.projectionL U.ker htcU x - M.projectionL T.ker htcT x) ∈ T.ker := by
    have hU_sum := Submodule.projectionL_add_projectionL_eq_self htcU x
    have hT_sum := Submodule.projectionL_add_projectionL_eq_self htcT x
    have hu : U.ker.projectionL M htcU.symm x ∈ T.ker :=
      hker ▸ Submodule.projectionL_apply_mem htcU.symm x
    have ht : T.ker.projectionL M htcT.symm x ∈ T.ker :=
      Submodule.projectionL_apply_mem htcT.symm x
    have hsub : M.projectionL U.ker htcU x - M.projectionL T.ker htcT x =
        T.ker.projectionL M htcT.symm x - U.ker.projectionL M htcU.symm x := by
      calc M.projectionL U.ker htcU x - M.projectionL T.ker htcT x
          = (x - U.ker.projectionL M htcU.symm x) - (x - T.ker.projectionL M htcT.symm x) := by
              rw [eq_sub_of_add_eq hU_sum, eq_sub_of_add_eq hT_sum]
        _ = T.ker.projectionL M htcT.symm x - U.ker.projectionL M htcU.symm x := by abel
    rw [hsub]
    exact T.ker.sub_mem ht hu
  have hbot : M.projectionL U.ker htcU x - M.projectionL T.ker htcT x ∈ M ⊓ T.ker :=
    ⟨hdiff_M, hdiff_ker⟩
  rwa [hMcT.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hbot

private lemma splittingIter_fixed_point {T U V W : H →L[ℂ] H} {M : Submodule ℂ H}
    (hT : IsClosed (T.range : Set H)) (hW : W.range ≤ T.range)
    (hMcl : IsClosed (M : Set H)) (hMc : IsCompl M T.ker) (hsplit : IsProperSplitting T U V) :
    reducedSolution V U M hMcl (hsplit.ker_eq.symm ▸ hMc) ∘L reducedSolution W T M hMcl hMc +
      reducedSolution W U M hMcl (hsplit.ker_eq.symm ▸ hMc) =
      reducedSolution W T M hMcl hMc := by
  let hU := hsplit.isClosed_range hT
  let hMcU : IsCompl M U.ker := hsplit.ker_eq.symm ▸ hMc
  have hWU : W.range ≤ U.range := hsplit.range_eq.symm ▸ hW
  let QM := M.projectionL T.ker (isTopCompl_of_isClosed_isCompl T hMcl hMc)
  have hQU : M.projectionL U.ker (isTopCompl_of_isClosed_isCompl U hMcl hMcU) = QM :=
    projectionL_congr_ker hMcl hMc hsplit.ker_eq
  rw [reducedSolution_eq_projectionL_comp_moorePenrose hU hsplit.range_sub_le hMcl hMcU,
    reducedSolution_eq_projectionL_comp_moorePenrose hU hWU hMcl hMcU, hQU]
  let XM := reducedSolution W T M hMcl hMc
  have hTXM : T ∘L XM = W := comp_reducedSolution hW
  have hVXM_add_W : V ∘L XM + W = U ∘L XM := by
    rw [hsplit.sub_eq, ContinuousLinearMap.sub_comp, hTXM, sub_add_cancel]
  have hcombine :
      (QM ∘L (U.moorePenrose hU ∘L V)) ∘L XM + QM ∘L (U.moorePenrose hU ∘L W) =
        QM ∘L (U.moorePenrose hU ∘L U) ∘L XM := by
    calc (QM ∘L (U.moorePenrose hU ∘L V)) ∘L XM + QM ∘L (U.moorePenrose hU ∘L W)
        = QM ∘L (U.moorePenrose hU ∘L (V ∘L XM + W)) := by
            ext x
            simp only [add_apply, ContinuousLinearMap.comp_apply, map_add]
      _ = QM ∘L (U.moorePenrose hU ∘L U) ∘L XM := by
            rw [hVXM_add_W, ContinuousLinearMap.comp_assoc]
  rw [hcombine, U.moorePenrose_comp_eq_starProjection_ker_orthogonal hU]
  ext x
  change QM (U.kerᗮ.starProjection (XM x)) = XM x
  have hsub_orth : XM x - U.kerᗮ.starProjection (XM x) ∈ U.kerᗮᗮ :=
    U.kerᗮ.sub_starProjection_mem_orthogonal (XM x)
  have : CompleteSpace U.ker := U.isClosed_ker.completeSpace_coe
  have hsub_ker : XM x - U.kerᗮ.starProjection (XM x) ∈ T.ker := by
    rw [← hsplit.ker_eq]
    rwa [Submodule.orthogonal_orthogonal] at hsub_orth
  have hQM_zero : QM (XM x - U.kerᗮ.starProjection (XM x)) = 0 := by
    have hmem : XM x - U.kerᗮ.starProjection (XM x) ∈ QM.ker := by
      rwa [Submodule.ker_projectionL]
    exact hmem
  have hQM_XM : QM (XM x) = XM x :=
    (Submodule.projectionL_eq_self_iff (isTopCompl_of_isClosed_isCompl T hMcl hMc) _).mpr
      (range_reducedSolution_le W T M hMcl hMc
        (LinearMap.mem_range_self (XM : H →ₗ[ℂ] H) x))
  rw [map_sub, hQM_XM, sub_eq_zero] at hQM_zero
  exact hQM_zero.symm

private lemma splittingIter_sub_reducedSolution {T U V W : H →L[ℂ] H} {M : Submodule ℂ H}
    (hT : IsClosed (T.range : Set H)) (hW : W.range ≤ T.range)
    (hMcl : IsClosed (M : Set H)) (hMc : IsCompl M T.ker) (hsplit : IsProperSplitting T U V)
    (X₀ : H →L[ℂ] H) (k : ℕ) :
    splittingIter T U V W M hMcl hMc hsplit X₀ k - reducedSolution W T M hMcl hMc =
      (reducedSolution V U M hMcl (hsplit.ker_eq.symm ▸ hMc) ^ k) ∘L
        (X₀ - reducedSolution W T M hMcl hMc) := by
  induction k with
  | zero =>
    rw [splittingIter_zero, pow_zero, ← ContinuousLinearMap.mul_def, one_mul]
  | succ k ih =>
    conv_lhs => rw [splittingIter_succ, ← splittingIter_fixed_point hT hW hMcl hMc hsplit]
    calc (reducedSolution V U M hMcl (hsplit.ker_eq.symm ▸ hMc) ∘L
            splittingIter T U V W M hMcl hMc hsplit X₀ k +
            reducedSolution W U M hMcl (hsplit.ker_eq.symm ▸ hMc)) -
          (reducedSolution V U M hMcl (hsplit.ker_eq.symm ▸ hMc) ∘L
            reducedSolution W T M hMcl hMc +
            reducedSolution W U M hMcl (hsplit.ker_eq.symm ▸ hMc))
        = reducedSolution V U M hMcl (hsplit.ker_eq.symm ▸ hMc) ∘L
            (splittingIter T U V W M hMcl hMc hsplit X₀ k - reducedSolution W T M hMcl hMc) := by
            ext x
            simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]
            abel
      _ = reducedSolution V U M hMcl (hsplit.ker_eq.symm ▸ hMc) ∘L
            ((reducedSolution V U M hMcl (hsplit.ker_eq.symm ▸ hMc) ^ k) ∘L
              (X₀ - reducedSolution W T M hMcl hMc)) := by rw [ih]
      _ = (reducedSolution V U M hMcl (hsplit.ker_eq.symm ▸ hMc) ^ (k + 1)) ∘L
            (X₀ - reducedSolution W T M hMcl hMc) := by
            rw [← ContinuousLinearMap.comp_assoc, pow_succ', ContinuousLinearMap.mul_def]

/-- If the proper-splitting iteration `splittingIter T U V W M hMcl hMc hsplit X₀` converges in
operator norm to `L` for some initial operator `X₀` when `W.range ≤ T.range`, then the limit `L`
is the reduced solution `reducedSolution W T M hMcl hMc` of `T ∘L X = W` for `M`. -/
theorem eq_reducedSolution_of_tendsto_splittingIter {T U V W : H →L[ℂ] H} {M : Submodule ℂ H}
    (hW : W.range ≤ T.range) (hMcl : IsClosed (M : Set H)) (hMc : IsCompl M T.ker)
    (hsplit : IsProperSplitting T U V) {X₀ L : H →L[ℂ] H}
    (hconv : Filter.Tendsto (splittingIter T U V W M hMcl hMc hsplit X₀)
      Filter.atTop (nhds L)) :
    L = reducedSolution W T M hMcl hMc := by
  let hMcU : IsCompl M U.ker := hsplit.ker_eq.symm ▸ hMc
  let YM := reducedSolution V U M hMcl hMcU
  let ZM := reducedSolution W U M hMcl hMcU
  have hshift : Filter.Tendsto
      (fun k : ℕ ↦ splittingIter T U V W M hMcl hMc hsplit X₀ (k + 1))
      Filter.atTop (nhds L) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hconv
  simp_rw [splittingIter_succ] at hshift
  have hstep : Filter.Tendsto
      (fun k : ℕ ↦ YM ∘L splittingIter T U V W M hMcl hMc hsplit X₀ k + ZM)
      Filter.atTop (nhds (YM ∘L L + ZM)) := by
    have hsub_zero : Filter.Tendsto
        (fun k : ℕ ↦ splittingIter T U V W M hMcl hMc hsplit X₀ k - L)
        Filter.atTop (nhds 0) := by
      simpa only [sub_self] using hconv.sub (tendsto_const_nhds (x := L))
    have hdiff_zero : Filter.Tendsto
        (fun k : ℕ ↦ YM ∘L splittingIter T U V W M hMcl hMc hsplit X₀ k - YM ∘L L)
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : Filter.Tendsto
          (fun k : ℕ ↦ ‖YM‖ * ‖splittingIter T U V W M hMcl hMc hsplit X₀ k - L‖)
          Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using
          (tendsto_zero_iff_norm_tendsto_zero.mp hsub_zero).const_mul ‖YM‖
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall fun k ↦ ?_)
      rw [← ContinuousLinearMap.comp_sub]
      exact ContinuousLinearMap.opNorm_comp_le YM _
    simpa only [zero_add, sub_add_cancel] using
      (hdiff_zero.add (tendsto_const_nhds (x := YM ∘L L))).add (tendsto_const_nhds (x := ZM))
  have hfp : L = YM ∘L L + ZM := tendsto_nhds_unique hshift hstep
  refine (eq_reducedSolution_iff hW).mpr ⟨?_, ?_⟩
  · have hUYM : U ∘L YM = V := comp_reducedSolution hsplit.range_sub_le
    have hUZM : U ∘L ZM = W := comp_reducedSolution (hsplit.range_eq.symm ▸ hW)
    have hUL : U ∘L L = V ∘L L + W := by
      conv_lhs => rw [hfp]
      rw [ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_assoc, hUYM, hUZM]
    rw [hsplit.eq_sub, ContinuousLinearMap.sub_comp, hUL, add_sub_cancel_left]
  · rintro _ ⟨x, rfl⟩
    change L x ∈ M
    rw [hfp, add_apply, ContinuousLinearMap.comp_apply]
    exact M.add_mem
      (range_reducedSolution_le V U M hMcl hMcU
        (LinearMap.mem_range_self (YM : H →ₗ[ℂ] H) (L x)))
      (range_reducedSolution_le W U M hMcl hMcU
        (LinearMap.mem_range_self (ZM : H →ₗ[ℂ] H) x))

/-- For a proper splitting `T = U - V` of a closed-range operator `T`, right-hand side `W` with
`W.range ≤ T.range`, and closed complement `M` of `T.ker`, the iterative sequence
`splittingIter T U V W M hMcl hMc hsplit X₀` converges in operator norm to the reduced solution
`reducedSolution W T M hMcl hMc` for every initial operator `X₀` if and only if
`opSpectralRadius (reducedSolution V U M hMcl (hsplit.ker_eq.symm ▸ hMc)) < 1`. -/
theorem splittingIter_tendsto_iff_opSpectralRadius_lt_one {T U V W : H →L[ℂ] H}
    {M : Submodule ℂ H} (hT : IsClosed (T.range : Set H)) (hW : W.range ≤ T.range)
    (hMcl : IsClosed (M : Set H)) (hMc : IsCompl M T.ker) (hsplit : IsProperSplitting T U V) :
    (∀ X₀ : H →L[ℂ] H,
      Filter.Tendsto (splittingIter T U V W M hMcl hMc hsplit X₀) Filter.atTop
        (nhds (reducedSolution W T M hMcl hMc))) ↔
      opSpectralRadius (reducedSolution V U M hMcl (hsplit.ker_eq.symm ▸ hMc)) < 1 := by
  let XM := reducedSolution W T M hMcl hMc
  let YM := reducedSolution V U M hMcl (hsplit.ker_eq.symm ▸ hMc)
  rw [← tendsto_pow_atTop_nhds_zero_iff_opSpectralRadius_lt_one YM]
  constructor
  · intro hconv
    have h1 := hconv (XM + 1)
    have hsub : Filter.Tendsto
        (fun k : ℕ ↦ splittingIter T U V W M hMcl hMc hsplit (XM + 1) k - XM)
        Filter.atTop (nhds (XM - XM)) := h1.sub tendsto_const_nhds
    rw [sub_self] at hsub
    refine hsub.congr fun k ↦ ?_
    rw [splittingIter_sub_reducedSolution hT hW hMcl hMc hsplit (XM + 1) k, add_sub_cancel_left,
      ← ContinuousLinearMap.mul_def, mul_one]
  · intro hpow X₀
    have hnorm : Filter.Tendsto (fun k : ℕ ↦ ‖YM ^ k‖ * ‖X₀ - XM‖) Filter.atTop (nhds 0) := by
      simpa only [ zero_mul] using
        (tendsto_zero_iff_norm_tendsto_zero.mp hpow).mul_const ‖X₀ - XM‖
    have hdiff : Filter.Tendsto
        (fun k : ℕ ↦ splittingIter T U V W M hMcl hMc hsplit X₀ k - XM)
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall fun k ↦ ?_)
      rw [splittingIter_sub_reducedSolution hT hW hMcl hMc hsplit X₀ k]
      exact ContinuousLinearMap.opNorm_comp_le (YM ^ k) (X₀ - XM)
    have hadd := hdiff.add (tendsto_const_nhds (x := XM))
    simpa only [zero_add, sub_add_cancel] using hadd

/-- For any proper splitting `T = U - V` of a closed-range operator `T` and any closed complement
`M` of `T.ker`, the spectral radius of `reducedSolution V U M hMcl (hsplit.ker_eq.symm ▸ hMc)`
coincides with `opSpectralRadius (U.moorePenrose (hsplit.isClosed_range hT) ∘L V)`. -/
theorem opSpectralRadius_reducedSolution_eq {T U V : H →L[ℂ] H} {M : Submodule ℂ H}
    (hT : IsClosed (T.range : Set H)) (hMcl : IsClosed (M : Set H)) (hMc : IsCompl M T.ker)
    (hsplit : IsProperSplitting T U V) :
    opSpectralRadius (reducedSolution V U M hMcl (hsplit.ker_eq.symm ▸ hMc)) =
      opSpectralRadius (U.moorePenrose (hsplit.isClosed_range hT) ∘L V) := by
  let hU := hsplit.isClosed_range hT
  let hMcU : IsCompl M U.ker := hsplit.ker_eq.symm ▸ hMc
  let htcU := isTopCompl_of_isClosed_isCompl U hMcl hMcU
  let QM := M.projectionL U.ker htcU
  rw [reducedSolution_eq_projectionL_comp_moorePenrose hU hsplit.range_sub_le hMcl hMcU,
    opSpectralRadius_comp_comm QM (U.moorePenrose hU ∘L V), ContinuousLinearMap.comp_assoc]
  have hVQM : V ∘L QM = V := by
    ext x
    have hker_mem : U.ker.projectionL M htcU.symm x ∈ V.ker :=
      hsplit.ker_le_ker_sub (Submodule.projectionL_apply_mem htcU.symm x)
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hker_mem
    calc V (QM x)
        = V (QM x) + V (U.ker.projectionL M htcU.symm x) := by rw [hker_mem, add_zero]
      _ = V (QM x + U.ker.projectionL M htcU.symm x) := (map_add V _ _).symm
      _ = V x := by rw [Submodule.projectionL_add_projectionL_eq_self htcU x]
  rw [hVQM]

/-- For a proper splitting `T = U - V` of a closed-range operator `T`, right-hand side `W` with
`W.range ≤ T.range`, and closed complement `M` of `T.ker`, the iterative sequence converges for
every initial operator `X₀` to `reducedSolution W T M hMcl hMc` if and only if
`ProperSplittingConverges T U V hT hsplit` holds. -/
theorem splittingIter_tendsto_iff_properSplittingConverges {T U V W : H →L[ℂ] H}
    {M : Submodule ℂ H} (hT : IsClosed (T.range : Set H)) (hW : W.range ≤ T.range)
    (hMcl : IsClosed (M : Set H)) (hMc : IsCompl M T.ker) (hsplit : IsProperSplitting T U V) :
    (∀ X₀ : H →L[ℂ] H,
      Filter.Tendsto (splittingIter T U V W M hMcl hMc hsplit X₀) Filter.atTop
        (nhds (reducedSolution W T M hMcl hMc))) ↔
      ProperSplittingConverges T U V hT hsplit := by
  rw [splittingIter_tendsto_iff_opSpectralRadius_lt_one hT hW hMcl hMc hsplit,
    opSpectralRadius_reducedSolution_eq hT hMcl hMc hsplit, properSplittingConverges_iff]

/-- Convergence of the proper-splitting iteration for *some* closed complement `M` of `T.ker` is
equivalent to convergence for *every* closed complement `M` of `T.ker`. -/
theorem exists_closedCompl_tendsto_iff_forall_closedCompl_tendsto {T U V W : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hW : W.range ≤ T.range)
    (hsplit : IsProperSplitting T U V) :
    (∃ (M : Submodule ℂ H) (hMcl : IsClosed (M : Set H)) (hMc : IsCompl M T.ker),
      ∀ X₀ : H →L[ℂ] H,
        Filter.Tendsto (splittingIter T U V W M hMcl hMc hsplit X₀) Filter.atTop
          (nhds (reducedSolution W T M hMcl hMc))) ↔
      ∀ (M : Submodule ℂ H) (hMcl : IsClosed (M : Set H)) (hMc : IsCompl M T.ker)
        (X₀ : H →L[ℂ] H),
        Filter.Tendsto (splittingIter T U V W M hMcl hMc hsplit X₀) Filter.atTop
          (nhds (reducedSolution W T M hMcl hMc)) := by
  constructor
  · rintro ⟨M, hMcl, hMc, hconv⟩ M' hMcl' hMc'
    have hpsc : ProperSplittingConverges T U V hT hsplit :=
      (splittingIter_tendsto_iff_properSplittingConverges hT hW hMcl hMc hsplit).mp hconv
    exact (splittingIter_tendsto_iff_properSplittingConverges hT hW hMcl' hMc' hsplit).mpr hpsc
  · intro hforall
    have : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
    exact ⟨T.kerᗮ, T.ker.isClosed_orthogonal, T.ker.isCompl_orthogonal.symm,
      hforall T.kerᗮ T.ker.isClosed_orthogonal T.ker.isCompl_orthogonal.symm⟩

/-! ### 2. Algebraic and pseudoinverse identities for proper splittings -/

private lemma moorePenrose_comp_comp_moorePenrose_comp_left {T U V : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hsplit : IsProperSplitting T U V) :
    (U.moorePenrose (hsplit.isClosed_range hT) ∘L T) ∘L (T.moorePenrose hT ∘L U) =
      rangeProj T.adjoint := by
  let hU := hsplit.isClosed_range hT
  calc (U.moorePenrose hU ∘L T) ∘L (T.moorePenrose hT ∘L U)
      = U.moorePenrose hU ∘L ((T ∘L T.moorePenrose hT) ∘L U) := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = U.moorePenrose hU ∘L (rangeProj U ∘L U) := by
          rw [comp_moorePenrose_eq_rangeProj hT, hsplit.rangeProj_eq]
    _ = U.moorePenrose hU ∘L U := by rw [rangeProj_comp_self]
    _ = rangeProj T.adjoint := by
          rw [moorePenrose_comp_eq_rangeProj_adjoint hU, hsplit.rangeProj_adjoint_eq]

private lemma moorePenrose_comp_comp_moorePenrose_comp_right {T U V : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hsplit : IsProperSplitting T U V) :
    (T.moorePenrose hT ∘L U) ∘L (U.moorePenrose (hsplit.isClosed_range hT) ∘L T) =
      rangeProj T.adjoint := by
  let hU := hsplit.isClosed_range hT
  calc (T.moorePenrose hT ∘L U) ∘L (U.moorePenrose hU ∘L T)
      = T.moorePenrose hT ∘L ((U ∘L U.moorePenrose hU) ∘L T) := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = T.moorePenrose hT ∘L (rangeProj T ∘L T) := by
          rw [comp_moorePenrose_eq_rangeProj hU, hsplit.rangeProj_eq]
    _ = T.moorePenrose hT ∘L T := by rw [rangeProj_comp_self]
    _ = rangeProj T.adjoint := moorePenrose_comp_eq_rangeProj_adjoint hT

private lemma range_moorePenrose_comp_eq_ker_orthogonal {T U V : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hsplit : IsProperSplitting T U V) :
    (U.moorePenrose (hsplit.isClosed_range hT) ∘L T).range = T.kerᗮ := by
  let hU := hsplit.isClosed_range hT
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [← hsplit.ker_eq]
    exact U.moorePenrose_apply_mem_ker_orthogonal hU (T x)
  · intro x hx
    have hproj : rangeProj T.adjoint x = x := by
      rw [rangeProj_adjoint_eq_starProjection_ker_orthogonal]
      exact Submodule.starProjection_eq_self_iff.mpr hx
    refine ⟨(T.moorePenrose hT ∘L U) x, ?_⟩
    change ((U.moorePenrose hU ∘L T) ∘L (T.moorePenrose hT ∘L U)) x = x
    rw [moorePenrose_comp_comp_moorePenrose_comp_left hT hsplit, hproj]

private lemma ker_moorePenrose_comp_eq_ker_self {T U V : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hsplit : IsProperSplitting T U V) :
    (U.moorePenrose (hsplit.isClosed_range hT) ∘L T).ker = T.ker := by
  let hU := hsplit.isClosed_range hT
  ext x
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, map_zero]⟩
  have h0 : ((T.moorePenrose hT ∘L U) ∘L (U.moorePenrose hU ∘L T)) x = 0 := by
    change (T.moorePenrose hT ∘L U) (U.moorePenrose hU (T x)) = 0
    rw [hx, map_zero]
  rw [moorePenrose_comp_comp_moorePenrose_comp_right hT hsplit,
    rangeProj_adjoint_eq_starProjection_ker_orthogonal] at h0
  have hmem0 : x ∈ (T.kerᗮ.starProjection).ker := h0
  have hmem : x ∈ T.kerᗮᗮ := by rwa [Submodule.ker_starProjection] at hmem0
  have : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  rwa [Submodule.orthogonal_orthogonal] at hmem

/-- For any proper splitting `T = U - V` of a closed-range operator `T`, the operator
`U.moorePenrose (hsplit.isClosed_range hT) ∘L T` has closed range (equal to `T.kerᗮ`). -/
theorem isClosed_range_moorePenrose_comp_of_isProperSplitting {T U V : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hsplit : IsProperSplitting T U V) :
    IsClosed ((U.moorePenrose (hsplit.isClosed_range hT) ∘L T).range : Set H) := by
  rw [range_moorePenrose_comp_eq_ker_orthogonal hT hsplit]
  exact T.ker.isClosed_orthogonal

/-- For any proper splitting `T = U - V` of a closed-range operator `T`,
`(U⁺ ∘L T)⁺ = T⁺ ∘L U`. -/
theorem moorePenrose_moorePenrose_comp_eq {T U V : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hsplit : IsProperSplitting T U V) :
    (U.moorePenrose (hsplit.isClosed_range hT) ∘L T).moorePenrose
        (isClosed_range_moorePenrose_comp_of_isProperSplitting hT hsplit) =
      T.moorePenrose hT ∘L U := by
  let hU := hsplit.isClosed_range hT
  let A := U.moorePenrose hU ∘L T
  let B := T.moorePenrose hT ∘L U
  let hAcl := isClosed_range_moorePenrose_comp_of_isProperSplitting hT hsplit
  have hAB : A ∘L B = rangeProj T.adjoint :=
    moorePenrose_comp_comp_moorePenrose_comp_left hT hsplit
  have hBA : B ∘L A = rangeProj T.adjoint :=
    moorePenrose_comp_comp_moorePenrose_comp_right hT hsplit
  have hPA : rangeProj T.adjoint ∘L A = A := by
    rw [rangeProj_adjoint_eq_starProjection_ker_orthogonal]
    ext x
    refine Submodule.starProjection_eq_self_iff.mpr ?_
    rw [← range_moorePenrose_comp_eq_ker_orthogonal hT hsplit]
    exact LinearMap.mem_range_self (A : H →ₗ[ℂ] H) x
  have hPB : rangeProj T.adjoint ∘L B = B := by
    rw [rangeProj_adjoint_eq_starProjection_ker_orthogonal]
    ext x
    exact Submodule.starProjection_eq_self_iff.mpr
      (T.moorePenrose_apply_mem_ker_orthogonal hT (U x))
  have hABA : A ∘L B ∘L A = A := by rw [← ContinuousLinearMap.comp_assoc, hAB, hPA]
  have hBAB : B ∘L A ∘L B = B := by rw [← ContinuousLinearMap.comp_assoc, hBA, hPB]
  have hsymm : LinearMap.IsSymmetric (rangeProj T.adjoint : H →ₗ[ℂ] H) := by
    rw [rangeProj_adjoint_eq_starProjection_ker_orthogonal]
    exact T.kerᗮ.starProjection_isSymmetric
  symm
  refine (A.eq_moorePenrose_iff_isMoorePenroseInverse hAcl B).mp ?_
  refine
    { comp_comp_self := congrArg ContinuousLinearMap.toLinearMap hABA
      comp_comp_self' := congrArg ContinuousLinearMap.toLinearMap hBAB
      isSymmetric_comp := ?_
      isSymmetric_comp' := ?_ }
  · rw [show (A : H →ₗ[ℂ] H) ∘ₗ (B : H →ₗ[ℂ] H) = (rangeProj T.adjoint : H →ₗ[ℂ] H) from
      congrArg ContinuousLinearMap.toLinearMap hAB]
    exact hsymm
  · rw [show (B : H →ₗ[ℂ] H) ∘ₗ (A : H →ₗ[ℂ] H) = (rangeProj T.adjoint : H →ₗ[ℂ] H) from
      congrArg ContinuousLinearMap.toLinearMap hBA]
    exact hsymm

/-- For any proper splitting `T = U - V` of a closed-range operator `T`,
`(U⁺ ∘L V).ker = V.ker`. -/
theorem ker_moorePenrose_comp_eq_ker {T U V : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hsplit : IsProperSplitting T U V) :
    (U.moorePenrose (hsplit.isClosed_range hT) ∘L V).ker = V.ker := by
  let hU := hsplit.isClosed_range hT
  ext x
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, map_zero]⟩
  have h0 : (U ∘L U.moorePenrose hU) (V x) = 0 := by
    rw [ContinuousLinearMap.comp_apply, hx, map_zero]
  rw [comp_moorePenrose_eq_rangeProj hU, rangeProj_def] at h0
  have hv : U.range.topologicalClosure.starProjection (V x) = V x :=
    Submodule.starProjection_eq_self_iff.mpr
      (U.range.le_topologicalClosure
        (hsplit.range_sub_le (LinearMap.mem_range_self (V : H →ₗ[ℂ] H) x)))
  rwa [hv] at h0

private lemma moorePenrose_comp_sub_eq {T U V : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hsplit : IsProperSplitting T U V) :
    U.moorePenrose (hsplit.isClosed_range hT) ∘L V =
      rangeProj T.adjoint - U.moorePenrose (hsplit.isClosed_range hT) ∘L T := by
  rw [congrArg (U.moorePenrose (hsplit.isClosed_range hT) ∘L ·) hsplit.sub_eq,
    ContinuousLinearMap.comp_sub,
    moorePenrose_comp_eq_rangeProj_adjoint (hsplit.isClosed_range hT),
    hsplit.rangeProj_adjoint_eq]

private lemma moorePenrose_self_comp_sub_eq {T U V : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hsplit : IsProperSplitting T U V) :
    T.moorePenrose hT ∘L V = T.moorePenrose hT ∘L U - rangeProj T.adjoint := by
  rw [hsplit.sub_eq, ContinuousLinearMap.comp_sub, moorePenrose_comp_eq_rangeProj_adjoint hT]

private lemma inv_one_sub_moorePenrose_comp_mul {T U V : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hsplit : IsProperSplitting T U V) :
    let hU := hsplit.isClosed_range hT
    let _ : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
    (1 - U.moorePenrose hU ∘L V) * (T.ker.starProjection + T.moorePenrose hT ∘L U) = 1 ∧
      (T.ker.starProjection + T.moorePenrose hT ∘L U) * (1 - U.moorePenrose hU ∘L V) = 1 := by
  dsimp only
  let hU := hsplit.isClosed_range hT
  let _ : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  let PN : H →L[ℂ] H := T.ker.starProjection
  let PTstar : H →L[ℂ] H := rangeProj T.adjoint
  have hsum_id : PN + PTstar = 1 := by
    rw [show PTstar = T.kerᗮ.starProjection from
      rangeProj_adjoint_eq_starProjection_ker_orthogonal T]
    ext x
    simp [PN, Submodule.starProjection_orthogonal_val]
  have hone_sub : 1 - U.moorePenrose hU ∘L V = PN + U.moorePenrose hU ∘L T := by
    rw [moorePenrose_comp_sub_eq hT hsplit, ← hsum_id]
    abel
  have hPN_idem : PN ∘L PN = PN := T.ker.isIdempotentElem_starProjection
  have hPN_UT : PN ∘L (U.moorePenrose hU ∘L T) = 0 := by
    ext x
    have hmem : (U.moorePenrose hU ∘L T) x ∈ T.kerᗮ := by
      rw [← hsplit.ker_eq]
      exact U.moorePenrose_apply_mem_ker_orthogonal hU (T x)
    have hker : (U.moorePenrose hU ∘L T) x ∈ PN.ker := by
      rwa [Submodule.ker_starProjection]
    exact hker
  have hPN_TU : PN ∘L (T.moorePenrose hT ∘L U) = 0 := by
    ext x
    have hmem : (T.moorePenrose hT ∘L U) x ∈ T.kerᗮ :=
      T.moorePenrose_apply_mem_ker_orthogonal hT (U x)
    have hker : (T.moorePenrose hT ∘L U) x ∈ PN.ker := by
      rwa [Submodule.ker_starProjection]
    exact hker
  have hUT_PN : (U.moorePenrose hU ∘L T) ∘L PN = 0 := by
    ext x
    have hmem : PN x ∈ T.ker := T.ker.starProjection_apply_mem x
    have hTx : T (PN x) = 0 := hmem
    simp [ContinuousLinearMap.comp_apply, hTx]
  have hTU_PN : (T.moorePenrose hT ∘L U) ∘L PN = 0 := by
    ext x
    have hmem : PN x ∈ U.ker := hsplit.ker_eq.symm ▸ T.ker.starProjection_apply_mem x
    have hUx : U (PN x) = 0 := hmem
    simp [ContinuousLinearMap.comp_apply, hUx]
  rw [hone_sub]
  constructor
  · calc (PN + U.moorePenrose hU ∘L T) * (PN + T.moorePenrose hT ∘L U)
        = PN ∘L PN + PN ∘L (T.moorePenrose hT ∘L U) +
            (U.moorePenrose hU ∘L T) ∘L PN +
            (U.moorePenrose hU ∘L T) ∘L (T.moorePenrose hT ∘L U) := by
            ext x
            simp only [ContinuousLinearMap.mul_def, add_apply,
              ContinuousLinearMap.comp_apply, map_add]
            abel
      _ = PN + PTstar := by
            rw [hPN_idem, hPN_TU, hUT_PN, moorePenrose_comp_comp_moorePenrose_comp_left hT hsplit,
              add_zero, add_zero]
      _ = 1 := hsum_id
  · calc (PN + T.moorePenrose hT ∘L U) * (PN + U.moorePenrose hU ∘L T)
        = PN ∘L PN + PN ∘L (U.moorePenrose hU ∘L T) +
            (T.moorePenrose hT ∘L U) ∘L PN +
            (T.moorePenrose hT ∘L U) ∘L (U.moorePenrose hU ∘L T) := by
            ext x
            simp only [ContinuousLinearMap.mul_def, add_apply,
              ContinuousLinearMap.comp_apply, map_add]
            abel
      _ = PN + PTstar := by
            rw [hPN_idem, hPN_UT, hTU_PN, moorePenrose_comp_comp_moorePenrose_comp_right hT hsplit,
              add_zero, add_zero]
      _ = 1 := hsum_id

/-- For any proper splitting `T = U - V` of a closed-range operator `T`, the operator
`1 - U.moorePenrose (hsplit.isClosed_range hT) ∘L V` is invertible in `H →L[ℂ] H`. -/
theorem isUnit_one_sub_moorePenrose_comp {T U V : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hsplit : IsProperSplitting T U V) :
    IsUnit (1 - U.moorePenrose (hsplit.isClosed_range hT) ∘L V) := by
  let _ : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  obtain ⟨hmul1, hmul2⟩ := inv_one_sub_moorePenrose_comp_mul hT hsplit
  exact isUnit_iff_exists.mpr ⟨T.ker.starProjection + T.moorePenrose hT ∘L U, hmul1, hmul2⟩

/-- For any proper splitting `T = U - V` of a closed-range operator `T`,
`T.moorePenrose hT = Ring.inverse (1 - U⁺ ∘L V) ∘L U⁺`. -/
theorem moorePenrose_eq_inv_one_sub_comp {T U V : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hsplit : IsProperSplitting T U V) :
    T.moorePenrose hT =
      Ring.inverse (1 - U.moorePenrose (hsplit.isClosed_range hT) ∘L V) ∘L
        U.moorePenrose (hsplit.isClosed_range hT) := by
  let hU := hsplit.isClosed_range hT
  let _ : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  obtain ⟨hmul1, hmul2⟩ := inv_one_sub_moorePenrose_comp_mul hT hsplit
  let u : (H →L[ℂ] H)ˣ :=
    ⟨1 - U.moorePenrose hU ∘L V, T.ker.starProjection + T.moorePenrose hT ∘L U, hmul1, hmul2⟩
  have hinv : Ring.inverse (1 - U.moorePenrose hU ∘L V) =
      T.ker.starProjection + T.moorePenrose hT ∘L U :=
    Ring.inverse_unit u
  rw [hinv, ContinuousLinearMap.add_comp]
  have hPN_U : T.ker.starProjection ∘L U.moorePenrose hU = 0 := by
    ext y
    have hmem : U.moorePenrose hU y ∈ T.kerᗮ := by
      rw [← hsplit.ker_eq]
      exact U.moorePenrose_apply_mem_ker_orthogonal hU y
    have hker : U.moorePenrose hU y ∈ (T.ker.starProjection).ker := by
      rwa [Submodule.ker_starProjection]
    exact hker
  rw [hPN_U, zero_add, ContinuousLinearMap.comp_assoc, comp_moorePenrose_eq_rangeProj hU,
    hsplit.rangeProj_eq, ← comp_moorePenrose_eq_rangeProj hT, ← ContinuousLinearMap.comp_assoc]
  exact (ContinuousLinearMap.coe_injective
    (T.isMoorePenroseInverse_moorePenrose hT).comp_comp_self').symm

/-! ### 3. Loewner-order positivity equivalences and 1D counterexample -/

/-- Counterexample on `EuclideanSpace ℂ (Fin 1)` with `T = 1`, `U = -1`, and `V = -(2 : ℂ) • 1`
showing that `0 ≤ U⁺ ∘L V` (even together with compactness of `U⁺ ∘L V`, solvability of `U ∘L X = V`
with `0 ≤ X`, and quadratic boundedness of `P_{T*} - U⁺ ∘L T`) does not imply `0 ≤ T⁺ ∘L V`,
`U⁺ ∘L V ≤ P_{V*}`, `0 ≤ U⁺ ∘L T`, `ProperSplittingConverges`, or the spectral-radius formula
`ρ(U⁺ ∘L V) = ρ(T⁺ ∘L V) / (1 + ρ(T⁺ ∘L V))`. -/
theorem prop_3_5_and_thm_3_7_erratum_counterexample :
    let E := EuclideanSpace ℂ (Fin 1)
    let T : E →L[ℂ] E := 1
    let U : E →L[ℂ] E := -1
    let V : E →L[ℂ] E := -(2 : ℂ) • 1
    ∃ (hT : IsClosed (T.range : Set E)) (hsplit : IsProperSplitting T U V),
      let hU := hsplit.isClosed_range hT
      0 ≤ U.moorePenrose hU ∘L V ∧
        IsCompactOperator (U.moorePenrose hU ∘L V) ∧
        (∃ X : E →L[ℂ] E, 0 ≤ X ∧ U ∘L X = V) ∧
        (IsSelfAdjoint (U.moorePenrose hU ∘L T) ∧
          ∃ lam : ℝ, 0 ≤ lam ∧
            (rangeProj T.adjoint - U.moorePenrose hU ∘L T) ^ 2 ≤
              (lam : ℂ) • (rangeProj T.adjoint - U.moorePenrose hU ∘L T)) ∧
        ¬ (0 ≤ T.moorePenrose hT ∘L V) ∧
        ¬ (U.moorePenrose hU ∘L V ≤ rangeProj V.adjoint) ∧
        ¬ (0 ≤ U.moorePenrose hU ∘L T) ∧
        ¬ ProperSplittingConverges T U V hT hsplit ∧
        opSpectralRadius (U.moorePenrose hU ∘L V) ≠
          opSpectralRadius (T.moorePenrose hT ∘L V) /
            (1 + opSpectralRadius (T.moorePenrose hT ∘L V)) := by
  let E := EuclideanSpace ℂ (Fin 1)
  let T : E →L[ℂ] E := 1
  let U : E →L[ℂ] E := -1
  let V : E →L[ℂ] E := -(2 : ℂ) • 1
  let e₀ : E := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [show e₀ = PiLp.single 2 (0 : Fin 1) (1 : ℂ) from rfl, PiLp.norm_single, norm_one]
  have he₀_inner : ⟪e₀, e₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, he₀_norm]
    norm_num
  have hT : IsClosed (T.range : Set E) := T.range.isClosed_of_finiteDimensional
  have hTrange : T.range = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact ⟨x, rfl⟩
  have hUrange : U.range = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact ⟨-x, by simp [U]⟩
  have hTker : T.ker = ⊥ := by
    ext x
    simp [T]
  have hUker : U.ker = ⊥ := by
    ext x
    simp [U]
  have hVker : V.ker = ⊥ := by
    ext x
    simp [V]
  have hsplit : IsProperSplitting T U V := by
    rw [isProperSplitting_iff]
    refine ⟨?_, by rw [hUrange, hTrange], by rw [hUker, hTker]⟩
    ext x
    simp [T, U, V, two_smul]
  let hU := hsplit.isClosed_range hT
  have hMP_T : T.moorePenrose hT = 1 := by
    symm
    refine (T.eq_moorePenrose_iff_isMoorePenroseInverse hT 1).mp ?_
    refine ⟨by ext x; simp [T], by ext x; simp [T], ?_, ?_⟩ <;>
      intro x y <;> simp [T]
  have hMP_U : U.moorePenrose hU = -1 := by
    symm
    refine (U.eq_moorePenrose_iff_isMoorePenroseInverse hU (-1)).mp ?_
    refine ⟨by ext x; simp [U], by ext x; simp [U], ?_, ?_⟩ <;>
      intro x y <;> simp [U]
  have hPTstar : rangeProj T.adjoint = 1 := by
    rw [rangeProj_adjoint_eq_starProjection_ker_orthogonal,
      starProjection_congr
        ((congrArg Submodule.orthogonal hTker).trans Submodule.bot_orthogonal_eq_top),
      Submodule.starProjection_top, ContinuousLinearMap.one_def]
  have hPVstar : rangeProj V.adjoint = 1 := by
    rw [rangeProj_adjoint_eq_starProjection_ker_orthogonal,
      starProjection_congr
        ((congrArg Submodule.orthogonal hVker).trans Submodule.bot_orthogonal_eq_top),
      Submodule.starProjection_top, ContinuousLinearMap.one_def]
  have hUV : U.moorePenrose hU ∘L V = (2 : ℝ) • (1 : E →L[ℂ] E) := by
    rw [hMP_U]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp [V, two_smul]
  have hTV : T.moorePenrose hT ∘L V = -(2 : ℂ) • (1 : E →L[ℂ] E) := by
    rw [hMP_T]
    ext x
    simp [V]
  have hUT : U.moorePenrose hU ∘L T = -1 := by
    rw [hMP_U]
    ext x
    simp [T]
  have hpos_UV : 0 ≤ U.moorePenrose hU ∘L V := by
    rw [hUV]
    exact smul_nonneg (by positivity : (0 : ℝ) ≤ 2) zero_le_one
  have hcomp_UV : IsCompactOperator (U.moorePenrose hU ∘L V) :=
    isCompactOperator_of_locallyCompactSpace_dom (U.moorePenrose hU ∘L V)
  have hsol : ∃ X : E →L[ℂ] E, 0 ≤ X ∧ U ∘L X = V := by
    refine ⟨(2 : ℝ) • (1 : E →L[ℂ] E), smul_nonneg (by positivity : (0 : ℝ) ≤ 2) zero_le_one, ?_⟩
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp [U, V, two_smul]
  have hquad : IsSelfAdjoint (U.moorePenrose hU ∘L T) ∧
      ∃ lam : ℝ, 0 ≤ lam ∧
        (rangeProj T.adjoint - U.moorePenrose hU ∘L T) ^ 2 ≤
          (lam : ℂ) • (rangeProj T.adjoint - U.moorePenrose hU ∘L T) := by
    rw [hUT, hPTstar]
    refine ⟨(IsSelfAdjoint.one (E →L[ℂ] E)).neg, 2, by positivity, ?_⟩
    have hdiff : (1 : E →L[ℂ] E) - -1 = (2 : ℂ) • (1 : E →L[ℂ] E) := by
      ext x
      simp [two_smul]
    have hsq : ((2 : ℂ) • (1 : E →L[ℂ] E)) ^ 2 = ((2 : ℂ) • (2 : ℂ) • (1 : E →L[ℂ] E)) := by
      ext x
      simp [sq, smul_smul]
    rw [hdiff, hsq]
    norm_num
  have hnot_TV : ¬ (0 ≤ T.moorePenrose hT ∘L V) := by
    intro hle
    have h := ContinuousLinearMap.re_inner_le_of_le hle e₀
    have happ : (T.moorePenrose hT ∘L V) e₀ = -((2 : ℂ) • e₀) := by
      rw [hTV, smul_apply, one_apply_eq_self, neg_smul]
    rw [zero_apply, inner_zero_left, map_zero, happ, inner_neg_left, inner_smul_left, he₀_inner,
      mul_one] at h
    norm_num at h
  have hnot_UV_le : ¬ (U.moorePenrose hU ∘L V ≤ rangeProj V.adjoint) := by
    intro hle
    have h := ContinuousLinearMap.re_inner_le_of_le hle e₀
    have happ1 : (U.moorePenrose hU ∘L V) e₀ = e₀ + e₀ := by
      rw [hUV, smul_apply, one_apply_eq_self, two_smul]
    have happ2 : rangeProj V.adjoint e₀ = e₀ := by
      rw [hPVstar, one_apply_eq_self]
    rw [happ1, happ2, inner_add_left, he₀_inner] at h
    norm_num at h
  have hnot_UT : ¬ (0 ≤ U.moorePenrose hU ∘L T) := by
    intro hle
    have h := ContinuousLinearMap.re_inner_le_of_le hle e₀
    have happ : (U.moorePenrose hU ∘L T) e₀ = -e₀ := by
      rw [hUT, neg_apply, one_apply_eq_self]
    rw [zero_apply, inner_zero_left, map_zero, happ, inner_neg_left, he₀_inner] at h
    norm_num at h
  have hnorm_one : ‖(1 : E →L[ℂ] E)‖ = 1 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp) ?_
    have h := (1 : E →L[ℂ] E).le_opNorm e₀
    rwa [one_apply_eq_self, he₀_norm, mul_one] at h
  have hrho_UV : opSpectralRadius (U.moorePenrose hU ∘L V) = 2 := by
    have hsa : IsSelfAdjoint (U.moorePenrose hU ∘L V) := IsSelfAdjoint.of_nonneg hpos_UV
    rw [opSpectralRadius_eq_opNorm_of_isSelfAdjoint hsa, hUV, norm_smul, Real.norm_of_nonneg
      (by positivity : (0 : ℝ) ≤ 2), hnorm_one, mul_one]
  have hrho_TV : opSpectralRadius (T.moorePenrose hT ∘L V) = 2 := by
    have hTV_real : T.moorePenrose hT ∘L V = -((2 : ℝ) • (1 : E →L[ℂ] E)) := by
      rw [hTV]
      refine ContinuousLinearMap.ext fun x ↦ ?_
      simp [two_smul]
    have h2sa : IsSelfAdjoint (2 : ℝ) := isSelfAdjoint_iff.mpr rfl
    have hsa : IsSelfAdjoint (T.moorePenrose hT ∘L V) := by
      rw [hTV_real]
      exact (h2sa.smul (IsSelfAdjoint.one (E →L[ℂ] E))).neg
    rw [opSpectralRadius_eq_opNorm_of_isSelfAdjoint hsa, hTV_real, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2), hnorm_one, mul_one]
  have hnot_conv : ¬ ProperSplittingConverges T U V hT hsplit := by
    rw [properSplittingConverges_iff, hrho_UV]
    linarith
  have hneq_rho : opSpectralRadius (U.moorePenrose hU ∘L V) ≠
      opSpectralRadius (T.moorePenrose hT ∘L V) /
        (1 + opSpectralRadius (T.moorePenrose hT ∘L V)) := by
    rw [hrho_UV, hrho_TV]
    norm_num
  exact ⟨hT, hsplit, hpos_UV, hcomp_UV, hsol, hquad, hnot_TV, hnot_UV_le, hnot_UT,
    hnot_conv, hneq_rho⟩

private lemma starProjection_mono_of_le {K₁ K₂ : Submodule ℂ H}
    [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection] (h : K₁ ≤ K₂) :
    K₁.starProjection ≤ K₂.starProjection := by
  have hsa : IsSelfAdjoint (K₂.starProjection - K₁.starProjection) :=
    (isStarProjection_starProjection (U := K₂)).isSelfAdjoint.sub
      (isStarProjection_starProjection (U := K₁)).isSelfAdjoint
  rw [ContinuousLinearMap.le_def]
  refine ⟨fun u v ↦ ?_, fun x ↦ ?_⟩
  · change ⟪(K₂.starProjection - K₁.starProjection) u, v⟫_ℂ =
      ⟪u, (K₂.starProjection - K₁.starProjection) v⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_left, hsa.adjoint_eq]
  · have hcomp : K₁.starProjection (K₂.starProjection x) = K₁.starProjection x := by
      have hsub : x - K₂.starProjection x ∈ K₁ᗮ :=
        Submodule.orthogonal_le h (K₂.sub_starProjection_mem_orthogonal x)
      have h0 : K₁.starProjection (x - K₂.starProjection x) = 0 := by
        have hker : x - K₂.starProjection x ∈ (K₁.starProjection).ker := by
          rwa [Submodule.ker_starProjection]
        exact hker
      rw [map_sub, sub_eq_zero] at h0
      exact h0.symm
    have hre : ∀ (K : Submodule ℂ H) [K.HasOrthogonalProjection] (z : H),
        RCLike.re ⟪K.starProjection z, z⟫_ℂ = ‖K.starProjection z‖ ^ 2 := by
      intro K _ z
      have h1 : ⟪K.starProjection z, z⟫_ℂ = ⟪K.starProjection z, K.starProjection z⟫_ℂ := by
        calc ⟪K.starProjection z, z⟫_ℂ
            = ⟪K.starProjection (K.starProjection z), z⟫_ℂ := by
                rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
                  K.isIdempotentElem_starProjection]
          _ = ⟪K.starProjection z, K.starProjection z⟫_ℂ :=
                K.starProjection_isSymmetric (K.starProjection z) z
      rw [h1, inner_self_eq_norm_sq]
    have hnorm : ‖K₁.starProjection x‖ ≤ ‖K₂.starProjection x‖ := by
      calc ‖K₁.starProjection x‖
          = ‖K₁.starProjection (K₂.starProjection x)‖ := by rw [hcomp]
        _ ≤ ‖K₁.starProjection‖ * ‖K₂.starProjection x‖ :=
            K₁.starProjection.le_opNorm (K₂.starProjection x)
        _ ≤ 1 * ‖K₂.starProjection x‖ :=
            mul_le_mul_of_nonneg_right K₁.starProjection_norm_le (norm_nonneg _)
        _ = ‖K₂.starProjection x‖ := one_mul _
    have hsq : ‖K₁.starProjection x‖ ^ 2 ≤ ‖K₂.starProjection x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, inner_sub_left,
      map_sub, hre K₂ x, hre K₁ x, sub_nonneg]
    exact hsq

private lemma le_starProjection_ker_orthogonal_of_nonneg_of_le_one {B : H →L[ℂ] H}
    (hB0 : 0 ≤ B) (hB1 : B ≤ 1) :
    B ≤ B.kerᗮ.starProjection := by
  have hsaB : IsSelfAdjoint B := IsSelfAdjoint.of_nonneg hB0
  let P := B.kerᗮ.starProjection
  have hsaDiff : IsSelfAdjoint (P - B) :=
    (isStarProjection_starProjection (U := B.kerᗮ)).isSelfAdjoint.sub hsaB
  rw [ContinuousLinearMap.le_def]
  refine ⟨fun u v ↦ ?_, fun x ↦ ?_⟩
  · change ⟪(P - B) u, v⟫_ℂ = ⟪u, (P - B) v⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_left, hsaDiff.adjoint_eq]
  · let u := P x
    let w := x - P x
    have hw_orth : w ∈ B.kerᗮᗮ := B.kerᗮ.sub_starProjection_mem_orthogonal x
    have : CompleteSpace B.ker := B.isClosed_ker.completeSpace_coe
    have hw_ker : w ∈ B.ker := by rwa [Submodule.orthogonal_orthogonal] at hw_orth
    have hBw : B w = 0 := hw_ker
    have hx_eq : u + w = x := add_sub_cancel (P x) x
    have hBx : B x = B u := by rw [← hx_eq, map_add, hBw, add_zero]
    have hinner_Bu_w : ⟪B u, w⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hsaB.adjoint_eq, hBw, inner_zero_right]
    have hBxx : ⟪B x, x⟫_ℂ = ⟪B u, u⟫_ℂ := by
      rw [hBx, ← hx_eq, inner_add_right, hinner_Bu_w, add_zero]
    have hPxx : ⟪P x, x⟫_ℂ = ⟪u, u⟫_ℂ := by
      calc ⟪P x, x⟫_ℂ
          = ⟪P (P x), x⟫_ℂ := by
              rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
                B.kerᗮ.isIdempotentElem_starProjection]
        _ = ⟪P x, P x⟫_ℂ := B.kerᗮ.starProjection_isSymmetric (P x) x
    have hle_u : RCLike.re ⟪B u, u⟫_ℂ ≤ RCLike.re ⟪u, u⟫_ℂ := by
      simpa using ContinuousLinearMap.re_inner_le_of_le hB1 u
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, inner_sub_left,
      map_sub, hPxx, hBxx, sub_nonneg]
    exact hle_u

/-- Upper three-way Loewner-order equivalence for a proper splitting `T = U - V` of a closed-range
operator `T`: `0 ≤ T⁺ ∘L V`, `0 ≤ U⁺ ∘L V ≤ P_{V*}`, and `0 ≤ U⁺ ∘L T ≤ P_{T*}` are equivalent. -/
theorem properSplitting_pos_upper_tfae {T U V : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hsplit : IsProperSplitting T U V) :
    let hU := hsplit.isClosed_range hT
    [0 ≤ T.moorePenrose hT ∘L V,
      0 ≤ U.moorePenrose hU ∘L V ∧ U.moorePenrose hU ∘L V ≤ rangeProj V.adjoint,
      0 ≤ U.moorePenrose hU ∘L T ∧ U.moorePenrose hU ∘L T ≤ rangeProj T.adjoint].TFAE := by
  dsimp only
  let hU := hsplit.isClosed_range hT
  let A := U.moorePenrose hU ∘L T
  let C := T.moorePenrose hT ∘L U
  let B := U.moorePenrose hU ∘L V
  let PTstar := rangeProj T.adjoint
  let hAcl := isClosed_range_moorePenrose_comp_of_isProperSplitting hT hsplit
  have hC_eq : C = A.moorePenrose hAcl := (moorePenrose_moorePenrose_comp_eq hT hsplit).symm
  have hCcl : IsClosed (C.range : Set H) := by
    rw [hC_eq]
    exact A.isClosed_range_moorePenrose hAcl
  have hA_eq : A = C.moorePenrose hCcl := by
    refine (C.eq_moorePenrose_iff_isMoorePenroseInverse hCcl A).mp ?_
    rw [hC_eq]
    exact (A.isMoorePenroseInverse_moorePenrose hAcl).symm
  have hPTstar_eq : PTstar = T.kerᗮ.starProjection :=
    rangeProj_adjoint_eq_starProjection_ker_orthogonal T
  have hPTstar_range : PTstar.range = T.kerᗮ := by
    rw [hPTstar_eq, Submodule.range_starProjection]
  have hPTstar_cl : IsClosed (PTstar.range : Set H) := by
    rw [hPTstar_range]
    exact T.ker.isClosed_orthogonal
  have hPTstar_ker : PTstar.ker = T.ker := by
    have : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
    rw [hPTstar_eq, Submodule.ker_starProjection, Submodule.orthogonal_orthogonal]
  have hPTstar_pos : 0 ≤ PTstar := (isStarProjection_rangeProj T.adjoint).nonneg
  have hPTstar_mp : PTstar.moorePenrose hPTstar_cl = PTstar :=
    moorePenrose_rangeProj T.adjoint hPTstar_cl
  have hArange : A.range = T.kerᗮ := range_moorePenrose_comp_eq_ker_orthogonal hT hsplit
  have hAker : A.ker = T.ker := ker_moorePenrose_comp_eq_ker_self hT hsplit
  have hCrange : C.range = T.kerᗮ := by
    rw [hC_eq, A.range_moorePenrose hAcl, hAker]
  have hCker : C.ker = T.ker := by
    have : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
    rw [hC_eq, A.ker_moorePenrose hAcl, hArange, Submodule.orthogonal_orthogonal]
  have hdisj_orth : Disjoint T.kerᗮ T.ker := by
    rw [disjoint_iff]
    refine le_antisymm (fun x ⟨hx1, hx2⟩ ↦ ?_) bot_le
    rw [Submodule.mem_bot]
    exact inner_self_eq_zero.mp (hx1 x hx2)
  tfae_have 1 → 3
  | hTV => by
    have hPT_le_C : PTstar ≤ C := by
      have h := hTV
      rw [moorePenrose_self_comp_sub_eq hT hsplit, sub_nonneg] at h
      exact h
    have hC0 : 0 ≤ C := hPTstar_pos.trans hPT_le_C
    have hd : Disjoint PTstar.range C.ker ∧ Disjoint C.range PTstar.ker := by
      rw [hPTstar_range, hCker, hCrange, hPTstar_ker]
      exact ⟨hdisj_orth, hdisj_orth⟩
    have hA_le : A ≤ PTstar := by
      have h := ContinuousLinearMap.moorePenrose_antitone_of_disjoint
        hPTstar_pos hC0 hPTstar_cl hCcl hPT_le_C hd
      rwa [← hA_eq, hPTstar_mp] at h
    have hA0 : 0 ≤ A := by
      rw [hA_eq]
      exact ContinuousLinearMap.moorePenrose_nonneg hCcl hC0
    exact ⟨hA0, hA_le⟩
  tfae_have 3 → 2
  | ⟨hA0, hA_le⟩ => by
    have hB_eq : B = PTstar - A := moorePenrose_comp_sub_eq hT hsplit
    have hB0 : 0 ≤ B := by
      rw [hB_eq, sub_nonneg]
      exact hA_le
    have hB_le_PT : B ≤ PTstar := by
      rw [hB_eq]
      exact sub_le_self PTstar hA0
    have hPT_le_one : PTstar ≤ 1 := by
      rw [hPTstar_eq, ContinuousLinearMap.one_def, ← Submodule.starProjection_top]
      exact starProjection_mono_of_le (le_top : T.kerᗮ ≤ (⊤ : Submodule ℂ H))
    have hB_le_ker : B ≤ B.kerᗮ.starProjection :=
      le_starProjection_ker_orthogonal_of_nonneg_of_le_one hB0 (hB_le_PT.trans hPT_le_one)
    have hkerB : B.ker = V.ker := ker_moorePenrose_comp_eq_ker hT hsplit
    have hPV_eq : rangeProj V.adjoint = B.kerᗮ.starProjection := by
      rw [rangeProj_adjoint_eq_starProjection_ker_orthogonal]
      exact starProjection_congr (congrArg Submodule.orthogonal hkerB.symm)
    rw [hPV_eq]
    exact ⟨hB0, hB_le_ker⟩
  tfae_have 2 → 3
  | ⟨hB0, hB_le_PV⟩ => by
    have hB_eq : B = PTstar - A := moorePenrose_comp_sub_eq hT hsplit
    have hPV_le_PT : rangeProj V.adjoint ≤ PTstar := by
      rw [rangeProj_adjoint_eq_starProjection_ker_orthogonal, hPTstar_eq]
      exact starProjection_mono_of_le
        (Submodule.orthogonal_le (hsplit.ker_eq ▸ hsplit.ker_le_ker_sub))
    have hB_le_PT : B ≤ PTstar := hB_le_PV.trans hPV_le_PT
    have hA0 : 0 ≤ A := by
      have h : 0 ≤ PTstar - B := sub_nonneg.mpr hB_le_PT
      rwa [hB_eq, sub_sub_cancel] at h
    have hA_le_PT : A ≤ PTstar := by
      have hB0' : 0 ≤ B := hB0
      have h := sub_le_self PTstar hB0'
      rwa [hB_eq, sub_sub_cancel] at h
    exact ⟨hA0, hA_le_PT⟩
  tfae_have 3 → 1
  | ⟨hA0, hA_le⟩ => by
    have hd : Disjoint A.range PTstar.ker ∧ Disjoint PTstar.range A.ker := by
      rw [hArange, hPTstar_ker, hPTstar_range, hAker]
      exact ⟨hdisj_orth, hdisj_orth⟩
    have hPT_le_C : PTstar ≤ C := by
      have h := ContinuousLinearMap.moorePenrose_antitone_of_disjoint
        hA0 hPTstar_pos hAcl hPTstar_cl hA_le hd
      rwa [hPTstar_mp, ← hC_eq] at h
    rw [moorePenrose_self_comp_sub_eq hT hsplit, sub_nonneg]
    exact hPT_le_C
  tfae_finish

/-- In any proper splitting `T = U - V` of a closed-range operator `T`, `0 ≤ T⁺ ∘L V` implies
`0 ≤ U⁺ ∘L V`. -/
theorem properSplitting_pos_imp_lower {T U V : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hsplit : IsProperSplitting T U V)
    (hpos : 0 ≤ T.moorePenrose hT ∘L V) :
    0 ≤ U.moorePenrose (hsplit.isClosed_range hT) ∘L V := by
  let hU := hsplit.isClosed_range hT
  have h := properSplitting_pos_upper_tfae hT hsplit
  dsimp only at h
  have h12 : 0 ≤ T.moorePenrose hT ∘L V ↔
      0 ≤ U.moorePenrose hU ∘L V ∧ U.moorePenrose hU ∘L V ≤ rangeProj V.adjoint :=
    h.out 1 2
  exact (h12.mp hpos).1

/-- Lower three-way Loewner-order equivalence for a proper splitting `T = U - V` of a closed-range
operator `T`: `0 ≤ U⁺ ∘L V`, existence of a positive operator `X` solving `U ∘L X = V`, and
self-adjointness of `U⁺ ∘L T` together with `(P_{T*} - U⁺ ∘L T) ^ 2 ≤ lam • (P_{T*} - U⁺ ∘L T)` for
some `0 ≤ lam` are equivalent. -/
theorem properSplitting_pos_lower_tfae {T U V : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hsplit : IsProperSplitting T U V) :
    let hU := hsplit.isClosed_range hT
    [0 ≤ U.moorePenrose hU ∘L V,
      ∃ X : H →L[ℂ] H, 0 ≤ X ∧ U ∘L X = V,
      IsSelfAdjoint (U.moorePenrose hU ∘L T) ∧
        ∃ lam : ℝ, 0 ≤ lam ∧
          (rangeProj T.adjoint - U.moorePenrose hU ∘L T) ^ 2 ≤
            (lam : ℂ) • (rangeProj T.adjoint - U.moorePenrose hU ∘L T)].TFAE := by
  dsimp only
  let hU := hsplit.isClosed_range hT
  let B := U.moorePenrose hU ∘L V
  have hB_eq : B = rangeProj T.adjoint - U.moorePenrose hU ∘L T :=
    moorePenrose_comp_sub_eq hT hsplit
  tfae_have 1 → 2
  | hB0 => by
    refine ⟨B, hB0, ?_⟩
    rw [show U ∘L B = (U ∘L U.moorePenrose hU) ∘L V from
      (ContinuousLinearMap.comp_assoc U (U.moorePenrose hU) V).symm,
      comp_moorePenrose_eq_rangeProj hU]
    ext x
    rw [ContinuousLinearMap.comp_apply, rangeProj_def]
    exact Submodule.starProjection_eq_self_iff.mpr
      (U.range.le_topologicalClosure
        (hsplit.range_sub_le (LinearMap.mem_range_self (V : H →ₗ[ℂ] H) x)))
  tfae_have 2 → 1
  | ⟨X, hX0, hUX⟩ => by
    let P := rangeProj U.adjoint
    have hP_eq : P = U.kerᗮ.starProjection := rangeProj_adjoint_eq_starProjection_ker_orthogonal U
    have hP_adj : P.adjoint = P := adjoint_rangeProj U.adjoint
    have hB_PX : B = P ∘L X := by
      change U.moorePenrose hU ∘L V = P ∘L X
      rw [← hUX, ← ContinuousLinearMap.comp_assoc, moorePenrose_comp_eq_rangeProj_adjoint hU]
    have hPX_eq : P ∘L X = P.adjoint ∘L X ∘L P := by
      rw [hP_adj]
      ext x
      have hsub_orth : x - P x ∈ U.kerᗮᗮ := by
        rw [hP_eq]
        exact U.kerᗮ.sub_starProjection_mem_orthogonal x
      have : CompleteSpace U.ker := U.isClosed_ker.completeSpace_coe
      have hsub_kerU : x - P x ∈ U.ker := by rwa [Submodule.orthogonal_orthogonal] at hsub_orth
      have hsub_kerV : x - P x ∈ V.ker := hsplit.ker_le_ker_sub hsub_kerU
      have hX_mem : X (x - P x) ∈ U.ker := by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.comp_apply, hUX]
        exact hsub_kerV
      have hPX_zero : P (X (x - P x)) = 0 := by
        have hker : X (x - P x) ∈ (U.kerᗮ.starProjection).ker := by
          rw [Submodule.ker_starProjection, Submodule.orthogonal_orthogonal]
          exact hX_mem
        have hzero : U.kerᗮ.starProjection (X (x - P x)) = 0 := LinearMap.mem_ker.mp hker
        rwa [← hP_eq] at hzero
      rw [map_sub, map_sub, sub_eq_zero] at hPX_zero
      exact hPX_zero
    change 0 ≤ B
    rw [hB_PX, hPX_eq]
    simpa only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp] using
      ContinuousLinearMap.conj_le_conj_of_le hX0 P
  tfae_have 1 → 3
  | hB0 => by
    have hsaB : IsSelfAdjoint B := IsSelfAdjoint.of_nonneg hB0
    have hsaUT : IsSelfAdjoint (U.moorePenrose hU ∘L T) := by
      have h : U.moorePenrose hU ∘L T = rangeProj T.adjoint - B := by
        rw [hB_eq, sub_sub_cancel]
      rw [h]
      exact (isSelfAdjoint_rangeProj T.adjoint).sub hsaB
    refine ⟨hsaUT, ‖B‖, norm_nonneg B, ?_⟩
    rw [← hB_eq]
    let R := CFC.sqrt B
    have hR0 : 0 ≤ R := CFC.sqrt_nonneg B
    have hsaR : R.adjoint = R := (IsSelfAdjoint.of_nonneg hR0).adjoint_eq
    have hRR : R ∘L R = B := CFC.sqrt_mul_sqrt_self B hB0
    have hnormR_sq : ‖R‖ * ‖R‖ = ‖B‖ := by
      rw [← ContinuousLinearMap.norm_adjoint_comp_self, hsaR, hRR]
    have hnorm_sa : IsSelfAdjoint (‖B‖ : ℂ) := Complex.conj_ofReal ‖B‖
    have hsaDiff : IsSelfAdjoint ((‖B‖ : ℂ) • B - B ^ 2) :=
      (hnorm_sa.smul hsaB).sub (hsaB.pow 2)
    rw [ContinuousLinearMap.le_def]
    refine ⟨fun u v ↦ ?_, fun x ↦ ?_⟩
    · change ⟪((‖B‖ : ℂ) • B - B ^ 2) u, v⟫_ℂ = ⟪u, ((‖B‖ : ℂ) • B - B ^ 2) v⟫_ℂ
      rw [← ContinuousLinearMap.adjoint_inner_left, hsaDiff.adjoint_eq]
    · have hB2_re : RCLike.re ⟪(B ^ 2) x, x⟫_ℂ = ‖B x‖ ^ 2 := by
        have hB2_eq : B ^ 2 = B.adjoint ∘L B := by
          rw [hsaB.adjoint_eq, sq, ContinuousLinearMap.mul_def]
        rw [hB2_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
          inner_self_eq_norm_sq]
      have hB_re : RCLike.re ⟪B x, x⟫_ℂ = ‖R x‖ ^ 2 := by
        have hinnerR : ⟪B x, x⟫_ℂ = ⟪R x, R x⟫_ℂ := calc
          ⟪B x, x⟫_ℂ = ⟪R (R x), x⟫_ℂ := by rw [← hRR, ContinuousLinearMap.comp_apply]
          _ = ⟪R.adjoint (R x), x⟫_ℂ := by rw [hsaR]
          _ = ⟪R x, R x⟫_ℂ := ContinuousLinearMap.adjoint_inner_left R x (R x)
        rw [hinnerR, inner_self_eq_norm_sq]
      have hBx_le : ‖B x‖ ^ 2 ≤ ‖B‖ * ‖R x‖ ^ 2 := by
        have h1 : ‖B x‖ ≤ ‖R‖ * ‖R x‖ := by
          rw [← hRR, ContinuousLinearMap.comp_apply]
          exact R.le_opNorm (R x)
        calc ‖B x‖ ^ 2
            ≤ (‖R‖ * ‖R x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = (‖R‖ * ‖R‖) * ‖R x‖ ^ 2 := by ring
          _ = ‖B‖ * ‖R x‖ ^ 2 := by rw [hnormR_sq]
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, smul_apply, inner_sub_left,
        inner_smul_left, map_sub]
      rw [Complex.conj_ofReal, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, ← RCLike.re_to_complex, hB2_re, hB_re, sub_nonneg]
      exact hBx_le
  tfae_have 3 → 1
  | ⟨hsaUT, lam, hlam0, hquad⟩ => by
    rw [← hB_eq] at hquad
    have hsaB : IsSelfAdjoint B := by
      rw [hB_eq]
      exact (isSelfAdjoint_rangeProj T.adjoint).sub hsaUT
    have hB2_re : ∀ x : H, RCLike.re ⟪(B ^ 2) x, x⟫_ℂ = ‖B x‖ ^ 2 := fun x ↦ by
      have hB2_eq : B ^ 2 = B.adjoint ∘L B := by
        rw [hsaB.adjoint_eq, sq, ContinuousLinearMap.mul_def]
      rw [hB2_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
        inner_self_eq_norm_sq]
    rw [ContinuousLinearMap.le_def]
    refine ⟨fun u v ↦ ?_, fun x ↦ ?_⟩
    · change ⟪(B - 0) u, v⟫_ℂ = ⟪u, (B - 0) v⟫_ℂ
      rw [sub_zero, ← ContinuousLinearMap.adjoint_inner_left, hsaB.adjoint_eq]
    · rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_zero]
      have hle := ContinuousLinearMap.re_inner_le_of_le hquad x
      rw [hB2_re x, smul_apply, inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← RCLike.re_to_complex] at hle
      rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
      · rw [zero_mul] at hle
        have hBx0 : B x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
        change 0 ≤ RCLike.re ⟪B x, x⟫_ℂ
        simp [hBx0]
      · have h0_le_prod : 0 ≤ lam * RCLike.re ⟪B x, x⟫_ℂ := (sq_nonneg ‖B x‖).trans hle
        exact nonneg_of_mul_nonneg_right h0_le_prod hlam_pos
  tfae_finish

/-- When `0 ≤ U⁺ ∘L T`, all six Loewner-order positivity conditions for a proper splitting
`T = U - V` of a closed-range operator `T` are equivalent. -/
theorem properSplitting_pos_all_six_tfae_of_nonneg_moorePenrose_comp {T U V : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hsplit : IsProperSplitting T U V)
    (hUT : 0 ≤ U.moorePenrose (hsplit.isClosed_range hT) ∘L T) :
    let hU := hsplit.isClosed_range hT
    [0 ≤ T.moorePenrose hT ∘L V,
      0 ≤ U.moorePenrose hU ∘L V,
      0 ≤ U.moorePenrose hU ∘L V ∧ U.moorePenrose hU ∘L V ≤ rangeProj V.adjoint,
      0 ≤ U.moorePenrose hU ∘L T ∧ U.moorePenrose hU ∘L T ≤ rangeProj T.adjoint,
      ∃ X : H →L[ℂ] H, 0 ≤ X ∧ U ∘L X = V,
      IsSelfAdjoint (U.moorePenrose hU ∘L T) ∧
        ∃ lam : ℝ, 0 ≤ lam ∧
          (rangeProj T.adjoint - U.moorePenrose hU ∘L T) ^ 2 ≤
            (lam : ℂ) • (rangeProj T.adjoint - U.moorePenrose hU ∘L T)].TFAE := by
  have hupper := properSplitting_pos_upper_tfae hT hsplit
  have hlower := properSplitting_pos_lower_tfae hT hsplit
  dsimp only at hupper hlower ⊢
  tfae_have 1 ↔ 3 := hupper.out 1 2
  tfae_have 3 ↔ 4 := hupper.out 2 3
  tfae_have 2 ↔ 5 := hlower.out 1 2
  tfae_have 5 ↔ 6 := hlower.out 2 3
  tfae_have 3 → 2 := fun h ↦ h.1
  tfae_have 2 → 4
  | hUV => by
    rw [moorePenrose_comp_sub_eq hT hsplit, sub_nonneg] at hUV
    exact ⟨hUT, hUV⟩
  tfae_finish

/-! ### 4. Compactness equivalences and sufficient convergence conditions -/

/-- For any proper splitting `T = U - V` of a closed-range operator `T`, compactness of
`T⁺ ∘L V`, compactness of `U⁺ ∘L V`, and compactness of `V` are equivalent. -/
theorem properSplitting_isCompactOperator_tfae {T U V : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hsplit : IsProperSplitting T U V) :
    let hU := hsplit.isClosed_range hT
    [IsCompactOperator (T.moorePenrose hT ∘L V),
      IsCompactOperator (U.moorePenrose hU ∘L V),
      IsCompactOperator V].TFAE := by
  dsimp only
  let hU := hsplit.isClosed_range hT
  have hUV : U ∘L (U.moorePenrose hU ∘L V) = V := by
    rw [← ContinuousLinearMap.comp_assoc, comp_moorePenrose_eq_rangeProj hU]
    ext x
    rw [ContinuousLinearMap.comp_apply, rangeProj_def]
    exact Submodule.starProjection_eq_self_iff.mpr
      (U.range.le_topologicalClosure
        (hsplit.range_sub_le (LinearMap.mem_range_self (V : H →ₗ[ℂ] H) x)))
  have hTV : T ∘L (T.moorePenrose hT ∘L V) = V := by
    rw [← ContinuousLinearMap.comp_assoc, comp_moorePenrose_eq_rangeProj hT, ← hsplit.rangeProj_eq]
    ext x
    rw [ContinuousLinearMap.comp_apply, rangeProj_def]
    exact Submodule.starProjection_eq_self_iff.mpr
      (U.range.le_topologicalClosure
        (hsplit.range_sub_le (LinearMap.mem_range_self (V : H →ₗ[ℂ] H) x)))
  tfae_have 1 → 3
  | hcomp => by
    rw [← hTV]
    exact hcomp.clm_comp T
  tfae_have 3 → 2
  | hcomp => hcomp.clm_comp (U.moorePenrose hU)
  tfae_have 2 → 3
  | hcomp => by
    rw [← hUV]
    exact hcomp.clm_comp U
  tfae_have 3 → 1
  | hcomp => hcomp.clm_comp (T.moorePenrose hT)
  tfae_finish

private lemma eq_ofReal_pos_of_hasEigenvalue_of_nonneg {P : H →L[ℂ] H} (hP : 0 ≤ P) {z : ℂ}
    (hz : z ≠ 0) (heig : Module.End.HasEigenvalue (P : Module.End ℂ H) z) :
    z = (‖z‖ : ℂ) ∧ 0 < ‖z‖ := by
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at heig
  obtain ⟨x, hx_mem, hx_ne⟩ := heig
  rw [Module.End.mem_eigenspace_iff] at hx_mem
  have hPx : P x = z • x := hx_mem
  have hsaP : P.adjoint = P := (IsSelfAdjoint.of_nonneg hP).adjoint_eq
  have hre_nonneg : 0 ≤ RCLike.re ⟪P x, x⟫_ℂ := by
    simpa using ContinuousLinearMap.re_inner_le_of_le hP x
  have hinner_self : ⟪P x, x⟫_ℂ = (RCLike.re ⟪P x, x⟫_ℂ : ℂ) := by
    have hconj : starRingEnd ℂ ⟪P x, x⟫_ℂ = ⟪P x, x⟫_ℂ := calc
      starRingEnd ℂ ⟪P x, x⟫_ℂ = ⟪x, P x⟫_ℂ := inner_conj_symm _ _
      _ = ⟪P.adjoint x, x⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left P x x).symm
      _ = ⟪P x, x⟫_ℂ := by rw [hsaP]
    exact (Complex.conj_eq_iff_re.mp hconj).symm
  have hinner_eq : ⟪P x, x⟫_ℂ = z * (‖x‖ ^ 2 : ℂ) := by
    calc ⟪P x, x⟫_ℂ
        = ⟪x, P.adjoint x⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right P x x).symm
      _ = ⟪x, z • x⟫_ℂ := by rw [hsaP, hPx]
      _ = z * (‖x‖ ^ 2 : ℂ) := by rw [inner_smul_right, inner_self_eq_norm_sq_to_K]; rfl
  have hx_norm_ne : (‖x‖ ^ 2 : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hx_ne)
  let r : ℝ := RCLike.re ⟪P x, x⟫_ℂ / ‖x‖ ^ 2
  have hr_nonneg : 0 ≤ r := div_nonneg hre_nonneg (sq_nonneg ‖x‖)
  have hz_eq_r : z = (r : ℂ) := by
    have hmul : z * (‖x‖ ^ 2 : ℂ) = (r : ℂ) * (‖x‖ ^ 2 : ℂ) := by
      rw [← hinner_eq, hinner_self]
      push_cast [r]
      rw [div_mul_cancel₀ _ hx_norm_ne]
    exact mul_right_cancel₀ hx_norm_ne hmul
  have hr_pos : 0 < r := by
    rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
    · exfalso
      apply hz
      rw [hz_eq_r, ← hr0, Complex.ofReal_zero]
    · exact hr_pos
  have hnorm_z : ‖z‖ = r := by
    rw [hz_eq_r, Complex.norm_of_nonneg hr_nonneg]
  exact ⟨by rw [hnorm_z, hz_eq_r], hnorm_z ▸ hr_pos⟩

private lemma norm_le_opSpectralRadius_of_mem_spectrum {A : H →L[ℂ] H} {z : ℂ}
    (hz : z ∈ spectrum ℂ A) :
    ‖z‖ ≤ opSpectralRadius A := by
  have hle : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ A := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le z hz le_rfl
  rw [opSpectralRadius_def, ← coe_nnNorm, ← ENNReal.coe_toReal]
  exact ENNReal.toReal_mono (spectralRadius_ne_top A) hle

/-- Sufficient convergence criterion and exact spectral-radius formula for a general proper
splitting `T = U - V` of a closed-range operator `T`: if `0 ≤ T⁺ ∘L V` and `U⁺ ∘L V` is compact,
then the proper splitting converges and
`ρ(U⁺ ∘L V) = ρ(T⁺ ∘L V) / (1 + ρ(T⁺ ∘L V)) < 1`. -/
theorem properSplittingConverges_of_nonneg_moorePenrose_comp_of_isCompactOperator
    {T U V : H →L[ℂ] H} (hT : IsClosed (T.range : Set H)) (hsplit : IsProperSplitting T U V)
    (hpos : 0 ≤ T.moorePenrose hT ∘L V)
    (hcomp : IsCompactOperator (U.moorePenrose (hsplit.isClosed_range hT) ∘L V)) :
    ProperSplittingConverges T U V hT hsplit ∧
      opSpectralRadius (U.moorePenrose (hsplit.isClosed_range hT) ∘L V) =
        opSpectralRadius (T.moorePenrose hT ∘L V) /
          (1 + opSpectralRadius (T.moorePenrose hT ∘L V)) ∧
      opSpectralRadius (T.moorePenrose hT ∘L V) /
        (1 + opSpectralRadius (T.moorePenrose hT ∘L V)) < 1 := by
  let hU := hsplit.isClosed_range hT
  let A := T.moorePenrose hT ∘L V
  let B := U.moorePenrose hU ∘L V
  have hcomp_tfae := properSplitting_isCompactOperator_tfae hT hsplit
  dsimp only at hcomp_tfae
  have hcompA : IsCompactOperator A := (hcomp_tfae.out 2 1).mp hcomp
  have hposB : 0 ≤ B := properSplitting_pos_imp_lower hT hsplit hpos
  have hu : IsUnit (1 - B) := isUnit_one_sub_moorePenrose_comp hT hsplit
  have hA_invB : A = Ring.inverse (1 - B) ∘L B := by
    change T.moorePenrose hT ∘L V = Ring.inverse (1 - B) ∘L (U.moorePenrose hU ∘L V)
    rw [moorePenrose_eq_inv_one_sub_comp hT hsplit, ContinuousLinearMap.comp_assoc]
  have hone_sub_A : (1 - B) ∘L A = B := by
    calc (1 - B) ∘L A
        = ((1 - B) * Ring.inverse (1 - B)) ∘L B := by
            rw [hA_invB, ← ContinuousLinearMap.comp_assoc, ContinuousLinearMap.mul_def]
      _ = (1 : H →L[ℂ] H) ∘L B := by rw [Ring.mul_inverse_cancel (1 - B) hu]
      _ = B := by rw [← ContinuousLinearMap.mul_def, one_mul]
  have hA_rel : ∀ x : H, A x = B x + B (A x) := fun x ↦ by
    have h := DFunLike.congr_fun hone_sub_A x
    simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self] at h
    exact eq_add_of_sub_eq h
  have hrhoA_nonneg : 0 ≤ opSpectralRadius A := opSpectralRadius_nonneg A
  have hlt_one : opSpectralRadius A / (1 + opSpectralRadius A) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hupper : opSpectralRadius B ≤ opSpectralRadius A / (1 + opSpectralRadius A) := by
    rcases eq_or_lt_of_le (opSpectralRadius_nonneg B) with hB0 | hB_pos
    · rw [← hB0]
      exact div_nonneg hrhoA_nonneg (by linarith)
    · have hnt : Nontrivial (H →L[ℂ] H) := by
        by_contra hnot
        rw [not_nontrivial_iff_subsingleton] at hnot
        have h0 : opSpectralRadius B = 0 := by
          rw [opSpectralRadius_def, spectrum.SpectralRadius.of_subsingleton, ENNReal.toReal_zero]
        linarith
      obtain ⟨w, hw_spec, hw_norm_eq⟩ := spectrum.exists_nnNorm_eq_spectralRadius B
      have hw_norm : ‖w‖ = opSpectralRadius B := by
        rw [opSpectralRadius_def, ← hw_norm_eq, ENNReal.coe_toReal, coe_nnNorm]
      have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (hw_norm.symm ▸ hB_pos.ne')
      have heigB : Module.End.HasEigenvalue (B : Module.End ℂ H) w :=
        (hcomp.hasEigenvalue_iff_mem_spectrum hw_ne).mpr hw_spec
      obtain ⟨hw_real, hs_pos⟩ := eq_ofReal_pos_of_hasEigenvalue_of_nonneg hposB hw_ne heigB
      let s : ℝ := ‖w‖
      rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at heigB
      obtain ⟨x, hx_mem, hx_ne⟩ := heigB
      rw [Module.End.mem_eigenspace_iff] at hx_mem
      have hBx : B x = (s : ℂ) • x := by simpa [s, ← hw_real] using hx_mem
      have hs_ne_one : s ≠ 1 := by
        intro hs1
        have h1Bx : (1 - B) x = 0 := by
          simp [sub_apply, one_apply_eq_self, hBx, hs1]
        have hx0 : x = 0 := by
          calc x = (Ring.inverse (1 - B) * (1 - B)) x := by
                  rw [Ring.inverse_mul_cancel (1 - B) hu, one_apply_eq_self]
            _ = Ring.inverse (1 - B) ((1 - B) x) := rfl
            _ = 0 := by rw [h1Bx, map_zero]
        exact hx_ne hx0
      have h1s_ne : ((1 - s : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast sub_ne_zero.mpr hs_ne_one.symm
      have hinv_x : Ring.inverse (1 - B) x = (((1 - s : ℝ)⁻¹ : ℝ) : ℂ) • x := by
        have h1Bx : (1 - B) x = ((1 - s : ℝ) : ℂ) • x := by
          rw [sub_apply, one_apply_eq_self, hBx, Complex.ofReal_sub, Complex.ofReal_one,
            sub_smul, one_smul]
        have happly : ((1 - s : ℝ) : ℂ) • Ring.inverse (1 - B) x = x := by
          calc ((1 - s : ℝ) : ℂ) • Ring.inverse (1 - B) x
              = Ring.inverse (1 - B) (((1 - s : ℝ) : ℂ) • x) := (map_smul _ _ _).symm
            _ = Ring.inverse (1 - B) ((1 - B) x) := by rw [← h1Bx]
            _ = (Ring.inverse (1 - B) * (1 - B)) x := rfl
            _ = x := by rw [Ring.inverse_mul_cancel (1 - B) hu, one_apply_eq_self]
        calc Ring.inverse (1 - B) x
            = (((1 - s : ℝ) : ℂ)⁻¹ * ((1 - s : ℝ) : ℂ)) • Ring.inverse (1 - B) x := by
                rw [inv_mul_cancel₀ h1s_ne, one_smul]
          _ = (((1 - s : ℝ)⁻¹ : ℝ) : ℂ) • x := by
                rw [mul_smul, happly, Complex.ofReal_inv]
      let lam : ℝ := s / (1 - s)
      have hAx : A x = (lam : ℂ) • x := by
        calc A x = Ring.inverse (1 - B) (B x) := DFunLike.congr_fun hA_invB x
          _ = (s : ℂ) • Ring.inverse (1 - B) x := by rw [hBx, map_smul]
          _ = (lam : ℂ) • x := by
                dsimp only [lam]
                rw [hinv_x, smul_smul, div_eq_mul_inv, Complex.ofReal_mul]
      have hlam_ne : (lam : ℂ) ≠ 0 := by
        exact_mod_cast div_ne_zero hs_pos.ne' (sub_ne_zero.mpr hs_ne_one.symm)
      have heigA : Module.End.HasEigenvalue (A : Module.End ℂ H) (lam : ℂ) := by
        rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
        exact ⟨x, Module.End.mem_eigenspace_iff.mpr hAx, hx_ne⟩
      obtain ⟨hlam_real, _⟩ := eq_ofReal_pos_of_hasEigenvalue_of_nonneg hpos hlam_ne heigA
      have hlam_nonneg : 0 ≤ lam := by
        have hlam_eq : lam = ‖(lam : ℂ)‖ := Complex.ofReal_injective hlam_real
        exact hlam_eq ▸ norm_nonneg (lam : ℂ)
      have h1s_pos : 0 < 1 - s := by
        by_contra hle
        push Not at hle
        have hneg : lam < 0 :=
          div_neg_of_pos_of_neg hs_pos (lt_of_le_of_ne hle (sub_ne_zero.mpr hs_ne_one.symm))
        linarith
      have hlam_spec : (lam : ℂ) ∈ spectrum ℂ A :=
        (hcompA.hasEigenvalue_iff_mem_spectrum hlam_ne).mp heigA
      have hlam_le_rho : lam ≤ opSpectralRadius A := by
        have hnorm_le := norm_le_opSpectralRadius_of_mem_spectrum hlam_spec
        rwa [Complex.norm_real, Real.norm_of_nonneg hlam_nonneg] at hnorm_le
      have hs_eq : s = lam / (1 + lam) := by
        have h1lam : 1 + lam = (1 - s)⁻¹ := by
          dsimp [lam]
          field_simp [h1s_pos.ne']
          ring
        dsimp [lam]
        rw [h1lam, div_inv_eq_mul, div_mul_cancel₀ _ h1s_pos.ne']
      rw [← hw_norm, show ‖w‖ = s from rfl, hs_eq]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  have hlower : opSpectralRadius A / (1 + opSpectralRadius A) ≤ opSpectralRadius B := by
    rcases eq_or_lt_of_le hrhoA_nonneg with hA0 | hA_pos
    · rw [← hA0, zero_div]
      exact opSpectralRadius_nonneg B
    · have hnt : Nontrivial (H →L[ℂ] H) := by
        by_contra hnot
        rw [not_nontrivial_iff_subsingleton] at hnot
        have h0 : opSpectralRadius A = 0 := by
          rw [opSpectralRadius_def, spectrum.SpectralRadius.of_subsingleton, ENNReal.toReal_zero]
        linarith
      obtain ⟨z, hz_spec, hz_norm_eq⟩ := spectrum.exists_nnNorm_eq_spectralRadius A
      have hz_norm : ‖z‖ = opSpectralRadius A := by
        rw [opSpectralRadius_def, ← hz_norm_eq, ENNReal.coe_toReal, coe_nnNorm]
      have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (hz_norm.symm ▸ hA_pos.ne')
      have heigA : Module.End.HasEigenvalue (A : Module.End ℂ H) z :=
        (hcompA.hasEigenvalue_iff_mem_spectrum hz_ne).mpr hz_spec
      obtain ⟨hz_real, _⟩ := eq_ofReal_pos_of_hasEigenvalue_of_nonneg hpos hz_ne heigA
      let r : ℝ := opSpectralRadius A
      rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at heigA
      obtain ⟨x, hx_mem, hx_ne⟩ := heigA
      rw [Module.End.mem_eigenspace_iff] at hx_mem
      have hAx : A x = (r : ℂ) • x := by simpa [r, ← hz_norm, ← hz_real] using hx_mem
      have h1r_pos : 0 < 1 + r := by linarith
      have h1r_ne : ((1 + r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1r_pos.ne'
      have hBx : B x = ((r / (1 + r) : ℝ) : ℂ) • x := by
        have hrel := hA_rel x
        rw [hAx, map_smul] at hrel
        have hcomb : ((1 + r : ℝ) : ℂ) • B x = (r : ℂ) • x := by
          calc ((1 + r : ℝ) : ℂ) • B x
              = B x + (r : ℂ) • B x := by
                  rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
            _ = (r : ℂ) • x := hrel.symm
        calc B x = (((1 + r : ℝ) : ℂ)⁻¹ * ((1 + r : ℝ) : ℂ)) • B x := by
                rw [inv_mul_cancel₀ h1r_ne, one_smul]
          _ = ((r / (1 + r) : ℝ) : ℂ) • x := by
                rw [mul_smul, hcomb, smul_smul, div_eq_inv_mul, Complex.ofReal_mul,
                  Complex.ofReal_inv]
      let mu : ℝ := r / (1 + r)
      have hmu_pos : 0 < mu := div_pos hA_pos h1r_pos
      have hmu_ne : (mu : ℂ) ≠ 0 := by exact_mod_cast hmu_pos.ne'
      have heigB : Module.End.HasEigenvalue (B : Module.End ℂ H) (mu : ℂ) := by
        rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
        exact ⟨x, Module.End.mem_eigenspace_iff.mpr hBx, hx_ne⟩
      have hmu_spec : (mu : ℂ) ∈ spectrum ℂ B :=
        (hcomp.hasEigenvalue_iff_mem_spectrum hmu_ne).mp heigB
      have hnorm_le := norm_le_opSpectralRadius_of_mem_spectrum hmu_spec
      rwa [Complex.norm_real, Real.norm_of_nonneg hmu_pos.le] at hnorm_le
  have heq : opSpectralRadius B = opSpectralRadius A / (1 + opSpectralRadius A) :=
    le_antisymm hupper hlower
  refine ⟨?_, heq, hlt_one⟩
  rw [properSplittingConverges_iff]
  exact heq.trans_lt hlt_one

/-- Sufficient convergence criterion and exact spectral-radius formula for a general proper
splitting `T = U - V` of a closed-range operator `T` stated directly in terms of `U⁺ ∘L V` under
the positivity condition `0 ≤ U⁺ ∘L T`: if `0 ≤ U⁺ ∘L T`, `0 ≤ U⁺ ∘L V`, and `U⁺ ∘L V` is compact,
then the proper splitting converges and
`ρ(U⁺ ∘L V) = ρ(T⁺ ∘L V) / (1 + ρ(T⁺ ∘L V)) < 1`. -/
theorem properSplittingConverges_of_nonneg_of_isCompactOperator {T U V : H →L[ℂ] H}
    (hT : IsClosed (T.range : Set H)) (hsplit : IsProperSplitting T U V)
    (hUT : 0 ≤ U.moorePenrose (hsplit.isClosed_range hT) ∘L T)
    (hpos : 0 ≤ U.moorePenrose (hsplit.isClosed_range hT) ∘L V)
    (hcomp : IsCompactOperator (U.moorePenrose (hsplit.isClosed_range hT) ∘L V)) :
    ProperSplittingConverges T U V hT hsplit ∧
      opSpectralRadius (U.moorePenrose (hsplit.isClosed_range hT) ∘L V) =
        opSpectralRadius (T.moorePenrose hT ∘L V) /
          (1 + opSpectralRadius (T.moorePenrose hT ∘L V)) ∧
      opSpectralRadius (T.moorePenrose hT ∘L V) /
        (1 + opSpectralRadius (T.moorePenrose hT ∘L V)) < 1 := by
  have h6 := properSplitting_pos_all_six_tfae_of_nonneg_moorePenrose_comp hT hsplit hUT
  dsimp only at h6
  have hTV : 0 ≤ T.moorePenrose hT ∘L V := (h6.out 2 1).mp hpos
  exact properSplittingConverges_of_nonneg_moorePenrose_comp_of_isCompactOperator
    hT hsplit hTV hcomp

end GeneralSplitting

end Papers.arxiv_2403_10247
