module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joyce Oliveira dos Santos, Francisco Márcio
   Barboza, "Noise Removal in One-Dimensional Signals using Iterative Shrinkage Total Variation
   Algorithm", arXiv:2410.08404, https://arxiv.org/abs/2410.08404. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalSplitting.Operators
public import Papers.arxiv_2410_08404.Duality

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.ProximalSplitting.PerturbedKM
import TauCeti.Analysis.Calculus.Gradient

/-!
# Convergence, Averagedness, and Rate Analysis for 1D TV Iterative Clipping (Algorithm 1)

This module proves the full convergence theory and quantitative primal–dual rates for the
iterative clipping / shrinkage total variation algorithm of `arXiv:2410.08404` (*"Noise Removal in
One-Dimensional Signals using Iterative Shrinkage Total Variation Algorithm"*):

1. **Smoothness of the quadratic dual objective**: convexity, exact Fréchet derivative and Hilbert
   gradient `-diffOp N (primalFromDual y z)` of `dualHalfObj y`, and `4`-Lipschitz continuity of the
   dual gradient (`TauCeti.HasLipschitzGrad 4`).
2. **Proximal-gradient identification and injectivity of `diffAdjoint`**: identification of the
   Euclidean box projection onto `dualBox N lam` with `TauCeti.proximalMap` of the extended-real
   indicator `TauCeti.erealIndicator (dualBox N lam)`, identification of `clipTVStep` and
   `clipTVIter` with `TauCeti.proxGradStep` and `TauCeti.proxGradIter`, equivalence between fixed
   points of `clipTVStep` and dual optimality, and global injectivity of `diffAdjoint N` (yielding
   uniqueness of the KKT dual optimum).
3. **Averagedness and strong convergence**: `clipTVStep y lam alpha` is `2 / (4 - 4 * alpha⁻¹)`-
   averaged for every `2 < alpha` and `0 ≤ lam` (in particular `(2 / 3)`-averaged for Algorithm 1
   at `alpha = 4`), so `clipTVIter y lam alpha z₀` converges strongly to the unique dual solution
   `zStar`, `primalFromDual y (clipTVIter ...)` converges to the unique primal minimizer `xStar`,
   and `clipTVObjSeq` converges to `tvDenoiseObj y lam xStar`.
4. **Sublinear $O(1 / k)$ primal–dual rates and Algorithm 1 specialization**: for `4 ≤ alpha`, the
   dual values decrease monotonically for `1 ≤ k` and satisfy both
   `dualHalfObj y (z_k) - dualHalfObj y zStar ≤ alpha * ‖z₀ - zStar‖ ^ 2 / (2 * k)` and the
   squared primal reconstruction bound `‖x_k - xStar‖ ^ 2 ≤ alpha * ‖z₀ - zStar‖ ^ 2 / k`.
5. **Non-vacuity step-signal witness**: explicit nontrivial `4`-sample step signal
   `y = !₂[0, 0, 2, 2]` with `lam = 1`, exact closed-form primal and dual optima `xStar` and
   `zStar`, and active boundary / interior coordinates verifying every convergence conclusion.

## Main declarations

- `Papers.arxiv_2410_08404.convexOn_dualHalfObj`,
  `Papers.arxiv_2410_08404.hasFDerivAt_dualHalfObj`,
  `Papers.arxiv_2410_08404.hasGradientAt_dualHalfObj`,
  `Papers.arxiv_2410_08404.hasLipschitzGrad_dualHalfObj`.
- `Papers.arxiv_2410_08404.diffAdjoint_injective`,
  `Papers.arxiv_2410_08404.proximalMap_erealIndicator_dualBox`,
  `Papers.arxiv_2410_08404.clipTVStep_eq_proxGradStep`,
  `Papers.arxiv_2410_08404.clipTVIter_eq_proxGradIter`,
  `Papers.arxiv_2410_08404.isFixedPt_clipTVStep_iff_isMinOn_dualHalfObj`,
  `Papers.arxiv_2410_08404.isFixedPt_clipTVStep_iff_isMaxOn_tvDualObj`,
  `Papers.arxiv_2410_08404.exists_isFixedPt_clipTVStep`,
  `Papers.arxiv_2410_08404.primalFromDual_eq_of_isFixedPt_clipTVStep`.
- `Papers.arxiv_2410_08404.isAveraged_clipTVStep`,
  `Papers.arxiv_2410_08404.isAveraged_clipTVStep_four`,
  `Papers.arxiv_2410_08404.tendsto_clipTVIter`,
  `Papers.arxiv_2410_08404.tendsto_primalFromDual_clipTVIter`,
  `Papers.arxiv_2410_08404.tendsto_clipTVObjSeq`.
- `Papers.arxiv_2410_08404.antitone_dualHalfObj_clipTVIter`,
  `Papers.arxiv_2410_08404.dualHalfObj_clipTVIter_sub_le`,
  `Papers.arxiv_2410_08404.norm_primalFromDual_clipTVIter_sub_sq_le`,
  `Papers.arxiv_2410_08404.algorithm1_converges`,
  `Papers.arxiv_2410_08404.algorithm1_step_signal_witness`.

## Source correspondence

Anchored to `templateArxiv.tex` (`arXiv:2410.08404`):

- `\label{Função Custo}` and `\label{FunçaoCustoSimplificad}` (§§2.2–2.3): convergence of the
  reconstructed signals `primalFromDual y (clipTVIter ...)` and primal objective values
  `clipTVObjSeq` to the unique global minimum of `tvDenoiseObj y lam`.
- `\label{algoritmoRecorte}` (§3, Algorithm 1): proximal-gradient characterization of
  `clipTVStep`, averagedness for `2 < α` (`(2 / 3)`-averagedness at `α = 4`), convergence of
  `algorithm1Iter` and `clipTVObjSeq y lam 4 0`, and $O(1 / k)$ error bounds.
- `\label{sec:resultados}` (§4.1, Step Signal): nontrivial step-signal witness
  `algorithm1_step_signal_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2410_08404

/-! ### 1. Convexity, gradient, and `4`-smoothness of `dualHalfObj` -/

section SmoothDualGeometry

/-- Convexity of `dualHalfObj y` on `Set.univ`. -/
theorem convexOn_dualHalfObj (N : ℕ) (y : EuclideanSpace ℝ (Fin N)) :
    ConvexOn ℝ Set.univ (dualHalfObj y) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [dualHalfObj_def, smul_eq_mul]
  let u : EuclideanSpace ℝ (Fin N) := y - diffAdjoint N z₁
  let v : EuclideanSpace ℝ (Fin N) := y - diffAdjoint N z₂
  have hcomb : y - diffAdjoint N (a • z₁ + b • z₂) = a • u + b • v := by
    dsimp only [u, v]
    rw [map_add, map_smul, map_smul]
    conv_lhs => rw [← one_smul ℝ y, ← hab, add_smul]
    module
  rw [hcomb]
  have htri : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ :=
    (norm_add_le _ _).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq : ‖a • u + b • v‖ ^ 2 ≤ (a * ‖u‖ + b * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - (a * ‖u‖ + b * ‖v‖) ^ 2 =
      a * b * (‖u‖ - ‖v‖) ^ 2 := by
    conv_lhs => rw [← mul_one (a * ‖u‖ ^ 2), ← mul_one (b * ‖v‖ ^ 2), ← hab]
    ring
  have hquad : (a * ‖u‖ + b * ‖v‖) ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg (‖u‖ - ‖v‖), mul_nonneg ha hb]
  linarith

/-- Continuity of `dualHalfObj y`. -/
@[continuity, fun_prop]
theorem continuous_dualHalfObj {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) :
    Continuous (dualHalfObj y) := by
  rw [show dualHalfObj y = fun z ↦ (1 / 2 : ℝ) * ‖y - diffAdjoint N z‖ ^ 2 from
    funext (dualHalfObj_def y)]
  exact continuous_const.mul
    ((continuous_const.sub (diffAdjoint N).continuous).norm.pow 2)

/-- Fréchet derivative of `dualHalfObj y` at `z`: `innerSL ℝ (-diffOp N (primalFromDual y z))`. -/
theorem hasFDerivAt_dualHalfObj {N : ℕ} (y : EuclideanSpace ℝ (Fin N))
    (z : EuclideanSpace ℝ (Fin (N - 1))) :
    HasFDerivAt (dualHalfObj y) (innerSL ℝ (-diffOp N (primalFromDual y z))) z := by
  have hnorm : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - y‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
        ((2 : ℝ) • (diffAdjoint N z - y)))
      (diffAdjoint N z) :=
    (TauCeti.hasGradientAt_norm_sq_sub y (diffAdjoint N z)).hasFDerivAt
  have hcomp : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin (N - 1)) ↦ (1 / 2 : ℝ) * ‖diffAdjoint N w - y‖ ^ 2)
      ((1 / 2 : ℝ) • ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
        ((2 : ℝ) • (diffAdjoint N z - y))).comp (diffAdjoint N :
          EuclideanSpace ℝ (Fin (N - 1)) →L[ℝ] EuclideanSpace ℝ (Fin N)))) z :=
    (hnorm.comp z (diffAdjoint N).hasFDerivAt).const_mul (1 / 2 : ℝ)
  have heq : (fun w ↦ (1 / 2 : ℝ) * ‖diffAdjoint N w - y‖ ^ 2) = dualHalfObj y := by
    funext w
    rw [dualHalfObj_def, norm_sub_rev]
  rw [heq] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, smul_eq_mul]
  rw [real_inner_smul_left, primalFromDual_def, inner_neg_left, inner_diffOp_eq_diffAdjoint,
    ← inner_neg_left, neg_sub]
  ring

/-- Hilbert gradient of `dualHalfObj y` at `z` is `-diffOp N (primalFromDual y z)`. -/
theorem hasGradientAt_dualHalfObj {N : ℕ} (y : EuclideanSpace ℝ (Fin N))
    (z : EuclideanSpace ℝ (Fin (N - 1))) :
    HasGradientAt (dualHalfObj y) (-diffOp N (primalFromDual y z)) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_dualHalfObj y z).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply]

/-- **Global `4`-smoothness of `dualHalfObj y`**: `dualHalfObj y` has `4`-Lipschitz gradient
`fun z ↦ -diffOp N (primalFromDual y z)` on `EuclideanSpace ℝ (Fin (N - 1))`. -/
theorem hasLipschitzGrad_dualHalfObj (N : ℕ) (y : EuclideanSpace ℝ (Fin N)) :
    TauCeti.HasLipschitzGrad 4 (dualHalfObj y) (fun z ↦ -diffOp N (primalFromDual y z)) := by
  refine ⟨by norm_num, hasFDerivAt_dualHalfObj y, fun z₁ z₂ ↦ ?_⟩
  have hdiff : (-diffOp N (primalFromDual y z₁)) - (-diffOp N (primalFromDual y z₂)) =
      diffOp N (diffAdjoint N (z₁ - z₂)) := by
    rw [primalFromDual_def, primalFromDual_def]
    simp only [map_sub]
    abel
  rw [hdiff]
  calc
    ‖diffOp N (diffAdjoint N (z₁ - z₂))‖
        ≤ 2 * ‖diffAdjoint N (z₁ - z₂)‖ := norm_diffOp_le_two N _
    _ ≤ 2 * (2 * ‖z₁ - z₂‖) :=
        mul_le_mul_of_nonneg_left (norm_diffAdjoint_le_two N _) zero_le_two
    _ = 4 * ‖z₁ - z₂‖ := by ring

end SmoothDualGeometry

/-! ### 2. Injectivity of `diffAdjoint`, proximal identification, and fixed points -/

section ProximalAndFixedPoints

/-- Global injectivity of `diffAdjoint N` for every signal length `N : ℕ`. -/
theorem diffAdjoint_injective (N : ℕ) : Function.Injective (diffAdjoint N) := by
  intro z₁ z₂ hz
  ext i
  have hcoord : ∀ (k : ℕ) (hk : k < N - 1), z₁ ⟨k, hk⟩ = z₂ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hN : 2 ≤ N := by omega
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x ⟨0, by omega⟩) hz
      rw [diffAdjoint_apply_zero hN z₁, diffAdjoint_apply_zero hN z₂] at h0
      linarith
    | succ m ih =>
      intro hm
      have hm0 : m < N - 1 := by omega
      have hm_ih := ih hm0
      have hstep := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x ⟨m + 1, by omega⟩) hz
      rw [diffAdjoint_apply_interior z₁ (Nat.succ_pos m) (by omega),
        diffAdjoint_apply_interior z₂ (Nat.succ_pos m) (by omega)] at hstep
      have hprev : z₁ ⟨m, hm0⟩ = z₂ ⟨m, hm0⟩ := hm_ih
      change -(z₁ ⟨m + 1, hm⟩ - z₁ ⟨m, hm0⟩) = -(z₂ ⟨m + 1, hm⟩ - z₂ ⟨m, hm0⟩) at hstep
      linarith
  exact hcoord i.val i.isLt

/-- Identification of the Euclidean box projection onto `dualBox N lam` with `TauCeti.proximalMap`
of `TauCeti.erealIndicator (dualBox N lam)` for every positive step `0 < γ`. -/
theorem proximalMap_erealIndicator_dualBox {N : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) {γ : ℝ≥0}
    (hγ : 0 < γ) (w : EuclideanSpace ℝ (Fin (N - 1))) :
    TauCeti.proximalMap (TauCeti.erealIndicator (dualBox N lam)) γ w =
      BoxProjection.extendedEuclideanBoxProj (fun _ ↦ ((-(lam / 2) : ℝ) : EReal))
        (fun _ ↦ ((lam / 2 : ℝ) : EReal)) w := by
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (isProper_erealIndicator_dualBox hlam)
      (convex_epigraph_erealIndicator_dualBox N lam)
      (lowerSemicontinuous_erealIndicator_dualBox N lam) hγ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential (isProper_erealIndicator_dualBox hlam)
      (convex_epigraph_erealIndicator_dualBox N lam) hγ]
  have hvi := BoxProjection.isVariationalInequalitySol_extendedEuclideanBoxProj
    (isExtendedBox_dualBox N hlam) w
  rw [← dualBox_def] at hvi
  set p := BoxProjection.extendedEuclideanBoxProj (fun _ : Fin (N - 1) ↦ ((-(lam / 2) : ℝ) : EReal))
    (fun _ : Fin (N - 1) ↦ ((lam / 2 : ℝ) : EReal)) w
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨TauCeti.erealIndicator_ne_bot _ _,
    TauCeti.erealIndicator_of_mem hvi.1 ▸ EReal.zero_ne_top, fun z' ↦ ?_⟩
  by_cases hz' : z' ∈ dualBox N lam
  · rw [TauCeti.erealIndicator_of_mem hvi.1, TauCeti.erealIndicator_of_mem hz', zero_add,
      innerₗ_apply_apply, real_inner_smul_right, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    have hineq : 0 ≤ ⟪p - w, z' - p⟫_ℝ := hvi.2 z' hz'
    have hcomm : ⟪z' - p, w - p⟫_ℝ = -⟪p - w, z' - p⟫_ℝ := by
      rw [real_inner_comm, show w - p = -(p - w) by abel, inner_neg_left]
    have hγ_nonneg : 0 ≤ (γ : ℝ)⁻¹ := inv_nonneg.mpr (NNReal.coe_nonneg γ)
    have hprod : (γ : ℝ)⁻¹ * ⟪z' - p, w - p⟫_ℝ ≤ 0 := by
      rw [hcomm]
      exact mul_nonpos_of_nonneg_of_nonpos hγ_nonneg (neg_nonpos.mpr hineq)
    exact hprod
  · rw [TauCeti.erealIndicator_of_notMem hz']
    exact le_top

/-- Identification of `clipTVStep y lam alpha` with a forward–backward proximal-gradient step
`TauCeti.proxGradStep` minimizing `dualHalfObj y + erealIndicator (dualBox N lam)`. -/
theorem clipTVStep_eq_proxGradStep {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) {lam : ℝ} (hlam : 0 ≤ lam)
    {alpha : ℝ} (halpha : 0 < alpha) (z : EuclideanSpace ℝ (Fin (N - 1))) :
    clipTVStep y lam alpha z =
      TauCeti.proxGradStep (fun w ↦ -diffOp N (primalFromDual y w))
        (TauCeti.erealIndicator (dualBox N lam))
        (⟨alpha⁻¹, inv_nonneg.mpr halpha.le⟩ : ℝ≥0) z := by
  let γ : ℝ≥0 := ⟨alpha⁻¹, inv_nonneg.mpr halpha.le⟩
  have hstep : 0 < γ := inv_pos.mpr halpha
  have hcoe : (γ : ℝ) = alpha⁻¹ := rfl
  change clipTVStep y lam alpha z =
    TauCeti.proxGradStep (fun w ↦ -diffOp N (primalFromDual y w))
      (TauCeti.erealIndicator (dualBox N lam)) γ z
  rw [TauCeti.proxGradStep_def, proximalMap_erealIndicator_dualBox hlam hstep, clipTVStep_def]
  congr 1
  rw [hcoe, smul_neg, sub_neg_eq_add]

/-- Identification of `clipTVIter y lam alpha z₀` with `TauCeti.proxGradIter`. -/
theorem clipTVIter_eq_proxGradIter {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) {lam : ℝ} (hlam : 0 ≤ lam)
    {alpha : ℝ} (halpha : 0 < alpha) (z₀ : EuclideanSpace ℝ (Fin (N - 1))) (k : ℕ) :
    clipTVIter y lam alpha z₀ k =
      TauCeti.proxGradIter (fun w ↦ -diffOp N (primalFromDual y w))
        (TauCeti.erealIndicator (dualBox N lam))
        (⟨alpha⁻¹, inv_nonneg.mpr halpha.le⟩ : ℝ≥0) z₀ k := by
  let γ : ℝ≥0 := ⟨alpha⁻¹, inv_nonneg.mpr halpha.le⟩
  change clipTVIter y lam alpha z₀ k =
    TauCeti.proxGradIter (fun w ↦ -diffOp N (primalFromDual y w))
      (TauCeti.erealIndicator (dualBox N lam)) γ z₀ k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [clipTVIter_succ, TauCeti.proxGradIter_succ, ih]
    exact clipTVStep_eq_proxGradStep y hlam halpha _

/-- Fixed-point characterization of `clipTVStep`: `z` is a fixed point of `clipTVStep y lam alpha`
if and only if `z ∈ dualBox N lam` minimizes `dualHalfObj y` over `dualBox N lam`. -/
theorem isFixedPt_clipTVStep_iff_isMinOn_dualHalfObj {N : ℕ} (y : EuclideanSpace ℝ (Fin N))
    {lam : ℝ} (hlam : 0 ≤ lam) {alpha : ℝ} (halpha : 0 < alpha)
    (z : EuclideanSpace ℝ (Fin (N - 1))) :
    Function.IsFixedPt (clipTVStep y lam alpha) z ↔
      IsMinOn (dualHalfObj y) (dualBox N lam) z ∧ z ∈ dualBox N lam := by
  let γ : ℝ≥0 := ⟨alpha⁻¹, inv_nonneg.mpr halpha.le⟩
  have hstep : 0 < γ := inv_pos.mpr halpha
  change clipTVStep y lam alpha z = z ↔ _
  rw [clipTVStep_eq_proxGradStep y hlam halpha]
  change TauCeti.proxGradStep (fun w ↦ -diffOp N (primalFromDual y w))
      (TauCeti.erealIndicator (dualBox N lam)) γ z = z ↔ _
  rw [TauCeti.proxGradStep_eq_self_iff_forall_erealCompositeObj_le
      (isProper_erealIndicator_dualBox hlam) (lowerSemicontinuous_erealIndicator_dualBox N lam)
      (convex_epigraph_erealIndicator_dualBox N lam) hstep (convexOn_dualHalfObj N y)
      (hasFDerivAt_dualHalfObj y)]
  constructor
  · intro hmin
    have h0 := hmin 0
    rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def,
      TauCeti.erealIndicator_of_mem (zero_mem_dualBox hlam), add_zero] at h0
    have hz_ne_top : TauCeti.erealIndicator (dualBox N lam) z ≠ ⊤ := by
      intro htop
      rw [htop, EReal.coe_add_top, top_le_iff] at h0
      exact EReal.coe_ne_top _ h0
    have hz_mem : z ∈ dualBox N lam :=
      not_not.mp (TauCeti.erealIndicator_eq_top_iff.not.mp hz_ne_top)
    refine ⟨fun w hw ↦ ?_, hz_mem⟩
    have hwle := hmin w
    rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def,
      TauCeti.erealIndicator_of_mem hz_mem, TauCeti.erealIndicator_of_mem hw,
      add_zero, add_zero, EReal.coe_le_coe_iff] at hwle
    exact hwle
  · rintro ⟨hmin, hz_mem⟩ w
    rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def,
      TauCeti.erealIndicator_of_mem hz_mem, add_zero]
    by_cases hw : w ∈ dualBox N lam
    · rw [TauCeti.erealIndicator_of_mem hw, add_zero, EReal.coe_le_coe_iff]
      exact hmin hw
    · rw [TauCeti.erealIndicator_of_notMem hw, EReal.coe_add_top]
      exact le_top

/-- Fixed-point characterization in terms of the concave dual objective `tvDualObj y`: `z` is a
fixed point of `clipTVStep y lam alpha` if and only if `z ∈ dualBox N lam` maximizes `tvDualObj y`
on `dualBox N lam`. -/
theorem isFixedPt_clipTVStep_iff_isMaxOn_tvDualObj {N : ℕ} (y : EuclideanSpace ℝ (Fin N))
    {lam : ℝ} (hlam : 0 ≤ lam) {alpha : ℝ} (halpha : 0 < alpha)
    (z : EuclideanSpace ℝ (Fin (N - 1))) :
    Function.IsFixedPt (clipTVStep y lam alpha) z ↔
      IsMaxOn (tvDualObj y) (dualBox N lam) z ∧ z ∈ dualBox N lam := by
  rw [isFixedPt_clipTVStep_iff_isMinOn_dualHalfObj y hlam halpha z]
  refine and_congr_left' ⟨fun hmin w hw ↦ ?_, fun hmax w hw ↦ ?_⟩
  · have hle : dualHalfObj y z ≤ dualHalfObj y w := hmin hw
    change tvDualObj y w ≤ tvDualObj y z
    rw [tvDualObj_eq_norm_sq_sub_two_mul_dualHalfObj,
      tvDualObj_eq_norm_sq_sub_two_mul_dualHalfObj]
    linarith
  · have hwle : tvDualObj y w ≤ tvDualObj y z := hmax hw
    rw [tvDualObj_eq_norm_sq_sub_two_mul_dualHalfObj,
      tvDualObj_eq_norm_sq_sub_two_mul_dualHalfObj] at hwle
    change dualHalfObj y z ≤ dualHalfObj y w
    linarith

/-- Nonemptiness of the fixed-point set of `clipTVStep y lam alpha` for all `0 ≤ lam` and
`0 < alpha`. -/
theorem exists_isFixedPt_clipTVStep {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) {lam : ℝ}
    (hlam : 0 ≤ lam) {alpha : ℝ} (halpha : 0 < alpha) :
    (Function.fixedPoints (clipTVStep y lam alpha)).Nonempty := by
  obtain ⟨zStar, hz_mem, hz_min⟩ := (isCompact_dualBox N lam).exists_isMinOn
    (nonempty_dualBox N hlam) (continuous_dualHalfObj y).continuousOn
  exact ⟨zStar, (isFixedPt_clipTVStep_iff_isMinOn_dualHalfObj y hlam halpha zStar).mpr
    ⟨hz_min, hz_mem⟩⟩

/-- **Every fixed point of `clipTVStep` reconstructs the unique primal minimizer**: if `zStar` is a
fixed point of `clipTVStep y lam alpha` (`0 ≤ lam`, `0 < alpha`), then `zStar ∈ dualBox N lam`,
`primalFromDual y zStar` minimizes `tvDenoiseObj y lam` on `Set.univ`, and there is zero duality
gap `tvDualObj y zStar = tvDenoiseObj y lam (primalFromDual y zStar)`. -/
theorem primalFromDual_eq_of_isFixedPt_clipTVStep {N : ℕ} {y xStar : EuclideanSpace ℝ (Fin N)}
    {lam alpha : ℝ} (hlam : 0 ≤ lam) (halpha : 0 < alpha)
    (hxStar : IsMinOn (tvDenoiseObj y lam) Set.univ xStar)
    {zStar : EuclideanSpace ℝ (Fin (N - 1))}
    (hzStar : zStar ∈ Function.fixedPoints (clipTVStep y lam alpha)) :
    zStar ∈ dualBox N lam ∧
      primalFromDual y zStar = xStar ∧
      tvDualObj y zStar = tvDenoiseObj y lam xStar := by
  obtain ⟨hmax, hz_mem⟩ :=
    (isFixedPt_clipTVStep_iff_isMaxOn_tvDualObj y hlam halpha zStar).mp hzStar
  obtain ⟨zOpt, hzOpt_mem, hstrong, -, _⟩ :=
    exists_mem_dualBox_tvDualObj_eq_tvDenoiseObj y hlam hxStar
  have hgap : tvDualObj y zStar = tvDenoiseObj y lam xStar :=
    le_antisymm (tvDualObj_le_tvDenoiseObj y xStar hz_mem)
      (hstrong ▸ hmax hzOpt_mem)
  have hnorm_le := norm_primalFromDual_sub_sq_le_of_eq hstrong hz_mem
  have hhalf_eq : dualHalfObj y zStar = dualHalfObj y zOpt := by
    have heq := hgap.trans hstrong.symm
    rw [tvDualObj_eq_norm_sq_sub_two_mul_dualHalfObj,
      tvDualObj_eq_norm_sq_sub_two_mul_dualHalfObj] at heq
    linarith
  rw [hhalf_eq, sub_self, mul_zero] at hnorm_le
  have hx_eq : primalFromDual y zStar = xStar :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_le (sq_nonneg _))))
  exact ⟨hz_mem, hx_eq, hgap⟩

/-- Uniqueness of the fixed point of `clipTVStep y lam alpha` (and hence of the dual KKT optimum),
via `diffAdjoint_injective`. -/
theorem unique_isFixedPt_clipTVStep {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) {lam alpha : ℝ}
    (hlam : 0 ≤ lam) (halpha : 0 < alpha) :
    ∃! zStar : EuclideanSpace ℝ (Fin (N - 1)),
      Function.IsFixedPt (clipTVStep y lam alpha) zStar := by
  obtain ⟨xStar, hxStar, -⟩ := existsUnique_isMinOn_tvDenoiseObj y hlam
  obtain ⟨zStar, hzStar⟩ := exists_isFixedPt_clipTVStep y hlam halpha
  refine ⟨zStar, hzStar, fun z hz ↦ ?_⟩
  have h1 := (primalFromDual_eq_of_isFixedPt_clipTVStep hlam halpha hxStar hzStar).2.1
  have h2 := (primalFromDual_eq_of_isFixedPt_clipTVStep hlam halpha hxStar hz).2.1
  have hadj : diffAdjoint N z = diffAdjoint N zStar := by
    have heq : primalFromDual y z = primalFromDual y zStar := h2.trans h1.symm
    rw [primalFromDual_def, primalFromDual_def] at heq
    exact sub_right_injective heq
  exact diffAdjoint_injective N hadj

end ProximalAndFixedPoints

/-! ### 3. Averagedness of `clipTVStep` and strong convergence of `clipTVIter` -/

section AveragednessAndConvergence

/-- **Averagedness of `clipTVStep`**: for `0 ≤ lam` and `2 < alpha`, `clipTVStep y lam alpha` is
`2 / (4 - 4 * alpha⁻¹)`-averaged. -/
theorem isAveraged_clipTVStep {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) {lam : ℝ} (hlam : 0 ≤ lam)
    {alpha : ℝ} (halpha : 2 < alpha) :
    IsAveraged (2 / (4 - 4 * alpha⁻¹)) (clipTVStep y lam alpha) := by
  have halpha_pos : 0 < alpha := by linarith
  have ht : 0 < alpha⁻¹ := inv_pos.mpr halpha_pos
  let γ : ℝ≥0 := ⟨alpha⁻¹, ht.le⟩
  have htL : alpha⁻¹ < 2 / 4 := by
    rw [show (2 / 4 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ zero_lt_two halpha
  have heq : clipTVStep y lam alpha =
      TauCeti.proxGradStep (fun w ↦ -diffOp N (primalFromDual y w))
        (TauCeti.erealIndicator (dualBox N lam)) γ :=
    funext (clipTVStep_eq_proxGradStep y hlam halpha_pos)
  have havg := PaperLib.Optimization.isAveraged_proxGradStep (L := 4) (t := alpha⁻¹)
    (by norm_num) ht htL (convexOn_dualHalfObj N y) (hasLipschitzGrad_dualHalfObj N y)
    (isProper_erealIndicator_dualBox hlam) (convex_epigraph_erealIndicator_dualBox N lam)
    (lowerSemicontinuous_erealIndicator_dualBox N lam)
  rw [mul_comm alpha⁻¹ 4] at havg
  change IsAveraged (2 / (4 - 4 * alpha⁻¹))
    (TauCeti.proxGradStep (fun w ↦ -diffOp N (primalFromDual y w))
      (TauCeti.erealIndicator (dualBox N lam)) γ) at havg
  rwa [heq]

/-- **Algorithm 1 averagedness (`alpha = 4`)**: `clipTVStep y lam 4` is `(2 / 3)`-averaged. -/
theorem isAveraged_clipTVStep_four {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    IsAveraged (2 / 3 : ℝ) (clipTVStep y lam 4) := by
  have havg := isAveraged_clipTVStep y hlam (by norm_num : (2 : ℝ) < 4)
  have hconst : (2 / (4 - 4 * (4 : ℝ)⁻¹) : ℝ) = 2 / 3 := by norm_num
  rwa [hconst] at havg

/-- **Dual iterate convergence**: for every `y`, `0 ≤ lam`, `2 < alpha`, and initial `z₀`,
`clipTVIter y lam alpha z₀` converges strongly to the unique fixed point `zStar` of `clipTVStep`
(which maximizes `tvDualObj y` on `dualBox N lam`). -/
theorem tendsto_clipTVIter {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) {lam : ℝ} (hlam : 0 ≤ lam)
    {alpha : ℝ} (halpha : 2 < alpha) (z₀ : EuclideanSpace ℝ (Fin (N - 1))) :
    ∃! zStar : EuclideanSpace ℝ (Fin (N - 1)),
      zStar ∈ Function.fixedPoints (clipTVStep y lam alpha) ∧
      Tendsto (clipTVIter y lam alpha z₀) atTop (𝓝 zStar) := by
  have halpha_pos : 0 < alpha := by linarith
  exact PaperLib.Optimization.existsUnique_mem_and_tendsto_of_inexact_isAveraged
    (isAveraged_clipTVStep y hlam halpha) (exists_isFixedPt_clipTVStep y hlam halpha_pos)
    (eps := 0) (x := clipTVIter y lam alpha z₀)
    (fun k ↦ by rw [clipTVIter_succ, Pi.zero_apply, add_zero]) (by simp)

/-- **Primal reconstructed signal convergence**: for `0 ≤ lam` and `2 < alpha`, the primal iterates
`primalFromDual y (clipTVIter y lam alpha z₀ k)` converge to the unique primal minimizer `xStar`
of `tvDenoiseObj y lam`. -/
theorem tendsto_primalFromDual_clipTVIter {N : ℕ} {y xStar : EuclideanSpace ℝ (Fin N)}
    {lam alpha : ℝ} (hlam : 0 ≤ lam) (halpha : 2 < alpha)
    (hxStar : IsMinOn (tvDenoiseObj y lam) Set.univ xStar)
    (z₀ : EuclideanSpace ℝ (Fin (N - 1))) :
    Tendsto (fun k ↦ primalFromDual y (clipTVIter y lam alpha z₀ k)) atTop (𝓝 xStar) := by
  obtain ⟨zStar, ⟨hzStar_fix, hlim⟩, -⟩ := tendsto_clipTVIter y hlam halpha z₀
  have halpha_pos : 0 < alpha := by linarith
  have hx_eq := (primalFromDual_eq_of_isFixedPt_clipTVStep hlam halpha_pos hxStar hzStar_fix).2.1
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin (N - 1)) ↦ primalFromDual y z) := by
    rw [show (fun z : EuclideanSpace ℝ (Fin (N - 1)) ↦ primalFromDual y z) =
        fun z ↦ y - diffAdjoint N z from funext (primalFromDual_def y)]
    exact continuous_const.sub (diffAdjoint N).continuous
  rw [← hx_eq]
  exact (hcont.tendsto zStar).comp hlim

/-- **Primal objective convergence**: for `0 ≤ lam` and `2 < alpha`, `clipTVObjSeq y lam alpha z₀ k`
converges to the global minimum `tvDenoiseObj y lam xStar`. -/
theorem tendsto_clipTVObjSeq {N : ℕ} {y xStar : EuclideanSpace ℝ (Fin N)} {lam alpha : ℝ}
    (hlam : 0 ≤ lam) (halpha : 2 < alpha)
    (hxStar : IsMinOn (tvDenoiseObj y lam) Set.univ xStar)
    (z₀ : EuclideanSpace ℝ (Fin (N - 1))) :
    Tendsto (clipTVObjSeq y lam alpha z₀) atTop (𝓝 (tvDenoiseObj y lam xStar)) := by
  have hprimal := tendsto_primalFromDual_clipTVIter hlam halpha hxStar z₀
  rw [show clipTVObjSeq y lam alpha z₀ =
      fun k ↦ tvDenoiseObj y lam (primalFromDual y (clipTVIter y lam alpha z₀ k)) from
    funext (clipTVObjSeq_def y lam alpha z₀)]
  exact ((continuous_tvDenoiseObj y lam).tendsto xStar).comp hprimal

end AveragednessAndConvergence

/-! ### 4. Sublinear $O(1 / k)$ rates (`4 ≤ alpha`), Algorithm 1, and step-signal witness -/

section ConvergenceRatesAndAlgorithm1

private lemma compositeObj_dualBox_eq {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (lam : ℝ)
    {z : EuclideanSpace ℝ (Fin (N - 1))} (hz : z ∈ dualBox N lam) :
    TauCeti.compositeObj (dualHalfObj y) (TauCeti.erealIndicator (dualBox N lam)) z =
      dualHalfObj y z := by
  rw [TauCeti.compositeObj_def, TauCeti.erealIndicator_of_mem hz, EReal.toReal_zero, add_zero]

/-- **Monotone descent of the smooth dual objective** for `4 ≤ alpha` and `1 ≤ k`. -/
theorem antitone_dualHalfObj_clipTVIter {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) {lam : ℝ}
    (hlam : 0 ≤ lam) {alpha : ℝ} (halpha : 4 ≤ alpha) (z₀ : EuclideanSpace ℝ (Fin (N - 1)))
    {k : ℕ} (hk : 1 ≤ k) :
    dualHalfObj y (clipTVIter y lam alpha z₀ (k + 1)) ≤
      dualHalfObj y (clipTVIter y lam alpha z₀ k) := by
  have halpha_pos : 0 < alpha := by linarith
  let γ : ℝ≥0 := ⟨alpha⁻¹, inv_nonneg.mpr halpha_pos.le⟩
  have ht : 0 < γ := inv_pos.mpr halpha_pos
  have hcoe : (γ : ℝ) = alpha⁻¹ := rfl
  have hγL : (γ : ℝ) * 4 ≤ 1 := by
    rw [hcoe]
    exact (inv_mul_le_iff₀ halpha_pos).mpr (by linarith)
  have hsuc := TauCeti.compositeObj_proxGradIter_succ_le (isProper_erealIndicator_dualBox hlam)
    (lowerSemicontinuous_erealIndicator_dualBox N lam)
    (convex_epigraph_erealIndicator_dualBox N lam)
    ht (fun x₁ x₂ ↦ (hasLipschitzGrad_dualHalfObj N y).apply_le_add_inner_add_div_norm_sq x₁ x₂)
    hγL z₀ hk
  change TauCeti.compositeObj (dualHalfObj y) (TauCeti.erealIndicator (dualBox N lam))
      (TauCeti.proxGradIter (fun w ↦ -diffOp N (primalFromDual y w))
        (TauCeti.erealIndicator (dualBox N lam)) γ z₀ (k + 1)) ≤
    TauCeti.compositeObj (dualHalfObj y) (TauCeti.erealIndicator (dualBox N lam))
      (TauCeti.proxGradIter (fun w ↦ -diffOp N (primalFromDual y w))
        (TauCeti.erealIndicator (dualBox N lam)) γ z₀ k) at hsuc
  have hk1 := clipTVIter_eq_proxGradIter y hlam halpha_pos z₀ (k + 1)
  have hk0 := clipTVIter_eq_proxGradIter y hlam halpha_pos z₀ k
  change clipTVIter y lam alpha z₀ (k + 1) =
    TauCeti.proxGradIter (fun w ↦ -diffOp N (primalFromDual y w))
      (TauCeti.erealIndicator (dualBox N lam)) γ z₀ (k + 1) at hk1
  change clipTVIter y lam alpha z₀ k =
    TauCeti.proxGradIter (fun w ↦ -diffOp N (primalFromDual y w))
      (TauCeti.erealIndicator (dualBox N lam)) γ z₀ k at hk0
  rw [← hk1, ← hk0,
    compositeObj_dualBox_eq y lam (clipTVIter_mem y hlam alpha z₀ (by omega : 1 ≤ k + 1)),
    compositeObj_dualBox_eq y lam (clipTVIter_mem y hlam alpha z₀ hk)] at hsuc
  exact hsuc

/-- **$O(1 / k)$ smooth dual objective convergence rate** for `4 ≤ alpha` and `1 ≤ k`. -/
theorem dualHalfObj_clipTVIter_sub_le {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) {lam : ℝ}
    (hlam : 0 ≤ lam) {alpha : ℝ} (halpha : 4 ≤ alpha)
    {zStar : EuclideanSpace ℝ (Fin (N - 1))} (hzStar : zStar ∈ dualBox N lam)
    (z₀ : EuclideanSpace ℝ (Fin (N - 1))) {k : ℕ} (hk : 1 ≤ k) :
    dualHalfObj y (clipTVIter y lam alpha z₀ k) - dualHalfObj y zStar ≤
      alpha * ‖z₀ - zStar‖ ^ 2 / (2 * (k : ℝ)) := by
  have halpha_pos : 0 < alpha := by linarith
  let γ : ℝ≥0 := ⟨alpha⁻¹, inv_nonneg.mpr halpha_pos.le⟩
  have ht : 0 < γ := inv_pos.mpr halpha_pos
  have hcoe : (γ : ℝ) = alpha⁻¹ := rfl
  have hγL : (γ : ℝ) * 4 ≤ 1 := by
    rw [hcoe]
    exact (inv_mul_le_iff₀ halpha_pos).mpr (by linarith)
  have hconv : ∀ x z : EuclideanSpace ℝ (Fin (N - 1)),
      dualHalfObj y x + ⟪-diffOp N (primalFromDual y x), z - x⟫_ℝ ≤ dualHalfObj y z := by
    have htan := (PaperLib.Optimization.FirstOrder.convexOn_iff_tangent_le_of_hasGradientAt
      convex_univ (fun x _ ↦ hasGradientAt_dualHalfObj y x)).mp (convexOn_dualHalfObj N y)
    exact fun x z ↦ htan x (mem_univ x) z (mem_univ z)
  have hzStar_top : TauCeti.erealIndicator (dualBox N lam) zStar ≠ ⊤ :=
    TauCeti.erealIndicator_of_mem hzStar ▸ EReal.zero_ne_top
  have hrate := TauCeti.compositeObj_proxGradIter_sub_le (isProper_erealIndicator_dualBox hlam)
    (lowerSemicontinuous_erealIndicator_dualBox N lam)
    (convex_epigraph_erealIndicator_dualBox N lam)
    ht (fun x₁ x₂ ↦ (hasLipschitzGrad_dualHalfObj N y).apply_le_add_inner_add_div_norm_sq x₁ x₂)
    hconv hγL z₀ hzStar_top hk
  have hk0 := clipTVIter_eq_proxGradIter y hlam halpha_pos z₀ k
  change clipTVIter y lam alpha z₀ k =
    TauCeti.proxGradIter (fun w ↦ -diffOp N (primalFromDual y w))
      (TauCeti.erealIndicator (dualBox N lam)) γ z₀ k at hk0
  change TauCeti.compositeObj (dualHalfObj y) (TauCeti.erealIndicator (dualBox N lam))
      (TauCeti.proxGradIter (fun w ↦ -diffOp N (primalFromDual y w))
        (TauCeti.erealIndicator (dualBox N lam)) γ z₀ k) -
    TauCeti.compositeObj (dualHalfObj y) (TauCeti.erealIndicator (dualBox N lam)) zStar ≤
    ‖z₀ - zStar‖ ^ 2 / (2 * (γ : ℝ) * (k : ℝ)) at hrate
  rw [← hk0, compositeObj_dualBox_eq y lam (clipTVIter_mem y hlam alpha z₀ hk),
    compositeObj_dualBox_eq y lam hzStar, hcoe] at hrate
  refine hrate.trans_eq ?_
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [halpha_pos.ne', hk_ne]

/-- **$O(1 / k)$ squared primal reconstruction error bound** for `4 ≤ alpha` and `1 ≤ k`:
`‖primalFromDual y (clipTVIter y lam alpha z₀ k) - xStar‖ ^ 2 ≤ alpha * ‖z₀ - zStar‖ ^ 2 / k`. -/
theorem norm_primalFromDual_clipTVIter_sub_sq_le {N : ℕ} {y xStar : EuclideanSpace ℝ (Fin N)}
    {lam alpha : ℝ} (hlam : 0 ≤ lam) (halpha : 4 ≤ alpha)
    {zStar : EuclideanSpace ℝ (Fin (N - 1))} (hzStar : zStar ∈ dualBox N lam)
    (hstrong : tvDualObj y zStar = tvDenoiseObj y lam xStar)
    (z₀ : EuclideanSpace ℝ (Fin (N - 1))) {k : ℕ} (hk : 1 ≤ k) :
    ‖primalFromDual y (clipTVIter y lam alpha z₀ k) - xStar‖ ^ 2 ≤
      alpha * ‖z₀ - zStar‖ ^ 2 / (k : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hgap := norm_primalFromDual_sub_sq_le_of_eq hstrong (clipTVIter_mem y hlam alpha z₀ hk)
  have hrate := dualHalfObj_clipTVIter_sub_le y hlam halpha hzStar z₀ hk
  calc
    ‖primalFromDual y (clipTVIter y lam alpha z₀ k) - xStar‖ ^ 2
        ≤ 2 * (dualHalfObj y (clipTVIter y lam alpha z₀ k) - dualHalfObj y zStar) := hgap
    _ ≤ 2 * (alpha * ‖z₀ - zStar‖ ^ 2 / (2 * (k : ℝ))) := by linarith
    _ = alpha * ‖z₀ - zStar‖ ^ 2 / (k : ℝ) := by field_simp [hk_ne]

/-- **Main Algorithm 1 convergence theorem** (`α = 4`, `z₀ = 0`): for every signal `y : ℝ^N` and
regularization parameter `0 ≤ lam`, there exist unique primal and dual optima `xStar` and `zStar`
such that `algorithm1Iter y lam` converges to `zStar`, `primalFromDual y (algorithm1Iter y lam k)`
converges to `xStar` at rate `4 * ‖zStar‖ ^ 2 / k`, and `clipTVObjSeq y lam 4 0` converges to
`tvDenoiseObj y lam xStar`. -/
theorem algorithm1_converges {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃! p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (N - 1)),
      IsMinOn (tvDenoiseObj y lam) Set.univ p.1 ∧
      p.2 ∈ dualBox N lam ∧
      Function.IsFixedPt (clipTVStep y lam 4) p.2 ∧
      p.1 = primalFromDual y p.2 ∧
      tvDualObj y p.2 = tvDenoiseObj y lam p.1 ∧
      Tendsto (algorithm1Iter y lam) atTop (𝓝 p.2) ∧
      Tendsto (fun k ↦ primalFromDual y (algorithm1Iter y lam k)) atTop (𝓝 p.1) ∧
      Tendsto (clipTVObjSeq y lam 4 0) atTop (𝓝 (tvDenoiseObj y lam p.1)) ∧
      ∀ k : ℕ, 1 ≤ k →
        ‖primalFromDual y (algorithm1Iter y lam k) - p.1‖ ^ 2 ≤ 4 * ‖p.2‖ ^ 2 / (k : ℝ) := by
  obtain ⟨xStar, hxStar_min, hxStar_uniq⟩ := existsUnique_isMinOn_tvDenoiseObj y hlam
  obtain ⟨zStar, ⟨hzStar_fix, hlim_z⟩, -⟩ :=
    tendsto_clipTVIter y hlam (by norm_num : (2 : ℝ) < 4) 0
  obtain ⟨hzStar_mem, hprimal_eq, hstrong⟩ :=
    primalFromDual_eq_of_isFixedPt_clipTVStep hlam (by norm_num : (0 : ℝ) < 4) hxStar_min hzStar_fix
  have hlim_x := tendsto_primalFromDual_clipTVIter hlam (by norm_num : (2 : ℝ) < 4) hxStar_min 0
  have hlim_obj := tendsto_clipTVObjSeq hlam (by norm_num : (2 : ℝ) < 4) hxStar_min 0
  have hrate : ∀ k : ℕ, 1 ≤ k →
      ‖primalFromDual y (algorithm1Iter y lam k) - xStar‖ ^ 2 ≤ 4 * ‖zStar‖ ^ 2 / (k : ℝ) := by
    intro k hk
    rw [algorithm1Iter_def]
    simpa only [zero_sub, norm_neg] using
      norm_primalFromDual_clipTVIter_sub_sq_le hlam (by norm_num : (4 : ℝ) ≤ 4) hzStar_mem
        hstrong 0 hk
  refine ⟨(xStar, zStar), ⟨hxStar_min, hzStar_mem, hzStar_fix, hprimal_eq.symm, hstrong,
    hlim_z, hlim_x, hlim_obj, hrate⟩, ?_⟩
  rintro ⟨x', z'⟩ ⟨hx', -, -, -, -, hlim_z', -⟩
  have hz'_eq : z' = zStar := tendsto_nhds_unique hlim_z' hlim_z
  have hx'_eq : x' = xStar := hxStar_uniq x' hx'
  exact Prod.ext hx'_eq hz'_eq

/-- **Intended-domain non-vacuity witness (noisy step signal, §4.1)**: on `EuclideanSpace ℝ (Fin 4)`
with `y = !₂[0, 0, 2, 2]` and `lam = 1`, the unique denoised signal `xStar = !₂[1/4, 1/4, 7/4, 7/4]`
and dual solution `zStar = !₂[1/4, 1/2, 1/4]` satisfy `xStar ≠ 0`, `xStar ≠ y`,
`0 < discreteTV xStar`, active boundary optimality at the step jump `zStar 1 = 1 / 2`, zero
duality gap `7 / 4`, and exact convergence of `algorithm1Iter y 1` and `clipTVObjSeq y 1 4 0`. -/
theorem algorithm1_step_signal_witness :
    let y : EuclideanSpace ℝ (Fin 4) := !₂[0, 0, 2, 2]
    let xStar : EuclideanSpace ℝ (Fin 4) := !₂[1 / 4, 1 / 4, 7 / 4, 7 / 4]
    let zStar : EuclideanSpace ℝ (Fin 3) := !₂[1 / 4, 1 / 2, 1 / 4]
    xStar ≠ 0 ∧ xStar ≠ y ∧ 0 < discreteTV xStar ∧
      zStar ∈ dualBox 4 1 ∧ xStar = primalFromDual y zStar ∧
      IsMinOn (tvDenoiseObj y 1) Set.univ xStar ∧
      IsMaxOn (tvDualObj y) (dualBox 4 1) zStar ∧
      tvDenoiseObj y 1 xStar = (7 / 4 : ℝ) ∧ tvDualObj y zStar = (7 / 4 : ℝ) ∧
      Function.IsFixedPt (clipTVStep y 1 4) zStar ∧
      Tendsto (algorithm1Iter y 1) atTop (𝓝 zStar) ∧
      Tendsto (fun k ↦ primalFromDual y (algorithm1Iter y 1 k)) atTop (𝓝 xStar) ∧
      Tendsto (clipTVObjSeq y 1 4 0) atTop (𝓝 (7 / 4 : ℝ)) ∧
      ∀ k : ℕ, 1 ≤ k →
        ‖primalFromDual y (algorithm1Iter y 1 k) - xStar‖ ^ 2 ≤ 4 * ‖zStar‖ ^ 2 / (k : ℝ) := by
  let y : EuclideanSpace ℝ (Fin 4) := !₂[0, 0, 2, 2]
  let xStar : EuclideanSpace ℝ (Fin 4) := !₂[1 / 4, 1 / 4, 7 / 4, 7 / 4]
  let zStar : EuclideanSpace ℝ (Fin 3) := !₂[1 / 4, 1 / 2, 1 / 4]
  have hx_ne0 : xStar ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) h
    norm_num [xStar] at h0
  have hx_ney : xStar ≠ y := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) h
    norm_num [xStar, y] at h0
  have htv : discreteTV xStar = 3 / 2 := by
    rw [discreteTV_eq_sum, Fin.sum_univ_three]
    norm_num [xStar]
  have htv_pos : 0 < discreteTV xStar := by
    rw [htv]
    norm_num
  have hz_mem : zStar ∈ dualBox 4 1 := by
    rw [mem_dualBox_iff_abs_le]
    intro i
    fin_cases i <;> norm_num [zStar]
  have hx_rec : xStar = primalFromDual y zStar := by
    ext j
    rw [primalFromDual_def, PiLp.sub_apply, diffAdjoint_apply]
    fin_cases j <;> norm_num [y, xStar, zStar]
  have hobj_primal : tvDenoiseObj y 1 xStar = 7 / 4 := by
    rw [tvDenoiseObj_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, htv]
    norm_num [y, xStar]
  have hobj_dual : tvDualObj y zStar = 7 / 4 := by
    rw [tvDualObj_def, ← primalFromDual_def, ← hx_rec,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_four]
    norm_num [y, xStar]
  have hx_min : IsMinOn (tvDenoiseObj y 1) Set.univ xStar := fun x _ ↦ by
    calc
      tvDenoiseObj y 1 xStar = tvDualObj y zStar := by rw [hobj_primal, hobj_dual]
      _ ≤ tvDenoiseObj y 1 x := tvDualObj_le_tvDenoiseObj y x hz_mem
  have hz_max : IsMaxOn (tvDualObj y) (dualBox 4 1) zStar := fun z hz ↦ by
    calc
      tvDualObj y z ≤ tvDenoiseObj y 1 xStar := tvDualObj_le_tvDenoiseObj y xStar hz
      _ = tvDualObj y zStar := by rw [hobj_primal, hobj_dual]
  have hz_fix : Function.IsFixedPt (clipTVStep y 1 4) zStar :=
    (isFixedPt_clipTVStep_iff_isMaxOn_tvDualObj y zero_le_one
      (by norm_num : (0 : ℝ) < 4) zStar).mpr ⟨hz_max, hz_mem⟩
  obtain ⟨⟨xLim, zLim⟩, ⟨hxLim_min, -, hzLim_fix, -, -, hlim_z, hlim_x, hlim_obj, hrate⟩, -⟩ :=
    algorithm1_converges y zero_le_one
  dsimp only at hxLim_min hzLim_fix hlim_z hlim_x hlim_obj hrate
  have hx_eq_lim : xStar = xLim :=
    (existsUnique_isMinOn_tvDenoiseObj y zero_le_one).unique hx_min hxLim_min
  have hz_eq_lim : zStar = zLim :=
    (unique_isFixedPt_clipTVStep y zero_le_one (by norm_num : (0 : ℝ) < 4)).unique hz_fix hzLim_fix
  rw [← hz_eq_lim] at hlim_z hrate
  rw [← hx_eq_lim] at hlim_x hlim_obj hrate
  rw [hobj_primal] at hlim_obj
  exact ⟨hx_ne0, hx_ney, htv_pos, hz_mem, hx_rec, hx_min, hz_max, hobj_primal, hobj_dual,
    hz_fix, hlim_z, hlim_x, hlim_obj, hrate⟩

end ConvergenceRatesAndAlgorithm1

end Papers.arxiv_2410_08404
