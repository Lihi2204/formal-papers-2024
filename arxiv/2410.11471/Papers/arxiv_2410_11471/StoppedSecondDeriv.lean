module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Ankit Gupta, Mustafa
   Khammash, "Unbiased Estimation of Second-Order Parameter Sensitivities for Stochastic
   Reaction Networks", arXiv:2410.11471v1, https://arxiv.org/abs/2410.11471, DOI:
   https://doi.org/10.1137/24m1710097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PureJumpProcess.MatrixDuhamel
public import Papers.arxiv_2410_11471.FirstOrderSensitivity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Truncated Second-Order Semigroup Derivatives and Uniform Sublevel Convergence

Truncated second-order coordinate derivatives (`stoppedSecondDeriv`), truncated integrands
(`stoppedSecondIntegrand`), coordinate differentiability of `stoppedFirstDeriv`, trajectory
integral representation, parameter continuity, and uniform $O(B^{-1/2})$ sublevel truncation
convergence for stochastic reaction networks (`arXiv:2410.11471v1`,
`main.tex`, Section 2 & Appendix) under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Matrix NNReal Topology

namespace Papers.arxiv_2410_11471

/-! ### 1. Calculus Symmetry and Truncated Second-Order Semigroup Derivatives -/

section Helpers

lemma partialDeriv2_comm_of_contDiffOn {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U) {θ : Fin d → ℝ}
    (hθ : θ ∈ U) (i j : Fin d) : partialDeriv2 i j g θ = partialDeriv2 j i g θ := by
  have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ g) θ :=
    ((hg.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn (by simp) θ
      hθ).differentiableAt (hU.mem_nhds hθ)
  have hcomp (v w : Fin d → ℝ) :
      fderiv ℝ (fun ξ ↦ fderiv ℝ g ξ w) θ v = fderiv ℝ (fderiv ℝ g) θ v w :=
    congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L v)
      ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp θ hd_fderiv.hasFDerivAt).fderiv
  have hsymm : IsSymmSndFDerivAt ℝ g θ := (hg.contDiffAt (hU.mem_nhds hθ)).isSymmSndFDerivAt
    (by simp [minSmoothness_of_isRCLikeNormedField])
  rw [partialDeriv2_eq_fderiv_of_contDiffOn hU hg hθ i j,
    partialDeriv2_eq_fderiv_of_contDiffOn hU hg hθ j i, hcomp, hcomp]
  exact hsymm.eq (Pi.single i 1) (Pi.single j 1)

private lemma continuous_toNNReal_stoppedFirstDeriv {N M d : ℕ} (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hreg : ∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 1 (net.propensity k x) U)
    {B : ℝ} (j : Fin d) {η : Fin d → ℝ} (hη : η ∈ U) {z : Fin N → ℕ}
    (hz : z ∈ net.stoppedDomainPlus B) (f : (Fin N → ℕ) → ℝ) :
    Continuous (fun r : ℝ ↦ net.stoppedFirstDeriv B j η z f r.toNNReal) := by
  have hIic : ContinuousOn (fun r : ℝ ↦ net.stoppedFirstDeriv B j η z f r.toNNReal)
      (Set.Iic (0 : ℝ)) := (continuousOn_const (c := (0 : ℝ))).congr fun r hr ↦ by
    rw [Real.toNNReal_of_nonpos hr, net.stoppedFirstDeriv_of_mem j η hz f 0]; simp
  have hIci : ContinuousOn (fun r : ℝ ↦ net.stoppedFirstDeriv B j η z f r.toNNReal)
      (Set.Ici (0 : ℝ)) := by
    simpa [Function.comp_def] using (net.continuousOn_stoppedFirstDeriv hU hreg j hz f).comp
      (continuous_const.prodMk continuous_id).continuousOn fun r hr ↦ ⟨hη, hr⟩
  exact continuousOn_univ.mp <| (Set.Iic_union_Ici (a := (0 : ℝ))).symm ▸
    hIic.union_of_isClosed hIci isClosed_Iic isClosed_Ici

lemma abs_sum_three_le {M : ℕ} (t₁ t₂ t₃ : Fin M → ℝ) :
    |∑ k : Fin M, (t₁ k + t₂ k + t₃ k)| ≤
      |∑ k : Fin M, t₁ k| + |∑ k : Fin M, t₂ k| + |∑ k : Fin M, t₃ k| := by
  simp_rw [Finset.sum_add_distrib]
  linarith [abs_add_le (∑ k : Fin M, t₁ k) (∑ k : Fin M, t₂ k),
    abs_add_le ((∑ k : Fin M, t₁ k) + ∑ k : Fin M, t₂ k) (∑ k : Fin M, t₃ k)]

lemma tendsto_atTop_of_inv_sqrt {F : ℝ → ℝ} {L C B₀ : ℝ}
    (hL : ∀ B : ℝ, B₀ ≤ B → |F B - L| ≤ C / Real.sqrt B) : Tendsto F atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨B₁, hB₁⟩ := eventually_atTop.mp (((tendsto_const_nhds.div_atTop
    Real.tendsto_sqrt_atTop).eventually (gt_mem_nhds hε)).and (eventually_ge_atTop B₀))
  exact ⟨B₁, fun B hB ↦ by rw [Real.dist_eq]; exact (hL B (hB₁ B hB).2).trans_lt (hB₁ B hB).1⟩

private lemma stateDiff_sub {N : ℕ} (ν : Fin N → ℤ) (f g : (Fin N → ℕ) → ℝ) (y : Fin N → ℕ) :
    stateDiff ν f y - stateDiff ν g y = stateDiff ν (fun z ↦ f z - g z) y := by
  simp only [stateDiff_apply]; ring

lemma eventually_add_smul_single_mem {d : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {ξ : Fin d → ℝ} (hξ : ξ ∈ U) (m : Fin d) :
    ∀ᶠ s : ℝ in 𝓝 0, ξ + s • Pi.single m (1 : ℝ) ∈ U :=
  ((continuous_const.add (continuous_id.smul continuous_const) :
    Continuous fun s : ℝ ↦ ξ + s • Pi.single m (1 : ℝ)).continuousAt.eventually
      (by simpa using hU.mem_nhds hξ))

end Helpers

namespace ReactionNetwork

variable {N M d : ℕ}

/-- Finite-state truncated second-order coordinate derivative at sublevel cutoff `B` matching
`ProbabilityTheory.hasDerivAt_deriv_exp_smul_jumpOp`. -/
def stoppedSecondDeriv (net : ReactionNetwork N M d) (B : ℝ) (i j : Fin d) (η : Fin d → ℝ)
    (x₀ : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (t : ℝ≥0) : ℝ :=
  let _ := Classical.dec (x₀ ∈ net.stoppedDomainPlus B)
  if hx₀ : x₀ ∈ net.stoppedDomainPlus B then
    let Q := jumpOpMatrix (net.stoppedSrnJumpMapSub B) (net.stoppedSrnRateSub B η)
    let Ψ z r := (NormedSpace.exp (r • Q) *ᵥ (f ∘ Subtype.val)) z
    let S (m : Fin d) (z : ↥(net.stoppedDomainPlus B)) (r : ℝ) : ℝ :=
      ∫ v in (0 : ℝ)..r, ∑ y : ↥(net.stoppedDomainPlus B), NormedSpace.exp (v • Q) z y *
        ∑ k : Fin M, let _ := Classical.dec (y.1 ∈ stoppedDomain B)
          (if y.1 ∈ stoppedDomain B then partialDeriv m (net.propensity k y.1) η else 0) *
            (Ψ (net.stoppedSrnJumpMapSub B k y) (r - v) - Ψ y (r - v))
    ∫ u in (0 : ℝ)..(t : ℝ), ∑ y : ↥(net.stoppedDomainPlus B),
      NormedSpace.exp (u • Q) ⟨x₀, hx₀⟩ y * ∑ k : Fin M,
        let _ := Classical.dec (y.1 ∈ stoppedDomain B)
        ((if y.1 ∈ stoppedDomain B then partialDeriv2 i j (net.propensity k y.1) η else 0) *
            (Ψ (net.stoppedSrnJumpMapSub B k y) ((t : ℝ) - u) - Ψ y ((t : ℝ) - u)) +
          (if y.1 ∈ stoppedDomain B then partialDeriv i (net.propensity k y.1) η else 0) *
            (S j (net.stoppedSrnJumpMapSub B k y) ((t : ℝ) - u) - S j y ((t : ℝ) - u)) +
          (if y.1 ∈ stoppedDomain B then partialDeriv j (net.propensity k y.1) η else 0) *
            (S i (net.stoppedSrnJumpMapSub B k y) ((t : ℝ) - u) - S i y ((t : ℝ) - u)))
  else 0

theorem stoppedSecondDeriv_def (net : ReactionNetwork N M d) (B : ℝ) (i j : Fin d)
    (η : Fin d → ℝ) (x₀ : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (t : ℝ≥0) :
    net.stoppedSecondDeriv B i j η x₀ f t =
      let _ := Classical.dec (x₀ ∈ net.stoppedDomainPlus B)
      if hx₀ : x₀ ∈ net.stoppedDomainPlus B then
        let Q := jumpOpMatrix (net.stoppedSrnJumpMapSub B) (net.stoppedSrnRateSub B η)
        let Ψ z r := (NormedSpace.exp (r • Q) *ᵥ (f ∘ Subtype.val)) z
        let S (m : Fin d) (z : ↥(net.stoppedDomainPlus B)) (r : ℝ) : ℝ :=
          ∫ v in (0 : ℝ)..r, ∑ y : ↥(net.stoppedDomainPlus B), NormedSpace.exp (v • Q) z y *
            ∑ k : Fin M, let _ := Classical.dec (y.1 ∈ stoppedDomain B)
              (if y.1 ∈ stoppedDomain B then partialDeriv m (net.propensity k y.1) η else 0) *
                (Ψ (net.stoppedSrnJumpMapSub B k y) (r - v) - Ψ y (r - v))
        ∫ u in (0 : ℝ)..(t : ℝ), ∑ y : ↥(net.stoppedDomainPlus B),
          NormedSpace.exp (u • Q) ⟨x₀, hx₀⟩ y * ∑ k : Fin M,
            let _ := Classical.dec (y.1 ∈ stoppedDomain B)
            ((if y.1 ∈ stoppedDomain B then partialDeriv2 i j (net.propensity k y.1) η else 0) *
                (Ψ (net.stoppedSrnJumpMapSub B k y) ((t : ℝ) - u) - Ψ y ((t : ℝ) - u)) +
              (if y.1 ∈ stoppedDomain B then partialDeriv i (net.propensity k y.1) η else 0) *
                (S j (net.stoppedSrnJumpMapSub B k y) ((t : ℝ) - u) - S j y ((t : ℝ) - u)) +
              (if y.1 ∈ stoppedDomain B then partialDeriv j (net.propensity k y.1) η else 0) *
                (S i (net.stoppedSrnJumpMapSub B k y) ((t : ℝ) - u) - S i y ((t : ℝ) - u)))
      else 0 := by rfl

theorem stoppedSecondDeriv_of_mem (net : ReactionNetwork N M d) {B : ℝ} (i j : Fin d)
    (η : Fin d → ℝ) {x₀ : Fin N → ℕ} (hx₀ : x₀ ∈ net.stoppedDomainPlus B)
    (f : (Fin N → ℕ) → ℝ) (t : ℝ≥0) :
    net.stoppedSecondDeriv B i j η x₀ f t =
      let Q := jumpOpMatrix (net.stoppedSrnJumpMapSub B) (net.stoppedSrnRateSub B η)
      let Ψ z r := (NormedSpace.exp (r • Q) *ᵥ (f ∘ Subtype.val)) z
      let S (m : Fin d) (z : ↥(net.stoppedDomainPlus B)) (r : ℝ) : ℝ :=
        ∫ v in (0 : ℝ)..r, ∑ y : ↥(net.stoppedDomainPlus B), NormedSpace.exp (v • Q) z y *
          ∑ k : Fin M, let _ := Classical.dec (y.1 ∈ stoppedDomain B)
            (if y.1 ∈ stoppedDomain B then partialDeriv m (net.propensity k y.1) η else 0) *
              (Ψ (net.stoppedSrnJumpMapSub B k y) (r - v) - Ψ y (r - v))
      ∫ u in (0 : ℝ)..(t : ℝ), ∑ y : ↥(net.stoppedDomainPlus B),
        NormedSpace.exp (u • Q) ⟨x₀, hx₀⟩ y * ∑ k : Fin M,
          let _ := Classical.dec (y.1 ∈ stoppedDomain B)
          ((if y.1 ∈ stoppedDomain B then partialDeriv2 i j (net.propensity k y.1) η else 0) *
              (Ψ (net.stoppedSrnJumpMapSub B k y) ((t : ℝ) - u) - Ψ y ((t : ℝ) - u)) +
            (if y.1 ∈ stoppedDomain B then partialDeriv i (net.propensity k y.1) η else 0) *
              (S j (net.stoppedSrnJumpMapSub B k y) ((t : ℝ) - u) - S j y ((t : ℝ) - u)) +
            (if y.1 ∈ stoppedDomain B then partialDeriv j (net.propensity k y.1) η else 0) *
              (S i (net.stoppedSrnJumpMapSub B k y) ((t : ℝ) - u) - S i y ((t : ℝ) - u))) := by
  classical
  rw [stoppedSecondDeriv_def, dite_eq_left hx₀]

theorem stoppedSecondDeriv_of_notMem (net : ReactionNetwork N M d) {B : ℝ} (i j : Fin d)
    (η : Fin d → ℝ) {x₀ : Fin N → ℕ} (hx₀ : x₀ ∉ net.stoppedDomainPlus B)
    (f : (Fin N → ℕ) → ℝ) (t : ℝ≥0) : net.stoppedSecondDeriv B i j η x₀ f t = 0 := by
  classical
  rw [stoppedSecondDeriv_def net, dite_eq_right hx₀]

/-- Parametric derivative of `stoppedFirstDeriv` on `stoppedDomainPlus B`. -/
theorem hasDerivAt_stoppedFirstDeriv_coord (net : ReactionNetwork N M d) {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hnn : ∀ k x, ∀ ξ ∈ U, 0 ≤ net.propensity k x ξ)
    (hreg : ∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 2 (net.propensity k x) U)
    (B : ℝ) (i j : Fin d) {η : Fin d → ℝ} (hη : η ∈ U) {x₀ : Fin N → ℕ}
    (hx₀ : x₀ ∈ net.stoppedDomainPlus B) (f : (Fin N → ℕ) → ℝ) (t : ℝ≥0) :
    HasDerivAt (fun s : ℝ ↦ net.stoppedFirstDeriv B j (η + s • Pi.single i (1 : ℝ)) x₀ f t)
      (net.stoppedSecondDeriv B i j η x₀ f t) 0 := by
  classical
  let Φ k y ξ := net.stoppedSrnRateSub B ξ k y
  let Q r := jumpOpMatrix (net.stoppedSrnJumpMapSub B) r
  have hΦ_cd : ∀ k y, ContDiffOn ℝ 2 (Φ k y) U := fun k y ↦ if hy : y.1 ∈ stoppedDomain B
    then (hreg k y.1).congr fun ξ _ ↦ net.stoppedSrnRateSub_of_mem ξ k hy
    else contDiffOn_const.congr fun ξ _ ↦ net.stoppedSrnRateSub_of_notMem ξ k hy
  have hdiff := ProbabilityTheory.hasDerivAt_deriv_exp_smul_jumpOp_of_contDiffOn
    (net.stoppedSrnJumpMapSub B) hU hΦ_cd hη (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
    (t : ℝ) (f ∘ Subtype.val) ⟨x₀, hx₀⟩
  have hev : (fun s₁ : ℝ ↦ deriv (fun s₂ : ℝ ↦ (NormedSpace.exp ((t : ℝ) • Q (fun k z ↦
        Φ k z (η + s₁ • Pi.single i 1 + s₂ • Pi.single j 1))) *ᵥ
          (f ∘ Subtype.val)) ⟨x₀, hx₀⟩) 0) =ᶠ[𝓝 0]
      fun s₁ : ℝ ↦ net.stoppedFirstDeriv B j (η + s₁ • Pi.single i 1) x₀ f t := by
    filter_upwards [eventually_add_smul_single_mem hU hη i] with s₁ hs₁
    have hev₂ : (fun s₂ : ℝ ↦ (NormedSpace.exp ((t : ℝ) • Q (fun k z ↦
          Φ k z (η + s₁ • Pi.single i 1 + s₂ • Pi.single j 1))) *ᵥ
            (f ∘ Subtype.val)) ⟨x₀, hx₀⟩) =ᶠ[𝓝 0] fun s₂ : ℝ ↦ net.stoppedExpectedOutput B
          (η + s₁ • Pi.single i 1 + s₂ • Pi.single j 1) x₀ f t :=
      (eventually_add_smul_single_mem hU hs₁ j).mono fun s₂ hs₂ ↦
        (net.stoppedExpectedOutput_eq_exp_smul_mulVec B (fun k x ↦ hnn k x _ hs₂) hx₀ f t).symm
    rw [hev₂.deriv_eq]; exact (net.hasDerivAt_stoppedExpectedOutput_coord hU hnn
      (fun k x ↦ (hreg k x).of_le (m := 1) (by norm_num)) B j hs₁ hx₀ f t).deriv
  have hΦ_d1 (k : Fin M) (y : ↥(net.stoppedDomainPlus B)) (m : Fin d) :
      fderiv ℝ (Φ k y) η (Pi.single m (1 : ℝ)) =
        if y.1 ∈ stoppedDomain B then partialDeriv m (net.propensity k y.1) η else 0 := by
    by_cases hy : y.1 ∈ stoppedDomain B <;> simp only [hy, ↓reduceIte]
    · rw [show Φ k y = net.propensity k y.1 from funext fun ξ ↦
        net.stoppedSrnRateSub_of_mem ξ k hy, partialDeriv_eq_fderiv_of_contDiffOn
          hU ((hreg k y.1).of_le (m := 1) (by norm_num)) hη m]
    · rw [show Φ k y = fun _ ↦ 0 from
        funext fun ξ ↦ net.stoppedSrnRateSub_of_notMem ξ k hy]; simp
  have hΦ_d2 (k : Fin M) (y : ↥(net.stoppedDomainPlus B)) :
      fderiv ℝ (fun ξ ↦ fderiv ℝ (Φ k y) ξ (Pi.single j 1)) η (Pi.single i 1) =
        if y.1 ∈ stoppedDomain B then partialDeriv2 i j (net.propensity k y.1) η else 0 := by
    by_cases hy : y.1 ∈ stoppedDomain B <;> simp only [hy, ↓reduceIte]
    · rw [show Φ k y = net.propensity k y.1 from funext fun ξ ↦
        net.stoppedSrnRateSub_of_mem ξ k hy, partialDeriv2_eq_fderiv_of_contDiffOn hU
          (hreg k y.1) hη i j]
    · rw [show Φ k y = fun _ ↦ 0 from
        funext fun ξ ↦ net.stoppedSrnRateSub_of_notMem ξ k hy]; simp
  refine (hdiff.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [net.stoppedSecondDeriv_of_mem i j η hx₀ f t]
  refine intervalIntegral.integral_congr fun u _ ↦ Finset.sum_congr rfl fun y _ ↦
    congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  dsimp only; simp_rw [hΦ_d1, hΦ_d2]; rfl

/-- Truncated second-order integrand on `stoppedDomain B`. -/
def stoppedSecondIntegrand (net : ReactionNetwork N M d) (B : ℝ) (i j : Fin d)
    (η : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (r : ℝ≥0) (y : Fin N → ℕ) : ℝ :=
  let _ := Classical.dec (y ∈ stoppedDomain B)
  if y ∈ stoppedDomain B then ∑ k : Fin M,
    (partialDeriv2 i j (net.propensity k y) η *
        stateDiff (net.stoich k) (fun z ↦ net.stoppedExpectedOutput B η z f r) y +
      partialDeriv i (net.propensity k y) η *
        stateDiff (net.stoich k) (fun z ↦ net.stoppedFirstDeriv B j η z f r) y +
      partialDeriv j (net.propensity k y) η *
        stateDiff (net.stoich k) (fun z ↦ net.stoppedFirstDeriv B i η z f r) y)
  else 0

theorem stoppedSecondIntegrand_def (net : ReactionNetwork N M d) (B : ℝ) (i j : Fin d)
    (η : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (r : ℝ≥0) (y : Fin N → ℕ) :
    stoppedSecondIntegrand net B i j η f r y = let _ := Classical.dec (y ∈ stoppedDomain B)
      if y ∈ stoppedDomain B then ∑ k : Fin M,
        (partialDeriv2 i j (net.propensity k y) η *
            stateDiff (net.stoich k) (fun z ↦ net.stoppedExpectedOutput B η z f r) y +
          partialDeriv i (net.propensity k y) η *
            stateDiff (net.stoich k) (fun z ↦ net.stoppedFirstDeriv B j η z f r) y +
          partialDeriv j (net.propensity k y) η *
            stateDiff (net.stoich k) (fun z ↦ net.stoppedFirstDeriv B i η z f r) y)
      else 0 := by rfl

theorem stoppedSecondIntegrand_of_mem (net : ReactionNetwork N M d) {B : ℝ} (i j : Fin d)
    (η : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (r : ℝ≥0) {y : Fin N → ℕ}
    (hy : y ∈ stoppedDomain B) :
    stoppedSecondIntegrand net B i j η f r y = ∑ k : Fin M,
      (partialDeriv2 i j (net.propensity k y) η *
          stateDiff (net.stoich k) (fun z ↦ net.stoppedExpectedOutput B η z f r) y +
        partialDeriv i (net.propensity k y) η *
          stateDiff (net.stoich k) (fun z ↦ net.stoppedFirstDeriv B j η z f r) y +
        partialDeriv j (net.propensity k y) η *
          stateDiff (net.stoich k) (fun z ↦ net.stoppedFirstDeriv B i η z f r) y) := by
  classical
  rw [stoppedSecondIntegrand_def net, ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]

theorem stoppedSecondIntegrand_of_notMem (net : ReactionNetwork N M d) {B : ℝ} (i j : Fin d)
    (η : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (r : ℝ≥0) {y : Fin N → ℕ}
    (hy : y ∉ stoppedDomain B) : stoppedSecondIntegrand net B i j η f r y = 0 := by
  classical
  rw [stoppedSecondIntegrand_def net, ite_eq_right_iff.mpr (fun h ↦ absurd h hy)]

/-- Trajectory integral representation of `stoppedSecondDeriv` under the stopped chain law. -/
theorem stoppedSecondDeriv_eq_integral (net : ReactionNetwork N M d) {U : Set (Fin d → ℝ)}
    (hnn : ∀ k x, ∀ ξ ∈ U, 0 ≤ net.propensity k x ξ) {B : ℝ} (i j : Fin d)
    {η : Fin d → ℝ} (hη : η ∈ U) {x₀ : Fin N → ℕ} (hx₀ : x₀ ∈ net.stoppedDomainPlus B)
    (f : (Fin N → ℕ) → ℝ) (t : ℝ≥0) :
    net.stoppedSecondDeriv B i j η x₀ f t = ∫ u in (0 : ℝ)..(t : ℝ), ∫ ω,
      stoppedSecondIntegrand net B i j η f ((t : ℝ) - u).toNNReal (jumpProcess ω u.toNNReal)
      ∂jumpChainLaw net.srnJumpMap (stoppedJumpRate (stoppedDomain B) (net.srnRate η)) x₀ := by
  classical
  rw [net.stoppedSecondDeriv_of_mem i j η hx₀ f t]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le t.coe_nonneg] at hu; let r : ℝ≥0 := ((t : ℝ) - u).toNNReal
  have hr : (r : ℝ) = (t : ℝ) - u := Real.coe_toNNReal _ (sub_nonneg.mpr hu.2)
  let Q := jumpOpMatrix (net.stoppedSrnJumpMapSub B) (net.stoppedSrnRateSub B η)
  let g := stoppedSecondIntegrand net B i j η f r
  rw [← stoppedExpectedOutput_def, net.stoppedExpectedOutput_eq_exp_smul_mulVec B
    (fun k x ↦ hnn k x η hη) hx₀ g u.toNNReal, Real.coe_toNNReal u hu.1]
  conv_rhs => simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
  refine Finset.sum_congr rfl fun y _ ↦ congrArg _ ?_
  by_cases hy : y.1 ∈ stoppedDomain B
  · dsimp only [g]; rw [stoppedSecondIntegrand_of_mem net i j η f r hy]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; simp only [hy, ↓reduceIte]
    have hψ (z : ↥(net.stoppedDomainPlus B)) :
        (NormedSpace.exp (((t : ℝ) - u) • Q) *ᵥ (f ∘ Subtype.val)) z =
          net.stoppedExpectedOutput B η z.1 f r := by
      rw [← hr, net.stoppedExpectedOutput_eq_exp_smul_mulVec B (fun k x ↦ hnn k x η hη) z.2 f r]
    have hS (m : Fin d) (z : ↥(net.stoppedDomainPlus B)) :
        (∫ v in (0 : ℝ)..((t : ℝ) - u), ∑ w : ↥(net.stoppedDomainPlus B),
          NormedSpace.exp (v • Q) z w * ∑ k' : Fin M,
            (if w.1 ∈ stoppedDomain B then partialDeriv m (net.propensity k' w.1) η else 0) *
              ((NormedSpace.exp ((((t : ℝ) - u) - v) • Q) *ᵥ (f ∘ Subtype.val))
                  (net.stoppedSrnJumpMapSub B k' w) - (NormedSpace.exp ((((t : ℝ) - u) - v) •
                    Q) *ᵥ (f ∘ Subtype.val)) w)) = net.stoppedFirstDeriv B m η z.1 f r := by
      rw [← hr, net.stoppedFirstDeriv_of_mem m η z.2 f r]
    rw [hψ, hψ, hS j, hS j, hS i, hS i, stateDiff_apply, stateDiff_apply, stateDiff_apply,
      ← srnJumpMap_apply, net.stoppedSrnJumpMapSub_of_mem k hy]
  · dsimp only [g]; rw [stoppedSecondIntegrand_of_notMem net i j η f r hy]; simp [hy]

/-- Continuity in parameter `η ∈ U` of `stoppedSecondDeriv`. -/
theorem continuousOn_stoppedSecondDeriv (net : ReactionNetwork N M d) {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hreg : ∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 2 (net.propensity k x) U)
    {B : ℝ} (i j : Fin d) {x₀ : Fin N → ℕ} (hx₀ : x₀ ∈ net.stoppedDomainPlus B)
    (f : (Fin N → ℕ) → ℝ) (t : ℝ≥0) :
    ContinuousOn (fun η : Fin d → ℝ ↦ net.stoppedSecondDeriv B i j η x₀ f t) U := by
  classical
  let Q (η : Fin d → ℝ) := jumpOpMatrix (net.stoppedSrnJumpMapSub B) (net.stoppedSrnRateSub B η)
  let Ψ (η : Fin d → ℝ) (r : ℝ) (z : ↥(net.stoppedDomainPlus B)) :=
    (NormedSpace.exp (r • Q η) *ᵥ (f ∘ Subtype.val)) z
  let H (η : Fin d → ℝ) (u : ℝ) : ℝ :=
    ∑ y : ↥(net.stoppedDomainPlus B), NormedSpace.exp (u • Q η) ⟨x₀, hx₀⟩ y * ∑ k : Fin M,
      ((if y.1 ∈ stoppedDomain B then partialDeriv2 i j (net.propensity k y.1) η else 0) *
          (Ψ η ((t : ℝ) - u) (net.stoppedSrnJumpMapSub B k y) - Ψ η ((t : ℝ) - u) y) +
        (if y.1 ∈ stoppedDomain B then partialDeriv i (net.propensity k y.1) η else 0) *
          (net.stoppedFirstDeriv B j η (net.stoppedSrnJumpMapSub B k y).1 f
            ((t : ℝ) - u).toNNReal - net.stoppedFirstDeriv B j η y.1 f ((t : ℝ) - u).toNNReal) +
        (if y.1 ∈ stoppedDomain B then partialDeriv j (net.propensity k y.1) η else 0) *
          (net.stoppedFirstDeriv B i η (net.stoppedSrnJumpMapSub B k y).1 f
            ((t : ℝ) - u).toNNReal - net.stoppedFirstDeriv B i η y.1 f ((t : ℝ) - u).toNNReal))
  let s : Set ((Fin d → ℝ) × ℝ) := U ×ˢ [[(0 : ℝ), (t : ℝ)]]
  have hreg1 k x := (hreg k x).of_le (m := 1) (by norm_num)
  have hE1 := net.continuousOn_exp_smul_stoppedQ hreg1 B (s := s) continuousOn_fst
    (fun _ hq ↦ hq.1) continuousOn_snd
  have hE2 := net.continuousOn_exp_smul_stoppedQ hreg1 B (s := s) continuousOn_fst
    (fun _ hq ↦ hq.1) ((continuousOn_const (c := (t : ℝ))).sub continuousOn_snd)
  have hH_cont : ContinuousOn H.uncurry s := by
    refine continuousOn_finsetSum _ fun y _ ↦ ContinuousOn.mul (fun q hq ↦
      continuousWithinAt_pi.mp (continuousWithinAt_pi.mp (hE1 q hq) ⟨x₀, hx₀⟩) y)
      (continuousOn_finsetSum _ fun k _ ↦ ?_)
    have hmv (z : ↥(net.stoppedDomainPlus B)) :
        ContinuousOn (fun q : (Fin d → ℝ) × ℝ ↦ Ψ q.1 ((t : ℝ) - q.2) z) s := by
      simp only [Ψ, Matrix.mulVec, dotProduct, Function.comp_apply]
      exact continuousOn_finsetSum _ fun w _ ↦ ContinuousOn.mul (fun q hq ↦
        continuousWithinAt_pi.mp (continuousWithinAt_pi.mp (hE2 q hq) z) w) continuousOn_const
    have hfd (m : Fin d) (z : ↥(net.stoppedDomainPlus B)) : ContinuousOn
        (fun q : (Fin d → ℝ) × ℝ ↦ net.stoppedFirstDeriv B m q.1 z.1 f ((t : ℝ) - q.2).toNNReal)
        s := (net.continuousOn_stoppedFirstDeriv hU hreg1 m z.2 f).comp
      (continuous_fst.prodMk (continuous_const.sub continuous_snd)).continuousOn fun q hq ↦
        ⟨hq.1, sub_nonneg.mpr ((Set.uIcc_of_le t.coe_nonneg ▸ hq.2).2)⟩
    have hite {φ : (Fin d → ℝ) → ℝ} (hφ : ContinuousOn φ U) : ContinuousOn
        (fun q : (Fin d → ℝ) × ℝ ↦ if y.1 ∈ stoppedDomain B then φ q.1 else 0) s := by
      by_cases hy : y.1 ∈ stoppedDomain B <;> simp only [hy, ↓reduceIte]
      exacts [hφ.comp continuousOn_fst fun _ hq ↦ hq.1, continuousOn_const]
    exact (((hite (continuousOn_partialDeriv2_of_contDiffOn hU (hreg k y.1) i j)).mul
      ((hmv _).sub (hmv _))).add ((hite (continuousOn_partialDeriv_of_contDiffOn hU
      (hreg1 k y.1) i)).mul ((hfd j _).sub (hfd j _)))).add ((hite
      (continuousOn_partialDeriv_of_contDiffOn hU (hreg1 k y.1) j)).mul ((hfd i _).sub (hfd i _)))
  have hint_cont : ContinuousOn (fun η ↦ ∫ u in (0 : ℝ)..(t : ℝ), H η u) U :=
    contDiffOn_zero.mp ((contDiffOn_zero.mpr hH_cont).parametric_intervalIntegral hU)
  refine hint_cont.congr fun η _ ↦ ?_; rw [net.stoppedSecondDeriv_of_mem i j η hx₀ f t]
  refine intervalIntegral.integral_congr fun u hu ↦ Finset.sum_congr rfl fun y _ ↦
    congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [Set.uIcc_of_le t.coe_nonneg] at hu
  have hr : (((t : ℝ) - u).toNNReal : ℝ) = (t : ℝ) - u := Real.coe_toNNReal _ (sub_nonneg.mpr hu.2)
  have hS (m : Fin d) (z : ↥(net.stoppedDomainPlus B)) :
      (∫ v in (0 : ℝ)..((t : ℝ) - u), ∑ w : ↥(net.stoppedDomainPlus B),
        NormedSpace.exp (v • Q η) z w * ∑ k' : Fin M,
          (if w.1 ∈ stoppedDomain B then partialDeriv m (net.propensity k' w.1) η else 0) *
            (Ψ η (((t : ℝ) - u) - v) (net.stoppedSrnJumpMapSub B k' w) -
              Ψ η (((t : ℝ) - u) - v) w)) =
        net.stoppedFirstDeriv B m η z.1 f ((t : ℝ) - u).toNNReal := by
    conv_rhs => rw [net.stoppedFirstDeriv_of_mem m η z.2 f ((t : ℝ) - u).toNNReal, hr]
  by_cases hy : y.1 ∈ stoppedDomain B <;> simp only [hy, ↓reduceIte, Q, Ψ, hS i, hS j]

end ReactionNetwork

/-! ### 2. Uniform Polynomial Sublevel Truncation Error Bounds -/

section TruncationConvergence

namespace ReactionNetwork

variable {N M d : ℕ}

private def localStoppedFirstIntegrand (net : ReactionNetwork N M d) (B : ℝ) (j : Fin d)
    (η : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (r : ℝ≥0) (y : Fin N → ℕ) : ℝ :=
  let _ := Classical.dec (y ∈ stoppedDomain B)
  if y ∈ stoppedDomain B then ∑ k : Fin M, partialDeriv j (net.propensity k y) η *
    stateDiff (net.stoich k) (fun z ↦ net.stoppedExpectedOutput B η z f r) y
  else 0

private lemma stoppedFirstDeriv_eq_localIntegral (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hnn : ∀ k x, ∀ ξ ∈ U, 0 ≤ net.propensity k x ξ) {B : ℝ} (j : Fin d)
    {η : Fin d → ℝ} (hη : η ∈ U) {x₀ : Fin N → ℕ} (hx₀ : x₀ ∈ net.stoppedDomainPlus B)
    (f : (Fin N → ℕ) → ℝ) (t : ℝ≥0) :
    net.stoppedFirstDeriv B j η x₀ f t = ∫ u in (0 : ℝ)..(t : ℝ), ∫ ω,
      localStoppedFirstIntegrand net B j η f ((t : ℝ) - u).toNNReal (jumpProcess ω u.toNNReal)
      ∂jumpChainLaw net.srnJumpMap (stoppedJumpRate (stoppedDomain B) (net.srnRate η)) x₀ := by
  classical
  rw [net.stoppedFirstDeriv_of_mem j η hx₀ f t]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le t.coe_nonneg] at hu; let r : ℝ≥0 := ((t : ℝ) - u).toNNReal
  have hr : (r : ℝ) = (t : ℝ) - u := Real.coe_toNNReal _ (sub_nonneg.mpr hu.2)
  let g := localStoppedFirstIntegrand net B j η f r
  rw [← stoppedExpectedOutput_def, net.stoppedExpectedOutput_eq_exp_smul_mulVec B
    (fun k x ↦ hnn k x η hη) hx₀ g u.toNNReal, Real.coe_toNNReal u hu.1]
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
  refine Finset.sum_congr rfl fun y _ ↦ congrArg _ ?_
  by_cases hy : y.1 ∈ stoppedDomain B
  · simp only [g, localStoppedFirstIntegrand, hy, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_
    rw [← hr, stateDiff_apply, ← srnJumpMap_apply, net.stoppedSrnJumpMapSub_of_mem k hy,
      net.stoppedExpectedOutput_eq_exp_smul_mulVec B (fun k x ↦ hnn k x η hη)
        (net.srnJumpMap_mem_stoppedDomainPlus k hy) f r,
      net.stoppedExpectedOutput_eq_exp_smul_mulVec B (fun k x ↦ hnn k x η hη) y.2 f r]
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
  · simp [g, localStoppedFirstIntegrand, hy]

lemma continuous_stateDiff_expectedOutput_time (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U)
    (hreg : ∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 1 (net.propensity k x) U)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {η : Fin d → ℝ} (hη : η ∈ U)
    (k : Fin M) (t : ℝ≥0) (y : Fin N → ℕ) :
    Continuous (fun u : ℝ ↦ stateDiff (net.stoich k)
      (fun z ↦ net.expectedOutput η z f ((t : ℝ) - u).toNNReal) y) := by
  simp only [stateDiff_apply, ← srnJumpMap_apply]
  have hc (z : Fin N → ℕ) := (net.continuousOn_expectedOutput hdyn hreg hf z).comp_continuous
    (continuous_const.prodMk ((continuous_const (y := (t : ℝ))).sub continuous_id))
    fun _ ↦ ⟨hη, trivial⟩
  exact (hc _).sub (hc _)

lemma continuous_stateDiff_firstOrder_time (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    (hreg : ∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 1 (net.propensity k x) U)
    {m : Fin d} (hp : ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
      |partialDeriv m (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {η : Fin d → ℝ} (hη : η ∈ U)
    (k : Fin M) (t : ℝ≥0) (y : Fin N → ℕ) :
    Continuous (fun u : ℝ ↦ stateDiff (net.stoich k)
      (fun z ↦ net.firstOrderSensitivity m η z f ((t : ℝ) - u).toNNReal) y) := by
  simp only [stateDiff_apply, ← srnJumpMap_apply]
  have hc (z : Fin N → ℕ) :=
    (continuous_firstOrderSensitivity_time net hU hdyn hreg hp hf hη z).comp
      (continuous_real_toNNReal.comp ((continuous_const (y := (t : ℝ))).sub continuous_id))
  exact (hc _).sub (hc _)

private lemma continuous_stateDiff_stoppedExpected_time (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hnn : ∀ k x, ∀ ξ ∈ U, 0 ≤ net.propensity k x ξ)
    (hreg : ∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 1 (net.propensity k x) U)
    {B : ℝ} {η : Fin d → ℝ} (hη : η ∈ U) (f : (Fin N → ℕ) → ℝ)
    (k : Fin M) (t : ℝ≥0) {y : Fin N → ℕ} (hy : y ∈ stoppedDomain B) :
    Continuous (fun u : ℝ ↦ stateDiff (net.stoich k)
      (fun z ↦ net.stoppedExpectedOutput B η z f ((t : ℝ) - u).toNNReal) y) := by
  simp only [stateDiff_apply, ← srnJumpMap_apply]
  have hc {z : Fin N → ℕ} (hz : z ∈ net.stoppedDomainPlus B) :=
    (net.continuousOn_stoppedExpectedOutput hnn hreg hz f).comp_continuous
      (continuous_const.prodMk ((continuous_const (y := (t : ℝ))).sub continuous_id))
      fun _ ↦ ⟨hη, trivial⟩
  exact (hc (net.srnJumpMap_mem_stoppedDomainPlus k hy)).sub
    (hc (net.stoppedDomain_subset_stoppedDomainPlus B hy))

private lemma abs_intervalIntegral_srnLaw_sub_stopped_poly (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U)
    {M₀ Me : ℕ} (hM₀ : 1 ≤ M₀) {Kg Ke : ℝ} (hKg : 0 ≤ Kg) (hKe : 0 ≤ Ke) (T : ℝ≥0)
    {g : (Fin d → ℝ) → ℝ≥0 → (Fin N → ℕ) → ℝ}
    {gStop : ℝ → (Fin d → ℝ) → ℝ≥0 → (Fin N → ℕ) → ℝ}
    (hg_cont : ∀ η ∈ U, ∀ (t : ℝ≥0) (y : Fin N → ℕ),
      Continuous (fun u : ℝ ↦ g η ((t : ℝ) - u).toNNReal y))
    (hs_cont : ∀ η ∈ U, ∀ (B : ℝ) (t : ℝ≥0) (y : Fin N → ℕ),
      Continuous (fun u : ℝ ↦ gStop B η ((t : ℝ) - u).toNNReal y))
    (hg_le : ∀ η ∈ U, ∀ (r : ℝ≥0), r ≤ T → ∀ y, |g η r y| ≤ Kg * popLyapunov M₀ y)
    (hs_le : ∀ (B : ℝ) (η : Fin d → ℝ), η ∈ U → ∀ (r : ℝ≥0), r ≤ T → ∀ y,
      |gStop B η r y| ≤ Kg * popLyapunov M₀ y)
    (herr : ∀ η ∈ U, ∀ {B : ℝ}, 0 < B → ∀ (r : ℝ≥0), r ≤ T → ∀ y ∈ stoppedDomain B,
      |g η r y - gStop B η r y| ≤ Ke / Real.sqrt B * popLyapunov Me y)
    (hout : ∀ (B : ℝ) (η : Fin d → ℝ) (r : ℝ≥0), ∀ y ∉ stoppedDomain B, gStop B η r y = 0) :
    ∃ C ≥ (0 : ℝ), ∃ M_tot : ℕ, 1 ≤ M_tot ∧
      ∀ (x₀ : Fin N → ℕ), ∀ η ∈ U, ∀ {B : ℝ}, 0 < B → ∀ t ≤ T,
        |(∫ u in (0 : ℝ)..(t : ℝ), ∫ ω, gStop B η ((t : ℝ) - u).toNNReal
            (jumpProcess ω u.toNNReal) ∂jumpChainLaw net.srnJumpMap
              (stoppedJumpRate (stoppedDomain B) (net.srnRate η)) x₀) -
          (∫ u in (0 : ℝ)..(t : ℝ), ∫ ω, g η ((t : ℝ) - u).toNNReal
            (jumpProcess ω u.toNNReal) ∂net.srnLaw η x₀)| ≤
          C * popLyapunov M_tot x₀ / Real.sqrt B := by
  have hnn := ((satisfiesPropensityDynkinOn_def net U).mp hdyn).1
  obtain ⟨cV, hcV, hdriftV⟩ := net.srnGenerator_popLyapunov_le_of_dynkinOn hdyn 1
  obtain ⟨cW, hcW, hdriftW⟩ := net.srnGenerator_popLyapunov_le_of_dynkinOn hdyn (2 * M₀)
  obtain ⟨cE, hcE, hmomE⟩ := net.integral_popLyapunov_stopped_le_of_dynkinOn hdyn Me
  obtain ⟨cM, hcM, hmomM⟩ := net.integral_popLyapunov_jumpProcess_le_of_dynkinOn hdyn M₀
  obtain ⟨cMs, hcMs, hmomMs⟩ := net.integral_popLyapunov_stopped_le_of_dynkinOn hdyn M₀
  let M_tot := max (2 * M₀) (max Me 1)
  let C₁ : ℝ := Kg ^ 2 * Real.exp (cW * (T : ℝ)) + Real.exp (cV * (T : ℝ))
  let C₂ : ℝ := Ke * Real.exp (cE * (T : ℝ))
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  refine ⟨(T : ℝ) * (C₁ + C₂), mul_nonneg T.coe_nonneg (add_nonneg hC₁ hC₂), M_tot,
    (le_max_right _ _).trans (le_max_right _ _), fun x₀ η hη {B} hB t ht ↦ ?_⟩
  classical
  let P_stop := jumpChainLaw net.srnJumpMap
    (stoppedJumpRate (stoppedDomain B) (net.srnRate η)) x₀
  have hle_T (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) (t : ℝ)) : ((t : ℝ) - u).toNNReal ≤ T := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (sub_nonneg.mpr hu.2)]
    linarith [hu.1, show (t : ℝ) ≤ T from ht]
  have hI₁ := (trajectory_integral_fubini_of_lyapunov
    (net.integrable_popLyapunov_jumpProcess_of_dynkinOn hdyn hη M₀ · x₀) (hmomM η hη · x₀) hcM
    (fun y ↦ (hg_cont η hη t y).measurable) hKg (fun u hu y ↦ hg_le η hη _ (hle_T u hu) y)).1
  have hI₂ := (trajectory_integral_fubini_of_lyapunov
    (net.integrable_popLyapunov_stopped_of_dynkinOn hdyn hη B M₀ · x₀) (hmomMs η hη B · x₀) hcMs
    (fun y ↦ (hs_cont η hη B t y).measurable) hKg (fun u hu y ↦ hs_le B η hη _ (hle_T u hu) y)).1
  rw [← intervalIntegral.integral_sub (μ := volume) hI₂ hI₁]
  have hpt : ∀ u ∈ Set.uIoc (0 : ℝ) (t : ℝ),
      ‖(∫ ω, gStop B η ((t : ℝ) - u).toNNReal (jumpProcess ω u.toNNReal) ∂P_stop) -
        (∫ ω, g η ((t : ℝ) - u).toNNReal (jumpProcess ω u.toNNReal) ∂net.srnLaw η x₀)‖ ≤
        (C₁ + C₂) * popLyapunov M_tot x₀ / Real.sqrt B := fun u hu ↦ by
    rw [Set.uIoc_of_le t.coe_nonneg] at hu; rw [Real.norm_eq_abs, abs_sub_comm]
    have huT : u.toNNReal ≤ T :=
      NNReal.coe_le_coe.mp ((Real.coe_toNNReal u hu.1.le).trans_le (hu.2.trans ht))
    let r := ((t : ℝ) - u).toNNReal; have hrT : r ≤ T := hle_T u ⟨hu.1.le, hu.2⟩
    let gMid : (Fin N → ℕ) → ℝ := fun y ↦ if y ∈ stoppedDomain B then g η r y else 0
    have hMid_le (y : Fin N → ℕ) : |gMid y| ≤ Kg * popLyapunov M₀ y := by
      by_cases hy : y ∈ stoppedDomain B <;> simp only [gMid, hy, ↓reduceIte, abs_zero]
      exacts [hg_le η hη r hrT y, mul_nonneg hKg (popLyapunov_nonneg _ _)]
    have h1 : |(∫ ω, g η r (jumpProcess ω u.toNNReal) ∂net.srnLaw η x₀) -
        (∫ ω, gMid (jumpProcess ω u.toNNReal) ∂P_stop)| ≤
          C₁ * popLyapunov M_tot x₀ / Real.sqrt B := by
      rw [srnLaw_def]; dsimp only [P_stop]; rw [stoppedDomain_def]
      refine (abs_integral_jumpProcess_sub_stoppedJumpRate_le_of_eqOn (Δ := net.srnJumpMap)
        (Δ' := net.srnJumpMap) (Φ := net.srnRate η)
        (fun k x ↦ by rw [srnRate_apply]; exact hnn k x η hη)
        (popLyapunov_nonneg 1) (finite_sublevel_popLyapunov le_rfl) hcV
        (fun x ↦ by rw [← srnGenerator_def]; exact hdriftV η hη x)
        (popLyapunov_nonneg (2 * M₀)) (finite_sublevel_popLyapunov (by omega)) hcW
        (fun x ↦ by rw [← srnGenerator_def]; exact hdriftW η hη x) hB (fun _ _ _ ↦ rfl)
        (sq_nonneg Kg) (fun x hx ↦ (ite_eq_left_iff.mpr fun hnot ↦
          absurd ((mem_stoppedDomain_iff).mpr hx) hnot).symm)
        (sq_le_mul_popLyapunov (hg_le η hη r hrT)) (sq_le_mul_popLyapunov hMid_le)
        u.toNNReal x₀).trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg B))
      have h1a : Kg ^ 2 * Real.exp (cW * (u.toNNReal : ℝ)) * popLyapunov (2 * M₀) x₀ ≤
          Kg ^ 2 * Real.exp (cW * (T : ℝ)) * popLyapunov M_tot x₀ := mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (show (u.toNNReal : ℝ) ≤ T from huT) hcW)) (sq_nonneg _))
        (popLyapunov_mono_degree (le_max_left _ _) x₀) (popLyapunov_nonneg _ _) (by positivity)
      have h1b : Real.exp (cV * (u.toNNReal : ℝ)) * popLyapunov 1 x₀ ≤
          Real.exp (cV * (T : ℝ)) * popLyapunov M_tot x₀ := mul_le_mul (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (show (u.toNNReal : ℝ) ≤ T from huT) hcV))
        (popLyapunov_mono_degree ((le_max_right _ _).trans (le_max_right _ _)) x₀)
        (popLyapunov_nonneg _ _) (Real.exp_pos _).le
      dsimp only [C₁]; linarith
    have hdiff_pt (y : Fin N → ℕ) :
        |gMid y - gStop B η r y| ≤ Ke / Real.sqrt B * popLyapunov Me y := by
      by_cases hy : y ∈ stoppedDomain B <;> simp only [gMid, hy, ↓reduceIte]
      exacts [herr η hη hB r hrT y hy, by
        rw [hout B η r y hy, sub_self, abs_zero]
        exact mul_nonneg (div_nonneg hKe (Real.sqrt_nonneg B)) (popLyapunov_nonneg _ _)]
    have hintV₀ := net.integrable_popLyapunov_stopped_of_dynkinOn hdyn hη B M₀ u.toNNReal x₀
    have hintVE := net.integrable_popLyapunov_stopped_of_dynkinOn hdyn hη B Me u.toNNReal x₀
    have hintMid : Integrable (fun ω ↦ gMid (jumpProcess ω u.toNNReal)) P_stop :=
      Integrable.mono' (hintV₀.const_mul Kg) ((measurable_of_countable gMid).comp
        (measurable_jumpProcess u.toNNReal)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hMid_le _))
    have hintDiff : Integrable (fun ω ↦ gMid (jumpProcess ω u.toNNReal) -
        gStop B η r (jumpProcess ω u.toNNReal)) P_stop :=
      Integrable.mono' (hintVE.const_mul (Ke / Real.sqrt B)) (((measurable_of_countable gMid).sub
        (measurable_of_countable (gStop B η r))).comp
          (measurable_jumpProcess u.toNNReal)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hdiff_pt _))
    have hintStop : Integrable (fun ω ↦ gStop B η r (jumpProcess ω u.toNNReal)) P_stop :=
      (hintMid.sub hintDiff).congr (Filter.Eventually.of_forall fun _ ↦ sub_sub_cancel _ _)
    have h2 : |(∫ ω, gMid (jumpProcess ω u.toNNReal) ∂P_stop) -
        (∫ ω, gStop B η r (jumpProcess ω u.toNNReal) ∂P_stop)| ≤
        C₂ * popLyapunov M_tot x₀ / Real.sqrt B := by
      rw [← integral_sub hintMid hintStop]
      refine abs_integral_le_integral_abs.trans ((integral_mono hintDiff.abs
        (hintVE.const_mul _) fun _ ↦ hdiff_pt _).trans ?_)
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left ((hmomE η hη B u.toNNReal x₀).trans (mul_le_mul
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (show (u.toNNReal : ℝ) ≤ T from huT) hcE))
        (popLyapunov_mono_degree ((le_max_left _ _).trans (le_max_right _ _)) x₀)
        (popLyapunov_nonneg _ _) (Real.exp_pos _).le))
        (div_nonneg hKe (Real.sqrt_nonneg B))).trans_eq (by dsimp [C₂]; ring)
    exact ((abs_sub_le _ _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
  rw [sub_zero, abs_of_nonneg t.coe_nonneg, div_mul_eq_mul_div]
  have hnum : (C₁ + C₂) * popLyapunov M_tot x₀ * (t : ℝ) ≤
      (T : ℝ) * (C₁ + C₂) * popLyapunov M_tot x₀ := by
    linarith [mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ T from ht)
      (mul_nonneg (add_nonneg hC₁ hC₂) (popLyapunov_nonneg M_tot x₀))]
  exact div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg B)

private lemma firstOrderSensitivity_eq_double_integral (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    (hreg : ∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 1 (net.propensity k x) U) {j : Fin d}
    (hpoly : ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
      |partialDeriv j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {η : Fin d → ℝ} (hη : η ∈ U)
    (z : Fin N → ℕ) (t : ℝ≥0) :
    net.firstOrderSensitivity j η z f t = ∫ u in (0 : ℝ)..(t : ℝ), ∫ ω,
      (∑ k : Fin M, partialDeriv j (net.propensity k (jumpProcess ω u.toNNReal)) η *
        stateDiff (net.stoich k) (fun w ↦ net.expectedOutput η w f ((t : ℝ) - u).toNNReal)
          (jumpProcess ω u.toNNReal)) ∂net.srnLaw η z := by
  obtain ⟨_, _, hbd₁⟩ := net.abs_stoppedFirstDeriv_sub_integral_le hdyn hreg hpoly hf t z
  obtain ⟨_, _, hbd₂⟩ :=
    net.abs_stoppedFirstDeriv_sub_firstOrderSensitivity_le hU hdyn hreg hpoly hf t z
  exact tendsto_nhds_unique (tendsto_atTop_of_inv_sqrt fun B hB ↦ hbd₂ η hη hB t le_rfl)
    (tendsto_atTop_of_inv_sqrt fun B hB ↦ hbd₁ η hη hB t le_rfl)

private lemma abs_expectedOutput_sub_stopped_T_le (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {f : (Fin N → ℕ) → ℝ}
    (hf : HasPolyGrowth f) (T : ℝ≥0) :
    ∃ Ks ≥ (0 : ℝ), ∃ cs ≥ (0 : ℝ), ∃ ms : ℕ, ∀ η ∈ U, ∀ {B : ℝ}, 0 < B → ∀ r ≤ T, ∀ z,
      |net.expectedOutput η z f r - net.stoppedExpectedOutput B η z f r| ≤
        (Ks * Real.exp (cs * (T : ℝ)) / Real.sqrt B) * popLyapunov ms z := by
  obtain ⟨Ks, hKs, cs, hcs, ms, _, hsub⟩ := net.abs_expectedOutput_sub_stopped_le hdyn hf
  refine ⟨Ks, hKs, cs, hcs, ms, fun η hη {B} hB r hr z ↦ (hsub η hη hB r z).trans ?_⟩
  rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr hcs)) hKs)
    (Real.sqrt_nonneg B)) (popLyapunov_nonneg _ _)

private lemma abs_stoppedFirstDeriv_sub_firstOrderSensitivity_poly (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    (hreg : ∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 1 (net.propensity k x) U) {j : Fin d}
    (hpoly : ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
      |partialDeriv j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) (T : ℝ≥0) :
    ∃ C ≥ (0 : ℝ), ∃ M_err : ℕ, ∀ η ∈ U, ∀ {B : ℝ}, 0 < B →
      ∀ {z : Fin N → ℕ}, z ∈ net.stoppedDomainPlus B → ∀ t ≤ T,
        |net.stoppedFirstDeriv B j η z f t - net.firstOrderSensitivity j η z f t| ≤
          C * popLyapunov M_err z / Real.sqrt B := by
  let g η r y := ∑ k : Fin M, partialDeriv j (net.propensity k y) η *
    stateDiff (net.stoich k) (fun w ↦ net.expectedOutput η w f r) y
  obtain ⟨K₁, hK₁, m₁, hbd₁⟩ := exists_uniform_nat_pow_bound hpoly
  obtain ⟨K₂, hK₂, c₂, hc₂, m₂, hbd₂⟩ := net.abs_expectedOutput_le_of_polyGrowth hdyn hf
  obtain ⟨K₃, hK₃, c₃, hc₃, m₃, hbd₃⟩ := net.abs_stoppedExpectedOutput_le_of_polyGrowth hdyn hf
  obtain ⟨Ks, hKs, cs, hcs, ms, hsub_bd⟩ := net.abs_expectedOutput_sub_stopped_T_le hdyn hf T
  let Kψ := max K₂ K₃; let cψ := max c₂ c₃; let mψ := max m₂ m₃; let M₀ := max (m₁ + mψ) 1
  let σ := 1 + (net.maxStoichNorm : ℝ)
  let Kg := (M : ℝ) * K₁ * (Kψ * (σ ^ mψ + 1)) * Real.exp (cψ * (T : ℝ))
  let Ke := (M : ℝ) * K₁ * (Ks * Real.exp (cs * (T : ℝ)) * (σ ^ ms + 1))
  have hKψ : 0 ≤ Kψ := hK₂.trans (le_max_left K₂ K₃)
  have hcψ : 0 ≤ cψ := hc₂.trans (le_max_left c₂ c₃)
  have hstep {ψ : (Fin N → ℕ) → ℝ} {r : ℝ≥0} {η : Fin d → ℝ} (hη : η ∈ U) (hr : r ≤ T)
      (hψ : ∀ w, |ψ w| ≤ Kψ * Real.exp (cψ * (r : ℝ)) * popLyapunov mψ w) (y : Fin N → ℕ) :
      |∑ k : Fin M, partialDeriv j (net.propensity k y) η * stateDiff (net.stoich k) ψ y| ≤
        Kg * popLyapunov M₀ y :=
    ((net.abs_sum_mul_stateDiff_le hK₁ (mul_nonneg hKψ (Real.exp_pos _).le)
      (fun k w ↦ hbd₁ k w η hη) hψ y).trans (mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hr hcψ)) hKψ) (by positivity)) (by positivity))
        (popLyapunov_mono_degree (le_max_left _ _) y) (popLyapunov_nonneg _ _)
        (by positivity))).trans_eq (by dsimp [Kg, σ]; ring)
  have hbd_lift {K c : ℝ} {m : ℕ} (hK : K ≤ Kψ) (hc : c ≤ cψ) (hm : m ≤ mψ)
      {ψ : (Fin N → ℕ) → ℝ} {r : ℝ≥0}
      (h : ∀ w, |ψ w| ≤ K * Real.exp (c * (r : ℝ)) * popLyapunov m w) (w : Fin N → ℕ) :
      |ψ w| ≤ Kψ * Real.exp (cψ * (r : ℝ)) * popLyapunov mψ w :=
    (h w).trans (mul_le_mul (mul_le_mul hK (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hc r.coe_nonneg)) (Real.exp_pos _).le hKψ)
      (popLyapunov_mono_degree hm w) (popLyapunov_nonneg _ _) (by positivity))
  have hnn := ((satisfiesPropensityDynkinOn_def net U).mp hdyn).1
  obtain ⟨C, hC, M_err, _, hmain⟩ := net.abs_intervalIntegral_srnLaw_sub_stopped_poly hdyn
    (M₀ := M₀) (Me := m₁ + ms) (le_max_right _ _) (Kg := Kg) (Ke := Ke)
    (by dsimp [Kg, σ]; positivity) (by dsimp [Ke, σ]; positivity) T (g := g)
    (gStop := fun B η r y ↦ net.localStoppedFirstIntegrand B j η f r y)
    (fun η hη t y ↦ continuous_finsetSum _ fun k _ ↦
      continuous_const.mul (net.continuous_stateDiff_expectedOutput_time hdyn hreg hf hη k t y))
    (fun η hη B t y ↦ by
      by_cases hy : y ∈ stoppedDomain B <;> simp only [localStoppedFirstIntegrand, hy, ↓reduceIte]
      · exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul
          (net.continuous_stateDiff_stoppedExpected_time hnn hreg hη f k t hy)
      · exact continuous_const)
    (fun η hη r hr y ↦ hstep hη hr (hbd_lift (le_max_left _ _) (le_max_left _ _)
      (le_max_left _ _) (hbd₂ η hη _)) y)
    (fun B η hη r hr y ↦ by
      by_cases hy : y ∈ stoppedDomain B <;> simp only [localStoppedFirstIntegrand, hy, ↓reduceIte]
      · exact hstep hη hr (hbd_lift (le_max_right _ _) (le_max_right _ _)
          (le_max_right _ _) (hbd₃ η hη B _)) y
      · rw [abs_zero]; exact mul_nonneg (by dsimp [Kg, σ]; positivity) (popLyapunov_nonneg _ _))
    (fun η hη {B} hB r hr y hy ↦ by
      simp only [g, localStoppedFirstIntegrand, hy, ↓reduceIte, ← Finset.sum_sub_distrib,
        ← mul_sub, stateDiff_sub]
      refine (net.abs_sum_mul_stateDiff_le hK₁ (by positivity) (fun k w ↦ hbd₁ k w η hη)
        (hsub_bd η hη hB r hr) y).trans_eq (by dsimp [Ke, σ]; ring))
    (fun B η r y hy ↦ by simp [localStoppedFirstIntegrand, hy])
  refine ⟨C, hC, M_err, fun η hη {B} hB {z} hz t ht ↦ ?_⟩
  rw [net.stoppedFirstDeriv_eq_localIntegral hnn j hη hz f t,
    net.firstOrderSensitivity_eq_double_integral hU hdyn hreg hpoly hf hη z t]
  exact hmain z η hη hB t ht

private lemma stoppedSecondIntegrand_bound (net : ReactionNetwork N M d) {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U) {i j : Fin d}
    (hreg : net.SatisfiesPropensityRegularityOn U i j) {f : (Fin N → ℕ) → ℝ}
    (hf : HasPolyGrowth f) :
    ∃ K ≥ (0 : ℝ), ∃ c ≥ (0 : ℝ), ∃ M₀ : ℕ, 1 ≤ M₀ ∧
      (∀ η ∈ U, ∀ (r : ℝ≥0) (y : Fin N → ℕ),
        |∑ k : Fin M,
            (partialDeriv2 i j (net.propensity k y) η *
                stateDiff (net.stoich k) (fun z ↦ net.expectedOutput η z f r) y +
              partialDeriv i (net.propensity k y) η *
                stateDiff (net.stoich k) (fun z ↦ net.firstOrderSensitivity j η z f r) y +
              partialDeriv j (net.propensity k y) η *
                stateDiff (net.stoich k) (fun z ↦ net.firstOrderSensitivity i η z f r) y)| ≤
          K * Real.exp (c * (r : ℝ)) * popLyapunov M₀ y) ∧
      (∀ (B : ℝ) (η : Fin d → ℝ), η ∈ U → ∀ (r : ℝ≥0) (y : Fin N → ℕ),
        |stoppedSecondIntegrand net B i j η f r y| ≤
          K * Real.exp (c * (r : ℝ)) * popLyapunov M₀ y) := by
  obtain ⟨hc3, hpi, hpj, hpij⟩ := (satisfiesPropensityRegularityOn_def net U i j).mp hreg
  have hreg1 k x := (hc3 k x).of_le (m := 1) (by norm_num)
  obtain ⟨Kij, hKij, mij, hbd_ij⟩ := exists_uniform_nat_pow_bound hpij
  obtain ⟨Ki, hKi, mi, hbd_i⟩ := exists_uniform_nat_pow_bound hpi
  obtain ⟨Kj, hKj, mj, hbd_j⟩ := exists_uniform_nat_pow_bound hpj
  obtain ⟨Kψ, hKψ, cψ, hcψ, mψ, hbd_ψ⟩ := net.abs_expectedOutput_le_of_polyGrowth hdyn hf
  obtain ⟨Kψs, hKψs, cψs, hcψs, mψs, hbd_ψs⟩ :=
    net.abs_stoppedExpectedOutput_le_of_polyGrowth hdyn hf
  obtain ⟨Ksj, hKsj, csj, hcsj, msj, hbd_sj⟩ :=
    net.abs_firstOrderSensitivity_le_of_polyGrowth hU hdyn hreg1 hpj hf
  obtain ⟨Ksjs, hKsjs, csjs, hcsjs, msjs, hbd_sjs⟩ :=
    net.abs_stoppedFirstDeriv_le_of_polyGrowth hdyn hpj hf
  obtain ⟨Ksi, hKsi, csi, hcsi, msi, hbd_si⟩ :=
    net.abs_firstOrderSensitivity_le_of_polyGrowth hU hdyn hreg1 hpi hf
  obtain ⟨Ksis, hKsis, csis, hcsis, msis, hbd_sis⟩ :=
    net.abs_stoppedFirstDeriv_le_of_polyGrowth hdyn hpi hf
  let M₀ :=
    max (max (mij + max mψ mψs) (max (mi + max msj msjs) (mj + max msi msis))) 1
  let Kψm := max Kψ Kψs; let cψm := max cψ cψs; let mψm := max mψ mψs
  let Kjm := max Ksj Ksjs; let cjm := max csj csjs; let mjm := max msj msjs
  let Kim := max Ksi Ksis; let cim := max csi csis; let mim := max msi msis
  let σ := 1 + (net.maxStoichNorm : ℝ)
  let K := (M : ℝ) * (Kij * (Kψm * (σ ^ mψm + 1)) + Ki * (Kjm * (σ ^ mjm + 1)) +
    Kj * (Kim * (σ ^ mim + 1)))
  let c := max cψm (max cjm cim)
  have hKψm : 0 ≤ Kψm := hKψ.trans (le_max_left _ _)
  have hKjm : 0 ≤ Kjm := hKsj.trans (le_max_left _ _)
  have hKim : 0 ≤ Kim := hKsi.trans (le_max_left _ _)
  have hterm {Ka K₁ K₂ c₁ : ℝ} (hKa : 0 ≤ Ka) (hK₁ : 0 ≤ K₁) (hK : K₁ ≤ K₂) (hc : c₁ ≤ c)
      {ma m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (hma : ma + m₂ ≤ M₀)
      {a : Fin M → (Fin N → ℕ) → ℝ} {ψ : (Fin N → ℕ) → ℝ} {r : ℝ≥0}
      (ha : ∀ k y, |a k y| ≤ Ka * popLyapunov ma y)
      (hψ : ∀ z, |ψ z| ≤ K₁ * Real.exp (c₁ * (r : ℝ)) * popLyapunov m₁ z) (y : Fin N → ℕ) :
      |∑ k : Fin M, a k y * stateDiff (net.stoich k) ψ y| ≤
        (M : ℝ) * (Ka * (K₂ * (σ ^ m₂ + 1))) * Real.exp (c * (r : ℝ)) * popLyapunov M₀ y := by
    have hK₂ : 0 ≤ K₂ := hK₁.trans hK
    exact ((net.abs_sum_mul_stateDiff_le hKa (mul_nonneg hK₂ (Real.exp_pos _).le) ha
      (fun z ↦ (hψ z).trans (mul_le_mul (mul_le_mul hK (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hc r.coe_nonneg)) (Real.exp_pos _).le hK₂)
        (popLyapunov_mono_degree hm z) (popLyapunov_nonneg _ _) (by positivity))) y).trans
      (mul_le_mul_of_nonneg_left (popLyapunov_mono_degree hma y)
        (by positivity))).trans_eq (by dsimp [σ]; ring)
  have hc1 : cψm ≤ c := le_max_left _ _
  have hc2 : cjm ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hc3' : cim ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  have hK0 : 0 ≤ K := by dsimp [K, σ]; positivity
  refine ⟨K, hK0, c, (hcψ.trans (le_max_left _ _)).trans hc1, M₀, le_max_right _ _,
    fun η hη r y ↦ (abs_sum_three_le _ _ _).trans ((add_le_add (add_le_add
      (hterm hKij hKψ (le_max_left Kψ Kψs) ((le_max_left cψ cψs).trans hc1) (le_max_left mψ mψs)
        ((le_max_left _ _).trans (le_max_left _ _)) (fun k z ↦ hbd_ij k z η hη) (hbd_ψ η hη r) y)
      (hterm hKi hKsj (le_max_left Ksj Ksjs) ((le_max_left csj csjs).trans hc2)
        (le_max_left msj msjs) (((le_max_left _ _).trans (le_max_right _ _)).trans
        (le_max_left _ _)) (fun k z ↦ hbd_i k z η hη) (hbd_sj η hη r) y))
      (hterm hKj hKsi (le_max_left Ksi Ksis) ((le_max_left csi csis).trans hc3')
        (le_max_left msi msis) (((le_max_right _ _).trans (le_max_right _ _)).trans
        (le_max_left _ _)) (fun k z ↦ hbd_j k z η hη) (hbd_si η hη r) y)).trans_eq
      (by dsimp [K, σ]; ring)), fun B η hη r y ↦ ?_⟩
  by_cases hy : y ∈ stoppedDomain B
  · rw [stoppedSecondIntegrand_of_mem net i j η f r hy]
    exact (abs_sum_three_le _ _ _).trans ((add_le_add (add_le_add
      (hterm hKij hKψs (le_max_right Kψ Kψs) ((le_max_right cψ cψs).trans hc1)
        (le_max_right mψ mψs) ((le_max_left _ _).trans (le_max_left _ _))
        (fun k z ↦ hbd_ij k z η hη) (hbd_ψs η hη B r) y)
      (hterm hKi hKsjs (le_max_right Ksj Ksjs) ((le_max_right csj csjs).trans hc2)
        (le_max_right msj msjs) (((le_max_left _ _).trans (le_max_right _ _)).trans
        (le_max_left _ _)) (fun k z ↦ hbd_i k z η hη) (hbd_sjs B η hη r) y))
      (hterm hKj hKsis (le_max_right Ksi Ksis) ((le_max_right csi csis).trans hc3')
        (le_max_right msi msis) (((le_max_right _ _).trans (le_max_right _ _)).trans
        (le_max_left _ _)) (fun k z ↦ hbd_j k z η hη) (hbd_sis B η hη r) y)).trans_eq
      (by dsimp [K, σ]; ring))
  · rw [stoppedSecondIntegrand_of_notMem net i j η f r hy, abs_zero]
    exact mul_nonneg (mul_nonneg hK0 (Real.exp_pos _).le) (popLyapunov_nonneg _ _)

private lemma abs_sum_mul_stateDiff_err_le (net : ReactionNetwork N M d) {B : ℝ}
    {y : Fin N → ℕ} (hy : y ∈ stoppedDomain B) {a : Fin M → ℝ}
    {φ φStop : (Fin N → ℕ) → ℝ} {Ka Kerr : ℝ} (hKa : 0 ≤ Ka) (hKerr : 0 ≤ Kerr)
    {ma merr Me : ℕ} (hma : ma + merr ≤ Me) (ha : ∀ k, |a k| ≤ Ka * popLyapunov ma y)
    (herr : ∀ {z}, z ∈ net.stoppedDomainPlus B →
      |φStop z - φ z| ≤ Kerr * popLyapunov merr z / Real.sqrt B) :
    |∑ k : Fin M, a k * stateDiff (net.stoich k) (fun z ↦ φ z - φStop z) y| ≤
      ((M : ℝ) * Ka * (Kerr * ((1 + (net.maxStoichNorm : ℝ)) ^ merr + 1))) /
        Real.sqrt B * popLyapunov Me y := by
  have hterm_k (k : Fin M) : |a k * stateDiff (net.stoich k) (fun z ↦ φ z - φStop z) y| ≤
      (Ka * popLyapunov ma y) * (Kerr / Real.sqrt B *
        ((1 + (net.maxStoichNorm : ℝ)) ^ merr + 1) * popLyapunov merr y) := by
    rw [abs_mul]
    refine mul_le_mul (ha k) ?_ (abs_nonneg _) (mul_nonneg hKa (popLyapunov_nonneg _ _))
    rw [stateDiff_apply, ← srnJumpMap_apply]
    have he1 := herr (net.srnJumpMap_mem_stoppedDomainPlus k hy)
    have he2 := herr (net.stoppedDomain_subset_stoppedDomainPlus B hy)
    rw [abs_sub_comm] at he1 he2
    have htri := (abs_sub _ _).trans (add_le_add he1 he2)
    have hply := mul_le_mul_of_nonneg_left (net.popLyapunov_srnJumpMap_le merr k y)
      (div_nonneg hKerr (Real.sqrt_nonneg B))
    simp only [div_eq_mul_inv] at htri hply ⊢; nlinarith
  calc |∑ k : Fin M, _| ≤ ∑ k : Fin M, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin M, _ := Finset.sum_le_sum fun k _ ↦ hterm_k k
    _ = ((M : ℝ) * Ka * (Kerr * ((1 + (net.maxStoichNorm : ℝ)) ^ merr + 1))) /
          Real.sqrt B * popLyapunov (ma + merr) y := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← popLyapunov_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (popLyapunov_mono_degree hma y) (by positivity)

/-- Uniform $O(B^{-1/2})$ sublevel truncation convergence of `stoppedSecondDeriv` to the
unstopped three-term trajectory integral across `η ∈ U`. -/
theorem abs_stoppedSecondDeriv_sub_integral_le (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    {i j : Fin d} (hreg : net.SatisfiesPropensityRegularityOn U i j)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) (T : ℝ≥0) (x₀ : Fin N → ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ η ∈ U, ∀ {B : ℝ}, popLyapunov 1 x₀ ≤ B → ∀ t ≤ T,
      |net.stoppedSecondDeriv B i j η x₀ f t -
        ∫ u in (0 : ℝ)..(t : ℝ), ∫ ω,
          (∑ k : Fin M,
            (partialDeriv2 i j (net.propensity k (jumpProcess ω u.toNNReal)) η *
                stateDiff (net.stoich k) (fun z ↦ net.expectedOutput η z f
                  ((t : ℝ) - u).toNNReal) (jumpProcess ω u.toNNReal) +
              partialDeriv i (net.propensity k (jumpProcess ω u.toNNReal)) η *
                stateDiff (net.stoich k) (fun z ↦ net.firstOrderSensitivity j η z f
                  ((t : ℝ) - u).toNNReal) (jumpProcess ω u.toNNReal) +
              partialDeriv j (net.propensity k (jumpProcess ω u.toNNReal)) η *
                stateDiff (net.stoich k) (fun z ↦ net.firstOrderSensitivity i η z f
                  ((t : ℝ) - u).toNNReal) (jumpProcess ω u.toNNReal))) ∂net.srnLaw η x₀| ≤
        C / Real.sqrt B := by
  let g η r y := ∑ k : Fin M,
    (partialDeriv2 i j (net.propensity k y) η *
        stateDiff (net.stoich k) (fun z ↦ net.expectedOutput η z f r) y +
      partialDeriv i (net.propensity k y) η *
        stateDiff (net.stoich k) (fun z ↦ net.firstOrderSensitivity j η z f r) y +
      partialDeriv j (net.propensity k y) η *
        stateDiff (net.stoich k) (fun z ↦ net.firstOrderSensitivity i η z f r) y)
  obtain ⟨hc3, hpi, hpj, hpij⟩ := (satisfiesPropensityRegularityOn_def net U i j).mp hreg
  have hreg1 k x := (hc3 k x).of_le (m := 1) (by norm_num)
  obtain ⟨K₀, hK₀, c₀, hc₀, M₀, hM₀, hbd, hbd_stop⟩ :=
    net.stoppedSecondIntegrand_bound hU hdyn hreg hf
  obtain ⟨Kij, hKij, mij, hbd_ij⟩ := exists_uniform_nat_pow_bound hpij
  obtain ⟨Ki, hKi, mi, hbd_i⟩ := exists_uniform_nat_pow_bound hpi
  obtain ⟨Kj, hKj, mj, hbd_j⟩ := exists_uniform_nat_pow_bound hpj
  obtain ⟨Ks, hKs, cs, hcs, ms, hsub_bd⟩ := net.abs_expectedOutput_sub_stopped_T_le hdyn hf T
  obtain ⟨Cj, hCj, mj_err, hsub_j⟩ :=
    net.abs_stoppedFirstDeriv_sub_firstOrderSensitivity_poly hU hdyn hreg1 hpj hf T
  obtain ⟨Ci, hCi, mi_err, hsub_i⟩ :=
    net.abs_stoppedFirstDeriv_sub_firstOrderSensitivity_poly hU hdyn hreg1 hpi hf T
  let Me := max (mij + ms) (max (mi + mj_err) (mj + mi_err))
  let Kg := K₀ * Real.exp (c₀ * (T : ℝ))
  let σ := 1 + (net.maxStoichNorm : ℝ)
  let Ke1 := (M : ℝ) * Kij * (Ks * Real.exp (cs * (T : ℝ)) * (σ ^ ms + 1))
  let Ke2 := (M : ℝ) * Ki * (Cj * (σ ^ mj_err + 1))
  let Ke3 := (M : ℝ) * Kj * (Ci * (σ ^ mi_err + 1))
  have hnn := ((satisfiesPropensityDynkinOn_def net U).mp hdyn).1
  have hle {φ : ℝ≥0 → (Fin N → ℕ) → ℝ}
      (h : ∀ r y, |φ r y| ≤ K₀ * Real.exp (c₀ * (r : ℝ)) * popLyapunov M₀ y)
      {r} (hr : r ≤ T) y : |φ r y| ≤ Kg * popLyapunov M₀ y :=
    (h r y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hr hc₀)) hK₀) (popLyapunov_nonneg _ _))
  obtain ⟨C, hC, M_tot, _, hmain⟩ := net.abs_intervalIntegral_srnLaw_sub_stopped_poly hdyn hM₀
    (Kg := Kg) (Ke := Ke1 + Ke2 + Ke3) (by dsimp [Kg]; positivity)
    (by dsimp [Ke1, Ke2, Ke3, σ]; positivity) T (g := g)
    (gStop := fun B η r y ↦ net.stoppedSecondIntegrand B i j η f r y)
    (fun η hη t y ↦ continuous_finsetSum _ fun k _ ↦ ((continuous_const.mul
      (net.continuous_stateDiff_expectedOutput_time hdyn hreg1 hf hη k t y)).add
      (continuous_const.mul
        (net.continuous_stateDiff_firstOrder_time hU hdyn hreg1 hpj hf hη k t y))).add
      (continuous_const.mul
        (net.continuous_stateDiff_firstOrder_time hU hdyn hreg1 hpi hf hη k t y)))
    (fun η hη B t y ↦ by
      by_cases hy : y ∈ stoppedDomain B
      · simp_rw [stoppedSecondIntegrand_of_mem net i j η f _ hy]
        refine continuous_finsetSum _ fun k _ ↦ ?_
        have hsc (m : Fin d) : Continuous (fun u : ℝ ↦ stateDiff (net.stoich k)
            (fun z ↦ net.stoppedFirstDeriv B m η z f ((t : ℝ) - u).toNNReal) y) := by
          simp only [stateDiff_apply, ← srnJumpMap_apply]
          exact ((continuous_toNNReal_stoppedFirstDeriv net hU hreg1 m hη
            (net.srnJumpMap_mem_stoppedDomainPlus k hy) f).comp
              ((continuous_const (y := (t : ℝ))).sub continuous_id)).sub
            ((continuous_toNNReal_stoppedFirstDeriv net hU hreg1 m hη
              (net.stoppedDomain_subset_stoppedDomainPlus B hy) f).comp
                ((continuous_const (y := (t : ℝ))).sub continuous_id))
        exact ((continuous_const.mul (net.continuous_stateDiff_stoppedExpected_time hnn hreg1 hη f
          k t hy)).add (continuous_const.mul (hsc j))).add (continuous_const.mul (hsc i))
      · simp_rw [stoppedSecondIntegrand_of_notMem net i j η f _ hy]; exact continuous_const)
    (fun η hη _ hr y ↦ hle (hbd η hη) hr y)
    (fun B η hη _ hr y ↦ hle (hbd_stop B η hη) hr y)
    (fun η hη {B} hB r hr y hy ↦ by
      rw [stoppedSecondIntegrand_of_mem net i j η f r hy]; dsimp only [g]
      rw [← Finset.sum_sub_distrib]
      have hlin (a b₁ b₂ c d₁ d₂ e f₁ f₂ : ℝ) : (a * b₁ + c * d₁ + e * f₁) -
          (a * b₂ + c * d₂ + e * f₂) = a * (b₁ - b₂) + c * (d₁ - d₂) + e * (f₁ - f₂) := by ring
      simp_rw [hlin, stateDiff_sub]
      have hb1 := net.abs_sum_mul_stateDiff_err_le (Me := Me) hy hKij
        (mul_nonneg hKs (Real.exp_pos _).le) (le_max_left _ _) (fun k ↦ hbd_ij k y η hη)
        (fun {z} _ ↦ by rw [abs_sub_comm]; exact (hsub_bd η hη hB r hr z).trans_eq (by ring))
      have hb2 := net.abs_sum_mul_stateDiff_err_le (Me := Me) hy hKi hCj
        ((le_max_left _ _).trans (le_max_right _ _)) (fun k ↦ hbd_i k y η hη)
        (fun {z} hz ↦ hsub_j η hη hB hz r hr)
      have hb3 := net.abs_sum_mul_stateDiff_err_le (Me := Me) hy hKj hCi
        ((le_max_right _ _).trans (le_max_right _ _)) (fun k ↦ hbd_j k y η hη)
        (fun {z} hz ↦ hsub_i η hη hB hz r hr)
      exact (abs_sum_three_le _ _ _).trans
        ((add_le_add (add_le_add hb1 hb2) hb3).trans_eq (by dsimp [Ke1, Ke2, Ke3, σ]; ring)))
    (fun B η r y hy ↦ net.stoppedSecondIntegrand_of_notMem i j η f r hy)
  refine ⟨C * popLyapunov M_tot x₀, mul_nonneg hC (popLyapunov_nonneg _ _),
    fun η hη {B} hBx₀ t ht ↦ ?_⟩
  have hBpos : 0 < B := lt_of_lt_of_le (popLyapunov_pos 1 x₀) hBx₀
  rw [net.stoppedSecondDeriv_eq_integral hnn i j hη
    (net.stoppedDomain_subset_stoppedDomainPlus B ((mem_stoppedDomain_iff).mpr hBx₀)) f t]
  exact hmain x₀ η hη hBpos t ht

end ReactionNetwork

end TruncationConvergence

end Papers.arxiv_2410_11471

end
