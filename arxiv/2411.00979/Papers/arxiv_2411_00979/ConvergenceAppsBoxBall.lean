module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, "A Block Coordinate
   and Variance-Reduced Method for Generalized Variational Inequalities of Minty Type",
   arXiv:2411.00979v1, https://arxiv.org/abs/2411.00979. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00979.Regression
public import Papers.arxiv_2411_00979.StepSizeSchedules

import Papers.arxiv_2411_00979.ConvergenceAppsDomain
import Papers.arxiv_2411_00979.ConvergenceAppsHelpers
import Papers.arxiv_2411_00979.MainTheoremCaseTwo

/-!
# Section 4.3 Formulation B: Box–`ℓ₁` Ball `ℓ_∞` Regression Convergence (`arXiv:2411.00979`)

End-to-end convergence bounds for Section 4.3 Formulation B box-constrained `ℓ_∞` regression on
`[-1, 1]^d × B_1^n` (`boxRegBall_rem_convergence_le_r25`, `boxRegBall_rem_convergence_le_half`,
`boxRegBall_remCanon_convergence_le`), achieving expected objective suboptimality `≤ 5 / A_k`.

## Source correspondence

Read against `main.tex` (`sec:apps`, lines 863–892,
`arXiv:2411.00979v1`).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2411_00979

/-! ### 1. Section 4.3 — Box-Constrained `ℓ_∞` Regression (Formulation B: Box–`ℓ₁` Ball) -/

section BoxRegBallConvergence

private lemma convex_boxRegBallDom (d n : ℕ) : Convex ℝ (boxRegBallDom d n) := by
  intro x hx x' hx' a b ha hb hab
  rw [mem_boxRegBallDom_iff] at hx hx' ⊢
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [boxRegPrimal_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul, ← boxRegPrimal_apply x j, ← boxRegPrimal_apply x' j]
    calc |a * boxRegPrimal x j + b * boxRegPrimal x' j|
          ≤ a * |boxRegPrimal x j| + b * |boxRegPrimal x' j| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      _ ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.1 j) ha)
            (mul_le_mul_of_nonneg_left (hx'.1 j) hb)
      _ = 1 := by linarith
  · have hdual : boxRegDual (a • x + b • x') = a • boxRegDual x + b • boxRegDual x' := by
      ext i; simp [boxRegDual_apply]
    calc GameTheory.l1NormVec (boxRegDual (a • x + b • x'))
          ≤ a * GameTheory.l1NormVec (boxRegDual x) +
              b * GameTheory.l1NormVec (boxRegDual x') := by
            rw [hdual]
            exact (GameTheory.l1NormVec_add_le _ _).trans_eq (by
              rw [GameTheory.l1NormVec_smul, GameTheory.l1NormVec_smul, abs_of_nonneg ha,
                abs_of_nonneg hb])
      _ ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hx'.2 hb)
      _ = 1 := by linarith

private lemma isCompact_boxRegBallDom (d n : ℕ) : IsCompact (boxRegBallDom d n) := by
  have hcont_l1 : Continuous (GameTheory.l1NormVec : (Fin n → ℝ) → ℝ) := by
    simp_rw [GameTheory.l1NormVec_def]
    exact continuous_sum_univ _ fun i ↦ continuous_abs.comp (continuous_apply i)
  have hball : IsCompact { y : Fin n → ℝ | GameTheory.l1NormVec y ≤ 1 } := by
    have hclosed : IsClosed { y : Fin n → ℝ | GameTheory.l1NormVec y ≤ 1 } :=
      isClosed_le hcont_l1 continuous_const
    have hsub : { y : Fin n → ℝ | GameTheory.l1NormVec y ≤ 1 } ⊆ { y | ∀ i, |y i| ≤ 1 } :=
      fun y hy i ↦ (Finset.single_le_sum (f := fun r ↦ |y r|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ i)).trans (by simpa [GameTheory.l1NormVec_apply] using hy)
    exact (isCompact_box_vec n).of_isClosed_subset hclosed hsub
  have himg : boxRegBallDom d n = (fun q : (Fin d → ℝ) × (Fin n → ℝ) ↦
      (WithLp.toLp 2 (Sum.elim q.1 q.2) : EuclideanSpace ℝ (Fin d ⊕ Fin n))) ''
      ({ z : Fin d → ℝ | ∀ j, |z j| ≤ 1 } ×ˢ { y : Fin n → ℝ | GameTheory.l1NormVec y ≤ 1 }) := by
    ext x; constructor
    · intro hx; rw [mem_boxRegBallDom_iff] at hx
      refine ⟨(boxRegPrimal x, boxRegDual x), hx, ?_⟩
      simpa only [boxRegPair_def] using boxRegPair_primal_dual x
    · rintro ⟨⟨z, y⟩, ⟨hz, hy⟩, rfl⟩
      dsimp only
      have hpair : (WithLp.toLp 2 (Sum.elim z y) : EuclideanSpace ℝ (Fin d ⊕ Fin n)) =
          boxRegPair z y := (congrFun (congrFun boxRegPair_def z) y).symm
      rw [mem_boxRegBallDom_iff, hpair, boxRegPrimal_boxRegPair, boxRegDual_boxRegPair]
      exact ⟨hz, hy⟩
  rw [himg]; exact ((isCompact_box_vec d).prod hball).image (continuous_sumPair d n)

private lemma isStronglyConvexWrt_boxRegEuclidPot {d n : ℕ} {p : Fin d → ℝ} (hp : ∀ j, 0 ≤ p j) :
    TauCeti.IsStronglyConvexWrt (boxRegBallDom d n) (boxRegEuclidPrimalNorm p) 1
      (boxRegEuclidPot p) := by
  refine TauCeti.isStronglyConvexWrt_iff.mpr ⟨convex_boxRegBallDom d n,
    fun x _ x' _ a b _ _ hab ↦ ?_⟩
  have hid (c s t : ℝ) : c * (a * s + b * t) ^ 2 =
      a * (c * s ^ 2) + b * (c * t ^ 2) - a * b * (c * (s - t) ^ 2) := by
    have ha' : a ^ 2 = a - a * b := by nlinarith
    have hb' : b ^ 2 = b - a * b := by nlinarith
    have hc : (a * s + b * t) ^ 2 = a * s ^ 2 + b * t ^ 2 - a * b * (s - t) ^ 2 := by nlinarith
    rw [hc]; ring
  have hsub1 (j : Fin d) : boxRegPrimal (x - x') j = boxRegPrimal x j - boxRegPrimal x' j := by
    simp [boxRegPrimal_apply]
  have hsub2 (i : Fin n) : boxRegDual (x - x') i = boxRegDual x i - boxRegDual x' i := by
    simp [boxRegDual_apply]
  have hnorm : boxRegEuclidPrimalNorm p (x - x') ^ 2 =
      (∑ j : Fin d, p j * (boxRegPrimal x j - boxRegPrimal x' j) ^ 2) +
        ∑ i : Fin n, (boxRegDual x i - boxRegDual x' i) ^ 2 := by
    rw [boxRegEuclidPrimalNorm_apply, Real.sq_sqrt (add_nonneg
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
    simp_rw [hsub1, hsub2]
  simp only [boxRegEuclidPot_apply, hnorm]
  have hz : ∑ j : Fin d, p j * boxRegPrimal (a • x + b • x') j ^ 2 =
      a * (∑ j, p j * boxRegPrimal x j ^ 2) + b * (∑ j, p j * boxRegPrimal x' j ^ 2) -
        a * b * (∑ j, p j * (boxRegPrimal x j - boxRegPrimal x' j) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simpa only [boxRegPrimal_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
        hid (p j) (boxRegPrimal x j) (boxRegPrimal x' j)
  have hy : ∑ i : Fin n, boxRegDual (a • x + b • x') i ^ 2 =
      a * (∑ i, boxRegDual x i ^ 2) + b * (∑ i, boxRegDual x' i ^ 2) -
        a * b * (∑ i, (boxRegDual x i - boxRegDual x' i) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simpa only [boxRegDual_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul] using
        hid 1 (boxRegDual x i) (boxRegDual x' i)
  linarith

private lemma differentiableAt_boxRegEuclidPot {d n : ℕ} (p : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) : DifferentiableAt ℝ (boxRegEuclidPot p) x := by
  have hfn : boxRegEuclidPot (n := n) p =
      fun u ↦ (1 / 2 : ℝ) * ∑ k : Fin d ⊕ Fin n, Sum.elim p (fun _ ↦ (1 : ℝ)) k * u k ^ 2 := by
    ext u; rw [boxRegEuclidPot_apply, Fintype.sum_sum_type]
    simp [boxRegPrimal_apply, boxRegDual_apply]
  rw [hfn]; exact differentiableAt_weighted_half_sq _ x

private lemma continuousOn_boxRegEuclidPot {d n : ℕ} (p : Fin d → ℝ) :
    ContinuousOn (boxRegEuclidPot (n := n) p) (boxRegBallDom d n) :=
  (continuous_iff_continuousAt.mpr fun x ↦
    (differentiableAt_boxRegEuclidPot p x).continuousAt).continuousOn

private lemma boxRegBall_rem_core {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ ℱp : Filtration ℕ mΩ} {d n : ℕ} [NeZero d] [NeZero n]
    (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) (p : Fin d → ℝ) (Lval : ℝ)
    (_hLval : 0 < Lval) (hp_pos : ∀ j, 0 < p j) (hp_sum : ∑ j : Fin d, p j = 1)
    (hlpq : IsLpqBound (boxRegBallDom d n) (boxRegEuclidPrimalNorm p) (boxRegEuclidDualNorm p)
      (boxRegDecomp A b) p p Lval)
    {z₀ zStar : Fin d → ℝ} (hz₀ : ∀ j, |z₀ j| ≤ 1) (hzStar : ∀ j, |zStar j| ≤ 1)
    {J J' : ℕ → Ω → Fin d} (hs : IsRemSampling μ ℱ ℱp p p J J')
    {a : ℕ → ℝ} (ha0 : a 0 = 0) (ha_nn : ∀ r, 0 ≤ a r) {k : ℕ} (hk : 1 ≤ k)
    (ha_pos : ∀ i ∈ Finset.Icc 1 k, 0 < a i)
    (hstep_growth : ∀ j : Fin d, ∀ i, 2 ≤ i → i ≤ k → a i ^ 2 ≤ (1 + p j / 5) * a (i - 1) ^ 2)
    (hstep_Lpq : ∀ i ∈ Finset.Icc 1 k, (75 / 2 : ℝ) * Lval ^ 2 * a i ^ 2 - 1 / 4 ≤ 0) :
    let x₀ := boxRegPair z₀ 0
    let xBar := remAvgX (boxRegBallDom d n) (boxRegDecomp A b) 0 (boxRegEuclidPot p) x₀ p a J J' k
    ∫ ω, (linftyNormVec (A *ᵥ boxRegPrimal (xBar ω) - b) - linftyNormVec (A *ᵥ zStar - b)) ∂μ ≤
      5 / remA a k := by
  intro x₀ xBar
  classical
  have := hs.isProbabilityMeasure
  have hx₀ : x₀ ∈ boxRegBallDom d n :=
    mem_boxRegBallDom_iff.mpr
      ⟨fun j ↦ by dsimp only [x₀]; rw [boxRegPrimal_boxRegPair]; exact hz₀ j,
        by simp [x₀, GameTheory.l1NormVec_apply]⟩
  have hcomp := isCompact_boxRegBallDom d n
  have hpsi_sc := isStronglyConvexWrt_boxRegEuclidPot (n := n) fun j ↦ (hp_pos j).le
  have hpsi_cont := continuousOn_boxRegEuclidPot (n := n) p
  have hex : ∀ zPt A', 0 ≤ A' → ∃ u ∈ boxRegBallDom d n,
      IsMinOn (remProxObj 0 (boxRegEuclidPot p) x₀ zPt A') (boxRegBallDom d n) u := fun zPt A' hA' ↦
    exists_isMinOn_remProxObj_of_isCompact ⟨x₀, hx₀⟩ hcomp lowerSemicontinuousOn_const hpsi_cont hA'
  have hex_ghost : ∀ y ∈ boxRegBallDom d n, DifferentiableAt ℝ (boxRegEuclidPot p) y →
      ∀ v : EuclideanSpace ℝ (Fin d ⊕ Fin n), ∃ u ∈ boxRegBallDom d n,
        IsMinOn (Optimization.bregmanProxObj (boxRegEuclidPot p) (innerSL ℝ v) 1 y)
          (boxRegBallDom d n) u := fun y _ _ v ↦
    hcomp.exists_isMinOn ⟨x₀, hx₀⟩
      (Optimization.continuousOn_bregmanProxObj (innerSL ℝ v) 1 y hpsi_cont)
  let yPick : EuclideanSpace ℝ (Fin d ⊕ Fin n) → Fin n → ℝ := fun u ↦
    if hu : u ∈ boxRegBallDom d n then
      let iStar := Classical.choose (boxReg_linfty_gap_le_gmviGap A b hu hzStar)
      Real.sign ((A *ᵥ boxRegPrimal u - b) iStar) • Pi.single iStar 1
    else 0
  let xMaxFun : EuclideanSpace ℝ (Fin d ⊕ Fin n) → EuclideanSpace ℝ (Fin d ⊕ Fin n) :=
    fun u ↦ boxRegPair zStar (yPick u)
  let xMax : Ω → EuclideanSpace ℝ (Fin d ⊕ Fin n) := fun ω ↦ xMaxFun (xBar ω)
  have hxBar_mem (ω : Ω) : xBar ω ∈ boxRegBallDom d n :=
    remAvgX_mem_domG (convex_boxRegBallDom d n) (boxRegDecomp A b) hx₀ p ha_nn hk ha_pos hex J J' ω
  have hxMax_spec (ω : Ω) : xMax ω ∈ boxRegBallDom d n ∧
      (∑ i : Fin n, yPick (xBar ω) i ^ 2 ≤ 1) ∧
      linftyNormVec (A *ᵥ boxRegPrimal (xBar ω) - b) - linftyNormVec (A *ᵥ zStar - b) ≤
        gmviGap (boxRegOp A b) 0 (xBar ω) (xMax ω) := by
    have hspec := Classical.choose_spec (boxReg_linfty_gap_le_gmviGap A b (hxBar_mem ω) hzStar)
    simpa only [xMax, xMaxFun, yPick, dite_eq_left_of_eq_true (eq_true (hxBar_mem ω))] using hspec
  have hD_le (ω : Ω) : bregmanDivergence (boxRegEuclidPot p) (xMax ω) x₀ ≤ 5 / 2 :=
    (bregmanDivergence_boxRegEuclidPot_eq_and_le (fun j ↦ (hp_pos j).le) hp_sum hz₀ hzStar
      (hxMax_spec ω).2.1).2
  have hx_int : Integrable xMax μ := integrable_comp_remAvgX hs _ _ _ _ _ _ _ xMaxFun
  have hx_D : Integrable (fun ω ↦ bregmanDivergence (boxRegEuclidPot p) (xMax ω) x₀) μ :=
    integrable_comp_remAvgX hs _ _ _ _ _ _ _ (fun u ↦ bregmanDivergence (boxRegEuclidPot p)
      (xMaxFun u) x₀)
  have hx_pSq : Integrable (fun ω ↦ boxRegEuclidPrimalNorm p
      (xMax ω - remX (boxRegBallDom d n) (boxRegDecomp A b) 0 (boxRegEuclidPot p) x₀ p a J J' k
        ω) ^ 2) μ :=
    integrable_comp_remX_prefix hs _ _ _ _ _ _ k fun seq u ↦
      boxRegEuclidPrimalNorm p (xMaxFun u - seq ⟨k, Nat.lt_succ_self k⟩) ^ 2
  have hgap_int : Integrable (fun ω ↦ gmviGap (boxRegOp A b) 0 (xBar ω) (xMax ω)) μ :=
    integrable_comp_remAvgX hs _ _ _ _ _ _ _ fun u ↦ gmviGap (boxRegOp A b) 0 u (xMaxFun u)
  have hreg_int : Integrable (fun ω ↦ linftyNormVec (A *ᵥ boxRegPrimal (xBar ω) - b) -
      linftyNormVec (A *ᵥ zStar - b)) μ :=
    integrable_comp_remAvgX hs _ _ _ _ _ _ _
      fun u ↦ linftyNormVec (A *ᵥ boxRegPrimal u - b) - linftyNormVec (A *ᵥ zStar - b)
  have hmono_reg := integral_mono hreg_int hgap_int fun ω ↦ (hxMax_spec ω).2.2
  have hD_int_le : ∫ ω, bregmanDivergence (boxRegEuclidPot p) (xMax ω) x₀ ∂μ ≤ 5 / 2 := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono hx_D (integrable_const (5 / 2 : ℝ)) hD_le
  have hAk := remA_pos_of_Icc' ha_nn hk ha_pos
  have hrem := integral_gmviGap_remAvgX_random_le hs (isFiniteSumDecomp_boxRegDecomp A b _)
    (isMonotoneOperatorOn_boxRegOp A b _) (isDualNormPair_boxRegEuclidNorm hp_pos)
    (convexOn_const 0 (convex_boxRegBallDom d n)) hpsi_sc hx₀
    (differentiableAt_boxRegEuclidPot p x₀)
    (fun y _ _ _ w _ _ ↦ differentiableAt_boxRegEuclidPot p w) hex hex_ghost hp_pos hp_pos
    hlpq ha0 ha_nn hk ha_pos hstep_growth hstep_Lpq xMax (fun ω ↦ (hxMax_spec ω).1) hx_int
    hx_D hx_pSq hgap_int
  exact hmono_reg.trans (hrem.trans (div_le_div_of_nonneg_right
    (by linarith : 2 * ∫ ω, bregmanDivergence (boxRegEuclidPot p) (xMax ω) x₀ ∂μ ≤ 5) hAk.le))

/-- **Section 4.3 Formulation B (`boxRegProb25 τ`, `remConstStep`)**: under `p_j ∝ τ_j^{2/5}`
with `Lval = ‖τ‖_{2/5}`, `E[‖A z̄_k - b‖_∞ - ‖A z_* - b‖_∞] ≤ 5 / A_k`. -/
theorem boxRegBall_rem_convergence_le_r25 {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ ℱp : Filtration ℕ mΩ} {d n : ℕ} [NeZero d] [NeZero n]
    (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) (hτ : ∀ j : Fin d, 0 < boxRegColL2 A j)
    {z₀ zStar : Fin d → ℝ} (hz₀ : ∀ j, |z₀ j| ≤ 1) (hzStar : ∀ j, |zStar j| ≤ 1)
    {J J' : ℕ → Ω → Fin d}
    (hs : IsRemSampling μ ℱ ℱp (boxRegProb25 (boxRegColL2 A))
      (boxRegProb25 (boxRegColL2 A)) J J')
    {k : ℕ} (hk : 1 ≤ k) :
    let τ := boxRegColL2 A
    let p := boxRegProb25 τ
    let Lval := lpQuasiNormVec ((2 : ℝ) / 5) τ
    let a := remConstStep Lval
    let xBar := remAvgX (boxRegBallDom d n) (boxRegDecomp A b) 0 (boxRegEuclidPot p)
      (boxRegPair z₀ 0) p a J J' k
    ∫ ω, (linftyNormVec (A *ᵥ boxRegPrimal (xBar ω) - b) - linftyNormVec (A *ᵥ zStar - b)) ∂μ ≤
      5 / remA a k := by
  intro τ p Lval a xBar
  obtain ⟨hp_dist, hp_pos, _⟩ := isProbDist_boxRegProb25 hτ
  have hLval : 0 < Lval := by
    dsimp only [Lval]; rw [lpQuasiNormVec_apply]
    exact Real.rpow_pos_of_pos (Finset.sum_pos (fun j _ ↦ Real.rpow_pos_of_pos
      (abs_pos.mpr (hτ j).ne') _) Finset.univ_nonempty) _
  have hstep := fun j ↦ remConstStep_satisfies_conditions hLval le_rfl (hp_pos j).le
  exact boxRegBall_rem_core A b p Lval hLval hp_pos hp_dist.sum_eq_one
    (isLpqBound_and_Lpq_le_boxRegBall_r25 A b hτ).1 hz₀ hzStar hs (remConstStep_zero Lval)
    (remConstStep_nonneg hLval) hk (fun i hi ↦ remConstStep_pos hLval (Finset.mem_Icc.mp hi).1)
    (fun j i hi _ ↦ by simpa only [mul_zero, zero_add, div_one] using (hstep j).1 i hi)
    (fun i hi ↦ (hstep ⟨0, NeZero.pos d⟩).2.2 i (Finset.mem_Icc.mp hi).1)

/-- **Section 4.3 Formulation B (`impProbP τ`, `remConstStep`)**: under `p_j ∝ √τ_j` with
`Lval = √d ‖τ‖_{1/2}`, `E[‖A z̄_k - b‖_∞ - ‖A z_* - b‖_∞] ≤ 5 / A_k`. -/
theorem boxRegBall_rem_convergence_le_half {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {d n : ℕ} [NeZero d] [NeZero n]
    (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) (hτ : ∀ j : Fin d, 0 < boxRegColL2 A j)
    {z₀ zStar : Fin d → ℝ} (hz₀ : ∀ j, |z₀ j| ≤ 1) (hzStar : ∀ j, |zStar j| ≤ 1)
    {J J' : ℕ → Ω → Fin d}
    (hs : IsRemSampling μ ℱ ℱp (impProbP (boxRegColL2 A)) (impProbP (boxRegColL2 A)) J J')
    {k : ℕ} (hk : 1 ≤ k) :
    let τ := boxRegColL2 A
    let p := impProbP τ
    let Lval := Real.sqrt (d : ℝ) * lhalfNormVec τ
    let a := remConstStep Lval
    let xBar := remAvgX (boxRegBallDom d n) (boxRegDecomp A b) 0 (boxRegEuclidPot p)
      (boxRegPair z₀ 0) p a J J' k
    ∫ ω, (linftyNormVec (A *ᵥ boxRegPrimal (xBar ω) - b) - linftyNormVec (A *ᵥ zStar - b)) ∂μ ≤
      5 / remA a k := by
  intro τ p Lval a xBar
  have hp_pos := impProbP_pos hτ
  have hLval : 0 < Lval := mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d)))
    (by
      rw [lhalfNormVec_of_nonneg fun j ↦ (hτ j).le]
      exact sq_pos_of_pos (sum_sqrt_pos_of_exists_pos ⟨⟨0, NeZero.pos d⟩, hτ _⟩))
  have hstep := fun j ↦ remConstStep_satisfies_conditions hLval le_rfl (hp_pos j).le
  exact boxRegBall_rem_core A b p Lval hLval hp_pos
    (sum_impProbP_eq_one ⟨⟨0, NeZero.pos d⟩, hτ _⟩)
    (isLpqBound_and_Lpq_le_boxRegBall_half A b hτ).1 hz₀ hzStar hs (remConstStep_zero Lval)
    (remConstStep_nonneg hLval) hk (fun i hi ↦ remConstStep_pos hLval (Finset.mem_Icc.mp hi).1)
    (fun j i hi _ ↦ by simpa only [mul_zero, zero_add, div_one] using (hstep j).1 i hi)
    (fun i hi ↦ (hstep ⟨0, NeZero.pos d⟩).2.2 i (Finset.mem_Icc.mp hi).1)

/-- **Canonical Section 4.3 Formulation B Convergence** on `remCanonMeasure`. -/
theorem boxRegBall_remCanon_convergence_le {d n : ℕ} [NeZero d] [NeZero n]
    (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) (hτ : ∀ j : Fin d, 0 < boxRegColL2 A j)
    {z₀ zStar : Fin d → ℝ} (hz₀ : ∀ j, |z₀ j| ≤ 1) (hzStar : ∀ j, |zStar j| ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    let τ := boxRegColL2 A
    let p25 := boxRegProb25 τ
    let L25 := lpQuasiNormVec ((2 : ℝ) / 5) τ
    let ph := impProbP τ
    let Lh := Real.sqrt (d : ℝ) * lhalfNormVec τ
    let xBar25 := remAvgX (boxRegBallDom d n) (boxRegDecomp A b) 0 (boxRegEuclidPot p25)
      (boxRegPair z₀ 0) p25 (remConstStep L25) (fun r ω ↦ ω (2 * r)) (fun r ω ↦ ω (2 * r + 1)) k
    let xBarH := remAvgX (boxRegBallDom d n) (boxRegDecomp A b) 0 (boxRegEuclidPot ph)
      (boxRegPair z₀ 0) ph (remConstStep Lh) (fun r ω ↦ ω (2 * r)) (fun r ω ↦ ω (2 * r + 1)) k
    ∫ ω, (linftyNormVec (A *ᵥ boxRegPrimal (xBar25 ω) - b) -
        linftyNormVec (A *ᵥ zStar - b)) ∂(remCanonMeasure p25 p25) ≤
      5 / remA (remConstStep L25) k ∧
    ∫ ω, (linftyNormVec (A *ᵥ boxRegPrimal (xBarH ω) - b) -
        linftyNormVec (A *ᵥ zStar - b)) ∂(remCanonMeasure ph ph) ≤
      5 / remA (remConstStep Lh) k := by
  intro τ p25 L25 ph Lh xBar25 xBarH
  have h25 := (isProbDist_boxRegProb25 hτ).1
  have hh := isProbDist_impProbP ⟨⟨0, NeZero.pos d⟩, hτ _⟩
  exact ⟨boxRegBall_rem_convergence_le_r25 A b hτ hz₀ hzStar
      (isRemSampling_canon h25.nonneg h25.sum_eq_one h25.nonneg h25.sum_eq_one) hk,
    boxRegBall_rem_convergence_le_half A b hτ hz₀ hzStar
      (isRemSampling_canon hh.nonneg hh.sum_eq_one hh.nonneg hh.sum_eq_one) hk⟩

end BoxRegBallConvergence

end Papers.arxiv_2411_00979
