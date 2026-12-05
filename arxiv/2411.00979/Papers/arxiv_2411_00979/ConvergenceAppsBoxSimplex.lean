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

public import Papers.arxiv_2411_00979.MainTheoremSetup
public import Papers.arxiv_2411_00979.Regression
public import Papers.arxiv_2411_00979.StepSizeSchedules

import Mathlib.Analysis.Calculus.FDeriv.Add
import Papers.arxiv_2411_00979.ConvergenceAppsDomain
import Papers.arxiv_2411_00979.ConvergenceAppsHelpers
import Papers.arxiv_2411_00979.MainTheoremCaseTwo

/-!
# Section 4.3 Formulation A: Box–Simplex `ℓ_∞` Regression Convergence (`arXiv:2411.00979`)

End-to-end convergence bounds for Section 4.3 Formulation A box–simplex `ℓ_∞` regression
(`boxSimplex_rem_convergence_le`, `boxSimplex_remCanon_convergence_le`) on `[-1, 1]^d × Δ^n`,
handling boundary differentiability of the mixed quadratic–entropic potential via interior
positivity of proximal steps.

## Source correspondence

Read against `main.tex` (`sec:apps`, lines 813–862,
`arXiv:2411.00979v1`).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2411_00979

/-! ### 1. Section 4.3 — Box-Constrained `ℓ_∞` Regression (Formulation A: Box–Simplex) -/

section BoxSimplexConvergence

private lemma isCompact_boxSimplexDom (d n : ℕ) : IsCompact (boxSimplexDom d n) := by
  have himg : boxSimplexDom d n = (fun q : (Fin d → ℝ) × (Fin n → ℝ) ↦
      (WithLp.toLp 2 (Sum.elim q.1 q.2) : EuclideanSpace ℝ (Fin d ⊕ Fin n))) ''
      ({ z : Fin d → ℝ | ∀ j, |z j| ≤ 1 } ×ˢ { y : Fin n → ℝ | IsProbDist y }) := by
    ext x; constructor
    · intro hx; rw [mem_boxSimplexDom_iff] at hx
      refine ⟨(boxRegPrimal x, boxRegDual x), hx, ?_⟩
      simpa only [boxRegPair_def] using boxRegPair_primal_dual x
    · rintro ⟨⟨z, y⟩, ⟨hz, hy⟩, rfl⟩
      dsimp only
      have hpair : (WithLp.toLp 2 (Sum.elim z y) : EuclideanSpace ℝ (Fin d ⊕ Fin n)) =
          boxRegPair z y := (congrFun (congrFun boxRegPair_def z) y).symm
      rw [mem_boxSimplexDom_iff, hpair, boxRegPrimal_boxRegPair, boxRegDual_boxRegPair]
      exact ⟨hz, hy⟩
  rw [himg]
  exact ((isCompact_box_vec d).prod GameTheory.isCompact_isProbDist).image (continuous_sumPair d n)

private lemma continuous_boxRegOp {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) :
    Continuous (boxRegOp A b) := by
  rw [boxRegOp_def, boxRegPair_def]
  refine (continuous_sumPair d n).comp (Continuous.prodMk ?_ ?_)
  · refine continuous_pi fun j ↦ ?_
    simp only [Matrix.transpose_apply, boxRegDual_apply]
    refine continuous_sum_univ
      (fun i (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) ↦ A i j * x (.inr i)) fun i ↦ ?_
    exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin d ⊕ Fin n ↦ ℝ) (.inr i))
  · refine continuous_pi fun i ↦ ?_
    simp only [Pi.neg_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, boxRegPrimal_apply]
    refine Continuous.neg (Continuous.sub (continuous_sum_univ
      (fun j (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) ↦ A i j * x (.inl j)) fun j ↦ ?_)
      continuous_const)
    exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin d ⊕ Fin n ↦ ℝ) (.inl j))

private lemma continuousOn_boxSimplexPot {d n : ℕ} (p : Fin d → ℝ) :
    ContinuousOn (boxSimplexPot (n := n) p) (boxSimplexDom d n) := by
  have hc : Continuous (boxSimplexPot (n := n) p) := by
    rw [boxSimplexPot_def]
    refine Continuous.add (continuous_const.mul (continuous_sum_univ
      (fun j (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) ↦ p j * boxRegPrimal x j ^ 2) fun j ↦ ?_))
      (GameTheory.continuous_shiftedNegEntropy.comp (continuous_pi fun i ↦ ?_))
    · rw [show (fun x : EuclideanSpace ℝ (Fin d ⊕ Fin n) ↦ p j * boxRegPrimal x j ^ 2) =
          fun x ↦ p j * x (.inl j) ^ 2 from by ext x; simp [boxRegPrimal_apply]]
      exact continuous_const.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin d ⊕ Fin n ↦ ℝ) (.inl j)).pow 2)
    · simpa only [boxRegDual_apply] using
        PiLp.continuous_apply 2 (fun _ : Fin d ⊕ Fin n ↦ ℝ) (.inr i)
  exact hc.continuousOn

private lemma differentiableAt_boxSimplexPot {d n : ℕ} (p : Fin d → ℝ)
    {w : EuclideanSpace ℝ (Fin d ⊕ Fin n)} (hy : ∀ i : Fin n, w (.inr i) ≠ 0) :
    DifferentiableAt ℝ (boxSimplexPot p) w := by
  rw [boxSimplexPot_def, boxRegPrimal_def, boxRegDual_def]
  dsimp only
  have h1 : (fun u : EuclideanSpace ℝ (Fin d ⊕ Fin n) ↦
      (1 / 2 : ℝ) * ∑ j : Fin d, p j * u (.inl j) ^ 2) =
      fun u ↦ (1 / 2 : ℝ) * ∑ k : Fin d ⊕ Fin n, Sum.elim p 0 k * u k ^ 2 := by
    ext u; rw [Fintype.sum_sum_type]; simp
  refine DifferentiableAt.add ?_ (differentiableAt_shiftedNegEntropy_snd hy)
  rw [h1]
  exact differentiableAt_weighted_half_sq (Sum.elim p 0) w

private lemma hdiff_prox_boxSimplexPot {d n : ℕ} (p : Fin d → ℝ) :
    ∀ y ∈ boxSimplexDom d n, DifferentiableAt ℝ (boxSimplexPot p) y →
      ∀ v : EuclideanSpace ℝ (Fin d ⊕ Fin n), ∀ w ∈ boxSimplexDom d n,
        IsMinOn (Optimization.bregmanProxObj (boxSimplexPot p) (innerSL ℝ v) 1 y)
          (boxSimplexDom d n) w →
          DifferentiableAt ℝ (boxSimplexPot p) w := by
  intro y _ _ v w hw hmin
  obtain ⟨cz, cy, hlin⟩ := linear_decomp_sum_euclidean (innerSL ℝ v - fderiv ℝ (boxSimplexPot p) y)
  have hobj (u : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
      Optimization.bregmanProxObj (boxSimplexPot p) (innerSL ℝ v) 1 y u =
        ((1 / 2 : ℝ) * (∑ j, p j * boxRegPrimal u j ^ 2) + ∑ j, cz j * boxRegPrimal u j) +
        (GameTheory.shiftedNegEntropy (boxRegDual u) + ∑ i, cy i * boxRegDual u i) +
        (fderiv ℝ (boxSimplexPot p) y y - boxSimplexPot p y) := by
    rw [Optimization.bregmanProxObj_def, one_mul, bregmanDivergence_def, innerSL_apply_apply,
      boxSimplexPot_apply]
    have hL := hlin u
    simp only [sub_apply, innerSL_apply_apply, ← boxRegPrimal_apply, ← boxRegDual_apply] at hL
    have hmap : fderiv ℝ (boxSimplexPot p) y (u - y) =
        fderiv ℝ (boxSimplexPot p) y u - fderiv ℝ (boxSimplexPot p) y y := map_sub _ _ _
    linarith
  have hy_min : IsMinOn (fun y' ↦ GameTheory.shiftedNegEntropy y' + ∑ i, cy i * y' i)
      { y' : Fin n → ℝ | IsProbDist y' } (boxRegDual w) := isMinOn_iff.mpr fun y' hy' ↦ by
    have hu : boxRegPair (boxRegPrimal w) y' ∈ boxSimplexDom d n := by
      rw [mem_boxSimplexDom_iff, boxRegPrimal_boxRegPair, boxRegDual_boxRegPair]
      exact ⟨(mem_boxSimplexDom_iff.mp hw).1, hy'⟩
    have h1 : Optimization.bregmanProxObj (boxSimplexPot p) (innerSL ℝ v) 1 y w ≤
        Optimization.bregmanProxObj (boxSimplexPot p) (innerSL ℝ v) 1 y
          (boxRegPair (boxRegPrimal w) y') := hmin hu
    rw [hobj w, hobj (boxRegPair (boxRegPrimal w) y'), boxRegPrimal_boxRegPair,
      boxRegDual_boxRegPair] at h1
    linarith
  exact differentiableAt_boxSimplexPot p fun i ↦ by
    rw [← boxRegDual_apply]
    exact (pos_of_isMinOn_shiftedNegEntropy_add_linear cy
      (mem_boxSimplexDom_iff.mp hw).2 hy_min i).ne'

/-- **Section 4.3 Box–Simplex Convergence (`remConstStep`)**: under `boxRegProb25 σ`, expected
GMVI supremum gap on `[-1, 1]^d × Δ^n` is `≤ 2 * (2 + log n) / A_k`. -/
theorem boxSimplex_rem_convergence_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ ℱp : Filtration ℕ mΩ} {d n : ℕ} [NeZero d] [NeZero n]
    (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) (hσ : ∀ j : Fin d, 0 < boxRegColInfty A j)
    {z₀ : Fin d → ℝ} (hz₀ : ∀ j, |z₀ j| ≤ 1)
    {J J' : ℕ → Ω → Fin d}
    (hs : IsRemSampling μ ℱ ℱp (boxRegProb25 (boxRegColInfty A))
      (boxRegProb25 (boxRegColInfty A)) J J')
    {k : ℕ} (hk : 1 ≤ k) :
    let σ := boxRegColInfty A
    let p := boxRegProb25 σ
    let Lval := lpQuasiNormVec ((2 : ℝ) / 5) σ
    let a := remConstStep Lval
    let x₀ := boxRegPair z₀ (unifProb n)
    ∫ ω, supGmviGap (boxSimplexDom d n) (boxRegOp A b) 0
        (remAvgX (boxSimplexDom d n) (boxRegDecomp A b) 0 (boxSimplexPot p) x₀ p a J J' k ω)
        ∂μ ≤ 2 * (2 + Real.log (n : ℝ)) / remA a k := by
  intro σ p Lval a x₀
  obtain ⟨_, hp_pos, _⟩ := isProbDist_boxRegProb25 hσ
  have hp_sum : ∑ j, p j = 1 := (isProbDist_boxRegProb25 hσ).1.sum_eq_one
  have hLval : 0 < Lval := by
    dsimp only [Lval]; rw [lpQuasiNormVec_apply]
    exact Real.rpow_pos_of_pos (Finset.sum_pos (fun j _ ↦ Real.rpow_pos_of_pos
      (abs_pos.mpr (hσ j).ne') _) Finset.univ_nonempty) _
  have hx₀ : x₀ ∈ boxSimplexDom d n := by
    rw [mem_boxSimplexDom_iff, boxRegPrimal_boxRegPair, boxRegDual_boxRegPair]
    exact ⟨hz₀, isProbDist_unifProb n⟩
  have hdiff_x₀ : DifferentiableAt ℝ (boxSimplexPot p) x₀ :=
    differentiableAt_boxSimplexPot p fun i ↦ by
      simp [x₀, boxRegPair_def, unifProb_apply, Nat.cast_ne_zero.mpr (NeZero.ne n)]
  have hD_le : sSup ((fun y ↦ bregmanDivergence (boxSimplexPot p) y x₀) '' boxSimplexDom d n) ≤
      2 + Real.log (n : ℝ) :=
    csSup_le (Set.Nonempty.image _ ⟨x₀, hx₀⟩) (by
      rintro _ ⟨_, hy, rfl⟩
      exact (bregmanDivergence_boxSimplexPot_le (fun j ↦ (hp_pos j).le) hp_sum hz₀ hy).2.2.2)
  have hstep := fun j ↦ remConstStep_satisfies_conditions hLval le_rfl (hp_pos j).le
  exact (integral_supGmviGap_remAvgX_le hs (isFiniteSumDecomp_boxRegDecomp A b _)
    (isMonotoneOperatorOn_boxRegOp A b _) (isDualNormPair_boxSimplexNorm hp_pos)
    (isCompact_boxSimplexDom d n) (continuous_boxRegOp A b).continuousOn
    (convexOn_const 0 (convex_boxSimplexDom d n)) lowerSemicontinuousOn_const
    (isStronglyConvexWrt_boxSimplexPot fun j ↦ (hp_pos j).le) (continuousOn_boxSimplexPot p) hx₀
    hdiff_x₀ (hdiff_prox_boxSimplexPot p) hp_pos hp_pos
    (isLpqBound_and_Lpq_le_boxSimplex_r25 A b hσ).1 (remConstStep_zero Lval)
    (remConstStep_nonneg hLval) hk (fun i hi ↦ remConstStep_pos hLval (Finset.mem_Icc.mp hi).1)
    (fun j i hi _ ↦ by simpa only [mul_zero, zero_add, div_one] using (hstep j).1 i hi)
    (fun i hi ↦ (hstep ⟨0, NeZero.pos d⟩).2.2 i (Finset.mem_Icc.mp hi).1)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD_le (by norm_num))
      (remA_pos_of_Icc' (remConstStep_nonneg hLval) hk
        (fun i hi ↦ remConstStep_pos hLval (Finset.mem_Icc.mp hi).1)).le)

/-- **Canonical Section 4.3 Box–Simplex Convergence** on `remCanonMeasure`. -/
theorem boxSimplex_remCanon_convergence_le {d n : ℕ} [NeZero d] [NeZero n]
    (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) (hσ : ∀ j : Fin d, 0 < boxRegColInfty A j)
    {z₀ : Fin d → ℝ} (hz₀ : ∀ j, |z₀ j| ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    let σ := boxRegColInfty A
    let p := boxRegProb25 σ
    let Lval := lpQuasiNormVec ((2 : ℝ) / 5) σ
    ∫ ω, supGmviGap (boxSimplexDom d n) (boxRegOp A b) 0
        (remAvgX (boxSimplexDom d n) (boxRegDecomp A b) 0 (boxSimplexPot p)
          (boxRegPair z₀ (unifProb n)) p (remConstStep Lval)
          (fun r ω ↦ ω (2 * r)) (fun r ω ↦ ω (2 * r + 1)) k ω) ∂(remCanonMeasure p p) ≤
      2 * (2 + Real.log (n : ℝ)) / remA (remConstStep Lval) k := by
  intro σ p Lval
  have hp_dist := (isProbDist_boxRegProb25 hσ).1
  exact boxSimplex_rem_convergence_le A b hσ hz₀
    (isRemSampling_canon hp_dist.nonneg hp_dist.sum_eq_one hp_dist.nonneg hp_dist.sum_eq_one) hk

end BoxSimplexConvergence

end Papers.arxiv_2411_00979
