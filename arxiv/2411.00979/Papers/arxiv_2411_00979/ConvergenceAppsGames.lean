module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, "A Block Coordinate
   and Variance-Reduced Method for Generalized Variational Inequalities of Minty Type",
   arXiv:2411.00979v2, https://arxiv.org/abs/2411.00979. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00979.MainTheoremSetup
public import Papers.arxiv_2411_00979.PolicyAndGames
public import Papers.arxiv_2411_00979.StepSizeSchedules

import Mathlib.Analysis.Calculus.FDeriv.Add
import Papers.arxiv_2411_00979.ConvergenceAppsDomain
import Papers.arxiv_2411_00979.ConvergenceAppsHelpers
import Papers.arxiv_2411_00979.MainTheoremCaseTwo

/-!
# Section 4.2 Matrix Games Convergence (`arXiv:2411.00979`)

End-to-end convergence bounds for Section 4.2 simplex–simplex matrix games
(`mg_decompND_rem_convergence_le`, `mg_decompND_remCanon_convergence_le`,
`mg_decompN_rem_convergence_le`, `mg_decompN_remCanon_convergence_le`), handling boundary
differentiability of the product entropic potential via interior positivity of proximal steps.

## Source correspondence

Read against `main.tex` (`sec:apps`, lines 719–812,
`arXiv:2411.00979v2`).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2411_00979

/-! ### 1. Section 4.2 — Simplex–Simplex Matrix Games -/

section MatrixGameConvergence

private lemma isCompact_mgDom (d n : ℕ) : IsCompact (mgDom d n) := by
  have himg : mgDom d n = (fun q : (Fin d → ℝ) × (Fin n → ℝ) ↦
      (WithLp.toLp 2 (Sum.elim q.1 q.2) : EuclideanSpace ℝ (Fin d ⊕ Fin n))) ''
      ({ z : Fin d → ℝ | IsProbDist z } ×ˢ { y : Fin n → ℝ | IsProbDist y }) := by
    ext x; constructor
    · intro hx; rw [mg_mem_mgDom_iff] at hx
      refine ⟨(mgPrimal x, mgDual x), hx, ?_⟩
      simpa only [mgPair_def] using mgPair_mgPrimal_mgDual x
    · rintro ⟨⟨z, y⟩, ⟨hz, hy⟩, rfl⟩
      dsimp only
      have hpair : (WithLp.toLp 2 (Sum.elim z y) : EuclideanSpace ℝ (Fin d ⊕ Fin n)) =
          mgPair z y := (congrFun (congrFun mgPair_def z) y).symm
      rw [mg_mem_mgDom_iff, hpair, mgPrimal_mgPair, mgDual_mgPair]
      exact ⟨hz, hy⟩
  rw [himg]
  exact (GameTheory.isCompact_isProbDist.prod GameTheory.isCompact_isProbDist).image
    (continuous_sumPair d n)

private lemma continuous_mgOp {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) : Continuous (mgOp A) := by
  rw [mgOp_def, mgPair_def]
  refine (continuous_sumPair d n).comp (Continuous.prodMk ?_ ?_)
  · refine continuous_pi fun j ↦ ?_
    simp only [Matrix.transpose_apply, mgDual_apply]
    refine continuous_sum_univ
      (fun i (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) ↦ A i j * x (.inr i)) fun i ↦ ?_
    exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin d ⊕ Fin n ↦ ℝ) (.inr i))
  · refine continuous_pi fun i ↦ ?_
    simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, mgPrimal_apply]
    refine Continuous.neg (continuous_sum_univ
      (fun j (x : EuclideanSpace ℝ (Fin d ⊕ Fin n)) ↦ A i j * x (.inl j)) fun j ↦ ?_)
    exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin d ⊕ Fin n ↦ ℝ) (.inl j))

private lemma continuousOn_mgEntropy (d n : ℕ) :
    ContinuousOn (mgEntropy (d := d) (n := n)) (mgDom d n) := by
  have hc : Continuous (mgEntropy (d := d) (n := n)) := by
    rw [mgEntropy_def]
    refine (GameTheory.continuous_shiftedNegEntropy.comp (continuous_pi fun j ↦ ?_)).add
      (GameTheory.continuous_shiftedNegEntropy.comp (continuous_pi fun i ↦ ?_))
    · simpa only [mgPrimal_apply] using
        PiLp.continuous_apply 2 (fun _ : Fin d ⊕ Fin n ↦ ℝ) (.inl j)
    · simpa only [mgDual_apply] using
        PiLp.continuous_apply 2 (fun _ : Fin d ⊕ Fin n ↦ ℝ) (.inr i)
  exact hc.continuousOn

private lemma differentiableAt_mgEntropy {d n : ℕ} {w : EuclideanSpace ℝ (Fin d ⊕ Fin n)}
    (hz : ∀ j : Fin d, w (.inl j) ≠ 0) (hy : ∀ i : Fin n, w (.inr i) ≠ 0) :
    DifferentiableAt ℝ mgEntropy w := by
  rw [mgEntropy_def, mgPrimal_def, mgDual_def]
  exact (differentiableAt_shiftedNegEntropy_fst hz).add
    (differentiableAt_shiftedNegEntropy_snd hy)

private lemma hdiff_prox_mgEntropy (d n : ℕ) :
    ∀ y ∈ mgDom d n, DifferentiableAt ℝ mgEntropy y →
      ∀ v : EuclideanSpace ℝ (Fin d ⊕ Fin n), ∀ w ∈ mgDom d n,
        IsMinOn (Optimization.bregmanProxObj mgEntropy (innerSL ℝ v) 1 y) (mgDom d n) w →
          DifferentiableAt ℝ mgEntropy w := by
  intro y _ _ v w hw hmin
  obtain ⟨cz, cy, hlin⟩ := linear_decomp_sum_euclidean (innerSL ℝ v - fderiv ℝ mgEntropy y)
  have hobj (u : EuclideanSpace ℝ (Fin d ⊕ Fin n)) :
      Optimization.bregmanProxObj mgEntropy (innerSL ℝ v) 1 y u =
        (GameTheory.shiftedNegEntropy (mgPrimal u) + ∑ j, cz j * mgPrimal u j) +
        (GameTheory.shiftedNegEntropy (mgDual u) + ∑ i, cy i * mgDual u i) +
        (fderiv ℝ mgEntropy y y - mgEntropy y) := by
    rw [Optimization.bregmanProxObj_def, one_mul, bregmanDivergence_def, innerSL_apply_apply,
      mgEntropy_apply]
    have hL := hlin u
    simp only [sub_apply, innerSL_apply_apply, ← mgPrimal_apply, ← mgDual_apply] at hL
    have hmap : fderiv ℝ mgEntropy y (u - y) = fderiv ℝ mgEntropy y u - fderiv ℝ mgEntropy y y :=
      map_sub _ _ _
    linarith
  have hz_min : IsMinOn (fun z ↦ GameTheory.shiftedNegEntropy z + ∑ j, cz j * z j)
      { z : Fin d → ℝ | IsProbDist z } (mgPrimal w) := isMinOn_iff.mpr fun z hz ↦ by
    have hu : mgPair z (mgDual w) ∈ mgDom d n := by
      rw [mg_mem_mgDom_iff, mgPrimal_mgPair, mgDual_mgPair]
      exact ⟨hz, (mg_mem_mgDom_iff.mp hw).2⟩
    have h1 : Optimization.bregmanProxObj mgEntropy (innerSL ℝ v) 1 y w ≤
        Optimization.bregmanProxObj mgEntropy (innerSL ℝ v) 1 y (mgPair z (mgDual w)) := hmin hu
    rw [hobj w, hobj (mgPair z (mgDual w)), mgPrimal_mgPair, mgDual_mgPair] at h1
    linarith
  have hy_min : IsMinOn (fun y' ↦ GameTheory.shiftedNegEntropy y' + ∑ i, cy i * y' i)
      { y' : Fin n → ℝ | IsProbDist y' } (mgDual w) := isMinOn_iff.mpr fun y' hy' ↦ by
    have hu : mgPair (mgPrimal w) y' ∈ mgDom d n := by
      rw [mg_mem_mgDom_iff, mgPrimal_mgPair, mgDual_mgPair]
      exact ⟨(mg_mem_mgDom_iff.mp hw).1, hy'⟩
    have h1 : Optimization.bregmanProxObj mgEntropy (innerSL ℝ v) 1 y w ≤
        Optimization.bregmanProxObj mgEntropy (innerSL ℝ v) 1 y (mgPair (mgPrimal w) y') := hmin hu
    rw [hobj w, hobj (mgPair (mgPrimal w) y'), mgPrimal_mgPair, mgDual_mgPair] at h1
    linarith
  exact differentiableAt_mgEntropy
    (fun j ↦ by
      rw [← mgPrimal_apply]
      exact (pos_of_isMinOn_shiftedNegEntropy_add_linear cz
        (mg_mem_mgDom_iff.mp hw).1 hz_min j).ne')
    (fun i ↦ by
      rw [← mgDual_apply]
      exact (pos_of_isMinOn_shiftedNegEntropy_add_linear cy
        (mg_mem_mgDom_iff.mp hw).2 hy_min i).ne')

private lemma differentiableAt_mgUniform (d n : ℕ) [NeZero d] [NeZero n] :
    DifferentiableAt ℝ mgEntropy (mgUniform d n) := by
  have hd_ne : (d : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne d))
  have hn_ne : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n))
  refine differentiableAt_mgEntropy (fun j ↦ ?_) (fun i ↦ ?_)
  · simpa only [mgUniform_def, mgPair_def, Sum.elim_inl] using hd_ne
  · simpa only [mgUniform_def, mgPair_def, Sum.elim_inr] using hn_ne

private lemma sSup_mgEntropy_uniform_le (d n : ℕ) [NeZero d] [NeZero n] :
    sSup ((fun y ↦ bregmanDivergence mgEntropy y (mgUniform d n)) '' mgDom d n) ≤
      Real.log (d : ℝ) + Real.log (n : ℝ) :=
  csSup_le (Set.Nonempty.image _ ⟨mgUniform d n, mg_mem_mgDom_mgUniform d n⟩) (by
    rintro _ ⟨_, hy, rfl⟩
    exact (mg_bregmanDivergence_mgEntropy_uniform hy).2)

private lemma mg_rem_core {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ ℱp : Filtration ℕ mΩ} {d n m : ℕ} [NeZero d] [NeZero n] [NeZero m]
    (A : Matrix (Fin n) (Fin d) ℝ) (Fcomp : Fin m → EuclideanSpace ℝ (Fin d ⊕ Fin n) →
      EuclideanSpace ℝ (Fin d ⊕ Fin n))
    (p : Fin m → ℝ) (Lval : ℝ) (hLval : 0 < Lval)
    (hsum : IsFiniteSumDecomp (mgDom d n) (mgOp A) Fcomp)
    (hp_pos : ∀ j, 0 < p j) (hlpq : IsLpqBound (mgDom d n) mgPrimalNorm mgDualNorm Fcomp p p Lval)
    {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p p J J')
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, supGmviGap (mgDom d n) (mgOp A) 0 (remAvgX (mgDom d n) Fcomp 0 mgEntropy
        (mgUniform d n) p (remConstStep Lval) J J' k ω) ∂μ ≤
      2 * (Real.log (d : ℝ) + Real.log (n : ℝ)) / remA (remConstStep Lval) k ∧
    ∫ ω, (sSup ((fun y ↦ dotProduct y (A *ᵥ mgPrimal (remAvgX (mgDom d n) Fcomp 0 mgEntropy
          (mgUniform d n) p (remConstStep Lval) J J' k ω))) '' { y | IsProbDist y }) -
        sInf ((fun z ↦ dotProduct (mgDual (remAvgX (mgDom d n) Fcomp 0 mgEntropy
          (mgUniform d n) p (remConstStep Lval) J J' k ω)) (A *ᵥ z)) '' { z | IsProbDist z }))
        ∂μ ≤ 2 * (Real.log (d : ℝ) + Real.log (n : ℝ)) / remA (remConstStep Lval) k := by
  let x₀ := mgUniform d n
  let a := remConstStep Lval
  let xBar := remAvgX (mgDom d n) Fcomp 0 mgEntropy x₀ p a J J' k
  change ∫ ω, supGmviGap (mgDom d n) (mgOp A) 0 (xBar ω) ∂μ ≤
      2 * (Real.log (d : ℝ) + Real.log (n : ℝ)) / remA a k ∧
    ∫ ω, (sSup ((fun y ↦ dotProduct y (A *ᵥ mgPrimal (xBar ω))) '' { y | IsProbDist y }) -
        sInf ((fun z ↦ dotProduct (mgDual (xBar ω)) (A *ᵥ z)) '' { z | IsProbDist z })) ∂μ ≤
      2 * (Real.log (d : ℝ) + Real.log (n : ℝ)) / remA a k
  have hstep := fun j ↦ remConstStep_satisfies_conditions hLval le_rfl (hp_pos j).le
  have hbound := (integral_supGmviGap_remAvgX_le hs hsum (mg_isMonotoneOperatorOn_mgOp A)
    isDualNormPair_mgNorm (isCompact_mgDom d n) (continuous_mgOp A).continuousOn
    (convexOn_const 0 (mg_convex_mgDom d n)) lowerSemicontinuousOn_const
    (mg_isStronglyConvexWrt_mgEntropy d n) (continuousOn_mgEntropy d n)
    (mg_mem_mgDom_mgUniform d n) (differentiableAt_mgUniform d n) (hdiff_prox_mgEntropy d n)
    hp_pos hp_pos hlpq (remConstStep_zero Lval) (remConstStep_nonneg hLval) hk
    (fun i hi ↦ remConstStep_pos hLval (Finset.mem_Icc.mp hi).1)
    (fun j i hi _ ↦ by simpa only [mul_zero, zero_add, div_one] using (hstep j).1 i hi)
    (fun i hi ↦ (hstep ⟨0, NeZero.pos m⟩).2.2 i (Finset.mem_Icc.mp hi).1)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sSup_mgEntropy_uniform_le d n)
      (by norm_num)) (remA_pos_of_Icc' (remConstStep_nonneg hLval) hk
      (fun i hi ↦ remConstStep_pos hLval (Finset.mem_Icc.mp hi).1)).le)
  have heq : (fun ω ↦ sSup ((fun y ↦ dotProduct y (A *ᵥ mgPrimal (xBar ω))) ''
        { y | IsProbDist y }) -
      sInf ((fun z ↦ dotProduct (mgDual (xBar ω)) (A *ᵥ z)) '' { z | IsProbDist z })) =
      fun ω ↦ supGmviGap (mgDom d n) (mgOp A) 0 (xBar ω) := by
    ext ω; rw [supGmviGap_apply]; exact (mg_sSup_gmviGap_eq A (xBar ω)).symm
  exact ⟨hbound, by rwa [heq]⟩

/-- **Section 4.2 Matrix Games (`mgDecompND`, constant step size `remConstStep`)**: under the
`(75 / 2)` step-size condition, expected duality gap is `≤ 2 * (log d + log n) / A_k`. -/
theorem mg_decompND_rem_convergence_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ ℱp : Filtration ℕ mΩ} {d n : ℕ} [NeZero d] [NeZero n]
    (A : Matrix (Fin n) (Fin d) ℝ) (hpos : ∀ k, 0 < mgRowColNormVec A k)
    {J J' : ℕ → Ω → Fin (n + d)}
    (hs : IsRemSampling μ ℱ ℱp (mgProbND A) (mgProbND A) J J') {k : ℕ} (hk : 1 ≤ k) :
    let Lval := lpQuasiNormVec (2 / 3) (mgRowColNormVec A)
    let a := remConstStep Lval
    let xBar := remAvgX (mgDom d n) (mgDecompND A) 0 mgEntropy (mgUniform d n) (mgProbND A) a J J' k
    ∫ ω, supGmviGap (mgDom d n) (mgOp A) 0 (xBar ω) ∂μ ≤
      2 * (Real.log (d : ℝ) + Real.log (n : ℝ)) / remA a k ∧
    ∫ ω, (sSup ((fun y ↦ dotProduct y (A *ᵥ mgPrimal (xBar ω))) '' { y | IsProbDist y }) -
        sInf ((fun z ↦ dotProduct (mgDual (xBar ω)) (A *ᵥ z)) '' { z | IsProbDist z })) ∂μ ≤
      2 * (Real.log (d : ℝ) + Real.log (n : ℝ)) / remA a k := by
  intro Lval a xBar
  have hne_nd : NeZero (n + d) := ⟨by have := NeZero.pos n; omega⟩
  have hLval : 0 < Lval := by
    dsimp only [Lval]; rw [lpQuasiNormVec_apply]
    exact Real.rpow_pos_of_pos (Finset.sum_pos (fun j _ ↦ Real.rpow_pos_of_pos
      (abs_pos.mpr (hpos j).ne') _) Finset.univ_nonempty) _
  exact mg_rem_core A (mgDecompND A) (mgProbND A) Lval hLval
    (isFiniteSumDecomp_mgDecompND A) (mg_isProbDist_mgProbND hpos).2
    (mg_isLpqBound_and_Lpq_le_mgDecompND hpos).1 hs hk

/-- **Canonical Section 4.2 Matrix Games (`mgDecompND`)** on `remCanonMeasure`. -/
theorem mg_decompND_remCanon_convergence_le {d n : ℕ} [NeZero d] [NeZero n]
    (A : Matrix (Fin n) (Fin d) ℝ) (hpos : ∀ k, 0 < mgRowColNormVec A k) {k : ℕ} (hk : 1 ≤ k) :
    let Lval := lpQuasiNormVec (2 / 3) (mgRowColNormVec A)
    let p := mgProbND A
    let xBar := remAvgX (mgDom d n) (mgDecompND A) 0 mgEntropy (mgUniform d n) p
      (remConstStep Lval) (fun r ω ↦ ω (2 * r)) (fun r ω ↦ ω (2 * r + 1)) k
    ∫ ω, (sSup ((fun y ↦ dotProduct y (A *ᵥ mgPrimal (xBar ω))) '' { y | IsProbDist y }) -
        sInf ((fun z ↦ dotProduct (mgDual (xBar ω)) (A *ᵥ z)) '' { z | IsProbDist z }))
        ∂(remCanonMeasure p p) ≤
      2 * (Real.log (d : ℝ) + Real.log (n : ℝ)) / remA (remConstStep Lval) k := by
  intro Lval p xBar
  have hne_nd : NeZero (n + d) := ⟨by have := NeZero.pos n; omega⟩
  have hp_dist := (mg_isProbDist_mgProbND hpos).1
  exact (mg_decompND_rem_convergence_le A hpos
    (isRemSampling_canon hp_dist.nonneg hp_dist.sum_eq_one hp_dist.nonneg hp_dist.sum_eq_one) hk).2

/-- **Section 4.2 Matrix Games (`mgDecompN`, constant step size `remConstStep`)**: row-only
decomposition with `Lpq ≤ ‖ρ‖_{1/2}`, yielding `2 * (log d + log n) / A_k`. -/
theorem mg_decompN_rem_convergence_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ ℱp : Filtration ℕ mΩ} {d n : ℕ} [NeZero d] [NeZero n]
    (A : Matrix (Fin n) (Fin d) ℝ) (hpos : ∀ j, 0 < mgRowNormVec A j)
    {J J' : ℕ → Ω → Fin n}
    (hs : IsRemSampling μ ℱ ℱp (impProbP (mgRowNormVec A)) (impProbP (mgRowNormVec A)) J J')
    {k : ℕ} (hk : 1 ≤ k) :
    let Lval := lhalfNormVec (mgRowNormVec A)
    let a := remConstStep Lval
    let xBar := remAvgX (mgDom d n) (mgDecompN A) 0 mgEntropy (mgUniform d n)
      (impProbP (mgRowNormVec A)) a J J' k
    ∫ ω, supGmviGap (mgDom d n) (mgOp A) 0 (xBar ω) ∂μ ≤
      2 * (Real.log (d : ℝ) + Real.log (n : ℝ)) / remA a k ∧
    ∫ ω, (sSup ((fun y ↦ dotProduct y (A *ᵥ mgPrimal (xBar ω))) '' { y | IsProbDist y }) -
        sInf ((fun z ↦ dotProduct (mgDual (xBar ω)) (A *ᵥ z)) '' { z | IsProbDist z })) ∂μ ≤
      2 * (Real.log (d : ℝ) + Real.log (n : ℝ)) / remA a k := by
  intro Lval a xBar
  have hLval : 0 < Lval := by
    dsimp only [Lval]; rw [lhalfNormVec_of_nonneg fun j ↦ (hpos j).le]
    exact sq_pos_of_pos (sum_sqrt_pos_of_exists_pos ⟨⟨0, NeZero.pos n⟩, hpos _⟩)
  exact mg_rem_core A (mgDecompN A) (impProbP (mgRowNormVec A)) Lval hLval
    (isFiniteSumDecomp_mgDecompN A) (impProbP_pos hpos)
    (mg_isLpqBound_and_Lpq_le_mgDecompN hpos).1 hs hk

/-- **Canonical Section 4.2 Matrix Games (`mgDecompN`)** on `remCanonMeasure`. -/
theorem mg_decompN_remCanon_convergence_le {d n : ℕ} [NeZero d] [NeZero n]
    (A : Matrix (Fin n) (Fin d) ℝ) (hpos : ∀ j, 0 < mgRowNormVec A j) {k : ℕ} (hk : 1 ≤ k) :
    let Lval := lhalfNormVec (mgRowNormVec A)
    let p := impProbP (mgRowNormVec A)
    let xBar := remAvgX (mgDom d n) (mgDecompN A) 0 mgEntropy (mgUniform d n) p
      (remConstStep Lval) (fun r ω ↦ ω (2 * r)) (fun r ω ↦ ω (2 * r + 1)) k
    ∫ ω, (sSup ((fun y ↦ dotProduct y (A *ᵥ mgPrimal (xBar ω))) '' { y | IsProbDist y }) -
        sInf ((fun z ↦ dotProduct (mgDual (xBar ω)) (A *ᵥ z)) '' { z | IsProbDist z }))
        ∂(remCanonMeasure p p) ≤
      2 * (Real.log (d : ℝ) + Real.log (n : ℝ)) / remA (remConstStep Lval) k := by
  intro Lval p xBar
  have hp_dist := isProbDist_impProbP ⟨⟨0, NeZero.pos n⟩, hpos _⟩
  exact (mg_decompN_rem_convergence_le A hpos
    (isRemSampling_canon hp_dist.nonneg hp_dist.sum_eq_one hp_dist.nonneg hp_dist.sum_eq_one) hk).2

end MatrixGameConvergence

end Papers.arxiv_2411_00979
