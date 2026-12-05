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

import PaperLib.Optimization.FirstOrder.BregmanMartingale
import Papers.arxiv_2411_00979.ConvergenceAppsDomain
import Papers.arxiv_2411_00979.MainTheoremCaseTwo

/-!
# Section 4.4 Least Absolute Deviation Convergence (`arXiv:2411.00979`)

End-to-end convergence bounds for Section 4.4 least absolute deviation (`lad_rem_convergence_le`,
`lad_remCanon_convergence_le`) on the closed non-compact domain `ℝ^d × [-1, 1]^n` with
Euclidean potential `(1 / 2) ‖x‖^2` and importance sampling `impProbQ (ladLipVec A)`, achieving
expected suboptimality `(‖z_* - z_0‖_2^2 + n) / A_k`.

## Source correspondence

Read against `main.tex` (`sec:apps`, lines 893–921,
`arXiv:2411.00979v1`).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2411_00979

/-! ### 1. Section 4.4 — Least Absolute Deviation -/

section LADConvergence

private lemma convex_ladDom (d n : ℕ) : Convex ℝ (ladDom d n) := by
  intro x hx x' hx' a b ha hb hab
  rw [mem_ladDom_iff] at hx hx' ⊢
  simp only [ladDual_apply] at hx hx' ⊢
  intro i
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  calc |a * x (.inr i) + b * x' (.inr i)|
        ≤ a * |x (.inr i)| + b * |x' (.inr i)| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
        (mul_le_mul_of_nonneg_left (hx' i) hb)
    _ = 1 := by linarith

private lemma isClosed_ladDom (d n : ℕ) : IsClosed (ladDom d n) := by
  have heq : ladDom d n = ⋂ i : Fin n,
      (fun x : EuclideanSpace ℝ (Fin d ⊕ Fin n) ↦ |x (.inr i)|) ⁻¹' Set.Iic 1 := by
    ext x; simp [mem_ladDom_iff, ladDual_apply]
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_Iic.preimage
      (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin d ⊕ Fin n ↦ ℝ) (.inr i)))

/-- **Section 4.4 Least Absolute Deviation Convergence (`IsRemSampling`)**: on the closed
non-compact domain `ℝ^d × [-1, 1]^n` with Euclidean potential `(1/2) ‖x‖^2` and importance
sampling `impProbQ (ladLipVec A)`, `E[‖A z̄_k - b‖_1 - ‖A z_* - b‖_1] ≤ (‖z_* - z_0‖_2^2 + n)
/ A_k`. -/
theorem lad_rem_convergence_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ ℱp : Filtration ℕ mΩ} {d n : ℕ}
    (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (hb : ∀ i : Fin n, ladRowNnz A i = 0 → b i = 0) (hA : ∃ i j, A i j ≠ 0)
    (z₀ zStar : Fin d → ℝ)
    {J J' : ℕ → Ω → Fin (ladSupport A).card}
    (hs : IsRemSampling μ ℱ ℱp (impProbQ (ladLipVec A)) (impProbQ (ladLipVec A)) J J')
    {k : ℕ} (hk : 1 ≤ k) :
    let q := impProbQ (ladLipVec A)
    let Lval := 4 * (∑ i : Fin n, ∑ j : Fin d, Real.sqrt |A i j|) ^ 2
    let a := remConstStep Lval
    let ψ : EuclideanSpace ℝ (Fin d ⊕ Fin n) → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
    let xBar := remAvgX (ladDom d n) (ladSummand A b) 0 ψ (ladPair z₀ 0) q a J J' k
    ∫ ω, (GameTheory.l1NormVec (A *ᵥ ladPrimal (xBar ω) - b) -
        GameTheory.l1NormVec (A *ᵥ zStar - b)) ∂μ ≤
      (‖WithLp.toLp 2 zStar - WithLp.toLp 2 z₀‖ ^ 2 + (n : ℝ)) / remA a k := by
  intro q Lval a ψ xBar
  have := hs.isProbabilityMeasure
  rcases hA with ⟨i₀, j₀, hne⟩
  have hmem0 : (i₀, j₀) ∈ ladSupport A := (mem_ladSupport_iff A (i₀, j₀)).mpr hne
  have hm_pos : 0 < (ladSupport A).card := Finset.card_pos.mpr ⟨(i₀, j₀), hmem0⟩
  have hne_m : NeZero (ladSupport A).card := ⟨Nat.ne_of_gt hm_pos⟩
  let idx₀ : Fin (ladSupport A).card := ⟨0, hm_pos⟩
  have hidx₀_pos : 0 < ladLipVec A idx₀ := by
    rw [ladLipVec_apply]
    exact abs_pos.mpr ((mem_ladSupport_iff A _).mp (ladSupportIdx_mem A idx₀))
  have hLval : 0 < Lval := mul_pos (by norm_num) (sq_pos_of_pos (lt_of_lt_of_le
    (Real.sqrt_pos.mpr (abs_pos.mpr hne))
    ((Finset.single_le_sum (f := fun j ↦ Real.sqrt |A i₀ j|) (fun _ _ ↦ Real.sqrt_nonneg _)
      (Finset.mem_univ j₀)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j, Real.sqrt |A i j|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ i₀)))))
  have hq_pos := impProbQ_pos ⟨idx₀, hidx₀_pos⟩
  let x₀ := ladPair z₀ (0 : Fin n → ℝ)
  have hx₀ : x₀ ∈ ladDom d n :=
    mem_ladDom_iff.mpr fun i ↦ by dsimp only [x₀]; rw [ladDual_ladPair]; simp
  have hpsi_sc : TauCeti.IsStronglyConvexWrt (ladDom d n)
      (norm : EuclideanSpace ℝ (Fin d ⊕ Fin n) → ℝ) 1 ψ :=
    TauCeti.isStronglyConvexWrt_norm_iff.mpr
      (Optimization.strongConvexOn_half_norm_sq (convex_ladDom d n))
  have hpsi_cont : ContinuousOn ψ (ladDom d n) := (by fun_prop : Continuous ψ).continuousOn
  have hex : ∀ zPt A', 0 ≤ A' → ∃ u ∈ ladDom d n,
      IsMinOn (remProxObj 0 ψ x₀ zPt A') (ladDom d n) u :=
    fun zPt A' hA' ↦ exists_isMinOn_remProxObj_of_closed ⟨x₀, hx₀⟩ (isClosed_ladDom d n)
      TauCeti.isDualNormPair_norm hpsi_sc hpsi_cont (convexOn_const 0 (convex_ladDom d n))
      lowerSemicontinuousOn_const hA'
  have hex_ghost : ∀ y ∈ ladDom d n, DifferentiableAt ℝ ψ y →
      ∀ v : EuclideanSpace ℝ (Fin d ⊕ Fin n), ∃ u ∈ ladDom d n,
        IsMinOn (Optimization.bregmanProxObj ψ (innerSL ℝ v) 1 y) (ladDom d n) u :=
    fun y _ _ v ↦ exists_remGhost_minOn_of_closed ⟨x₀, hx₀⟩ (isClosed_ladDom d n)
      TauCeti.isDualNormPair_norm hpsi_sc hpsi_cont y v
  let xMaxFun : EuclideanSpace ℝ (Fin d ⊕ Fin n) → EuclideanSpace ℝ (Fin d ⊕ Fin n) :=
    fun u ↦ ladPair zStar (ladSignDual A b (ladPrimal u))
  let xMax : Ω → EuclideanSpace ℝ (Fin d ⊕ Fin n) := fun ω ↦ xMaxFun (xBar ω)
  have hxBar_mem (ω : Ω) : xBar ω ∈ ladDom d n :=
    remAvgX_mem_domG (convex_ladDom d n) (ladSummand A b) hx₀ q
      (remConstStep_nonneg hLval) hk (fun i hi ↦ remConstStep_pos hLval (Finset.mem_Icc.mp hi).1)
      hex J J' ω
  have hbridge (ω : Ω) := lad_l1_gap_le_gmviGap_and_dist_sq A b (hxBar_mem ω) zStar z₀
  have hx_int : Integrable xMax μ := integrable_comp_remAvgX hs _ _ _ _ _ _ _ xMaxFun
  have hx_D : Integrable (fun ω ↦ bregmanDivergence ψ (xMax ω) x₀) μ :=
    integrable_comp_remAvgX hs _ _ _ _ _ _ _ fun u ↦ bregmanDivergence ψ (xMaxFun u) x₀
  have hx_pSq : Integrable (fun ω ↦
      ‖xMax ω - remX (ladDom d n) (ladSummand A b) 0 ψ x₀ q a J J' k ω‖ ^ 2) μ :=
    integrable_comp_remX_prefix hs _ _ _ _ _ _ k fun seq u ↦
      ‖xMaxFun u - seq ⟨k, Nat.lt_succ_self k⟩‖ ^ 2
  have hgap_int : Integrable (fun ω ↦ gmviGap (ladOp A b) 0 (xBar ω) (xMax ω)) μ :=
    integrable_comp_remAvgX hs _ _ _ _ _ _ _ fun u ↦ gmviGap (ladOp A b) 0 u (xMaxFun u)
  have hl1_int : Integrable (fun ω ↦
      GameTheory.l1NormVec (A *ᵥ ladPrimal (xBar ω) - b) - GameTheory.l1NormVec (A *ᵥ zStar - b))
      μ := integrable_comp_remAvgX hs _ _ _ _ _ _ _ fun u ↦
    GameTheory.l1NormVec (A *ᵥ ladPrimal u - b) - GameTheory.l1NormVec (A *ᵥ zStar - b)
  have hstep := fun j ↦ remConstStep_satisfies_conditions hLval le_rfl (hq_pos j).le
  have hrem := integral_gmviGap_remAvgX_random_le hs
    (isFiniteSumDecomp_ladSummand A b hb) (isMonotoneOperatorOn_ladOp A b)
    TauCeti.isDualNormPair_norm (convexOn_const 0 (convex_ladDom d n)) hpsi_sc hx₀
    (hasFDerivAt_half_norm_sq x₀).differentiableAt
    (fun y _ _ _ w _ _ ↦ (hasFDerivAt_half_norm_sq w).differentiableAt) hex hex_ghost hq_pos hq_pos
    (isLpqBound_and_Lpq_le_ladSummand_impProbQ A b ⟨i₀, j₀, hne⟩).1 (remConstStep_zero Lval)
    (remConstStep_nonneg hLval) hk (fun i hi ↦ remConstStep_pos hLval (Finset.mem_Icc.mp hi).1)
    (fun j i hi _ ↦ by simpa only [mul_zero, zero_add, div_one] using (hstep j).1 i hi)
    (fun i hi ↦ (hstep idx₀).2.2 i (Finset.mem_Icc.mp hi).1) xMax
    (fun ω ↦ (hbridge ω).1) hx_int hx_D hx_pSq hgap_int
  have hD_const : (fun ω ↦ bregmanDivergence ψ (xMax ω) x₀) =
      fun _ ↦ (1 / 2 : ℝ) * (‖WithLp.toLp 2 zStar - WithLp.toLp 2 z₀‖ ^ 2 + (n : ℝ)) :=
    funext fun ω ↦ (hbridge ω).2.2.2
  rw [hD_const, integral_const, probReal_univ, one_smul] at hrem
  have hnum : 2 * ((1 / 2 : ℝ) * (‖WithLp.toLp 2 zStar - WithLp.toLp 2 z₀‖ ^ 2 + (n : ℝ))) =
      ‖WithLp.toLp 2 zStar - WithLp.toLp 2 z₀‖ ^ 2 + (n : ℝ) := by ring
  rw [hnum] at hrem
  exact (integral_mono hl1_int hgap_int fun ω ↦ (hbridge ω).2.1).trans hrem

/-- **Canonical Section 4.4 Least Absolute Deviation Convergence** on `remCanonMeasure`. -/
theorem lad_remCanon_convergence_le {d n : ℕ}
    (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (hb : ∀ i : Fin n, ladRowNnz A i = 0 → b i = 0) (hA : ∃ i j, A i j ≠ 0)
    (z₀ zStar : Fin d → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    let q := impProbQ (ladLipVec A)
    let Lval := 4 * (∑ i : Fin n, ∑ j : Fin d, Real.sqrt |A i j|) ^ 2
    let a := remConstStep Lval
    let ψ : EuclideanSpace ℝ (Fin d ⊕ Fin n) → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
    let xBar := remAvgX (ladDom d n) (ladSummand A b) 0 ψ (ladPair z₀ 0) q a
      (fun r ω ↦ ω (2 * r)) (fun r ω ↦ ω (2 * r + 1)) k
    ∫ ω, (GameTheory.l1NormVec (A *ᵥ ladPrimal (xBar ω) - b) -
        GameTheory.l1NormVec (A *ᵥ zStar - b)) ∂(remCanonMeasure q q) ≤
      (‖WithLp.toLp 2 zStar - WithLp.toLp 2 z₀‖ ^ 2 + (n : ℝ)) / remA a k := by
  intro q Lval a ψ xBar
  obtain ⟨i₀, j₀, hne⟩ := hA
  have hm_pos : 0 < (ladSupport A).card :=
    Finset.card_pos.mpr ⟨(i₀, j₀), (mem_ladSupport_iff A (i₀, j₀)).mpr hne⟩
  let idx₀ : Fin (ladSupport A).card := ⟨0, hm_pos⟩
  have hq_dist := isProbDist_impProbQ (Lvec := ladLipVec A)
    ⟨idx₀, by rw [ladLipVec_apply]; exact abs_pos.mpr ((mem_ladSupport_iff A _).mp
      (ladSupportIdx_mem A idx₀))⟩
  exact lad_rem_convergence_le A b hb ⟨i₀, j₀, hne⟩ z₀ zStar
    (isRemSampling_canon hq_dist.nonneg hq_dist.sum_eq_one hq_dist.nonneg hq_dist.sum_eq_one) hk

end LADConvergence

end Papers.arxiv_2411_00979
