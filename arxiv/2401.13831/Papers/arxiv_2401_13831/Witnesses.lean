module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Lampariello, Simone Sagratella,
   Valerio Giuseppe Sasso, Vladimir Shikhman, "Scalarization via utility functions in
   multi-objective optimization", arXiv:2401.13831, https://arxiv.org/abs/2401.13831. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Optimization.TrustRegion.ClusterSet
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2401_13831.Algorithm
public import Papers.arxiv_2401_13831.AlgorithmSlater
public import Papers.arxiv_2401_13831.CES
public import Papers.arxiv_2401_13831.CESCharacterization
public import Papers.arxiv_2401_13831.CobbDouglas
public import Papers.arxiv_2401_13831.CobbDouglasSol
public import Papers.arxiv_2401_13831.Defs
public import Papers.arxiv_2401_13831.Framework
public import Papers.arxiv_2401_13831.Leontief

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Intended-Domain Non-Vacuity Witnesses

Concrete intended-domain inhabitation checks verifying joint satisfiability of the main theorem
hypotheses on nontrivial continuous multi-objective portfolio and projected-gradient models, under
standard Lean axioms. Compiling counterexamples for the formalization notes live in
`Papers/arxiv_2401_13831/Counterexamples.lean`.

## Main declarations

- `Papers.arxiv_2401_13831.portfolio_scalarization_witness` (Section 5 Markowitz–ESG simplex on
  `EuclideanSpace ℝ (Fin 2)` jointly instantiating `uCD`, `uMIN`, `uCES`, Slater interiority, and
  Pareto efficiency).
- `Papers.arxiv_2401_13831.algorithm_one_convergence_witness` (full Algorithm 1 backtracking
  sequence and cluster-point optimality on `EuclideanSpace ℝ (Fin 2)`).
- `Papers.arxiv_2401_13831.algorithm_two_reduced_witness` (Algorithm 2 active-equality partition
  `0 < |\overline{J}| < m` and reduced-problem Slater condition).

## Source correspondence

- `main3.tex` (`arXiv:2401.13831`, Sections 3–5): Section 5
  Markowitz–ESG portfolio simplex model, Theorem 4.4, Algorithm 2,
  Theorem 4.5, and Proposition 4.6.

## Formalization notes

See `Papers/arxiv_2401_13831/Counterexamples.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_13831

open Filter Set Topology
open scoped Gradient InnerProductSpace NNReal

section NonVacuity

private lemma convex_simplex_fin2 :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1} := by
  rintro x ⟨hx0, hx1, hxsum⟩ y ⟨hy0, hy1, hysum⟩ c₁ c₂ hc₁ hc₂ hcomb
  refine ⟨add_nonneg (mul_nonneg hc₁ hx0) (mul_nonneg hc₂ hy0),
    add_nonneg (mul_nonneg hc₁ hx1) (mul_nonneg hc₂ hy1), ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination c₁ * hxsum + c₂ * hysum + hcomb

private lemma isClosed_simplex_fin2 :
    IsClosed {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1} := by
  have heq : {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1} =
      {x | 0 ≤ x 0} ∩ {x | 0 ≤ x 1} ∩ {x | x 0 + x 1 = 1} := by
    ext x; simp [and_assoc]
  rw [heq]
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  exact ((isClosed_le continuous_const h0).inter (isClosed_le continuous_const h1)).inter
    (isClosed_eq (h0.add h1) continuous_const)

private lemma simplex_subset_closedBall :
    {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1} ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  intro x ⟨hx0, hx1, hsum⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg x),
    EuclideanSpace.norm_sq_eq]
  refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
  rw [Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith

/-- Non-vacuity witness modeled on the Section 5 Markowitz–ESG portfolio simplex on
`EuclideanSpace ℝ (Fin 2)` with quadratic risk, linear expected return, and linear ESG score:
jointly instantiates `uCD`, `uMIN`, and `uCES` (`κ = 1, ρ = -1/2`) scalarization, Slater
interiority, and Pareto efficiency. -/
theorem portfolio_scalarization_witness :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1}
    let f : EuclideanSpace ℝ (Fin 2) → Fin 3 → ℝ :=
      fun x ↦ ![x 0 ^ 2 + x 1 ^ 2, -(2 * x 0 + x 1), -(x 0 + 3 * x 1)]
    let a : Fin 3 → ℝ := ![1, -1, -1]
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    IsClosed K ∧ Convex ℝ K ∧ Bornology.IsBounded (disagFeasibleSet K f a) ∧
      (∀ j, ConvexOn ℝ K (fun x ↦ f x j)) ∧ IsSlaterPoint K f a x0 ∧
      SatisfiesDisagSlater K f a ∧
      (∃ xCD, IsScalarOpt K (scalarObj (uCD ![1 / 3, 1 / 3, 1 / 3]) a f) xCD ∧
        IsSlaterPoint K f a xCD ∧ Multiobjective.IsEfficient K f xCD) ∧
      (∃ xMIN, IsScalarOpt K (scalarObj (uMIN ![1, 1, 1]) a f) xMIN ∧
        IsSlaterPoint K f a xMIN ∧ Multiobjective.IsWeaklyEfficient K f xMIN) ∧
      (∃ xCES, IsScalarOpt K (scalarObj (uCES ![1, 1, 1] 1 (-(1 / 2))) a f) xCES ∧
        IsSlaterPoint K f a xCES ∧ Multiobjective.IsEfficient K f xCES) := by
  intro K f a x0
  have hK_closed : IsClosed K := isClosed_simplex_fin2
  have hK_conv : Convex ℝ K := convex_simplex_fin2
  have hbdd : Bornology.IsBounded (disagFeasibleSet K f a) :=
    Metric.isBounded_closedBall.subset (disagFeasibleSet_subset.trans simplex_subset_closedBall)
  have hf_cont : ∀ j, ContinuousOn (fun x ↦ f x j) K := fun j ↦ by
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
    fin_cases j
    · exact ((h0.pow 2).add (h1.pow 2)).continuousOn
    · exact (((continuous_const.mul h0).add h1).neg).continuousOn
    · exact ((h0.add (continuous_const.mul h1)).neg).continuousOn
  have hf_conv : ∀ j, ConvexOn ℝ K (fun x ↦ f x j) := fun j ↦ by
    refine ⟨hK_conv, fun x _ y _ c₁ c₂ hc₁ hc₂ hcomb ↦ ?_⟩
    fin_cases j
    · simp only [f, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      obtain rfl : c₁ = 1 - c₂ := by linarith
      nlinarith [mul_nonneg (mul_nonneg hc₂ hc₁) (sq_nonneg (x 0 - y 0)),
        mul_nonneg (mul_nonneg hc₂ hc₁) (sq_nonneg (x 1 - y 1))]
    · simp only [f, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
    · simp only [f, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
  have hx0_sl : IsSlaterPoint K f a x0 := by
    refine isSlaterPoint_iff.mpr ⟨?_, fun j ↦ ?_⟩
    · simp only [K, x0, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · fin_cases j <;> simp [f, a, x0] <;> norm_num
  have hsl : SatisfiesDisagSlater K f a :=
    satisfiesDisagSlater_iff.mpr ⟨x0, isSlaterPoint_iff.mp hx0_sl⟩
  have hne : (disagFeasibleSet K f a).Nonempty := ⟨x0, hx0_sl.mem_disagFeasibleSet⟩
  have hαCD : ∀ j : Fin 3, 0 < (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) j := fun j ↦ by
    fin_cases j <;> norm_num
  have hα1 : ∀ j : Fin 3, 0 < (![1, 1, 1] : Fin 3 → ℝ) j := fun j ↦ by
    fin_cases j <;> norm_num
  obtain ⟨xCD, hxCD⟩ := exists_isScalarOpt_uCD hK_closed hf_cont hbdd hne fun j ↦ (hαCD j).le
  obtain ⟨xMIN, hxMIN⟩ := exists_isScalarOpt_uMIN (α := ![1, 1, 1]) hK_closed hf_cont hbdd hne
  obtain ⟨xCES, hxCES⟩ := exists_isScalarOpt_uCES (α := ![1, 1, 1]) (κ := 1) (ρ := -(1 / 2))
    hK_closed hf_cont hbdd hne (fun j ↦ (hα1 j).le) zero_lt_one (by norm_num)
  exact ⟨hK_closed, hK_conv, hbdd, hf_conv, hx0_sl, hsl,
    ⟨xCD, hxCD, isSlaterPoint_of_isScalarOpt_uCD hαCD hsl hxCD,
      isEfficient_of_isScalarOpt_uCD hαCD hsl hxCD⟩,
    ⟨xMIN, hxMIN, isSlaterPoint_of_isScalarOpt_uMIN hα1 hsl hxMIN,
      isWeaklyEfficient_of_isScalarOpt_uMIN hα1 hne hxMIN⟩,
    ⟨xCES, hxCES, isSlaterPoint_of_isScalarOpt_uCES 1 hα1 (by norm_num) hsl hxCES,
      isEfficient_of_isScalarOpt_uCES_of_neg_rho hα1 zero_lt_one (by norm_num) hsl hxCES⟩⟩

private lemma fderiv_uCD_ones_fin2 {y : Fin 2 → ℝ} (hy : y ∈ posOrthant (Fin 2)) :
    fderiv ℝ (fun z : Fin 2 → ℝ ↦ (uCD ![1, 1] z).toReal) y =
      y 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
      y 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 := by
  have h1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0 * z 1)
      (y 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
       y 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) y := by
    have ha : HasFDerivAt (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
    have hb : HasFDerivAt (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
    simpa [add_comm] using ha.fun_mul hb
  refine (h1.congr_of_eventuallyEq ?_).fderiv
  filter_upwards [isOpen_posOrthant.mem_nhds hy] with z hz
  rw [uCD_toReal_of_mem (posOrthant_subset_nonnegOrthant (Fin 2) hz), Fin.prod_univ_two]
  simp

/-- Joint non-vacuity check for all hypotheses of Algorithm 1 and Theorem 4.4
(`isScalarOpt_of_mem_clusterSet_projectedGrad`) on `EuclideanSpace ℝ (Fin 2)` with Cobb–Douglas
utility `uCD ![1, 1]`: produces a full projected-gradient backtracking sequence whose cluster set is
nonempty and consists entirely of global Pareto-optimal scalarizers. -/
theorem algorithm_one_convergence_witness :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let f : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun x ↦ ![x 0, x 1]
    let a : Fin 2 → ℝ := ![2, 2]
    let u : (Fin 2 → ℝ) → EReal := uCD ![1, 1]
    let x0 : EuclideanSpace ℝ (Fin 2) := 0
    IsClosed K ∧ Convex ℝ K ∧ Bornology.IsBounded (disagFeasibleSet K f a) ∧
      IsSlaterPoint K f a x0 ∧ IsBarrierUtility u 0 ∧
      ∃ (x d : ℕ → EuclideanSpace ℝ (Fin 2)) (j : ℕ → ℕ) (α : ℕ → ℝ),
        x 0 = x0 ∧ IsAlgOneSeq K f a u 0 1 (1 / 2) x d α ∧
        (∀ k, IsBacktrackStep K u a f (1 / 2) (1 / 2) 1 (x k) (d k) (j k)) ∧
        (Optimization.clusterSet x).Nonempty ∧
        ∀ xBar ∈ Optimization.clusterSet x,
          IsScalarOpt K (scalarObj u a f) xBar ∧ Multiobjective.IsEfficient K f xBar := by
  intro K f a u x0
  have hK_closed : IsClosed K := Metric.isClosed_closedBall
  have hK_conv : Convex ℝ K := convex_closedBall 0 1
  have hbdd : Bornology.IsBounded (disagFeasibleSet K f a) :=
    Metric.isBounded_closedBall.subset disagFeasibleSet_subset
  have hf_diff : ∀ i : Fin 2, Differentiable ℝ (fun x ↦ f x i) := fun i ↦ by
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).differentiable
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).differentiable
  have hf_cont : ∀ i : Fin 2, ContinuousOn (fun x ↦ f x i) K :=
    fun i ↦ (hf_diff i).continuous.continuousOn
  have hf_conv : ∀ i : Fin 2, ConvexOn ℝ K (fun x ↦ f x i) := fun i ↦ by
    refine ⟨hK_conv, fun x _ y _ c₁ c₂ _ _ _ ↦ ?_⟩
    fin_cases i <;> simp [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hf_lip : ∀ i : Fin 2, LocallyLipschitz (∇ (fun x ↦ f x i)) := fun i ↦ by
    have hconst : ∀ x y : EuclideanSpace ℝ (Fin 2),
        ∇ (fun z ↦ f z i) x = ∇ (fun z ↦ f z i) y := fun x y ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective <| by
        rw [toDual_gradient, toDual_gradient]
        fin_cases i
        · have hf0 : (fun z : EuclideanSpace ℝ (Fin 2) ↦ f z ⟨0, by decide⟩) =
              EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 := rfl
          rw [hf0, (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.fderiv,
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.fderiv]
        · have hf1 : (fun z : EuclideanSpace ℝ (Fin 2) ↦ f z ⟨1, by decide⟩) =
              EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 := rfl
          rw [hf1, (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt.fderiv,
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt.fderiv]
    exact (LipschitzWith.of_dist_le_mul (K := 0) fun x y ↦ by simp [hconst x y]).locallyLipschitz
  have hα_pos : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hu_bar : IsBarrierUtility u 0 := isBarrierUtility_uCD hα_pos
  have hu_mono : IsUtilityMonoOn u (nonnegOrthant (Fin 2)) :=
    isUtilityMonoOn_uCD fun i ↦ (hα_pos i).le
  have hu_pseudo : IsPseudoconcaveRealOn (posOrthant (Fin 2)) (fun y ↦ (u y).toReal) :=
    isPseudoconcaveRealOn_uCD_posOrthant fun i ↦ (hα_pos i).le
  have hu_cont : ContinuousOnDom u := continuousOnDom_uCD fun i ↦ (hα_pos i).le
  have hu_diff : DifferentiableOn ℝ (fun y ↦ (u y).toReal) (posOrthant (Fin 2)) := fun y hy ↦
    (hasFDerivAt_uCD_toReal ![1, 1] hy).differentiableAt.differentiableWithinAt
  have hu_lip : LocallyLipschitzOn (posOrthant (Fin 2)) (fderiv ℝ (fun y ↦ (u y).toReal)) := by
    intro w hw
    refine ⟨2, posOrthant (Fin 2), self_mem_nhdsWithin, fun y hy z hz ↦ ?_⟩
    rw [edist_dist, dist_eq_norm, fderiv_uCD_ones_fin2 hy, fderiv_uCD_ones_fin2 hz,
      edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal
      (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_)
    have h0 : ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) v‖ ≤ ‖v‖ := by
      simpa using norm_le_pi_norm v 0
    have h1 : ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) v‖ ≤ ‖v‖ := by
      simpa using norm_le_pi_norm v 1
    have hyz0 : |y 0 - z 0| ≤ dist y z := by
      rw [dist_eq_norm, ← Real.norm_eq_abs]; exact norm_le_pi_norm (y - z) 0
    have hyz1 : |y 1 - z 1| ≤ dist y z := by
      rw [dist_eq_norm, ← Real.norm_eq_abs]; exact norm_le_pi_norm (y - z) 1
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Real.norm_eq_abs] at h0 h1 ⊢
    calc |(y 1 * v 0 + y 0 * v 1) - (z 1 * v 0 + z 0 * v 1)|
        = |(y 1 - z 1) * v 0 + (y 0 - z 0) * v 1| := by ring_nf
      _ ≤ |(y 1 - z 1) * v 0| + |(y 0 - z 0) * v 1| := abs_add_le _ _
      _ = |y 1 - z 1| * |v 0| + |y 0 - z 0| * |v 1| := by rw [abs_mul, abs_mul]
      _ ≤ dist y z * ‖v‖ + dist y z * ‖v‖ := add_le_add
          (mul_le_mul hyz1 h0 (abs_nonneg _) dist_nonneg)
          (mul_le_mul hyz0 h1 (abs_nonneg _) dist_nonneg)
      _ = ((2 : ℝ≥0) : ℝ) * dist y z * ‖v‖ := by norm_num; ring
  have hx0_sl : IsSlaterPoint K f a x0 := by
    refine isSlaterPoint_iff.mpr ⟨Metric.mem_closedBall_self zero_le_one, fun i ↦ ?_⟩
    fin_cases i <;> simp [f, a, x0]
  have hsl : SatisfiesDisagSlater K f a :=
    satisfiesDisagSlater_iff.mpr ⟨x0, isSlaterPoint_iff.mp hx0_sl⟩
  obtain ⟨x, d, j, α, hx0_eq, hseq, hd, hbt, hα⟩ :=
    exists_projectedGrad_backtracking_seq hK_closed hK_conv hf_diff hu_bar hu_diff hx0_sl
      zero_lt_one (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo 0 1)
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo 0 1) (αBase := fun _ ↦ 1) fun _ ↦
        zero_lt_one
  refine ⟨hK_closed, hK_conv, hbdd, hx0_sl, hu_bar, x, d, j, α, hx0_eq,
    by simpa only [div_one] using hseq, hbt,
    clusterSet_nonempty_of_algOneSeq hK_closed hf_cont hbdd hu_bar hu_cont hseq,
    fun xBar hxBar ↦ ?_⟩
  have hopt := isScalarOpt_of_mem_clusterSet_projectedGrad hK_closed hK_conv hbdd hf_diff hf_conv
    hf_lip hu_bar hu_mono hu_pseudo hu_cont hu_diff hu_lip zero_lt_one
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo 0 1) zero_lt_one (fun _ ↦ le_rfl) hseq hd hbt
    hα xBar hxBar
  exact ⟨hopt, isEfficient_of_isScalarOpt_uCD hα_pos hsl hopt⟩

/-- Non-vacuity witness for Algorithm 2, Theorem 4.5 (ii), and the reduced
problem in Proposition 4.6 when `0 < |\overline{J}| < m`. -/
theorem algorithm_two_reduced_witness :
    let K : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 2}
    let f : (Fin 2 → ℝ) → Fin 2 → ℝ := id
    let a : Fin 2 → ℝ := ![0, 1]
    ¬ SatisfiesDisagSlater K f a ∧
      badDisagIndices K f a = {0} ∧
      0 < (badDisagIndices K f a).card ∧
      (badDisagIndices K f a).card < Fintype.card (Fin 2) ∧
      (∀ x ∈ disagFeasibleSet K f a, Multiobjective.IsWeaklyEfficient K f x) ∧
      SatisfiesDisagSlater (reducedFeasibleSet K f a)
        (fun x (k : {j : Fin 2 // j ∉ badDisagIndices K f a}) ↦ f x k.1)
        (fun k ↦ a k.1) := by
  intro K f a
  have hK_conv : Convex ℝ K := by
    rintro x ⟨hx0, hx1, hxs⟩ y ⟨hy0, hy1, hys⟩ c₁ c₂ hc₁ hc₂ hcomb
    refine ⟨add_nonneg (mul_nonneg hc₁ hx0) (mul_nonneg hc₂ hy0),
      add_nonneg (mul_nonneg hc₁ hx1) (mul_nonneg hc₂ hy1), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  have hf_conv : ∀ j : Fin 2, ConvexOn ℝ K (fun x ↦ f x j) := fun j ↦
    ⟨hK_conv, fun x _ y _ c₁ c₂ _ _ _ ↦ by simp [f]⟩
  have hbad : badDisagIndices K f a = {0} := by
    ext j; fin_cases j
    · simp only [Fin.zero_eta, mem_badDisagIndices_iff, Finset.mem_singleton, iff_true]
      intro x hx
      obtain ⟨⟨hx0, _, _⟩, hxle⟩ := mem_disagFeasibleSet_iff.mp hx
      have hxle0 := hxle 0
      simp only [f, id_eq, a, Matrix.cons_val_zero] at hxle0
      exact le_antisymm hxle0 hx0
    · simp only [Fin.mk_one, mem_badDisagIndices_iff, Finset.mem_singleton]
      refine iff_of_false (fun h ↦ ?_) (by decide)
      have h0 := h ![0, 0] (mem_disagFeasibleSet_iff.mpr
        ⟨⟨by norm_num, by norm_num, by norm_num⟩,
          fun k ↦ by fin_cases k <;> simp [f, a]⟩)
      norm_num [f, a] at h0
  have hns : ¬ SatisfiesDisagSlater K f a := by
    intro hsl
    obtain ⟨xBar, hxBarK, hxBar_lt⟩ := satisfiesDisagSlater_iff.mp hsl
    have h0 := hxBar_lt 0
    have hx0 := hxBarK.1
    simp only [f, id_eq, a, Matrix.cons_val_zero] at h0
    linarith
  have hcard : (badDisagIndices K f a).card = 1 := by rw [hbad]; rfl
  have hne_univ : badDisagIndices K f a ≠ Finset.univ := fun h ↦ by
    have := congr_arg Finset.card h; rw [hcard] at this; norm_num at this
  exact ⟨hns, hbad, by rw [hcard]; norm_num, by rw [hcard]; norm_num,
    fun x hx ↦ weaklyEfficient_of_card_badDisagIndices_pos (by rw [hcard]; norm_num) hx,
    satisfiesDisagSlater_reduced hK_conv hf_conv hne_univ⟩

end NonVacuity

end Papers.arxiv_2401_13831
