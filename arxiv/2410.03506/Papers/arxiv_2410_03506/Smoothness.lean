module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa S. Abbas, Zahra Mobini, Hien Quoc
   Ngo, Michail Matthaiou, "Unicast-Multicast Cell-Free Massive MIMO: Gradient-Based Resource
   Allocation", arXiv:2410.03506 (v1), https://arxiv.org/abs/2410.03506v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2410_03506.ProblemFormulation
public import Papers.arxiv_2410_03506.Gradients

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gradient Lipschitz Smoothness and Descent Inequality on the Feasible Set

Uniform boundedness and Lipschitz continuity of all components of `gradApgObjective` on
`feasibleSetC L K_max`, proving the gradient Lipschitz theorem (`Globecom.tex`, line 728) and
quadratic descent lemma for `apgObjEuclidean` under standard Lean axioms (`arXiv:2410.03506v1`).
-/

public section

namespace Papers.arxiv_2410_03506

open scoped BigOperators InnerProductSpace NNReal

variable {N U M : Type*} {K : M → Type*}

/-! ### Bounded Lipschitz Combinators and Vector Assembly -/

section BoundedLipHelpers

section
variable {α : Type*} [PseudoMetricSpace α]

private def IsBoundedLipOn (s : Set α) (f : α → ℝ) : Prop :=
  (∃ B : ℝ≥0, ∀ x ∈ s, |f x| ≤ B) ∧ ∃ K : ℝ≥0, LipschitzOnWith K f s

private lemma IsBoundedLipOn.to_spec {s : Set α} {f : α → ℝ} (hf : IsBoundedLipOn s f) :
    (∃ B : ℝ, ∀ x ∈ s, |f x| ≤ B) ∧ ∃ K : ℝ≥0, LipschitzOnWith K f s :=
  ⟨⟨hf.1.choose, hf.1.choose_spec⟩, hf.2⟩

private lemma isBoundedLipOn_const (s : Set α) (c : ℝ) : IsBoundedLipOn s (fun _ ↦ c) :=
  ⟨⟨‖c‖₊, fun _ _ ↦ by simp⟩, ⟨0, lipschitzOnWith_iff_dist_le_mul.mpr fun _ _ _ _ ↦ by simp⟩⟩

private lemma isBoundedLipOn_of_spec {s : Set α} {f : α → ℝ}
    (h : (∃ B : ℝ, ∀ x ∈ s, |f x| ≤ B) ∧ ∃ K : ℝ≥0, LipschitzOnWith K f s) :
    IsBoundedLipOn s f :=
  ⟨⟨Real.toNNReal h.1.choose, fun x hx ↦ (h.1.choose_spec x hx).trans (Real.le_coe_toNNReal _)⟩,
    h.2⟩

private lemma IsBoundedLipOn.add {s : Set α} {f g : α → ℝ} (hf : IsBoundedLipOn s f)
    (hg : IsBoundedLipOn s g) : IsBoundedLipOn s (fun x ↦ f x + g x) :=
  ⟨⟨hf.1.choose + hg.1.choose, fun x hx ↦
    (abs_add_le _ _).trans (add_le_add (hf.1.choose_spec x hx) (hg.1.choose_spec x hx))⟩,
    ⟨hf.2.choose + hg.2.choose, hf.2.choose_spec.add hg.2.choose_spec⟩⟩

private lemma IsBoundedLipOn.mul {s : Set α} {f g : α → ℝ}
    (hf : IsBoundedLipOn s f) (hg : IsBoundedLipOn s g) :
    IsBoundedLipOn s (fun x ↦ f x * g x) := by
  rcases hf with ⟨⟨Bf, hbf⟩, ⟨Kf, hkf⟩⟩; rcases hg with ⟨⟨Bg, hbg⟩, ⟨Kg, hkg⟩⟩
  refine ⟨⟨Bf * Bg, fun x hx ↦ by
    rw [abs_mul]; exact mul_le_mul (hbf x hx) (hbg x hx) (abs_nonneg _) Bf.coe_nonneg⟩,
    ⟨Bf * Kg + Kf * Bg, lipschitzOnWith_iff_dist_le_mul.mpr fun v hv w hw ↦ ?_⟩⟩
  have hfv := (Real.dist_eq (f v) (f w)) ▸ lipschitzOnWith_iff_dist_le_mul.mp hkf v hv w hw
  have hgw := (Real.dist_eq (g v) (g w)) ▸ lipschitzOnWith_iff_dist_le_mul.mp hkg v hv w hw
  rw [Real.dist_eq, show f v * g v - f w * g w = f v * (g v - g w) + (f v - f w) * g w by ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]; push_cast
  exact (add_le_add (mul_le_mul (hbf v hv) hgw (abs_nonneg _) Bf.coe_nonneg) (mul_le_mul hfv
    (hbg w hw) (abs_nonneg _) (mul_nonneg Kf.coe_nonneg dist_nonneg))).trans_eq (by ring)

private lemma IsBoundedLipOn.const_mul {s : Set α} {f : α → ℝ}
    (c : ℝ) (hf : IsBoundedLipOn s f) : IsBoundedLipOn s (fun x ↦ c * f x) :=
  (isBoundedLipOn_const s c).mul hf

private lemma IsBoundedLipOn.mul_const {s : Set α} {f : α → ℝ}
    (hf : IsBoundedLipOn s f) (c : ℝ) : IsBoundedLipOn s (fun x ↦ f x * c) :=
  hf.mul (isBoundedLipOn_const s c)

private lemma IsBoundedLipOn.sub {s : Set α} {f g : α → ℝ} (hf : IsBoundedLipOn s f)
    (hg : IsBoundedLipOn s g) : IsBoundedLipOn s (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hf.add (hg.const_mul (-1))

private lemma IsBoundedLipOn.sq {s : Set α} {f : α → ℝ} (hf : IsBoundedLipOn s f) :
    IsBoundedLipOn s (fun x ↦ f x ^ 2) := by simpa only [pow_two] using hf.mul hf

private lemma isBoundedLipOn_sum {ι : Type*} [Fintype ι] {s : Set α} {f : ι → α → ℝ}
    (hf : ∀ i : ι, IsBoundedLipOn s (f i)) : IsBoundedLipOn s (fun x ↦ ∑ i : ι, f i x) := by
  refine ⟨⟨∑ i : ι, (hf i).1.choose, fun x hx ↦ (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ (hf i).1.choose_spec x hx).trans_eq (by push_cast; rfl))⟩,
    ⟨∑ i : ι, (hf i).2.choose, lipschitzOnWith_iff_dist_le_mul.mpr fun v hv w hw ↦ ?_⟩⟩
  rw [Real.dist_eq, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ by
    simpa only [Real.dist_eq] using lipschitzOnWith_iff_dist_le_mul.mp
      (hf i).2.choose_spec v hv w hw).trans_eq (by push_cast; rw [Finset.sum_mul]))

private lemma IsBoundedLipOn.max_zero {s : Set α} {f : α → ℝ} (hf : IsBoundedLipOn s f) :
    IsBoundedLipOn s (fun x ↦ max 0 (f x)) :=
  ⟨⟨hf.1.choose, fun x hx ↦ by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le hf.1.choose.coe_nonneg (le_trans (le_abs_self _) (hf.1.choose_spec x hx))⟩,
    ⟨1 * hf.2.choose, (LipschitzWith.id.const_max 0).lipschitzOnWith.comp hf.2.choose_spec
      (Set.mapsTo_univ _ _)⟩⟩

private lemma IsBoundedLipOn.comp_Ici_one {s : Set α} {f : α → ℝ} {g : ℝ → ℝ} (B : ℝ≥0)
    (hgB : ∀ x ∈ s, |g (f x)| ≤ B)
    (hgD : ∀ x : ℝ, 1 ≤ x → DifferentiableAt ℝ g x ∧ |deriv g x| ≤ 1)
    (h1 : ∀ x ∈ s, 1 ≤ f x) (hf : IsBoundedLipOn s f) : IsBoundedLipOn s (fun x ↦ g (f x)) :=
  ⟨⟨B, hgB⟩, ⟨1 * hf.2.choose, (Convex.lipschitzOnWith_of_nnNorm_deriv_le
    (fun x hx ↦ (hgD x hx).1) (fun x hx ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]; exact (hgD x hx).2)
    (convex_Ici 1)).comp hf.2.choose_spec fun _ hx ↦ h1 _ hx⟩⟩

private lemma IsBoundedLipOn.div_of_one_le {s : Set α} {f g : α → ℝ} (hg1 : ∀ x ∈ s, 1 ≤ g x)
    (hf : IsBoundedLipOn s f) (hg : IsBoundedLipOn s g) :
    IsBoundedLipOn s (fun x ↦ f x / g x) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.comp_Ici_one 1 (fun x hx ↦ by
    simpa only [NNReal.coe_one, abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le (hg1 x hx)))]
      using inv_le_one_of_one_le₀ (hg1 x hx)) (fun x hx ↦
    ⟨differentiableAt_inv (zero_lt_one.trans_le hx).ne', by
      rw [deriv_inv, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg x))]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hx)⟩) hg1)

private lemma IsBoundedLipOn.log_of_one_le {s : Set α} {f : α → ℝ} (h1 : ∀ x ∈ s, 1 ≤ f x)
    (hf : IsBoundedLipOn s f) : IsBoundedLipOn s (fun x ↦ Real.log (f x)) :=
  hf.comp_Ici_one hf.1.choose (fun x hx ↦ by
    rw [abs_of_nonneg (Real.log_nonneg (h1 x hx))]
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le (h1 x hx)),
      le_abs_self (f x), hf.1.choose_spec x hx]) (fun x hx ↦
    ⟨Real.differentiableAt_log (zero_lt_one.trans_le hx).ne', by
      rw [Real.deriv_log, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hx))]
      exact inv_le_one_of_one_le₀ hx⟩) h1

private lemma isBoundedLipOn_ite {s : Set α} (p : Prop) [Decidable p] {f g : α → ℝ}
    (hf : IsBoundedLipOn s f) (hg : IsBoundedLipOn s g) :
    IsBoundedLipOn s (fun x ↦ if p then f x else g x) := by by_cases hp : p <;> simp [hp, hf, hg]

private lemma se_log_spec {s : Set α} {u v : α → ℝ} (c : ℝ) (hu0 : ∀ x ∈ s, 0 ≤ u x)
    (hv1 : ∀ x ∈ s, 1 ≤ v x)
    (hu : (∃ B : ℝ, ∀ x ∈ s, |u x| ≤ B) ∧ ∃ K : ℝ≥0, LipschitzOnWith K u s)
    (hv : (∃ B : ℝ, ∀ x ∈ s, |v x| ≤ B) ∧ ∃ K : ℝ≥0, LipschitzOnWith K v s) :
    (∃ B : ℝ, ∀ x ∈ s, |c * (Real.log (1 + u x / v x) / Real.log 2)| ≤ B) ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fun x ↦ c * (Real.log (1 + u x / v x) / Real.log 2)) s := by
  simpa only [div_eq_mul_inv] using ((((isBoundedLipOn_const s 1).add ((isBoundedLipOn_of_spec
    hu).div_of_one_le hv1 (isBoundedLipOn_of_spec hv))).log_of_one_le fun x hx ↦
      le_add_of_le_of_nonneg le_rfl (div_nonneg (hu0 x hx)
        (zero_lt_one.trans_le (hv1 x hx)).le)).mul_const (Real.log 2)⁻¹).const_mul c |>.to_spec

private lemma se_partial_on {s : Set α} {u v du dv : α → ℝ} (c : ℝ)
    (hu0 : ∀ x ∈ s, 0 ≤ u x) (hv1 : ∀ x ∈ s, 1 ≤ v x)
    (hu : (∃ B : ℝ, ∀ x ∈ s, |u x| ≤ B) ∧ ∃ K : ℝ≥0, LipschitzOnWith K u s)
    (hv : (∃ B : ℝ, ∀ x ∈ s, |v x| ≤ B) ∧ ∃ K : ℝ≥0, LipschitzOnWith K v s)
    (hdu : IsBoundedLipOn s du) (hdv : IsBoundedLipOn s dv) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun x ↦ c * ((du x + dv x) / (u x + v x) - dv x / v x)) s :=
  (((hdu.add hdv).div_of_one_le (fun x hx ↦ le_add_of_nonneg_of_le (hu0 x hx) (hv1 x hx))
    ((isBoundedLipOn_of_spec hu).add (isBoundedLipOn_of_spec hv))).sub
    (hdv.div_of_one_le hv1 (isBoundedLipOn_of_spec hv))).const_mul c |>.2

private lemma isBoundedLipOn_hingeCube {s : Set α} (μ₃ : ℝ) {θ z : α → ℝ}
    (hθ : IsBoundedLipOn s θ) (hz : IsBoundedLipOn s z) :
    IsBoundedLipOn s (fun x ↦ 4 * μ₃ * max 0 (θ x ^ 2 - z x ^ 2) * θ x) :=
  (((hθ.sq.sub hz.sq).max_zero).const_mul (4 * μ₃)).mul hθ

private lemma isBoundedLipOn_combinedPenaltyZ {ι : Type*} [Fintype ι] {s : Set α}
    (μ₂ μ₃ : ℝ) {θ z : α → ℝ} {zs : ι → α → ℝ}
    (hθ : IsBoundedLipOn s θ) (hz : IsBoundedLipOn s z) (hzs : ∀ i, IsBoundedLipOn s (zs i)) :
    IsBoundedLipOn s (fun x ↦ μ₂ * (2 * z x - 4 * z x ^ 3) -
      4 * μ₃ * max 0 (θ x ^ 2 - z x ^ 2) * z x -
      4 * μ₃ * max 0 (1 - ∑ i : ι, zs i x ^ 2) * z x) := by
  have hz3 : IsBoundedLipOn s (fun x ↦ z x ^ 3) := by
    rw [show (fun x ↦ z x ^ 3) = fun x ↦ z x ^ 2 * z x from by ext x; ring]; exact hz.sq.mul hz
  exact ((((hz.const_mul 2).sub (hz3.const_mul 4)).const_mul μ₂).sub
    (((hθ.sq.sub hz.sq).max_zero.const_mul (4 * μ₃)).mul hz)).sub
    ((((isBoundedLipOn_const s 1).sub
      (isBoundedLipOn_sum fun i ↦ (hzs i).sq)).max_zero.const_mul (4 * μ₃)).mul hz)

end

private lemma isBoundedLipOn_feasibleSetC [Fintype N] [Fintype U] [Fintype M]
    {L K_max : ℝ} (hL : 0 < L) {f : APGPoint N U M → ℝ}
    (hf : ∃ K : ℝ≥0, LipschitzOnWith K f (feasibleSetC (N := N) (U := U) (M := M) L K_max)) :
    IsBoundedLipOn (feasibleSetC (N := N) (U := U) (M := M) L K_max) f := by
  rcases hf with ⟨K, hK⟩
  rcases (feasibleSetC (N := N) (U := U) (M := M) L K_max).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · exact ⟨⟨0, fun x hx ↦ by simp [h] at hx⟩, ⟨K, hK⟩⟩
  · obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall x₀).mp
      (isBounded_feasibleSetC (N := N) (U := U) (M := M) L K_max hL)
    refine ⟨⟨Real.toNNReal (|f x₀| + (K : ℝ) * max R 0), fun x hx ↦ le_trans ?_
      (Real.le_coe_toNNReal _)⟩, ⟨K, hK⟩⟩
    have hfx := (Real.dist_eq (f x) (f x₀)) ▸ lipschitzOnWith_iff_dist_le_mul.mp hK x hx x₀ hx₀
    linarith [abs_sub_abs_le_abs_sub (f x) (f x₀), mul_le_mul_of_nonneg_left
      ((Metric.mem_closedBall.mp (hR hx)).trans (le_max_left R 0)) K.coe_nonneg]

private lemma isBoundedLipOn_qosTerm [Fintype N] [Fintype U] [Fintype M]
    {L K_max : ℝ} (hL : 0 < L) (q : ℝ) {se dse : APGPoint N U M → ℝ}
    (hse : (∃ B : ℝ, ∀ x ∈ feasibleSetC (N := N) (U := U) (M := M) L K_max, |se x| ≤ B) ∧
      ∃ K : ℝ≥0, LipschitzOnWith K se (feasibleSetC (N := N) (U := U) (M := M) L K_max))
    (hdse : ∃ K : ℝ≥0, LipschitzOnWith K dse (feasibleSetC (N := N) (U := U) (M := M) L K_max)) :
    IsBoundedLipOn (feasibleSetC (N := N) (U := U) (M := M) L K_max)
      (fun x ↦ 2 * max 0 (q - se x) * dse x) :=
  (((isBoundedLipOn_const _ q).sub (isBoundedLipOn_of_spec hse)).max_zero.const_mul 2).mul
    (isBoundedLipOn_feasibleSetC hL hdse)

private lemma exists_norm_bound_and_lipschitzOn_apgPoint [Fintype N] [Fintype U] [Fintype M]
    {s : Set (APGPoint N U M)} {f : APGPoint N U M → APGPoint N U M}
    (hc : ∀ i : APGIndex N U M, IsBoundedLipOn s (fun x ↦ f x i)) :
    (∃ B : ℝ, ∀ x ∈ s, ‖f x‖ ≤ B) ∧ ∃ J : ℝ≥0, LipschitzOnWith J f s := by
  let B : APGIndex N U M → ℝ≥0 := fun i ↦ (hc i).1.choose
  let K : APGIndex N U M → ℝ≥0 := fun i ↦ (hc i).2.choose
  refine ⟨⟨Real.sqrt (∑ i, (B i : ℝ) ^ 2), fun x hx ↦ le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)⟩,
    ⟨Real.toNNReal (Real.sqrt (∑ i, (K i : ℝ) ^ 2)), LipschitzOnWith.of_dist_le' fun v hv w hw ↦
      le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)⟩⟩
  · rw [PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (B i : ℝ))]
    exact (Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs]).trans_le
      (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) ((hc i).1.choose_spec x hx) 2)
  · rw [dist_eq_norm, dist_eq_norm, PiLp.norm_sq_eq_of_L2, mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (K i : ℝ)), Finset.sum_mul]
    exact (Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.sub_apply, Real.norm_eq_abs]).trans_le
      (Finset.sum_le_sum fun i _ ↦ (pow_le_pow_left₀ (abs_nonneg _) (by
        simpa only [dist_eq_norm, Real.norm_eq_abs] using
          lipschitzOnWith_iff_dist_le_mul.mp (hc i).2.choose_spec v hv w hw) 2).trans_eq
        (mul_pow _ _ _))

end BoundedLipHelpers

/-! ### Coordinate Maps on `APGPoint` and Feasible Set Bounds -/

section Coordinates

private lemma lipschitzWith_apgCoord [Fintype N] [Fintype U] [Fintype M] (i : APGIndex N U M) :
    LipschitzWith 1 (fun x : APGPoint N U M ↦ x i) :=
  LipschitzWith.mk_one fun v w ↦ by
    simpa only [dist_eq_norm, Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (v - w) i

/-- `x ↦ thetaPart x n u` is `1`-Lipschitz on `APGPoint N U M`. -/
theorem lipschitzWith_thetaPart [Fintype N] [Fintype U] [Fintype M] (n : N) (u : U) :
    LipschitzWith 1 (fun x : APGPoint N U M ↦ thetaPart x n u) := by
  simpa only [thetaPart_def] using lipschitzWith_apgCoord (Sum.inl (n, u))

/-- `x ↦ thetaMcPart x n m` is `1`-Lipschitz on `APGPoint N U M`. -/
theorem lipschitzWith_thetaMcPart [Fintype N] [Fintype U] [Fintype M] (n : N) (m : M) :
    LipschitzWith 1 (fun x : APGPoint N U M ↦ thetaMcPart x n m) := by
  simpa only [thetaMcPart_def] using lipschitzWith_apgCoord (Sum.inr (Sum.inl (n, m)))

/-- `x ↦ zPart x n u` is `1`-Lipschitz on `APGPoint N U M`. -/
theorem lipschitzWith_zPart [Fintype N] [Fintype U] [Fintype M] (n : N) (u : U) :
    LipschitzWith 1 (fun x : APGPoint N U M ↦ zPart x n u) := by
  simpa only [zPart_def] using lipschitzWith_apgCoord (Sum.inr (Sum.inr (Sum.inl (n, u))))

/-- `x ↦ zMcPart x n m` is `1`-Lipschitz on `APGPoint N U M`. -/
theorem lipschitzWith_zMcPart [Fintype N] [Fintype U] [Fintype M] (n : N) (m : M) :
    LipschitzWith 1 (fun x : APGPoint N U M ↦ zMcPart x n m) := by
  simpa only [zMcPart_def] using lipschitzWith_apgCoord (Sum.inr (Sum.inr (Sum.inr (n, m))))

/-- Every unicast power coordinate of a feasible point lies in `[0, 1 / √L]` when `0 < L`. -/
theorem thetaPart_mem_Icc_of_mem_feasibleSetC [Fintype U] [Fintype M] {L K_max : ℝ}
    (hL : 0 < L) {x : APGPoint N U M} (hx : x ∈ feasibleSetC L K_max) (n : N) (u : U) :
    thetaPart x n u ∈ Set.Icc 0 (1 / Real.sqrt L) :=
  ⟨((mem_feasibleSetC_iff L K_max x).mp hx).theta_nonneg n u,
    ((mem_feasibleSetC_iff L K_max x).mp hx).theta_le_inv_sqrt_L hL n u⟩

/-- Every multicast power coordinate of a feasible point lies in `[0, 1 / √L]` when `0 < L`. -/
theorem thetaMcPart_mem_Icc_of_mem_feasibleSetC [Fintype U] [Fintype M] {L K_max : ℝ}
    (hL : 0 < L) {x : APGPoint N U M} (hx : x ∈ feasibleSetC L K_max) (n : N) (m : M) :
    thetaMcPart x n m ∈ Set.Icc 0 (1 / Real.sqrt L) :=
  ⟨((mem_feasibleSetC_iff L K_max x).mp hx).theta_mc_nonneg n m,
    ((mem_feasibleSetC_iff L K_max x).mp hx).theta_mc_le_inv_sqrt_L hL n m⟩

/-- Every unicast association coordinate of a feasible point lies in `[0, 1]`. -/
theorem zPart_mem_Icc_of_mem_feasibleSetC [Fintype U] [Fintype M] {L K_max : ℝ}
    {x : APGPoint N U M} (hx : x ∈ feasibleSetC L K_max) (n : N) (u : U) :
    zPart x n u ∈ Set.Icc 0 1 := ((mem_feasibleSetC_iff L K_max x).mp hx).z_bounds n u

/-- Every multicast association coordinate of a feasible point lies in `[0, 1]`. -/
theorem zMcPart_mem_Icc_of_mem_feasibleSetC [Fintype U] [Fintype M] {L K_max : ℝ}
    {x : APGPoint N U M} (hx : x ∈ feasibleSetC L K_max) (n : N) (m : M) :
    zMcPart x n m ∈ Set.Icc 0 1 := ((mem_feasibleSetC_iff L K_max x).mp hx).z_mc_bounds n m

private lemma isBoundedLipOn_Icc {α : Type*} [PseudoMetricSpace α] {s : Set α} {f : α → ℝ}
    {K : ℝ≥0} {M : ℝ} (hf : LipschitzWith K f) (hb : ∀ x ∈ s, f x ∈ Set.Icc 0 M) :
    IsBoundedLipOn s f :=
  ⟨⟨Real.toNNReal M, fun x hx ↦ by
    rw [abs_of_nonneg (hb x hx).1]; exact (hb x hx).2.trans (Real.le_coe_toNNReal M)⟩,
    ⟨K, hf.lipschitzOnWith⟩⟩

private lemma isBoundedLipOn_thetaPart [Fintype N] [Fintype U] [Fintype M]
    (L K_max : ℝ) (hL : 0 < L) (n : N) (u : U) :
    IsBoundedLipOn (feasibleSetC (N := N) (U := U) (M := M) L K_max) (fun x ↦ thetaPart x n u) :=
  isBoundedLipOn_Icc (lipschitzWith_thetaPart n u) fun _ hx ↦
    thetaPart_mem_Icc_of_mem_feasibleSetC hL hx n u

private lemma isBoundedLipOn_thetaMcPart [Fintype N] [Fintype U] [Fintype M] (L K_max : ℝ)
    (hL : 0 < L) (n : N) (m : M) : IsBoundedLipOn
    (feasibleSetC (N := N) (U := U) (M := M) L K_max) (fun x ↦ thetaMcPart x n m) :=
  isBoundedLipOn_Icc (lipschitzWith_thetaMcPart n m) fun _ hx ↦
    thetaMcPart_mem_Icc_of_mem_feasibleSetC hL hx n m

private lemma isBoundedLipOn_zPart [Fintype N] [Fintype U] [Fintype M] (L K_max : ℝ) (n : N)
    (u : U) :
    IsBoundedLipOn (feasibleSetC (N := N) (U := U) (M := M) L K_max) (fun x ↦ zPart x n u) :=
  isBoundedLipOn_Icc (lipschitzWith_zPart n u) fun _ hx ↦ zPart_mem_Icc_of_mem_feasibleSetC hx n u

private lemma isBoundedLipOn_zMcPart [Fintype N] [Fintype U] [Fintype M] (L K_max : ℝ) (n : N)
    (m : M) :
    IsBoundedLipOn (feasibleSetC (N := N) (U := U) (M := M) L K_max) (fun x ↦ zMcPart x n m) :=
  isBoundedLipOn_Icc (lipschitzWith_zMcPart n m) fun _ hx ↦
    zMcPart_mem_Icc_of_mem_feasibleSetC hx n m

end Coordinates

/-! ### Signal, Interference, and Spectral Efficiency Smoothness on `feasibleSetC` -/

section SignalAndSE

/-- `unicastSignalNum · i` is bounded and `LipschitzOnWith` on `feasibleSetC L K_max`
(`0 < L`). -/
theorem unicastSignalNum_lipschitzOn [Fintype N] [Fintype U] [Fintype M]
    (p_dl L K_max : ℝ) (γ : N → U → ℝ) (i : U) (hL : 0 < L) :
    (∃ B : ℝ, ∀ x ∈ feasibleSetC (N := N) (U := U) (M := M) L K_max,
        |unicastSignalNum p_dl L γ (thetaPart x) i| ≤ B) ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fun x ↦ unicastSignalNum p_dl L γ (thetaPart x) i)
        (feasibleSetC (N := N) (U := U) (M := M) L K_max) := by
  simp_rw [unicastSignalNum_def]
  exact ((isBoundedLipOn_sum fun n : N ↦ (isBoundedLipOn_thetaPart L K_max hL n i).mul_const
    (Real.sqrt (γ n i))).const_mul (Real.sqrt p_dl * L)).sq.to_spec

/-- `unicastInterfDenom · i` is bounded and `LipschitzOnWith` on `feasibleSetC` (`0 < L`). -/
theorem unicastInterfDenom_lipschitzOn [Fintype N] [Fintype U] [Fintype M]
    (p_dl L K_max : ℝ) (β : N → U → ℝ) (i : U) (hL : 0 < L) :
    (∃ B : ℝ, ∀ x ∈ feasibleSetC (N := N) (U := U) (M := M) L K_max,
        |unicastInterfDenom p_dl L β (thetaPart x) (thetaMcPart x) i| ≤ B) ∧
      ∃ K : ℝ≥0, LipschitzOnWith K
        (fun x ↦ unicastInterfDenom p_dl L β (thetaPart x) (thetaMcPart x) i)
        (feasibleSetC (N := N) (U := U) (M := M) L K_max) := by
  simp_rw [unicastInterfDenom_def]
  exact ((((isBoundedLipOn_sum fun u' : U ↦ isBoundedLipOn_sum fun n : N ↦
    (isBoundedLipOn_thetaPart L K_max hL n u').sq.mul_const (β n i)).const_mul (p_dl * L)).add
    ((isBoundedLipOn_sum fun m : M ↦ isBoundedLipOn_sum fun n : N ↦
      (isBoundedLipOn_thetaMcPart L K_max hL n m).sq.mul_const (β n i)).const_mul
      (p_dl * L))).add (isBoundedLipOn_const _ 1)).to_spec

/-- `multicastSignalNum · i k` is bounded and `LipschitzOnWith` on `feasibleSetC` (`0 < L`). -/
theorem multicastSignalNum_lipschitzOn [Fintype N] [Fintype U] [Fintype M]
    (p_dl L K_max : ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (i : M) (k : K i) (hL : 0 < L) :
    (∃ B : ℝ, ∀ x ∈ feasibleSetC (N := N) (U := U) (M := M) L K_max,
        |multicastSignalNum p_dl L ξ ζ (thetaMcPart x) i k| ≤ B) ∧
      ∃ K_lip : ℝ≥0, LipschitzOnWith K_lip
        (fun x ↦ multicastSignalNum p_dl L ξ ζ (thetaMcPart x) i k)
        (feasibleSetC (N := N) (U := U) (M := M) L K_max) := by
  simp_rw [multicastSignalNum_def]
  exact ((isBoundedLipOn_sum fun n : N ↦ (isBoundedLipOn_thetaMcPart L K_max hL n i).mul_const
    (ξ n i k / Real.sqrt (ζ n i))).const_mul (Real.sqrt p_dl * L)).sq.to_spec

/-- `multicastInterfDenom · i k` is bounded and `LipschitzOnWith` on `feasibleSetC` (`0 < L`). -/
theorem multicastInterfDenom_lipschitzOn [Fintype N] [Fintype U] [Fintype M]
    (p_dl L K_max : ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (i : M) (k : K i) (hL : 0 < L) :
    (∃ B : ℝ, ∀ x ∈ feasibleSetC (N := N) (U := U) (M := M) L K_max,
        |multicastInterfDenom p_dl L lam_mc (thetaPart x) (thetaMcPart x) i k| ≤ B) ∧
      ∃ K_lip : ℝ≥0, LipschitzOnWith K_lip
        (fun x ↦ multicastInterfDenom p_dl L lam_mc (thetaPart x) (thetaMcPart x) i k)
        (feasibleSetC (N := N) (U := U) (M := M) L K_max) := by
  simp_rw [multicastInterfDenom_def]
  exact ((((isBoundedLipOn_sum fun m' : M ↦ isBoundedLipOn_sum fun n : N ↦
    (isBoundedLipOn_thetaMcPart L K_max hL n m').sq.mul_const (lam_mc n i k)).const_mul
    (p_dl * L)).add ((isBoundedLipOn_sum fun u : U ↦ isBoundedLipOn_sum fun n : N ↦
      (isBoundedLipOn_thetaPart L K_max hL n u).sq.mul_const (lam_mc n i k)).const_mul
      (p_dl * L))).add (isBoundedLipOn_const _ 1)).to_spec

/-- `unicastSETheta · i` is bounded and `LipschitzOnWith` on `feasibleSetC L K_max`. -/
theorem unicastSETheta_lipschitzOn [Fintype N] [Fintype U] [Fintype M]
    (T τ p_dl L K_max : ℝ) (β γ : N → U → ℝ) (i : U)
    (hL : 0 < L) (hp_dl : 0 ≤ p_dl) (hβ : ∀ n : N, ∀ u : U, 0 ≤ β n u) :
    (∃ B : ℝ, ∀ x ∈ feasibleSetC (N := N) (U := U) (M := M) L K_max,
        |unicastSETheta T τ p_dl L β γ (thetaPart x) (thetaMcPart x) i| ≤ B) ∧
      ∃ K : ℝ≥0, LipschitzOnWith K
        (fun x ↦ unicastSETheta T τ p_dl L β γ (thetaPart x) (thetaMcPart x) i)
        (feasibleSetC (N := N) (U := U) (M := M) L K_max) := by
  simp_rw [unicastSETheta_def, spectralEfficiency_def, unicastSINRTheta_def]
  exact se_log_spec ((T - τ) / T)
    (fun x _ ↦ unicastSignalNum_nonneg p_dl L γ (thetaPart x) i)
    (fun x _ ↦ unicastInterfDenom_ge_one p_dl L β (thetaPart x) (thetaMcPart x) i hp_dl hL.le hβ)
    (unicastSignalNum_lipschitzOn p_dl L K_max γ i hL)
    (unicastInterfDenom_lipschitzOn p_dl L K_max β i hL)

/-- `multicastSETheta · i k` is bounded and `LipschitzOnWith` on `feasibleSetC L K_max`. -/
theorem multicastSETheta_lipschitzOn [Fintype N] [Fintype U] [Fintype M]
    (T τ p_dl L K_max : ℝ) (lam_mc ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (i : M) (k : K i) (hL : 0 < L) (hp_dl : 0 ≤ p_dl)
    (hlam : ∀ n : N, ∀ m : M, ∀ k : K m, 0 ≤ lam_mc n m k) :
    (∃ B : ℝ, ∀ x ∈ feasibleSetC (N := N) (U := U) (M := M) L K_max,
        |multicastSETheta T τ p_dl L lam_mc ξ ζ (thetaPart x) (thetaMcPart x) i k| ≤ B) ∧
      ∃ K_lip : ℝ≥0, LipschitzOnWith K_lip
        (fun x ↦ multicastSETheta T τ p_dl L lam_mc ξ ζ (thetaPart x) (thetaMcPart x) i k)
        (feasibleSetC (N := N) (U := U) (M := M) L K_max) := by
  simp_rw [multicastSETheta_def, spectralEfficiency_def, multicastSINRTheta_def]
  exact se_log_spec ((T - τ) / T)
    (fun x _ ↦ multicastSignalNum_nonneg p_dl L ξ ζ (thetaMcPart x) i k)
    (fun x _ ↦ multicastInterfDenom_ge_one p_dl L lam_mc
      (thetaPart x) (thetaMcPart x) i k hp_dl hL.le hlam)
    (multicastSignalNum_lipschitzOn p_dl L K_max ξ ζ i k hL)
    (multicastInterfDenom_lipschitzOn p_dl L K_max lam_mc i k hL)

end SignalAndSE

/-! ### Lipschitz Continuity of Partial Derivative Components on `feasibleSetC` -/

section PartialLipschitz

/-- `partialUnicastSignalNum · n u i` is `LipschitzOnWith` on `feasibleSetC L K_max`. -/
theorem partialUnicastSignalNum_lipschitzOn [Fintype N] [Fintype U] [Fintype M] [DecidableEq U]
    (p_dl L K_max : ℝ) (γ : N → U → ℝ) (n : N) (u i : U) (hL : 0 < L) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun x ↦ partialUnicastSignalNum p_dl L γ (thetaPart x) n u i)
      (feasibleSetC (N := N) (U := U) (M := M) L K_max) := by
  simp_rw [partialUnicastSignalNum_def]
  exact (isBoundedLipOn_ite (i = u) ((((isBoundedLipOn_sum fun n' : N ↦
    (isBoundedLipOn_thetaPart L K_max hL n' u).mul_const (Real.sqrt (γ n' u))).const_mul
    (Real.sqrt p_dl * L)).const_mul 2).mul_const (Real.sqrt p_dl * L * Real.sqrt (γ n u)))
    (isBoundedLipOn_const _ 0)).2

/-- `partialUnicastInterfDenom · n u i` is `LipschitzOnWith` on `feasibleSetC L K_max`. -/
theorem partialUnicastInterfDenom_lipschitzOn [Fintype N] [Fintype U] [Fintype M]
    (p_dl L K_max : ℝ) (β : N → U → ℝ) (n : N) (u i : U) (hL : 0 < L) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun x ↦ partialUnicastInterfDenom p_dl L β (thetaPart x) n u i)
      (feasibleSetC (N := N) (U := U) (M := M) L K_max) := by
  simp_rw [partialUnicastInterfDenom_def]
  exact (((isBoundedLipOn_thetaPart L K_max hL n u).const_mul (2 * p_dl * L)).mul_const (β n i)).2

/-- `partialUnicastSE · n u i` is `LipschitzOnWith` on `feasibleSetC L K_max`. -/
theorem partialUnicastSE_lipschitzOn [Fintype N] [Fintype U] [Fintype M] [DecidableEq U]
    (T τ p_dl L K_max : ℝ) (β γ : N → U → ℝ) (n : N) (u i : U)
    (hL : 0 < L) (hp_dl : 0 ≤ p_dl) (hβ : ∀ n : N, ∀ u : U, 0 ≤ β n u) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun x ↦ partialUnicastSE T τ p_dl L β γ (thetaPart x) (thetaMcPart x) n u i)
      (feasibleSetC (N := N) (U := U) (M := M) L K_max) := by
  simp_rw [partialUnicastSE_def]
  exact se_partial_on ((T - τ) / (T * Real.log 2))
    (fun x _ ↦ unicastSignalNum_nonneg p_dl L γ (thetaPart x) i)
    (fun x _ ↦ unicastInterfDenom_ge_one p_dl L β (thetaPart x) (thetaMcPart x) i hp_dl hL.le hβ)
    (unicastSignalNum_lipschitzOn p_dl L K_max γ i hL)
    (unicastInterfDenom_lipschitzOn p_dl L K_max β i hL)
    (isBoundedLipOn_feasibleSetC hL
      (partialUnicastSignalNum_lipschitzOn p_dl L K_max γ n u i hL))
    (isBoundedLipOn_feasibleSetC hL
      (partialUnicastInterfDenom_lipschitzOn p_dl L K_max β n u i hL))

/-- `partialMulticastSignalNum · n m i k` is `LipschitzOnWith` on `feasibleSetC L K_max`. -/
theorem partialMulticastSignalNum_lipschitzOn [Fintype N] [Fintype U] [Fintype M] [DecidableEq M]
    (p_dl L K_max : ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (n : N) (m i : M) (k : K i) (hL : 0 < L) :
    ∃ K_lip : ℝ≥0, LipschitzOnWith K_lip
      (fun x ↦ partialMulticastSignalNum p_dl L ξ ζ (thetaMcPart x) n m i k)
      (feasibleSetC (N := N) (U := U) (M := M) L K_max) := by
  simp_rw [partialMulticastSignalNum_def]
  exact (isBoundedLipOn_ite (i = m) (((isBoundedLipOn_sum fun n' : N ↦
    (isBoundedLipOn_thetaMcPart L K_max hL n' i).mul_const
      (ξ n' i k / Real.sqrt (ζ n' i))).const_mul (2 * L ^ 2 * p_dl)).mul_const
    (ξ n i k / Real.sqrt (ζ n i))) (isBoundedLipOn_const _ 0)).2

/-- `partialMulticastInterfDenom · n m i k` is `LipschitzOnWith` on `feasibleSetC L K_max`. -/
theorem partialMulticastInterfDenom_lipschitzOn [Fintype N] [Fintype U] [Fintype M]
    (p_dl L K_max : ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (n : N) (m i : M) (k : K i) (hL : 0 < L) :
    ∃ K_lip : ℝ≥0, LipschitzOnWith K_lip
      (fun x ↦ partialMulticastInterfDenom p_dl L lam_mc (thetaMcPart x) n m i k)
      (feasibleSetC (N := N) (U := U) (M := M) L K_max) := by
  simp_rw [partialMulticastInterfDenom_def]
  exact (((isBoundedLipOn_thetaMcPart L K_max hL n m).const_mul (2 * p_dl * L)).mul_const
    (lam_mc n i k)).2

/-- `partialMulticastSE · n m i k` is `LipschitzOnWith` on `feasibleSetC L K_max`. -/
theorem partialMulticastSE_lipschitzOn [Fintype N] [Fintype U] [Fintype M] [DecidableEq M]
    (T τ p_dl L K_max : ℝ) (lam_mc ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (n : N) (m i : M) (k : K i) (hL : 0 < L) (hp_dl : 0 ≤ p_dl)
    (hlam : ∀ n : N, ∀ m : M, ∀ k : K m, 0 ≤ lam_mc n m k) :
    ∃ K_lip : ℝ≥0, LipschitzOnWith K_lip
      (fun x ↦ partialMulticastSE T τ p_dl L lam_mc ξ ζ (thetaPart x) (thetaMcPart x) n m i k)
      (feasibleSetC (N := N) (U := U) (M := M) L K_max) := by
  simp_rw [partialMulticastSE_def]
  exact se_partial_on ((T - τ) / (T * Real.log 2))
    (fun x _ ↦ multicastSignalNum_nonneg p_dl L ξ ζ (thetaMcPart x) i k)
    (fun x _ ↦ multicastInterfDenom_ge_one p_dl L lam_mc
      (thetaPart x) (thetaMcPart x) i k hp_dl hL.le hlam)
    (multicastSignalNum_lipschitzOn p_dl L K_max ξ ζ i k hL)
    (multicastInterfDenom_lipschitzOn p_dl L K_max lam_mc i k hL)
    (isBoundedLipOn_feasibleSetC hL
      (partialMulticastSignalNum_lipschitzOn p_dl L K_max ξ ζ n m i k hL))
    (isBoundedLipOn_feasibleSetC hL
      (partialMulticastInterfDenom_lipschitzOn p_dl L K_max lam_mc n m i k hL))

/-- `partialMulticastSEByTheta · n u i k` is `LipschitzOnWith` on `feasibleSetC L K_max`. -/
theorem partialMulticastSEByTheta_lipschitzOn [Fintype N] [Fintype U] [Fintype M]
    (T τ p_dl L K_max : ℝ) (lam_mc ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (n : N) (u : U) (i : M) (k : K i) (hL : 0 < L) (hp_dl : 0 ≤ p_dl)
    (hlam : ∀ n : N, ∀ m : M, ∀ k : K m, 0 ≤ lam_mc n m k) :
    ∃ K_lip : ℝ≥0, LipschitzOnWith K_lip
      (fun x ↦
        partialMulticastSEByTheta T τ p_dl L lam_mc ξ ζ (thetaPart x) (thetaMcPart x) n u i k)
      (feasibleSetC (N := N) (U := U) (M := M) L K_max) := by
  simp_rw [partialMulticastSEByTheta_def]
  simpa only [zero_add] using se_partial_on ((T - τ) / (T * Real.log 2))
    (fun x _ ↦ multicastSignalNum_nonneg p_dl L ξ ζ (thetaMcPart x) i k)
    (fun x _ ↦ multicastInterfDenom_ge_one p_dl L lam_mc
      (thetaPart x) (thetaMcPart x) i k hp_dl hL.le hlam)
    (multicastSignalNum_lipschitzOn p_dl L K_max ξ ζ i k hL)
    (multicastInterfDenom_lipschitzOn p_dl L K_max lam_mc i k hL) (isBoundedLipOn_const _ 0)
    (((isBoundedLipOn_thetaPart L K_max hL n u).const_mul (2 * p_dl * L)).mul_const
      (lam_mc n i k))

/-- `partialUnicastSEByThetaMc · n m i` is `LipschitzOnWith` on `feasibleSetC L K_max`. -/
theorem partialUnicastSEByThetaMc_lipschitzOn [Fintype N] [Fintype U] [Fintype M]
    (T τ p_dl L K_max : ℝ) (β γ : N → U → ℝ) (n : N) (m : M) (i : U)
    (hL : 0 < L) (hp_dl : 0 ≤ p_dl) (hβ : ∀ n : N, ∀ u : U, 0 ≤ β n u) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun x ↦
        partialUnicastSEByThetaMc T τ p_dl L β γ (thetaPart x) (thetaMcPart x) n m i)
      (feasibleSetC (N := N) (U := U) (M := M) L K_max) := by
  simp_rw [partialUnicastSEByThetaMc_def]
  simpa only [zero_add] using se_partial_on ((T - τ) / (T * Real.log 2))
    (fun x _ ↦ unicastSignalNum_nonneg p_dl L γ (thetaPart x) i)
    (fun x _ ↦ unicastInterfDenom_ge_one p_dl L β (thetaPart x) (thetaMcPart x) i hp_dl hL.le hβ)
    (unicastSignalNum_lipschitzOn p_dl L K_max γ i hL)
    (unicastInterfDenom_lipschitzOn p_dl L K_max β i hL) (isBoundedLipOn_const _ 0)
    (((isBoundedLipOn_thetaMcPart L K_max hL n m).const_mul (2 * p_dl * L)).mul_const (β n i))

/-- `partialCombinedPenaltyUnicastTheta · n u` is `LipschitzOnWith` on `feasibleSetC L K_max`. -/
theorem partialCombinedPenaltyUnicastTheta_lipschitzOn [Fintype N] [Fintype U] [Fintype M]
    [DecidableEq U] (T τ p_dl L SE_QoS K_max μ₁ μ₃ : ℝ) (β γ : N → U → ℝ) (n : N) (u : U)
    (hL : 0 < L) (hp_dl : 0 ≤ p_dl) (hβ : ∀ n : N, ∀ u : U, 0 ≤ β n u) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun x ↦ partialCombinedPenaltyUnicastTheta T τ p_dl L SE_QoS μ₁ μ₃ β γ
        (thetaPart x) (thetaMcPart x) (zPart x) n u)
      (feasibleSetC (N := N) (U := U) (M := M) L K_max) := by
  simp_rw [partialCombinedPenaltyUnicastTheta_def]
  exact (((isBoundedLipOn_sum fun i : U ↦ isBoundedLipOn_qosTerm hL SE_QoS
    (unicastSETheta_lipschitzOn T τ p_dl L K_max β γ i hL hp_dl hβ)
    (partialUnicastSE_lipschitzOn T τ p_dl L K_max β γ n u i hL hp_dl hβ)).const_mul (-μ₁)).add
    (isBoundedLipOn_hingeCube μ₃ (isBoundedLipOn_thetaPart L K_max hL n u)
      (isBoundedLipOn_zPart L K_max n u))).2

/-- `partialCombinedPenaltyUnicastZ · n u` is `LipschitzOnWith` on `feasibleSetC L K_max`. -/
theorem partialCombinedPenaltyUnicastZ_lipschitzOn [Fintype N] [Fintype U] [Fintype M]
    (L K_max μ₂ μ₃ : ℝ) (n : N) (u : U) (hL : 0 < L) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun x ↦ partialCombinedPenaltyUnicastZ μ₂ μ₃ (thetaPart x) (zPart x) n u)
      (feasibleSetC (N := N) (U := U) (M := M) L K_max) := by
  simp_rw [partialCombinedPenaltyUnicastZ_def]
  exact (isBoundedLipOn_combinedPenaltyZ μ₂ μ₃ (isBoundedLipOn_thetaPart L K_max hL n u)
    (isBoundedLipOn_zPart L K_max n u) fun n' : N ↦ isBoundedLipOn_zPart L K_max n' u).2

/-- `partialCombinedPenaltyMulticastTheta · n m` is `LipschitzOnWith` on `feasibleSetC`. -/
theorem partialCombinedPenaltyMulticastTheta_lipschitzOn [Fintype N] [Fintype U] [Fintype M]
    [∀ m, Fintype (K m)] [DecidableEq M] (T τ p_dl L SE_mc_QoS K_max μ₁ μ₃ : ℝ)
    (lam_mc ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ) (n : N) (m : M)
    (hL : 0 < L) (hp_dl : 0 ≤ p_dl) (hlam : ∀ n : N, ∀ m : M, ∀ k : K m, 0 ≤ lam_mc n m k) :
    ∃ K_lip : ℝ≥0, LipschitzOnWith K_lip
      (fun x ↦ partialCombinedPenaltyMulticastTheta T τ p_dl L SE_mc_QoS μ₁ μ₃ lam_mc ξ ζ
        (thetaPart x) (thetaMcPart x) (zMcPart x) n m)
      (feasibleSetC (N := N) (U := U) (M := M) L K_max) := by
  simp_rw [partialCombinedPenaltyMulticastTheta_def]
  exact (((isBoundedLipOn_sum fun i : M ↦ isBoundedLipOn_sum fun k : K i ↦ isBoundedLipOn_qosTerm
    hL SE_mc_QoS (multicastSETheta_lipschitzOn T τ p_dl L K_max lam_mc ξ ζ i k hL hp_dl hlam)
    (partialMulticastSE_lipschitzOn T τ p_dl L K_max lam_mc ξ ζ n m i k hL hp_dl hlam)).const_mul
    (-μ₁)).add (isBoundedLipOn_hingeCube μ₃ (isBoundedLipOn_thetaMcPart L K_max hL n m)
      (isBoundedLipOn_zMcPart L K_max n m))).2

/-- `partialCombinedPenaltyMulticastZ · n m` is `LipschitzOnWith` on `feasibleSetC L K_max`. -/
theorem partialCombinedPenaltyMulticastZ_lipschitzOn [Fintype N] [Fintype U] [Fintype M]
    (L K_max μ₂ μ₃ : ℝ) (n : N) (m : M) (hL : 0 < L) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun x ↦ partialCombinedPenaltyMulticastZ μ₂ μ₃ (thetaMcPart x) (zMcPart x) n m)
      (feasibleSetC (N := N) (U := U) (M := M) L K_max) := by
  simp_rw [partialCombinedPenaltyMulticastZ_def]
  exact (isBoundedLipOn_combinedPenaltyZ μ₂ μ₃ (isBoundedLipOn_thetaMcPart L K_max hL n m)
    (isBoundedLipOn_zMcPart L K_max n m) fun n' : N ↦ isBoundedLipOn_zMcPart L K_max n' m).2

end PartialLipschitz

/-! ### Global Gradient Lipschitz Theorem and Descent Lemma (`Globecom.tex`, line 728) -/

section SmoothnessAndDescent

private lemma gradApgObjective_boundedLip [Fintype N] [Fintype U] [Fintype M]
    [∀ m, Fintype (K m)] [DecidableEq U] [DecidableEq M]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ) (hL : 0 < L) (hp_dl : 0 ≤ p_dl)
    (hβ : ∀ n : N, ∀ u : U, 0 ≤ β n u) (hlam : ∀ n : N, ∀ m : M, ∀ k : K m, 0 ≤ lam_mc n m k) :
    (∃ B : ℝ, ∀ x ∈ feasibleSetC (N := N) (U := U) (M := M) L K_max,
        ‖gradApgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃
          β lam_mc γ ξ ζ x‖ ≤ B) ∧
      ∃ J : ℝ≥0, LipschitzOnWith J
        (gradApgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ)
        (feasibleSetC (N := N) (U := U) (M := M) L K_max) := by
  refine exists_norm_bound_and_lipschitzOn_apgPoint fun i ↦ ?_
  let fC {f} :=
    isBoundedLipOn_feasibleSetC (N := N) (U := U) (M := M) (K_max := K_max) hL (f := f)
  rcases i with ⟨n, u⟩ | ⟨n, m⟩ | ⟨n, u⟩ | ⟨n, m⟩
  · simp_rw [gradApgObjective_def, ← thetaPart_def, thetaPart_toAPGPoint,
      partialApgObjectiveTheta_def, partialApgObjectiveThetaPaper_def]
    let hm i k :=
      partialMulticastSEByTheta_lipschitzOn T τ p_dl L K_max lam_mc ξ ζ n u i k hL hp_dl hlam
    exact ((((isBoundedLipOn_sum fun i ↦ fC
      (partialUnicastSE_lipschitzOn T τ p_dl L K_max β γ n u i hL hp_dl hβ)).const_mul
      (-w₁)).add ((fC (partialCombinedPenaltyUnicastTheta_lipschitzOn
        T τ p_dl L SE_QoS K_max μ₁ μ₃ β γ n u hL hp_dl hβ)).const_mul X)).sub
      ((isBoundedLipOn_sum fun i ↦ isBoundedLipOn_sum fun k ↦ fC (hm i k)).const_mul w₂)).sub
      ((isBoundedLipOn_sum fun i ↦ isBoundedLipOn_sum fun k ↦ isBoundedLipOn_qosTerm hL
        SE_mc_QoS (multicastSETheta_lipschitzOn T τ p_dl L K_max lam_mc ξ ζ i k hL hp_dl hlam)
        (hm i k)).const_mul (X * μ₁))
  · simp_rw [gradApgObjective_def, ← thetaMcPart_def, thetaMcPart_toAPGPoint,
      partialApgObjectiveThetaMc_def, partialApgObjectiveThetaMcPaper_def]
    let hu i := partialUnicastSEByThetaMc_lipschitzOn T τ p_dl L K_max β γ n m i hL hp_dl hβ
    exact ((((isBoundedLipOn_sum fun i ↦ isBoundedLipOn_sum fun k ↦ fC
      (partialMulticastSE_lipschitzOn T τ p_dl L K_max
        lam_mc ξ ζ n m i k hL hp_dl hlam)).const_mul (-w₂)).add
      ((fC (partialCombinedPenaltyMulticastTheta_lipschitzOn
        T τ p_dl L SE_mc_QoS K_max μ₁ μ₃ lam_mc ξ ζ n m hL hp_dl hlam)).const_mul X)).sub
      ((isBoundedLipOn_sum fun i ↦ fC (hu i)).const_mul w₁)).sub
      ((isBoundedLipOn_sum fun i ↦ isBoundedLipOn_qosTerm hL SE_QoS
        (unicastSETheta_lipschitzOn T τ p_dl L K_max β γ i hL hp_dl hβ) (hu i)).const_mul
        (X * μ₁))
  · simp_rw [gradApgObjective_def, ← zPart_def, zPart_toAPGPoint]
    exact (fC (partialCombinedPenaltyUnicastZ_lipschitzOn L K_max μ₂ μ₃ n u hL)).const_mul X
  · simp_rw [gradApgObjective_def, ← zMcPart_def, zMcPart_toAPGPoint]
    exact (fC (partialCombinedPenaltyMulticastZ_lipschitzOn L K_max μ₂ μ₃ n m hL)).const_mul X

/-- Uniform gradient norm bound: there exists $B \in \mathbb{R}$ with
$\|\nabla g(\boldsymbol{\vartheta})\| \le B$ on $\widehat{\mathcal{C}}$. -/
theorem norm_gradApgObjective_le_of_mem_feasibleSetC
    [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)] [DecidableEq U] [DecidableEq M]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ) (hL : 0 < L) (hp_dl : 0 ≤ p_dl)
    (hβ : ∀ n : N, ∀ u : U, 0 ≤ β n u) (hlam : ∀ n : N, ∀ m : M, ∀ k : K m, 0 ≤ lam_mc n m k) :
    ∃ B : ℝ, ∀ x ∈ feasibleSetC (N := N) (U := U) (M := M) L K_max,
      ‖gradApgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ x‖ ≤ B :=
  (gradApgObjective_boundedLip w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
    β lam_mc γ ξ ζ hL hp_dl hβ hlam).1

/-- `Globecom.tex`, line 728: $\nabla g$ is Lipschitz continuous on the bounded convex feasible
set $\widehat{\mathcal{C}}$ (`LipschitzOnWith`). -/
theorem gradApgObjective_lipschitzOn
    [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)] [DecidableEq U] [DecidableEq M]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ) (hL : 0 < L) (hp_dl : 0 ≤ p_dl)
    (hβ : ∀ n : N, ∀ u : U, 0 ≤ β n u) (hlam : ∀ n : N, ∀ m : M, ∀ k : K m, 0 ≤ lam_mc n m k) :
    ∃ J : ℝ≥0, LipschitzOnWith J
      (gradApgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ)
      (feasibleSetC (N := N) (U := U) (M := M) L K_max) :=
  (gradApgObjective_boundedLip w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
    β lam_mc γ ξ ζ hL hp_dl hβ hlam).2

/-- `Globecom.tex`, line 728: explicit $J \ge 0$ gradient Lipschitz norm inequality on
$\widehat{\mathcal{C}}$. -/
theorem apgObjEuclidean_grad_sub_norm_le
    [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)] [DecidableEq U] [DecidableEq M]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ) (hL : 0 < L) (hp_dl : 0 ≤ p_dl)
    (hβ : ∀ n : N, ∀ u : U, 0 ≤ β n u) (hlam : ∀ n : N, ∀ m : M, ∀ k : K m, 0 ≤ lam_mc n m k) :
    ∃ J : ℝ, 0 ≤ J ∧
      ∀ v ∈ feasibleSetC (N := N) (U := U) (M := M) L K_max,
        ∀ w ∈ feasibleSetC (N := N) (U := U) (M := M) L K_max,
          ‖gradApgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ v -
            gradApgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ w‖ ≤
            J * ‖v - w‖ := by
  obtain ⟨J, hJ⟩ := gradApgObjective_lipschitzOn w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max
    X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ hL hp_dl hβ hlam
  exact ⟨J, J.coe_nonneg, fun v hv w hw ↦ by
    simpa only [dist_eq_norm] using lipschitzOnWith_iff_dist_le_mul.mp hJ v hv w hw⟩

private lemma descent_of_convex_hasGradientAt_lipschitz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {s : Set E} (hs : Convex ℝ s) {f : E → ℝ}
    {g : E → E} {J : ℝ} (hf : ∀ x ∈ s, HasGradientAt f (g x) x)
    (hJ : ∀ v ∈ s, ∀ w ∈ s, ‖g v - g w‖ ≤ J * ‖v - w‖) {v w : E} (hv : v ∈ s) (hw : w ∈ s) :
    f w ≤ f v + ⟪g v, w - v⟫_ℝ + (J / 2) * ‖w - v‖ ^ 2 := by
  let γ : ℝ → E := fun t ↦ v + t • (w - v)
  have hγ : ∀ t ∈ Set.uIcc (0 : ℝ) 1, γ t ∈ s := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [show γ t = (1 - t) • v + t • w by simp only [γ, sub_smul, one_smul, smul_sub]; abel]
    exact hs hv hw (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have h_int : IntervalIntegrable (fun t ↦ ⟪g (γ t), w - v⟫_ℝ) MeasureTheory.volume 0 1 :=
    (((LipschitzOnWith.of_dist_le' fun a ha b hb ↦ by
      simpa only [dist_eq_norm] using hJ a ha b hb).continuousOn.comp
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hγ).inner
      continuousOn_const).intervalIntegrable
  have h_ftc : ∫ t in (0 : ℝ)..1, ⟪g (γ t), w - v⟫_ℝ = f w - f v := by
    have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        (hasGradientAt_iff_hasFDerivAt.mp (hf (γ t) (hγ t ht))).comp_hasDerivAt t
          (by simpa only [one_smul, id_eq] using
            ((hasDerivAt_id t).smul_const (w - v)).const_add v)) h_int
    rwa [show γ 1 = w by simp [γ], show γ 0 = v by simp [γ]] at h0
  have h_mono := intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
    (h_int.sub intervalIntegrable_const)
    ((by fun_prop : Continuous fun t : ℝ ↦ t * (J * ‖w - v‖ ^ 2)).intervalIntegrable 0 1)
    fun t ht ↦ by
      rw [← inner_sub_left]
      calc ⟪g (γ t) - g v, w - v⟫_ℝ ≤ ‖g (γ t) - g v‖ * ‖w - v‖ := real_inner_le_norm _ _
        _ ≤ (J * ‖γ t - v‖) * ‖w - v‖ := mul_le_mul_of_nonneg_right
            (hJ (γ t) (hγ t (by rwa [Set.uIcc_of_le zero_le_one])) v hv) (norm_nonneg _)
        _ = t * (J * ‖w - v‖ ^ 2) := by
            rw [show γ t - v = t • (w - v) by simp [γ], norm_smul, Real.norm_eq_abs,
              abs_of_nonneg ht.1]; ring
  rw [intervalIntegral.integral_sub h_int intervalIntegrable_const, h_ftc,
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
    integral_id] at h_mono
  simp only [sub_zero, smul_eq_mul, one_mul, one_pow] at h_mono; linarith

/-- Quadratic descent lemma for any explicit gradient Lipschitz constant $J$ of `gradApgObjective`
on the convex feasible set $\widehat{\mathcal{C}}$. -/
theorem apgObjEuclidean_descent_of_lipschitz
    [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)] [DecidableEq U] [DecidableEq M]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ J : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ) (hL : 0 < L) (hp_dl : 0 ≤ p_dl)
    (hβ : ∀ n : N, ∀ u : U, 0 ≤ β n u) (hlam : ∀ n : N, ∀ m : M, ∀ k : K m, 0 ≤ lam_mc n m k)
    (hJ : ∀ v ∈ feasibleSetC (N := N) (U := U) (M := M) L K_max,
      ∀ w ∈ feasibleSetC (N := N) (U := U) (M := M) L K_max,
        ‖gradApgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ v -
          gradApgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ w‖ ≤
          J * ‖v - w‖)
    {v w : APGPoint N U M} (hv : v ∈ feasibleSetC L K_max) (hw : w ∈ feasibleSetC L K_max) :
    apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ w ≤
      apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ v +
      ⟪gradApgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ v,
        w - v⟫_ℝ + (J / 2) * ‖w - v‖ ^ 2 :=
  descent_of_convex_hasGradientAt_lipschitz (convex_feasibleSetC L K_max hL.le)
    (fun x hx ↦ hasGradientAt_apgObjEuclidean_of_feasible w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS
      K_max X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ x hx hp_dl hL.le hβ hlam)
    hJ hv hw

/-- Classical $J$-smooth descent lemma on $\widehat{\mathcal{C}}$: $\exists J > 0$ for both
gradient Lipschitzness and quadratic descent on $\widehat{\mathcal{C}}$. -/
theorem apgObjEuclidean_descent_lemma
    [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)] [DecidableEq U] [DecidableEq M]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ) (hL : 0 < L) (hp_dl : 0 ≤ p_dl)
    (hβ : ∀ n : N, ∀ u : U, 0 ≤ β n u) (hlam : ∀ n : N, ∀ m : M, ∀ k : K m, 0 ≤ lam_mc n m k) :
    ∃ J : ℝ, 0 < J ∧
      (∀ v ∈ feasibleSetC (N := N) (U := U) (M := M) L K_max,
        ∀ w ∈ feasibleSetC (N := N) (U := U) (M := M) L K_max,
          ‖gradApgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ v -
            gradApgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ w‖ ≤
            J * ‖v - w‖) ∧
      (∀ v ∈ feasibleSetC (N := N) (U := U) (M := M) L K_max,
        ∀ w ∈ feasibleSetC (N := N) (U := U) (M := M) L K_max,
          apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ w ≤
            apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ v +
            ⟪gradApgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ v,
              w - v⟫_ℝ + (J / 2) * ‖w - v‖ ^ 2) := by
  obtain ⟨J₀, _, hJ₀⟩ := apgObjEuclidean_grad_sub_norm_le w₁ w₂ T τ p_dl L SE_QoS
    SE_mc_QoS K_max X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ hL hp_dl hβ hlam
  have hJ' := fun v hv w hw ↦ (hJ₀ v hv w hw).trans
    (mul_le_mul_of_nonneg_right (by linarith : J₀ ≤ J₀ + 1) (norm_nonneg _))
  exact ⟨J₀ + 1, by linarith, hJ', fun v hv w hw ↦ apgObjEuclidean_descent_of_lipschitz w₁ w₂ T τ
    p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ (J₀ + 1) β lam_mc γ ξ ζ hL hp_dl hβ hlam hJ' hv hw⟩

end SmoothnessAndDescent

end Papers.arxiv_2410_03506

end
