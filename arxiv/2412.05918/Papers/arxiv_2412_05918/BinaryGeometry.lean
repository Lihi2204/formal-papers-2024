module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhijie Yuan, Ganzhao Yuan, Lei Sun, "Block
   Coordinate Descent Methods for Structured Nonconvex Optimization with Nonseparable
   Constraints: Optimality Conditions and Global Convergence", arXiv:2412.05918,
   https://arxiv.org/abs/2412.05918. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05918.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# DC Penalized Binary Optimization: Problem Formulations and Sections 9.2–9.3

This module formalizes Section 2.3,
Sections 9.2–9.3, and Appendix C of Yuan–Yuan–Sun
(`arXiv:2412.05918v1`).

## Main declarations

* Problem (1) instantiations and binary cube characterizations: `dcpb1_isStructuredProblem`,
  `dcpb2_isStructuredProblem`, `mem_binaryCube_iff_box_norm_sq`, `mem_binaryCube_iff_box_norm`.
* Appendix C auxiliary inequalities and refutation of `\label{lemma:pmbounded}`: `lemma_xi`,
  `lemma_xu`, `not_lemma_pmbounded_plus`, `not_lemma_pmbounded_minus`, `not_lemma_pmbounded_max`.
* Binary feasibility and parity lemma: `IsBinaryFeasible`, `isBinaryFeasible_def`,
  `exists_ne_mem_Ioo_of_binaryFeasible`.
* Theorem 9.2: `theo_extreme_bin`, `theo_extreme_bin_literal`,
  `theo_extreme_bin_nonvacuity`, `theo_extreme_bin_boundary_sharpness`.
* Theorem 9.3 (`\label{theo:exact:bin}` (i)–(ii)): `matrixSpread`, `matrixSpread_def`,
  `matrixSpread_nonneg`, `curv_le_two_mul_matrixSpread`, `theo_exact_bin_of_gt_sqrt_n`,
  `theo_exact_bin_one`, `theo_exact_bin_two`, `theo_exact_bin`, `theo_exact_bin_nonvacuity`.

## Source correspondence

* Section 2.3 (`\label{plb:app:bin2}`, L346–349): `dcpb1_isStructuredProblem`.
* Section 2.3 (`\label{plb:app:bin3}`, L353–356): `dcpb2_isStructuredProblem`.
* Appendix C (`\label{lemma:xi}`, L2102–2107): `lemma_xi`.
* Appendix C (`\label{lemma:xu}`, L2108–2113): `lemma_xu`.
* Appendix C (`\label{lemma:pmbounded}`, L2084–2089): `not_lemma_pmbounded_plus`,
  `not_lemma_pmbounded_minus`, `not_lemma_pmbounded_max`.
* Section 9.2 (`\label{theo:extreme:bin}`, L1050–1052): `theo_extreme_bin`,
  `theo_extreme_bin_literal`, `theo_extreme_bin_nonvacuity`,
  `theo_extreme_bin_boundary_sharpness`.
* Section 9.3 (`\label{theo:exact:bin}` (i)–(ii), L1063–1071): `matrixSpread`,
  `theo_exact_bin_of_gt_sqrt_n`, `theo_exact_bin_one`, `theo_exact_bin_two`, `theo_exact_bin`,
  `theo_exact_bin_nonvacuity`.

## Notes

* Appendix C (`\label{lemma:pmbounded}`, `arXiv:2412.05918v1`, L2084–2089): the stated quadratic
  upper bound fails for both `+1` and `-1` signs as well as their `max` (`not_lemma_pmbounded_plus`,
  `not_lemma_pmbounded_minus`, `not_lemma_pmbounded_max`).
* Section 9.2 (`\label{theo:extreme:bin}`, `arXiv:2412.05918v1`, L1050–1052): under binary
  feasibility (`IsBinaryFeasible n c`), strict off-diagonal negative curvature
  `barQ_ii + barQ_jj - 2 barQ_ij < 0` for `i ≠ j` implies `|xddot_r| = 1` for all `r`
  (`theo_extreme_bin`, `theo_extreme_bin_literal`), and the strict inequality is sharp:
  `theo_extreme_bin_boundary_sharpness` exhibits a binary-feasible CWS-point with `barQ = 0`
  (nonpositive curvature `≤ 0`) and `|xddot_1| = 0`.
-/

public section

namespace Papers.arxiv_2412_05918

open Filter Finset Set
open scoped BigOperators InnerProductSpace Matrix Topology

section ProblemInstantiations

variable {m n : ℕ}

private lemma dotProduct_transpose_mulVec {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    (u : Fin a → ℝ) (v : Fin b → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma quadForm_transpose_mul_self (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm (Aᵀ * A) x = ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 := by
  rw [quadForm_def, ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec,
    EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

private lemma hasGradientAt_of_taylor_quad {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g x : EuclideanSpace ℝ (Fin n)} {M : Matrix (Fin n) (Fin n) ℝ}
    (htaylor : ∀ z : EuclideanSpace ℝ (Fin n),
      f z = f x + ⟪g, z - x⟫_ℝ + (1 / 2 : ℝ) * quadForm M (z - x)) :
    HasGradientAt f g x := by
  rw [hasGradientAt_iff_isLittleO]
  have heq : (fun z ↦ f z - f x - ⟪g, z - x⟫_ℝ) =
      fun z ↦ (1 / 2 : ℝ) * quadForm M (z - x) := by
    ext z; linarith [htaylor z]
  rw [heq, Asymptotics.isLittleO_iff]
  intro c hc
  set K : ℝ := (1 / 2 : ℝ) * euclOpNorm M
  have hK : 0 ≤ K := mul_nonneg (by positivity) (euclOpNorm_nonneg M)
  have htend : Tendsto (fun z : EuclideanSpace ℝ (Fin n) ↦ K * ‖z - x‖) (𝓝 x) (𝓝 0) := by
    have hc0 : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ K * ‖z - x‖) := by fun_prop
    simpa using hc0.tendsto x
  filter_upwards [htend.eventually (gt_mem_nhds hc)] with z hz
  have habs := abs_quadForm_le_euclOpNorm M (z - x)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  calc (1 / 2 : ℝ) * |quadForm M (z - x)|
      ≤ (1 / 2 : ℝ) * (euclOpNorm M * ‖z - x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left habs (by positivity)
    _ = (K * ‖z - x‖) * ‖z - x‖ := by simp only [K]; ring
    _ ≤ c * ‖z - x‖ := mul_le_mul_of_nonneg_right hz.le (norm_nonneg _)

private lemma convexOn_of_taylor_psd {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {M : Matrix (Fin n) (Fin n) ℝ}
    (htaylor : ∀ x z : EuclideanSpace ℝ (Fin n),
      f z = f x + ⟪grad x, z - x⟫_ℝ + (1 / 2 : ℝ) * quadForm M (z - x))
    (hpsd : ∀ d : EuclideanSpace ℝ (Fin n), 0 ≤ quadForm M d) :
    ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
  set u : EuclideanSpace ℝ (Fin n) := a • x + b • z
  have h1 : f u + ⟪grad u, x - u⟫_ℝ ≤ f x := by linarith [htaylor u x, hpsd (x - u)]
  have h2 : f u + ⟪grad u, z - u⟫_ℝ ≤ f z := by linarith [htaylor u z, hpsd (z - u)]
  have hzero : a • (x - u) + b • (z - u) = 0 := by
    calc a • (x - u) + b • (z - u)
        = (a • x + b • z) - (a + b) • u := by rw [smul_sub, smul_sub, add_smul]; abel
      _ = u - u := by rw [hab, one_smul]
      _ = 0 := sub_self u
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hlin : a * ⟪grad u, x - u⟫_ℝ + b * ⟪grad u, z - u⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hzero,
      inner_zero_right]
  have hfu : a * f u + b * f u = f u := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  linarith

private lemma half_quadForm_taylor_eq {Qhat : Matrix (Fin n) (Fin n) ℝ} (hQsymm : Qhat.IsSymm)
    (x z : EuclideanSpace ℝ (Fin n)) :
    (1 / 2 : ℝ) * quadForm Qhat z =
      (1 / 2 : ℝ) * quadForm Qhat x + ⟪WithLp.toLp 2 (Qhat *ᵥ x.ofLp), z - x⟫_ℝ +
        (1 / 2 : ℝ) * quadForm Qhat (z - x) := by
  set d : EuclideanSpace ℝ (Fin n) := z - x
  have hz : z = x + d := (add_sub_cancel x z).symm
  have h1 : x.ofLp ⬝ᵥ (Qhat *ᵥ d.ofLp) = (Qhat *ᵥ x.ofLp) ⬝ᵥ d.ofLp := by
    rw [dotProduct_transpose_mulVec, hQsymm.eq]
  have h2 : d.ofLp ⬝ᵥ (Qhat *ᵥ x.ofLp) = (Qhat *ᵥ x.ofLp) ⬝ᵥ d.ofLp := dotProduct_comm _ _
  have hinner : ⟪WithLp.toLp 2 (Qhat *ᵥ x.ofLp), d⟫_ℝ = (Qhat *ᵥ x.ofLp) ⬝ᵥ d.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hz, quadForm_def, quadForm_def, quadForm_def]
  have hof : (x + d).ofLp = x.ofLp + d.ofLp := rfl
  rw [hof, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, h1, h2, hinner]
  ring

private lemma convex_epigraph_dcpbHCoord (i : Fin n) :
    Convex ℝ {p : ℝ × ℝ | dcpbHCoord (n := n) i p.1 ≤ (p.2 : EReal)} := by
  have heq : {p : ℝ × ℝ | dcpbHCoord (n := n) i p.1 ≤ (p.2 : EReal)} =
      {p : ℝ × ℝ | (-1 ≤ p.1 ∧ p.1 ≤ 1) ∧ 0 ≤ p.2} := by
    ext p
    simp only [Set.mem_ofPred_eq, dcpbHCoord_def]
    constructor
    · intro hp
      by_cases h1 : -1 ≤ p.1 ∧ p.1 ≤ 1
      · rw [boxIndicatorCoord_of_mem h1.1 h1.2, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hp
        exact ⟨h1, hp⟩
      · rw [boxIndicatorCoord_of_notMem h1] at hp
        exact absurd (top_le_iff.1 hp) (EReal.coe_ne_top p.2)
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [boxIndicatorCoord_of_mem h1 h2, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact h3
  rw [heq]
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
    smul_eq_mul] at hp hq ⊢
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> nlinarith [hp.1.1, hp.1.2, hp.2, hq.1.1, hq.1.2, hq.2]

private lemma leastSquares_taylor_eq (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (x z : EuclideanSpace ℝ (Fin n)) :
    leastSquaresObj A y z =
      leastSquaresObj A y x +
        ⟪WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ x.ofLp - y.ofLp)), z - x⟫_ℝ +
        (1 / 2 : ℝ) * quadForm (Aᵀ * A) (z - x) := by
  rw [leastSquaresObj_def, leastSquaresObj_def]
  set r : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (A *ᵥ x.ofLp) - y
  set w : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (A *ᵥ (z - x).ofLp)
  have hadd : WithLp.toLp 2 (A *ᵥ z.ofLp) - y = r + w := by
    ext i
    simp only [r, w, PiLp.sub_apply, PiLp.add_apply,
      Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    ring
  have hinner : ⟪r, w⟫_ℝ =
      ⟪WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ x.ofLp - y.ofLp)), z - x⟫_ℝ := by
    have hr : r.ofLp = A *ᵥ x.ofLp - y.ofLp := by ext i; simp [r]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, w]
    have hdot : (∑ i : Fin m, (A *ᵥ (z - x).ofLp) i * r.ofLp i) =
        r.ofLp ⬝ᵥ (A *ᵥ (z - x).ofLp) := by
      simp [dotProduct, mul_comm]
    rw [hdot, dotProduct_transpose_mulVec, hr]
    simp [dotProduct, mul_comm]
  rw [hadd, norm_add_sq_real r w, hinner, ← quadForm_transpose_mul_self A (z - x)]
  ring

private lemma gradient_leastSquares (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (leastSquaresObj A y) x = WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ x.ofLp - y.ofLp)) :=
  (hasGradientAt_of_taylor_quad fun z ↦ leastSquares_taylor_eq A y x z).gradient

/-- Standing assumptions of Problem (1) hold for the DC Penalized Binary formulation DCPB1 with
`f(x) = ⟪p, x⟫`, `h(x) = I_{[-1,1]}(x)`,
`g(x) = -(1 / 2) xᵀ Qhat x`, `u(x) = xᵀ 1_n - c`, and `Q = 0`. -/
theorem dcpb1_isStructuredProblem (p : EuclideanSpace ℝ (Fin n))
    (Qhat : Matrix (Fin n) (Fin n) ℝ) (hQsymm : Qhat.IsSymm)
    (hQpsd : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ quadForm Qhat x) (c : ℝ) :
    IsStructuredProblem (fun x ↦ ⟪p, x⟫_ℝ) dcpbHCoord
      (fun x ↦ -(1 / 2 : ℝ) * quadForm Qhat x) (linearSumConstraint c) 0 where
  h_ne_bot i t := by rw [dcpbHCoord_def]; exact boxIndicatorCoord_ne_bot t
  f_convex := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [smul_eq_mul, inner_add_right, real_inner_smul_right, le_refl]
  f_c1 := (innerSL ℝ p).contDiff
  f_lip := by
    rw [hasBlockLipGrad_def]
    intro x _ y _
    have hgrad : gradient (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪p, z⟫_ℝ) x = p := by
      have hg : HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪p, z⟫_ℝ) p x :=
        hasGradientAt_of_taylor_quad (M := 0) fun z ↦ by
          rw [quadForm_zero_matrix, mul_zero, add_zero, ← inner_add_right, add_sub_cancel]
      exact hg.gradient
    rw [hgrad, quadForm_zero_matrix, mul_zero, add_zero, ← inner_add_right, add_sub_cancel]
  h_convex := convex_epigraph_dcpbHCoord
  g_concave := by
    have hconv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦
        (1 / 2 : ℝ) * quadForm Qhat x) :=
      convexOn_of_taylor_psd (half_quadForm_taylor_eq hQsymm) hQpsd
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ -(1 / 2 : ℝ) * quadForm Qhat x) =
        -fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * quadForm Qhat x := by
      ext x; simp
    rw [heq]
    exact hconv.neg

/-- Standing assumptions of Problem (1) hold for the DC Penalized Binary formulation DCPB2 with
`f(x) = (1 / 2) ‖A x - y‖_2^2`, `h(x) = I_{[-1,1]}(x)`,
`g(x) = -lam ‖x‖_2`, `u(x) = xᵀ 1_n - c`, and `Q = Aᵀ A`. -/
theorem dcpb2_isStructuredProblem (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 ≤ lam) (c : ℝ) :
    IsStructuredProblem (leastSquaresObj A y) dcpbHCoord (fun x ↦ -lam * ‖x‖)
      (linearSumConstraint c) (Aᵀ * A) where
  h_ne_bot i t := by rw [dcpbHCoord_def]; exact boxIndicatorCoord_ne_bot t
  f_convex := convexOn_of_taylor_psd (leastSquares_taylor_eq A y) fun d ↦ by
    rw [quadForm_transpose_mul_self]; positivity
  f_c1 := by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      (Matrix.toEuclideanLin A).toContinuousLinearMap
    have heq : leastSquaresObj A y = fun x ↦ (1 / 2 : ℝ) * ⟪L x - y, L x - y⟫_ℝ := by
      ext x
      rw [leastSquaresObj_def, real_inner_self_eq_norm_sq]
      rfl
    rw [heq]
    exact contDiff_const.mul
      ((L.contDiff.sub contDiff_const).inner ℝ (L.contDiff.sub contDiff_const))
  f_lip := by
    rw [hasBlockLipGrad_def]
    intro x _ z _
    rw [gradient_leastSquares]
    exact le_of_eq (leastSquares_taylor_eq A y x z)
  h_convex := convex_epigraph_dcpbHCoord
  g_concave := by
    refine ⟨convex_univ, fun x _ z _ a b ha hb _ ↦ ?_⟩
    have htri : ‖a • x + b • z‖ ≤ a * ‖x‖ + b * ‖z‖ := by
      calc ‖a • x + b • z‖ ≤ ‖a • x‖ + ‖b • z‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖z‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    simp only [smul_eq_mul]
    nlinarith

/-- Variational reformulation `{-1, +1}^n ↔ {x | -1 ≤ x ≤ 1 ∧ ‖x‖₂² = n}` (Section 2.3, L344).
-/
theorem mem_binaryCube_iff_box_norm_sq {x : EuclideanSpace ℝ (Fin n)} :
    (∀ i : Fin n, x.ofLp i = -1 ∨ x.ofLp i = 1) ↔
      (∀ i : Fin n, -1 ≤ x.ofLp i ∧ x.ofLp i ≤ 1) ∧ ‖x‖ ^ 2 = (n : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, ?_⟩
    · rcases h i with hi | hi <;> [rw [hi]; rw [hi]] <;> norm_num
    · have hsq : ∀ i : Fin n, x.ofLp i ^ 2 = 1 := fun i ↦ by
        rcases h i with hi | hi <;> [rw [hi]; rw [hi]] <;> norm_num
      simp [hsq]
  · rintro ⟨hbox, hsum⟩ i
    have hle1 : ∀ j : Fin n, x.ofLp j ^ 2 ≤ 1 := fun j ↦ by
      have hj := hbox j
      nlinarith
    have hdiff_nn : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ 1 - x.ofLp j ^ 2 := fun j _ ↦ by
      linarith [hle1 j]
    have hdiff_sum : ∑ j : Fin n, (1 - x.ofLp j ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hsum, sub_self]
    have hi0 : 1 - x.ofLp i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).1 hdiff_sum i (Finset.mem_univ i)
    have hsq : x.ofLp i ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.1 hsq with hi | hi <;> [exact Or.inr hi; exact Or.inl hi]

/-- Variational reformulation `{-1, +1}^n ↔ {x | -1 ≤ x ≤ 1 ∧ ‖x‖₂ = √n}` (Section 2.3, L351).
-/
theorem mem_binaryCube_iff_box_norm {x : EuclideanSpace ℝ (Fin n)} :
    (∀ i : Fin n, x.ofLp i = -1 ∨ x.ofLp i = 1) ↔
      (∀ i : Fin n, -1 ≤ x.ofLp i ∧ x.ofLp i ≤ 1) ∧ ‖x‖ = Real.sqrt (n : ℝ) := by
  rw [mem_binaryCube_iff_box_norm_sq]
  refine ⟨fun ⟨hb, hsq⟩ ↦ ⟨hb, ?_⟩, fun ⟨hb, hnorm⟩ ↦ ⟨hb, ?_⟩⟩
  · rw [← hsq, Real.sqrt_sq (norm_nonneg x)]
  · rw [hnorm, Real.sq_sqrt (Nat.cast_nonneg n)]

end ProblemInstantiations

section AppendixDLemmas

/-- Sound quadratic endpoint comparison lemma (`\label{lemma:xi}`, Appendix C). -/
theorem lemma_xi {α c ξ : ℝ} (hα : 0 < α) (hξ : ξ ∈ Set.Ioo (-1 : ℝ) 1) :
    min ((α / 2) * (ξ - 1) ^ 2 + c * (ξ - 1)) ((α / 2) * (ξ + 1) ^ 2 + c * (ξ + 1)) ≤
      (α / 2) * (1 - ξ ^ 2) := by
  have hm : (α / 2) * (ξ - 1) ^ 2 + c * (ξ - 1) - (α / 2) * (1 - ξ ^ 2) =
      (ξ - 1) * (α * (ξ + c / α)) := by
    have hne : α ≠ 0 := hα.ne'
    field_simp
    ring
  have hp : (α / 2) * (ξ + 1) ^ 2 + c * (ξ + 1) - (α / 2) * (1 - ξ ^ 2) =
      (ξ + 1) * (α * (ξ + c / α)) := by
    have hne : α ≠ 0 := hα.ne'
    field_simp
    ring
  have h1 : ξ - 1 < 0 := sub_neg.2 hξ.2
  have h2 : 0 < ξ + 1 := by linarith [hξ.1]
  by_cases hsign : 0 ≤ α * (ξ + c / α)
  · refine min_le_of_left_le ?_
    have hnonpos : (ξ - 1) * (α * (ξ + c / α)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1.le hsign
    linarith
  · refine min_le_of_right_le ?_
    have hnonpos : (ξ + 1) * (α * (ξ + c / α)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h2.le (not_le.1 hsign).le
    linarith

/-- Sound square-root difference bound (`\label{lemma:xu}`, Appendix C). -/
theorem lemma_xu {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) :
    Real.sqrt x - Real.sqrt (x + u) ≤ -u / (2 * Real.sqrt (x + u)) := by
  by_cases hxu : x + u = 0
  · have hx0 : x = 0 := by linarith
    have hu0 : u = 0 := by linarith
    simp [hx0, hu0]
  · have hpos : 0 < x + u := lt_of_le_of_ne (add_nonneg hx hu) (Ne.symm hxu)
    have hsqrt_pos : 0 < Real.sqrt (x + u) := Real.sqrt_pos.2 hpos
    have hamgm : 0 ≤ (Real.sqrt (x + u) - Real.sqrt x) ^ 2 := sq_nonneg _
    have hsq1 : Real.sqrt (x + u) ^ 2 = x + u := Real.sq_sqrt hpos.le
    have hsq2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
    have hmul : u ≤ (Real.sqrt (x + u) - Real.sqrt x) * (2 * Real.sqrt (x + u)) := by
      nlinarith
    have hdiv : u / (2 * Real.sqrt (x + u)) ≤ Real.sqrt (x + u) - Real.sqrt x :=
      (div_le_iff₀ (by positivity)).2 hmul
    rw [neg_div]
    linarith

/-- Refutation of the `+1` sign of `\label{lemma:pmbounded}` (`α = -1`, `β = 1`, `x = 0`). -/
theorem not_lemma_pmbounded_plus :
    ¬ ∀ α β x : ℝ, α < 0 →
      (α / 2) * (x + 1) ^ 2 + β * (x + 1) ≤ α / 2 - β ^ 2 / (2 * α) := by
  intro h
  have h0 := h (-1) 1 0 (by norm_num)
  norm_num at h0

/-- Refutation of the `-1` sign of `\label{lemma:pmbounded}` (`α = -1`, `β = 0`, `x = 1`). -/
theorem not_lemma_pmbounded_minus :
    ¬ ∀ α β x : ℝ, α < 0 →
      (α / 2) * (x - 1) ^ 2 + β * (x - 1) ≤ α / 2 - β ^ 2 / (2 * α) := by
  intro h
  have h0 := h (-1) 0 1 (by norm_num)
  norm_num at h0

/-- Refutation of the symmetric `max` form of `\label{lemma:pmbounded}`. -/
theorem not_lemma_pmbounded_max :
    ¬ ∀ α β x : ℝ, α < 0 →
      max ((α / 2) * (x + 1) ^ 2 + β * (x + 1))
        ((α / 2) * (x - 1) ^ 2 + β * (x - 1)) ≤ α / 2 - β ^ 2 / (2 * α) := by
  intro h
  exact not_lemma_pmbounded_plus fun α β x hα ↦ (le_max_left _ _).trans (h α β x hα)

end AppendixDLemmas

section ExtremePointTheorems

private lemma hasGlobalLipGrad_dcpb1_literal {n : ℕ} (p : EuclideanSpace ℝ (Fin n))
    {Qhat : Matrix (Fin n) (Fin n) ℝ} (hQsymm : Qhat.IsSymm) :
    HasGlobalLipGrad (fun z ↦ ⟪p, z⟫_ℝ - (1 / 2 : ℝ) * quadForm Qhat z) (-Qhat) := by
  rw [hasGlobalLipGrad_def]
  intro x z
  have htaylor : ∀ w : EuclideanSpace ℝ (Fin n),
      ⟪p, w⟫_ℝ - (1 / 2 : ℝ) * quadForm Qhat w =
        (⟪p, x⟫_ℝ - (1 / 2 : ℝ) * quadForm Qhat x) +
          ⟪p - WithLp.toLp 2 (Qhat *ᵥ x.ofLp), w - x⟫_ℝ +
          (1 / 2 : ℝ) * quadForm (-Qhat) (w - x) := by
    intro w
    have hq := half_quadForm_taylor_eq hQsymm x w
    have hneg : quadForm (-Qhat) (w - x) = -quadForm Qhat (w - x) := by
      rw [show -Qhat = (-1 : ℝ) • Qhat by simp, quadForm_smul_matrix]; ring
    have hlin : ⟪p, w⟫_ℝ = ⟪p, x⟫_ℝ + ⟪p, w - x⟫_ℝ := by
      rw [← inner_add_right, add_sub_cancel]
    rw [hneg, hlin, inner_sub_left]
    linarith
  have hgrad : gradient (fun w ↦ ⟪p, w⟫_ℝ - (1 / 2 : ℝ) * quadForm Qhat w) x =
      p - WithLp.toLp 2 (Qhat *ᵥ x.ofLp) :=
    (hasGradientAt_of_taylor_quad htaylor).gradient
  rw [hgrad]
  exact le_of_eq (htaylor z)

private lemma dcpb1_literal_surrogateM_eq {n k : ℕ} (p : EuclideanSpace ℝ (Fin n))
    {Qhat : Matrix (Fin n) (Fin n) ℝ} (hQsymm : Qhat.IsSymm) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (B : Finset (Fin n)) (hB : B.card = k)
    (d : EuclideanSpace ℝ (Fin k)) :
    surrogateM (fun z ↦ ⟪p, z⟫_ℝ - (1 / 2 : ℝ) * quadForm Qhat z) dcpbHCoord 0
      (-Qhat) θ x B hB d =
    surrogateM (fun z ↦ ⟪p, z⟫_ℝ) dcpbHCoord
      (fun z ↦ -(1 / 2 : ℝ) * quadForm Qhat z) 0 θ x B hB d := by
  set y : EuclideanSpace ℝ (Fin n) := x + blockLiftVec B hB d
  have hlin_grad : gradient (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪p, z⟫_ℝ) x = p :=
    (hasGradientAt_of_taylor_quad (M := 0) fun z ↦ by
      rw [quadForm_zero_matrix, mul_zero, add_zero, ← inner_add_right, add_sub_cancel]).gradient
  have hhat_grad :
      gradient (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪p, z⟫_ℝ - (1 / 2 : ℝ) * quadForm Qhat z) x =
        p - WithLp.toLp 2 (Qhat *ᵥ x.ofLp) := by
    refine (hasGradientAt_of_taylor_quad (M := -Qhat) fun z ↦ ?_).gradient
    have hq := half_quadForm_taylor_eq hQsymm x z
    have hneg : quadForm (-Qhat) (z - x) = -quadForm Qhat (z - x) := by
      rw [show -Qhat = (-1 : ℝ) • Qhat by simp, quadForm_smul_matrix]; ring
    have hlin : ⟪p, z⟫_ℝ = ⟪p, x⟫_ℝ + ⟪p, z - x⟫_ℝ := by
      rw [← inner_add_right, add_sub_cancel]
    rw [hneg, hlin, inner_sub_left]
    linarith
  have hs1 :
      surrogateS (fun z ↦ ⟪p, z⟫_ℝ) 0 x B hB d + -(1 / 2 : ℝ) * quadForm Qhat y =
        surrogateS (fun z ↦ ⟪p, z⟫_ℝ - (1 / 2 : ℝ) * quadForm Qhat z) (-Qhat) x B hB d + 0 := by
    rw [surrogateS_def, surrogateS_def, hlin_grad, hhat_grad, quadForm_blockSubmatrix,
      quadForm_blockSubmatrix, quadForm_zero_matrix, mul_zero, add_zero]
    have hq := half_quadForm_taylor_eq hQsymm x y
    have hy : y - x = blockLiftVec B hB d := add_sub_cancel_left x _
    have hneg : quadForm (-Qhat) (blockLiftVec B hB d) =
        -quadForm Qhat (blockLiftVec B hB d) := by
      rw [show -Qhat = (-1 : ℝ) • Qhat by simp, quadForm_smul_matrix]; ring
    have hlin : ⟪blockLiftVec B hB d, p⟫_ℝ + ⟪p, x⟫_ℝ = ⟪p, y⟫_ℝ := by
      have hc : ⟪blockLiftVec B hB d, p⟫_ℝ = ⟪p, blockLiftVec B hB d⟫_ℝ := real_inner_comm _ _
      rw [hc, add_comm, ← inner_add_right]
    have hq_comm : ⟪blockLiftVec B hB d, WithLp.toLp 2 (Qhat *ᵥ x.ofLp)⟫_ℝ =
        ⟪WithLp.toLp 2 (Qhat *ᵥ x.ofLp), blockLiftVec B hB d⟫_ℝ := real_inner_comm _ _
    rw [hy] at hq
    rw [inner_sub_right, hq_comm, hneg]
    linarith
  rw [surrogateM_def, surrogateM_def]
  change _ + sepFun dcpbHCoord y + ((0 : ℝ) : EReal) + _ =
    _ + sepFun dcpbHCoord y + ((-(1 / 2 : ℝ) * quadForm Qhat y : ℝ) : EReal) + _
  by_cases htop : sepFun dcpbHCoord y = ⊤
  · rw [htop, EReal.coe_add_top, EReal.top_add_coe, EReal.top_add_coe,
      EReal.coe_add_top, EReal.top_add_coe, EReal.top_add_coe]
  · have hbot : sepFun dcpbHCoord y ≠ ⊥ :=
      sepFun_ne_bot (fun _ t ↦ by rw [dcpbHCoord_def]; exact boxIndicatorCoord_ne_bot t) y
    rw [← EReal.coe_toReal htop hbot]
    norm_cast
    linarith

private lemma isCWSPoint_dcpb1_literal_iff {n k : ℕ} (p : EuclideanSpace ℝ (Fin n))
    {Qhat : Matrix (Fin n) (Fin n) ℝ} (hQsymm : Qhat.IsSymm) (c θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsCWSPoint (fun z ↦ ⟪p, z⟫_ℝ - (1 / 2 : ℝ) * quadForm Qhat z) dcpbHCoord 0
        (linearSumConstraint c) (-Qhat) θ k x ↔
      IsCWSPoint (fun z ↦ ⟪p, z⟫_ℝ) dcpbHCoord
        (fun z ↦ -(1 / 2 : ℝ) * quadForm Qhat z) (linearSumConstraint c) 0 θ k x := by
  simp only [isCWSPoint_def]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun B hB d hd ↦ ?_⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun B hB d hd ↦ ?_⟩⟩
  · have h0 := h3 B hB d hd
    rwa [dcpb1_literal_surrogateM_eq p hQsymm θ x B hB 0,
      dcpb1_literal_surrogateM_eq p hQsymm θ x B hB d] at h0
  · have h0 := h3 B hB d hd
    rwa [← dcpb1_literal_surrogateM_eq p hQsymm θ x B hB 0,
      ← dcpb1_literal_surrogateM_eq p hQsymm θ x B hB d] at h0

private lemma zero_barQ_cws :
    let p : EuclideanSpace ℝ (Fin 3) := 0
    let Qhat : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    IsCWSPoint (fun x ↦ ⟪p, x⟫_ℝ) dcpbHCoord
      (fun x ↦ -(1 / 2 : ℝ) * quadForm Qhat x) (linearSumConstraint 1) 0 2 2 (basisVec 0) := by
  intro p Qhat
  rw [isCWSPoint_def]
  refine ⟨?_, ?_, fun B hB d hd ↦ ?_⟩
  · rw [mem_feasibleSet_linearSumConstraint_iff]
    simp
  · rw [sepFun_dcpbHCoord_ne_top_iff]
    intro i; fin_cases i <;> norm_num
  · rw [surrogateM_zero, surrogateM_def, objectiveFun_def]
    set y : EuclideanSpace ℝ (Fin 3) := basisVec 0 + blockLiftVec B hB d
    by_cases htop : sepFun dcpbHCoord y = ⊤
    · rw [htop, EReal.coe_add_top, EReal.top_add_coe, EReal.top_add_coe]
      exact le_top
    · have hsep_x : sepFun dcpbHCoord (basisVec (0 : Fin 3)) = 0 := by
        rw [sepFun_def]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [dcpbHCoord_def, boxIndicatorCoord_of_mem] <;>
          [fin_cases i <;> norm_num; fin_cases i <;> norm_num]
      have hsep_y : sepFun dcpbHCoord y = 0 := by
        have hmem := sepFun_dcpbHCoord_ne_top_iff.1 htop
        rw [sepFun_def]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [dcpbHCoord_def, boxIndicatorCoord_of_mem (hmem i).1 (hmem i).2]
      have hy0_le : y.ofLp 0 ≤ 1 := (sepFun_dcpbHCoord_ne_top_iff.1 htop 0).2
      have hlift0_nonpos : (blockLiftVec B hB d).ofLp 0 ≤ 0 := by
        have h0 : y.ofLp 0 = 1 + (blockLiftVec B hB d).ofLp 0 := by simp [y]
        linarith
      have hxnorm : ‖basisVec (0 : Fin 3)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp
      have hynorm : ‖y‖ ^ 2 = 1 + 2 * (blockLiftVec B hB d).ofLp 0 + ‖d‖ ^ 2 := by
        dsimp [y]
        rw [norm_add_sq_real, hxnorm, basisVec_inner, norm_sq_blockLiftVec]
      have hsurr : surrogateS (fun x ↦ ⟪p, x⟫_ℝ) 0 (basisVec 0) B hB d = 0 := by
        rw [surrogateS_def, quadForm_blockSubmatrix, quadForm_zero_matrix]
        simp [p]
      have hgx : -(1 / 2 : ℝ) * quadForm Qhat (basisVec 0) = -1 := by
        rw [show Qhat = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) from rfl,
          quadForm_smul_matrix, quadForm_one, hxnorm]
        ring
      have hgy : -(1 / 2 : ℝ) * quadForm Qhat y + (2 / 2 : ℝ) * ‖d‖ ^ 2 =
          -1 - 2 * (blockLiftVec B hB d).ofLp 0 := by
        rw [show Qhat = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) from rfl,
          quadForm_smul_matrix, quadForm_one, hynorm]
        ring
      rw [hsep_x, hsep_y, hsurr, add_zero, add_zero]
      simp only [p, inner_zero_left, EReal.coe_zero, zero_add]
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith

/-- Binary feasibility of the linear sum constraint `∑ x_r = c`: there exists a binary vector
`b ∈ {-1, +1}^n` satisfying `b ∈ feasibleSet (linearSumConstraint c)`. -/
def IsBinaryFeasible (n : ℕ) (c : ℝ) : Prop :=
  ∃ b : EuclideanSpace ℝ (Fin n),
    (∀ i : Fin n, b.ofLp i = -1 ∨ b.ofLp i = 1) ∧
      b ∈ feasibleSet (linearSumConstraint c)

/-- Definitional unfolding of `IsBinaryFeasible`. -/
theorem isBinaryFeasible_def (n : ℕ) (c : ℝ) :
    IsBinaryFeasible n c ↔
      ∃ b : EuclideanSpace ℝ (Fin n),
        (∀ i : Fin n, b.ofLp i = -1 ∨ b.ofLp i = 1) ∧
          b ∈ feasibleSet (linearSumConstraint c) := by
  rw [IsBinaryFeasible]

/-- Parity lemma under binary feasibility: if `∑ x_r = c` is binary-feasible and `x ∈ [-1, 1]^n`
satisfies `∑ x_r = c` with an interior coordinate `x_i ∈ (-1, 1)`, then there exists a distinct
coordinate `j ≠ i` with `x_j ∈ (-1, 1)`. -/
theorem exists_ne_mem_Ioo_of_binaryFeasible {n : ℕ} {c : ℝ} (hfeas : IsBinaryFeasible n c)
    {x : EuclideanSpace ℝ (Fin n)} (hbox : ∀ r : Fin n, -1 ≤ x.ofLp r ∧ x.ofLp r ≤ 1)
    (hsum : x ∈ feasibleSet (linearSumConstraint c)) {i : Fin n}
    (hi : x.ofLp i ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃ j : Fin n, j ≠ i ∧ x.ofLp j ∈ Set.Ioo (-1 : ℝ) 1 := by
  classical
  by_contra hnone
  push Not at hnone
  have hx_bin : ∀ r : Fin n, r ≠ i → x.ofLp r = -1 ∨ x.ofLp r = 1 := by
    intro r hri
    have hnot : ¬ (-1 < x.ofLp r ∧ x.ofLp r < 1) := hnone r hri
    have hbr := hbox r
    by_cases hlt : -1 < x.ofLp r
    · right
      have hge : 1 ≤ x.ofLp r := by
        by_contra h1
        exact hnot ⟨hlt, lt_of_not_ge h1⟩
      linarith [hbr.2]
    · left
      linarith [hbr.1, le_of_not_gt hlt]
  obtain ⟨b, hb_bin, hb_sum⟩ := isBinaryFeasible_def n c |>.1 hfeas
  have hx_eq : ∑ r : Fin n, x.ofLp r = c := mem_feasibleSet_linearSumConstraint_iff.1 hsum
  have hb_eq : ∑ r : Fin n, b.ofLp r = c := mem_feasibleSet_linearSumConstraint_iff.1 hb_sum
  let s : Fin n → ℤ := fun r ↦ if b.ofLp r = 1 then 1 else 0
  let t : Fin n → ℤ := fun r ↦ if x.ofLp r = 1 then 1 else 0
  have hbs : ∀ r : Fin n, b.ofLp r = 2 * (s r : ℝ) - 1 := by
    intro r
    rcases hb_bin r with hr | hr <;> simp [s, hr] <;> norm_num
  have hxt : ∀ r : Fin n, r ≠ i → x.ofLp r = 2 * (t r : ℝ) - 1 := by
    intro r hri
    rcases hx_bin r hri with hr | hr <;> simp [t, hr] <;> norm_num
  have hsum_eq : ∑ r : Fin n, x.ofLp r = ∑ r : Fin n, b.ofLp r := hx_eq.trans hb_eq.symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum_eq
  let K : ℤ := s i + ∑ r ∈ Finset.univ.erase i, (s r - t r)
  have hdiff_sum :
      ∑ r ∈ Finset.univ.erase i, (b.ofLp r - x.ofLp r) =
        2 * ((∑ r ∈ Finset.univ.erase i, (s r - t r) : ℤ) : ℝ) := by
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hri : r ≠ i := (Finset.mem_erase.1 hr).1
    rw [hbs r, hxt r hri, Int.cast_sub]
    ring
  have hxi_eq : x.ofLp i = 2 * (K : ℝ) - 1 := by
    have hsub : x.ofLp i = b.ofLp i + ∑ r ∈ Finset.univ.erase i, (b.ofLp r - x.ofLp r) := by
      rw [Finset.sum_sub_distrib]
      linarith
    rw [hsub, hbs i, hdiff_sum]
    simp only [K, Int.cast_add]
    ring
  have hK_pos : (0 : ℤ) < K := by
    have h0 : (0 : ℝ) < (K : ℝ) := by linarith [hi.1, hxi_eq]
    exact_mod_cast h0
  have hK_lt : K < 1 := by
    have h1 : (K : ℝ) < (1 : ℝ) := by linarith [hi.2, hxi_eq]
    exact_mod_cast h1
  omega

private lemma sepFun_dcpbHCoord_eq_zero_of_box {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hbox : ∀ r : Fin n, -1 ≤ x.ofLp r ∧ x.ofLp r ≤ 1) :
    sepFun dcpbHCoord x = 0 := by
  rw [sepFun_def]
  exact Finset.sum_eq_zero fun r _ ↦ by
    rw [dcpbHCoord_def, boxIndicatorCoord_of_mem (hbox r).1 (hbox r).2]

private lemma exists_block_pair {n k : ℕ} (hk : 1 < k) (hkn : k ≤ n)
    {i j : Fin n} (hij : i ≠ j) :
    ∃ B : Finset (Fin n), B.card = k ∧ i ∈ B ∧ j ∈ B := by
  classical
  let P : Finset (Fin n) := {i, j}
  have hPcard : P.card = 2 := Finset.card_pair hij
  let S : Finset (Fin n) := Finset.univ \ P
  have hScard : S.card = n - 2 := by
    simp [S, Finset.card_sdiff, hPcard]
  have hle : k - 2 ≤ S.card := by omega
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hle
  refine ⟨P ∪ T, ?_, ?_, ?_⟩
  · have hdisj : Disjoint P T :=
      Disjoint.mono_right hTS (Finset.disjoint_sdiff)
    rw [Finset.card_union_of_disjoint hdisj, hPcard, hTcard]
    omega
  · exact Finset.mem_union_left T (by simp [P])
  · exact Finset.mem_union_left T (by simp [P])

private lemma pairDir_apply {n : ℕ} {i j : Fin n} (hij : i ≠ j) (η : ℝ) (r : Fin n) :
    (η • (basisVec i - basisVec j)).ofLp r =
      if r = i then η else if r = j then -η else 0 := by
  simp only [PiLp.smul_apply, PiLp.sub_apply, basisVec_apply, smul_eq_mul]
  by_cases hri : r = i
  · subst hri
    simp [hij]
  · by_cases hrj : r = j
    · subst hrj
      simp [hij.symm]
    · simp [hri, hrj]

private lemma blockLiftVec_blockRestrVec_pairDir {n k : ℕ} {B : Finset (Fin n)} (hB : B.card = k)
    {i j : Fin n} (hij : i ≠ j) (hiB : i ∈ B) (hjB : j ∈ B) (η : ℝ) :
    blockLiftVec B hB (blockRestrVec B hB (η • (basisVec i - basisVec j))) =
      η • (basisVec i - basisVec j) := by
  ext r
  rw [blockLiftVec_blockRestrVec_apply]
  by_cases hr : r ∈ B
  · simp [hr]
  · have hri : r ≠ i := fun h ↦ hr (h ▸ hiB)
    have hrj : r ≠ j := fun h ↦ hr (h ▸ hjB)
    simp [hr, pairDir_apply hij η r, hri, hrj]

private lemma norm_sq_pairDir {n : ℕ} {i j : Fin n} (hij : i ≠ j) (η : ℝ) :
    ‖η • (basisVec i - basisVec j)‖ ^ 2 = 2 * η ^ 2 := by
  have hi_norm : ‖basisVec i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single i]
    · simp
    · intro r _ hri; simp [hri]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hj_norm : ‖basisVec j‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single j]
    · simp
    · intro r _ hrj; simp [hrj]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hinner : ⟪basisVec i, basisVec j⟫_ℝ = 0 := by
    rw [basisVec_inner, basisVec_apply]
    simp [hij]
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_sq_real, hi_norm, hj_norm, hinner]
  ring

private lemma norm_sq_blockRestrVec_pairDir {n k : ℕ} {B : Finset (Fin n)} (hB : B.card = k)
    {i j : Fin n} (hij : i ≠ j) (hiB : i ∈ B) (hjB : j ∈ B) (η : ℝ) :
    ‖blockRestrVec B hB (η • (basisVec i - basisVec j))‖ ^ 2 = 2 * η ^ 2 := by
  rw [← norm_sq_blockLiftVec B hB, blockLiftVec_blockRestrVec_pairDir hB hij hiB hjB η,
    norm_sq_pairDir hij η]

private lemma add_pairDir_mem_linearSumConstraint {n : ℕ} {c : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ feasibleSet (linearSumConstraint c))
    {i j : Fin n} (hij : i ≠ j) (η : ℝ) :
    x + η • (basisVec i - basisVec j) ∈ feasibleSet (linearSumConstraint c) := by
  rw [mem_feasibleSet_linearSumConstraint_iff] at hx ⊢
  have hsum_dir : ∑ r : Fin n, (η • (basisVec i - basisVec j)).ofLp r = 0 := by
    have hsplit : ∑ r : Fin n, (η • (basisVec i - basisVec j)).ofLp r =
        (η • (basisVec i - basisVec j)).ofLp i + (η • (basisVec i - basisVec j)).ofLp j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
      have hrest : ∑ r ∈ (Finset.univ.erase i).erase j,
          (η • (basisVec i - basisVec j)).ofLp r = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hrj : r ≠ j := (Finset.mem_erase.1 hr).1
        have hri : r ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hr).2).1
        simp [pairDir_apply hij η r, hri, hrj]
      rw [hrest, add_zero]
    rw [hsplit, pairDir_apply hij η i, pairDir_apply hij η j]
    simp [hij.symm]
  calc ∑ r : Fin n, (x + η • (basisVec i - basisVec j)).ofLp r
      = ∑ r : Fin n, x.ofLp r + ∑ r : Fin n, (η • (basisVec i - basisVec j)).ofLp r := by
        simp [Finset.sum_add_distrib]
    _ = c := by rw [hx, hsum_dir, add_zero]

private lemma add_pairDir_box_feasible {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hbox : ∀ r : Fin n, -1 ≤ x.ofLp r ∧ x.ofLp r ≤ 1)
    {i j : Fin n} (hij : i ≠ j) {η : ℝ}
    (hlo : -min (1 + x.ofLp i) (1 - x.ofLp j) ≤ η)
    (hhi : η ≤ min (1 - x.ofLp i) (1 + x.ofLp j)) :
    ∀ r : Fin n, -1 ≤ (x + η • (basisVec i - basisVec j)).ofLp r ∧
      (x + η • (basisVec i - basisVec j)).ofLp r ≤ 1 := by
  intro r
  simp only [PiLp.add_apply, pairDir_apply hij η r]
  by_cases hri : r = i
  · subst hri
    simp only [↓reduceIte]
    have h1 : -(1 + x.ofLp r) ≤ η := le_trans (neg_le_neg (min_le_left _ _)) hlo
    have h2 : η ≤ 1 - x.ofLp r := le_trans hhi (min_le_left _ _)
    constructor <;> linarith
  · by_cases hrj : r = j
    · subst hrj
      simp only [hri, ↓reduceIte]
      have h1 : -(1 - x.ofLp r) ≤ η := le_trans (neg_le_neg (min_le_right _ _)) hlo
      have h2 : η ≤ 1 + x.ofLp r := le_trans hhi (min_le_right _ _)
      constructor <;> linarith
    · simp only [hri, hrj, ↓reduceIte, add_zero]
      exact hbox r

private lemma quadForm_pairDir {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hMsymm : M.IsSymm)
    {i j : Fin n} (hij : i ≠ j) (η : ℝ) :
    quadForm M (η • (basisVec i - basisVec j)) = (M i i + M j j - 2 * M i j) * η ^ 2 := by
  set v : EuclideanSpace ℝ (Fin n) := η • (basisVec i - basisVec j)
  have hmul : ∀ r : Fin n, (M *ᵥ v.ofLp) r = η * (M r i - M r j) := by
    intro r
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∑ s ∈ (Finset.univ.erase i).erase j, M r s * v.ofLp s = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hsj : s ≠ j := (Finset.mem_erase.1 hs).1
      have hsi : s ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hs).2).1
      simp [v, pairDir_apply hij η s, hsi, hsj]
    rw [hrest, add_zero]
    simp [v, pairDir_apply hij η i, pairDir_apply hij η j, hij.symm]
    ring
  rw [quadForm_def]
  simp only [dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
  have hrest : ∑ r ∈ (Finset.univ.erase i).erase j, v.ofLp r * (M *ᵥ v.ofLp) r = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrj : r ≠ j := (Finset.mem_erase.1 hr).1
    have hri : r ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hr).2).1
    simp [v, pairDir_apply hij η r, hri, hrj]
  rw [hrest, add_zero, hmul i, hmul j]
  have hsym : M j i = M i j := by
    have h := congr_fun (congr_fun hMsymm.eq i) j
    simpa [Matrix.transpose_apply] using h
  simp [v, pairDir_apply hij η i, pairDir_apply hij η j, hij.symm, hsym]
  ring

private lemma norm_sq_le_card_of_box {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hbox : ∀ r : Fin n, -1 ≤ x.ofLp r ∧ x.ofLp r ≤ 1) :
    ‖x‖ ^ 2 ≤ (n : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ r : Fin n, x.ofLp r ^ 2
      ≤ ∑ _r : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have hr := hbox r
        nlinarith
    _ = (n : ℝ) := by simp

/-- Every coordinate-wise stationary point of DCPB1 under binary feasibility and strict
off-diagonal negative curvature of `barQ = -Qhat + θ I_n` lies on the binary cube `{-1, +1}^n`.
-/
theorem theo_extreme_bin {n k : ℕ} (hk : 1 < k) (hkn : k ≤ n)
    (p : EuclideanSpace ℝ (Fin n)) {Qhat : Matrix (Fin n) (Fin n) ℝ} (hQsymm : Qhat.IsSymm)
    {c : ℝ} (hfeas : IsBinaryFeasible n c) (θ : ℝ)
    (hcurv : let barQ : Matrix (Fin n) (Fin n) ℝ := -Qhat + θ • 1
      ∀ i j : Fin n, i ≠ j → barQ i i + barQ j j - 2 * barQ i j < 0)
    {xddot : EuclideanSpace ℝ (Fin n)}
    (hcws : IsCWSPoint (fun x ↦ ⟪p, x⟫_ℝ) dcpbHCoord
      (fun x ↦ -(1 / 2 : ℝ) * quadForm Qhat x) (linearSumConstraint c) 0 θ k xddot) :
    ∀ r : Fin n, |xddot.ofLp r| = 1 := by
  obtain ⟨hx_sum, hx_ntop, hmin⟩ := (isCWSPoint_def _ _ _ _ _ _ _ _).1 hcws
  have hx_box : ∀ r : Fin n, -1 ≤ xddot.ofLp r ∧ xddot.ofLp r ≤ 1 :=
    sepFun_dcpbHCoord_ne_top_iff.1 hx_ntop
  intro i
  by_contra hne
  have hi_le : |xddot.ofLp i| ≤ 1 := abs_le.2 (hx_box i)
  have hi_lt : |xddot.ofLp i| < 1 := lt_of_le_of_ne hi_le hne
  have hi_ioo : xddot.ofLp i ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.1 hi_lt
  obtain ⟨j, hji, hj_ioo⟩ := exists_ne_mem_Ioo_of_binaryFeasible hfeas hx_box hx_sum hi_ioo
  have hij : i ≠ j := hji.symm
  obtain ⟨B, hB, hiB, hjB⟩ := exists_block_pair hk hkn hij
  let barQ : Matrix (Fin n) (Fin n) ℝ := -Qhat + θ • 1
  have hbarQ_symm : barQ.IsSymm := by
    ext a b
    have hq : Qhat b a = Qhat a b := by
      have h := congr_fun (congr_fun hQsymm.eq a) b
      simpa [Matrix.transpose_apply] using h
    by_cases hab : a = b
    · subst hab; simp [barQ]
    · simp [barQ, hab, Ne.symm hab, hq]
  set α : ℝ := barQ i i + barQ j j - 2 * barQ i j
  have hα : α < 0 := hcurv i j hij
  let g : EuclideanSpace ℝ (Fin n) := p - WithLp.toLp 2 (Qhat *ᵥ xddot.ofLp)
  set β : ℝ := ⟪g, basisVec i - basisVec j⟫_ℝ
  have hlin_grad : gradient (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪p, z⟫_ℝ) xddot = p :=
    (hasGradientAt_of_taylor_quad (M := 0) fun z ↦ by
      rw [quadForm_zero_matrix, mul_zero, add_zero, ← inner_add_right, add_sub_cancel]).gradient
  have hsep_x : sepFun dcpbHCoord xddot = 0 := sepFun_dcpbHCoord_eq_zero_of_box hx_box
  have hquad_ineq : ∀ η : ℝ,
      -min (1 + xddot.ofLp i) (1 - xddot.ofLp j) ≤ η →
      η ≤ min (1 - xddot.ofLp i) (1 + xddot.ofLp j) →
      0 ≤ η * β + (1 / 2 : ℝ) * α * η ^ 2 := by
    intro η hlo hhi
    set v : EuclideanSpace ℝ (Fin n) := η • (basisVec i - basisVec j)
    set d : EuclideanSpace ℝ (Fin k) := blockRestrVec B hB v
    have hlift : blockLiftVec B hB d = v :=
      blockLiftVec_blockRestrVec_pairDir hB hij hiB hjB η
    have hfeas_y : xddot + blockLiftVec B hB d ∈ feasibleSet (linearSumConstraint c) := by
      rw [hlift]
      exact add_pairDir_mem_linearSumConstraint hx_sum hij η
    have hbox_y : ∀ r : Fin n, -1 ≤ (xddot + v).ofLp r ∧ (xddot + v).ofLp r ≤ 1 :=
      add_pairDir_box_feasible hx_box hij hlo hhi
    have hsep_y : sepFun dcpbHCoord (xddot + v) = 0 := sepFun_dcpbHCoord_eq_zero_of_box hbox_y
    have hopt := hmin B hB d hfeas_y
    rw [surrogateM_zero, surrogateM_def, objectiveFun_def, hlift, hsep_x, hsep_y,
      add_zero, add_zero] at hopt
    rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hopt
    have hsurr : surrogateS (fun z ↦ ⟪p, z⟫_ℝ) 0 xddot B hB d = ⟪p, xddot⟫_ℝ + ⟪p, v⟫_ℝ := by
      rw [surrogateS_def, hlift, hlin_grad, quadForm_blockSubmatrix, quadForm_zero_matrix,
        mul_zero, add_zero, real_inner_comm v p]
    have htaylor := half_quadForm_taylor_eq hQsymm xddot (xddot + v)
    rw [add_sub_cancel_left] at htaylor
    have hd_norm : ‖d‖ ^ 2 = ‖v‖ ^ 2 := (norm_sq_blockLiftVec B hB d).symm.trans (by rw [hlift])
    have hbarQ_v : quadForm barQ v = -quadForm Qhat v + θ * ‖v‖ ^ 2 := by
      rw [show barQ = (-1 : ℝ) • Qhat + θ • (1 : Matrix (Fin n) (Fin n) ℝ) by
        simp [barQ], quadForm_add_matrix, quadForm_smul_matrix, quadForm_smul_matrix, quadForm_one]
      ring
    have hbarQ_val : quadForm barQ v = α * η ^ 2 := quadForm_pairDir hbarQ_symm hij η
    have hgv : ⟪g, v⟫_ℝ = η * β := by
      simp only [v, β, real_inner_smul_right]
    have hinner_diff : ⟪p, v⟫_ℝ - ⟪WithLp.toLp 2 (Qhat *ᵥ xddot.ofLp), v⟫_ℝ = ⟪g, v⟫_ℝ := by
      rw [← inner_sub_left]
    rw [hsurr, hd_norm] at hopt
    linarith
  set δ : ℝ := min (min (1 + xddot.ofLp i) (1 - xddot.ofLp j))
    (min (1 - xddot.ofLp i) (1 + xddot.ofLp j))
  have hδ_pos : 0 < δ := by
    have h1 : 0 < 1 + xddot.ofLp i := by linarith [hi_ioo.1]
    have h2 : 0 < 1 - xddot.ofLp j := by linarith [hj_ioo.2]
    have h3 : 0 < 1 - xddot.ofLp i := by linarith [hi_ioo.2]
    have h4 : 0 < 1 + xddot.ofLp j := by linarith [hj_ioo.1]
    exact lt_min (lt_min h1 h2) (lt_min h3 h4)
  have hpos := hquad_ineq δ
    (le_trans (neg_nonpos.2 (le_trans hδ_pos.le (min_le_left _ _))) hδ_pos.le)
    (min_le_right _ _)
  have hneg := hquad_ineq (-δ)
    (neg_le_neg (min_le_left _ _))
    (le_trans (neg_nonpos.2 hδ_pos.le) (le_trans hδ_pos.le (min_le_right _ _)))
  have hsum_nonneg : 0 ≤ α * δ ^ 2 := by nlinarith
  have hprod_neg : α * δ ^ 2 < 0 := mul_neg_of_neg_of_pos hα (sq_pos_of_pos hδ_pos)
  linarith

/-- Literal `fhat` split form of `theo_extreme_bin`. -/
theorem theo_extreme_bin_literal {n k : ℕ} (hk : 1 < k) (hkn : k ≤ n)
    (p : EuclideanSpace ℝ (Fin n)) {Qhat : Matrix (Fin n) (Fin n) ℝ} (hQsymm : Qhat.IsSymm)
    {c : ℝ} (hfeas : IsBinaryFeasible n c) (θ : ℝ)
    (hcurv : let barQ : Matrix (Fin n) (Fin n) ℝ := -Qhat + θ • 1
      ∀ i j : Fin n, i ≠ j → barQ i i + barQ j j - 2 * barQ i j < 0)
    {xddot : EuclideanSpace ℝ (Fin n)}
    (hcws : IsCWSPoint (fun x ↦ ⟪p, x⟫_ℝ - (1 / 2 : ℝ) * quadForm Qhat x) dcpbHCoord 0
      (linearSumConstraint c) (-Qhat) θ k xddot) :
    ∀ r : Fin n, |xddot.ofLp r| = 1 :=
  theo_extreme_bin hk hkn p hQsymm hfeas θ hcurv
    ((isCWSPoint_dcpb1_literal_iff p hQsymm c θ xddot).1 hcws)

/-- Non-vacuity witness for `theo_extreme_bin` and `theo_extreme_bin_literal`: `n = 4`, `k = 2`,
`c = 0`, `p = 0`, `Qhat = 2 • 1`, `θ = 1`, and `xddot = (1, 1, -1, -1)` satisfy all standing and
local hypotheses jointly. -/
theorem theo_extreme_bin_nonvacuity :
    let p : EuclideanSpace ℝ (Fin 4) := 0
    let Qhat : Matrix (Fin 4) (Fin 4) ℝ := (2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
    let θ : ℝ := 1
    let barQ : Matrix (Fin 4) (Fin 4) ℝ := -Qhat + θ • (1 : Matrix (Fin 4) (Fin 4) ℝ)
    let fhat : EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun x ↦ ⟪p, x⟫_ℝ - (1 / 2 : ℝ) * quadForm Qhat x
    let xddot : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (![1, 1, -1, -1] : Fin 4 → ℝ)
    1 < (2 : ℕ) ∧ (2 : ℕ) ≤ 4 ∧ 0 < θ ∧
      Qhat.IsSymm ∧
      (∀ x : EuclideanSpace ℝ (Fin 4), x ≠ 0 → 0 < quadForm Qhat x) ∧
      IsBinaryFeasible 4 0 ∧
      (∀ i j : Fin 4, i ≠ j → barQ i i + barQ j j - 2 * barQ i j < 0) ∧
      IsStructuredProblem (fun x ↦ ⟪p, x⟫_ℝ) dcpbHCoord
        (fun x ↦ -(1 / 2 : ℝ) * quadForm Qhat x) (linearSumConstraint 0) 0 ∧
      IsCWSPoint (fun x ↦ ⟪p, x⟫_ℝ) dcpbHCoord
        (fun x ↦ -(1 / 2 : ℝ) * quadForm Qhat x) (linearSumConstraint 0) 0 θ 2 xddot ∧
      IsCWSPoint fhat dcpbHCoord 0 (linearSumConstraint 0) (-Qhat) θ 2 xddot ∧
      (∀ r : Fin 4, |xddot.ofLp r| = 1) := by
  intro p Qhat θ barQ fhat xddot
  have hsymm : Qhat.IsSymm := by
    ext i j; simp [Qhat, Matrix.one_apply, eq_comm]
  have hpd : ∀ x : EuclideanSpace ℝ (Fin 4), x ≠ 0 → 0 < quadForm Qhat x := by
    intro x hx
    rw [show Qhat = (2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) from rfl,
      quadForm_smul_matrix, quadForm_one]
    have hnorm : 0 < ‖x‖ := norm_pos_iff.2 hx
    nlinarith
  have hpsd : ∀ x : EuclideanSpace ℝ (Fin 4), 0 ≤ quadForm Qhat x := by
    intro x
    rw [show Qhat = (2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) from rfl,
      quadForm_smul_matrix, quadForm_one]
    positivity
  have hx_bin : ∀ r : Fin 4, xddot.ofLp r = -1 ∨ xddot.ofLp r = 1 := by
    intro r; fin_cases r <;> simp [xddot]
  have hx_sum : xddot ∈ feasibleSet (linearSumConstraint 0) := by
    rw [mem_feasibleSet_linearSumConstraint_iff, Fin.sum_univ_four]
    simp [xddot]
  have hfeas : IsBinaryFeasible 4 0 :=
    (isBinaryFeasible_def 4 0).2 ⟨xddot, hx_bin, hx_sum⟩
  have hbarQ : barQ = -(1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [barQ, Qhat, θ, h]
    norm_num
  have hcurv : ∀ i j : Fin 4, i ≠ j → barQ i i + barQ j j - 2 * barQ i j < 0 := by
    intro i j hij
    rw [hbarQ]
    simp [hij]
  have hprob : IsStructuredProblem (fun x ↦ ⟪p, x⟫_ℝ) dcpbHCoord
      (fun x ↦ -(1 / 2 : ℝ) * quadForm Qhat x) (linearSumConstraint 0) 0 :=
    dcpb1_isStructuredProblem p Qhat hsymm hpsd 0
  have hx_box : ∀ r : Fin 4, -1 ≤ xddot.ofLp r ∧ xddot.ofLp r ≤ 1 :=
    (mem_binaryCube_iff_box_norm_sq.1 hx_bin).1
  have hx_norm_sq : ‖xddot‖ ^ 2 = (4 : ℝ) :=
    (mem_binaryCube_iff_box_norm_sq.1 hx_bin).2
  have hcws1 : IsCWSPoint (fun x ↦ ⟪p, x⟫_ℝ) dcpbHCoord
      (fun x ↦ -(1 / 2 : ℝ) * quadForm Qhat x) (linearSumConstraint 0) 0 θ 2 xddot := by
    rw [isCWSPoint_def]
    refine ⟨hx_sum, sepFun_dcpbHCoord_ne_top_iff.2 hx_box, fun B hB d _ ↦ ?_⟩
    rw [surrogateM_zero, surrogateM_def, objectiveFun_def]
    set y : EuclideanSpace ℝ (Fin 4) := xddot + blockLiftVec B hB d
    by_cases htop : sepFun dcpbHCoord y = ⊤
    · rw [htop, EReal.coe_add_top, EReal.top_add_coe, EReal.top_add_coe]
      exact le_top
    · have hy_box : ∀ r : Fin 4, -1 ≤ y.ofLp r ∧ y.ofLp r ≤ 1 :=
        sepFun_dcpbHCoord_ne_top_iff.1 htop
      have hsep_x : sepFun dcpbHCoord xddot = 0 := sepFun_dcpbHCoord_eq_zero_of_box hx_box
      have hsep_y : sepFun dcpbHCoord y = 0 := sepFun_dcpbHCoord_eq_zero_of_box hy_box
      have hy_norm_sq : ‖y‖ ^ 2 ≤ (4 : ℝ) := by
        simpa using norm_sq_le_card_of_box hy_box
      have hsurr : surrogateS (fun x ↦ ⟪p, x⟫_ℝ) 0 xddot B hB d = 0 := by
        rw [surrogateS_def, quadForm_blockSubmatrix, quadForm_zero_matrix]
        simp [p]
      have hgx : -(1 / 2 : ℝ) * quadForm Qhat xddot = -4 := by
        rw [show Qhat = (2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) from rfl,
          quadForm_smul_matrix, quadForm_one, hx_norm_sq]
        ring
      have hgy : -(1 / 2 : ℝ) * quadForm Qhat y = -‖y‖ ^ 2 := by
        rw [show Qhat = (2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) from rfl,
          quadForm_smul_matrix, quadForm_one]
        ring
      have hprox : 0 ≤ (θ / 2 : ℝ) * ‖d‖ ^ 2 := by dsimp [θ]; positivity
      rw [hsep_x, hsep_y, hsurr, add_zero, add_zero]
      simp only [p, inner_zero_left, EReal.coe_zero, zero_add]
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  have hcws2 : IsCWSPoint fhat dcpbHCoord 0 (linearSumConstraint 0) (-Qhat) θ 2 xddot :=
    (isCWSPoint_dcpb1_literal_iff p hsymm 0 θ xddot).2 hcws1
  have habs : ∀ r : Fin 4, |xddot.ofLp r| = 1 := fun r ↦ by
    rcases hx_bin r with hr | hr <;> rw [hr] <;> norm_num
  exact ⟨by norm_num, by norm_num, by norm_num, hsymm, hpd, hfeas, hcurv, hprob, hcws1, hcws2,
    habs⟩

/-- Boundary sharpness witness for `theo_extreme_bin`: under binary feasibility (`n = 3`, `k = 2`,
`c = 1`, witnessed by `(1, 1, -1)`), weakening strict negative curvature `< 0` to nonpositive
curvature `≤ 0` (`p = 0`, `Qhat = 2 • 1`, `θ = 2`, `barQ = 0`) admits a CWS-point
`xddot = basisVec 0` (for both splits) with `|xddot.ofLp 1| = 0 ≠ 1`. -/
theorem theo_extreme_bin_boundary_sharpness :
    let p : EuclideanSpace ℝ (Fin 3) := 0
    let Qhat : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let θ : ℝ := 2
    let barQ : Matrix (Fin 3) (Fin 3) ℝ := -Qhat + θ • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let fhat : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun x ↦ ⟪p, x⟫_ℝ - (1 / 2 : ℝ) * quadForm Qhat x
    let xddot : EuclideanSpace ℝ (Fin 3) := basisVec 0
    IsBinaryFeasible 3 1 ∧
      Qhat.IsSymm ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → 0 < quadForm Qhat x) ∧
      barQ = 0 ∧
      (∀ i j : Fin 3, barQ i i + barQ j j - 2 * barQ i j ≤ 0) ∧
      IsStructuredProblem (fun x ↦ ⟪p, x⟫_ℝ) dcpbHCoord
        (fun x ↦ -(1 / 2 : ℝ) * quadForm Qhat x) (linearSumConstraint 1) 0 ∧
      IsCWSPoint (fun x ↦ ⟪p, x⟫_ℝ) dcpbHCoord
        (fun x ↦ -(1 / 2 : ℝ) * quadForm Qhat x) (linearSumConstraint 1) 0 θ 2 xddot ∧
      HasGlobalLipGrad fhat (-Qhat) ∧
      IsCWSPoint fhat dcpbHCoord 0 (linearSumConstraint 1) (-Qhat) θ 2 xddot ∧
      |xddot.ofLp 1| = 0 ∧
      ¬ (∀ r : Fin 3, |xddot.ofLp r| = 1) := by
  intro p Qhat θ barQ fhat xddot
  have hfeas : IsBinaryFeasible 3 1 := by
    rw [isBinaryFeasible_def]
    refine ⟨WithLp.toLp 2 (![1, 1, -1] : Fin 3 → ℝ), ?_, ?_⟩
    · intro i; fin_cases i <;> simp
    · rw [mem_feasibleSet_linearSumConstraint_iff, Fin.sum_univ_three]
      norm_num
  have hsymm : Qhat.IsSymm := by
    ext i j; simp [Qhat, Matrix.one_apply, eq_comm]
  have hpd : ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → 0 < quadForm Qhat x := by
    intro x hx
    rw [show Qhat = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) from rfl,
      quadForm_smul_matrix, quadForm_one]
    have hnorm : 0 < ‖x‖ := norm_pos_iff.2 hx
    nlinarith
  have hpsd : ∀ x : EuclideanSpace ℝ (Fin 3), 0 ≤ quadForm Qhat x := by
    intro x
    rw [show Qhat = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) from rfl,
      quadForm_smul_matrix, quadForm_one]
    positivity
  have hbarQ : barQ = 0 := by simp [barQ, Qhat, θ]
  have hcurv : ∀ i j : Fin 3, barQ i i + barQ j j - 2 * barQ i j ≤ 0 := by
    intro i j; simp [hbarQ]
  have hprob := dcpb1_isStructuredProblem p Qhat hsymm hpsd 1
  have hcws1 : IsCWSPoint (fun x ↦ ⟪p, x⟫_ℝ) dcpbHCoord
      (fun x ↦ -(1 / 2 : ℝ) * quadForm Qhat x) (linearSumConstraint 1) 0 θ 2 xddot :=
    zero_barQ_cws
  have hlip : HasGlobalLipGrad fhat (-Qhat) := hasGlobalLipGrad_dcpb1_literal p hsymm
  have hcws2 : IsCWSPoint fhat dcpbHCoord 0 (linearSumConstraint 1) (-Qhat) θ 2 xddot :=
    (isCWSPoint_dcpb1_literal_iff p hsymm 1 θ xddot).2 hcws1
  have hx1 : |xddot.ofLp 1| = 0 := by simp [xddot]
  have hnot : ¬ (∀ r : Fin 3, |xddot.ofLp r| = 1) := fun h ↦ by
    have h1 := h 1
    rw [hx1] at h1
    norm_num at h1
  exact ⟨hfeas, hsymm, hpd, hbarQ, hcurv, hprob, hcws1, hlip, hcws2, hx1, hnot⟩

end ExtremePointTheorems

section ExactnessTheorems

/-- Entrywise spread `max(M) - min(M)` of a nonempty square matrix `M`. -/
noncomputable def matrixSpread {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : Fin n × Fin n ↦ M p.1 p.2) -
    Finset.univ.inf' Finset.univ_nonempty (fun p : Fin n × Fin n ↦ M p.1 p.2)

/-- Definitional unfolding of `matrixSpread`. -/
theorem matrixSpread_def {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixSpread M =
      Finset.univ.sup' Finset.univ_nonempty (fun p : Fin n × Fin n ↦ M p.1 p.2) -
        Finset.univ.inf' Finset.univ_nonempty (fun p : Fin n × Fin n ↦ M p.1 p.2) := by
  rw [matrixSpread]

/-- The entrywise spread `matrixSpread M` is always nonnegative. -/
theorem matrixSpread_nonneg {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ matrixSpread M := by
  rw [matrixSpread_def]
  have h1 : Finset.univ.inf' Finset.univ_nonempty (fun p : Fin n × Fin n ↦ M p.1 p.2) ≤
      M (0 : Fin n) 0 :=
    Finset.inf'_le (fun p : Fin n × Fin n ↦ M p.1 p.2) (Finset.mem_univ ((0 : Fin n), 0))
  have h2 : M (0 : Fin n) 0 ≤
      Finset.univ.sup' Finset.univ_nonempty (fun p : Fin n × Fin n ↦ M p.1 p.2) :=
    Finset.le_sup' (fun p : Fin n × Fin n ↦ M p.1 p.2) (Finset.mem_univ ((0 : Fin n), 0))
  linarith

/-- Two-coordinate curvature bound `M i i + M j j - 2 M i j ≤ 2 * matrixSpread M`. -/
theorem curv_le_two_mul_matrixSpread {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    M i i + M j j - 2 * M i j ≤ 2 * matrixSpread M := by
  rw [matrixSpread_def]
  have h1 : M i i ≤
      Finset.univ.sup' Finset.univ_nonempty (fun p : Fin n × Fin n ↦ M p.1 p.2) :=
    Finset.le_sup' (fun p : Fin n × Fin n ↦ M p.1 p.2) (Finset.mem_univ (i, i))
  have h2 : M j j ≤
      Finset.univ.sup' Finset.univ_nonempty (fun p : Fin n × Fin n ↦ M p.1 p.2) :=
    Finset.le_sup' (fun p : Fin n × Fin n ↦ M p.1 p.2) (Finset.mem_univ (j, j))
  have h3 : Finset.univ.inf' Finset.univ_nonempty (fun p : Fin n × Fin n ↦ M p.1 p.2) ≤ M i j :=
    Finset.inf'_le (fun p : Fin n × Fin n ↦ M p.1 p.2) (Finset.mem_univ (i, j))
  linarith

private lemma exact_bin_cws_step {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {c θ lam : ℝ} {xddot : EuclideanSpace ℝ (Fin n)}
    (hx_sum : xddot ∈ feasibleSet (linearSumConstraint c))
    (hx_box : ∀ r : Fin n, -1 ≤ xddot.ofLp r ∧ xddot.ofLp r ≤ 1)
    (hmin : ∀ (B : Finset (Fin n)) (hB : B.card = k) (d : EuclideanSpace ℝ (Fin k)),
      xddot + blockLiftVec B hB d ∈ feasibleSet (linearSumConstraint c) →
        surrogateM (leastSquaresObj A y) dcpbHCoord (fun x ↦ -lam * ‖x‖)
          (Aᵀ * A) θ xddot B hB 0 ≤
        surrogateM (leastSquaresObj A y) dcpbHCoord (fun x ↦ -lam * ‖x‖)
          (Aᵀ * A) θ xddot B hB d)
    {B : Finset (Fin n)} (hB : B.card = k) {i j : Fin n} (hij : i ≠ j)
    (hiB : i ∈ B) (hjB : j ∈ B) {η : ℝ}
    (hlo : -min (1 + xddot.ofLp i) (1 - xddot.ofLp j) ≤ η)
    (hhi : η ≤ min (1 - xddot.ofLp i) (1 + xddot.ofLp j)) :
    let M : Matrix (Fin n) (Fin n) ℝ := Aᵀ * A + θ • (1 : Matrix (Fin n) (Fin n) ℝ)
    let α : ℝ := M i i + M j j - 2 * M i j
    let β : ℝ := ⟪basisVec i - basisVec j, gradient (leastSquaresObj A y) xddot⟫_ℝ
    0 ≤ η * β + (1 / 2 : ℝ) * α * η ^ 2 +
      lam * (‖xddot‖ - ‖xddot + η • (basisVec i - basisVec j)‖) := by
  intro M α β
  set v : EuclideanSpace ℝ (Fin n) := η • (basisVec i - basisVec j)
  set d : EuclideanSpace ℝ (Fin k) := blockRestrVec B hB v
  have hlift : blockLiftVec B hB d = v :=
    blockLiftVec_blockRestrVec_pairDir hB hij hiB hjB η
  have hfeas_z : xddot + blockLiftVec B hB d ∈ feasibleSet (linearSumConstraint c) := by
    rw [hlift]
    exact add_pairDir_mem_linearSumConstraint hx_sum hij η
  have hbox_z : ∀ r : Fin n, -1 ≤ (xddot + v).ofLp r ∧ (xddot + v).ofLp r ≤ 1 :=
    add_pairDir_box_feasible hx_box hij hlo hhi
  have hsep_x : sepFun dcpbHCoord xddot = 0 := sepFun_dcpbHCoord_eq_zero_of_box hx_box
  have hsep_z : sepFun dcpbHCoord (xddot + v) = 0 := sepFun_dcpbHCoord_eq_zero_of_box hbox_z
  have hopt := hmin B hB d hfeas_z
  rw [surrogateM_zero, surrogateM_def, objectiveFun_def, hlift, hsep_x, hsep_z,
    add_zero, add_zero] at hopt
  rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hopt
  have hMsymm : M.IsSymm := by
    ext a b
    have hAtA : (Aᵀ * A) b a = (Aᵀ * A) a b := by
      simp [Matrix.mul_apply, mul_comm]
    by_cases hab : a = b
    · subst hab; simp [M]
    · simp [M, hab, Ne.symm hab, hAtA]
  have hd_norm : ‖d‖ ^ 2 = ‖v‖ ^ 2 := (norm_sq_blockLiftVec B hB d).symm.trans (by rw [hlift])
  have hM_v : quadForm M v = quadForm (Aᵀ * A) v + θ * ‖v‖ ^ 2 := by
    rw [show M = Aᵀ * A + θ • (1 : Matrix (Fin n) (Fin n) ℝ) from rfl,
      quadForm_add_matrix, quadForm_smul_matrix, quadForm_one]
  have hM_val : quadForm M v = α * η ^ 2 := quadForm_pairDir hMsymm hij η
  have hlin : ⟪v, gradient (leastSquaresObj A y) xddot⟫_ℝ = η * β := by
    simp only [v, β, real_inner_smul_left]
  rw [surrogateS_def, hlift, quadForm_blockSubmatrix, hlift, hlin, hd_norm] at hopt
  linarith

/-- Sharp exactness of DCPB2 under binary feasibility: if `lam > matrixSpread (Aᵀ * A + θ • 1) * √n`
then every CWS-point `xddot` is binary (`xddot_i ∈ {-1, +1}`) with `√n = ‖xddot‖`. -/
theorem theo_exact_bin_of_gt_sqrt_n {m n k : ℕ} [NeZero n] (hk : 1 < k) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    {c : ℝ} (hfeas : IsBinaryFeasible n c) (θ lam : ℝ)
    (hlam : lam > matrixSpread (Aᵀ * A + θ • 1) * Real.sqrt (n : ℝ))
    {xddot : EuclideanSpace ℝ (Fin n)}
    (hcws : IsCWSPoint (leastSquaresObj A y) dcpbHCoord (fun x ↦ -lam * ‖x‖)
      (linearSumConstraint c) (Aᵀ * A) θ k xddot) :
    (∀ i : Fin n, xddot.ofLp i = -1 ∨ xddot.ofLp i = 1) ∧ Real.sqrt (n : ℝ) = ‖xddot‖ := by
  obtain ⟨hx_sum, hx_ntop, hmin⟩ := (isCWSPoint_def _ _ _ _ _ _ _ _).1 hcws
  have hx_box : ∀ r : Fin n, -1 ≤ xddot.ofLp r ∧ xddot.ofLp r ≤ 1 :=
    sepFun_dcpbHCoord_ne_top_iff.1 hx_ntop
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
  let M : Matrix (Fin n) (Fin n) ℝ := Aᵀ * A + θ • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hlam_pos : 0 < lam := by
    have hnn : 0 ≤ matrixSpread M * Real.sqrt (n : ℝ) :=
      mul_nonneg (matrixSpread_nonneg M) hsqrt_n_pos.le
    linarith
  have hbin : ∀ i : Fin n, xddot.ofLp i = -1 ∨ xddot.ofLp i = 1 := by
    intro i
    by_contra hnot
    have hi_ioo : xddot.ofLp i ∈ Set.Ioo (-1 : ℝ) 1 := by
      have hbi := hx_box i
      refine ⟨lt_of_le_of_ne hbi.1 ?_, lt_of_le_of_ne hbi.2 ?_⟩
      · intro h; exact hnot (Or.inl h.symm)
      · intro h; exact hnot (Or.inr h)
    obtain ⟨j, hji, hj_ioo⟩ := exists_ne_mem_Ioo_of_binaryFeasible hfeas hx_box hx_sum hi_ioo
    have hij : i ≠ j := hji.symm
    obtain ⟨B, hB, hiB, hjB⟩ := exists_block_pair hk hkn hij
    set xi : ℝ := xddot.ofLp i
    set xj : ℝ := xddot.ofLp j
    set a : ℝ := min (1 + xi) (1 - xj)
    set b : ℝ := min (1 - xi) (1 + xj)
    have ha_pos : 0 < a := lt_min (by linarith [hi_ioo.1]) (by linarith [hj_ioo.2])
    have hb_pos : 0 < b := lt_min (by linarith [hi_ioo.2]) (by linarith [hj_ioo.1])
    have hab_sub : a - b = xi - xj := by
      rcases le_total (xi + xj) 0 with hle | hge
      · have ha : a = 1 + xi := min_eq_left (by linarith)
        have hb : b = 1 + xj := min_eq_right (by linarith)
        linarith
      · have ha : a = 1 - xj := min_eq_right (by linarith)
        have hb : b = 1 - xi := min_eq_left (by linarith)
        linarith
    have hnorm_shift : ∀ η : ℝ,
        ‖xddot + η • (basisVec i - basisVec j)‖ ^ 2 =
          ‖xddot‖ ^ 2 + 2 * η * (xi - xj) + 2 * η ^ 2 := by
      intro η
      rw [norm_add_sq_real, norm_sq_pairDir hij η, real_inner_smul_right, inner_sub_right,
        inner_basisVec, inner_basisVec]
      ring
    have hnorm_neg_a_sq :
        ‖xddot + (-a) • (basisVec i - basisVec j)‖ ^ 2 = ‖xddot‖ ^ 2 + 2 * a * b := by
      rw [hnorm_shift (-a), ← hab_sub]; ring
    have hnorm_b_sq :
        ‖xddot + b • (basisVec i - basisVec j)‖ ^ 2 = ‖xddot‖ ^ 2 + 2 * a * b := by
      rw [hnorm_shift b, ← hab_sub]; ring
    have hnorm_neg_a :
        ‖xddot + (-a) • (basisVec i - basisVec j)‖ = Real.sqrt (‖xddot‖ ^ 2 + 2 * a * b) := by
      rw [← hnorm_neg_a_sq, Real.sqrt_sq (norm_nonneg _)]
    have hnorm_b :
        ‖xddot + b • (basisVec i - basisVec j)‖ = Real.sqrt (‖xddot‖ ^ 2 + 2 * a * b) := by
      rw [← hnorm_b_sq, Real.sqrt_sq (norm_nonneg _)]
    have hbox_b : ∀ r : Fin n, -1 ≤ (xddot + b • (basisVec i - basisVec j)).ofLp r ∧
        (xddot + b • (basisVec i - basisVec j)).ofLp r ≤ 1 :=
      add_pairDir_box_feasible hx_box hij (by linarith) le_rfl
    have hrad_le : ‖xddot‖ ^ 2 + 2 * a * b ≤ (n : ℝ) := by
      rw [← hnorm_b_sq]
      exact norm_sq_le_card_of_box hbox_b
    have hstep1 := exact_bin_cws_step hx_sum hx_box hmin hB hij hiB hjB
      (η := -a) le_rfl (by linarith)
    have hstep2 := exact_bin_cws_step hx_sum hx_box hmin hB hij hiB hjB
      (η := b) (by linarith) le_rfl
    dsimp only at hstep1 hstep2
    rw [hnorm_neg_a] at hstep1
    rw [hnorm_b] at hstep2
    set α : ℝ := M i i + M j j - 2 * M i j
    set β : ℝ := ⟪basisVec i - basisVec j, gradient (leastSquaresObj A y) xddot⟫_ℝ
    set Δ : ℝ := lam * (‖xddot‖ - Real.sqrt (‖xddot‖ ^ 2 + 2 * a * b))
    have hcomb : 0 ≤ (a + b) * ((1 / 2 : ℝ) * α * (a * b) + Δ) := by
      have h1 : 0 ≤ b * ((-a) * β + (1 / 2 : ℝ) * α * (-a) ^ 2 + Δ) :=
        mul_nonneg hb_pos.le hstep1
      have h2 : 0 ≤ a * (b * β + (1 / 2 : ℝ) * α * b ^ 2 + Δ) :=
        mul_nonneg ha_pos.le hstep2
      linarith
    have hcore : 0 ≤ (1 / 2 : ℝ) * α * (a * b) + Δ := by
      by_contra hneg
      have hlt : (a + b) * ((1 / 2 : ℝ) * α * (a * b) + Δ) < 0 :=
        mul_neg_of_pos_of_neg (add_pos ha_pos hb_pos) (lt_of_not_ge hneg)
      linarith
    have hα_le : (1 / 2 : ℝ) * α ≤ matrixSpread M := by
      have hc := curv_le_two_mul_matrixSpread M i j
      linarith
    have hquad_le : (1 / 2 : ℝ) * α * (a * b) ≤ matrixSpread M * (a * b) :=
      mul_le_mul_of_nonneg_right hα_le (mul_pos ha_pos hb_pos).le
    have hxu := lemma_xu (sq_nonneg ‖xddot‖) (by positivity : (0 : ℝ) ≤ 2 * a * b)
    rw [Real.sqrt_sq (norm_nonneg xddot)] at hxu
    have hrad_pos : 0 < ‖xddot‖ ^ 2 + 2 * a * b := by
      have : 0 < 2 * a * b := by positivity
      linarith [sq_nonneg ‖xddot‖]
    have hsqrt_rad_pos : 0 < Real.sqrt (‖xddot‖ ^ 2 + 2 * a * b) := Real.sqrt_pos.2 hrad_pos
    have hsqrt_rad_le : Real.sqrt (‖xddot‖ ^ 2 + 2 * a * b) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_le_sqrt hrad_le
    have hinv_le : a * b / Real.sqrt (n : ℝ) ≤ a * b / Real.sqrt (‖xddot‖ ^ 2 + 2 * a * b) :=
      div_le_div_of_nonneg_left (mul_pos ha_pos hb_pos).le hsqrt_rad_pos hsqrt_rad_le
    have hdiff_le :
        ‖xddot‖ - Real.sqrt (‖xddot‖ ^ 2 + 2 * a * b) ≤ -(a * b) / Real.sqrt (n : ℝ) := by
      have hsimp : -(2 * a * b) / (2 * Real.sqrt (‖xddot‖ ^ 2 + 2 * a * b)) =
          -(a * b / Real.sqrt (‖xddot‖ ^ 2 + 2 * a * b)) := by
        field_simp
      rw [hsimp] at hxu
      rw [neg_div]
      linarith
    have hΔ_le : Δ ≤ -lam * (a * b) / Real.sqrt (n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hdiff_le hlam_pos.le
      calc Δ = lam * (‖xddot‖ - Real.sqrt (‖xddot‖ ^ 2 + 2 * a * b)) := rfl
        _ ≤ lam * (-(a * b) / Real.sqrt (n : ℝ)) := hm
        _ = -lam * (a * b) / Real.sqrt (n : ℝ) := by ring
    have hfinal : 0 ≤ (a * b / Real.sqrt (n : ℝ)) * (matrixSpread M * Real.sqrt (n : ℝ) - lam) := by
      have heq : matrixSpread M * (a * b) + (-lam * (a * b) / Real.sqrt (n : ℝ)) =
          (a * b / Real.sqrt (n : ℝ)) * (matrixSpread M * Real.sqrt (n : ℝ) - lam) := by
        field_simp [hsqrt_n_pos.ne']
        ring
      linarith
    have hneg_rhs :
        (a * b / Real.sqrt (n : ℝ)) * (matrixSpread M * Real.sqrt (n : ℝ) - lam) < 0 :=
      mul_neg_of_pos_of_neg (div_pos (mul_pos ha_pos hb_pos) hsqrt_n_pos) (by linarith)
    linarith
  exact ⟨hbin, ((mem_binaryCube_iff_box_norm.1 hbin).2).symm⟩

/-- Exactness of DCPB2 part (i): under binary feasibility, any
CWS-point `xddot` with `lam > matrixSpread (Aᵀ * A + θ • 1) * √(n + 2)` is binary with
`√n = ‖xddot‖`. -/
theorem theo_exact_bin_one {m n k : ℕ} [NeZero n] (hk : 1 < k) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    {c : ℝ} (hfeas : IsBinaryFeasible n c) (θ lam : ℝ)
    (hlam : lam > matrixSpread (Aᵀ * A + θ • 1) * Real.sqrt (n + 2 : ℝ))
    {xddot : EuclideanSpace ℝ (Fin n)}
    (hcws : IsCWSPoint (leastSquaresObj A y) dcpbHCoord (fun x ↦ -lam * ‖x‖)
      (linearSumConstraint c) (Aᵀ * A) θ k xddot) :
    (∀ i : Fin n, xddot.ofLp i = -1 ∨ xddot.ofLp i = 1) ∧ Real.sqrt (n : ℝ) = ‖xddot‖ := by
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt (n + 2 : ℝ) :=
    Real.sqrt_le_sqrt (by linarith)
  have hspread_nn : 0 ≤ matrixSpread (Aᵀ * A + θ • 1) := matrixSpread_nonneg _
  have hlam' : lam > matrixSpread (Aᵀ * A + θ • 1) * Real.sqrt (n : ℝ) := by
    have hmul : matrixSpread (Aᵀ * A + θ • 1) * Real.sqrt (n : ℝ) ≤
        matrixSpread (Aᵀ * A + θ • 1) * Real.sqrt (n + 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hsqrt_le hspread_nn
    linarith
  exact theo_exact_bin_of_gt_sqrt_n hk hkn A y hfeas θ lam hlam' hcws

/-- Exactness of DCPB2 part (ii): under binary feasibility, any
CWS-point `xddot` with `lam > matrixSpread (Aᵀ * A + θ • 1) * √n` has all coordinates nonzero. -/
theorem theo_exact_bin_two {m n k : ℕ} [NeZero n] (hk : 1 < k) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    {c : ℝ} (hfeas : IsBinaryFeasible n c) (θ lam : ℝ)
    (hlam : lam > matrixSpread (Aᵀ * A + θ • 1) * Real.sqrt (n : ℝ))
    {xddot : EuclideanSpace ℝ (Fin n)}
    (hcws : IsCWSPoint (leastSquaresObj A y) dcpbHCoord (fun x ↦ -lam * ‖x‖)
      (linearSumConstraint c) (Aᵀ * A) θ k xddot) :
    ∀ i : Fin n, xddot.ofLp i ≠ 0 := by
  have hbin := (theo_exact_bin_of_gt_sqrt_n hk hkn A y hfeas θ lam hlam hcws).1
  intro i
  rcases hbin i with hi | hi <;> rw [hi] <;> norm_num

/-- Combined exactness result for DCPB2 (`\label{theo:exact:bin}` parts (i)–(ii)) under binary
feasibility. -/
theorem theo_exact_bin {m n k : ℕ} [NeZero n] (hk : 1 < k) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    {c : ℝ} (hfeas : IsBinaryFeasible n c) (θ lam : ℝ)
    {xddot : EuclideanSpace ℝ (Fin n)}
    (hcws : IsCWSPoint (leastSquaresObj A y) dcpbHCoord (fun x ↦ -lam * ‖x‖)
      (linearSumConstraint c) (Aᵀ * A) θ k xddot) :
    (lam > matrixSpread (Aᵀ * A + θ • 1) * Real.sqrt (n + 2 : ℝ) →
      (∀ i : Fin n, xddot.ofLp i = -1 ∨ xddot.ofLp i = 1) ∧ Real.sqrt (n : ℝ) = ‖xddot‖) ∧
    (lam > matrixSpread (Aᵀ * A + θ • 1) * Real.sqrt (n : ℝ) →
      ∀ i : Fin n, xddot.ofLp i ≠ 0) :=
  ⟨fun h1 ↦ theo_exact_bin_one hk hkn A y hfeas θ lam h1 hcws,
   fun h2 ↦ theo_exact_bin_two hk hkn A y hfeas θ lam h2 hcws⟩

/-- Non-vacuity witness for `theo_exact_bin`: `m = 4`, `n = 4`, `k = 2`, `c = 0`, `A = 1`, `y = 0`,
`θ = 1`, `lam = 10`, and `xddot = (1, 1, -1, -1)` satisfy all standing and local hypotheses
jointly. -/
theorem theo_exact_bin_nonvacuity :
    let A : Matrix (Fin 4) (Fin 4) ℝ := 1
    let y : EuclideanSpace ℝ (Fin 4) := 0
    let θ : ℝ := 1
    let lam : ℝ := 10
    let barQ : Matrix (Fin 4) (Fin 4) ℝ := Aᵀ * A + θ • (1 : Matrix (Fin 4) (Fin 4) ℝ)
    let xddot : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (![1, 1, -1, -1] : Fin 4 → ℝ)
    1 < (2 : ℕ) ∧ (2 : ℕ) ≤ 4 ∧ 0 < θ ∧ 0 < lam ∧
      IsBinaryFeasible 4 0 ∧
      matrixSpread barQ = 2 ∧
      lam > matrixSpread barQ * Real.sqrt (4 + 2 : ℝ) ∧
      lam > matrixSpread barQ * Real.sqrt (4 : ℝ) ∧
      IsStructuredProblem (leastSquaresObj A y) dcpbHCoord
        (fun x ↦ -lam * ‖x‖) (linearSumConstraint 0) (Aᵀ * A) ∧
      IsCWSPoint (leastSquaresObj A y) dcpbHCoord
        (fun x ↦ -lam * ‖x‖) (linearSumConstraint 0) (Aᵀ * A) θ 2 xddot := by
  intro A y θ lam barQ xddot
  have hx_bin : ∀ r : Fin 4, xddot.ofLp r = -1 ∨ xddot.ofLp r = 1 := by
    intro r; fin_cases r <;> simp [xddot]
  have hx_sum : xddot ∈ feasibleSet (linearSumConstraint 0) := by
    rw [mem_feasibleSet_linearSumConstraint_iff, Fin.sum_univ_four]
    simp [xddot]
  have hfeas : IsBinaryFeasible 4 0 :=
    (isBinaryFeasible_def 4 0).2 ⟨xddot, hx_bin, hx_sum⟩
  have hbarQ : barQ = (2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [barQ, A, θ, h]
    norm_num
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun p : Fin 4 × Fin 4 ↦ barQ p.1 p.2) = 2 := by
    refine le_antisymm (Finset.sup'_le _ _ fun p _ ↦ ?_) ?_
    · rw [hbarQ]
      by_cases h : p.1 = p.2 <;> simp [h]
    · calc (2 : ℝ) = barQ (0 : Fin 4) 0 := by simp [hbarQ]
        _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun p : Fin 4 × Fin 4 ↦ barQ p.1 p.2) :=
          Finset.le_sup' (fun p : Fin 4 × Fin 4 ↦ barQ p.1 p.2) (Finset.mem_univ ((0 : Fin 4), 0))
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun p : Fin 4 × Fin 4 ↦ barQ p.1 p.2) = 0 := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun p _ ↦ ?_)
    · calc Finset.univ.inf' Finset.univ_nonempty (fun p : Fin 4 × Fin 4 ↦ barQ p.1 p.2)
          ≤ barQ (0 : Fin 4) 1 :=
            Finset.inf'_le (fun p : Fin 4 × Fin 4 ↦ barQ p.1 p.2) (Finset.mem_univ ((0 : Fin 4), 1))
        _ = 0 := by simp [hbarQ]
    · rw [hbarQ]
      by_cases h : p.1 = p.2 <;> simp [h]
  have hspread : matrixSpread barQ = 2 := by
    rw [matrixSpread_def, hsup, hinf]
    norm_num
  have hlam6 : lam > matrixSpread barQ * Real.sqrt (4 + 2 : ℝ) := by
    rw [hspread]
    have hlt : Real.sqrt (4 + 2 : ℝ) < 5 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    dsimp [lam]
    linarith
  have hlam4 : lam > matrixSpread barQ * Real.sqrt (4 : ℝ) := by
    have hle : Real.sqrt (4 : ℝ) ≤ Real.sqrt (4 + 2 : ℝ) := Real.sqrt_le_sqrt (by norm_num)
    nlinarith [hspread, hlam6]
  have hprob : IsStructuredProblem (leastSquaresObj A y) dcpbHCoord
      (fun x ↦ -lam * ‖x‖) (linearSumConstraint 0) (Aᵀ * A) :=
    dcpb2_isStructuredProblem A y (by norm_num) 0
  have hx_box : ∀ r : Fin 4, -1 ≤ xddot.ofLp r ∧ xddot.ofLp r ≤ 1 :=
    (mem_binaryCube_iff_box_norm_sq.1 hx_bin).1
  have hx_norm_sq : ‖xddot‖ ^ 2 = (4 : ℝ) :=
    (mem_binaryCube_iff_box_norm_sq.1 hx_bin).2
  have hx_norm : ‖xddot‖ = 2 := by
    have h1 : ‖xddot‖ = Real.sqrt 4 := by
      rw [← hx_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    have h2 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hcws : IsCWSPoint (leastSquaresObj A y) dcpbHCoord
      (fun x ↦ -lam * ‖x‖) (linearSumConstraint 0) (Aᵀ * A) θ 2 xddot := by
    rw [isCWSPoint_def]
    refine ⟨hx_sum, sepFun_dcpbHCoord_ne_top_iff.2 hx_box, fun B hB d _ ↦ ?_⟩
    rw [surrogateM_zero, surrogateM_def, objectiveFun_def]
    set z : EuclideanSpace ℝ (Fin 4) := xddot + blockLiftVec B hB d
    by_cases htop : sepFun dcpbHCoord z = ⊤
    · rw [htop, EReal.coe_add_top, EReal.top_add_coe, EReal.top_add_coe]
      exact le_top
    · have hz_box : ∀ r : Fin 4, -1 ≤ z.ofLp r ∧ z.ofLp r ≤ 1 :=
        sepFun_dcpbHCoord_ne_top_iff.1 htop
      have hsep_x : sepFun dcpbHCoord xddot = 0 := sepFun_dcpbHCoord_eq_zero_of_box hx_box
      have hsep_z : sepFun dcpbHCoord z = 0 := sepFun_dcpbHCoord_eq_zero_of_box hz_box
      have hz_norm_sq : ‖z‖ ^ 2 ≤ (4 : ℝ) := by
        simpa using norm_sq_le_card_of_box hz_box
      have hz_norm_le : ‖z‖ ≤ 2 := by
        calc ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg z)).symm
          _ ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ = 2 := Real.sqrt_sq (by norm_num)
      have hdiff : (1 / 2 : ℝ) * ‖xddot‖ ^ 2 - lam * ‖xddot‖ ≤
          (1 / 2 : ℝ) * ‖z‖ ^ 2 - lam * ‖z‖ := by
        have h1 : 0 ≤ (2 - ‖z‖) * (lam - (2 + ‖z‖) / 2) :=
          mul_nonneg (sub_nonneg.2 hz_norm_le) (by dsimp [lam]; linarith [norm_nonneg z])
        rw [hx_norm_sq, hx_norm]
        nlinarith
      have hls_eq : ∀ w : EuclideanSpace ℝ (Fin 4),
          leastSquaresObj A y w = (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
        intro w
        rw [leastSquaresObj_def]
        have hw : WithLp.toLp 2 (A *ᵥ w.ofLp) - y = w := by
          ext i; simp [A, y]
        rw [hw]
      have hsurr_eq : surrogateS (leastSquaresObj A y) (Aᵀ * A) xddot B hB d =
          (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
        have hgrad := gradient_leastSquares A y xddot
        have ht := leastSquares_taylor_eq A y xddot z
        rw [hls_eq z, hls_eq xddot] at ht
        rw [surrogateS_def, quadForm_blockSubmatrix, hgrad, hls_eq xddot]
        have hsub : z - xddot = blockLiftVec B hB d := add_sub_cancel_left xddot _
        rw [hsub, real_inner_comm (blockLiftVec B hB d)] at ht
        exact ht.symm
      have hprox : 0 ≤ (θ / 2 : ℝ) * ‖d‖ ^ 2 := by dsimp [θ]; positivity
      rw [hsep_x, hsep_z, add_zero, add_zero, hls_eq xddot, hsurr_eq, ← EReal.coe_add,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hfeas, hspread, hlam6, hlam4, hprob,
    hcws⟩

end ExactnessTheorems

end Papers.arxiv_2412_05918
