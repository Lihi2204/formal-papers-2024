module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younes Belkouchi, Jean-Christophe Pesquet,
   Audrey Repetti, Hugues Talbot, "Learning truly monotone operators with applications to
   nonlinear inverse problems", arXiv:2404.00390 (v2), https://arxiv.org/abs/2404.00390v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2404_00390.ModelsAndSmoothTV
public import Papers.arxiv_2404_00390.TsengConvergence

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Monotone Inclusion Formulations for Nonlinear Inverse Problems

Formalization of Section 4.2 (direct regularized and least-squares regularized monotone inclusion
formulations, existence and uniqueness, PnP-FBF convergence, and zero-regularization inversion)
for Belkouchi, Pesquet, Repetti, and Talbot, *Learning truly monotone operators with applications
to nonlinear inverse problems* (`arXiv:2404.00390v2`), under standard Lean axioms.

## Main declarations

- Reduction of the direct inverse problem: `hasGradientAt_neg_inner`, `gradient_neg_inner`,
  `convexOn_neg_inner`, `isDirectInverseSol_iff_isMainInclusionSol`,
  `isDirectInverseSol_iff_isVariationalInequalitySol`.
- Existence and uniqueness: `existsUnique_isDirectInverseSol_of_strongConvex`,
  `exists_isDirectInverseSol_of_isBounded`, `exists_isDirectInverseSol`.
- Projected FBF convergence: `tendsto_of_isProjectedFBFSeq_directInverse`,
  `tendsto_of_isProjectedFBFSeq_directInverse_of_prop41`.
- Interior normal cone and zero-regularization inversion:
  `convexNormalCone_eq_singleton_zero_of_mem_interior`,
  `apply_eq_of_isDirectInverseSol_zero_reg`,
  `eq_of_isDirectInverseSol_zero_reg_of_injective`.
- Least-squares regularized approach: `isLeastSquaresInverseSol_iff_isDirectInverseSol`,
  `existsUnique_isLeastSquaresInverseSol_of_strongConvex`, `exists_isLeastSquaresInverseSol`,
  `exists_isLeastSquaresInverseSol_linear`, `exists_isLeastSquaresInverseSol_measurementOp_one`,
  `tendsto_of_isProjectedFBFSeq_leastSquares`,
  `adjoint_apply_eq_of_isLeastSquaresInverseSol_zero_reg`.
- Joint non-vacuity witnesses: `exists_nontrivial_directInverse_bounded_smoothTV_witness`,
  `exists_nontrivial_directInverse_strongConvex_witness`.

## Source correspondence

Corresponds to `arXiv:2404.00390v2` (`main_learning_monotone.tex`):
- Section 4.2 (`\eqref{e:maininverse}`, `\eqref{e:problem_functions}`): reduction theorems.
- Proposition 4.1: existence and strong-convexity uniqueness.
- Section 4.2 PnP-FBF convergence (lines 1355–1357): Armijo–Goldstein convergence theorems.
- Remark 4.2: zero-regularization interior inversion.
- Section 4.2 (`\eqref{e:maininverse-leastsquares}`) and Remark 4.3:
  least-squares reduction, existence, linear and $K = 1$ specializations, convergence, and
  zero-regularization normal equations.

## Formalization Notes

None for Section 4.2.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2404_00390

/-! ### Reduction of the Direct Inverse Problem -/

section DirectReduction

/-- The linear functional $u \mapsto -\langle y, u \rangle$ on $\mathbb{R}^n$ has constant
gradient $-y$ at every point. -/
theorem hasGradientAt_neg_inner {n : ℕ} (y x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun u ↦ -⟪y, u⟫_ℝ) (-y) x := by
  rw [PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL]
  have hfun : (fun u : EuclideanSpace ℝ (Fin n) ↦ -⟪y, u⟫_ℝ) = innerSL ℝ (-y) := by
    ext u
    simp
  rw [hfun]
  exact (innerSL ℝ (-y)).hasFDerivAt

/-- Explicit gradient formula $\nabla(u \mapsto -\langle y, u \rangle)(x) = -y$. -/
theorem gradient_neg_inner {n : ℕ} (y x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun u ↦ -⟪y, u⟫_ℝ) x = -y :=
  (hasGradientAt_neg_inner y x).gradient

/-- The linear functional $u \mapsto -\langle y, u \rangle$ is globally convex on
$\mathbb{R}^n$. -/
theorem convexOn_neg_inner {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (fun u : EuclideanSpace ℝ (Fin n) ↦ -⟪y, u⟫_ℝ) := by
  refine ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ ?_⟩
  simp only [inner_add_right, inner_smul_right, smul_eq_mul]
  linarith

/-- Equivalence between the direct regularized inverse problem and the constrained monotone
inclusion problem with $h(u) = -\langle y, u \rangle$ and
$A(u) = F_\theta(u) + \varrho \nabla r(u)$. -/
theorem isDirectInverseSol_iff_isMainInclusionSol {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {Fθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} {ϱ : ℝ} {r : EuclideanSpace ℝ (Fin n) → ℝ}
    {xHat : EuclideanSpace ℝ (Fin n)} :
    IsDirectInverseSol C Fθ y ϱ r xHat ↔
      IsMainInclusionSol C (fun u ↦ -⟪y, u⟫_ℝ) (fun u ↦ Fθ u + ϱ • gradient r u) xHat := by
  rw [isDirectInverseSol_iff,
    isMainInclusionSol_iff_isTsengInclusionSol (convexOn_neg_inner y)
      (fun u _ ↦ (hasGradientAt_neg_inner y u).differentiableAt),
    isTsengInclusionSol_iff, subdifferential_charIndicator_eq_convexNormalCone]
  simp only [MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_ofFun_iff, gradient_neg_inner]
  have hrew : Fθ xHat + ϱ • gradient r xHat + -y = Fθ xHat - y + ϱ • gradient r xHat := by abel
  rw [hrew]
  exact ⟨fun ⟨_, h1, v, hv, h0⟩ ↦ ⟨hv.1, _, h1, v, hv, h0⟩,
    fun ⟨_, _, h1, v, hv, h0⟩ ↦ ⟨_, h1, v, hv, h0⟩⟩

/-- Equivalence between the direct regularized inverse problem and the Stampacchia variational
inequality $\hat{x} \in C$,
$\langle F_\theta(\hat{x}) - y + \varrho \nabla r(\hat{x}), z - \hat{x} \rangle \ge 0$
for all $z \in C$. -/
theorem isDirectInverseSol_iff_isVariationalInequalitySol {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {Fθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} {ϱ : ℝ} {r : EuclideanSpace ℝ (Fin n) → ℝ}
    {xHat : EuclideanSpace ℝ (Fin n)} :
    IsDirectInverseSol C Fθ y ϱ r xHat ↔
      GameTheory.IsVariationalInequalitySol C (fun x ↦ Fθ x - y + ϱ • gradient r x) xHat := by
  rw [isDirectInverseSol_iff, GameTheory.isVariationalInequalitySol_iff]
  simp only [MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_ofFun_iff,
    VariationalAnalysis.mem_convexNormalCone_iff]
  constructor
  · rintro ⟨_, rfl, v, ⟨hxC, hv⟩, h0⟩
    have hv_eq : v = -(Fθ xHat - y + ϱ • gradient r xHat) := eq_neg_of_add_eq_zero_right h0
    refine ⟨hxC, fun z hz ↦ ?_⟩
    have hle := hv z hz
    rw [hv_eq, inner_neg_left] at hle
    linarith
  · rintro ⟨hxC, hvi⟩
    refine ⟨Fθ xHat - y + ϱ • gradient r xHat, rfl,
      -(Fθ xHat - y + ϱ • gradient r xHat), ⟨hxC, fun z hz ↦ ?_⟩, add_neg_cancel _⟩
    rw [inner_neg_left]
    linarith [hvi z hz]

end DirectReduction

/-! ### Existence and Uniqueness for the Direct Inverse Problem -/

section DirectExistence

private lemma strongConvexOn_subset_univ {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_conv : Convex ℝ C) {μ : ℝ} {r : EuclideanSpace ℝ (Fin n) → ℝ}
    (hr_sc : StrongConvexOn Set.univ μ r) :
    StrongConvexOn C μ r :=
  ⟨hC_conv, fun x _ y _ _ _ ha hb hab ↦ hr_sc.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab⟩

private lemma convexOn_univ_of_strongConvexOn {n : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {r : EuclideanSpace ℝ (Fin n) → ℝ} (hr_sc : StrongConvexOn Set.univ μ r) :
    ConvexOn ℝ Set.univ r := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := hr_sc.2 hx hy ha hb hab
  have hnonneg : 0 ≤ μ / 2 * a * b * ‖x - y‖ ^ 2 := by positivity
  simp only [smul_eq_mul] at h ⊢
  linarith

private lemma convexOn_univ_le_of_mem_closedBall {n : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → ℝ} (hr_conv : ConvexOn ℝ Set.univ r)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ M R : ℝ, 0 < R ∧ ∀ y ∈ Metric.closedBall x₀ R, r y ≤ M := by
  let R : ℝ := 1 / ((n : ℝ) + 1)
  let M : ℝ := |r x₀| + ∑ i : Fin n,
    (|r (x₀ + EuclideanSpace.single i 1)| + |r (x₀ - EuclideanSpace.single i 1)|)
  refine ⟨M, R, by positivity, fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  let s : Fin n → ℝ := fun i ↦ (y - x₀).ofLp i
  let w : Option (Fin n) → ℝ
    | none => 1 - ∑ i : Fin n, |s i|
    | some i => |s i|
  let p : Option (Fin n) → EuclideanSpace ℝ (Fin n)
    | none => x₀
    | some i =>
      if 0 ≤ s i then x₀ + EuclideanSpace.single i 1 else x₀ - EuclideanSpace.single i 1
  have hsum_le : ∑ i : Fin n, |s i| ≤ 1 := by
    calc ∑ i : Fin n, |s i|
        ≤ ∑ _i : Fin n, ‖y - x₀‖ :=
          Finset.sum_le_sum fun i _ ↦ by
            simpa only [s, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x₀) i
      _ = (n : ℝ) * ‖y - x₀‖ := by simp
      _ ≤ (n : ℝ) * R := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg n)
      _ ≤ 1 := by
        dsimp only [R]
        rw [mul_one_div, div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        linarith
  have hw_nonneg : ∀ j ∈ (Finset.univ : Finset (Option (Fin n))), 0 ≤ w j := by
    intro j _
    cases j with
    | none => exact sub_nonneg.mpr hsum_le
    | some i => exact abs_nonneg _
  have hw_sum : ∑ j ∈ (Finset.univ : Finset (Option (Fin n))), w j = 1 := by
    rw [Fintype.sum_option]
    dsimp only [w]
    ring
  have hcomb : ∑ j ∈ (Finset.univ : Finset (Option (Fin n))), w j • p j = y := by
    rw [Fintype.sum_option]
    ext k
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, w, p]
    have hterm : ∀ i : Fin n,
        |s i| * (if 0 ≤ s i then x₀ + EuclideanSpace.single i (1 : ℝ)
            else x₀ - EuclideanSpace.single i (1 : ℝ)).ofLp k =
          |s i| * x₀.ofLp k + (if k = i then s i else 0) := fun i ↦ by
      by_cases hki : k = i
      · subst hki
        by_cases hs : 0 ≤ s k
        · simp [hs, abs_of_nonneg hs]; ring
        · simp [hs, abs_of_neg (lt_of_not_ge hs)]; ring
      · by_cases hs : 0 ≤ s i
        · simp [hki, hs]
        · simp [hki, hs]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    simp only [s, WithLp.ofLp_sub, Pi.sub_apply]
    ring
  have hle_M : ∀ j ∈ (Finset.univ : Finset (Option (Fin n))), r (p j) ≤ M := by
    intro j _
    have hsum_nn : 0 ≤ ∑ i : Fin n,
        (|r (x₀ + EuclideanSpace.single i 1)| + |r (x₀ - EuclideanSpace.single i 1)|) :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    cases j with
    | none =>
      dsimp only [p, M]
      linarith [le_abs_self (r x₀)]
    | some i =>
      have hi : |r (x₀ + EuclideanSpace.single i 1)| + |r (x₀ - EuclideanSpace.single i 1)| ≤
          ∑ l : Fin n,
            (|r (x₀ + EuclideanSpace.single l 1)| + |r (x₀ - EuclideanSpace.single l 1)|) :=
        Finset.single_le_sum
          (f := fun l : Fin n ↦
            |r (x₀ + EuclideanSpace.single l 1)| + |r (x₀ - EuclideanSpace.single l 1)|)
          (fun l _ ↦ by positivity) (Finset.mem_univ i)
      dsimp only [p, M]
      split_ifs
      · linarith [abs_nonneg (r x₀), le_abs_self (r (x₀ + EuclideanSpace.single i 1)),
          abs_nonneg (r (x₀ - EuclideanSpace.single i 1))]
      · linarith [abs_nonneg (r x₀), abs_nonneg (r (x₀ + EuclideanSpace.single i 1)),
          le_abs_self (r (x₀ - EuclideanSpace.single i 1))]
  calc r y = r (∑ j ∈ (Finset.univ : Finset (Option (Fin n))), w j • p j) := by rw [hcomb]
    _ ≤ ∑ j ∈ (Finset.univ : Finset (Option (Fin n))), w j • r (p j) :=
      hr_conv.map_sum_le hw_nonneg hw_sum fun _ _ ↦ Set.mem_univ _
    _ ≤ ∑ j ∈ (Finset.univ : Finset (Option (Fin n))), w j * M :=
      Finset.sum_le_sum fun j hj ↦ by
        rw [smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hle_M j hj) (hw_nonneg j hj)
    _ = M := by rw [← Finset.sum_mul, hw_sum, one_mul]

private lemma abs_sub_le_of_convexOn_univ_le {n : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → ℝ} (hr_conv : ConvexOn ℝ Set.univ r)
    {x₀ : EuclideanSpace ℝ (Fin n)} {M R : ℝ} (hR : 0 < R)
    (hM : ∀ y ∈ Metric.closedBall x₀ R, r y ≤ M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall x₀ R) :
    |r x - r x₀| ≤ ((M - r x₀) / R) * ‖x - x₀‖ := by
  have hM0 : r x₀ ≤ M := hM x₀ (Metric.mem_closedBall_self hR.le)
  by_cases hxeq : x = x₀
  · subst hxeq; simp
  · have hnx_pos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxeq)
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    let t : ℝ := ‖x - x₀‖ / R
    have ht_pos : 0 < t := div_pos hnx_pos hR
    have ht_le : t ≤ 1 := (div_le_one hR).mpr hx
    have hupper : r x - r x₀ ≤ t * (M - r x₀) := by
      let y₁ : EuclideanSpace ℝ (Fin n) := x₀ + t⁻¹ • (x - x₀)
      have hy₁ : y₁ ∈ Metric.closedBall x₀ R := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        simp only [y₁, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr ht_pos), t]
        field_simp [hR.ne', hnx_pos.ne']
        rfl
      have hx_eq : (1 - t) • x₀ + t • y₁ = x := by
        dsimp only [y₁]
        rw [smul_add, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul, sub_smul, one_smul]
        abel
      have hc := hr_conv.2 (Set.mem_univ x₀) (Set.mem_univ y₁)
        (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel 1 t)
      rw [hx_eq, smul_eq_mul, smul_eq_mul] at hc
      linarith [hM y₁ hy₁, mul_le_mul_of_nonneg_left (hM y₁ hy₁) ht_pos.le]
    have hlower : r x₀ - r x ≤ t * (M - r x₀) := by
      let y₂ : EuclideanSpace ℝ (Fin n) := x₀ - t⁻¹ • (x - x₀)
      have hy₂ : y₂ ∈ Metric.closedBall x₀ R := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        simp only [y₂, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr ht_pos), t]
        field_simp [hR.ne', hnx_pos.ne']
        rfl
      have h1t_pos : 0 < 1 + t := by linarith
      have hx₀_eq : (1 / (1 + t)) • x + (t / (1 + t)) • y₂ = x₀ := by
        dsimp only [y₂]
        rw [smul_sub, smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ ht_pos.ne', smul_sub]
        have h1 : (1 / (1 + t)) • x + ((t / (1 + t)) • x₀ -
            ((1 / (1 + t)) • x - (1 / (1 + t)) • x₀)) =
            ((t / (1 + t)) + (1 / (1 + t))) • x₀ := by
          rw [add_smul]; abel
        rw [h1]
        have hcoeff : t / (1 + t) + 1 / (1 + t) = 1 := by field_simp [h1t_pos.ne']; ring
        rw [hcoeff, one_smul]
      have hc := hr_conv.2 (Set.mem_univ x) (Set.mem_univ y₂)
        (div_nonneg zero_le_one h1t_pos.le) (div_nonneg ht_pos.le h1t_pos.le)
        (by field_simp [h1t_pos.ne'])
      rw [hx₀_eq, smul_eq_mul, smul_eq_mul] at hc
      have hc' : (1 + t) * r x₀ ≤ r x + t * r y₂ := by
        have hmul := mul_le_mul_of_nonneg_left hc h1t_pos.le
        field_simp [h1t_pos.ne'] at hmul
        linarith
      linarith [mul_le_mul_of_nonneg_left (hM y₂ hy₂) ht_pos.le]
    have ht_mul : t * (M - r x₀) = ((M - r x₀) / R) * ‖x - x₀‖ := by
      dsimp only [t]; ring
    rw [abs_le, ← ht_mul]
    exact ⟨by linarith, hupper⟩

private lemma continuousOn_gradient_of_convexOn_univ {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {r : EuclideanSpace ℝ (Fin n) → ℝ}
    (hr_conv : ConvexOn ℝ Set.univ r) (hr_diff : ∀ x ∈ C, DifferentiableAt ℝ r x) :
    ContinuousOn (gradient r) C := by
  intro x₀ hx₀
  obtain ⟨M, R, hR_pos, hM⟩ := convexOn_univ_le_of_mem_closedBall hr_conv x₀
  have hM0 : r x₀ ≤ M := hM x₀ (Metric.mem_closedBall_self hR_pos.le)
  have hr_contAt : ContinuousAt r x₀ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let L : ℝ := (M - r x₀) / R + 1
    have hL_pos : 0 < L := by
      have : 0 ≤ (M - r x₀) / R := div_nonneg (sub_nonneg.mpr hM0) hR_pos.le
      linarith
    refine ⟨min R (ε / L), lt_min hR_pos (div_pos hε hL_pos), fun x hx ↦ ?_⟩
    rw [Real.dist_eq]
    have hx_ball : x ∈ Metric.closedBall x₀ R := by
      rw [Metric.mem_closedBall]
      exact (lt_of_lt_of_le hx (min_le_left _ _)).le
    have hlip := abs_sub_le_of_convexOn_univ_le hr_conv hR_pos hM hx_ball
    rw [dist_eq_norm] at hx
    have hlt : ‖x - x₀‖ < ε / L := lt_of_lt_of_le hx (min_le_right _ _)
    have hmul : L * ‖x - x₀‖ < ε := by
      rwa [mul_comm, ← lt_div_iff₀ hL_pos]
    have hleL : ((M - r x₀) / R) * ‖x - x₀‖ ≤ L * ‖x - x₀‖ :=
      mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) (norm_nonneg _)
    linarith
  have hsubgrad : ∀ x ∈ C, ∀ y : EuclideanSpace ℝ (Fin n),
      r x + ⟪gradient r x, y - x⟫_ℝ ≤ r y := fun x hx y ↦ by
    have hmem : gradient r x ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun z ↦ (r z : EReal)) x := by
      rw [subdifferential_coe_eq_singleton_gradient hr_conv (hr_diff x hx)]
      exact Set.mem_singleton _
    rw [TauCeti.mem_subdifferential_iff] at hmem
    have hle := hmem.2.2 y
    simp only [innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    rw [real_inner_comm]
    exact hle
  let B : ℝ := 4 * (M - r x₀) / R
  have hB_nonneg : 0 ≤ B := div_nonneg (by linarith) hR_pos.le
  have hgrad_bdd : ∀ x ∈ C, x ∈ Metric.closedBall x₀ (R / 2) →
      gradient r x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) B := fun x hx hx_ball ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hg0 : gradient r x = 0
    · simpa [hg0] using hB_nonneg
    · have hng_pos : 0 < ‖gradient r x‖ := norm_pos_iff.mpr hg0
      let y : EuclideanSpace ℝ (Fin n) := x + ((R / 2) / ‖gradient r x‖) • gradient r x
      have hy_ball : y ∈ Metric.closedBall x₀ R := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hx_ball ⊢
        have hstep : ‖y - x‖ = R / 2 := by
          simp only [y, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos (half_pos hR_pos) hng_pos)]
          exact div_mul_cancel₀ (R / 2) hng_pos.ne'
        calc ‖y - x₀‖ = ‖(y - x) + (x - x₀)‖ := by congr 1; abel
          _ ≤ ‖y - x‖ + ‖x - x₀‖ := norm_add_le _ _
          _ ≤ R / 2 + R / 2 := by linarith
          _ = R := add_halves R
      have hx_ballR : x ∈ Metric.closedBall x₀ R := by
        rw [Metric.mem_closedBall] at hx_ball ⊢
        linarith
      have hlow : 2 * r x₀ - M ≤ r x := by
        have hlip := abs_sub_le_of_convexOn_univ_le hr_conv hR_pos hM hx_ballR
        rw [Metric.mem_closedBall, dist_eq_norm] at hx_ballR
        have h1 : ((M - r x₀) / R) * ‖x - x₀‖ ≤ M - r x₀ := by
          calc ((M - r x₀) / R) * ‖x - x₀‖
              ≤ ((M - r x₀) / R) * R :=
                mul_le_mul_of_nonneg_left hx_ballR (div_nonneg (sub_nonneg.mpr hM0) hR_pos.le)
            _ = M - r x₀ := div_mul_cancel₀ _ hR_pos.ne'
        linarith [(abs_le.mp hlip).1]
      have hsg := hsubgrad x hx y
      have hinner : ⟪gradient r x, y - x⟫_ℝ = (R / 2) * ‖gradient r x‖ := by
        simp only [y, add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hng_pos.ne']
      rw [hinner] at hsg
      have hbound : (R / 2) * ‖gradient r x‖ ≤ 2 * (M - r x₀) := by linarith [hM y hy_ball]
      rw [le_div_iff₀ hR_pos]
      linarith
  by_contra hnot_cont
  rw [Metric.continuousWithinAt_iff] at hnot_cont
  push Not at hnot_cont
  obtain ⟨ε, hε_pos, hbad⟩ := hnot_cont
  have hex_seq : ∀ k : ℕ, ∃ x ∈ C,
      dist x x₀ < min (R / 2) (1 / ((k : ℝ) + 1)) ∧
        ε ≤ dist (gradient r x) (gradient r x₀) := fun k ↦
    hbad (min (R / 2) (1 / ((k : ℝ) + 1))) (lt_min (half_pos hR_pos) (by positivity))
  choose u huC hu_dist hu_sep using hex_seq
  have hu_tendsto : Tendsto u atTop (𝓝 x₀) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun k hk ↦ ?_⟩
    have hlt := lt_of_lt_of_le (hu_dist k) (min_le_right _ _)
    have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    linarith
  have hg_mem : ∀ k : ℕ, gradient r (u k) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) B :=
    fun k ↦ hgrad_bdd (u k) (huC k)
      (Metric.mem_closedBall.mpr (lt_of_lt_of_le (hu_dist k) (min_le_left _ _)).le)
  obtain ⟨g, _, φ, hφ_mono, hg_lim⟩ := (isCompact_closedBall _ B).tendsto_subseq hg_mem
  have hu_sub_lim : Tendsto (fun j ↦ u (φ j)) atTop (𝓝 x₀) :=
    hu_tendsto.comp hφ_mono.tendsto_atTop
  have hsep_lim : ε ≤ dist g (gradient r x₀) :=
    ge_of_tendsto' (hg_lim.dist tendsto_const_nhds) fun j ↦ hu_sep (φ j)
  have hg_subgrad : g ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun z ↦ (r z : EReal)) x₀ := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y ↦ ?_⟩
    simp only [innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hlim_lhs : Tendsto
        (fun j ↦ r (u (φ j)) + ⟪gradient r (u (φ j)), y - u (φ j)⟫_ℝ)
        atTop (𝓝 (r x₀ + ⟪g, y - x₀⟫_ℝ)) :=
      (hr_contAt.tendsto.comp hu_sub_lim).add (hg_lim.inner (tendsto_const_nhds.sub hu_sub_lim))
    have hle_lim : r x₀ + ⟪g, y - x₀⟫_ℝ ≤ r y :=
      le_of_tendsto' hlim_lhs fun j ↦ hsubgrad (u (φ j)) (huC (φ j)) y
    rw [real_inner_comm]
    exact hle_lim
  rw [subdifferential_coe_eq_singleton_gradient hr_conv (hr_diff x₀ hx₀),
    Set.mem_singleton_iff] at hg_subgrad
  subst hg_subgrad
  rw [dist_self] at hsep_lim
  linarith

private lemma isMonotoneOperatorOn_of_isMonotoneOperator {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hT : IsMonotoneOperator T) :
    GameTheory.IsMonotoneOperatorOn C T :=
  GameTheory.isMonotoneOperatorOn_iff.mpr fun x _ z _ ↦ (isMonotoneOperator_iff.mp hT) x z

private lemma isMonotoneOperatorOn_directSum {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {Fθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_mono : GameTheory.IsMonotoneOperatorOn C Fθ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    {r : EuclideanSpace ℝ (Fin n) → ℝ} (hr_conv : ConvexOn ℝ Set.univ r)
    (hr_diff : ∀ x ∈ C, DifferentiableAt ℝ r x) :
    GameTheory.IsMonotoneOperatorOn C (fun x ↦ Fθ x + ϱ • gradient r x) := by
  rw [GameTheory.isMonotoneOperatorOn_iff]
  intro x hx z hz
  have hF := (GameTheory.isMonotoneOperatorOn_iff.mp hF_mono) x hx z hz
  have hG := (GameTheory.isMonotoneOperatorOn_iff.mp
    (isMonotoneOperatorOn_gradient hr_conv hr_diff)) x hx z hz
  have hrew : (Fθ x + ϱ • gradient r x) - (Fθ z + ϱ • gradient r z) =
      (Fθ x - Fθ z) + ϱ • (gradient r x - gradient r z) := by rw [smul_sub]; abel
  rw [hrew, inner_add_left, real_inner_smul_left]
  exact add_nonneg hF (mul_nonneg hϱ hG)

private lemma isMonotoneOperatorOn_directOp {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {Fθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_mono : GameTheory.IsMonotoneOperatorOn C Fθ) (y : EuclideanSpace ℝ (Fin n))
    {ϱ : ℝ} (hϱ : 0 ≤ ϱ) {r : EuclideanSpace ℝ (Fin n) → ℝ}
    (hr_conv : ConvexOn ℝ Set.univ r) (hr_diff : ∀ x ∈ C, DifferentiableAt ℝ r x) :
    GameTheory.IsMonotoneOperatorOn C (fun x ↦ Fθ x - y + ϱ • gradient r x) := by
  have hsum := GameTheory.isMonotoneOperatorOn_iff.mp
    (isMonotoneOperatorOn_directSum hF_mono hϱ hr_conv hr_diff)
  rw [GameTheory.isMonotoneOperatorOn_iff]
  intro x hx z hz
  have hrew : (Fθ x - y + ϱ • gradient r x) - (Fθ z - y + ϱ • gradient r z) =
      (Fθ x + ϱ • gradient r x) - (Fθ z + ϱ • gradient r z) := by abel
  rw [hrew]
  exact hsum x hx z hz

private lemma isSetStronglyMonotone_directOp {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_conv : Convex ℝ C) {Fθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_mono : GameTheory.IsMonotoneOperatorOn C Fθ) (y : EuclideanSpace ℝ (Fin n))
    {ϱ μ : ℝ} (hϱ : 0 < ϱ) {r : EuclideanSpace ℝ (Fin n) → ℝ}
    (hr_sc : StrongConvexOn Set.univ μ r) (hr_diff : ∀ x ∈ C, DifferentiableAt ℝ r x) :
    MonotoneOperator.IsSetStronglyMonotone (ϱ * μ)
      (MonotoneOperator.opAdd
        (MonotoneOperator.restrictOp C (fun x ↦ Fθ x - y + ϱ • gradient r x))
        (VariationalAnalysis.convexNormalCone C)) := by
  have hgrad_sc :=
    (PaperLib.Optimization.FirstOrder.strongConvexOn_iff_inner_sub_le_of_hasGradientAt hC_conv
    (fun x hx ↦ (hr_diff x hx).hasGradientAt)).mp (strongConvexOn_subset_univ hC_conv hr_sc)
  rw [MonotoneOperator.isSetStronglyMonotone_iff]
  intro x₁ x₂ u₁ u₂ hu₁ hu₂
  rw [MonotoneOperator.mem_opAdd_iff] at hu₁ hu₂
  obtain ⟨_, ⟨hx₁, rfl⟩, v₁, hv₁, rfl⟩ := hu₁
  obtain ⟨_, ⟨hx₂, rfl⟩, v₂, hv₂, rfl⟩ := hu₂
  have hB : (ϱ * μ) * ‖x₁ - x₂‖ ^ 2 ≤
      ⟪x₁ - x₂, (Fθ x₁ - y + ϱ • gradient r x₁) - (Fθ x₂ - y + ϱ • gradient r x₂)⟫_ℝ := by
    rw [real_inner_comm]
    have hF := (GameTheory.isMonotoneOperatorOn_iff.mp hF_mono) x₁ hx₁ x₂ hx₂
    have hR := mul_le_mul_of_nonneg_left (hgrad_sc x₂ hx₂ x₁ hx₁) hϱ.le
    have hrew : (Fθ x₁ - y + ϱ • gradient r x₁) - (Fθ x₂ - y + ϱ • gradient r x₂) =
        (Fθ x₁ - Fθ x₂) + ϱ • (gradient r x₁ - gradient r x₂) := by rw [smul_sub]; abel
    rw [hrew, inner_add_left, real_inner_smul_left]
    linarith
  have hN : 0 ≤ ⟪x₁ - x₂, v₁ - v₂⟫_ℝ :=
    MonotoneOperator.isSetMonotone_convexNormalCone C hv₁ hv₂
  have hdiff : ((Fθ x₁ - y + ϱ • gradient r x₁) + v₁) -
      ((Fθ x₂ - y + ϱ • gradient r x₂) + v₂) =
      ((Fθ x₁ - y + ϱ • gradient r x₁) - (Fθ x₂ - y + ϱ • gradient r x₂)) + (v₁ - v₂) := by abel
  rw [hdiff, inner_add_right]
  linarith

private lemma exists_zero_of_isMaximalMonotone_of_effectiveDomain_subset {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_closed : IsClosed C)
    (hC_bdd : Bornology.IsBounded C)
    {T : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    (hT : MonotoneOperator.IsMaximalMonotone T) (hdom : ∀ x u, u ∈ T x → x ∈ C) :
    ∃ xHat, (0 : EuclideanSpace ℝ (Fin n)) ∈ T xHat := by
  have hC_comp : IsCompact C := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hC_closed, hC_bdd⟩
  let u : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ MonotoneOperator.resolvent T ((k : ℝ) + 1) 0
  let v : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ((k : ℝ) + 1)⁻¹ • (0 - u k)
  have hv_mem : ∀ k : ℕ, v k ∈ T (u k) := fun k ↦
    hT.sub_resolvent_mem (by positivity : (0 : ℝ) < (k : ℝ) + 1) 0
  obtain ⟨xHat, _, φ, hφ_mono, hu_lim⟩ :=
    hC_comp.tendsto_subseq fun k ↦ hdom (u k) (v k) (hv_mem k)
  have hinv_lim : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp
      hφ_mono.tendsto_atTop
  have hv_lim : Tendsto (fun k : ℕ ↦ v (φ k)) atTop (𝓝 (0 : EuclideanSpace ℝ (Fin n))) := by
    simpa [v] using hinv_lim.smul hu_lim.neg
  refine ⟨xHat, hT.mem_of_monotone fun w z hz ↦ ?_⟩
  exact ge_of_tendsto' ((hu_lim.sub tendsto_const_nhds).inner (hv_lim.sub tendsto_const_nhds))
    fun k ↦ hT.isSetMonotone (hv_mem (φ k)) hz

/-- Unique existence of a solution to the direct regularized inverse problem when $\varrho > 0$
and $r$ is $\mu$-strongly convex with $\mu > 0$. -/
theorem existsUnique_isDirectInverseSol_of_strongConvex {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C)
    {Fθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_mono : GameTheory.IsMonotoneOperatorOn C Fθ) (hF_cont : ContinuousOn Fθ C)
    {y : EuclideanSpace ℝ (Fin n)} {ϱ μ : ℝ} (hϱ : 0 < ϱ) (hμ : 0 < μ)
    {r : EuclideanSpace ℝ (Fin n) → ℝ} (hr_sc : StrongConvexOn Set.univ μ r)
    (hr_diff : ∀ x ∈ C, DifferentiableAt ℝ r x) :
    ∃! xHat, IsDirectInverseSol C Fθ y ϱ r xHat := by
  let B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ Fθ x - y + ϱ • gradient r x
  have hgrad_cont : ContinuousOn (gradient r) C :=
    continuousOn_gradient_of_convexOn_univ (convexOn_univ_of_strongConvexOn hμ.le hr_sc) hr_diff
  have hT_strong := isSetStronglyMonotone_directOp hC_conv hF_mono y hϱ hr_sc hr_diff
  have hB_mono : GameTheory.IsMonotoneOperatorOn C B := by
    rw [GameTheory.isMonotoneOperatorOn_iff]
    intro x hx z hz
    have hxz := (MonotoneOperator.isSetStronglyMonotone_iff.mp hT_strong)
      (x := x) (y := z) (u := B x + 0) (v := B z + 0)
      ⟨B x, ⟨hx, rfl⟩, 0, VariationalAnalysis.zero_mem_convexNormalCone hx, rfl⟩
      ⟨B z, ⟨hz, rfl⟩, 0, VariationalAnalysis.zero_mem_convexNormalCone hz, rfl⟩
    simp only [add_zero] at hxz
    rw [real_inner_comm]
    exact le_trans (mul_nonneg (mul_pos hϱ hμ).le (sq_nonneg _)) hxz
  have hB_cont : ContinuousOn B C :=
    (hF_cont.sub continuousOn_const).add (hgrad_cont.const_smul ϱ)
  have hT_max := MonotoneOperator.isMaximalMonotone_opAdd_restrictOp_convexNormalCone
    hC_ne hC_closed hC_conv hB_mono hB_cont
  have huniq := VariationalAnalysis.existsUnique_mem_of_isMaximalMonotone_isSetStronglyMonotone
    hT_max (mul_pos hϱ hμ) hT_strong 0
  rw [MonotoneOperator.opAdd_restrictOp_convexNormalCone_eq] at huniq
  simpa only [isDirectInverseSol_iff] using huniq

/-- Existence of a solution to the direct regularized inverse problem when the constraint set
$C$ is bounded (hence compact). -/
theorem exists_isDirectInverseSol_of_isBounded {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hC_bdd : Bornology.IsBounded C)
    {Fθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF_cont : ContinuousOn Fθ C)
    {y : EuclideanSpace ℝ (Fin n)} {ϱ : ℝ}
    {r : EuclideanSpace ℝ (Fin n) → ℝ} (hgrad_cont : ContinuousOn (gradient r) C) :
    ∃ xHat, IsDirectInverseSol C Fθ y ϱ r xHat := by
  have hC_comp : IsCompact C := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hC_closed, hC_bdd⟩
  have hG_cont : ContinuousOn (fun x ↦ Fθ x - y + ϱ • gradient r x) C :=
    (hF_cont.sub continuousOn_const).add (hgrad_cont.const_smul ϱ)
  obtain ⟨xHat, hxHat⟩ :=
    GameTheory.exists_isVariationalInequalitySol_of_compact_convex hC_ne hC_comp hC_conv hG_cont
  exact ⟨xHat, isDirectInverseSol_iff_isVariationalInequalitySol.mpr hxHat⟩

/-- Existence of a solution to the direct regularized inverse problem under either strong
convexity of the regularizer with positive weight $\varrho > 0$, or boundedness of the
constraint set $C$. -/
theorem exists_isDirectInverseSol {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C)
    {Fθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_mono : GameTheory.IsMonotoneOperatorOn C Fθ) (hF_cont : ContinuousOn Fθ C)
    {y : EuclideanSpace ℝ (Fin n)} {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    {r : EuclideanSpace ℝ (Fin n) → ℝ} (hr_conv : ConvexOn ℝ Set.univ r)
    (hr_diff : ∀ x ∈ C, DifferentiableAt ℝ r x)
    (hcase : (0 < ϱ ∧ ∃ μ > (0 : ℝ), StrongConvexOn Set.univ μ r) ∨ Bornology.IsBounded C) :
    ∃ xHat, IsDirectInverseSol C Fθ y ϱ r xHat := by
  let B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ Fθ x - y + ϱ • gradient r x
  have hgrad_cont : ContinuousOn (gradient r) C :=
    continuousOn_gradient_of_convexOn_univ hr_conv hr_diff
  have hB_mono := isMonotoneOperatorOn_directOp hF_mono y hϱ hr_conv hr_diff
  have hB_cont : ContinuousOn B C :=
    (hF_cont.sub continuousOn_const).add (hgrad_cont.const_smul ϱ)
  have hT_max := MonotoneOperator.isMaximalMonotone_opAdd_restrictOp_convexNormalCone
    hC_ne hC_closed hC_conv hB_mono hB_cont
  have hex : ∃ xHat,
      (0 : EuclideanSpace ℝ (Fin n)) ∈
        MonotoneOperator.opAdd (MonotoneOperator.restrictOp C B)
          (VariationalAnalysis.convexNormalCone C) xHat := by
    rcases hcase with ⟨hϱ_pos, μ, hμ_pos, hr_sc⟩ | hC_bdd
    · obtain ⟨xHat, hxHat, _⟩ :=
        VariationalAnalysis.existsUnique_mem_of_isMaximalMonotone_isSetStronglyMonotone hT_max
          (mul_pos hϱ_pos hμ_pos)
          (isSetStronglyMonotone_directOp hC_conv hF_mono y hϱ_pos hr_sc hr_diff) 0
      exact ⟨xHat, hxHat⟩
    · refine exists_zero_of_isMaximalMonotone_of_effectiveDomain_subset hC_closed hC_bdd hT_max
        fun x u hu ↦ ?_
      obtain ⟨_, ⟨hxC, _⟩, _, _, _⟩ := MonotoneOperator.mem_opAdd_iff.mp hu
      exact hxC
  rw [MonotoneOperator.opAdd_restrictOp_convexNormalCone_eq] at hex
  simpa only [isDirectInverseSol_iff] using hex

end DirectExistence

/-! ### Projected FBF Convergence for the Direct Inverse Problem -/

section DirectConvergence

/-- Convergence of the projected forward–backward–forward algorithm with Armijo–Goldstein
backtracking for the direct regularized inverse problem. -/
theorem tendsto_of_isProjectedFBFSeq_directInverse {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {Fθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_mono : GameTheory.IsMonotoneOperatorOn C Fθ) (hF_cont : ContinuousOn Fθ C)
    {y : EuclideanSpace ℝ (Fin n)} {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    {r : EuclideanSpace ℝ (Fin n) → ℝ} (hr_conv : ConvexOn ℝ Set.univ r)
    (hr_diff : ∀ x ∈ C, DifferentiableAt ℝ r x)
    (hsol : ∃ xHat, IsDirectInverseSol C Fθ y ϱ r xHat)
    {σ β θ : ℝ} (hσ : 0 < σ) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {γ : ℕ → ℝ} {x z : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : IsProjectedFBFSeq C (fun u ↦ -⟪y, u⟫_ℝ) (fun u ↦ Fθ u + ϱ • gradient r u) γ x z)
    (harm : ∀ k : ℕ, γ k = MonotoneOperator.tsengArmijoStepsize
      (VariationalAnalysis.charIndicator C)
      (fun u ↦ Fθ u - y + ϱ • gradient r u) σ β θ (x k)) :
    ∃ xHat, IsDirectInverseSol C Fθ y ϱ r xHat ∧ xHat ∈ C ∧ Tendsto x atTop (𝓝 xHat) := by
  have hgrad_cont : ContinuousOn (gradient r) C :=
    continuousOn_gradient_of_convexOn_univ hr_conv hr_diff
  have hh_grad_cont :
      ContinuousOn (gradient (fun v : EuclideanSpace ℝ (Fin n) ↦ -⟪y, v⟫_ℝ)) C := by
    have hfun : gradient (fun v : EuclideanSpace ℝ (Fin n) ↦ -⟪y, v⟫_ℝ) = fun _ ↦ -y :=
      funext fun u ↦ gradient_neg_inner y u
    rw [hfun]
    exact continuousOn_const
  have hsol_main : ∃ xHat,
      IsMainInclusionSol C (fun u ↦ -⟪y, u⟫_ℝ) (fun u ↦ Fθ u + ϱ • gradient r u) xHat := by
    obtain ⟨xHat, hxHat⟩ := hsol
    exact ⟨xHat, isDirectInverseSol_iff_isMainInclusionSol.mp hxHat⟩
  have hfun_eq :
      (fun u : EuclideanSpace ℝ (Fin n) ↦
          Fθ u + ϱ • gradient r u + gradient (fun v ↦ -⟪y, v⟫_ℝ) u) =
        (fun u ↦ Fθ u - y + ϱ • gradient r u) := by
    funext u; rw [gradient_neg_inner]; abel
  obtain ⟨xHat, hxHat_main, hxHat_C, hlim⟩ :=
    tendsto_of_isProjectedFBFSeq_armijo hC_closed hC_conv (convexOn_neg_inner y)
      (fun u _ ↦ (hasGradientAt_neg_inner y u).differentiableAt) hh_grad_cont
      (isMonotoneOperatorOn_directSum hF_mono hϱ hr_conv hr_diff)
      (hF_cont.add (hgrad_cont.const_smul ϱ)) hsol_main hσ hβ₀ hβ₁ hθ₀ hθ₁ hseq
      (fun k ↦ by rw [hfun_eq]; exact harm k)
  exact ⟨xHat, isDirectInverseSol_iff_isMainInclusionSol.mpr hxHat_main, hxHat_C, hlim⟩

/-- Convergence of the projected forward–backward–forward algorithm with Armijo–Goldstein
backtracking for the direct regularized inverse problem when existence is guaranteed either by
strong convexity of $r$ with $\varrho > 0$ or by boundedness of $C$. -/
theorem tendsto_of_isProjectedFBFSeq_directInverse_of_prop41 {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C)
    {Fθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_mono : GameTheory.IsMonotoneOperatorOn C Fθ) (hF_cont : ContinuousOn Fθ C)
    {y : EuclideanSpace ℝ (Fin n)} {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    {r : EuclideanSpace ℝ (Fin n) → ℝ} (hr_conv : ConvexOn ℝ Set.univ r)
    (hr_diff : ∀ x ∈ C, DifferentiableAt ℝ r x)
    (hcase : (0 < ϱ ∧ ∃ μ > (0 : ℝ), StrongConvexOn Set.univ μ r) ∨ Bornology.IsBounded C)
    {σ β θ : ℝ} (hσ : 0 < σ) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {γ : ℕ → ℝ} {x z : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : IsProjectedFBFSeq C (fun u ↦ -⟪y, u⟫_ℝ) (fun u ↦ Fθ u + ϱ • gradient r u) γ x z)
    (harm : ∀ k : ℕ, γ k = MonotoneOperator.tsengArmijoStepsize
      (VariationalAnalysis.charIndicator C)
      (fun u ↦ Fθ u - y + ϱ • gradient r u) σ β θ (x k)) :
    ∃ xHat, IsDirectInverseSol C Fθ y ϱ r xHat ∧ xHat ∈ C ∧ Tendsto x atTop (𝓝 xHat) :=
  tendsto_of_isProjectedFBFSeq_directInverse hC_closed hC_conv hF_mono hF_cont hϱ hr_conv
    hr_diff
    (exists_isDirectInverseSol hC_ne hC_closed hC_conv hF_mono hF_cont hϱ hr_conv hr_diff hcase)
    hσ hβ₀ hβ₁ hθ₀ hθ₁ hseq harm

end DirectConvergence

/-! ### Interior Normal Cone and Zero-Regularization Inversion -/

section InteriorInversion

/-- At any interior point $x \in \mathrm{int}(C)$, the convex normal cone $N_C(x)$ collapses to
the singleton $\{0\}$. -/
theorem convexNormalCone_eq_singleton_zero_of_mem_interior {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ interior C) :
    VariationalAnalysis.convexNormalCone C x = {0} := by
  ext v
  rw [VariationalAnalysis.mem_convexNormalCone_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hv⟩
    obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    let t : ℝ := (ε / 2) / (‖v‖ + 1)
    have ht_pos : 0 < t := by positivity
    have hdist : dist (x + t • v) x < ε := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      dsimp only [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < ‖v‖ + 1)]
      nlinarith [norm_nonneg v]
    have hle := hv (x + t • v) (hball hdist)
    rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have hsq : ‖v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle ht_pos
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])
  · rintro rfl
    exact ⟨interior_subset hx, fun _ _ ↦ by simp⟩

private lemma apply_eq_target_of_isDirectInverseSol_zero_reg {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (Fθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} {r : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hsol : IsDirectInverseSol C Fθ y 0 r xStar) (hxStar : xStar ∈ interior C) :
    Fθ xStar = y := by
  rw [isDirectInverseSol_iff, MonotoneOperator.mem_opAdd_iff] at hsol
  obtain ⟨u, hu, v, hv, h0⟩ := hsol
  rw [MonotoneOperator.mem_ofFun_iff, zero_smul, add_zero] at hu
  rw [convexNormalCone_eq_singleton_zero_of_mem_interior hxStar, Set.mem_singleton_iff] at hv
  subst hu; subst hv
  rw [add_zero] at h0
  exact sub_eq_zero.mp h0

/-- When $y = F_\theta(\overline{x})$, $\varrho = 0$, and an interior solution
$x^* \in \mathrm{int}(C)$ solves the direct inverse problem, exact data consistency
$F_\theta(x^*) = F_\theta(\overline{x})$ holds. -/
theorem apply_eq_of_isDirectInverseSol_zero_reg {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {Fθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xBar : EuclideanSpace ℝ (Fin n)} {r : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hsol : IsDirectInverseSol C Fθ (Fθ xBar) 0 r xStar) (hxStar : xStar ∈ interior C) :
    Fθ xStar = Fθ xBar :=
  apply_eq_target_of_isDirectInverseSol_zero_reg Fθ hsol hxStar

/-- If in addition $F_\theta$ is injective, any zero-regularization interior solution recovers
the ground truth exactly: $x^* = \overline{x}$. -/
theorem eq_of_isDirectInverseSol_zero_reg_of_injective {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {Fθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_inj : Function.Injective Fθ)
    {xBar : EuclideanSpace ℝ (Fin n)} {r : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hsol : IsDirectInverseSol C Fθ (Fθ xBar) 0 r xStar) (hxStar : xStar ∈ interior C) :
    xStar = xBar :=
  hF_inj (apply_eq_of_isDirectInverseSol_zero_reg hsol hxStar)

end InteriorInversion

/-! ### Least-Squares Regularized Approach -/

section LeastSquares

/-- Reformulation of the least-squares regularized inverse problem as an instance of the direct
regularized inverse problem with operator $(F^{\mathrm{lin}})^\top F_\theta$ and data
$(F^{\mathrm{lin}})^\top y$. -/
theorem isLeastSquaresInverseSol_iff_isDirectInverseSol {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {Flin : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {Fθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} {ϱ : ℝ} {r : EuclideanSpace ℝ (Fin n) → ℝ}
    {xTilde : EuclideanSpace ℝ (Fin n)} :
    IsLeastSquaresInverseSol C Flin Fθ y ϱ r xTilde ↔
      IsDirectInverseSol C (fun x ↦ Flin.adjoint (Fθ x)) (Flin.adjoint y) ϱ r xTilde :=
  Iff.rfl

/-- Unique existence of a solution to the least-squares regularized inverse problem when
$\varrho > 0$ and $r$ is $\mu$-strongly convex with $\mu > 0$. -/
theorem existsUnique_isLeastSquaresInverseSol_of_strongConvex {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C)
    {Flin : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {Fθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_mono : GameTheory.IsMonotoneOperatorOn C (fun x ↦ Flin.adjoint (Fθ x)))
    (hF_cont : ContinuousOn (fun x ↦ Flin.adjoint (Fθ x)) C)
    {y : EuclideanSpace ℝ (Fin n)} {ϱ μ : ℝ} (hϱ : 0 < ϱ) (hμ : 0 < μ)
    {r : EuclideanSpace ℝ (Fin n) → ℝ} (hr_sc : StrongConvexOn Set.univ μ r)
    (hr_diff : ∀ x ∈ C, DifferentiableAt ℝ r x) :
    ∃! xTilde, IsLeastSquaresInverseSol C Flin Fθ y ϱ r xTilde := by
  simpa only [isLeastSquaresInverseSol_iff_isDirectInverseSol] using
    existsUnique_isDirectInverseSol_of_strongConvex hC_ne hC_closed hC_conv hF_mono hF_cont
      (y := Flin.adjoint y) hϱ hμ hr_sc hr_diff

/-- Existence of a solution to the least-squares regularized inverse problem under either strong
convexity of $r$ with $\varrho > 0$ or boundedness of $C$. -/
theorem exists_isLeastSquaresInverseSol {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C)
    {Flin : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {Fθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_mono : GameTheory.IsMonotoneOperatorOn C (fun x ↦ Flin.adjoint (Fθ x)))
    (hF_cont : ContinuousOn (fun x ↦ Flin.adjoint (Fθ x)) C)
    {y : EuclideanSpace ℝ (Fin n)} {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    {r : EuclideanSpace ℝ (Fin n) → ℝ} (hr_conv : ConvexOn ℝ Set.univ r)
    (hr_diff : ∀ x ∈ C, DifferentiableAt ℝ r x)
    (hcase : (0 < ϱ ∧ ∃ μ > (0 : ℝ), StrongConvexOn Set.univ μ r) ∨ Bornology.IsBounded C) :
    ∃ xTilde, IsLeastSquaresInverseSol C Flin Fθ y ϱ r xTilde := by
  simpa only [isLeastSquaresInverseSol_iff_isDirectInverseSol] using
    exists_isDirectInverseSol hC_ne hC_closed hC_conv hF_mono hF_cont
      (y := Flin.adjoint y) hϱ hr_conv hr_diff hcase

/-- Existence of a solution to the standard linear least-squares regularized inverse problem
($F_\theta = F^{\mathrm{lin}}$), where monotonicity and continuity of
$(F^{\mathrm{lin}})^\top F^{\mathrm{lin}}$ hold automatically. -/
theorem exists_isLeastSquaresInverseSol_linear {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C)
    (Flin : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    {r : EuclideanSpace ℝ (Fin n) → ℝ} (hr_conv : ConvexOn ℝ Set.univ r)
    (hr_diff : ∀ x ∈ C, DifferentiableAt ℝ r x)
    (hcase : (0 < ϱ ∧ ∃ μ > (0 : ℝ), StrongConvexOn Set.univ μ r) ∨ Bornology.IsBounded C) :
    ∃ xTilde, IsLeastSquaresInverseSol C Flin Flin y ϱ r xTilde :=
  exists_isLeastSquaresInverseSol hC_ne hC_closed hC_conv
    (isMonotoneOperatorOn_of_isMonotoneOperator (isMonotoneOperator_adjoint_comp_self Flin))
    (Flin.adjoint.continuous.comp Flin.continuous).continuousOn
    hϱ hr_conv hr_diff hcase

/-- Existence of a solution to the least-squares regularized inverse problem for the
single-kernel nonlinear saturation measurement model ($K = 1$, $\delta \ge 0$). -/
theorem exists_isLeastSquaresInverseSol_measurementOp_one {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {δ : ℝ} (hδ : 0 ≤ δ)
    (L : Fin 1 → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    {r : EuclideanSpace ℝ (Fin n) → ℝ} (hr_conv : ConvexOn ℝ Set.univ r)
    (hr_diff : ∀ x ∈ C, DifferentiableAt ℝ r x)
    (hcase : (0 < ϱ ∧ ∃ μ > (0 : ℝ), StrongConvexOn Set.univ μ r) ∨ Bornology.IsBounded C) :
    ∃ xTilde,
      IsLeastSquaresInverseSol C (measurementLin δ L) (measurementOp δ L) y ϱ r xTilde :=
  exists_isLeastSquaresInverseSol hC_ne hC_closed hC_conv
    (isMonotoneOperatorOn_of_isMonotoneOperator
      (isMonotoneOperator_measurementLin_adjoint_comp_measurementOp_one hδ L))
    ((measurementLin δ L).adjoint.continuous.comp (continuous_measurementOp δ L)).continuousOn
    hϱ hr_conv hr_diff hcase

/-- Convergence of the projected forward–backward–forward algorithm with Armijo–Goldstein
backtracking for the least-squares regularized inverse problem. -/
theorem tendsto_of_isProjectedFBFSeq_leastSquares {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {Flin : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {Fθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_mono : GameTheory.IsMonotoneOperatorOn C (fun x ↦ Flin.adjoint (Fθ x)))
    (hF_cont : ContinuousOn (fun x ↦ Flin.adjoint (Fθ x)) C)
    {y : EuclideanSpace ℝ (Fin n)} {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    {r : EuclideanSpace ℝ (Fin n) → ℝ} (hr_conv : ConvexOn ℝ Set.univ r)
    (hr_diff : ∀ x ∈ C, DifferentiableAt ℝ r x)
    (hsol : ∃ xTilde, IsLeastSquaresInverseSol C Flin Fθ y ϱ r xTilde)
    {σ β θ : ℝ} (hσ : 0 < σ) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {γ : ℕ → ℝ} {x z : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : IsProjectedFBFSeq C (fun u ↦ -⟪Flin.adjoint y, u⟫_ℝ)
      (fun u ↦ Flin.adjoint (Fθ u) + ϱ • gradient r u) γ x z)
    (harm : ∀ k : ℕ, γ k = MonotoneOperator.tsengArmijoStepsize
      (VariationalAnalysis.charIndicator C)
      (fun u ↦ Flin.adjoint (Fθ u) - Flin.adjoint y + ϱ • gradient r u) σ β θ (x k)) :
    ∃ xTilde,
      IsLeastSquaresInverseSol C Flin Fθ y ϱ r xTilde ∧ xTilde ∈ C ∧
        Tendsto x atTop (𝓝 xTilde) := by
  simpa only [isLeastSquaresInverseSol_iff_isDirectInverseSol] using
    tendsto_of_isProjectedFBFSeq_directInverse hC_closed hC_conv hF_mono hF_cont
      (y := Flin.adjoint y) hϱ hr_conv hr_diff hsol hσ hβ₀ hβ₁ hθ₀ hθ₁ hseq harm

/-- For a zero-regularization interior solution $x^* \in \mathrm{int}(C)$ of the least-squares
inverse problem, normal-equation consistency $(F^{\mathrm{lin}})^\top F_\theta(x^*) =
(F^{\mathrm{lin}})^\top y$ holds. -/
theorem adjoint_apply_eq_of_isLeastSquaresInverseSol_zero_reg {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {Flin : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {Fθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} {r : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hsol : IsLeastSquaresInverseSol C Flin Fθ y 0 r xStar) (hxStar : xStar ∈ interior C) :
    Flin.adjoint (Fθ xStar) = Flin.adjoint y :=
  apply_eq_target_of_isDirectInverseSol_zero_reg (fun x ↦ Flin.adjoint (Fθ x))
    (isLeastSquaresInverseSol_iff_isDirectInverseSol.mp hsol) hxStar

end LeastSquares

/-! ### Joint Non-Vacuity Witnesses -/

section Witnesses

/-- Joint non-vacuity witness for the bounded-constraint regime on $\mathbb{R}^2$: with the
compact convex ball $C = \overline{B}(0, 1)$, nonlinear saturation operator $F_\theta = S_1$,
smoothed TV regularizer $r = \mathrm{smoothTV}(\nabla_h, 0, 1)$ for the forward difference
$\nabla_h(z_0, z_1) = (z_0 - z_1, 0)$, weight $\varrho = 1/2$, and data $y = (1/2, 1/2)$,
there exists a solution to the direct inverse problem and the Armijo–Goldstein projected FBF
sequence initialized at $(1, 0)$ converges to a solution in $C$. -/
theorem exists_nontrivial_directInverse_bounded_smoothTV_witness :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let Fθ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := saturationOp 1
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]
    let ϱ : ℝ := 1 / 2
    ∃ Dh : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ z, (Dh z).ofLp 0 = z.ofLp 0 - z.ofLp 1 ∧ (Dh z).ofLp 1 = 0) ∧
      Fθ 0 ≠ 0 ∧
      (∃ xSol, IsDirectInverseSol C Fθ y ϱ (smoothTV Dh 0 1) xSol) ∧
      ∃ (γ : ℕ → ℝ) (x z : ℕ → EuclideanSpace ℝ (Fin 2)) (xHat : EuclideanSpace ℝ (Fin 2)),
        x 0 = WithLp.toLp 2 ![(1 : ℝ), 0] ∧
        IsProjectedFBFSeq C (fun u ↦ -⟪y, u⟫_ℝ)
          (fun u ↦ Fθ u + ϱ • gradient (smoothTV Dh 0 1) u) γ x z ∧
        (∀ k : ℕ, γ k = MonotoneOperator.tsengArmijoStepsize
          (VariationalAnalysis.charIndicator C)
          (fun u ↦ Fθ u - y + ϱ • gradient (smoothTV Dh 0 1) u)
          (1 / 2) (1 / 2) (1 / 2) (x k)) ∧
        IsDirectInverseSol C Fθ y ϱ (smoothTV Dh 0 1) xHat ∧
        xHat ∈ C ∧
        Tendsto x atTop (𝓝 xHat) := by
  intro C Fθ y ϱ
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let Dh : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    e.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i ↦ if i = 0 then p₀ - p₁ else 0)
  have hDh_apply : ∀ z : EuclideanSpace ℝ (Fin 2),
      (Dh z).ofLp 0 = z.ofLp 0 - z.ofLp 1 ∧ (Dh z).ofLp 1 = 0 := fun z ↦
    ⟨by simp [Dh, e, p₀, p₁], by simp [Dh, e, p₀, p₁]⟩
  have hF0_ne : Fθ 0 ≠ 0 := by
    intro h0
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    have hpos : 0 < saturationScalar 1 0 := (saturationScalar_mem_Ioo 1 0).1
    simp [Fθ] at hcoord
    linarith
  have hC_ne : C.Nonempty := ⟨0, by simp [C]⟩
  have hC_closed : IsClosed C := isClosed_closedBall
  have hC_conv : Convex ℝ C := convex_closedBall 0 1
  have hF_mono : GameTheory.IsMonotoneOperatorOn C Fθ :=
    isMonotoneOperatorOn_of_isMonotoneOperator (isMonotoneOperator_saturationOp zero_le_one)
  have hF_cont : ContinuousOn Fθ C := (continuous_saturationOp 1).continuousOn
  have hr_conv := convexOn_smoothTV Dh 0 zero_le_one
  have hr_diff : ∀ u ∈ C, DifferentiableAt ℝ (smoothTV Dh 0 1) u := fun u _ ↦
    differentiable_smoothTV Dh 0 one_pos u
  have hsol : ∃ xSol, IsDirectInverseSol C Fθ y ϱ (smoothTV Dh 0 1) xSol :=
    exists_isDirectInverseSol hC_ne hC_closed hC_conv hF_mono hF_cont
      (by norm_num : (0 : ℝ) ≤ ϱ) hr_conv hr_diff (Or.inr Metric.isBounded_closedBall)
  let B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ Fθ u - y + ϱ • gradient (smoothTV Dh 0 1) u
  let step : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u ↦
    let g := MonotoneOperator.tsengArmijoStepsize
      (VariationalAnalysis.charIndicator C) B (1 / 2) (1 / 2) (1 / 2) u
    let w := Metric.nearestPointProj C (u - g • B u)
    Metric.nearestPointProj C (w - g • (B w - B u))
  let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
    Nat.rec (WithLp.toLp 2 ![(1 : ℝ), 0]) (fun _ prev ↦ step prev)
  let γ : ℕ → ℝ := fun k ↦
    MonotoneOperator.tsengArmijoStepsize
      (VariationalAnalysis.charIndicator C) B (1 / 2) (1 / 2) (1 / 2) (x k)
  let z : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    Metric.nearestPointProj C (x k - γ k • B (x k))
  have hseq : IsProjectedFBFSeq C (fun u ↦ -⟪y, u⟫_ℝ)
      (fun u ↦ Fθ u + ϱ • gradient (smoothTV Dh 0 1) u) γ x z := by
    rw [isProjectedFBFSeq_iff]
    intro k
    have ha : ∀ u : EuclideanSpace ℝ (Fin 2),
        Fθ u + ϱ • gradient (smoothTV Dh 0 1) u + gradient (fun v ↦ -⟪y, v⟫_ℝ) u = B u :=
      fun u ↦ by rw [gradient_neg_inner]; dsimp only [B]; abel
    rw [ha (x k), ha (z k)]
    exact ⟨rfl, rfl⟩
  obtain ⟨xHat, hxHat_sol, hxHat_C, hlim⟩ :=
    tendsto_of_isProjectedFBFSeq_directInverse hC_closed hC_conv hF_mono hF_cont
      (by norm_num : (0 : ℝ) ≤ ϱ) hr_conv hr_diff hsol
      (σ := 1 / 2) (β := 1 / 2) (θ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hseq (fun _ ↦ rfl)
  exact ⟨Dh, hDh_apply, hF0_ne, hsol, γ, x, z, xHat, rfl, hseq, fun _ ↦ rfl,
    hxHat_sol, hxHat_C, hlim⟩

/-- Joint non-vacuity witness for the strongly convex unbounded-constraint regime on
$\mathbb{R}^2$: on $C = \mathbb{R}^2$ with nonlinear saturation operator $F_\theta = S_1$,
strongly convex regularizer $r(x) = \frac{1}{2}\|x\|^2$, weight $\varrho = 1$, and data
$y = (1, 0)$, the direct inverse problem has a unique solution, which is nonzero. -/
theorem exists_nontrivial_directInverse_strongConvex_witness :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let Fθ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := saturationOp 1
    let r : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    ¬ Bornology.IsBounded C ∧
    (∃! xHat, IsDirectInverseSol C Fθ y 1 r xHat) ∧
    ∃ xHat, xHat ≠ 0 ∧ IsDirectInverseSol C Fθ y 1 r xHat := by
  intro C Fθ r y
  have hnot_bdd : ¬ Bornology.IsBounded C := by
    intro hbdd
    obtain ⟨R, hR⟩ :=
      (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))).mp hbdd
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![max R 0 + 1, 0]
    have hu_mem : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := hR (Set.mem_univ u)
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq] at hu_mem
    have hpos : 0 ≤ max R 0 + 1 := by positivity
    simp only [Fin.sum_univ_two, u, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      abs_of_nonneg hpos, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, Real.sqrt_sq hpos] at hu_mem
    linarith [le_max_left R 0]
  have hr_grad : ∀ x : EuclideanSpace ℝ (Fin 2), HasGradientAt r x x := fun x ↦ by
    rw [PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL]
    convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ) using 1
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have hr_grad_eq : gradient r = id := funext fun x ↦ (hr_grad x).gradient
  have hr_sc : StrongConvexOn Set.univ (1 : ℝ) r :=
    (PaperLib.Optimization.FirstOrder.strongConvexOn_iff_inner_sub_le_of_hasGradientAt
      convex_univ
      (fun x _ ↦ hr_grad x)).mpr fun x _ z _ ↦ by
        rw [one_mul, real_inner_self_eq_norm_sq]
  have huniq : ∃! xHat, IsDirectInverseSol C Fθ y 1 r xHat :=
    existsUnique_isDirectInverseSol_of_strongConvex Set.univ_nonempty isClosed_univ convex_univ
      (isMonotoneOperatorOn_of_isMonotoneOperator (isMonotoneOperator_saturationOp zero_le_one))
      (continuous_saturationOp 1).continuousOn one_pos one_pos hr_sc
      (fun x _ ↦ (hr_grad x).differentiableAt)
  have ⟨xHat, hxHat_sol, _⟩ := huniq
  have hxHat_ne : xHat ≠ 0 := by
    intro h0
    subst h0
    rw [isDirectInverseSol_iff, MonotoneOperator.mem_opAdd_iff] at hxHat_sol
    obtain ⟨u, hu, v, hv, hsum⟩ := hxHat_sol
    rw [MonotoneOperator.mem_ofFun_iff, hr_grad_eq, id_eq, smul_zero, add_zero] at hu
    have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior C := by simp [C]
    rw [convexNormalCone_eq_singleton_zero_of_mem_interior h0_int, Set.mem_singleton_iff] at hv
    subst hu; subst hv
    rw [add_zero] at hsum
    have hcoord := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) (sub_eq_zero.mp hsum)
    have hlt : saturationScalar 1 0 < 1 := (saturationScalar_mem_Ioo 1 0).2
    simp [Fθ, y] at hcoord
    linarith
  exact ⟨hnot_bdd, huniq, xHat, hxHat_ne, hxHat_sol⟩

end Witnesses

end Papers.arxiv_2404_00390
