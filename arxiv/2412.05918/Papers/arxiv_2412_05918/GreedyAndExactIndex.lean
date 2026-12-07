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
# Semi-Greedy NNSPCA Criticality and Exactness Property for Sparse Index Tracking

This module formalizes the geometric optimality results of Sections 2, 9.2, and 10.1 of
Yuan–Yuan–Sun (`arXiv:2412.05918v2`):

1. **Problem (1) instantiations for SIT and NNSPCA**: exact quadratic Taylor identities,
   Fréchet gradients, `ContDiff ℝ 1`, `ConvexOn`, `HasGlobalLipGrad`, and `IsStructuredProblem`
   proofs for `leastSquaresObj`, `nnspcaQuadObj`, and `nnspcaGreedyObj`.
2. **Unit-sphere limiting normal cone & NNSPCA criticality (`theo: greedy2`)**: characterization
   of `VariationalAnalysis.innerFrechetNormalCone` and `VariationalAnalysis.innerLimitingNormalCone`
   on `Metric.sphere 0 1`, complementary slackness of `sepSubdiff (nnspcaHCoord lam)`, and the
   Hadamard optimality condition for NNSPCA critical points.
3. **Exactness property for SIT (`theo:excat:index`)**: direct variational proof (without
   requiring `Q ≻ 0` or dividing by `α`) that every CWS-point `xddot` for Sparse Index Tracking
   under `λ > 2 ‖∇ f(xddot)‖_∞` satisfies `|(supportIndices xddot)| ≤ s` with
   `‖xddot‖_{[s]} = ‖xddot‖_1 = 1` and gradient equalization on `supportIndices xddot`.

## Main declarations

* Problem instantiations: `leastSquaresObj_taylor_eq`, `hasGradientAt_leastSquaresObj`,
  `gradient_leastSquaresObj`, `hasGlobalLipGrad_leastSquaresObj`, `convexOn_leastSquaresObj`,
  `contDiff_leastSquaresObj`, `isStructuredProblem_sit`, `nnspcaGreedyObj`, `nnspcaQuadObj`,
  `isStructuredProblem_nnspca_of_posSemidef`, `isStructuredProblem_nnspca`.
* Sphere normal cone and NNSPCA (`theo: greedy2`): `sphereConstraint`,
  `feasibleSet_sphereConstraint`, `innerFrechetNormalCone_sphere_subset`,
  `innerLimitingNormalCone_sphere_subset`, `nnspca_subdiff_hadamard_eq`, `theo_greedy2`,
  `theo_greedy2_nnspca_greedy`, `theo_greedy2_nnspca_quad`.
* Exactness for SIT (`theo:excat:index`): `supportIndices`, `linfNorm`,
  `theo_exact_index_one_of_grad_diff`, `theo_exact_index_one`, `theo_exact_index_two_of_card_le`,
  `theo_exact_index_two`, `theo_exact_index`, `theo_exact_index_leastSquares`.

## Source correspondence

* Section 2.1 (`plb:app:topk`, L325–331): `hasGlobalLipGrad_leastSquaresObj`,
  `isStructuredProblem_sit`.
* Section 2.2 (`plb:app:nnspca2`, L332–339): `nnspcaQuadObj`, `isStructuredProblem_nnspca`.
* Section 9.2 (`pbl:greedy:nnpca`, `theo: greedy2`, L949–974): `sphereConstraint`,
  `innerFrechetNormalCone_sphere_subset`, `innerLimitingNormalCone_sphere_subset`,
  `nnspca_subdiff_hadamard_eq`, `theo_greedy2`, `theo_greedy2_nnspca_greedy`.
* Section 10.1 (`plb:geo:topk`, `theo:excat:index` (i)–(ii), L1017–1037; Appendix C, L2054–2078):
  `supportIndices`, `linfNorm`, `theo_exact_index_one`, `theo_exact_index_two`,
  `theo_exact_index`, `theo_exact_index_leastSquares`.

## Formalization Notes

None for the statements formalized here; the Section 10.1 proof is formalized directly via
small feasible coordinate-pair perturbations without dividing by `α = Q_ii + Q_jj - 2 Q_ij + 2 θ`
or assuming `α > 0`.
-/

public section

namespace Papers.arxiv_2412_05918

open Filter Finset Function Set
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal Topology

section ProblemInstances

variable {m n s : ℕ}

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

private lemma quadForm_transpose_mul_self_le (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm (Aᵀ * A) x ≤ ‖A‖ ^ 2 * ‖x‖ ^ 2 := by
  rw [quadForm_transpose_mul_self]
  have hnorm : ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ≤ ‖A‖ * ‖x‖ := by
    simpa using Matrix.l2_opNorm_mulVec A x
  have hsq : ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  nlinarith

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
  have htend : Tendsto (fun z : EuclideanSpace ℝ (Fin n) ↦ K * ‖z - x‖) (𝓝 x)
      (𝓝 (K * ‖x - x‖)) :=
    (continuous_const.mul (continuous_id.sub continuous_const).norm).tendsto x
  rw [sub_self, norm_zero, mul_zero] at htend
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

/-- Exact second-order Taylor identity for `leastSquaresObj A y`. -/
theorem leastSquaresObj_taylor_eq (A : Matrix (Fin m) (Fin n) ℝ)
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
    simp only [r, w, PiLp.sub_apply, PiLp.add_apply, Matrix.mulVec, dotProduct, mul_sub,
      Finset.sum_sub_distrib]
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

/-- Fréchet gradient of `leastSquaresObj A y` at any `x`. -/
theorem hasGradientAt_leastSquaresObj (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (leastSquaresObj A y)
      (WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ x.ofLp - y.ofLp))) x :=
  hasGradientAt_of_taylor_quad fun z ↦ leastSquaresObj_taylor_eq A y x z

/-- Explicit gradient formula for `leastSquaresObj A y`. -/
theorem gradient_leastSquaresObj (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (leastSquaresObj A y) x = WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ x.ofLp - y.ofLp)) :=
  (hasGradientAt_leastSquaresObj A y x).gradient

/-- Coordinate form of `gradient (leastSquaresObj A y) x`. -/
@[simp]
theorem gradient_leastSquaresObj_apply (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (gradient (leastSquaresObj A y) x).ofLp i = (Aᵀ *ᵥ (A *ᵥ x.ofLp - y.ofLp)) i := by
  rw [gradient_leastSquaresObj, WithLp.ofLp_toLp]

/-- Global `(Aᵀ * A)`-Lipschitz gradient bound for `leastSquaresObj A y`. -/
theorem hasGlobalLipGrad_leastSquaresObj (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    HasGlobalLipGrad (leastSquaresObj A y) (Aᵀ * A) := by
  rw [hasGlobalLipGrad_def]
  intro x z
  rw [gradient_leastSquaresObj]
  exact le_of_eq (leastSquaresObj_taylor_eq A y x z)

/-- `leastSquaresObj A y` is convex on `Set.univ`. -/
theorem convexOn_leastSquaresObj (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ Set.univ (leastSquaresObj A y) :=
  convexOn_of_taylor_psd (leastSquaresObj_taylor_eq A y) fun d ↦ by
    rw [quadForm_transpose_mul_self]; positivity

/-- `leastSquaresObj A y` is `C¹` on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_leastSquaresObj (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    ContDiff ℝ 1 (leastSquaresObj A y) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  have heq : leastSquaresObj A y = fun x ↦ (1 / 2 : ℝ) * ⟪L x - y, L x - y⟫_ℝ := by
    ext x
    rw [leastSquaresObj_def, real_inner_self_eq_norm_sq]
    rfl
  rw [heq]
  exact contDiff_const.mul ((L.contDiff.sub contDiff_const).inner ℝ (L.contDiff.sub contDiff_const))

/-- Concavity of `x ↦ -lam * topSNorm s x` for `0 ≤ lam`. -/
theorem concaveOn_neg_mul_topSNorm {lam : ℝ} (hlam : 0 ≤ lam) (s : ℕ) :
    ConcaveOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ -lam * topSNorm s x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hconv := (convexOn_topSNorm (n := n) s).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hconv ⊢
  nlinarith

private lemma convex_epigraph_sitHCoord (i : Fin n) :
    Convex ℝ {p : ℝ × ℝ | sitHCoord (n := n) i p.1 ≤ (p.2 : EReal)} := by
  have heq : {p : ℝ × ℝ | sitHCoord (n := n) i p.1 ≤ (p.2 : EReal)} =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} := by
    ext p
    simp only [Set.mem_ofPred_eq, sitHCoord_def]
    constructor
    · intro hp
      by_cases h1 : 0 ≤ p.1
      · rw [nonnegIndicatorCoord_of_nonneg h1, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hp
        exact ⟨h1, hp⟩
      · rw [nonnegIndicatorCoord_of_neg (not_le.1 h1)] at hp
        exact absurd (top_le_iff.1 hp) (EReal.coe_ne_top p.2)
    · rintro ⟨h1, h2⟩
      rw [nonnegIndicatorCoord_of_nonneg h1, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact h2
  rw [heq]
  intro p hp q hq a b ha hb _
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
    smul_eq_mul] at hp hq ⊢
  exact ⟨by nlinarith [hp.1, hq.1], by nlinarith [hp.2, hq.2]⟩

/-- Standing assumptions of Problem (1) hold for the Sparse Index Tracking (SIT) formulation. -/
theorem isStructuredProblem_sit (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 ≤ lam) (s : ℕ) :
    IsStructuredProblem (leastSquaresObj A y) (sitHCoord (n := n))
      (fun x ↦ -lam * topSNorm s x) sitConstraint (Aᵀ * A) where
  h_ne_bot i t := by rw [sitHCoord_def]; exact nonnegIndicatorCoord_ne_bot t
  f_convex := convexOn_leastSquaresObj A y
  f_c1 := contDiff_leastSquaresObj A y
  f_lip := (hasGlobalLipGrad_leastSquaresObj A y).hasBlockLipGrad (feasibleSet sitConstraint)
  h_convex := convex_epigraph_sitHCoord
  g_concave := concaveOn_neg_mul_topSNorm hlam s

/-- Section 9.2 NNSPCA smooth objective `f(x) = -(1/2) ‖A x‖_2^2` (`pbl:greedy:nnpca`). -/
noncomputable def nnspcaGreedyObj (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2

/-- Definitional unfolding of `nnspcaGreedyObj`. -/
theorem nnspcaGreedyObj_def (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    nnspcaGreedyObj A x = -(1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 := by
  rw [nnspcaGreedyObj]

/-- Section 2.2 NNSPCA smooth quadratic objective `f(x) = (1/2) xᵀ Qhat x` (`plb:app:nnspca2`). -/
noncomputable def nnspcaQuadObj (Qhat : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * quadForm Qhat x

/-- Definitional unfolding of `nnspcaQuadObj`. -/
theorem nnspcaQuadObj_def (Qhat : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    nnspcaQuadObj Qhat x = (1 / 2 : ℝ) * quadForm Qhat x := by
  rw [nnspcaQuadObj]

/-- Exact second-order Taylor identity for `nnspcaQuadObj Qhat` when `Qhat` is symmetric. -/
theorem nnspcaQuadObj_taylor_eq {Qhat : Matrix (Fin n) (Fin n) ℝ} (hQsymm : Qhatᵀ = Qhat)
    (x z : EuclideanSpace ℝ (Fin n)) :
    nnspcaQuadObj Qhat z =
      nnspcaQuadObj Qhat x + ⟪WithLp.toLp 2 (Qhat *ᵥ x.ofLp), z - x⟫_ℝ +
        (1 / 2 : ℝ) * quadForm Qhat (z - x) := by
  set d : EuclideanSpace ℝ (Fin n) := z - x
  have hz : z = x + d := (add_sub_cancel x z).symm
  have h1 : x.ofLp ⬝ᵥ (Qhat *ᵥ d.ofLp) = (Qhat *ᵥ x.ofLp) ⬝ᵥ d.ofLp := by
    rw [dotProduct_transpose_mulVec, hQsymm]
  have h2 : d.ofLp ⬝ᵥ (Qhat *ᵥ x.ofLp) = (Qhat *ᵥ x.ofLp) ⬝ᵥ d.ofLp := dotProduct_comm _ _
  have hinner : ⟪WithLp.toLp 2 (Qhat *ᵥ x.ofLp), d⟫_ℝ = (Qhat *ᵥ x.ofLp) ⬝ᵥ d.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [nnspcaQuadObj_def, nnspcaQuadObj_def, hz, quadForm_def, quadForm_def, quadForm_def]
  have hof : (x + d).ofLp = x.ofLp + d.ofLp := rfl
  rw [hof, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, h1, h2, hinner]
  ring

/-- Fréchet gradient of `nnspcaQuadObj Qhat` for symmetric `Qhat`. -/
theorem hasGradientAt_nnspcaQuadObj {Qhat : Matrix (Fin n) (Fin n) ℝ} (hQsymm : Qhatᵀ = Qhat)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (nnspcaQuadObj Qhat) (WithLp.toLp 2 (Qhat *ᵥ x.ofLp)) x :=
  hasGradientAt_of_taylor_quad fun z ↦ nnspcaQuadObj_taylor_eq hQsymm x z

/-- Explicit gradient formula for `nnspcaQuadObj Qhat`. -/
theorem gradient_nnspcaQuadObj {Qhat : Matrix (Fin n) (Fin n) ℝ} (hQsymm : Qhatᵀ = Qhat)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (nnspcaQuadObj Qhat) x = WithLp.toLp 2 (Qhat *ᵥ x.ofLp) :=
  (hasGradientAt_nnspcaQuadObj hQsymm x).gradient

/-- Global `Qhat`-Lipschitz gradient bound for `nnspcaQuadObj Qhat`. -/
theorem hasGlobalLipGrad_nnspcaQuadObj {Qhat : Matrix (Fin n) (Fin n) ℝ}
    (hQsymm : Qhatᵀ = Qhat) :
    HasGlobalLipGrad (nnspcaQuadObj Qhat) Qhat := by
  rw [hasGlobalLipGrad_def]
  intro x z
  rw [gradient_nnspcaQuadObj hQsymm]
  exact le_of_eq (nnspcaQuadObj_taylor_eq hQsymm x z)

/-- `nnspcaQuadObj Qhat` is `C¹` on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_nnspcaQuadObj (Qhat : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ 1 (nnspcaQuadObj Qhat) := by
  have heq : nnspcaQuadObj Qhat =
      fun x ↦ (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) Qhat x⟫_ℝ := by
    ext x
    rw [nnspcaQuadObj_def, quadForm_eq_inner]
  rw [heq]
  exact contDiff_const.mul (contDiff_id.inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) Qhat).contDiff)

/-- `nnspcaQuadObj Qhat` is convex on `Set.univ` when `Qhat` is symmetric positive semidefinite. -/
theorem convexOn_nnspcaQuadObj {Qhat : Matrix (Fin n) (Fin n) ℝ} (hQsymm : Qhatᵀ = Qhat)
    (hQpsd : ∀ z : EuclideanSpace ℝ (Fin n), 0 ≤ quadForm Qhat z) :
    ConvexOn ℝ Set.univ (nnspcaQuadObj Qhat) :=
  convexOn_of_taylor_psd (nnspcaQuadObj_taylor_eq hQsymm) hQpsd

private lemma convex_epigraph_nnspcaHCoord (lam : ℝ) (i : Fin n) :
    Convex ℝ {p : ℝ × ℝ | nnspcaHCoord (n := n) lam i p.1 ≤ (p.2 : EReal)} := by
  have heq : {p : ℝ × ℝ | nnspcaHCoord (n := n) lam i p.1 ≤ (p.2 : EReal)} =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ lam * p.1 ≤ p.2} := by
    ext p
    simp only [Set.mem_ofPred_eq, nnspcaHCoord_def]
    constructor
    · intro hp
      by_cases h1 : 0 ≤ p.1
      · rw [nonnegIndicatorCoord_of_nonneg h1, zero_add, EReal.coe_le_coe_iff] at hp
        exact ⟨h1, hp⟩
      · rw [nonnegIndicatorCoord_of_neg (not_le.1 h1), EReal.top_add_coe] at hp
        exact absurd (top_le_iff.1 hp) (EReal.coe_ne_top p.2)
    · rintro ⟨h1, h2⟩
      rw [nonnegIndicatorCoord_of_nonneg h1, zero_add, EReal.coe_le_coe_iff]
      exact h2
  rw [heq]
  intro p hp q hq a b ha hb _
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
    smul_eq_mul] at hp hq ⊢
  refine ⟨by nlinarith [hp.1, hq.1], ?_⟩
  calc lam * (a * p.1 + b * q.1) = a * (lam * p.1) + b * (lam * q.1) := by ring
    _ ≤ a * p.2 + b * q.2 := add_le_add (mul_le_mul_of_nonneg_left hp.2 ha)
        (mul_le_mul_of_nonneg_left hq.2 hb)

/-- Feasible constraint function `u(x) = ‖x‖^2 - 1` defining the unit sphere (Section 2.2, 9.2).
-/
noncomputable def sphereConstraint (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x‖ ^ 2 - 1

/-- Definitional unfolding of `sphereConstraint`. -/
theorem sphereConstraint_def (x : EuclideanSpace ℝ (Fin n)) :
    sphereConstraint x = ‖x‖ ^ 2 - 1 := by
  rw [sphereConstraint]

/-- Zero-set equivalence for `sphereConstraint`. -/
@[simp]
theorem sphereConstraint_eq_zero_iff {x : EuclideanSpace ℝ (Fin n)} :
    sphereConstraint x = 0 ↔ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rw [sphereConstraint_def, sub_eq_zero, Metric.mem_sphere, dist_zero_right]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg x], fun h ↦ by rw [h, one_pow]⟩

/-- The feasible set of `sphereConstraint` is the unit sphere `Metric.sphere 0 1`. -/
theorem feasibleSet_sphereConstraint :
    feasibleSet (sphereConstraint (n := n)) = Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  ext x
  rw [mem_feasibleSet_iff, sphereConstraint_eq_zero_iff]

/-- Standing assumptions of Problem (1) hold for NNSPCA (`plb:app:nnspca2`) with symmetric
positive semidefinite `Qhat`. -/
theorem isStructuredProblem_nnspca_of_posSemidef {Qhat : Matrix (Fin n) (Fin n) ℝ}
    (hQsymm : Qhatᵀ = Qhat) (hQpsd : ∀ z : EuclideanSpace ℝ (Fin n), 0 ≤ quadForm Qhat z)
    {lam : ℝ} (hlam : 0 ≤ lam) (s : ℕ) :
    IsStructuredProblem (nnspcaQuadObj Qhat) (nnspcaHCoord (n := n) lam)
      (fun x ↦ -lam * topSNorm s x) sphereConstraint Qhat where
  h_ne_bot i t := by
    rw [nnspcaHCoord_def]
    exact EReal.add_ne_bot_iff.2 ⟨nonnegIndicatorCoord_ne_bot t, EReal.coe_ne_bot _⟩
  f_convex := convexOn_nnspcaQuadObj hQsymm hQpsd
  f_c1 := contDiff_nnspcaQuadObj Qhat
  f_lip := (hasGlobalLipGrad_nnspcaQuadObj hQsymm).hasBlockLipGrad (feasibleSet sphereConstraint)
  h_convex := convex_epigraph_nnspcaHCoord lam
  g_concave := concaveOn_neg_mul_topSNorm hlam s

/-- Standing assumptions of Problem (1) hold for NNSPCA (`plb:app:nnspca2`) with
`Qhat = -Aᵀ A + γ I_n` whenever `‖A‖^2 ≤ γ`. -/
theorem isStructuredProblem_nnspca (A : Matrix (Fin m) (Fin n) ℝ) {gamma lam : ℝ}
    (hgamma : ‖A‖ ^ 2 ≤ gamma) (hlam : 0 ≤ lam) (s : ℕ) :
    IsStructuredProblem (nnspcaQuadObj (-(Aᵀ * A) + gamma • (1 : Matrix (Fin n) (Fin n) ℝ)))
      (nnspcaHCoord (n := n) lam) (fun x ↦ -lam * topSNorm s x) sphereConstraint
      (-(Aᵀ * A) + gamma • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  refine isStructuredProblem_nnspca_of_posSemidef ?_ ?_ hlam s
  · simp [Matrix.transpose_add, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_smul]
  · intro z
    rw [quadForm_add_matrix, quadForm_smul_matrix, quadForm_one]
    have hneg : quadForm (-(Aᵀ * A)) z = -quadForm (Aᵀ * A) z := by
      rw [show -(Aᵀ * A) = (-1 : ℝ) • (Aᵀ * A) by simp, quadForm_smul_matrix]; ring
    rw [hneg]
    have hle := quadForm_transpose_mul_self_le A z
    have hsq : ‖A‖ ^ 2 * ‖z‖ ^ 2 ≤ gamma * ‖z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hgamma (sq_nonneg _)
    linarith

/-- Standing assumptions of Problem (1) hold for NNSPCA (`plb:app:nnspca2`) with
`Qhat = -Aᵀ A + γ I_n` whenever `euclOpNorm (Aᵀ * A) ≤ γ`. -/
theorem isStructuredProblem_nnspca_of_euclOpNorm (A : Matrix (Fin m) (Fin n) ℝ) {gamma lam : ℝ}
    (hgamma : euclOpNorm (Aᵀ * A) ≤ gamma) (hlam : 0 ≤ lam) (s : ℕ) :
    IsStructuredProblem (nnspcaQuadObj (-(Aᵀ * A) + gamma • (1 : Matrix (Fin n) (Fin n) ℝ)))
      (nnspcaHCoord (n := n) lam) (fun x ↦ -lam * topSNorm s x) sphereConstraint
      (-(Aᵀ * A) + gamma • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  refine isStructuredProblem_nnspca_of_posSemidef ?_ ?_ hlam s
  · simp [Matrix.transpose_add, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_smul]
  · intro z
    rw [quadForm_add_matrix, quadForm_smul_matrix, quadForm_one]
    have hneg : quadForm (-(Aᵀ * A)) z = -quadForm (Aᵀ * A) z := by
      rw [show -(Aᵀ * A) = (-1 : ℝ) • (Aᵀ * A) by simp, quadForm_smul_matrix]; ring
    have hle : quadForm (Aᵀ * A) z ≤ euclOpNorm (Aᵀ * A) * ‖z‖ ^ 2 :=
      (le_abs_self _).trans (abs_quadForm_le_euclOpNorm (Aᵀ * A) z)
    have hsq : euclOpNorm (Aᵀ * A) * ‖z‖ ^ 2 ≤ gamma * ‖z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hgamma (sq_nonneg _)
    linarith

/-- Fréchet gradient of `nnspcaGreedyObj A`. -/
theorem hasGradientAt_nnspcaGreedyObj (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (nnspcaGreedyObj A) (-WithLp.toLp 2 ((Aᵀ * A) *ᵥ x.ofLp)) x := by
  refine hasGradientAt_of_taylor_quad (M := -(Aᵀ * A)) fun z ↦ ?_
  have hsymm : (Aᵀ * A)ᵀ = Aᵀ * A := by simp [Matrix.transpose_mul]
  have hq := nnspcaQuadObj_taylor_eq hsymm x z
  have hg1 : nnspcaGreedyObj A z = -nnspcaQuadObj (Aᵀ * A) z := by
    rw [nnspcaGreedyObj_def, nnspcaQuadObj_def, quadForm_transpose_mul_self]; ring
  have hg2 : nnspcaGreedyObj A x = -nnspcaQuadObj (Aᵀ * A) x := by
    rw [nnspcaGreedyObj_def, nnspcaQuadObj_def, quadForm_transpose_mul_self]; ring
  have hneg_q : quadForm (-(Aᵀ * A)) (z - x) = -quadForm (Aᵀ * A) (z - x) := by
    rw [show -(Aᵀ * A) = (-1 : ℝ) • (Aᵀ * A) by simp, quadForm_smul_matrix]; ring
  rw [hg1, hg2, hneg_q, inner_neg_left]
  linarith

/-- Explicit gradient formula for `nnspcaGreedyObj A`. -/
theorem gradient_nnspcaGreedyObj (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (nnspcaGreedyObj A) x = -WithLp.toLp 2 ((Aᵀ * A) *ᵥ x.ofLp) :=
  (hasGradientAt_nnspcaGreedyObj A x).gradient

end ProblemInstances

section GreedyNNSPCA

variable {m n : ℕ}

/-- Any Fréchet normal vector to the unit sphere `Metric.sphere 0 1` at `x` is radial
(`w = ⟪w, x⟫_ℝ • x`). -/
theorem innerFrechetNormalCone_sphere_subset {x w : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hw : w ∈ VariationalAnalysis.innerFrechetNormalCone
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) x) :
    w = ⟪w, x⟫_ℝ • x := by
  rw [Metric.mem_sphere, dist_zero_right] at hx
  set y : EuclideanSpace ℝ (Fin n) := w - ⟪w, x⟫_ℝ • x
  have hyx : ⟪x, y⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx, one_pow, mul_one,
      real_inner_comm, sub_self]
  have hwy : ⟪w, y⟫_ℝ = ‖y‖ ^ 2 := by
    have hw_eq : w = y + ⟪w, x⟫_ℝ • x := (sub_add_cancel w (⟪w, x⟫_ℝ • x)).symm
    rw [hw_eq, inner_add_left, real_inner_smul_left, hyx, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
  suffices hzero : ‖y‖ ^ 2 ≤ 0 from
    sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hzero (sq_nonneg _))))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  set C : ℝ := ‖y‖ ^ 2 + ‖y‖ + 1
  have hC : 1 ≤ C := by simp only [C]; linarith [sq_nonneg ‖y‖, norm_nonneg y]
  have hε' : 0 < ε / (4 * C) := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hball⟩ :=
    (VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos.1 hw).2 (ε / (4 * C)) hε'
  set D : ℝ := ‖y‖ ^ 2 * |⟪w, x⟫_ℝ| + 1
  have hD : 1 ≤ D := by simp only [D]; linarith [mul_nonneg (sq_nonneg ‖y‖) (abs_nonneg ⟪w, x⟫_ℝ)]
  set t : ℝ := min (1 / (‖y‖ + 1)) (min (δ / (2 * C)) (ε / (4 * D)))
  have ht_pos : 0 < t :=
    lt_min (by positivity) (lt_min (div_pos hδ (by positivity)) (div_pos hε (by positivity)))
  have ht_le_one : t ≤ 1 :=
    (min_le_left _ _).trans ((div_le_one (by positivity)).2 (by linarith [norm_nonneg y]))
  have ht_mul_y : t * ‖y‖ ≤ 1 := calc
    t * ‖y‖ ≤ (1 / (‖y‖ + 1)) * ‖y‖ :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
    _ ≤ (1 / (‖y‖ + 1)) * (‖y‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 1 := by field_simp
  set z : EuclideanSpace ℝ (Fin n) := x + t • y
  set r : ℝ := ‖z‖
  have hr_sq : r ^ 2 = 1 + t ^ 2 * ‖y‖ ^ 2 := by
    rw [show r ^ 2 = ‖x + t • y‖ ^ 2 by rfl, norm_add_sq_real, hx, one_pow,
      real_inner_smul_right, hyx, mul_zero, mul_zero, add_zero, norm_smul,
      Real.norm_of_nonneg ht_pos.le, mul_pow]
  have hr_ge : 1 ≤ r := by
    have h1 : 1 ≤ r ^ 2 := by rw [hr_sq]; nlinarith [sq_nonneg t, sq_nonneg ‖y‖]
    by_contra hlt
    have : r ^ 2 < 1 := by nlinarith [norm_nonneg z]
    linarith
  have hr_le : r ≤ 2 := by
    have hty_sq : t ^ 2 * ‖y‖ ^ 2 ≤ 1 := by
      have hsq1 : (t * ‖y‖) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg ht_pos.le (norm_nonneg y)) ht_mul_y
      linarith [show t ^ 2 * ‖y‖ ^ 2 = (t * ‖y‖) ^ 2 by ring]
    have h4 : r ^ 2 ≤ 4 := by rw [hr_sq]; linarith
    by_contra hlt
    have : 4 < r ^ 2 := by nlinarith
    linarith
  have hr_sub_one : r - 1 ≤ t ^ 2 * ‖y‖ ^ 2 := by
    have h1 : (r - 1) * (r + 1) = t ^ 2 * ‖y‖ ^ 2 := by nlinarith [hr_sq]
    nlinarith [hr_ge]
  have hr_inv_sub : |r⁻¹ - 1| ≤ t ^ 2 * ‖y‖ ^ 2 := by
    have hr_pos : 0 < r := by linarith
    have hinv : r⁻¹ - 1 = -(r - 1) / r := by field_simp; ring
    rw [hinv, abs_div, abs_neg, abs_of_nonneg (sub_nonneg.2 hr_ge), abs_of_pos hr_pos]
    exact (div_le_self (sub_nonneg.2 hr_ge) hr_ge).trans hr_sub_one
  set γ : EuclideanSpace ℝ (Fin n) := r⁻¹ • z
  have hγ_mem : γ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
    change r⁻¹ * r = 1
    field_simp [show r ≠ 0 by linarith]
  have hγ_sub : γ - x = (r⁻¹ - 1) • x + (r⁻¹ * t) • y := by
    simp only [γ, z, smul_add, sub_smul, one_smul, mul_smul]; abel
  have hγ_norm : ‖γ - x‖ ≤ t * C := by
    rw [hγ_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, hx, mul_one,
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (by linarith)) ht_pos.le)]
    have hrinv_le : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr_ge
    have ht_sq_le : t ^ 2 ≤ t := by nlinarith [ht_pos.le, ht_le_one]
    calc |r⁻¹ - 1| + r⁻¹ * t * ‖y‖ ≤ t ^ 2 * ‖y‖ ^ 2 + 1 * t * ‖y‖ := by gcongr
      _ ≤ t * ‖y‖ ^ 2 + t * ‖y‖ := by nlinarith [sq_nonneg ‖y‖]
      _ ≤ t * C := by simp only [C]; nlinarith [ht_pos.le]
  have hγ_ball : ‖γ - x‖ < δ := by
    have htc : t * C ≤ (δ / (2 * C)) * C :=
      mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
    have hdc : (δ / (2 * C)) * C = δ / 2 := by field_simp [show C ≠ 0 by linarith]
    linarith
  have hbound := hball γ hγ_mem hγ_ball
  have hinner_γ : ⟪w, γ - x⟫_ℝ = (r⁻¹ - 1) * ⟪w, x⟫_ℝ + (r⁻¹ * t) * ‖y‖ ^ 2 := by
    rw [hγ_sub, inner_add_right, real_inner_smul_right, real_inner_smul_right, hwy]
  have hterm1 : -(ε / 4) * t ≤ (r⁻¹ - 1) * ⟪w, x⟫_ℝ := by
    have h1 : |(r⁻¹ - 1) * ⟪w, x⟫_ℝ| ≤ t * (t * (‖y‖ ^ 2 * |⟪w, x⟫_ℝ|)) := by
      rw [abs_mul]
      calc |r⁻¹ - 1| * |⟪w, x⟫_ℝ| ≤ (t ^ 2 * ‖y‖ ^ 2) * |⟪w, x⟫_ℝ| :=
            mul_le_mul_of_nonneg_right hr_inv_sub (abs_nonneg _)
        _ = t * (t * (‖y‖ ^ 2 * |⟪w, x⟫_ℝ|)) := by ring
    have h2 : t * (‖y‖ ^ 2 * |⟪w, x⟫_ℝ|) ≤ ε / 4 := by
      calc t * (‖y‖ ^ 2 * |⟪w, x⟫_ℝ|) ≤ (ε / (4 * D)) * D :=
            mul_le_mul ((min_le_right _ _).trans (min_le_right _ _)) (by simp only [D]; linarith)
              (by positivity) (by positivity)
        _ = ε / 4 := by field_simp [show D ≠ 0 by linarith]
    have h3 : |(r⁻¹ - 1) * ⟪w, x⟫_ℝ| ≤ t * (ε / 4) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 ht_pos.le)
    linarith [neg_abs_le ((r⁻¹ - 1) * ⟪w, x⟫_ℝ)]
  have hterm2 : (ε / (4 * C)) * ‖γ - x‖ ≤ (ε / 4) * t := by
    calc (ε / (4 * C)) * ‖γ - x‖ ≤ (ε / (4 * C)) * (t * C) :=
          mul_le_mul_of_nonneg_left hγ_norm (by positivity)
      _ = (ε / 4) * t := by field_simp [show C ≠ 0 by linarith]
  have hprod_le : (r⁻¹ * t) * ‖y‖ ^ 2 ≤ (ε / 2) * t := by linarith
  have hnorm_le_re : ‖y‖ ^ 2 ≤ r * (ε / 2) := by
    have hrt : 0 < r⁻¹ * t := mul_pos (inv_pos.2 (by linarith)) ht_pos
    have h1 : (r⁻¹ * t) * ‖y‖ ^ 2 ≤ (r⁻¹ * t) * (r * (ε / 2)) := by
      have hr0 : r ≠ 0 := by linarith
      calc (r⁻¹ * t) * ‖y‖ ^ 2 ≤ (ε / 2) * t := hprod_le
        _ = (r⁻¹ * t) * (r * (ε / 2)) := by field_simp [hr0]
    exact le_of_mul_le_mul_left h1 hrt
  nlinarith

/-- Any limiting normal vector to the unit sphere `Metric.sphere 0 1` at `x` is radial
(`v = ⟪v, x⟫_ℝ • x`). -/
theorem innerLimitingNormalCone_sphere_subset {x v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ VariationalAnalysis.innerLimitingNormalCone
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) x) :
    v = ⟪v, x⟫_ℝ • x := by
  obtain ⟨u, w, hu_mem, hu_lim, hw_lim, hw_cone⟩ :=
    VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq.1 hv
  have hradial : ∀ k, w k = ⟪w k, u k⟫_ℝ • u k := fun k ↦
    innerFrechetNormalCone_sphere_subset (hu_mem k) (hw_cone k)
  have hlim_rhs : Tendsto (fun k ↦ ⟪w k, u k⟫_ℝ • u k) atTop (𝓝 (⟪v, x⟫_ℝ • x)) :=
    (hw_lim.inner hu_lim).smul hu_lim
  have hlim_lhs : Tendsto (fun k ↦ ⟪w k, u k⟫_ℝ • u k) atTop (𝓝 v) :=
    hw_lim.congr (fun k ↦ hradial k)
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- Complementary slackness for `sh ∈ sepSubdiff (nnspcaHCoord lam) x`: `0 ≤ x` and
`sh_i * x_i = lam * x_i` for every coordinate `i`. -/
theorem nnspca_subdiff_hadamard_eq {lam : ℝ} {x sh : EuclideanSpace ℝ (Fin n)}
    (hsh : sh ∈ sepSubdiff (nnspcaHCoord (n := n) lam) x) :
    (∀ i : Fin n, 0 ≤ x.ofLp i) ∧ ∀ i : Fin n, sh.ofLp i * x.ofLp i = lam * x.ofLp i := by
  rw [sepSubdiff_def, TauCeti.mem_subdifferential_iff] at hsh
  rcases hsh with ⟨_, hntop, hsub⟩
  have hx_nonneg : ∀ i : Fin n, 0 ≤ x.ofLp i := sepFun_nnspcaHCoord_ne_top_iff.1 hntop
  have hcoe_sum : ∀ (S : Finset (Fin n)) (f : Fin n → ℝ),
      ∑ i ∈ S, ((f i : ℝ) : EReal) = ((∑ i ∈ S, f i : ℝ) : EReal) := by
    intro S f
    induction S using Finset.induction with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]
  have hval : ∀ z : EuclideanSpace ℝ (Fin n), (∀ i, 0 ≤ z.ofLp i) →
      sepFun (nnspcaHCoord (n := n) lam) z = ((∑ i : Fin n, lam * z.ofLp i : ℝ) : EReal) := by
    intro z hz
    rw [sepFun_def]
    calc ∑ i : Fin n, nnspcaHCoord lam i (z.ofLp i)
        = ∑ i : Fin n, ((lam * z.ofLp i : ℝ) : EReal) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [nnspcaHCoord_def, nonnegIndicatorCoord_of_nonneg (hz i), zero_add]
      _ = ((∑ i : Fin n, lam * z.ofLp i : ℝ) : EReal) := hcoe_sum _ _
  refine ⟨hx_nonneg, fun i ↦ ?_⟩
  have hstep : ∀ (σ : ℝ), 0 ≤ x.ofLp i + σ →
      (∀ j, 0 ≤ (x + σ • basisVec i).ofLp j) := fun σ hσ j ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec_apply]
    by_cases hj : j = i
    · subst hj; simpa using hσ
    · simp [hj, hx_nonneg j]
  have hineq : ∀ (σ : ℝ), 0 ≤ x.ofLp i + σ → σ * sh.ofLp i ≤ σ * lam := by
    intro σ hσ
    have h := hsub (x + σ • basisVec i)
    rw [hval x hx_nonneg, hval (x + σ • basisVec i) (hstep σ hσ), add_sub_cancel_left,
      innerₗ_apply_apply, real_inner_smul_left, basisVec_inner, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h
    have hsum_diff : (∑ j : Fin n, lam * (x + σ • basisVec i).ofLp j) -
        (∑ j : Fin n, lam * x.ofLp j) = σ * lam := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin n,
          lam * (x + σ • basisVec i).ofLp j - lam * x.ofLp j =
            if j = i then σ * lam else 0 := fun j ↦ by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec_apply]
        split_ifs <;> ring
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, reduceIte]
    linarith
  have h1 := hineq (x.ofLp i) (by linarith [hx_nonneg i])
  have h2 := hineq (-x.ofLp i) (by linarith)
  nlinarith

/-- Hadamard replacement for `sh ∈ sepSubdiff (nnspcaHCoord lam) x`:
`sh ⊙ x = (lam • 1_n) ⊙ x`. -/
theorem hadamardMul_eq_of_mem_sepSubdiff_nnspcaHCoord {lam : ℝ} {x sh : EuclideanSpace ℝ (Fin n)}
    (hsh : sh ∈ sepSubdiff (nnspcaHCoord (n := n) lam) x) :
    hadamardMul sh x = hadamardMul (lam • onesVec n) x := by
  have hcoord := (nnspca_subdiff_hadamard_eq hsh).2
  ext i
  rw [hadamardMul_apply, hadamardMul_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one,
    hcoord i]

/-- Inner-product replacement for `sh ∈ sepSubdiff (nnspcaHCoord lam) x`:
`⟪x, sh⟫_ℝ = ⟪x, lam • 1_n⟫_ℝ`. -/
theorem inner_eq_of_mem_sepSubdiff_nnspcaHCoord {lam : ℝ} {x sh : EuclideanSpace ℝ (Fin n)}
    (hsh : sh ∈ sepSubdiff (nnspcaHCoord (n := n) lam) x) :
    ⟪x, sh⟫_ℝ = ⟪x, lam • onesVec n⟫_ℝ := by
  have hcoord := (nnspca_subdiff_hadamard_eq hsh).2
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul,
    onesVec_apply, mul_one]
  exact Finset.sum_congr rfl fun i _ ↦ hcoord i

/-- Witness-level form of `theo: greedy2` (Section 9.2): for any feasible `xbreve` on the unit
sphere and any subgradient decomposition `∇ f(xbreve) + sh + sg + v = 0`, both `gbreve₁` and
`gbreve₂` satisfy `gbreve ⊙ xbreve = (⟪xbreve, gbreve⟫_ℝ • xbreve) ⊙ xbreve`. -/
theorem theo_greedy2_of_witness {f : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ}
    {xbreve sh sg v : EuclideanSpace ℝ (Fin n)}
    (hx : xbreve ∈ feasibleSet sphereConstraint)
    (hsh : sh ∈ sepSubdiff (nnspcaHCoord lam) xbreve)
    (hv : v ∈ VariationalAnalysis.innerLimitingNormalCone (feasibleSet sphereConstraint) xbreve)
    (heq : gradient f xbreve + sh + sg + v = 0) :
    hadamardMul (gradient f xbreve + sh + sg) xbreve =
      hadamardMul (⟪xbreve, gradient f xbreve + sh + sg⟫_ℝ • xbreve) xbreve ∧
    hadamardMul (gradient f xbreve + lam • onesVec n + sg) xbreve =
      hadamardMul (⟪xbreve, gradient f xbreve + lam • onesVec n + sg⟫_ℝ • xbreve) xbreve := by
  have hxsph : xbreve ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rwa [← feasibleSet_sphereConstraint]
  have hvsph : v ∈ VariationalAnalysis.innerLimitingNormalCone
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) xbreve := by
    rwa [← feasibleSet_sphereConstraint]
  have hv_rad : v = ⟪v, xbreve⟫_ℝ • xbreve := innerLimitingNormalCone_sphere_subset hvsph
  have hnorm_x : ‖xbreve‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hxsph
  set g1 : EuclideanSpace ℝ (Fin n) := gradient f xbreve + sh + sg
  set g2 : EuclideanSpace ℝ (Fin n) := gradient f xbreve + lam • onesVec n + sg
  have hg1_eq : g1 = (-⟪v, xbreve⟫_ℝ) • xbreve := by
    have hg1v : g1 = -v := eq_neg_of_add_eq_zero_left heq
    conv_lhs => rw [hg1v, hv_rad, ← neg_smul]
  have hscalar1 : ⟪xbreve, g1⟫_ℝ = -⟪v, xbreve⟫_ℝ := by
    conv_lhs => rw [hg1_eq]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm_x, one_pow, mul_one]
  have h1 : hadamardMul g1 xbreve = hadamardMul (⟪xbreve, g1⟫_ℝ • xbreve) xbreve := by
    rw [hscalar1, ← hg1_eq]
  have hhad : hadamardMul g2 xbreve = hadamardMul g1 xbreve := by
    have hsh_had := hadamardMul_eq_of_mem_sepSubdiff_nnspcaHCoord hsh
    ext i
    have hi := congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) hsh_had
    simp only [hadamardMul_apply] at hi
    simp only [g1, g2, hadamardMul_apply, PiLp.add_apply]
    linarith
  have hinner : ⟪xbreve, g2⟫_ℝ = ⟪xbreve, g1⟫_ℝ := by
    have hsh_in := inner_eq_of_mem_sepSubdiff_nnspcaHCoord hsh
    simp only [g1, g2, inner_add_right]
    linarith
  exact ⟨h1, by rw [hhad, hinner]; exact h1⟩

/-- Theorem `theo: greedy2` (Section 9.2, L955–974): any critical point `xbreve` of NNSPCA admits
subgradients satisfying `gbreve ⊙ xbreve = (⟪xbreve, gbreve⟫_ℝ • xbreve) ⊙ xbreve` for both
`gbreve₁ = ∇ f(xbreve) + sh + sg` and `gbreve₂ = ∇ f(xbreve) + lam • 1_n + sg`. -/
theorem theo_greedy2 {f g : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ}
    {xbreve : EuclideanSpace ℝ (Fin n)}
    (hcrit : IsCriticalPoint f (nnspcaHCoord lam) g sphereConstraint xbreve) :
    ∃ sh ∈ sepSubdiff (nnspcaHCoord lam) xbreve,
      ∃ sg ∈ concaveSuperdiff g xbreve,
        ∃ v ∈ VariationalAnalysis.innerLimitingNormalCone
          (feasibleSet sphereConstraint) xbreve,
          gradient f xbreve + sh + sg + v = 0 ∧
          hadamardMul (gradient f xbreve + sh + sg) xbreve =
            hadamardMul (⟪xbreve, gradient f xbreve + sh + sg⟫_ℝ • xbreve) xbreve ∧
          hadamardMul (gradient f xbreve + lam • onesVec n + sg) xbreve =
            hadamardMul (⟪xbreve, gradient f xbreve + lam • onesVec n + sg⟫_ℝ • xbreve) xbreve := by
  rw [isCriticalPoint_def] at hcrit
  rcases hcrit with ⟨hx, _, _, sh, hsh, sg, hsg, v, hv, heq⟩
  obtain ⟨h1, h2⟩ := theo_greedy2_of_witness hx hsh hv heq
  exact ⟨sh, hsh, sg, hsg, v, hv, heq, h1, h2⟩

/-- Specialization of `theo_greedy2` to the Section 9.2 NNSPCA formulation (`pbl:greedy:nnpca`)
with `f = nnspcaGreedyObj A` and `g(x) = -lam * topSNorm s x`. -/
theorem theo_greedy2_nnspca_greedy (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (s : ℕ)
    {xbreve : EuclideanSpace ℝ (Fin n)}
    (hcrit : IsCriticalPoint (nnspcaGreedyObj A) (nnspcaHCoord lam)
      (fun x ↦ -lam * topSNorm s x) sphereConstraint xbreve) :
    ∃ sh ∈ sepSubdiff (nnspcaHCoord lam) xbreve,
      ∃ sg ∈ concaveSuperdiff (fun x ↦ -lam * topSNorm s x) xbreve,
        let g1 := -WithLp.toLp 2 ((Aᵀ * A) *ᵥ xbreve.ofLp) + sh + sg
        let g2 := -WithLp.toLp 2 ((Aᵀ * A) *ᵥ xbreve.ofLp) + lam • onesVec n + sg
        hadamardMul g1 xbreve = hadamardMul (⟪xbreve, g1⟫_ℝ • xbreve) xbreve ∧
        hadamardMul g2 xbreve = hadamardMul (⟪xbreve, g2⟫_ℝ • xbreve) xbreve := by
  obtain ⟨sh, hsh, sg, hsg, _, _, _, h1, h2⟩ := theo_greedy2 hcrit
  rw [gradient_nnspcaGreedyObj] at h1 h2
  exact ⟨sh, hsh, sg, hsg, h1, h2⟩

/-- Specialization of `theo_greedy2` to the Section 2.2 NNSPCA formulation (`plb:app:nnspca2`)
with `f = nnspcaQuadObj (-Aᵀ A + γ I_n)` and `g(x) = -lam * topSNorm s x`. -/
theorem theo_greedy2_nnspca_quad (A : Matrix (Fin m) (Fin n) ℝ) (gamma lam : ℝ) (s : ℕ)
    {xbreve : EuclideanSpace ℝ (Fin n)}
    (hcrit : IsCriticalPoint
      (nnspcaQuadObj (-(Aᵀ * A) + gamma • (1 : Matrix (Fin n) (Fin n) ℝ)))
      (nnspcaHCoord lam) (fun x ↦ -lam * topSNorm s x) sphereConstraint xbreve) :
    ∃ sh ∈ sepSubdiff (nnspcaHCoord lam) xbreve,
      ∃ sg ∈ concaveSuperdiff (fun x ↦ -lam * topSNorm s x) xbreve,
        let g1 := WithLp.toLp 2
          ((-(Aᵀ * A) + gamma • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ xbreve.ofLp) + sh + sg
        let g2 := WithLp.toLp 2
          ((-(Aᵀ * A) + gamma • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ xbreve.ofLp) +
            lam • onesVec n + sg
        hadamardMul g1 xbreve = hadamardMul (⟪xbreve, g1⟫_ℝ • xbreve) xbreve ∧
        hadamardMul g2 xbreve = hadamardMul (⟪xbreve, g2⟫_ℝ • xbreve) xbreve := by
  have hsymm : (-(Aᵀ * A) + gamma • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ =
      -(Aᵀ * A) + gamma • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simp [Matrix.transpose_add, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_smul]
  obtain ⟨sh, hsh, sg, hsg, _, _, _, h1, h2⟩ := theo_greedy2 hcrit
  rw [gradient_nnspcaQuadObj hsymm] at h1 h2
  exact ⟨sh, hsh, sg, hsg, h1, h2⟩

/-- Section 9.2 optimality measure `S₂(x, g)_i = |(g ⊙ x - (⟪x, g⟫ • x) ⊙ x)_i|` (L975). -/
noncomputable def optimalityMeasureS2 (x g : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ |(hadamardMul g x - hadamardMul (⟪x, g⟫_ℝ • x) x).ofLp i|

/-- Definitional unfolding of `optimalityMeasureS2`. -/
theorem optimalityMeasureS2_def (x g : EuclideanSpace ℝ (Fin n)) :
    optimalityMeasureS2 x g =
      WithLp.toLp 2 fun i : Fin n ↦
        |(hadamardMul g x - hadamardMul (⟪x, g⟫_ℝ • x) x).ofLp i| := by
  rw [optimalityMeasureS2]

/-- Vanishing characterization for `optimalityMeasureS2`. -/
@[simp]
theorem optimalityMeasureS2_eq_zero_iff (x g : EuclideanSpace ℝ (Fin n)) :
    optimalityMeasureS2 x g = 0 ↔ hadamardMul g x = hadamardMul (⟪x, g⟫_ℝ • x) x := by
  rw [optimalityMeasureS2_def]
  constructor
  · intro h
    ext i
    have hi := congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) h
    simp only [PiLp.zero_apply, abs_eq_zero, PiLp.sub_apply, sub_eq_zero] at hi
    exact hi
  · intro h
    ext i
    simp [h]

/-- At any critical point `xbreve` of NNSPCA, suitable subgradients make `S₂(xbreve, gbreve) = 0`
for both `gbreve₁ = ∇ f(xbreve) + sh + sg` and `gbreve₂ = ∇ f(xbreve) + lam • 1_n + sg`
(Section 9.2, L975). -/
theorem optimalityMeasureS2_eq_zero_of_isCriticalPoint {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam : ℝ} {xbreve : EuclideanSpace ℝ (Fin n)}
    (hcrit : IsCriticalPoint f (nnspcaHCoord lam) g sphereConstraint xbreve) :
    ∃ sh ∈ sepSubdiff (nnspcaHCoord lam) xbreve,
      ∃ sg ∈ concaveSuperdiff g xbreve,
        optimalityMeasureS2 xbreve (gradient f xbreve + sh + sg) = 0 ∧
        optimalityMeasureS2 xbreve (gradient f xbreve + lam • onesVec n + sg) = 0 := by
  obtain ⟨sh, hsh, sg, hsg, _, _, _, h1, h2⟩ := theo_greedy2 hcrit
  exact ⟨sh, hsh, sg, hsg,
    (optimalityMeasureS2_eq_zero_iff _ _).2 h1,
    (optimalityMeasureS2_eq_zero_iff _ _).2 h2⟩

end GreedyNNSPCA

section ExactIndexTracking

variable {m n k s : ℕ}

/-- Support index set `T(x) = {i | x_i ≠ 0}` (`theo:excat:index`, L1034). -/
noncomputable def supportIndices (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ x.ofLp i ≠ 0

/-- Definitional unfolding of `supportIndices`. -/
theorem supportIndices_def (x : EuclideanSpace ℝ (Fin n)) :
    supportIndices x = Finset.univ.filter fun i ↦ x.ofLp i ≠ 0 := by
  rw [supportIndices]

/-- Membership characterization for `supportIndices`. -/
@[simp]
theorem mem_supportIndices_iff {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ supportIndices x ↔ x.ofLp i ≠ 0 := by
  simp [supportIndices_def]

/-- Sum of `|x_i|` over `supportIndices x` equals the full `ℓ¹` norm. -/
theorem sum_abs_supportIndices (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i ∈ supportIndices x, |x.ofLp i| = ∑ i : Fin n, |x.ofLp i| := by
  rw [← Finset.sum_subset (Finset.subset_univ (supportIndices x))]
  intro i _ hi
  simp only [mem_supportIndices_iff, not_not] at hi
  simp [hi]

/-- If `(supportIndices x).card ≤ s`, then `topSNorm s x = ∑ i, |x_i|`. -/
theorem topSNorm_eq_sum_abs_of_card_supportIndices_le {x : EuclideanSpace ℝ (Fin n)}
    (hcard : (supportIndices x).card ≤ s) :
    topSNorm s x = ∑ i : Fin n, |x.ofLp i| := by
  refine le_antisymm (topSNorm_le_l1 s x) ?_
  rw [← sum_abs_supportIndices x]
  exact sum_abs_le_topSNorm s x hcard

/-- If `topSNorm s x = ∑ i, |x_i|`, then every index outside any `S` achieving `topSNorm s x`
must have `x_i = 0`. -/
theorem eq_zero_of_notMem_topFinset {x : EuclideanSpace ℝ (Fin n)}
    (htop : topSNorm s x = ∑ i : Fin n, |x.ofLp i|)
    {S : Finset (Fin n)} (hS : ∑ i ∈ S, |x.ofLp i| = topSNorm s x)
    {i : Fin n} (hi : i ∉ S) :
    x.ofLp i = 0 := by
  have hzero : ∑ j ∈ Finset.univ \ S, |x.ofLp j| = 0 := by
    have hsplit : ∑ j ∈ Finset.univ \ S, |x.ofLp j| + ∑ j ∈ S, |x.ofLp j| =
        ∑ j : Fin n, |x.ofLp j| :=
      Finset.sum_sdiff (Finset.subset_univ S)
    linarith
  have hmem : i ∈ Finset.univ \ S := Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩
  have hle := Finset.single_le_sum (fun j _ ↦ abs_nonneg (x.ofLp j)) hmem
  exact abs_eq_zero.1 (le_antisymm (hzero ▸ hle) (abs_nonneg _))

/-- Variational equivalence `‖x‖₀ ≤ s ↔ ‖x‖₁ = ‖x‖_{[s]}` (Section 2.1–2.2, L326, L333). -/
theorem card_supportIndices_le_iff_topSNorm_eq_l1 {x : EuclideanSpace ℝ (Fin n)} :
    (supportIndices x).card ≤ s ↔ topSNorm s x = ∑ i : Fin n, |x.ofLp i| := by
  refine ⟨topSNorm_eq_sum_abs_of_card_supportIndices_le, fun htop ↦ ?_⟩
  by_cases hsn : s ≤ n
  · obtain ⟨S, hScard, hSsum⟩ := exists_finset_sum_abs_eq_topSNorm hsn x
    have hsub : supportIndices x ⊆ S := by
      intro i hi
      by_contra hiS
      exact (mem_supportIndices_iff.1 hi) (eq_zero_of_notMem_topFinset htop hSsum hiS)
    exact (Finset.card_le_card hsub).trans_eq hScard
  · exact (Finset.card_le_univ (supportIndices x)).trans
      (by rw [Fintype.card_fin]; omega)

/-- Coordinatewise `ℓ^∞` norm `‖x‖_∞ = ‖x.ofLp‖` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def linfNorm (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x.ofLp‖

/-- Definitional unfolding of `linfNorm`. -/
theorem linfNorm_def (x : EuclideanSpace ℝ (Fin n)) :
    linfNorm x = ‖x.ofLp‖ := by
  rw [linfNorm]

/-- Coordinate bound `|x_i| ≤ linfNorm x`. -/
theorem abs_apply_le_linfNorm (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x.ofLp i| ≤ linfNorm x := by
  rw [linfNorm_def]
  exact norm_le_pi_norm x.ofLp i

/-- When `0 < n`, `linfNorm x = ⨆ i : Fin n, |x.ofLp i|`. -/
theorem linfNorm_eq_ciSup [Nonempty (Fin n)] (x : EuclideanSpace ℝ (Fin n)) :
    linfNorm x = ⨆ i : Fin n, |x.ofLp i| := by
  refine le_antisymm ?_ ?_
  · rw [linfNorm_def, pi_norm_le_iff_of_nonneg (Real.iSup_nonneg fun i ↦ abs_nonneg _)]
    intro i
    exact le_ciSup (Finite.bddAbove_range fun j : Fin n ↦ |x.ofLp j|) i
  · exact ciSup_le fun i ↦ abs_apply_le_linfNorm x i

/-- Coordinatewise bound `∀ i, 2 * |x_i| < lam` implies `∀ i j, |x_i - x_j| < lam`. -/
theorem abs_sub_lt_of_forall_two_mul_abs_lt {x : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (h : ∀ i : Fin n, 2 * |x.ofLp i| < lam) (i j : Fin n) :
    |x.ofLp i - x.ofLp j| < lam := by
  calc |x.ofLp i - x.ofLp j| ≤ |x.ofLp i| + |x.ofLp j| := abs_sub _ _
    _ < lam / 2 + lam / 2 := add_lt_add (by linarith [h i]) (by linarith [h j])
    _ = lam := by ring

/-- `2 * linfNorm x < lam` implies `∀ i j, |x_i - x_j| < lam`. -/
theorem abs_sub_lt_of_two_mul_linfNorm_lt {x : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (h : 2 * linfNorm x < lam) (i j : Fin n) :
    |x.ofLp i - x.ofLp j| < lam :=
  abs_sub_lt_of_forall_two_mul_abs_lt
    (fun r ↦ (mul_le_mul_of_nonneg_left (abs_apply_le_linfNorm x r) (by norm_num)).trans_lt h)
    i j

/-- `2 * (⨆ i, |x_i|) < lam` implies `∀ i j, |x_i - x_j| < lam`. -/
theorem abs_sub_lt_of_two_mul_ciSup_lt [Nonempty (Fin n)] {x : EuclideanSpace ℝ (Fin n)}
    {lam : ℝ} (h : 2 * (⨆ i : Fin n, |x.ofLp i|) < lam) (i j : Fin n) :
    |x.ofLp i - x.ofLp j| < lam :=
  abs_sub_lt_of_two_mul_linfNorm_lt (by rwa [linfNorm_eq_ciSup]) i j

private lemma exists_workingSet_mem_two {i j : Fin n} (hij : i ≠ j)
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∃ B : Finset (Fin n), B.card = k ∧ i ∈ B ∧ j ∈ B := by
  have hcomp : k - 2 ≤ (Finset.univ \ ({i, j} : Finset (Fin n))).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_pair hij]
    omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hcomp
  refine ⟨{i, j} ∪ T, ?_, Finset.mem_union_left _ (Finset.mem_insert_self _ _),
    Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  have hdisj : Disjoint ({i, j} : Finset (Fin n)) T :=
    disjoint_sdiff_self_right.mono_right hT_sub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hij, hT_card]
  omega

private lemma blockLiftVec_pair_sub (B : Finset (Fin n)) (hB : B.card = k)
    {a b : Fin k} {i j : Fin n} (ha : blockIdx B hB a = i) (hb : blockIdx B hB b = j)
    (η : ℝ) :
    blockLiftVec B hB (η • basisVec a - η • basisVec b) = η • basisVec i - η • basisVec j := by
  ext r
  by_cases hr : r ∈ B
  · obtain ⟨c, rfl⟩ := exists_blockIdx_eq_of_mem hB hr
    rw [blockLiftVec_apply_blockIdx]
    have hinj := blockIdx_injective B hB
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, basisVec_apply,
      show (blockIdx B hB c = i) ↔ c = a from ha ▸ hinj.eq_iff,
      show (blockIdx B hB c = j) ↔ c = b from hb ▸ hinj.eq_iff]
  · have hri : r ≠ i := fun h ↦ hr (h ▸ ha ▸ blockIdx_mem B hB a)
    have hrj : r ≠ j := fun h ↦ hr (h ▸ hb ▸ blockIdx_mem B hB b)
    rw [blockLiftVec_apply_of_notMem B hB _ hr]
    simp [hri, hrj]

private lemma quadForm_smul_vec (Q : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    quadForm Q (c • v) = c ^ 2 * quadForm Q v := by
  rw [quadForm_def, quadForm_def]
  change (c • v.ofLp) ⬝ᵥ Q *ᵥ (c • v.ofLp) = _
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

private lemma sit_pair_surrogateM_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {θ lam : ℝ} {xddot : EuclideanSpace ℝ (Fin n)}
    (hmin : ∀ (B : Finset (Fin n)) (hB : B.card = k) (d : EuclideanSpace ℝ (Fin k)),
      xddot + blockLiftVec B hB d ∈ feasibleSet sitConstraint →
        surrogateM f (sitHCoord (n := n)) (fun x ↦ -lam * topSNorm s x) Q θ xddot B hB 0 ≤
          surrogateM f (sitHCoord (n := n)) (fun x ↦ -lam * topSNorm s x) Q θ xddot B hB d)
    (hx_nn : ∀ r : Fin n, 0 ≤ xddot.ofLp r) (hx_sum : ∑ r : Fin n, xddot.ofLp r = 1)
    {i j : Fin n} (hij : i ≠ j) {B : Finset (Fin n)} (hB : B.card = k)
    (hi_B : i ∈ B) (hj_B : j ∈ B) (η : ℝ)
    (hη_i : 0 ≤ xddot.ofLp i + η) (hη_j : 0 ≤ xddot.ofLp j - η) :
    (∀ r : Fin n, 0 ≤ (xddot + (η • basisVec i - η • basisVec j)).ofLp r) ∧
      xddot + (η • basisVec i - η • basisVec j) ∈ feasibleSet sitConstraint ∧
      -lam * topSNorm s xddot ≤
        η * ((gradient f xddot).ofLp i - (gradient f xddot).ofLp j) -
          lam * topSNorm s (xddot + (η • basisVec i - η • basisVec j)) +
          ((1 / 2 : ℝ) * quadForm Q (basisVec i - basisVec j) +
            (θ / 2 : ℝ) * ‖basisVec i - basisVec j‖ ^ 2) * η ^ 2 := by
  have hnn : ∀ r : Fin n, 0 ≤ (xddot + (η • basisVec i - η • basisVec j)).ofLp r := fun r ↦ by
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, basisVec_apply]
    by_cases hri : r = i
    · subst hri; simpa [hij] using hη_i
    · by_cases hrj : r = j
      · subst hrj; simpa [hri] using hη_j
      · simpa [hri, hrj] using hx_nn r
  have hfeas : xddot + (η • basisVec i - η • basisVec j) ∈ feasibleSet sitConstraint := by
    rw [mem_feasibleSet_iff, sitConstraint_def, sub_eq_zero]
    have hsum_abs : (∑ r : Fin n, |(xddot + (η • basisVec i - η • basisVec j)).ofLp r|) =
        ∑ r : Fin n, (xddot + (η • basisVec i - η • basisVec j)).ofLp r :=
      Finset.sum_congr rfl fun r _ ↦ abs_of_nonneg (hnn r)
    have hzero : (∑ r : Fin n,
        ((xddot + (η • basisVec i - η • basisVec j)).ofLp r - xddot.ofLp r)) = 0 := by
      have hterm : ∀ r : Fin n,
          (xddot + (η • basisVec i - η • basisVec j)).ofLp r - xddot.ofLp r =
            (if r = i then η else 0) - (if r = j then η else 0) := fun r ↦ by
        simp [basisVec_apply]
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, reduceIte,
        sub_self]
    rw [Finset.sum_sub_distrib, sub_eq_zero] at hzero
    rw [hsum_abs, hzero, hx_sum]
  obtain ⟨a, ha⟩ := exists_blockIdx_eq_of_mem hB hi_B
  obtain ⟨b, hb⟩ := exists_blockIdx_eq_of_mem hB hj_B
  set d : EuclideanSpace ℝ (Fin k) := η • basisVec a - η • basisVec b
  have hlift : blockLiftVec B hB d = η • basisVec i - η • basisVec j :=
    blockLiftVec_pair_sub B hB ha hb η
  have hopt := hmin B hB d (by rwa [hlift])
  have hsep_zero : sepFun (sitHCoord (n := n)) xddot = 0 := sepFun_sitHCoord_eq_zero_iff.2 hx_nn
  have hsep'_zero : sepFun (sitHCoord (n := n)) (xddot + blockLiftVec B hB d) = 0 := by
    rw [hlift]; exact sepFun_sitHCoord_eq_zero_iff.2 hnn
  rw [surrogateM_zero, objectiveFun_def, hsep_zero, surrogateM_def, hsep'_zero, surrogateS_def,
    hlift] at hopt
  simp only [add_zero] at hopt
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at hopt
  have hlin : ⟪η • basisVec i - η • basisVec j, gradient f xddot⟫_ℝ =
      η * ((gradient f xddot).ofLp i - (gradient f xddot).ofLp j) := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, basisVec_inner,
      basisVec_inner]
    ring
  have hquad_d : quadForm (blockSubmatrix Q B hB) d =
      η ^ 2 * quadForm Q (basisVec i - basisVec j) := by
    rw [quadForm_blockSubmatrix, hlift, ← smul_sub, quadForm_smul_vec]
  have hnorm_d : ‖d‖ ^ 2 = η ^ 2 * ‖basisVec i - basisVec j‖ ^ 2 := by
    rw [← norm_sq_blockLiftVec B hB d, hlift, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
  rw [hlin, hquad_d, hnorm_d] at hopt
  exact ⟨hnn, hfeas, by linarith⟩

/-- Sharp coordinatewise form of Theorem `theo:excat:index` (i) (`arxiv.tex` L1024–1034):
assuming `|(∇ f(xddot))_i - (∇ f(xddot))_j| < lam` for all `i, j`, every SIT CWS-point `xddot`
satisfies `|(supportIndices xddot)| ≤ s` and `‖xddot‖_{[s]} = ‖xddot‖_1 = 1`. -/
theorem theo_exact_index_one_of_grad_diff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {θ lam : ℝ} {xddot : EuclideanSpace ℝ (Fin n)}
    (hs : 1 ≤ s) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hcws : IsCWSPoint f (sitHCoord (n := n)) (fun x ↦ -lam * topSNorm s x)
      sitConstraint Q θ k xddot)
    (hlam : ∀ i j : Fin n, |(gradient f xddot).ofLp i - (gradient f xddot).ofLp j| < lam) :
    (supportIndices xddot).card ≤ s ∧
      topSNorm s xddot = ∑ i : Fin n, |xddot.ofLp i| ∧
      topSNorm s xddot = 1 := by
  rw [isCWSPoint_def] at hcws
  rcases hcws with ⟨hx_feas, hx_top, hmin⟩
  have hx_nn : ∀ r : Fin n, 0 ≤ xddot.ofLp r := sepFun_sitHCoord_ne_top_iff.1 hx_top
  have hx_abs_sum : ∑ r : Fin n, |xddot.ofLp r| = 1 := by
    rwa [mem_feasibleSet_iff, sitConstraint_def, sub_eq_zero] at hx_feas
  have hx_sum : ∑ r : Fin n, xddot.ofLp r = 1 := by
    calc ∑ r : Fin n, xddot.ofLp r = ∑ r : Fin n, |xddot.ofLp r| :=
          Finset.sum_congr rfl fun r _ ↦ (abs_of_nonneg (hx_nn r)).symm
      _ = 1 := hx_abs_sum
  have hcard : (supportIndices xddot).card ≤ s := by
    by_contra hlt
    have hgt : s < (supportIndices xddot).card := lt_of_not_ge hlt
    have hsn : s ≤ n :=
      (hgt.le.trans (Finset.card_le_univ (supportIndices xddot))).trans_eq (Fintype.card_fin n)
    obtain ⟨S, hScard, hSsum⟩ := exists_finset_sum_abs_eq_topSNorm hsn xddot
    obtain ⟨j, hj_supp, hj_notS⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card (s := S) (t := supportIndices xddot) (by omega)
    have hj_pos : 0 < xddot.ofLp j :=
      lt_of_le_of_ne (hx_nn j) (Ne.symm (mem_supportIndices_iff.1 hj_supp))
    obtain ⟨i, hi_S⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
    have hij : i ≠ j := fun h ↦ hj_notS (h ▸ hi_S)
    obtain ⟨B, hB, hi_B, hj_B⟩ := exists_workingSet_mem_two hij hk hkn
    set qCoeff : ℝ := (1 / 2 : ℝ) * quadForm Q (basisVec i - basisVec j) +
      (θ / 2 : ℝ) * ‖basisVec i - basisVec j‖ ^ 2
    set M : ℝ := |qCoeff| + 1
    have hM_pos : 0 < M := by positivity
    set gap : ℝ := lam - |(gradient f xddot).ofLp i - (gradient f xddot).ofLp j|
    have hgap_pos : 0 < gap := sub_pos.2 (hlam i j)
    have hlam_pos : 0 < lam := (abs_nonneg _).trans_lt (hlam i j)
    set η : ℝ := min (xddot.ofLp j) (gap / (2 * M))
    have hη_pos : 0 < η := lt_min hj_pos (div_pos hgap_pos (by positivity))
    have hη_le_j : η ≤ xddot.ofLp j := min_le_left _ _
    have hη_le_gap : η ≤ gap / (2 * M) := min_le_right _ _
    obtain ⟨hx'_nn, _, hineq⟩ := sit_pair_surrogateM_le hmin hx_nn hx_sum hij hB hi_B hj_B η
      (by linarith [hx_nn i]) (by linarith)
    have htop_inc : topSNorm s xddot + η ≤
        topSNorm s (xddot + (η • basisVec i - η • basisVec j)) := by
      have hterm : ∀ r ∈ S,
          |(xddot + (η • basisVec i - η • basisVec j)).ofLp r| =
            |xddot.ofLp r| + if r = i then η else 0 := by
        intro r hr
        have hrj : r ≠ j := fun h ↦ hj_notS (h ▸ hr)
        rw [abs_of_nonneg (hx'_nn r), abs_of_nonneg (hx_nn r)]
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, basisVec_apply]
        by_cases hri : r = i
        · subst hri; simp [hrj]
        · simp [hri, hrj]
      have hsum_S : ∑ r ∈ S, |(xddot + (η • basisVec i - η • basisVec j)).ofLp r| =
          ∑ r ∈ S, |xddot.ofLp r| + η := by
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp [hi_S]
      rw [← hSsum, ← hsum_S]
      exact sum_abs_le_topSNorm s _ hScard.le
    have hlin_le : η * ((gradient f xddot).ofLp i - (gradient f xddot).ofLp j) ≤
        η * |(gradient f xddot).ofLp i - (gradient f xddot).ofLp j| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hη_pos.le
    have hq_le : qCoeff * η ^ 2 ≤ M * η ^ 2 :=
      mul_le_mul_of_nonneg_right ((le_abs_self qCoeff).trans (by simp [M])) (sq_nonneg η)
    have hpen_le : -lam * topSNorm s (xddot + (η • basisVec i - η • basisVec j)) ≤
        -lam * (topSNorm s xddot + η) := by nlinarith [hlam_pos]
    have hMη : M * η ≤ gap / 2 := by
      calc M * η ≤ M * (gap / (2 * M)) := mul_le_mul_of_nonneg_left hη_le_gap hM_pos.le
        _ = gap / 2 := by field_simp [hM_pos.ne']
    have hgap_mul : gap * η =
        lam * η - η * |(gradient f xddot).ofLp i - (gradient f xddot).ofLp j| := by
      dsimp [gap]; ring
    have hpen_eq : -lam * (topSNorm s xddot + η) = -lam * topSNorm s xddot - lam * η := by ring
    have hq_eq : qCoeff * η ^ 2 = ((1 / 2 : ℝ) * quadForm Q (basisVec i - basisVec j) +
        (θ / 2 : ℝ) * ‖basisVec i - basisVec j‖ ^ 2) * η ^ 2 := rfl
    have hcomb1 : 0 ≤ -gap * η + M * η ^ 2 := by linarith
    have hcomb2 : M * η ^ 2 ≤ (gap / 2) * η := by nlinarith [hη_pos, hMη]
    nlinarith [hη_pos, hgap_pos]
  have htop_eq := topSNorm_eq_sum_abs_of_card_supportIndices_le hcard
  exact ⟨hcard, htop_eq, htop_eq.trans hx_abs_sum⟩

/-- Theorem `theo:excat:index` (i) (`arxiv.tex` L1024–1034): if `2 * ‖∇ f(xddot)‖_∞ < lam`,
every SIT CWS-point `xddot` satisfies `|(supportIndices xddot)| ≤ s` and
`‖xddot‖_{[s]} = ‖xddot‖_1 = 1`. -/
theorem theo_exact_index_one {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {θ lam : ℝ} {xddot : EuclideanSpace ℝ (Fin n)}
    (hs : 1 ≤ s) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hcws : IsCWSPoint f (sitHCoord (n := n)) (fun x ↦ -lam * topSNorm s x)
      sitConstraint Q θ k xddot)
    (hlam : 2 * linfNorm (gradient f xddot) < lam) :
    (supportIndices xddot).card ≤ s ∧
      topSNorm s xddot = ∑ i : Fin n, |xddot.ofLp i| ∧
      topSNorm s xddot = 1 :=
  theo_exact_index_one_of_grad_diff hs hk hkn hcws (abs_sub_lt_of_two_mul_linfNorm_lt hlam)

/-- Sharp form of Theorem `theo:excat:index` (ii): assuming `(supportIndices xddot).card ≤ s`,
all nonzero coordinates of a SIT CWS-point `xddot` share the same partial gradient value. -/
theorem theo_exact_index_two_of_card_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {θ lam : ℝ} {xddot : EuclideanSpace ℝ (Fin n)}
    (hk : 2 ≤ k) (hkn : k ≤ n)
    (hcws : IsCWSPoint f (sitHCoord (n := n)) (fun x ↦ -lam * topSNorm s x)
      sitConstraint Q θ k xddot)
    (hcard : (supportIndices xddot).card ≤ s)
    {i j : Fin n} (hi : i ∈ supportIndices xddot) (hj : j ∈ supportIndices xddot) :
    (gradient f xddot).ofLp i = (gradient f xddot).ofLp j := by
  by_cases hij : i = j
  · subst hij; rfl
  rw [isCWSPoint_def] at hcws
  rcases hcws with ⟨hx_feas, hx_top, hmin⟩
  have hx_nn : ∀ r : Fin n, 0 ≤ xddot.ofLp r := sepFun_sitHCoord_ne_top_iff.1 hx_top
  have hx_abs_sum : ∑ r : Fin n, |xddot.ofLp r| = 1 := by
    rwa [mem_feasibleSet_iff, sitConstraint_def, sub_eq_zero] at hx_feas
  have hx_sum : ∑ r : Fin n, xddot.ofLp r = 1 := by
    calc ∑ r : Fin n, xddot.ofLp r = ∑ r : Fin n, |xddot.ofLp r| :=
          Finset.sum_congr rfl fun r _ ↦ (abs_of_nonneg (hx_nn r)).symm
      _ = 1 := hx_abs_sum
  have hi_pos : 0 < xddot.ofLp i :=
    lt_of_le_of_ne (hx_nn i) (Ne.symm (mem_supportIndices_iff.1 hi))
  have hj_pos : 0 < xddot.ofLp j :=
    lt_of_le_of_ne (hx_nn j) (Ne.symm (mem_supportIndices_iff.1 hj))
  obtain ⟨B, hB, hi_B, hj_B⟩ := exists_workingSet_mem_two hij hk hkn
  set η₀ : ℝ := min (xddot.ofLp i) (xddot.ofLp j)
  have hη₀ : 0 < η₀ := lt_min hi_pos hj_pos
  set β : ℝ := (gradient f xddot).ofLp i - (gradient f xddot).ofLp j
  set qCoeff : ℝ := (1 / 2 : ℝ) * quadForm Q (basisVec i - basisVec j) +
    (θ / 2 : ℝ) * ‖basisVec i - basisVec j‖ ^ 2
  have htop_xddot : topSNorm s xddot = 1 :=
    (topSNorm_eq_sum_abs_of_card_supportIndices_le hcard).trans hx_abs_sum
  have hquad_ineq : ∀ η : ℝ, |η| ≤ η₀ → 0 ≤ β * η + qCoeff * η ^ 2 := by
    intro η hη
    obtain ⟨_, hx'_feas, hineq⟩ := sit_pair_surrogateM_le hmin hx_nn hx_sum hij hB hi_B hj_B η
      (by linarith [neg_abs_le η, hη, show η₀ ≤ xddot.ofLp i from min_le_left _ _])
      (by linarith [le_abs_self η, hη, show η₀ ≤ xddot.ofLp j from min_le_right _ _])
    have hsupp_sub : supportIndices (xddot + (η • basisVec i - η • basisVec j)) ⊆
        supportIndices xddot := fun r hr ↦ by
      by_contra hr_not
      simp only [mem_supportIndices_iff, not_not] at hr_not
      have hri : r ≠ i := fun h ↦ (mem_supportIndices_iff.1 hi) (h ▸ hr_not)
      have hrj : r ≠ j := fun h ↦ (mem_supportIndices_iff.1 hj) (h ▸ hr_not)
      exact (mem_supportIndices_iff.1 hr) (by simp [hri, hrj, hr_not])
    have hcard' : (supportIndices (xddot + (η • basisVec i - η • basisVec j))).card ≤ s :=
      (Finset.card_le_card hsupp_sub).trans hcard
    have hx'_abs_sum : ∑ r : Fin n, |(xddot + (η • basisVec i - η • basisVec j)).ofLp r| = 1 := by
      rwa [mem_feasibleSet_iff, sitConstraint_def, sub_eq_zero] at hx'_feas
    have htop_eq : topSNorm s (xddot + (η • basisVec i - η • basisVec j)) = 1 :=
      (topSNorm_eq_sum_abs_of_card_supportIndices_le hcard').trans hx'_abs_sum
    rw [htop_xddot, htop_eq] at hineq
    have hβ_mul : β * η = η * ((gradient f xddot).ofLp i - (gradient f xddot).ofLp j) := by
      dsimp [β]; ring
    have hq_mul : qCoeff * η ^ 2 = ((1 / 2 : ℝ) * quadForm Q (basisVec i - basisVec j) +
        (θ / 2 : ℝ) * ‖basisVec i - basisVec j‖ ^ 2) * η ^ 2 := rfl
    linarith
  set M : ℝ := |qCoeff| + 1
  have hM_pos : 0 < M := by positivity
  have hβ_ge : 0 ≤ β := by
    by_contra hlt
    have hneg : 0 < -β := neg_pos.2 (not_le.1 hlt)
    set η : ℝ := min η₀ ((-β) / (2 * M))
    have hη_pos : 0 < η := lt_min hη₀ (div_pos hneg (by positivity))
    have h1 := hquad_ineq η ((abs_of_pos hη_pos).symm ▸ min_le_left _ _)
    have hq_le : qCoeff * η ^ 2 ≤ M * η ^ 2 :=
      mul_le_mul_of_nonneg_right ((le_abs_self qCoeff).trans (by simp [M])) (sq_nonneg η)
    have hMη : M * η ≤ (-β) / 2 := calc
      M * η ≤ M * ((-β) / (2 * M)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le
      _ = (-β) / 2 := by field_simp [hM_pos.ne']
    nlinarith
  have hβ_le : β ≤ 0 := by
    by_contra hgt
    have hpos : 0 < β := not_le.1 hgt
    set η : ℝ := min η₀ (β / (2 * M))
    have hη_pos : 0 < η := lt_min hη₀ (div_pos hpos (by positivity))
    have h1 := hquad_ineq (-η) (by rw [abs_neg, abs_of_pos hη_pos]; exact min_le_left _ _)
    have hq_le : qCoeff * (-η) ^ 2 ≤ M * η ^ 2 := by
      rw [neg_sq]
      exact mul_le_mul_of_nonneg_right ((le_abs_self qCoeff).trans (by simp [M])) (sq_nonneg η)
    have hMη : M * η ≤ β / 2 := calc
      M * η ≤ M * (β / (2 * M)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le
      _ = β / 2 := by field_simp [hM_pos.ne']
    nlinarith
  exact sub_eq_zero.1 (le_antisymm hβ_le hβ_ge)

/-- Theorem `theo:excat:index` (ii) (`arxiv.tex` L1024–1034): if `2 * ‖∇ f(xddot)‖_∞ < lam`,
all nonzero coordinates of a SIT CWS-point `xddot` have equal partial gradients. -/
theorem theo_exact_index_two {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {θ lam : ℝ} {xddot : EuclideanSpace ℝ (Fin n)}
    (hs : 1 ≤ s) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hcws : IsCWSPoint f (sitHCoord (n := n)) (fun x ↦ -lam * topSNorm s x)
      sitConstraint Q θ k xddot)
    (hlam : 2 * linfNorm (gradient f xddot) < lam)
    {i j : Fin n} (hi : i ∈ supportIndices xddot) (hj : j ∈ supportIndices xddot) :
    (gradient f xddot).ofLp i = (gradient f xddot).ofLp j :=
  theo_exact_index_two_of_card_le hk hkn hcws
    (theo_exact_index_one hs hk hkn hcws hlam).1 hi hj

/-- Combined Theorem `theo:excat:index` (i)–(ii) (`arxiv.tex` L1024–1034). -/
theorem theo_exact_index {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {θ lam : ℝ} {xddot : EuclideanSpace ℝ (Fin n)}
    (hs : 1 ≤ s) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hcws : IsCWSPoint f (sitHCoord (n := n)) (fun x ↦ -lam * topSNorm s x)
      sitConstraint Q θ k xddot)
    (hlam : 2 * linfNorm (gradient f xddot) < lam) :
    ((supportIndices xddot).card ≤ s ∧
      topSNorm s xddot = ∑ i : Fin n, |xddot.ofLp i| ∧
      topSNorm s xddot = 1) ∧
    (∀ i ∈ supportIndices xddot, ∀ j ∈ supportIndices xddot,
      (gradient f xddot).ofLp i = (gradient f xddot).ofLp j) :=
  ⟨theo_exact_index_one hs hk hkn hcws hlam,
    fun _ hi _ hj ↦ theo_exact_index_two hs hk hkn hcws hlam hi hj⟩

/-- Verbatim specialization of Theorem `theo:excat:index` (i)–(ii) to the Section 2.1 / 10.1
Sparse Index Tracking least-squares problem (`plb:app:topk`, `plb:geo:topk`) with
`f = leastSquaresObj A y` and `Q = Aᵀ * A`. -/
theorem theo_exact_index_leastSquares (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {θ lam : ℝ} {xddot : EuclideanSpace ℝ (Fin n)}
    (hs : 1 ≤ s) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hcws : IsCWSPoint (leastSquaresObj A y) (sitHCoord (n := n))
      (fun x ↦ -lam * topSNorm s x) sitConstraint (Aᵀ * A) θ k xddot)
    (hlam : 2 * linfNorm (WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ xddot.ofLp - y.ofLp))) < lam) :
    IsStructuredProblem (leastSquaresObj A y) (sitHCoord (n := n))
      (fun x ↦ -lam * topSNorm s x) sitConstraint (Aᵀ * A) ∧
    ((supportIndices xddot).card ≤ s ∧
      topSNorm s xddot = ∑ i : Fin n, |xddot.ofLp i| ∧
      topSNorm s xddot = 1) ∧
    (∀ i ∈ supportIndices xddot, ∀ j ∈ supportIndices xddot,
      (Aᵀ *ᵥ (A *ᵥ xddot.ofLp - y.ofLp)) i = (Aᵀ *ᵥ (A *ᵥ xddot.ofLp - y.ofLp)) j) := by
  have hgrad : 2 * linfNorm (gradient (leastSquaresObj A y) xddot) < lam := by
    rwa [gradient_leastSquaresObj]
  have hlam_nonneg : 0 ≤ lam := by
    have hlinf_nn : 0 ≤ linfNorm (gradient (leastSquaresObj A y) xddot) := by
      rw [linfNorm_def]; exact norm_nonneg _
    linarith
  obtain ⟨h1, h2⟩ := theo_exact_index hs hk hkn hcws hgrad
  refine ⟨isStructuredProblem_sit A y hlam_nonneg s, h1, fun i hi j hj ↦ ?_⟩
  have h2ij := h2 i hi j hj
  simpa only [gradient_leastSquaresObj_apply] using h2ij

end ExactIndexTracking

end Papers.arxiv_2412_05918
