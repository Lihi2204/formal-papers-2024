module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinlong Lin, Yang Liu, Jianquan Lu, Weihua
   Gui, "Predefined-time distributed non-convex optimization via a time-base generator",
   arXiv:2409.03188, https://arxiv.org/abs/2409.03188. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03188.RAPLyapunov
public import Papers.arxiv_2409_03188.ConsensusTBGConvergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Analytical Examples and Concrete Trajectories from Sections 4.1 and 5

Concrete constructions, regularity proofs, weighted graph Laplacians, KKT conditions, exact global
optima, and initial-value-problem trajectories for the time-base generators (TBGs) and Section 5
examples of `arXiv:2409.03188` (`pre9.4.tex:506-534, 1045-1239`):
- Example 4.2: `tbgA1`, `tbgA2`, `example4_2_disturbance_sin`, `example4_2_disturbance_cos`,
  `example4_2_disturbance_const`.
- Example 5.1: `laplacianC4_weighted`, `connectedLaplacianData_C4`, `edXStar_isRAPOptimal`,
  `edXStar_unique_optimal`, `example5_1_rap_trajectory`.
- Examples 5.2 & 5.7: `laplacianP3_weighted`, `connectedLaplacianData_P3`, `ex52Deriv1D`,
  `ex52Cost`, `example5_2_rap_kkt_and_optimal`, `example5_2_ex52Cost_rap_kkt_and_optimal`,
  `example5_2_rap_trajectory`, `example5_7_consensus_kkt_and_optimal`,
  `example5_7_ex52Cost_consensus_kkt_and_optimal`, `example5_7_consensus_trajectory`.
(Examples 5.5, 5.6, and 5.9 live in `Papers.arxiv_2409_03188.ExamplesPiecewise`.)
-/

public section

open Filter Matrix _root_.SimpleGraph
open scoped Topology

namespace Papers.arxiv_2409_03188

/-! ### Scalar-to-`AgentVec 1` Calculus and Optimality Helpers -/

/-- Canonical embedding `ℝ → AgentVec 1` (`EuclideanSpace ℝ (Fin 1)`). -/
noncomputable def vec1 (t : ℝ) : AgentVec 1 :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ t

@[simp] theorem vec1_apply (t : ℝ) (i : Fin 1) : vec1 t i = t := by unfold vec1; rfl
@[simp] theorem vec1_zero : vec1 0 = (0 : AgentVec 1) := by ext i; simp

theorem norm_vec1_sub (x y : AgentVec 1) : ‖x - y‖ = |x 0 - y 0| := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  exact Real.sqrt_sq_eq_abs (x 0 - y 0)

theorem inner_vec1 (x y : AgentVec 1) : inner ℝ x y = x 0 * y 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private lemma vec1_coord (x : AgentVec 1) : vec1 (x 0) = x := by
  ext i; fin_cases i; simp

private noncomputable def proj0CLM : AgentVec 1 →L[ℝ] ℝ where
  toFun z := z 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)

theorem hasDerivAt_quad (a b c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a * s ^ 2 + b * s + c) (2 * a * t + b) t := by
  have h := (((hasDerivAt_pow 2 t).const_mul a).add ((hasDerivAt_id t).const_mul b)).add_const c
  convert h using 1
  · simp
  · ring

private lemma proj0CLM_apply (z : AgentVec 1) : proj0CLM z = z 0 := rfl

theorem gradient_vec1 {f : AgentVec 1 → ℝ} {g' : ℝ → ℝ}
    (hf : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (vec1 s)) (g' t) t) (x : AgentVec 1) :
    gradient f x = vec1 (g' (x 0)) := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp := (hf (x 0)).hasFDerivAt.comp x proj0CLM.hasFDerivAt
  have hfun : (fun s : ℝ ↦ f (vec1 s)) ∘ proj0CLM = f := by
    ext z; exact congrArg f (vec1_coord z)
  have hlin : (ContinuousLinearMap.toSpanSingleton ℝ (g' (x 0))).comp proj0CLM =
      InnerProductSpace.toDual ℝ (AgentVec 1) (vec1 (g' (x 0))) := by
    ext z; simp [inner_vec1, proj0CLM_apply, mul_comm]
  rwa [hfun, hlin] at hcomp

private lemma continuous_vec1 : Continuous vec1 :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)

private lemma differentiable_vec1 {f : AgentVec 1 → ℝ} {g' : ℝ → ℝ}
    (hf : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (vec1 s)) (g' t) t) : Differentiable ℝ f := fun z ↦ by
  have hcomp := (hf (z 0)).hasFDerivAt.comp z proj0CLM.hasFDerivAt
  have hfun : (fun s : ℝ ↦ f (vec1 s)) ∘ proj0CLM = f := by
    ext w; exact congrArg f (vec1_coord w)
  rw [hfun] at hcomp; exact hcomp.differentiableAt

theorem isMSmooth_vec1 {f : AgentVec 1 → ℝ} {g' : ℝ → ℝ}
    (hf : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (vec1 s)) (g' t) t)
    {M : ℝ} (hM : 0 < M) (hlip : ∀ t s : ℝ, |g' t - g' s| ≤ M * |t - s|) :
    IsMSmooth M f := by
  rw [isMSmooth_iff]; refine ⟨hM, fun z₁ z₂ ↦ ?_, differentiable_vec1 hf⟩
  rw [gradient_vec1 hf z₁, gradient_vec1 hf z₂, norm_vec1_sub, norm_vec1_sub]
  exact hlip (z₁ 0) (z₂ 0)

theorem isGenSmooth_vec1 {f : AgentVec 1 → ℝ} {g' : ℝ → ℝ}
    (hf : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (vec1 s)) (g' t) t)
    (hg' : Continuous g')
    {M Mtilde : ℝ} (hM : 0 ≤ M) (hMt : 0 ≤ Mtilde) (hsum : M + Mtilde ≠ 0)
    (hlip : ∀ t s : ℝ, |g' t - g' s| ≤ M * |t - s| + Mtilde) :
    IsGenSmooth M Mtilde f := by
  rw [isGenSmooth_iff]; refine ⟨hM, hMt, hsum, fun z₁ z₂ ↦ ?_, differentiable_vec1 hf, ?_⟩
  · rw [gradient_vec1 hf z₁, gradient_vec1 hf z₂, norm_vec1_sub, norm_vec1_sub]
    exact hlip (z₁ 0) (z₂ 0)
  · have hgrad : gradient f = fun z ↦ vec1 (g' (proj0CLM z)) :=
      funext fun z ↦ gradient_vec1 hf z
    rw [hgrad]; exact continuous_vec1.comp (hg'.comp proj0CLM.continuous)

theorem isStrongConvexGrad_vec1 {f : AgentVec 1 → ℝ} {g' : ℝ → ℝ}
    (hf : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (vec1 s)) (g' t) t)
    {l : ℝ} (hl : 0 < l)
    (hsc : ∀ t s : ℝ, f (vec1 t) + g' t * (s - t) + (l / 2) * (s - t) ^ 2 ≤ f (vec1 s)) :
    IsStrongConvexGrad l f := by
  rw [isStrongConvexGrad_iff]; refine ⟨hl, fun z₁ z₂ ↦ ?_, differentiable_vec1 hf⟩
  rw [gradient_vec1 hf z₁, inner_vec1, norm_vec1_sub, sq_abs]
  simpa only [vec1_coord, vec1_apply, PiLp.sub_apply] using hsc (z₁ 0) (z₂ 0)

theorem continuous_ite_le {gL gR : ℝ → ℝ} {a : ℝ}
    (hcL : Continuous gL) (hcR : Continuous gR) (hglue : gL a = gR a) :
    Continuous (fun x ↦ if x ≤ a then gL x else gR x) :=
  hcL.if_le hcR continuous_id continuous_const fun x hx ↦ by rw [hx, hglue]

private lemma strictMono_ite_le {gL gR : ℝ → ℝ} {a : ℝ}
    (hmL : StrictMono gL) (hmR : StrictMono gR) (hglue : gL a = gR a) :
    StrictMono (fun x ↦ if x ≤ a then gL x else gR x) := by
  intro x y hxy
  by_cases hx : x ≤ a <;> by_cases hy : y ≤ a
  · simp only [hx, hy, ↓reduceIte]; exact hmL hxy
  · simp only [hx, hy, ↓reduceIte]; exact (hmL.monotone hx).trans_lt (hglue ▸ hmR (lt_of_not_ge hy))
  · exact absurd (le_trans hxy.le hy) hx
  · simp only [hx, hy, ↓reduceIte]; exact hmR hxy

private lemma lipschitzOn_ite_le {gL gR : ℝ → ℝ} {a L : ℝ}
    (hglue : gL a = gR a) {S : Set ℝ} (ha : a ∈ S)
    (hLipL : ∀ x ∈ S, ∀ y ∈ S, x ≤ a → y ≤ a → |gL x - gL y| ≤ L * |x - y|)
    (hLipR : ∀ x ∈ S, ∀ y ∈ S, a ≤ x → a ≤ y → |gR x - gR y| ≤ L * |x - y|) :
    ∀ x ∈ S, ∀ y ∈ S,
      |(if x ≤ a then gL x else gR x) - (if y ≤ a then gL y else gR y)| ≤ L * |x - y| := by
  have hcross : ∀ x ∈ S, ∀ y ∈ S, x ≤ a → a < y → |gL x - gR y| ≤ L * |x - y| := by
    intro x hx y hy hxa hay
    have h1 := hLipL x hx a ha hxa le_rfl
    have h2 := hLipR a ha y hy le_rfl hay.le
    rw [abs_of_nonpos (sub_nonpos.mpr hxa), neg_sub] at h1
    rw [abs_of_nonpos (sub_nonpos.mpr hay.le), neg_sub] at h2
    rw [abs_of_nonpos (sub_nonpos.mpr (hxa.trans hay.le)), neg_sub]
    calc |gL x - gR y| = |(gL x - gL a) + (gR a - gR y)| := by rw [hglue]; ring_nf
      _ ≤ |gL x - gL a| + |gR a - gR y| := abs_add_le _ _
      _ ≤ L * (a - x) + L * (y - a) := add_le_add h1 h2
      _ = L * (y - x) := by ring
  intro x hx y hy
  by_cases hxa : x ≤ a <;> by_cases hya : y ≤ a
  · simp only [hxa, hya, ↓reduceIte]; exact hLipL x hx y hy hxa hya
  · simp only [hxa, hya, ↓reduceIte]; exact hcross x hx y hy hxa (lt_of_not_ge hya)
  · simp only [hxa, hya, ↓reduceIte]; rw [abs_sub_comm, abs_sub_comm x y]
    exact hcross y hy x hx hya (lt_of_not_ge hxa)
  · simp only [hxa, hya, ↓reduceIte]
    exact hLipR x hx y hy (le_of_not_ge hxa) (le_of_not_ge hya)

private lemma cube_branch_continuous (c d : ℝ) : Continuous (fun x : ℝ ↦ (x - c) ^ 3 + d) :=
  ((continuous_id.sub continuous_const).pow 3).add continuous_const

private lemma cube_branch_strictMono (c d : ℝ) : StrictMono (fun x : ℝ ↦ (x - c) ^ 3 + d) := by
  intro x y hxy
  have hsq : 0 < (y - x) ^ 2 := sq_pos_of_pos (sub_pos.mpr hxy)
  have hsq2 : 0 ≤ (y + x - 2 * c) ^ 2 := sq_nonneg _
  have hfac : (y - c) ^ 3 - (x - c) ^ 3 =
      (y - x) * ((1 / 4 : ℝ) * (y - x) ^ 2 + (3 / 4 : ℝ) * (y + x - 2 * c) ^ 2) := by ring
  have hpos : 0 < (y - x) * ((1 / 4 : ℝ) * (y - x) ^ 2 + (3 / 4 : ℝ) * (y + x - 2 * c) ^ 2) :=
    mul_pos (sub_pos.mpr hxy) (by linarith)
  dsimp only; linarith

private lemma cube_branch_lipschitzOn (c d lo hi : ℝ)
    (hlo : c - 1 / 10 ≤ lo) (hhi : hi ≤ c + 1 / 10) :
    ∀ x y : ℝ, lo ≤ x → x ≤ hi → lo ≤ y → y ≤ hi →
      |((x - c) ^ 3 + d) - ((y - c) ^ 3 + d)| ≤ 1 * |x - y| := by
  intro x y hlx hxh hly hyh
  have hfac : ((x - c) ^ 3 + d) - ((y - c) ^ 3 + d) =
      (x - y) * ((x - c) ^ 2 + (x - c) * (y - c) + (y - c) ^ 2) := by ring
  have hx_abs : |x - c| ≤ 1 / 10 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hy_abs : |y - c| ≤ 1 / 10 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hq_nn : 0 ≤ (x - c) ^ 2 + (x - c) * (y - c) + (y - c) ^ 2 := by
    nlinarith [sq_nonneg ((x - c) + (y - c) / 2), sq_nonneg (y - c)]
  have hq_le : |(x - c) ^ 2 + (x - c) * (y - c) + (y - c) ^ 2| ≤ 1 := by
    rw [abs_of_nonneg hq_nn]
    nlinarith [sq_abs (x - c), sq_abs (y - c), abs_mul (x - c) (y - c),
      mul_le_mul hx_abs hy_abs (abs_nonneg _) (by norm_num)]
  rw [hfac, abs_mul, one_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hq_le

private lemma graphLapApply_coord_eq {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedGraphLaplacian V) {n : ℕ} (v : V → AgentVec n) (i : V) (k : Fin n) :
    (graphLapApply W v i).ofLp k = (W.matrix *ᵥ fun j ↦ (v j).ofLp k) i := by
  rw [graphLapApply_apply, W.mulVec_apply]; simp [Finset.sum_apply, smul_eq_mul]

private lemma sum_norm_sq_eq_sum_dot {V : Type*} [Fintype V] {n : ℕ} (v : V → AgentVec n) :
    ∑ i : V, ‖v i‖ ^ 2 = ∑ k : Fin n, (fun i ↦ (v i).ofLp k) ⬝ᵥ (fun i ↦ (v i).ofLp k) := by
  simp_rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, dotProduct]
  exact Finset.sum_comm

private lemma graphLapApply_low_of_matrix {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedGraphLaplacian V) {lam2 : ℝ}
    (hlow : ∀ x : V → ℝ, (∑ i : V, x i) = 0 → lam2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (W.matrix *ᵥ x))
    {n : ℕ} (v : V → AgentVec n) (hv : ∑ i, v i = 0) :
    lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i) := by
  have hinner : ∑ i : V, inner ℝ (v i) (graphLapApply W v i) =
      ∑ k : Fin n, (fun i ↦ (v i).ofLp k) ⬝ᵥ (W.matrix *ᵥ fun j ↦ (v j).ofLp k) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
      graphLapApply_coord_eq]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [sum_norm_sq_eq_sum_dot, hinner, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ hlow _ ?_
  simpa [WithLp.ofLp_sum] using congrFun (congrArg WithLp.ofLp hv) k

private lemma graphLapApply_high_of_matrix {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedGraphLaplacian V) {lamN2 : ℝ}
    (hhigh : ∀ x : V → ℝ, (W.matrix *ᵥ x) ⬝ᵥ (W.matrix *ᵥ x) ≤ lamN2 * (x ⬝ᵥ x))
    {n : ℕ} (v : V → AgentVec n) :
    ∑ i, ‖graphLapApply W v i‖ ^ 2 ≤ lamN2 * ∑ i, ‖v i‖ ^ 2 := by
  rw [sum_norm_sq_eq_sum_dot (graphLapApply W v), sum_norm_sq_eq_sum_dot v, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hlap : (fun i ↦ (graphLapApply W v i).ofLp k) = W.matrix *ᵥ (fun j ↦ (v j).ofLp k) :=
    funext fun i ↦ graphLapApply_coord_eq W v i k
  rw [hlap]; exact hhigh _

theorem graphLapApply_const {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedGraphLaplacian V) {n : ℕ} (c : AgentVec n) (i : V) :
    graphLapApply W (fun _ ↦ c) i = 0 := by
  simp [graphLapApply_apply]

theorem graphLapApply_add_const {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedGraphLaplacian V) {n : ℕ} (x : V → AgentVec n) (c : AgentVec n) (i : V) :
    graphLapApply W (fun j ↦ x j + c) i = graphLapApply W x i := by
  simp [graphLapApply_apply]

/-- KKT stationarity together with strong convexity implies global RAP optimality. -/
theorem isRAPOptimal_of_kkt_strongConvex {V : Type*} [Fintype V] {n : ℕ}
    {f : V → AgentVec n → ℝ} {l : V → ℝ} (hf : ∀ i, IsStrongConvexGrad (l i) (f i))
    {q xStar : V → AgentVec n} (hfeas : IsRAPFeasible q xStar)
    (hkkt : ∀ i j : V, gradient (f i) (xStar i) = gradient (f j) (xStar j)) :
    IsRAPFeasible q xStar ∧
      ∀ x : V → AgentVec n, IsRAPFeasible q x → ∑ i, f i (xStar i) ≤ ∑ i, f i (x i) := by
  refine ⟨hfeas, fun x hx ↦ ?_⟩
  rcases isEmpty_or_nonempty V with hV | ⟨⟨i₀⟩⟩
  · simp
  · rw [isRAPFeasible_iff] at hx hfeas
    have hgrad : ∀ i : V, inner ℝ (gradient (f i) (xStar i)) (x i - xStar i) =
        inner ℝ (gradient (f i₀) (xStar i₀)) (x i - xStar i) := fun i ↦ by rw [hkkt i i₀]
    have hsum_inner : ∑ i : V, inner ℝ (gradient (f i) (xStar i)) (x i - xStar i) = 0 := by
      simp_rw [hgrad, ← inner_sum, Finset.sum_sub_distrib, hx, hfeas, sub_self, inner_zero_right]
    have hlow : ∀ i : V,
        f i (xStar i) + inner ℝ (gradient (f i) (xStar i)) (x i - xStar i) ≤ f i (x i) := by
      intro i
      have hnonneg : 0 ≤ (l i / 2) * ‖x i - xStar i‖ ^ 2 := by
        have hl := (hf i).pos; positivity
      linarith [(hf i).ineq (xStar i) (x i)]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hlow i
    rw [Finset.sum_add_distrib, hsum_inner, add_zero] at hsum; exact hsum

/-- KKT stationarity together with strong convexity implies global consensus optimality. -/
theorem isConsensusOptimal_of_kkt_strongConvex {V : Type*} [Fintype V] {n : ℕ}
    {f : V → AgentVec n → ℝ} {l : V → ℝ} (hf : ∀ i, IsStrongConvexGrad (l i) (f i))
    {xStar : V → AgentVec n} (hcons : IsConsensusFeasible xStar)
    (hkkt : ∑ i : V, gradient (f i) (xStar i) = 0) :
    IsConsensusFeasible xStar ∧
      ∀ x : V → AgentVec n, IsConsensusFeasible x → ∑ i, f i (xStar i) ≤ ∑ i, f i (x i) := by
  refine ⟨hcons, fun x hx ↦ ?_⟩
  rcases isEmpty_or_nonempty V with hV | ⟨⟨i₀⟩⟩
  · simp
  · rw [isConsensusFeasible_iff] at hx hcons
    have hdiff : ∀ i : V, x i - xStar i = x i₀ - xStar i₀ := fun i ↦ by rw [hx i i₀, hcons i i₀]
    have hsum_inner : ∑ i : V, inner ℝ (gradient (f i) (xStar i)) (x i - xStar i) = 0 := by
      simp_rw [hdiff, ← sum_inner, hkkt, inner_zero_left]
    have hlow : ∀ i : V,
        f i (xStar i) + inner ℝ (gradient (f i) (xStar i)) (x i - xStar i) ≤ f i (x i) := by
      intro i
      have hnonneg : 0 ≤ (l i / 2) * ‖x i - xStar i‖ ^ 2 := by
        have hl := (hf i).pos; positivity
      linarith [(hf i).ineq (xStar i) (x i)]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hlow i
    rw [Finset.sum_add_distrib, hsum_inner, add_zero] at hsum; exact hsum

/-! ### Example 4.2: Piecewise Time-Base Generators and Disturbance Bounds -/

/-- Smooth increasing base function `ϑ(t) = (2 / π) * exp(t) * (π / 2 + arctan(t))`
(`pre9.4.tex:354, 520`). -/
noncomputable def vartheta (t : ℝ) : ℝ :=
  (2 / Real.pi) * Real.exp t * (Real.pi / 2 + Real.arctan t)

/-- Exact derivative `ϑ'(t) = (2 / π) * exp(t) * (π / 2 + arctan(t) + (1 + t²)⁻¹)`. -/
noncomputable def varthetaDeriv (t : ℝ) : ℝ :=
  (2 / Real.pi) * Real.exp t * (Real.pi / 2 + Real.arctan t + (1 + t ^ 2)⁻¹)

theorem vartheta_pos (t : ℝ) : 0 < vartheta t := by
  unfold vartheta; have := Real.pi_pos
  have harc : 0 < Real.pi / 2 + Real.arctan t := by linarith [Real.neg_pi_div_two_lt_arctan t]
  positivity

theorem hasDerivAt_vartheta (t : ℝ) : HasDerivAt vartheta (varthetaDeriv t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (2 / Real.pi) * Real.exp s) ((2 / Real.pi) * Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_mul (2 / Real.pi)
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.pi / 2 + Real.arctan s) (1 + t ^ 2)⁻¹ t := by
    simpa using (Real.hasDerivAt_arctan t).const_add (Real.pi / 2)
  convert h1.mul h2 using 1
  · rfl
  · unfold varthetaDeriv; ring

theorem varthetaDeriv_div_vartheta (t : ℝ) :
    varthetaDeriv t / vartheta t = 1 + 1 / ((Real.pi / 2 + Real.arctan t) * (1 + t ^ 2)) := by
  unfold varthetaDeriv vartheta
  have hpi : (2 / Real.pi) * Real.exp t ≠ 0 := by have := Real.pi_pos; positivity
  have harc : Real.pi / 2 + Real.arctan t ≠ 0 := by linarith [Real.neg_pi_div_two_lt_arctan t]
  have hsq : 1 + t ^ 2 ≠ 0 := by positivity
  have hden : Real.pi + 2 * Real.arctan t ≠ 0 := by linarith [Real.neg_pi_div_two_lt_arctan t]
  field_simp [hpi, harc, hsq]

theorem one_le_varthetaDeriv_div_vartheta (t : ℝ) : 1 ≤ varthetaDeriv t / vartheta t := by
  rw [varthetaDeriv_div_vartheta]
  have harc : 0 < Real.pi / 2 + Real.arctan t := by linarith [Real.neg_pi_div_two_lt_arctan t]
  have hsq : 0 < 1 + t ^ 2 := by positivity
  have hpos : 0 < 1 / ((Real.pi / 2 + Real.arctan t) * (1 + t ^ 2)) := by positivity
  linarith

/-- Piecewise TBG `A₁(t, tₚ)` with `tₚ = 0.05 = 1 / 20` (`pre9.4.tex:509-513`). -/
noncomputable def tbgA1 (t : ℝ) : ℝ :=
  if t ≤ 1 / 20 then -100 * (varthetaDeriv t / vartheta t) else -10

/-- Piecewise TBG `A₂(t, tₚ)` with `tₚ = 0.05 = 1 / 20` (`pre9.4.tex:514-518`). -/
noncomputable def tbgA2 (t : ℝ) : ℝ :=
  if t ≤ 1 / 20 then -100 * (varthetaDeriv t / vartheta t) else -200

theorem tbgA1_le_neg_ten (t : ℝ) : tbgA1 t ≤ -10 := by
  unfold tbgA1; split_ifs <;> linarith [one_le_varthetaDeriv_div_vartheta t]

theorem tbgA2_le_neg_hundred (t : ℝ) : tbgA2 t ≤ -100 := by
  unfold tbgA2; split_ifs <;> linarith [one_le_varthetaDeriv_div_vartheta t]

/-- Nonlinear disturbance bound `|40 * sin(t)| ≤ 40` in Example 4.2 (4) (`pre9.4.tex:524`). -/
theorem example4_2_disturbance_sin (t : ℝ) : |40 * Real.sin t| ≤ 40 := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 40)]; nlinarith [Real.abs_sin_le_one t]

/-- Nonlinear disturbance bound `|50 * cos(t)| ≤ 50` in Example 4.2 (5) (`pre9.4.tex:525`). -/
theorem example4_2_disturbance_cos (t : ℝ) : |50 * Real.cos t| ≤ 50 := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 50)]; nlinarith [Real.abs_cos_le_one t]

/-- Constant disturbance bound `|60| ≤ 60` in Example 4.2 (6) (`pre9.4.tex:526`). -/
theorem example4_2_disturbance_const : |(60 : ℝ)| ≤ 60 := by norm_num

/-! ### Example 5.1: Four-Agent Economic Dispatch on `C₄` -/

/-- Undirected 4-cycle graph `C₄` (`0 - 1 - 2 - 3 - 0`). -/
def cycle4Graph : SimpleGraph (Fin 4) where
  Adj i j := (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

instance : DecidableRel cycle4Graph.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val))

/-- Graph Laplacian `L = [2,-1,0,-1; -1,2,-1,0; 0,-1,2,-1; -1,0,-1,2]` of `C₄`
(`pre9.4.tex:1051`). -/
def laplacianC4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ 2, -1,  0, -1; -1,  2, -1,  0; 0, -1,  2, -1; -1,  0, -1,  2]

private lemma laplacianC4_apply (i j : Fin 4) :
    laplacianC4 i j =
      if i = j then 2 else if (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val then -1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [laplacianC4]

theorem laplacianC4_eq_lapMatrix : laplacianC4 = cycle4Graph.lapMatrix ℝ := by
  ext i j; rw [laplacianC4_apply]
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
    Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply,
    cycle4Graph.degree_eq_sum_if_adj (R := ℝ), Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [cycle4Graph] <;> norm_num

private lemma laplacianC4_low_matrix (x : Fin 4 → ℝ) (hx : (∑ i : Fin 4, x i) = 0) :
    2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (laplacianC4 *ᵥ x) := by
  simp only [Fin.sum_univ_four] at hx
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, laplacianC4_apply]; norm_num
  have hlin : (x 0 + x 2) * (x 0 + x 1 + x 2 + x 3) = 0 := by rw [hx, mul_zero]
  nlinarith [sq_nonneg (x 0 + x 2)]

private lemma laplacianC4_high_matrix (x : Fin 4 → ℝ) :
    (laplacianC4 *ᵥ x) ⬝ᵥ (laplacianC4 *ᵥ x) ≤ 16 * (x ⬝ᵥ x) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, laplacianC4_apply]; norm_num
  nlinarith [sq_nonneg (x 0 + x 1 + x 2 + x 3), sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 3)]

/-- Spectral certificate `ConnectedLaplacianData` for `C₄` (`λ₂ = 2`, `λ_N(L²) = 16`). -/
theorem connectedLaplacianData_C4 : ConnectedLaplacianData laplacianC4 where
  two_le_card := by decide
  isSymm := by rw [laplacianC4_eq_lapMatrix]; exact cycle4Graph.isSymm_lapMatrix ℝ
  posSemidef := by rw [laplacianC4_eq_lapMatrix]; exact cycle4Graph.posSemidef_lapMatrix ℝ
  ker_consensus x := by
    constructor
    · intro hx i j
      have h0 := congrFun hx 0; have h1 := congrFun hx 1
      have h2 := congrFun hx 2; have h3 := congrFun hx 3
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, laplacianC4_apply,
        Pi.zero_apply] at h0 h1 h2 h3
      norm_num at h0 h1 h2 h3; fin_cases i <;> fin_cases j <;> simp <;> linarith
    · intro h; ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, laplacianC4_apply, Pi.zero_apply]
      fin_cases i <;> norm_num <;> linarith [h 0 1, h 1 2, h 2 3, h 3 0]
  exists_eigs := ⟨2, 16, by norm_num, by norm_num, laplacianC4_low_matrix, laplacianC4_high_matrix⟩

/-- Weighted graph Laplacian for `C₄` matching `laplacianC4` (`pre9.4.tex:1051`). -/
def laplacianC4_weighted : WeightedGraphLaplacian (Fin 4) where
  weight i j := if cycle4Graph.Adj i j then 1 else 0
  weight_nonneg i j := by split_ifs <;> norm_num
  weight_symm i j := by simp [cycle4Graph.adj_comm]
  weight_diag i := by simp

private lemma cycle4Graph_adj (i j : Fin 4) :
    cycle4Graph.Adj i j ↔ (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val := Iff.rfl

@[simp]
theorem laplacianC4_weighted_weight (i j : Fin 4) :
    laplacianC4_weighted.weight i j = if cycle4Graph.Adj i j then 1 else 0 := by
  unfold laplacianC4_weighted; rfl

theorem laplacianC4_weighted_matrix : laplacianC4_weighted.matrix = laplacianC4 := by
  ext i j; rw [WeightedGraphLaplacian.matrix_apply, laplacianC4_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [laplacianC4_weighted_weight, Fin.sum_univ_four, cycle4Graph_adj] <;> norm_num

theorem laplacianC4_weighted_connected : ConnectedLaplacianData laplacianC4_weighted.matrix := by
  rw [laplacianC4_weighted_matrix]; exact connectedLaplacianData_C4

theorem laplacianC4_weighted_low (n : ℕ) (v : Fin 4 → AgentVec n) (hv : ∑ i, v i = 0) :
    (2 : ℝ) * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply laplacianC4_weighted v i) :=
  graphLapApply_low_of_matrix laplacianC4_weighted
    (fun x hx ↦ by rw [laplacianC4_weighted_matrix]; exact laplacianC4_low_matrix x hx) v hv

theorem laplacianC4_weighted_high (n : ℕ) (v : Fin 4 → AgentVec n) :
    ∑ i, ‖graphLapApply laplacianC4_weighted v i‖ ^ 2 ≤ (16 : ℝ) * ∑ i, ‖v i‖ ^ 2 :=
  graphLapApply_high_of_matrix laplacianC4_weighted
    (fun x ↦ by rw [laplacianC4_weighted_matrix]; exact laplacianC4_high_matrix x) v

private lemma graphLapApply_C4 {n : ℕ} (v : Fin 4 → AgentVec n) :
    graphLapApply laplacianC4_weighted v 0 = (v 0 - v 1) + (v 0 - v 3) ∧
    graphLapApply laplacianC4_weighted v 1 = (v 1 - v 0) + (v 1 - v 2) ∧
    graphLapApply laplacianC4_weighted v 2 = (v 2 - v 1) + (v 2 - v 3) ∧
    graphLapApply laplacianC4_weighted v 3 = (v 3 - v 0) + (v 3 - v 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [graphLapApply_apply, Fin.sum_univ_four, laplacianC4_weighted_weight, cycle4Graph_adj]
    norm_num

/-- Economic dispatch quadratic costs (`pre9.4.tex:1046-1047`). -/
noncomputable def edCost (i : Fin 4) (x : AgentVec 1) : ℝ :=
  match i with
  | 0 => 2 * (x 0) ^ 2 + 3 * (x 0)
  | 1 => (x 0) ^ 2 + 4 * (x 0)
  | 2 => (1 / 2) * (x 0) ^ 2 + 5 * (x 0)
  | 3 => (3 / 2) * (x 0) ^ 2 + 2 * (x 0)

/-- Local demand allocation summing to `q₀ = 145` (`pre9.4.tex:1052`). -/
noncomputable def edDemand : Fin 4 → AgentVec 1
  | 0 => vec1 145
  | _ => vec1 0

/-- Exact global optimal dispatch `x* = (883/50, 1741/50, 1716/25, 597/25)` (`λ* = 1841/25`). -/
noncomputable def edXStar : Fin 4 → AgentVec 1
  | 0 => vec1 (883 / 50)
  | 1 => vec1 (1741 / 50)
  | 2 => vec1 (1716 / 25)
  | 3 => vec1 (597 / 25)

private lemma hasDerivAt_edCost1D (i : Fin 4) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ edCost i (vec1 s))
      (match i with | 0 => 4 * t + 3 | 1 => 2 * t + 4 | 2 => t + 5 | 3 => 3 * t + 2) t := by
  fin_cases i <;> simp only [edCost, vec1_apply]
  · convert hasDerivAt_quad 2 3 0 t using 1 <;> [ext s; skip] <;> ring
  · simpa using hasDerivAt_quad 1 4 0 t
  · simpa using hasDerivAt_quad (1 / 2) 5 0 t
  · convert hasDerivAt_quad (3 / 2) 2 0 t using 1 <;> [ext s; skip] <;> ring

theorem edCost_isMSmooth (i : Fin 4) : IsMSmooth 4 (edCost i) := by
  refine isMSmooth_vec1 (hasDerivAt_edCost1D i) (by norm_num) fun t s ↦ ?_
  fin_cases i <;> dsimp
  · rw [show 4 * t + 3 - (4 * s + 3) = 4 * (t - s) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  · rw [show 2 * t + 4 - (2 * s + 4) = 2 * (t - s) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith [abs_nonneg (t - s)]
  · rw [show t + 5 - (s + 5) = t - s by ring]; nlinarith [abs_nonneg (t - s)]
  · rw [show 3 * t + 2 - (3 * s + 2) = 3 * (t - s) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]; nlinarith [abs_nonneg (t - s)]

theorem edCost_isStrongConvexGrad (i : Fin 4) : IsStrongConvexGrad 1 (edCost i) := by
  refine isStrongConvexGrad_vec1 (hasDerivAt_edCost1D i) (by norm_num) fun t s ↦ ?_
  fin_cases i <;> dsimp [edCost] <;> simp only [vec1_apply] <;> nlinarith [sq_nonneg (s - t)]

theorem edXStar_isRAPFeasible : IsRAPFeasible edDemand edXStar := by
  rw [isRAPFeasible_iff]; ext k; simp [Fin.sum_univ_four, edDemand, edXStar]; norm_num

theorem edXStar_equal_gradients (i j : Fin 4) :
    gradient (edCost i) (edXStar i) = gradient (edCost j) (edXStar j) := by
  have hval : ∀ m : Fin 4, gradient (edCost m) (edXStar m) = vec1 (1841 / 25) := fun m ↦ by
    rw [gradient_vec1 (hasDerivAt_edCost1D m)]
    fin_cases m <;> dsimp [edXStar] <;> congr 1 <;> norm_num
  rw [hval i, hval j]

theorem edXStar_isRAPOptimal :
    IsRAPFeasible edDemand edXStar ∧
      ∀ x : Fin 4 → AgentVec 1, IsRAPFeasible edDemand x →
        ∑ i : Fin 4, edCost i (edXStar i) ≤ ∑ i : Fin 4, edCost i (x i) :=
  isRAPOptimal_of_kkt_strongConvex edCost_isStrongConvexGrad
    edXStar_isRAPFeasible edXStar_equal_gradients

theorem edXStar_unique_optimal {x : Fin 4 → AgentVec 1} (hx : IsRAPFeasible edDemand x)
    (hmin : ∑ i : Fin 4, edCost i (x i) ≤ ∑ i : Fin 4, edCost i (edXStar i)) :
    x = edXStar := by
  have hsum_inner :
      ∑ i : Fin 4, inner ℝ (gradient (edCost i) (edXStar i)) (x i - edXStar i) = 0 := by
    rw [isRAPFeasible_iff] at hx
    have hfeas := isRAPFeasible_iff.mp edXStar_isRAPFeasible
    have hgrad : ∀ i : Fin 4, inner ℝ (gradient (edCost i) (edXStar i)) (x i - edXStar i) =
        inner ℝ (gradient (edCost 0) (edXStar 0)) (x i - edXStar i) := fun i ↦ by
      rw [edXStar_equal_gradients i 0]
    simp_rw [hgrad, ← inner_sum, Finset.sum_sub_distrib, hx, hfeas, sub_self, inner_zero_right]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    (edCost_isStrongConvexGrad i).ineq (edXStar i) (x i)
  simp only [Finset.sum_add_distrib, hsum_inner, add_zero] at hsum
  have hnorm_sum : ∑ i : Fin 4, (1 / 2 : ℝ) * ‖x i - edXStar i‖ ^ 2 ≤ 0 := by linarith
  ext i k; fin_cases k
  have hterm : (1 / 2 : ℝ) * ‖x i - edXStar i‖ ^ 2 ≤ 0 :=
    le_trans (Finset.single_le_sum (f := fun j : Fin 4 ↦ (1 / 2 : ℝ) * ‖x j - edXStar j‖ ^ 2)
      (fun j _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)) (Finset.mem_univ i)) hnorm_sum
  have hzero : ‖x i - edXStar i‖ = 0 := by nlinarith [norm_nonneg (x i - edXStar i)]
  rw [norm_eq_zero, sub_eq_zero] at hzero
  exact congrFun (congrArg WithLp.ofLp hzero) 0

/-- Example 5.1 (`\label{E21}`, `pre9.4.tex:1045-1061`): unique global `[0, ∞)` trajectory of
MAS (4.10) on `laplacianC4_weighted` with `edCost`, `edDemand`, `A(t) = 80`, `ϱ = 8`,
`x0 = (40, 35, 45, 40)`, `y0 = z0 = u0 = 0`, explicit equilibrium at `edXStar`, and
`rapLyapunovEnergy` dissipation (`γ = 2, β = 13, ρ = 125`). -/
theorem example5_1_rap_trajectory :
    let x0 : Fin 4 → AgentVec 1 := ![vec1 40, vec1 35, vec1 45, vec1 40]
    let yStar : Fin 4 → AgentVec 1 := fun i ↦ edXStar i + vec1 (1841 / 250)
    let zStar : Fin 4 → AgentVec 1 :=
      ![vec1 (-13431 / 20), vec1 (1641 / 10), vec1 (16363 / 20), 0]
    let uStar : Fin 4 → AgentVec 1 := fun i ↦ edXStar i - zStar i
    IsRAPMASEquilibrium laplacianC4_weighted edCost edDemand 80 8 edXStar yStar zStar uStar ∧
    ∃ x y z u : ℝ → Fin 4 → AgentVec 1,
      (x 0 = x0 ∧ y 0 = 0 ∧ z 0 = 0 ∧ u 0 = 0) ∧
      IsRAPMASTrajectory laplacianC4_weighted edCost edDemand (fun _ ↦ 80) 8 x y z u ∧
      (∀ x' y' z' u' : ℝ → Fin 4 → AgentVec 1,
        (x' 0 = x0 ∧ y' 0 = 0 ∧ z' 0 = 0 ∧ u' 0 = 0) →
        IsRAPMASTrajectory laplacianC4_weighted edCost edDemand (fun _ ↦ 80) 8 x' y' z' u' →
        ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ y' t = y t ∧ z' t = z t ∧ u' t = u t) ∧
      ∃ V' : ℝ → ℝ, ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun s ↦ rapLyapunovEnergy 125 13 2
          (x s - edXStar) (y s - yStar) (z s - zStar) (u s - uStar)) (V' t) t ∧
        V' t ≤ -(80 / (125 + 13 + 3 * 2)) *
            rapLyapunovEnergy 125 13 2
              (x t - edXStar) (y t - yStar) (z t - zStar) (u t - uStar) +
          (2 * 8 * rapLambda1 125 2 4 16 / min 125 13) *
            rapLyapunovEnergy 125 13 2
              (x t - edXStar) (y t - yStar) (z t - zStar) (u t - uStar) +
          8 * ((125 + 2 * 2) / 2) * ∑ i, ‖consensusDisagree (z t - zStar) i‖ ^ 2 := by
  intro x0 yStar zStar uStar
  have heq :
      IsRAPMASEquilibrium laplacianC4_weighted edCost edDemand 80 8 edXStar yStar zStar uStar := by
    rw [isRAPMASEquilibrium_iff]
    have hgrad : ∀ i : Fin 4, gradient (edCost i) (edXStar i) = vec1 (1841 / 25) := fun i ↦ by
      rw [edXStar_equal_gradients i 0, gradient_vec1 (hasDerivAt_edCost1D 0)]
      dsimp [edXStar]; congr 1; norm_num
    have hy_lap : ∀ i : Fin 4,
        graphLapApply laplacianC4_weighted yStar i = graphLapApply laplacianC4_weighted edXStar i :=
      fun i ↦ graphLapApply_add_const laplacianC4_weighted edXStar (vec1 (1841 / 250)) i
    have hx_lap := graphLapApply_C4 edXStar
    have hz_lap := graphLapApply_C4 zStar
    have hu_eq : uStar = edXStar - zStar := rfl
    intro i; refine ⟨?_, ?_, ?_, ?_⟩
    · ext k; simp [yStar, hgrad i]; norm_num
    · rw [hy_lap i]
      fin_cases i <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
         first | rw [hx_lap.1, hz_lap.1] | rw [hx_lap.2.1, hz_lap.2.1] |
           rw [hx_lap.2.2.1, hz_lap.2.2.1] | rw [hx_lap.2.2.2, hz_lap.2.2.2])
      all_goals (ext k; simp [edXStar, edDemand, zStar]; norm_num)
    · rw [hy_lap i, hu_eq, graphLapApply_sub_apply]; abel
    · rw [hy_lap i, sub_self]
  refine ⟨heq, rap_ivp_lyapunovEnergy_hasDerivAt_le (W := laplacianC4_weighted) (f := edCost)
    (q := edDemand) (A := fun _ ↦ 80) (A0 := 80) (varrho := 8) (M := 4) (lam2 := 2)
    (lamN2 := 16) (rho := 125) (beta := 13) (gamma := 2) (by norm_num) (fun _ _ ↦ rfl)
    (by norm_num) edCost_isMSmooth (laplacianC4_weighted_low 1) (laplacianC4_weighted_high 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) x0 0 0 0 heq⟩

/-! ### Examples 5.2 & 5.7: Three-Agent Path `P₃` and Identical Strictly Convex Costs -/

/-- Undirected 3-vertex path graph `P₃` (`0 - 1 - 2`). -/
def path3Graph : SimpleGraph (Fin 3) where
  Adj i j := (i.val + 1 = j.val) ∨ (j.val + 1 = i.val)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

instance : DecidableRel path3Graph.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i.val + 1 = j.val) ∨ (j.val + 1 = i.val)))

/-- Graph Laplacian `L = [1,-1,0; -1,2,-1; 0,-1,1]` of `P₃` (`pre9.4.tex:1083`). -/
def laplacianP3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![ 1, -1,  0; -1,  2, -1; 0, -1,  1]

private lemma laplacianP3_apply (i j : Fin 3) :
    laplacianP3 i j =
      if i = j then (if i.val = 1 then 2 else 1)
      else if (i.val + 1 = j.val) ∨ (j.val + 1 = i.val) then -1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [laplacianP3]

theorem laplacianP3_eq_lapMatrix : laplacianP3 = path3Graph.lapMatrix ℝ := by
  ext i j; rw [laplacianP3_apply]
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
    Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply,
    path3Graph.degree_eq_sum_if_adj (R := ℝ), Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [path3Graph]; norm_num

private lemma laplacianP3_low_matrix (x : Fin 3 → ℝ) (hx : (∑ i : Fin 3, x i) = 0) :
    1 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (laplacianP3 *ᵥ x) := by
  simp only [Fin.sum_univ_three] at hx
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, laplacianP3_apply]; norm_num
  have hlin : x 1 * (x 0 + x 1 + x 2) = 0 := by rw [hx, mul_zero]
  nlinarith [sq_nonneg (x 1)]

private lemma laplacianP3_high_matrix (x : Fin 3 → ℝ) :
    (laplacianP3 *ᵥ x) ⬝ᵥ (laplacianP3 *ᵥ x) ≤ 9 * (x ⬝ᵥ x) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, laplacianP3_apply]; norm_num
  nlinarith [sq_nonneg (x 0 + x 1 + x 2), sq_nonneg (x 0 - x 2)]

/-- Spectral certificate `ConnectedLaplacianData` for `P₃` (`λ₂ = 1`, `λ_N(L²) = 9`). -/
theorem connectedLaplacianData_P3 : ConnectedLaplacianData laplacianP3 where
  two_le_card := by decide
  isSymm := by rw [laplacianP3_eq_lapMatrix]; exact path3Graph.isSymm_lapMatrix ℝ
  posSemidef := by rw [laplacianP3_eq_lapMatrix]; exact path3Graph.posSemidef_lapMatrix ℝ
  ker_consensus x := by
    constructor
    · intro hx i j
      have h0 := congrFun hx 0; have h1 := congrFun hx 1; have h2 := congrFun hx 2
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, laplacianP3_apply,
        Pi.zero_apply] at h0 h1 h2
      norm_num at h0 h1 h2; fin_cases i <;> fin_cases j <;> simp <;> linarith
    · intro h; ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, laplacianP3_apply, Pi.zero_apply]
      fin_cases i <;> norm_num <;> linarith [h 0 1, h 1 2]
  exists_eigs := ⟨1, 9, by norm_num, by norm_num, laplacianP3_low_matrix, laplacianP3_high_matrix⟩

/-- Weighted graph Laplacian for `P₃` matching `laplacianP3` (`pre9.4.tex:1083`). -/
def laplacianP3_weighted : WeightedGraphLaplacian (Fin 3) where
  weight i j := if path3Graph.Adj i j then 1 else 0
  weight_nonneg i j := by split_ifs <;> norm_num
  weight_symm i j := by simp [path3Graph.adj_comm]
  weight_diag i := by simp

private lemma path3Graph_adj (i j : Fin 3) :
    path3Graph.Adj i j ↔ (i.val + 1 = j.val) ∨ (j.val + 1 = i.val) := Iff.rfl

@[simp]
theorem laplacianP3_weighted_weight (i j : Fin 3) :
    laplacianP3_weighted.weight i j = if path3Graph.Adj i j then 1 else 0 := by
  unfold laplacianP3_weighted; rfl

theorem laplacianP3_weighted_matrix : laplacianP3_weighted.matrix = laplacianP3 := by
  ext i j; rw [WeightedGraphLaplacian.matrix_apply, laplacianP3_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [laplacianP3_weighted_weight, Fin.sum_univ_three, path3Graph_adj] <;> norm_num

theorem laplacianP3_weighted_connected : ConnectedLaplacianData laplacianP3_weighted.matrix := by
  rw [laplacianP3_weighted_matrix]; exact connectedLaplacianData_P3

theorem laplacianP3_weighted_low (n : ℕ) (v : Fin 3 → AgentVec n) (hv : ∑ i, v i = 0) :
    (1 : ℝ) * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply laplacianP3_weighted v i) :=
  graphLapApply_low_of_matrix laplacianP3_weighted
    (fun x hx ↦ by rw [laplacianP3_weighted_matrix]; exact laplacianP3_low_matrix x hx) v hv

theorem laplacianP3_weighted_high (n : ℕ) (v : Fin 3 → AgentVec n) :
    ∑ i, ‖graphLapApply laplacianP3_weighted v i‖ ^ 2 ≤ (9 : ℝ) * ∑ i, ‖v i‖ ^ 2 :=
  graphLapApply_high_of_matrix laplacianP3_weighted
    (fun x ↦ by rw [laplacianP3_weighted_matrix]; exact laplacianP3_high_matrix x) v

theorem graphLapApply_P3 {n : ℕ} (v : Fin 3 → AgentVec n) :
    graphLapApply laplacianP3_weighted v 0 = v 0 - v 1 ∧
    graphLapApply laplacianP3_weighted v 1 = (v 1 - v 0) + (v 1 - v 2) ∧
    graphLapApply laplacianP3_weighted v 2 = v 2 - v 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [graphLapApply_apply, Fin.sum_univ_three, laplacianP3_weighted_weight, path3Graph_adj]
    norm_num

/-- Exact 12-piece continuous strictly increasing derivative in Example 5.2 (`\label{5e6}`,
`pre9.4.tex:1067-1078`). -/
noncomputable def ex52Deriv1D (x : ℝ) : ℝ :=
  if x ≤ -(1 : ℝ) then (11 / 1000 : ℝ) * x
  else if x ≤ -(4 / 5 : ℝ) then (x + 9 / 10) ^ 3 - 1 / 100
  else if x ≤ -(3 / 5 : ℝ) then (x + 7 / 10) ^ 3 - 8 / 1000
  else if x ≤ -(2 / 5 : ℝ) then (x + 5 / 10) ^ 3 - 6 / 1000
  else if x ≤ -(1 / 5 : ℝ) then (x + 3 / 10) ^ 3 - 4 / 1000
  else if x ≤ (0 : ℝ) then (x + 1 / 10) ^ 3 - 2 / 1000
  else if x ≤ (1 / 5 : ℝ) then (x - 1 / 10) ^ 3
  else if x ≤ (2 / 5 : ℝ) then (x - 3 / 10) ^ 3 + 2 / 1000
  else if x ≤ (3 / 5 : ℝ) then (x - 5 / 10) ^ 3 + 4 / 1000
  else if x ≤ (4 / 5 : ℝ) then (x - 7 / 10) ^ 3 + 6 / 1000
  else if x ≤ (1 : ℝ) then (x - 9 / 10) ^ 3 + 8 / 1000
  else (9 / 1000 : ℝ) * x

private lemma ex52Deriv1D_eq_shifts (x : ℝ) :
    ex52Deriv1D x =
      if x ≤ -(1 : ℝ) then (11 / 1000 : ℝ) * x
      else if x ≤ -(4 / 5 : ℝ) then (x - (-(9 / 10))) ^ 3 + (-(1 / 100))
      else if x ≤ -(3 / 5 : ℝ) then (x - (-(7 / 10))) ^ 3 + (-(8 / 1000))
      else if x ≤ -(2 / 5 : ℝ) then (x - (-(5 / 10))) ^ 3 + (-(6 / 1000))
      else if x ≤ -(1 / 5 : ℝ) then (x - (-(3 / 10))) ^ 3 + (-(4 / 1000))
      else if x ≤ (0 : ℝ) then (x - (-(1 / 10))) ^ 3 + (-(2 / 1000))
      else if x ≤ (1 / 5 : ℝ) then (x - (1 / 10)) ^ 3 + 0
      else if x ≤ (2 / 5 : ℝ) then (x - (3 / 10)) ^ 3 + (2 / 1000)
      else if x ≤ (3 / 5 : ℝ) then (x - (5 / 10)) ^ 3 + (4 / 1000)
      else if x ≤ (4 / 5 : ℝ) then (x - (7 / 10)) ^ 3 + (6 / 1000)
      else if x ≤ (1 : ℝ) then (x - (9 / 10)) ^ 3 + (8 / 1000)
      else (9 / 1000 : ℝ) * x := by
  have hneg : ∀ c d : ℝ, (x - -c) ^ 3 + -d = (x + c) ^ 3 - d := fun _ _ ↦ by ring
  unfold ex52Deriv1D; simp only [hneg, add_zero]

private lemma ex52_cont_step {gR : ℝ → ℝ} {a c d : ℝ}
    (hcR : Continuous gR) (hglue : (a - c) ^ 3 + d = gR a) :
    Continuous (fun x ↦ if x ≤ a then (x - c) ^ 3 + d else gR x) :=
  continuous_ite_le (cube_branch_continuous c d) hcR hglue

private lemma ex52_mono_step {gR : ℝ → ℝ} {a c d : ℝ}
    (hmR : StrictMono gR) (hglue : (a - c) ^ 3 + d = gR a) :
    StrictMono (fun x ↦ if x ≤ a then (x - c) ^ 3 + d else gR x) :=
  strictMono_ite_le (cube_branch_strictMono c d) hmR hglue

private lemma ex52_lip_step (lo a c d : ℝ) {gR : ℝ → ℝ}
    (hlo : c - 1 / 10 ≤ lo) (ha : lo ≤ a) (hac : a ≤ c + 1 / 10)
    (hglue : (a - c) ^ 3 + d = gR a)
    (hR : ∀ x ∈ Set.Ici a, ∀ y ∈ Set.Ici a, |gR x - gR y| ≤ 1 * |x - y|) :
    ∀ x ∈ Set.Ici lo, ∀ y ∈ Set.Ici lo,
      |(if x ≤ a then (x - c) ^ 3 + d else gR x) -
        (if y ≤ a then (y - c) ^ 3 + d else gR y)| ≤ 1 * |x - y| :=
  lipschitzOn_ite_le hglue ha
    (fun x hx y hy hxa hya ↦ cube_branch_lipschitzOn c d lo a hlo hac x y hx hxa hy hya)
    (fun x _ y _ hax hay ↦ hR x hax y hay)

theorem continuous_ex52Deriv1D : Continuous ex52Deriv1D := by
  have heq : ex52Deriv1D = _ := funext ex52Deriv1D_eq_shifts
  rw [heq]
  refine continuous_ite_le (continuous_const.mul continuous_id) ?_ (by norm_num)
  refine ex52_cont_step (ex52_cont_step (ex52_cont_step (ex52_cont_step (ex52_cont_step
    (ex52_cont_step (ex52_cont_step (ex52_cont_step (ex52_cont_step (ex52_cont_step
      (continuous_const.mul continuous_id) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  all_goals norm_num

theorem strictMono_ex52Deriv1D : StrictMono ex52Deriv1D := by
  have heq : ex52Deriv1D = _ := funext ex52Deriv1D_eq_shifts
  rw [heq]
  refine strictMono_ite_le (strictMono_id.const_mul (by norm_num)) ?_ (by norm_num)
  refine ex52_mono_step (ex52_mono_step (ex52_mono_step (ex52_mono_step (ex52_mono_step
    (ex52_mono_step (ex52_mono_step (ex52_mono_step (ex52_mono_step (ex52_mono_step
      (strictMono_id.const_mul (by norm_num)) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  all_goals norm_num

theorem ex52Deriv1D_lipschitz (t s : ℝ) : |ex52Deriv1D t - ex52Deriv1D s| ≤ 1 * |t - s| := by
  rw [ex52Deriv1D_eq_shifts t, ex52Deriv1D_eq_shifts s]
  let gR : ℝ → ℝ := fun x ↦
    if x ≤ -(4 / 5 : ℝ) then (x - -(9 / 10 : ℝ)) ^ 3 + -(1 / 100 : ℝ)
    else if x ≤ -(3 / 5 : ℝ) then (x - -(7 / 10 : ℝ)) ^ 3 + -(8 / 1000 : ℝ)
    else if x ≤ -(2 / 5 : ℝ) then (x - -(5 / 10 : ℝ)) ^ 3 + -(6 / 1000 : ℝ)
    else if x ≤ -(1 / 5 : ℝ) then (x - -(3 / 10 : ℝ)) ^ 3 + -(4 / 1000 : ℝ)
    else if x ≤ (0 : ℝ) then (x - -(1 / 10 : ℝ)) ^ 3 + -(2 / 1000 : ℝ)
    else if x ≤ (1 / 5 : ℝ) then (x - (1 / 10 : ℝ)) ^ 3 + (0 : ℝ)
    else if x ≤ (2 / 5 : ℝ) then (x - (3 / 10 : ℝ)) ^ 3 + (2 / 1000 : ℝ)
    else if x ≤ (3 / 5 : ℝ) then (x - (5 / 10 : ℝ)) ^ 3 + (4 / 1000 : ℝ)
    else if x ≤ (4 / 5 : ℝ) then (x - (7 / 10 : ℝ)) ^ 3 + (6 / 1000 : ℝ)
    else if x ≤ (1 : ℝ) then (x - (9 / 10 : ℝ)) ^ 3 + (8 / 1000 : ℝ)
    else (9 / 1000 : ℝ) * x
  refine lipschitzOn_ite_le (gL := fun x ↦ (11 / 1000 : ℝ) * x) (gR := gR)
    (S := Set.univ) (a := (-1 : ℝ)) (L := 1) (by dsimp only [gR]; norm_num) (Set.mem_univ _)
    (fun x _ y _ _ _ ↦ by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 11 / 1000)]
      exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
    (fun x _ y _ hx hy ↦ ?_) t (Set.mem_univ t) s (Set.mem_univ s)
  dsimp only [gR]
  refine (ex52_lip_step (-1) (-(4 / 5)) (-(9 / 10)) (-(1 / 100)) ?_ ?_ ?_ ?_
    (ex52_lip_step (-(4 / 5)) (-(3 / 5)) (-(7 / 10)) (-(8 / 1000)) ?_ ?_ ?_ ?_
    (ex52_lip_step (-(3 / 5)) (-(2 / 5)) (-(5 / 10)) (-(6 / 1000)) ?_ ?_ ?_ ?_
    (ex52_lip_step (-(2 / 5)) (-(1 / 5)) (-(3 / 10)) (-(4 / 1000)) ?_ ?_ ?_ ?_
    (ex52_lip_step (-(1 / 5)) 0 (-(1 / 10)) (-(2 / 1000)) ?_ ?_ ?_ ?_
    (ex52_lip_step 0 (1 / 5) (1 / 10) 0 ?_ ?_ ?_ ?_
    (ex52_lip_step (1 / 5) (2 / 5) (3 / 10) (2 / 1000) ?_ ?_ ?_ ?_
    (ex52_lip_step (2 / 5) (3 / 5) (5 / 10) (4 / 1000) ?_ ?_ ?_ ?_
    (ex52_lip_step (3 / 5) (4 / 5) (7 / 10) (6 / 1000) ?_ ?_ ?_ ?_
    (ex52_lip_step (4 / 5) 1 (9 / 10) (8 / 1000) ?_ ?_ ?_ ?_ fun x _ y _ ↦ by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 1000)]
      exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))))))))))) x hx y hy
  all_goals norm_num

/-- `C¹` strictly convex `1`-smooth cost function in Examples 5.2 and 5.7 (`\label{5e6}`,
`pre9.4.tex:1065-1087`). -/
noncomputable def ex52Cost (x : AgentVec 1) : ℝ :=
  ∫ t in (0 : ℝ)..(x 0), ex52Deriv1D t

theorem ex52Cost_def : ex52Cost = fun x : AgentVec 1 ↦ ∫ t in (0 : ℝ)..(x 0), ex52Deriv1D t := by
  unfold ex52Cost; rfl

theorem ex52Cost_apply (x : AgentVec 1) :
    ex52Cost x = ∫ t in (0 : ℝ)..(x 0), ex52Deriv1D t := by
  unfold ex52Cost; rfl

theorem hasDerivAt_ex52Cost1D (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ex52Cost (vec1 s)) (ex52Deriv1D t) t := by
  have hfn : (fun s : ℝ ↦ ex52Cost (vec1 s)) = fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, ex52Deriv1D u := by
    ext s; simp [ex52Cost_apply]
  rw [hfn]
  exact intervalIntegral.integral_hasDerivAt_right (continuous_ex52Deriv1D.intervalIntegrable 0 t)
    continuous_ex52Deriv1D.stronglyMeasurable.stronglyMeasurableAtFilter
    continuous_ex52Deriv1D.continuousAt

theorem ex52Cost_isMSmooth : IsMSmooth 1 ex52Cost :=
  isMSmooth_vec1 hasDerivAt_ex52Cost1D zero_lt_one ex52Deriv1D_lipschitz

private lemma ex52Cost1D_strictConvex : StrictConvexOn ℝ Set.univ (fun s ↦ ex52Cost (vec1 s)) := by
  have hc : Continuous (fun s ↦ ex52Cost (vec1 s)) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_ex52Cost1D t).continuousAt
  have hd : deriv (fun s ↦ ex52Cost (vec1 s)) = ex52Deriv1D :=
    funext fun t ↦ (hasDerivAt_ex52Cost1D t).deriv
  exact StrictMono.strictConvexOn_univ_of_deriv hc (by rw [hd]; exact strictMono_ex52Deriv1D)

theorem ex52Cost_strictConvex : StrictConvexOn ℝ Set.univ ex52Cost := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ hne a b ha hb hab ↦ ?_⟩
  have hne0 : z₁ 0 ≠ z₂ 0 := fun h0 ↦ hne (by ext k; fin_cases k; exact h0)
  have h1 := ex52Cost1D_strictConvex.2 (Set.mem_univ (z₁ 0)) (Set.mem_univ (z₂ 0)) hne0 ha hb hab
  have hlin : (a • z₁ + b • z₂) 0 = a * z₁ 0 + b * z₂ 0 := by simp [smul_eq_mul]
  have hcost : ∀ w : AgentVec 1, ex52Cost w = ex52Cost (vec1 (w 0)) := fun w ↦ by rw [vec1_coord]
  rw [hcost (a • z₁ + b • z₂), hcost z₁, hcost z₂, hlin]
  simpa only [smul_eq_mul] using h1

private lemma ex52Cost_strictConvex_grad_lt {c z : AgentVec 1} (hne : z ≠ c) :
    ex52Cost c + inner ℝ (gradient ex52Cost c) (z - c) < ex52Cost z := by
  have hne0 : z 0 ≠ c 0 := fun h0 ↦ hne (by ext k; fin_cases k; exact h0)
  have hgrad : inner ℝ (gradient ex52Cost c) (z - c) = ex52Deriv1D (c 0) * (z 0 - c 0) := by
    rw [gradient_vec1 hasDerivAt_ex52Cost1D, inner_vec1]; simp
  have hc : ex52Cost c = ex52Cost (vec1 (c 0)) := by rw [vec1_coord]
  have hz : ex52Cost z = ex52Cost (vec1 (z 0)) := by rw [vec1_coord]
  rw [hgrad, hc, hz]
  rcases lt_or_gt_of_ne hne0 with hlt | hgt
  · have hsl := ex52Cost1D_strictConvex.slope_lt_of_hasDerivAt
      (Set.mem_univ (z 0)) (Set.mem_univ (c 0)) hlt (hasDerivAt_ex52Cost1D (c 0))
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt)] at hsl; linarith
  · have hsl := ex52Cost1D_strictConvex.lt_slope_of_hasDerivAt
      (Set.mem_univ (c 0)) (Set.mem_univ (z 0)) hgt (hasDerivAt_ex52Cost1D (c 0))
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hgt)] at hsl; linarith

/-- Example 5.2 (`\label{5e6}`, `pre9.4.tex:1065-1087`): for identical strictly convex cost
functions on `P₃` differentiable at `-1` and total resource `q₀ = -3`, `x* = (-1, -1, -1)`
satisfies KKT stationarity (`IsRAPKKT`) and global RAP optimality (`IsRAPOptimal`). -/
theorem example5_2_rap_kkt_and_optimal {g : AgentVec 1 → ℝ}
    (hd : DifferentiableAt ℝ g (vec1 (-1))) (hconv : StrictConvexOn ℝ Set.univ g)
    {q : Fin 3 → AgentVec 1} (hq : ∑ i : Fin 3, q i = vec1 (-3)) :
    let xStar : Fin 3 → AgentVec 1 := fun _ ↦ vec1 (-1)
    IsRAPKKT (fun _ ↦ g) q xStar ∧ IsRAPOptimal (fun _ ↦ g) q xStar := by
  intro xStar
  have hfeas : IsRAPFeasible q xStar := by rw [isRAPFeasible_iff, hq]; ext k; simp [xStar]
  refine ⟨isRAPKKT_iff.mpr ⟨hfeas, ⟨-gradient g (vec1 (-1)), fun _ ↦ add_neg_cancel _⟩,
    fun _ ↦ hd⟩, isRAPOptimal_iff.mpr ⟨hfeas, fun x hx ↦ ?_⟩⟩
  rw [isRAPFeasible_iff, hq, Fin.sum_univ_three] at hx
  have hcomb : (1 / 3 : ℝ) • x 0 + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • x 1 + (1 / 2 : ℝ) • x 2) =
      vec1 (-1) := by
    ext k; have hk := congrFun (congrArg WithLp.ofLp hx) k
    simp only [WithLp.ofLp_add, Pi.add_apply, vec1_apply] at hk
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, vec1_apply]; linarith
  have hmid := hconv.convexOn.2 (Set.mem_univ (x 1)) (Set.mem_univ (x 2))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hall := hconv.convexOn.2 (Set.mem_univ (x 0))
    (Set.mem_univ ((1 / 2 : ℝ) • x 1 + (1 / 2 : ℝ) • x 2))
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
  rw [hcomb] at hall; simp only [smul_eq_mul, Fin.sum_univ_three, xStar] at hall hmid ⊢; linarith

/-- Example 5.2 (`\label{5e6}`, `pre9.4.tex:1065-1087`): `x* = (-1, -1, -1)` is a KKT point and
the unique global RAP optimal solution for the concrete 12-piece cost `ex52Cost` on `P₃` with
`q = (-3, 0, 0)`. -/
theorem example5_2_ex52Cost_rap_kkt_and_optimal :
    let f : Fin 3 → AgentVec 1 → ℝ := fun _ ↦ ex52Cost
    let q : Fin 3 → AgentVec 1 := ![vec1 (-3), 0, 0]
    let xStar : Fin 3 → AgentVec 1 := fun _ ↦ vec1 (-1)
    IsRAPKKT f q xStar ∧ IsRAPOptimal f q xStar ∧
      ∀ x : Fin 3 → AgentVec 1, IsRAPFeasible q x →
        ∑ i : Fin 3, f i (x i) ≤ ∑ i : Fin 3, f i (xStar i) → x = xStar := by
  intro f q xStar
  have hfeas : IsRAPFeasible q xStar := by
    rw [isRAPFeasible_iff]; ext k; simp [Fin.sum_univ_three, q, xStar]
  have hkkt : IsRAPKKT f q xStar := by
    rw [isRAPKKT_iff]
    refine ⟨hfeas, ⟨-gradient ex52Cost (vec1 (-1)), fun i ↦ by simp [f, xStar]⟩, fun i ↦ ?_⟩
    change DifferentiableAt ℝ ex52Cost (xStar i); exact ex52Cost_isMSmooth.differentiable (xStar i)
  have hopt_strict : ∀ x : Fin 3 → AgentVec 1, IsRAPFeasible q x → x ≠ xStar →
      ∑ i : Fin 3, f i (xStar i) < ∑ i : Fin 3, f i (x i) := by
    intro x hx hne
    obtain ⟨i0, hi0⟩ : ∃ i0 : Fin 3, x i0 ≠ xStar i0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    have hsum_inner :
        ∑ i : Fin 3, inner ℝ (gradient ex52Cost (xStar i)) (x i - xStar i) = 0 := by
      rw [isRAPFeasible_iff] at hx
      have hfeas' := isRAPFeasible_iff.mp hfeas
      have hgrad : ∀ i : Fin 3, inner ℝ (gradient ex52Cost (xStar i)) (x i - xStar i) =
          inner ℝ (gradient ex52Cost (vec1 (-1))) (x i - xStar i) := fun _ ↦ rfl
      simp_rw [hgrad, ← inner_sum, Finset.sum_sub_distrib, hx, hfeas', sub_self, inner_zero_right]
    have hlt :
        ∑ i : Fin 3, (f i (xStar i) + inner ℝ (gradient ex52Cost (xStar i)) (x i - xStar i)) <
        ∑ i : Fin 3, f i (x i) :=
      Finset.sum_lt_sum (fun i (_ : i ∈ Finset.univ) ↦ by
        by_cases h : x i = xStar i
        · rw [h, sub_self, inner_zero_right, add_zero]
        · exact (ex52Cost_strictConvex_grad_lt h).le)
        ⟨i0, Finset.mem_univ i0, ex52Cost_strictConvex_grad_lt hi0⟩
    simp only [Finset.sum_add_distrib] at hlt; rw [hsum_inner, add_zero] at hlt; exact hlt
  refine ⟨hkkt, isRAPOptimal_iff.mpr ⟨hfeas, fun x hx ↦ ?_⟩, fun x hx hle ↦ ?_⟩
  · by_cases h : x = xStar
    · rw [h]
    · exact (hopt_strict x hx h).le
  · by_contra hne; linarith [hopt_strict x hx hne]

/-- Example 5.2 (`\label{5e6}`, `pre9.4.tex:1065-1087`): unique global `[0, ∞)` trajectory of
MAS (4.10) on `laplacianP3_weighted` with `ex52Cost`, `q = (-3, 0, 0)`, `A(t) = 800`, `ϱ = 240`,
`x0 = (50, -7, -50)`, `y0 = z0 = u0 = 0`, and explicit `IsRAPMASEquilibrium` at `(-1, -1, -1)`. -/
theorem example5_2_rap_trajectory :
    let q : Fin 3 → AgentVec 1 := ![vec1 (-3), 0, 0]
    let x0 : Fin 3 → AgentVec 1 := ![vec1 50, vec1 (-7), vec1 (-50)]
    let xStar : Fin 3 → AgentVec 1 := fun _ ↦ vec1 (-1)
    let yStar : Fin 3 → AgentVec 1 := fun _ ↦ vec1 (-10033 / 10000)
    let zStar : Fin 3 → AgentVec 1 := ![vec1 (20 / 3), 0, vec1 (-10 / 3)]
    let uStar : Fin 3 → AgentVec 1 := fun i ↦ -zStar i
    IsRAPMASEquilibrium laplacianP3_weighted (fun _ ↦ ex52Cost) q 800 240
      xStar yStar zStar uStar ∧
    ∃ x y z u : ℝ → Fin 3 → AgentVec 1,
      (x 0 = x0 ∧ y 0 = 0 ∧ z 0 = 0 ∧ u 0 = 0) ∧
      IsRAPMASTrajectory laplacianP3_weighted (fun _ ↦ ex52Cost) q (fun _ ↦ 800) 240 x y z u ∧
      (∀ x' y' z' u' : ℝ → Fin 3 → AgentVec 1,
        (x' 0 = x0 ∧ y' 0 = 0 ∧ z' 0 = 0 ∧ u' 0 = 0) →
        IsRAPMASTrajectory laplacianP3_weighted (fun _ ↦ ex52Cost) q (fun _ ↦ 800) 240
          x' y' z' u' →
        ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ y' t = y t ∧ z' t = z t ∧ u' t = u t) := by
  intro q x0 xStar yStar zStar uStar
  have heq : IsRAPMASEquilibrium laplacianP3_weighted (fun _ ↦ ex52Cost) q 800 240
      xStar yStar zStar uStar := by
    rw [isRAPMASEquilibrium_iff]
    have hgrad : gradient ex52Cost (vec1 (-1)) = vec1 (-(11 / 1000 : ℝ)) := by
      rw [gradient_vec1 hasDerivAt_ex52Cost1D]; congr 1
      simp only [vec1_apply, ex52Deriv1D, le_refl, ↓reduceIte]; norm_num
    have hz_lap := graphLapApply_P3 zStar
    have hu_lap : ∀ i : Fin 3,
        graphLapApply laplacianP3_weighted uStar i = -graphLapApply laplacianP3_weighted zStar i :=
      fun i ↦ by
        rw [show uStar = (fun _ ↦ 0) - zStar from funext fun j ↦ (zero_sub (zStar j)).symm,
          graphLapApply_sub_apply, graphLapApply_const, zero_sub]
    intro i; refine ⟨?_, ?_, ?_, ?_⟩
    · ext k; simp [xStar, yStar, hgrad]; norm_num
    · rw [graphLapApply_const]
      fin_cases i <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
         first | rw [hz_lap.1] | rw [hz_lap.2.1] | rw [hz_lap.2.2])
      all_goals (ext k; simp [q, xStar, zStar]; norm_num)
    · rw [graphLapApply_const, hu_lap i]; abel
    · rw [graphLapApply_const, graphLapApply_const, sub_self]
  exact ⟨heq, existsUnique_rapMASTrajectory laplacianP3_weighted (fun _ ↦ ex52Cost_isMSmooth) q
    continuousOn_const (fun _ _ ↦ by norm_num) 240 x0 0 0 0⟩

/-- Example 5.7 (`\label{5e10}`, `pre9.4.tex:1180-1187`): consensus counterpart for identical
convex cost functions differentiable with vanishing gradient at a stationary point `c`. -/
theorem example5_7_consensus_kkt_and_optimal {g : AgentVec 1 → ℝ} (c : AgentVec 1)
    (hdiff : DifferentiableAt ℝ g c) (hconv : ConvexOn ℝ Set.univ g)
    (hgrad : gradient g c = 0) :
    let xStar : Fin 3 → AgentVec 1 := fun _ ↦ c
    IsConsensusKKT (fun _ ↦ g) xStar ∧ IsConsensusOptimal (fun _ ↦ g) xStar := by
  intro xStar
  have hcons : IsConsensusFeasible xStar := isConsensusFeasible_iff.mpr fun _ _ ↦ rfl
  refine ⟨isConsensusKKT_iff.mpr ⟨hcons, by simp [xStar, hgrad], fun _ ↦ hdiff⟩,
    isConsensusOptimal_iff.mpr ⟨hcons, fun x _ ↦ ?_⟩⟩
  have hmin : ∀ z : AgentVec 1, g c ≤ g z := by
    intro z; by_contra hlt; push Not at hlt
    set ε := (g c - g z) / (2 * (‖z - c‖ + 1))
    have hε : 0 < ε := by have : 0 ≤ ‖z - c‖ := norm_nonneg _; dsimp [ε]; positivity
    have hl := hasGradientAt_iff_isLittleO.mp hdiff.hasGradientAt
    rw [hgrad, Asymptotics.isLittleO_iff] at hl
    have hsmul : Tendsto (fun t : ℝ ↦ t • (z - c)) (𝓝 0) (𝓝 ((0 : ℝ) • (z - c))) :=
      tendsto_id.smul_const (z - c)
    have hline : Tendsto (fun t : ℝ ↦ c + t • (z - c)) (𝓝 0) (𝓝 c) := by
      simpa using tendsto_const_nhds.add hsmul
    have hev : ∀ᶠ w in 𝓝 c, ‖g w - g c - inner ℝ 0 (w - c)‖ ≤ ε * ‖w - c‖ := hl hε
    rcases (((hline.mono_left nhdsWithin_le_nhds).eventually hev).and
      (Ioo_mem_nhdsGT zero_lt_one)).exists with ⟨t, h1, ht0, ht1⟩
    have hcomb : c + t • (z - c) = (1 - t) • c + t • z := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hconv_t := hconv.2 (Set.mem_univ c) (Set.mem_univ z)
      (by linarith : 0 ≤ 1 - t) (by linarith : 0 ≤ t) (by ring)
    rw [← hcomb, smul_eq_mul, smul_eq_mul] at hconv_t
    simp only [inner_zero_left, sub_zero, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht0] at h1
    have hlow := neg_le_of_abs_le h1
    have hdiv : ε * ‖z - c‖ ≤ (g c - g z) / 2 := by
      dsimp [ε]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [norm_nonneg (z - c)]
    nlinarith
  simp only [Fin.sum_univ_three, xStar]; linarith [hmin (x 0), hmin (x 1), hmin (x 2)]

/-- Example 5.7 (`\label{5e10}`, `pre9.4.tex:1180-1187`): `x* = (1/10, 1/10, 1/10)` is a KKT
point and the unique global consensus optimal solution for the concrete 12-piece cost `ex52Cost`
on `P₃`. -/
theorem example5_7_ex52Cost_consensus_kkt_and_optimal :
    let xStar : Fin 3 → AgentVec 1 := fun _ ↦ vec1 (1 / 10)
    IsConsensusKKT (fun _ ↦ ex52Cost) xStar ∧ IsConsensusOptimal (fun _ ↦ ex52Cost) xStar ∧
      ∀ x : Fin 3 → AgentVec 1, IsConsensusFeasible x →
        ∑ i : Fin 3, ex52Cost (x i) ≤ ∑ i : Fin 3, ex52Cost (xStar i) → x = xStar := by
  intro xStar
  have hgrad0 : gradient ex52Cost (vec1 (1 / 10)) = 0 := by
    rw [gradient_vec1 hasDerivAt_ex52Cost1D]; ext k
    simp only [vec1_apply, ex52Deriv1D, PiLp.zero_apply]; norm_num
  obtain ⟨hkkt, hopt⟩ := example5_7_consensus_kkt_and_optimal (vec1 (1 / 10))
    (ex52Cost_isMSmooth.differentiable _) ex52Cost_strictConvex.convexOn hgrad0
  refine ⟨hkkt, hopt, fun x _ hle ↦ ?_⟩
  by_contra hne
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin 3, x i0 ≠ xStar i0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hlt :
      ∑ i : Fin 3,
        (ex52Cost (xStar i) + inner ℝ (gradient ex52Cost (xStar i)) (x i - xStar i)) <
      ∑ i : Fin 3, ex52Cost (x i) :=
    Finset.sum_lt_sum (fun i (_ : i ∈ Finset.univ) ↦ by
      by_cases h : x i = xStar i
      · rw [h, sub_self, inner_zero_right, add_zero]
      · exact (ex52Cost_strictConvex_grad_lt h).le)
      ⟨i0, Finset.mem_univ i0, ex52Cost_strictConvex_grad_lt hi0⟩
  have hsum_inner :
      ∑ i : Fin 3, inner ℝ (gradient ex52Cost (xStar i)) (x i - xStar i) = 0 := by
    simp only [xStar, hgrad0, inner_zero_left, Finset.sum_const_zero]
  simp only [Finset.sum_add_distrib] at hlt; rw [hsum_inner, add_zero] at hlt
  linarith

/-- Example 5.7 (`\label{5e10}`, `pre9.4.tex:1180-1187`): unique global `[0, ∞)` trajectory of
MAS (4.11) on `laplacianP3_weighted` with `ex52Cost`, `A(t) = 10`, `ϱ = 1/10`,
`x0 = (30, 10, -30)`, `w0 = 0`, and explicit `IsConsensusMASEquilibrium` at
`(fun _ ↦ vec1 (1/10), 0)`. -/
theorem example5_7_consensus_trajectory :
    let x0 : Fin 3 → AgentVec 1 := ![vec1 30, vec1 10, vec1 (-30)]
    let xStar : Fin 3 → AgentVec 1 := fun _ ↦ vec1 (1 / 10)
    IsConsensusMASEquilibrium laplacianP3_weighted (fun _ ↦ ex52Cost) 10 (1 / 10) xStar 0 ∧
    IsConsensusOptimal (fun _ : Fin 3 ↦ ex52Cost) xStar ∧
    ∃ x w : ℝ → Fin 3 → AgentVec 1,
      (x 0 = x0 ∧ w 0 = 0) ∧
      IsConsensusMASTrajectory laplacianP3_weighted (fun _ ↦ ex52Cost) (fun _ ↦ 10) (1 / 10) x w ∧
      (∀ x' w' : ℝ → Fin 3 → AgentVec 1,
        (x' 0 = x0 ∧ w' 0 = 0) →
        IsConsensusMASTrajectory laplacianP3_weighted (fun _ ↦ ex52Cost) (fun _ ↦ 10) (1 / 10)
          x' w' →
        ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ w' t = w t) := by
  intro x0 xStar
  have hgrad0 : gradient ex52Cost (vec1 (1 / 10)) = 0 := by
    rw [gradient_vec1 hasDerivAt_ex52Cost1D]; ext k
    simp only [vec1_apply, ex52Deriv1D, PiLp.zero_apply]; norm_num
  have heq :
      IsConsensusMASEquilibrium laplacianP3_weighted (fun _ ↦ ex52Cost) 10 (1 / 10) xStar 0 := by
    rw [isConsensusMASEquilibrium_iff]; intro i; dsimp only [xStar]
    rw [hgrad0, graphLapApply_const]; simp
  have hopt : IsConsensusOptimal (fun _ : Fin 3 ↦ ex52Cost) xStar := by
    rw [isConsensusOptimal_iff]
    refine ⟨isConsensusFeasible_iff.mpr fun _ _ ↦ rfl, fun x _ ↦ Finset.sum_le_sum fun i _ ↦ ?_⟩
    by_cases h : x i = xStar i
    · rw [h]
    · have hlt := ex52Cost_strictConvex_grad_lt (c := xStar i) (z := x i) h
      simp only [xStar, hgrad0, inner_zero_left, add_zero] at hlt; exact hlt.le
  exact ⟨heq, hopt, existsUnique_consensusMASTrajectory_const laplacianP3_weighted
    (by norm_num : (0 : ℝ) < 10) (fun _ _ ↦ rfl) (fun _ ↦ ex52Cost_isMSmooth) x0 0⟩

end Papers.arxiv_2409_03188
