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

public import Papers.arxiv_2409_03188.Examples

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Analytical Examples and Concrete Trajectories from Section 5 (Examples 5.5, 5.6, and 5.9)

Concrete constructions, regularity proofs, KKT conditions, exact global optima, and
initial-value-problem trajectories for the remaining Section 5 examples of `arXiv:2409.03188`
(`pre9.4.tex:1141-1239`):
- Examples 5.5 & 5.9: `piecewiseCost1_isMSmooth`, `piecewiseCost1_isGenSmooth`,
  `piecewiseCost1_isStrongConvexGrad`, `example5_5_rap_optimal`, `example5_5_rap_trajectory`,
  `example5_9_consensus_optimal`, `example5_9_consensus_trajectory`,
  `example5_9_consensus_large_gain_convergence`.
- Example 5.6: `consensusXStar_isConsensusOptimal`, `consensusXStar_unique_optimal`,
  `example5_6_consensus_trajectory_and_convergence`.
-/

public section

open Filter Matrix SimpleGraph
open scoped Topology

namespace Papers.arxiv_2409_03188

/-! ### Examples 5.5 & 5.9: Piecewise Quadratic/Linear Smooth and Generalized Smooth Cost -/

/-- Scalar `C¹` piecewise quadratic/linear cost `f₁` (`pre9.4.tex:1143-1145`). -/
noncomputable def piecewiseCost1D (x : ℝ) : ℝ :=
  if x ≤ -(1 / 10 : ℝ) then 50 * x ^ 2 - 90 * x - 9 / 2
  else if x ≤ (1 / 10 : ℝ) then 500 * x ^ 2
  else 50 * x ^ 2 + 90 * x - 9 / 2

/-- Continuous piecewise-linear derivative of `piecewiseCost1D` (`pre9.4.tex:1143-1145`). -/
noncomputable def piecewiseDeriv1D (x : ℝ) : ℝ :=
  if x ≤ -(1 / 10 : ℝ) then 100 * x - 90
  else if x ≤ (1 / 10 : ℝ) then 1000 * x
  else 100 * x + 90

/-- Agent-1 cost function `f₁ : AgentVec 1 → ℝ` in Examples 5.5 and 5.9. -/
noncomputable def piecewiseCost1 (x : AgentVec 1) : ℝ :=
  piecewiseCost1D (x 0)

private lemma piecewiseCost1_vec1 (s : ℝ) : piecewiseCost1 (vec1 s) = piecewiseCost1D s := by
  unfold piecewiseCost1; simp only [vec1_apply]

private lemma hasDerivAt_ite_le {fL fR fL' fR' : ℝ → ℝ} {a : ℝ}
    (hdL : ∀ t, HasDerivAt fL (fL' t) t) (hdR : ∀ t, HasDerivAt fR (fR' t) t)
    (hglue : fL a = fR a) (hglue' : fL' a = fR' a) :
    ∀ x : ℝ, HasDerivAt (fun s ↦ if s ≤ a then fL s else fR s)
      (if x ≤ a then fL' x else fR' x) x := by
  let g : ℝ → ℝ := fun s ↦ if s ≤ a then fL s else fR s
  have hgL : ∀ s ∈ Set.Iic a, g s = fL s := fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h
  have hgR : ∀ s ∈ Set.Ici a, g s = fR s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hgt
    · simp only [g, le_rfl, ↓reduceIte, hglue]
    · simp only [g, not_le.mpr hgt, ↓reduceIte]
  intro x; rcases lt_trichotomy x a with hx | hxa | hx
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]
    exact (hdL x).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hx) fun s hs ↦ hgL s (le_of_lt hs))
  · rw [hxa, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    have hLw : HasDerivWithinAt g (fL' a) (Set.Iic a) a :=
      (hdL a).hasDerivWithinAt.congr hgL (hgL a le_rfl)
    have hRw : HasDerivWithinAt g (fL' a) (Set.Ici a) a := by
      rw [hglue']; exact (hdR a).hasDerivWithinAt.congr hgR (hgR a le_rfl)
    exact (hLw.union hRw).hasDerivAt (by rw [Set.Iic_union_Ici]; exact Filter.univ_mem)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]
    exact (hdR x).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun s hs ↦ hgR s (le_of_lt hs))

theorem hasDerivAt_piecewiseCost1D (x : ℝ) :
    HasDerivAt piecewiseCost1D (piecewiseDeriv1D x) x := by
  have hd_left : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ 50 * s ^ 2 - 90 * s - 9 / 2) (100 * t - 90) t := fun t ↦ by
    convert hasDerivAt_quad 50 (-90) (-9 / 2) t using 1 <;> [ext s; skip] <;> ring
  have hd_mid : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 500 * s ^ 2) (1000 * t) t := fun t ↦ by
    convert hasDerivAt_quad 500 0 0 t using 1 <;> [ext s; skip] <;> ring
  have hd_right : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ 50 * s ^ 2 + 90 * s - 9 / 2) (100 * t + 90) t := fun t ↦ by
    convert hasDerivAt_quad 50 90 (-9 / 2) t using 1 <;> [ext s; skip] <;> ring
  have hmr := hasDerivAt_ite_le (a := (1 / 10 : ℝ)) hd_mid hd_right (by norm_num) (by norm_num)
  exact hasDerivAt_ite_le (a := -(1 / 10 : ℝ)) hd_left hmr (by norm_num) (by norm_num) x

private lemma hasDerivAt_piecewiseCost1_vec1 (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ piecewiseCost1 (vec1 s)) (piecewiseDeriv1D t) t := by
  have hfn : (fun s : ℝ ↦ piecewiseCost1 (vec1 s)) = piecewiseCost1D :=
    funext piecewiseCost1_vec1
  rw [hfn]
  exact hasDerivAt_piecewiseCost1D t

private lemma piecewiseDeriv1D_abs_sub_bounds (t s : ℝ) :
    |piecewiseDeriv1D t - piecewiseDeriv1D s| ≤ 1000 * |t - s| ∧
      |piecewiseDeriv1D t - piecewiseDeriv1D s| ≤ 100 * |t - s| + 200 := by
  have hmono : Monotone piecewiseDeriv1D := fun a b hab ↦ by
    unfold piecewiseDeriv1D; split_ifs <;> linarith
  have hle : ∀ a b : ℝ, a ≤ b →
      piecewiseDeriv1D b - piecewiseDeriv1D a ≤ 1000 * (b - a) ∧
      piecewiseDeriv1D b - piecewiseDeriv1D a ≤ 100 * (b - a) + 200 := fun a b _ ↦ by
    unfold piecewiseDeriv1D; split_ifs <;> constructor <;> linarith
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono hst)), abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hle s t hst
  · rw [abs_sub_comm, abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr (hmono hts)),
      abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hle t s hts

private lemma continuous_piecewiseDeriv1D : Continuous piecewiseDeriv1D := by
  unfold piecewiseDeriv1D
  refine continuous_ite_le ((continuous_const.mul continuous_id).sub continuous_const)
    (continuous_ite_le (continuous_const.mul continuous_id)
      ((continuous_const.mul continuous_id).add continuous_const) (by norm_num)) ?_
  simp only [show -(1 / 10 : ℝ) ≤ 1 / 10 by norm_num, ↓reduceIte]; norm_num

/-- `f₁` in Example 5.5 is `1000`-smooth (`pre9.4.tex:1146`). -/
theorem piecewiseCost1_isMSmooth : IsMSmooth 1000 piecewiseCost1 := by
  exact isMSmooth_vec1 hasDerivAt_piecewiseCost1_vec1 (by norm_num)
    fun t s ↦ (piecewiseDeriv1D_abs_sub_bounds t s).1

/-- `f₁` in Example 5.5 is `(100, 200)`-generalized smooth (`pre9.4.tex:1146`). -/
theorem piecewiseCost1_isGenSmooth : IsGenSmooth 100 200 piecewiseCost1 := by
  exact isGenSmooth_vec1 hasDerivAt_piecewiseCost1_vec1 continuous_piecewiseDeriv1D
    (by norm_num) (by norm_num) (by norm_num) fun t s ↦ (piecewiseDeriv1D_abs_sub_bounds t s).2

/-- `f₁` in Example 5.5 & 5.9 is `100`-strongly convex (`IsStrongConvexGrad 100 piecewiseCost1`). -/
theorem piecewiseCost1_isStrongConvexGrad : IsStrongConvexGrad 100 piecewiseCost1 := by
  refine isStrongConvexGrad_vec1 hasDerivAt_piecewiseCost1_vec1 (by norm_num) fun t s ↦ ?_
  rw [piecewiseCost1_vec1, piecewiseCost1_vec1]
  dsimp [piecewiseCost1D, piecewiseDeriv1D]
  split_ifs <;> nlinarith [sq_nonneg (s - t), sq_nonneg (t + 1 / 10), sq_nonneg (t - 1 / 10),
    sq_nonneg (s + 1 / 10), sq_nonneg (s - 1 / 10)]

private lemma hasDerivAt_piecewiseScaled1D (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((i.val : ℝ) + 1) * piecewiseCost1 (vec1 s))
      (((i.val : ℝ) + 1) * piecewiseDeriv1D t) t :=
  (hasDerivAt_piecewiseCost1_vec1 t).const_mul ((i.val : ℝ) + 1)

private lemma piecewiseScaledCost_isStrongConvexGrad (i : Fin 3) :
    IsStrongConvexGrad 100 (fun x ↦ ((i.val : ℝ) + 1) * piecewiseCost1 x) := by
  have hi : (1 : ℝ) ≤ (i.val : ℝ) + 1 := by fin_cases i <;> norm_num
  refine isStrongConvexGrad_vec1 (hasDerivAt_piecewiseScaled1D i) (by norm_num) fun t s ↦ ?_
  have h1 := piecewiseCost1_isStrongConvexGrad.ineq (vec1 t) (vec1 s)
  rw [gradient_vec1 hasDerivAt_piecewiseCost1_vec1, inner_vec1, norm_vec1_sub, sq_abs] at h1
  simp only [PiLp.sub_apply, vec1_apply, piecewiseCost1_vec1] at h1 ⊢
  nlinarith [sq_nonneg (s - t)]

private lemma piecewiseScaledCost_isMSmooth (i : Fin 3) :
    IsMSmooth 3000 (fun x ↦ ((i.val : ℝ) + 1) * piecewiseCost1 x) := by
  have hi0 : (0 : ℝ) ≤ (i.val : ℝ) + 1 := by positivity
  have hi3 : (i.val : ℝ) + 1 ≤ 3 := by fin_cases i <;> norm_num
  refine isMSmooth_vec1 (hasDerivAt_piecewiseScaled1D i) (by norm_num) fun t s ↦ ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg hi0]
  nlinarith [abs_nonneg (t - s), (piecewiseDeriv1D_abs_sub_bounds t s).1]

private lemma piecewiseScaledCost_isGenSmooth (i : Fin 3) :
    IsGenSmooth 300 600 (fun x ↦ ((i.val : ℝ) + 1) * piecewiseCost1 x) := by
  have hi0 : (0 : ℝ) ≤ (i.val : ℝ) + 1 := by positivity
  have hi3 : (i.val : ℝ) + 1 ≤ 3 := by fin_cases i <;> norm_num
  refine isGenSmooth_vec1 (hasDerivAt_piecewiseScaled1D i)
    (continuous_const.mul continuous_piecewiseDeriv1D)
    (by norm_num) (by norm_num) (by norm_num) fun t s ↦ ?_
  simp only [Pi.mul_apply]
  rw [← mul_sub, abs_mul, abs_of_nonneg hi0]
  nlinarith [abs_nonneg (t - s), (piecewiseDeriv1D_abs_sub_bounds t s).2]

/-- Example 5.5 (`\label{5e9}`, `pre9.4.tex:1141-1165`): for `f₁, f₂ = 2f₁, f₃ = 3f₁` on `P₃`
with total resource `q₀ = 3`, `x* = (243/110, 36/55, 3/22) ≈ (2.2091, 0.6545, 0.1364)` satisfies
RAP KKT stationarity and global RAP optimality (`∇f_i(x_i*) = 3420/11`). -/
theorem example5_5_rap_optimal :
    let f : Fin 3 → AgentVec 1 → ℝ := fun i x ↦ ((i.val : ℝ) + 1) * piecewiseCost1 x
    let q : Fin 3 → AgentVec 1 := ![vec1 3, 0, 0]
    let xStar : Fin 3 → AgentVec 1 := ![vec1 (243 / 110), vec1 (36 / 55), vec1 (3 / 22)]
    (IsRAPFeasible q xStar ∧ ∀ i j : Fin 3, gradient (f i) (xStar i) = gradient (f j) (xStar j)) ∧
    (IsRAPFeasible q xStar ∧
      ∀ x : Fin 3 → AgentVec 1, IsRAPFeasible q x →
        ∑ i : Fin 3, f i (xStar i) ≤ ∑ i : Fin 3, f i (x i)) := by
  intro f q xStar
  have hfeas : IsRAPFeasible q xStar := by
    rw [isRAPFeasible_iff]; ext k; simp [Fin.sum_univ_three, q, xStar]; norm_num
  have hkkt : ∀ i j : Fin 3, gradient (f i) (xStar i) = gradient (f j) (xStar j) := by
    have hval : ∀ m : Fin 3, gradient (f m) (xStar m) = vec1 (3420 / 11) := fun m ↦ by
      rw [gradient_vec1 (hasDerivAt_piecewiseScaled1D m)]
      fin_cases m <;>
        (dsimp [xStar]; rw [vec1_apply, piecewiseDeriv1D,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num))]
         congr 1; norm_num)
    intro i j; rw [hval i, hval j]
  exact ⟨⟨hfeas, hkkt⟩,
    isRAPOptimal_of_kkt_strongConvex piecewiseScaledCost_isStrongConvexGrad hfeas hkkt⟩

/-- Example 5.5 (`\label{5e9}`, `pre9.4.tex:1141-1165`): unique global `[0, ∞)` trajectory of
MAS (4.10) on `laplacianP3_weighted` with `f_i = (i + 1) f₁`, `q = (3, 0, 0)`, `A(t) = 1000`,
`ϱ = 1`, `x0 = (50, -7, -50)`, `y0 = z0 = u0 = 0`, explicit `IsRAPMASEquilibrium` at
`(243/110, 36/55, 3/22)`, and generalized-smooth Lyapunov dissipation. -/
theorem example5_5_rap_trajectory :
    let f : Fin 3 → AgentVec 1 → ℝ := fun i x ↦ ((i.val : ℝ) + 1) * piecewiseCost1 x
    let q : Fin 3 → AgentVec 1 := ![vec1 3, 0, 0]
    let x0 : Fin 3 → AgentVec 1 := ![vec1 50, vec1 (-7), vec1 (-50)]
    let xStar : Fin 3 → AgentVec 1 := ![vec1 (243 / 110), vec1 (36 / 55), vec1 (3 / 22)]
    let yStar : Fin 3 → AgentVec 1 := fun i ↦ xStar i + vec1 (171 / 550)
    let zStar : Fin 3 → AgentVec 1 := ![vec1 (8400 / 11), 0, vec1 (-4200 / 11)]
    let uStar : Fin 3 → AgentVec 1 := fun i ↦ xStar i - zStar i
    IsRAPMASEquilibrium laplacianP3_weighted f q 1000 1 xStar yStar zStar uStar ∧
    ∃ x y z u : ℝ → Fin 3 → AgentVec 1,
      (x 0 = x0 ∧ y 0 = 0 ∧ z 0 = 0 ∧ u 0 = 0) ∧
      IsRAPMASTrajectory laplacianP3_weighted f q (fun _ ↦ 1000) 1 x y z u ∧
      (∀ x' y' z' u' : ℝ → Fin 3 → AgentVec 1,
        (x' 0 = x0 ∧ y' 0 = 0 ∧ z' 0 = 0 ∧ u' 0 = 0) →
        IsRAPMASTrajectory laplacianP3_weighted f q (fun _ ↦ 1000) 1 x' y' z' u' →
        ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ y' t = y t ∧ z' t = z t ∧ u' t = u t) ∧
      ∃ V' : ℝ → ℝ, ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun s ↦ rapLyapunovEnergy 200 14 2
          (x s - xStar) (y s - yStar) (z s - zStar) (u s - uStar)) (V' t) t ∧
        V' t ≤ -(1000 / (200 + 14 + 3 * 2)) *
            rapLyapunovEnergy 200 14 2
              (x t - xStar) (y t - yStar) (z t - zStar) (u t - uStar) +
          (2 * 1 * rapGenLambda2 200 2 300 9 / min 200 14) *
            rapLyapunovEnergy 200 14 2
              (x t - xStar) (y t - yStar) (z t - zStar) (u t - uStar) +
          1 * ((200 + 2 * 2) / 2) * ∑ i, ‖consensusDisagree (z t - zStar) i‖ ^ 2 +
          (Fintype.card (Fin 3) : ℝ) * ((200 + 3 * 2) / 2) *
            (1 * (600 ^ 2 * (300 ^ 2 + 1))) := by
  intro f q x0 xStar yStar zStar uStar
  have heq : IsRAPMASEquilibrium laplacianP3_weighted f q 1000 1 xStar yStar zStar uStar := by
    rw [isRAPMASEquilibrium_iff]
    have hgrad : ∀ m : Fin 3, gradient (f m) (xStar m) = vec1 (3420 / 11) := fun m ↦ by
      rw [gradient_vec1 (hasDerivAt_piecewiseScaled1D m)]
      fin_cases m <;>
        (dsimp [xStar]; rw [vec1_apply, piecewiseDeriv1D,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num))]
         congr 1; norm_num)
    have hy_lap : ∀ i : Fin 3,
        graphLapApply laplacianP3_weighted yStar i = graphLapApply laplacianP3_weighted xStar i :=
      fun i ↦ graphLapApply_add_const laplacianP3_weighted xStar (vec1 (171 / 550)) i
    have hx_lap := graphLapApply_P3 xStar
    have hz_lap := graphLapApply_P3 zStar
    have hu_eq : uStar = xStar - zStar := rfl
    intro i; refine ⟨?_, ?_, ?_, ?_⟩
    · ext k; simp [yStar, hgrad i]; norm_num
    · rw [hy_lap i]
      fin_cases i <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
         first | rw [hx_lap.1, hz_lap.1] | rw [hx_lap.2.1, hz_lap.2.1] |
           rw [hx_lap.2.2, hz_lap.2.2])
      all_goals (ext k; simp [xStar, q, zStar]; norm_num)
    · rw [hy_lap i, hu_eq, graphLapApply_sub_apply]; abel
    · rw [hy_lap i, sub_self]
  refine ⟨heq, rap_genSmooth_ivp_lyapunovEnergy_hasDerivAt_le (W := laplacianP3_weighted)
    (f := f) (q := q) (A := fun _ ↦ 1000) (A0 := 1000) (varrho := 1) (M := 300) (Mtilde := 600)
    (lam2 := 1) (lamN2 := 9) (rho := 200) (beta := 14) (gamma := 2) (by norm_num)
    (fun _ _ ↦ rfl) (by norm_num)
    (fun i ↦ (piecewiseScaledCost_isMSmooth i).hasLocallyLipschitzGrad)
    piecewiseScaledCost_isGenSmooth (laplacianP3_weighted_low 1) (laplacianP3_weighted_high 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) x0 0 0 0 heq⟩

/-- Example 5.9 (`\label{5e13}`, `pre9.4.tex:1226-1239`): for `f₁, f₂ = 2f₁, f₃ = 3f₁` on `P₃`,
`x* = (0, 0, 0)` satisfies consensus KKT stationarity and global consensus optimality. -/
theorem example5_9_consensus_optimal :
    let f : Fin 3 → AgentVec 1 → ℝ := fun i x ↦ ((i.val : ℝ) + 1) * piecewiseCost1 x
    let xStar : Fin 3 → AgentVec 1 := fun _ ↦ 0
    (IsConsensusFeasible xStar ∧ ∑ i : Fin 3, gradient (f i) (xStar i) = 0) ∧
    (IsConsensusFeasible xStar ∧
      ∀ x : Fin 3 → AgentVec 1, IsConsensusFeasible x →
        ∑ i : Fin 3, f i (xStar i) ≤ ∑ i : Fin 3, f i (x i)) := by
  intro f xStar
  have hcons : IsConsensusFeasible xStar := by rw [isConsensusFeasible_iff]; intro _ _; rfl
  have hkkt : ∑ i : Fin 3, gradient (f i) (xStar i) = 0 := by
    have hgrad_i : ∀ i : Fin 3, gradient (f i) (xStar i) = 0 := fun i ↦ by
      dsimp [xStar]; rw [← vec1_zero, gradient_vec1 (hasDerivAt_piecewiseScaled1D i)]
      ext k; simp only [vec1_apply, piecewiseDeriv1D]; norm_num
    simp [hgrad_i]
  exact ⟨⟨hcons, hkkt⟩,
    isConsensusOptimal_of_kkt_strongConvex piecewiseScaledCost_isStrongConvexGrad hcons hkkt⟩

/-- Example 5.9 (`\label{5e13}`, `pre9.4.tex:1226-1239`): for any gain `A0 > 1/20` (in
particular the paper gain `A0 = 10` as well as large gains), MAS (4.11) on `laplacianP3_weighted`
with `f_i = (i + 1) f₁`, `A(t) = A0`, `ϱ = 1/10`, `x0 = (50, 3, -50)`, `w0 = 0` has unique global
`[0, ∞)` trajectory converging exponentially to `(0, 0, 0)` and consensus. -/
theorem example5_9_consensus_large_gain_convergence {A0 : ℝ} (hA0 : (1 / 20 : ℝ) < A0) :
    let f : Fin 3 → AgentVec 1 → ℝ := fun i x ↦ ((i.val : ℝ) + 1) * piecewiseCost1 x
    let x0 : Fin 3 → AgentVec 1 := ![vec1 50, vec1 3, vec1 (-50)]
    let k := 2 * min ((1 / 10 : ℝ) * (100000 * 100 - 1 * (3000 ^ 2 + 3000 ^ 2 / 1) / 2))
      (1 * (A0 - (1 / 10 : ℝ) / 2) * 1) / (100000 + 3 * 1)
    IsConsensusMASEquilibrium laplacianP3_weighted f A0 (1 / 10) 0 0 ∧
    ∃ x w : ℝ → Fin 3 → AgentVec 1,
      (x 0 = x0 ∧ w 0 = 0) ∧
      IsConsensusMASTrajectory laplacianP3_weighted f (fun _ ↦ A0) (1 / 10) x w ∧
      (∀ x' w' : ℝ → Fin 3 → AgentVec 1,
        (x' 0 = x0 ∧ w' 0 = 0) →
        IsConsensusMASTrajectory laplacianP3_weighted f (fun _ ↦ A0) (1 / 10) x' w' →
        ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ w' t = w t) ∧
      (∀ t : ℝ, 0 ≤ t → ‖x t - 0‖ ≤ Real.sqrt ((2 / 100000) * Real.exp (-k * t) *
        consensusLyapunovEnergy 100000 1 (x0 - 0) (0 - 0))) ∧
      Tendsto x atTop (𝓝 0) ∧
      Tendsto (fun t ↦ ‖consensusDisagree (x t)‖) atTop (𝓝 0) := by
  intro f x0 k
  have heq : IsConsensusMASEquilibrium laplacianP3_weighted f A0 (1 / 10) 0 0 := by
    rw [isConsensusMASEquilibrium_iff]
    have hgrad0 : ∀ i : Fin 3, gradient (f i) 0 = 0 := fun i ↦ by
      rw [← vec1_zero, gradient_vec1 (hasDerivAt_piecewiseScaled1D i)]
      ext m; simp only [vec1_apply, piecewiseDeriv1D]; norm_num
    intro i; simp only [Pi.zero_apply]
    rw [hgrad0 i, show (0 : Fin 3 → AgentVec 1) = fun _ ↦ 0 from rfl,
      graphLapApply_const]; simp
  exact ⟨heq, consensus_stronglyConvex_ivp_exponential_convergence laplacianP3_weighted_connected
    (A := fun _ ↦ A0) (by linarith) (fun _ _ ↦ rfl) (by norm_num) piecewiseScaledCost_isMSmooth
    piecewiseScaledCost_isStrongConvexGrad (by norm_num : (0 : ℝ) < 1)
    (laplacianP3_weighted_low 1) (by norm_num : (0 : ℝ) < 100000) (by norm_num : (0 : ℝ) < 1)
    (by norm_num) (by linarith) (by linarith) x0 0 heq⟩

/-- Example 5.9 (`\label{5e13}`, `pre9.4.tex:1226-1239`): unique global `[0, ∞)` trajectory of
MAS (4.11) on `laplacianP3_weighted` with `f_i = (i + 1) f₁`, `A(t) = 10`, `ϱ = 1/10`,
`x0 = (50, 3, -50)`, `w0 = 0`, equilibrium `(0, 0)`, and global exponential convergence. -/
theorem example5_9_consensus_trajectory :
    let f : Fin 3 → AgentVec 1 → ℝ := fun i x ↦ ((i.val : ℝ) + 1) * piecewiseCost1 x
    let x0 : Fin 3 → AgentVec 1 := ![vec1 50, vec1 3, vec1 (-50)]
    IsConsensusMASEquilibrium laplacianP3_weighted f 10 (1 / 10) 0 0 ∧
    ∃ x w : ℝ → Fin 3 → AgentVec 1,
      (x 0 = x0 ∧ w 0 = 0) ∧
      IsConsensusMASTrajectory laplacianP3_weighted f (fun _ ↦ 10) (1 / 10) x w ∧
      (∀ x' w' : ℝ → Fin 3 → AgentVec 1,
        (x' 0 = x0 ∧ w' 0 = 0) →
        IsConsensusMASTrajectory laplacianP3_weighted f (fun _ ↦ 10) (1 / 10) x' w' →
        ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ w' t = w t) ∧
      Tendsto x atTop (𝓝 0) ∧
      Tendsto (fun t ↦ ‖consensusDisagree (x t)‖) atTop (𝓝 0) := by
  obtain ⟨heq, x, w, hinit, htraj, huniq, _, hx_tend, hdis_tend⟩ :=
    example5_9_consensus_large_gain_convergence (A0 := 10) (by norm_num)
  exact ⟨heq, x, w, hinit, htraj, huniq, hx_tend, hdis_tend⟩

/-! ### Example 5.6: Consensus Quadratic Optimization on `P₃` -/

/-- Consensus quadratic cost functions (`pre9.4.tex:1170`). -/
noncomputable def consensusQuadCost (i : Fin 3) (x : AgentVec 1) : ℝ :=
  match i with
  | 0 => (1 / 2) * (x 0) ^ 2 - (x 0)
  | 1 => (1 / 2) * (x 0) ^ 2 - 9 * (x 0)
  | 2 => (1 / 2) * (x 0) ^ 2

/-- Unique global consensus optimal solution `x* = (10/3, 10/3, 10/3)` (`pre9.4.tex:1176`). -/
noncomputable def consensusXStar : Fin 3 → AgentVec 1 :=
  fun _ ↦ vec1 (10 / 3)

private lemma consensusXStar_apply (i : Fin 3) : consensusXStar i = vec1 (10 / 3) := by
  unfold consensusXStar; rfl

private lemma hasDerivAt_consensusQuad1D (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ consensusQuadCost i (vec1 s))
      (match i with | 0 => t - 1 | 1 => t - 9 | 2 => t) t := by
  fin_cases i <;> simp only [consensusQuadCost, vec1_apply]
  · convert hasDerivAt_quad (1 / 2) (-1) 0 t using 1 <;> [ext s; skip] <;> ring
  · convert hasDerivAt_quad (1 / 2) (-9) 0 t using 1 <;> [ext s; skip] <;> ring
  · simpa using hasDerivAt_quad (1 / 2) 0 0 t

theorem consensusQuadCost_isMSmooth (i : Fin 3) : IsMSmooth 1 (consensusQuadCost i) := by
  refine isMSmooth_vec1 (hasDerivAt_consensusQuad1D i) (by norm_num) fun t s ↦ ?_
  fin_cases i <;> dsimp
  · rw [show t - 1 - (s - 1) = t - s by ring, one_mul]
  · rw [show t - 9 - (s - 9) = t - s by ring, one_mul]
  · rw [one_mul]

theorem consensusQuadCost_isStrongConvexGrad (i : Fin 3) :
    IsStrongConvexGrad 1 (consensusQuadCost i) := by
  refine isStrongConvexGrad_vec1 (hasDerivAt_consensusQuad1D i) (by norm_num) fun t s ↦ ?_
  fin_cases i <;> dsimp [consensusQuadCost] <;> simp only [vec1_apply] <;>
    nlinarith [sq_nonneg (s - t)]

theorem consensusXStar_isConsensusFeasible : IsConsensusFeasible consensusXStar := by
  rw [isConsensusFeasible_iff]; intro _ _; rfl

theorem consensusXStar_sum_gradients :
    ∑ i : Fin 3, gradient (consensusQuadCost i) (consensusXStar i) = 0 := by
  ext k
  have hg : ∀ i : Fin 3, gradient (consensusQuadCost i) (consensusXStar i) =
      vec1 (match i with | 0 => (10 / 3 : ℝ) - 1 | 1 => 10 / 3 - 9 | 2 => 10 / 3) := fun i ↦ by
    rw [gradient_vec1 (hasDerivAt_consensusQuad1D i) (consensusXStar i),
      consensusXStar_apply i, vec1_apply]
  simp only [Fin.sum_univ_three, WithLp.ofLp_add, Pi.add_apply, hg, vec1_apply,
    WithLp.ofLp_zero, Pi.zero_apply]; norm_num

theorem consensusXStar_isConsensusOptimal :
    IsConsensusFeasible consensusXStar ∧
      ∀ x : Fin 3 → AgentVec 1, IsConsensusFeasible x →
        ∑ i : Fin 3, consensusQuadCost i (consensusXStar i) ≤
          ∑ i : Fin 3, consensusQuadCost i (x i) :=
  isConsensusOptimal_of_kkt_strongConvex consensusQuadCost_isStrongConvexGrad
    consensusXStar_isConsensusFeasible consensusXStar_sum_gradients

theorem consensusXStar_unique_optimal {x : Fin 3 → AgentVec 1} (hx : IsConsensusFeasible x)
    (hmin : ∑ i : Fin 3, consensusQuadCost i (x i) ≤
      ∑ i : Fin 3, consensusQuadCost i (consensusXStar i)) :
    x = consensusXStar := by
  have hsum_inner :
      ∑ i : Fin 3, inner ℝ (gradient (consensusQuadCost i) (consensusXStar i))
        (x i - consensusXStar i) = 0 := by
    have hdiff : ∀ i : Fin 3, x i - consensusXStar i = x 0 - consensusXStar 0 := fun i ↦ by
      rw [isConsensusFeasible_iff] at hx; rw [hx i 0]; rfl
    simp_rw [hdiff, ← sum_inner, consensusXStar_sum_gradients, inner_zero_left]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    (consensusQuadCost_isStrongConvexGrad i).ineq (consensusXStar i) (x i)
  simp only [Finset.sum_add_distrib, hsum_inner, add_zero] at hsum
  have hnorm_sum : ∑ i : Fin 3, (1 / 2 : ℝ) * ‖x i - consensusXStar i‖ ^ 2 ≤ 0 := by linarith
  ext i k; fin_cases k
  have hterm : (1 / 2 : ℝ) * ‖x i - consensusXStar i‖ ^ 2 ≤ 0 :=
    le_trans (Finset.single_le_sum (f := fun j : Fin 3 ↦ (1 / 2 : ℝ) * ‖x j - consensusXStar j‖ ^ 2)
      (fun j _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)) (Finset.mem_univ i)) hnorm_sum
  have hzero : ‖x i - consensusXStar i‖ = 0 := by nlinarith [norm_nonneg (x i - consensusXStar i)]
  rw [norm_eq_zero, sub_eq_zero] at hzero
  exact congrFun (congrArg WithLp.ofLp hzero) 0

private lemma example5_6_heq :
    let wStar : Fin 3 → AgentVec 1 := ![vec1 (-7 / 300), 0, vec1 (-10 / 300)]
    IsConsensusMASEquilibrium laplacianP3_weighted consensusQuadCost 20 (1 / 5)
      consensusXStar wStar := by
  intro wStar; rw [isConsensusMASEquilibrium_iff]
  have hgrad : ∀ i : Fin 3, gradient (consensusQuadCost i) (consensusXStar i) =
      vec1 (match i with | 0 => 7 / 3 | 1 => -(17 / 3) | 2 => 10 / 3) := fun i ↦ by
    rw [gradient_vec1 (hasDerivAt_consensusQuad1D i)]
    fin_cases i
    · rw [consensusXStar_apply, vec1_apply]; congr 1; norm_num
    · rw [consensusXStar_apply, vec1_apply]; congr 1; norm_num
    · rw [consensusXStar_apply, vec1_apply]
  have hLx : ∀ i : Fin 3, graphLapApply laplacianP3_weighted consensusXStar i = 0 := fun i ↦
    graphLapApply_const laplacianP3_weighted (vec1 (10 / 3)) i
  have hLw := graphLapApply_P3 wStar
  intro i; refine ⟨?_, hLx i⟩
  rw [hLx i]
  fin_cases i <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
     first | rw [hLw.1] | rw [hLw.2.1] | rw [hLw.2.2])
  all_goals (ext k; simp [hgrad, wStar]; norm_num)

private lemma example5_6_V0_bound :
    let x0 : Fin 3 → AgentVec 1 := ![vec1 20, vec1 5, vec1 (-15)]
    let wStar : Fin 3 → AgentVec 1 := ![vec1 (-7 / 300), 0, vec1 (-10 / 300)]
    consensusLyapunovEnergy (1 / 2) (1 / 2) (x0 - consensusXStar) (0 - wStar) ≤ 618 := by
  intro x0 wStar
  have hVb := (consensusLyapunovEnergy_bounds (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (x0 - consensusXStar) (0 - wStar)).2
  have hSx : ∑ i : Fin 3, ‖(x0 - consensusXStar) i‖ ^ 2 = 1850 / 3 := by
    simp only [Fin.sum_univ_three, Pi.sub_apply, x0, consensusXStar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, norm_vec1_sub, vec1_apply]
    norm_num
  have hSw : ∑ i : Fin 3, ‖consensusDisagree (0 - wStar) i‖ ^ 2 ≤ 1 := by
    have hw0 : (0 - wStar) 0 = -vec1 (-7 / 300 : ℝ) := by simp [wStar]
    have hw1 : (0 - wStar) 1 = 0 := by simp [wStar]
    have hw2 : (0 - wStar) 2 = -vec1 (-10 / 300 : ℝ) := by simp [wStar]
    have h0 : ‖(0 - wStar) 0‖ ^ 2 = (7 / 300 : ℝ) ^ 2 := by
      rw [hw0, norm_neg, ← sub_zero (vec1 (-7 / 300 : ℝ)), norm_vec1_sub, vec1_apply,
        WithLp.ofLp_zero, Pi.zero_apply]
      norm_num
    have h1 : ‖(0 - wStar) 1‖ ^ 2 = 0 := by rw [hw1]; simp
    have h2 : ‖(0 - wStar) 2‖ ^ 2 = (10 / 300 : ℝ) ^ 2 := by
      rw [hw2, norm_neg, ← sub_zero (vec1 (-10 / 300 : ℝ)), norm_vec1_sub, vec1_apply,
        WithLp.ofLp_zero, Pi.zero_apply]
      norm_num
    have hd := sum_norm_sq_consensusDisagree_le (0 - wStar)
    have hsum : ∑ i : Fin 3, ‖(0 - wStar) i‖ ^ 2 =
        (7 / 300 : ℝ) ^ 2 + 0 + (10 / 300 : ℝ) ^ 2 := by
      simp only [Fin.sum_univ_three, h0, h1, h2]
    linarith
  have hcoeff : ((1 / 2 : ℝ) + 3 * (1 / 2)) / 2 = 1 := by norm_num
  rw [hcoeff, one_mul, hSx] at hVb
  linarith

private lemma example5_6_predefinedTime :
    let x0 : Fin 3 → AgentVec 1 := ![vec1 20, vec1 5, vec1 (-15)]
    ∃ x w : ℝ → Fin 3 → AgentVec 1,
      (x 0 = x0 ∧ w 0 = 0) ∧
      IsConsensusMASTrajectory laplacianP3_weighted consensusQuadCost (fun _ ↦ 20) (1 / 5) x w ∧
      AchievesPredefinedTimeOpt x consensusXStar 1 2 := by
  intro x0
  let wStar : Fin 3 → AgentVec 1 := ![vec1 (-7 / 300), 0, vec1 (-10 / 300)]
  have hgrad_sub : ∀ z : Fin 3 → AgentVec 1,
      ∑ i : Fin 3, (z i - consensusXStar i) = 0 →
      ∑ i : Fin 3, gradient (consensusQuadCost i) (z i) = 0 := fun z hz ↦ by
    have hz0 := congrFun (congrArg WithLp.ofLp hz) 0
    simp only [Fin.sum_univ_three, WithLp.ofLp_add, Pi.add_apply, PiLp.sub_apply,
      consensusXStar_apply, vec1_apply, WithLp.ofLp_zero, Pi.zero_apply] at hz0
    have hg : ∀ i : Fin 3, gradient (consensusQuadCost i) (z i) =
        vec1 (match i with | 0 => z 0 0 - 1 | 1 => z 1 0 - 9 | 2 => z 2 0) := fun i ↦ by
      rw [gradient_vec1 (hasDerivAt_consensusQuad1D i) (z i)]; fin_cases i <;> rfl
    ext k; fin_cases k
    simp only [Fin.sum_univ_three, WithLp.ofLp_add, Pi.add_apply, hg, vec1_apply,
      WithLp.ofLp_zero, Pi.zero_apply]
    linarith
  have hinit_mean : ∑ i : Fin 3, (x0 i - consensusXStar i) = 0 := by
    ext k; fin_cases k; simp [Fin.sum_univ_three, x0, consensusXStar]; norm_num
  have hk_eq : (20 : ℝ) / (1 / 2 + 3 * (1 / 2)) -
      2 * (1 / 5) * consensusUpsilon1 (1 / 2) (1 / 2) 1 1 / min (1 / 2) (1 / 2) = 9 := by
    rw [consensusUpsilon1_apply]; norm_num
  have htp_eps : Real.exp (-((20 : ℝ) / (1 / 2 + 3 * (1 / 2)) -
        2 * (1 / 5) * consensusUpsilon1 (1 / 2) (1 / 2) 1 1 / min (1 / 2) (1 / 2)) * 1) *
      consensusLyapunovEnergy (1 / 2) (1 / 2) (x0 - consensusXStar) (0 - wStar) ≤
      (1 / 2 / 2 : ℝ) * 2 ^ 2 := by
    rw [hk_eq]
    have hexp_ge : (18749 / 20 : ℝ) ≤ Real.exp 9 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9) 6
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
      linarith
    have hexp_le : Real.exp (-9 * 1) ≤ 20 / 18749 := by
      rw [show (-9 * 1 : ℝ) = -9 by ring, Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hV0 : consensusLyapunovEnergy (1 / 2) (1 / 2) (x0 - consensusXStar) (0 - wStar) ≤ 618 :=
      example5_6_V0_bound
    have hmul := mul_le_mul hexp_le hV0
      (consensusLyapunovEnergy_nonneg (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (x0 - consensusXStar) (0 - wStar))
      (by norm_num)
    linarith
  obtain ⟨x', w', hinit', htraj', _, _, _, hopt'⟩ :=
    consensus_ivp_predefinedTime laplacianP3_weighted_connected (A := fun _ ↦ 20)
      (A0 := 20) (varrho := 1 / 5) (M := 1) (lam2 := 1) (rho := 1 / 2) (beta := 1 / 2)
      (tp := 1) (eps := 2) (xStar := consensusXStar) (wStar := wStar)
      (by norm_num) (fun _ _ ↦ rfl) (by norm_num) consensusQuadCost_isMSmooth (by norm_num)
      (laplacianP3_weighted_low 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hgrad_sub x0 0 hinit_mean example5_6_heq (by rw [hk_eq]; norm_num) (by norm_num)
      (by norm_num) htp_eps
  exact ⟨x', w', hinit', htraj', hopt'⟩

/-- Example 5.6 (`\label{5e3}`, `pre9.4.tex:1169-1177`): unique global `[0, ∞)` trajectory of
MAS (4.11) on `laplacianP3_weighted` with `consensusQuadCost`, `A(t) = 20`, `ϱ = 1/5`,
`x0 = (20, 5, -15)`, `w0 = 0`, explicit `IsConsensusMASEquilibrium` at `(consensusXStar, wStar)`,
unconditional global exponential convergence `Tendsto x atTop (𝓝 consensusXStar)` and
`Tendsto (fun t ↦ ‖consensusDisagree (x t)‖) atTop (𝓝 0)`, and predefined-time convergence
`AchievesPredefinedTimeOpt x consensusXStar 1 2`. -/
theorem example5_6_consensus_trajectory_and_convergence :
    let x0 : Fin 3 → AgentVec 1 := ![vec1 20, vec1 5, vec1 (-15)]
    let wStar : Fin 3 → AgentVec 1 := ![vec1 (-7 / 300), 0, vec1 (-10 / 300)]
    IsConsensusMASEquilibrium laplacianP3_weighted consensusQuadCost 20 (1 / 5)
      consensusXStar wStar ∧
    ∃ x w : ℝ → Fin 3 → AgentVec 1,
      (x 0 = x0 ∧ w 0 = 0) ∧
      IsConsensusMASTrajectory laplacianP3_weighted consensusQuadCost (fun _ ↦ 20) (1 / 5) x w ∧
      (∀ x' w' : ℝ → Fin 3 → AgentVec 1,
        (x' 0 = x0 ∧ w' 0 = 0) →
        IsConsensusMASTrajectory laplacianP3_weighted consensusQuadCost (fun _ ↦ 20) (1 / 5)
          x' w' →
        ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ w' t = w t) ∧
      Tendsto x atTop (𝓝 consensusXStar) ∧
      Tendsto (fun t ↦ ‖consensusDisagree (x t)‖) atTop (𝓝 0) ∧
      AchievesPredefinedTimeOpt x consensusXStar 1 2 := by
  intro x0 wStar
  obtain ⟨x, w, hinit, htraj, huniq, _, hx_tend, hdis_tend⟩ :=
    consensus_stronglyConvex_ivp_exponential_convergence laplacianP3_weighted_connected
      (A := fun _ ↦ 20) (by norm_num : (0 : ℝ) < 20) (fun _ _ ↦ rfl) (by norm_num : (0 : ℝ) < 1 / 5)
      consensusQuadCost_isMSmooth consensusQuadCost_isStrongConvexGrad (by norm_num : (0 : ℝ) < 1)
      (laplacianP3_weighted_low 1) (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
      (by norm_num) (by norm_num) (by norm_num) x0 0 example5_6_heq
  obtain ⟨x', w', hinit', htraj', hopt'⟩ := example5_6_predefinedTime
  have hopt : AchievesPredefinedTimeOpt x consensusXStar 1 2 := by
    rw [achievesPredefinedTimeOpt_iff] at hopt' ⊢
    refine ⟨hopt'.1, hopt'.2.1, fun t ht ↦ ?_, ?_⟩
    · rw [← (huniq x' w' hinit' htraj' t (by linarith)).1]; exact hopt'.2.2.1 t ht
    · refine hopt'.2.2.2.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [(huniq x' w' hinit' htraj' t ht).1]
  exact ⟨example5_6_heq, x, w, hinit, htraj, huniq, hx_tend, hdis_tend, hopt⟩

end Papers.arxiv_2409_03188
