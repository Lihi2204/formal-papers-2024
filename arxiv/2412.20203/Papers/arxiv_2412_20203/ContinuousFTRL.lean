module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Legacci, Panayotis Mertikopoulos,
   Christos H. Papadimitriou, Georgios Piliouras, Bary S. R. Pradelski, "No-regret learning in
   harmonic games: Extrapolation in the face of conflicting interests", arXiv:2412.20203 (v1),
   https://arxiv.org/abs/2412.20203. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20203.Defs
public import Papers.arxiv_2412_20203.MirrorMaps
public import Papers.arxiv_2412_20203.HarmonicGames
public import PaperLib.Optimization.GameTheory.CoarseCorrelatedEquilibrium
public import PaperLib.Optimization.GameTheory.ReplicatorDynamics
public import PaperLib.Analysis.Convex.SemiconvexSmooth
public import PaperLib.Analysis.SpecialFunctions.Softmax
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Continuous-Time FTRL, Constant of Motion, and Payoff-Difference Space (`arXiv:2412.20203v1`)
Formalizes continuous-time FTRL regret (`thm:reg-cont`), entropic/replicator ODEs, the Fenchel
constant of motion (`eq:constant-fenchel`), related vector fields (`orbit_comp_of_related`,
`lem:related-vector-fields`), and payoff-difference reduction to `Z`. -/

public section
noncomputable section
open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace NNReal RealInnerProductSpace
namespace Papers.arxiv_2412_20203

section ContinuousRegret
variable {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]

/-- Continuous-time external regret of player `i` along `x` over `[0, T]` (`eq:reg-cont`). -/
@[expose] def playerRegretCont [DecidableEq ι] (u : ι → (∀ j, A j) → ℝ)
    (x : ℝ → StrategyAmbient A) (i : ι) (T : ℝ) : ℝ :=
  sSup (Set.range fun p : simplexSet (A i) ↦ ∫ t in (0 : ℝ)..T,
    (mixedPayoffVec u i (WithLp.toLp 2 (Function.update (x t).ofLp i p.1)) -
      mixedPayoffVec u i (x t)))
theorem playerRegretCont_eq_sSup_inner [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (x : ℝ → StrategyAmbient A) (i : ι) (T : ℝ) :
    playerRegretCont u x i T = sSup (Set.range fun p : simplexSet (A i) ↦
      ∫ t in (0 : ℝ)..T, ⟪playerPayoffField u i (x t), p.1 - x t i⟫_ℝ) := by
  simp_rw [playerRegretCont, mixedPayoffVec_update_eq_inner, mixedPayoffVec_eq_inner_payoffField,
    ← inner_sub_right]
/-- Player `i` has continuous-time no-regret along `x` if `playerRegretCont u x i T / T → 0`. -/
@[expose] def HasNoRegretCont [DecidableEq ι] (u : ι → (∀ j, A j) → ℝ)
    (x : ℝ → StrategyAmbient A) (i : ι) : Prop :=
  Tendsto (fun T ↦ playerRegretCont u x i T / T) atTop (nhds 0)
end ContinuousRegret

section FTRLDynamics
variable {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]

/-- Profile of strongly convex regularizers `(h i)` on `simplexSet (A i)`. -/
@[expose] def IsRegularizerProfile (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ) : Prop :=
  ∀ i, ∃ (p d : EuclideanSpace ℝ (A i) → ℝ) (K : ℝ),
    TauCeti.IsDualNormPair p d ∧ IsRegularizer (simplexSet (A i)) p K (h i)
theorem isRegularizerProfile_of_dualNormProfile [Fintype ι] (np : DualNormProfile A) (K : ι → ℝ)
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ}
    (hr : ∀ i, IsRegularizer (simplexSet (A i)) (np.primalNorm i) (K i) (h i)) :
    IsRegularizerProfile h := fun i ↦ ⟨np.primalNorm i, np.dualNorm i, K i, np.isDualPair i, hr i⟩

/-- Joint mirror map `Q(y) = (Q_i(y_i))_i` on `StrategyAmbient A` (`App-Continuous.tex:67`). -/
@[expose] def jointMirrorMap (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (y : StrategyAmbient A) : StrategyAmbient A :=
  WithLp.toLp 2 fun i ↦ mirrorMap (h i) (simplexSet (A i)) (y i)
@[simp] theorem jointMirrorMap_apply (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (y : StrategyAmbient A) (i : ι) :
    jointMirrorMap h y i = mirrorMap (h i) (simplexSet (A i)) (y i) := rfl
theorem jointMirrorMap_mem_strategySpace {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ}
    (hr : IsRegularizerProfile h) (y : StrategyAmbient A) : jointMirrorMap h y ∈ strategySpace A :=
  fun i ↦ let ⟨_, _, _, hd, hri⟩ := hr i; mirrorMap_mem hd hri (y i)

/-- Global Lipschitz continuity of `jointMirrorMap h` on `StrategyAmbient A`. -/
theorem exists_lipschitzWith_jointMirrorMap [Fintype ι] {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ}
    (hr : IsRegularizerProfile h) : ∃ L : ℝ≥0, LipschitzWith L (jointMirrorMap h) := by
  classical
  have hex : ∀ i, ∃ L ≥ (0 : ℝ), ∀ y' y : EuclideanSpace ℝ (A i),
      ‖mirrorMap (h i) (simplexSet (A i)) y' - mirrorMap (h i) (simplexSet (A i)) y‖ ≤
        L * ‖y' - y‖ := fun i ↦ by
    obtain ⟨_, _, K, hd, hri⟩ := hr i; obtain ⟨c, hcp, hc⟩ := exists_primalNorm_coercive hd
    obtain ⟨D, hDp, hD⟩ := exists_dualNorm_bound_finiteDim hd
    refine ⟨D / (K * c), (div_pos hDp (mul_pos hri.pos hcp)).le, fun y' y ↦ ?_⟩
    let d := mirrorMap (h i) (simplexSet (A i)) y' - mirrorMap (h i) (simplexSet (A i)) y
    have h1 := mul_le_mul_of_nonneg_left (hc d) hri.pos.le
    have h2 := mul_le_mul_of_nonneg_left (mirrorMap_lipschitz hd hri y y') hri.pos.le
    rw [← mul_assoc, mul_one_div_cancel hri.pos.ne', one_mul] at h2
    have hkc : ‖d‖ * (K * c) ≤ D * ‖y' - y‖ := by linarith [hD (y' - y)]
    exact ((le_div_iff₀ (mul_pos hri.pos hcp)).2 hkc).trans_eq (by ring)
  choose L_i _ hL_i using hex
  refine ⟨(√(∑ i : ι, L_i i ^ 2)).toNNReal, LipschitzWith.of_dist_le_mul fun y' y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle := hL_i i (y' i) (y i); change ‖_‖ ≤ L_i i * ‖(y' - y) i‖ at hle
  exact ((pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)) (sq_nonneg _))

@[fun_prop] theorem continuous_jointMirrorMap [Finite ι] {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ}
    (hr : IsRegularizerProfile h) : Continuous (jointMirrorMap h) :=
  let _ := Fintype.ofFinite ι; (exists_lipschitzWith_jointMirrorMap hr).choose_spec.continuous

section
variable [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (A i)]
/-- Dual-space FTRL vector field `V = v ∘ Q` (`App-Continuous.tex:96-98`, `eq:FTRL-ode-system`). -/
@[expose] def dualField (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (y : StrategyAmbient A) : StrategyAmbient A := payoffField u (jointMirrorMap h y)
@[simp] theorem dualField_apply (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (y : StrategyAmbient A) (i : ι) :
    dualField u h y i = playerPayoffField u i (jointMirrorMap h y) := rfl

private lemma prod_sub_prod_le {κ : Type*} (s : Finset κ) (f g : κ → ℝ)
    (hf : ∀ k ∈ s, |f k| ≤ 1) (hg : ∀ k ∈ s, |g k| ≤ 1) :
    |∏ k ∈ s, f k - ∏ k ∈ s, g k| ≤ ∑ k ∈ s, |f k - g k| := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert k s hks ih =>
    have hgp : |∏ j ∈ s, g j| ≤ 1 := Finset.prod_induction g (fun x ↦ |x| ≤ 1) (fun a b ha hb ↦ by
      rw [abs_mul]; exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (mul_one 1))
      (by simp) fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hks, Finset.prod_insert hks, Finset.sum_insert hks,
      show f k * ∏ j ∈ s, f j - g k * ∏ j ∈ s, g j =
        f k * (∏ j ∈ s, f j - ∏ j ∈ s, g j) + (f k - g k) * ∏ j ∈ s, g j by ring]
    have h1 := mul_le_mul (hf k (Finset.mem_insert_self _ _)) (ih (fun j hj ↦ hf j
      (Finset.mem_insert_of_mem hj)) (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)))
      (abs_nonneg _) zero_le_one
    have h2 := mul_le_mul_of_nonneg_left hgp (abs_nonneg (f k - g k))
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; linarith)

theorem exists_lipschitzOnWith_payoffField (u : ι → (∀ j, A j) → ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (payoffField u) (strategySpace A) := by
  let M : ι → ℝ := fun i ↦ (∑ a : (∀ j, A j), |u i a|) * (Fintype.card ι : ℝ)
  refine ⟨(√(∑ i : ι, (Fintype.card (A i) : ℝ) * M i ^ 2)).toNNReal,
    LipschitzOnWith.of_dist_le_mul fun y hy x hx ↦ ?_⟩
  have hcoord (i : ι) (b : A i) :
      |playerPayoffField u i y b - playerPayoffField u i x b| ≤ M i * ‖y - x‖ := by
    rw [playerPayoffField_apply_eq_sum, playerPayoffField_apply_eq_sum, ← Finset.sum_sub_distrib]
    have hsub (a : ∀ j, A j) : |∏ j ∈ Finset.univ.erase i, y j (a j) -
        ∏ j ∈ Finset.univ.erase i, x j (a j)| ≤ (Fintype.card ι : ℝ) * ‖y - x‖ :=
      (prod_sub_prod_le _ _ _
        (fun j _ ↦ by
          rw [abs_of_nonneg ((hy j).1 _)]; exact coord_le_one_of_mem_simplexSet (hy j) _)
        (fun j _ ↦ by
          rw [abs_of_nonneg ((hx j).1 _)]; exact coord_le_one_of_mem_simplexSet (hx j) _)).trans
        ((Finset.sum_le_sum fun j _ ↦ by simpa [Real.norm_eq_abs] using
          (PiLp.norm_apply_le ((y - x) j) (a j)).trans (PiLp.norm_apply_le (y - x) j)).trans
          ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _).trans_eq (by simp)))
    have hstep1 : ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = b),
        |(∏ j ∈ Finset.univ.erase i, y j (a j) - ∏ j ∈ Finset.univ.erase i, x j (a j)) *
          u i a| ≤ ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = b),
        ((Fintype.card ι : ℝ) * ‖y - x‖) * |u i a| :=
      Finset.sum_le_sum fun a _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hsub a) (abs_nonneg _)
    have hstep2 : ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = b),
        ((Fintype.card ι : ℝ) * ‖y - x‖) * |u i a| ≤
        ∑ a : (∀ j, A j), ((Fintype.card ι : ℝ) * ‖y - x‖) * |u i a| :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_congr rfl fun a _ ↦ by
      rw [← sub_mul]).le.trans (hstep1.trans (hstep2.trans_eq
        (by rw [← Finset.mul_sum]; dsimp [M]; ring))))
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity), PiLp.norm_sq_eq_of_L2,
    Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_; rw [EuclideanSpace.norm_sq_eq]
  exact (Finset.sum_le_sum fun b _ ↦ pow_le_pow_left₀ (norm_nonneg _)
    (by simpa [Real.norm_eq_abs] using hcoord i b) 2).trans_eq (by simp; ring)

theorem exists_lipschitzWith_dualField (u : ι → (∀ j, A j) → ℝ)
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} (hr : IsRegularizerProfile h) :
    ∃ L : ℝ≥0, LipschitzWith L (dualField u h) :=
  let ⟨Lv, hLv⟩ := exists_lipschitzOnWith_payoffField u
  let ⟨Lq, hLq⟩ := exists_lipschitzWith_jointMirrorMap hr
  ⟨Lv * Lq, LipschitzWith.of_dist_le_mul fun y y' ↦ (hLv.dist_le_mul _
    (jointMirrorMap_mem_strategySpace hr y) _ (jointMirrorMap_mem_strategySpace hr y')).trans
    ((mul_le_mul_of_nonneg_left (hLq.dist_le_mul y y') Lv.coe_nonneg).trans_eq
      (by push_cast; ring))⟩

variable {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ}
/-- Global FTRL dual flow solving `y'(t) = dualField u h (y t)` (`eq:FTRL-ode-system`). -/
def ftrlDualFlow (u : ι → (∀ j, A j) → ℝ) (hr : IsRegularizerProfile h) :
    Flow ℝ (StrategyAmbient A) := TauCeti.flowOfLipschitz (dualField u h)
  (Classical.choose_spec (exists_lipschitzWith_dualField u hr))
/-- Primal FTRL trajectory `x(t) = Q(y(t))` (`eq:FTRL-cont`, `eq:FTRL-x`). -/
@[expose] def ftrlPrimalCurve (u : ι → (∀ j, A j) → ℝ) (hr : IsRegularizerProfile h)
    (y₀ : StrategyAmbient A) (t : ℝ) : StrategyAmbient A :=
  jointMirrorMap h (ftrlDualFlow u hr t y₀)
/-- Predicate stating `y` is a global FTRL dual orbit from `y₀`. -/
@[expose] def IsFtrlDualOrbit (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (y₀ : StrategyAmbient A) (y : ℝ → StrategyAmbient A) : Prop :=
  y 0 = y₀ ∧ ∀ t : ℝ, HasDerivAt y (dualField u h (y t)) t
theorem ftrlDualFlow_congr (u : ι → (∀ j, A j) → ℝ) (hr₁ hr₂ : IsRegularizerProfile h) :
    ftrlDualFlow u hr₁ = ftrlDualFlow u hr₂ := TauCeti.flowOfLipschitz_congr _ _
@[simp] theorem ftrlDualFlow_zero (u : ι → (∀ j, A j) → ℝ) (hr : IsRegularizerProfile h)
    (y₀ : StrategyAmbient A) : ftrlDualFlow u hr 0 y₀ = y₀ := (ftrlDualFlow u hr).map_zero_apply y₀
theorem hasDerivAt_ftrlDualFlow (u : ι → (∀ j, A j) → ℝ) (hr : IsRegularizerProfile h)
    (y₀ : StrategyAmbient A) (t : ℝ) : HasDerivAt (fun s ↦ ftrlDualFlow u hr s y₀)
      (payoffField u (ftrlPrimalCurve u hr y₀ t)) t := TauCeti.hasDerivAt_flowOfLipschitz _ y₀ t
private def playerProjCLM (A : ι → Type*) [∀ i, Fintype (A i)] (i : ι) :
    StrategyAmbient A →L[ℝ] EuclideanSpace ℝ (A i) := LinearMap.toContinuousLinearMap
  { toFun := fun y ↦ y i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
theorem hasDerivAt_ftrlDualFlow_apply (u : ι → (∀ j, A j) → ℝ) (hr : IsRegularizerProfile h)
    (y₀ : StrategyAmbient A) (i : ι) (t : ℝ) : HasDerivAt (fun s ↦ ftrlDualFlow u hr s y₀ i)
      (playerPayoffField u i (ftrlPrimalCurve u hr y₀ t)) t :=
  (playerProjCLM A i).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_ftrlDualFlow u hr y₀ t)
theorem eq_ftrlDualFlow_of_hasDerivAt (u : ι → (∀ j, A j) → ℝ) (hr : IsRegularizerProfile h)
    {y : ℝ → StrategyAmbient A} (hy : ∀ t : ℝ, HasDerivAt y (dualField u h (y t)) t) (t : ℝ) :
    y t = ftrlDualFlow u hr t (y 0) := TauCeti.eq_flowOfLipschitz _ hy t
theorem isFtrlDualOrbit_ftrlDualFlow (u : ι → (∀ j, A j) → ℝ) (hr : IsRegularizerProfile h)
    (y₀ : StrategyAmbient A) : IsFtrlDualOrbit u h y₀ (fun t ↦ ftrlDualFlow u hr t y₀) :=
  ⟨ftrlDualFlow_zero u hr y₀, fun t ↦ hasDerivAt_ftrlDualFlow u hr y₀ t⟩
theorem IsFtrlDualOrbit.eq_ftrlDualFlow {u : ι → (∀ j, A j) → ℝ} (hr : IsRegularizerProfile h)
    {y₀ : StrategyAmbient A} {y : ℝ → StrategyAmbient A} (hy : IsFtrlDualOrbit u h y₀ y) (t : ℝ) :
    y t = ftrlDualFlow u hr t y₀ := by rw [eq_ftrlDualFlow_of_hasDerivAt u hr hy.2 t, hy.1]
theorem ftrlPrimalCurve_mem_strategySpace (u : ι → (∀ j, A j) → ℝ) (hr : IsRegularizerProfile h)
    (y₀ : StrategyAmbient A) (t : ℝ) : ftrlPrimalCurve u hr y₀ t ∈ strategySpace A :=
  jointMirrorMap_mem_strategySpace hr _
@[fun_prop] theorem continuous_ftrlPrimalCurve (u : ι → (∀ j, A j) → ℝ)
    (hr : IsRegularizerProfile h) (y₀ : StrategyAmbient A) :
    Continuous (ftrlPrimalCurve u hr y₀) :=
  (continuous_jointMirrorMap hr).comp
    ((ftrlDualFlow u hr).continuous continuous_id continuous_const)
/-- Integral dual equation `y(t) = y₀ + ∫₀ᵗ v(x(s)) ds` (`eq:FTRL-y`). -/
theorem ftrlDualFlow_eq_add_integral (u : ι → (∀ j, A j) → ℝ) (hr : IsRegularizerProfile h)
    (y₀ : StrategyAmbient A) (t : ℝ) :
    ftrlDualFlow u hr t y₀ = y₀ + ∫ s in (0 : ℝ)..t, payoffField u (ftrlPrimalCurve u hr y₀ s) :=
  TauCeti.flowOfLipschitz_eq_add_integral _ y₀ t
/-- Integral primal equation `x_i(t) = Q_i(y₀ i + ∫₀ᵗ v_i(x(s)) ds)` (`eq:FTRL-x`). -/
theorem ftrlPrimalCurve_eq_jointMirrorMap_integral (u : ι → (∀ j, A j) → ℝ)
    (hr : IsRegularizerProfile h) (y₀ : StrategyAmbient A) (t : ℝ) (i : ι) :
    ftrlPrimalCurve u hr y₀ t i = mirrorMap (h i) (simplexSet (A i))
      (y₀ i + ∫ s in (0 : ℝ)..t, playerPayoffField u i (ftrlPrimalCurve u hr y₀ s)) := by
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_ftrlDualFlow_apply u hr y₀ i s) (((continuous_playerPayoffField u i).comp
      (continuous_ftrlPrimalCurve u hr y₀)).intervalIntegrable (μ := volume) 0 t)
  rw [ftrlDualFlow_zero] at hsub; simp [ftrlPrimalCurve, show ftrlDualFlow u hr t y₀ i = y₀ i +
    ∫ s in (0 : ℝ)..t, playerPayoffField u i (ftrlPrimalCurve u hr y₀ s) from by rw [hsub]; abel]
end
end FTRLDynamics

section EntropicFTRLAndReplicator
/-- Negative Shannon entropy `∑ a, x a * log (x a)` (`eq:entropy`, `Body/Dynamics.tex:84`). -/
@[expose] def negEntropyVec {α : Type*} [Fintype α] (x : EuclideanSpace ℝ α) : ℝ :=
  Convex.negEntropy x
theorem negEntropyVec_def {α : Type*} [Fintype α] (x : EuclideanSpace ℝ α) :
    negEntropyVec x = ∑ a, x a * Real.log (x a) := Convex.negEntropy_def x

private lemma pinsker_relEntropy_simplex {α : Type*} [Fintype α] {p q : EuclideanSpace ℝ α}
    (hp : p ∈ simplexSet α) (hq : q ∈ simplexSet α) (hac : ∀ a, q a = 0 → p a = 0) :
    (1 / 2 : ℝ) * l1Norm (p - q) ^ 2 ≤ ∑ a : α, (p a * Real.log (p a) - p a * Real.log (q a)) := by
  let φ : ℝ → ℝ := fun t ↦ (2 * t + 4) * (t * Real.log t - t + 1) - 3 * (t - 1) ^ 2
  let ψ : ℝ → ℝ := fun t ↦ (4 * t + 4) * Real.log t - 8 * (t - 1)
  have hψd (t) (ht : t ∈ Set.Ioi (0 : ℝ)) : HasDerivAt ψ (4 * (Real.log t + t⁻¹ - 1)) t := by
    convert (((hasDerivAt_id t).const_mul 4 |>.add_const 4).fun_mul
      (Real.hasDerivAt_log ht.ne')).fun_sub (((hasDerivAt_id t).sub_const 1).const_mul 8) using 1
    · ext x; simp [ψ]
    · simp only [id_eq]; field_simp [ht.ne']; ring
  have hψm : MonotoneOn ψ (Set.Ioi 0) := monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun t ht ↦ (hψd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hψd t (by rwa [interior_Ioi] at ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by rw [interior_Ioi] at ht; rw [(hψd t ht).deriv]; linarith [Real.log_inv t ▸
      Real.log_le_sub_one_of_pos (inv_pos.mpr ht)]
  have hφd (t) (ht : t ∈ Set.Ioi (0 : ℝ)) : HasDerivAt φ (ψ t) t := by
    convert (((hasDerivAt_id t).const_mul 2 |>.add_const 4).fun_mul (((hasDerivAt_id t).fun_mul
      (Real.hasDerivAt_log ht.ne')).fun_sub (hasDerivAt_id t) |>.add_const 1)).fun_sub
      ((((hasDerivAt_id t).sub_const 1).pow 2).const_mul 3) using 1
    · ext x; simp [φ]
    · simp only [ψ, id_eq]; field_simp [ht.ne']; ring
  have hφc : ContinuousOn φ (Set.Ioi 0) := fun t ht ↦ (hφd t ht).continuousAt.continuousWithinAt
  have hφdf : DifferentiableOn ℝ φ (Set.Ioi 0) :=
    fun t ht ↦ (hφd t ht).differentiableAt.differentiableWithinAt
  have hφ0 (t) (ht : 0 ≤ t) : 0 ≤ φ t := by
    rcases eq_or_lt_of_le ht with rfl | htp; · simp [φ]; norm_num
    have h1 : φ 1 = 0 ∧ ψ 1 = 0 := ⟨by simp [φ], by simp [ψ]⟩
    rcases le_total t 1 with ht1 | h1t
    · rw [← h1.1]; exact (antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) (hφc.mono fun _ h ↦ h.1)
        (hφdf.mono fun s hs ↦ by rw [interior_Ioc] at hs; exact hs.1) fun s hs ↦ by
          rw [interior_Ioc] at hs; rw [(hφd s hs.1).deriv, ← h1.2]
          exact hψm hs.1 one_pos hs.2.le) ⟨htp, ht1⟩ ⟨one_pos, le_rfl⟩ ht1
    · rw [← h1.1]; exact (monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (hφc.mono fun _ ↦ one_pos.trans_le)
        (hφdf.mono fun s hs ↦ by rw [interior_Ici] at hs; exact one_pos.trans hs) fun s hs ↦ by
          rw [interior_Ici] at hs; rw [(hφd s (one_pos.trans hs)).deriv, ← h1.2]
          exact hψm one_pos (one_pos.trans hs) hs.le) le_rfl h1t h1t
  let kl : α → ℝ := fun a ↦ p a * Real.log (p a) - p a * Real.log (q a) + (q a - p a)
  have hpt (a : α) : |p a - q a| ^ 2 ≤ ((2 * p a + 4 * q a) / 3) * kl a := by
    rcases eq_or_lt_of_le (hq.1 a) with hq0 | hqpos; · simp [kl, hac a hq0.symm, ← hq0]
    have hqm := mul_le_mul_of_nonneg_left
      (hφ0 (p a / q a) (div_nonneg (hp.1 a) hqpos.le)) (sq_nonneg (q a))
    rcases eq_or_lt_of_le (hp.1 a) with hp0 | hppos
    · simp only [kl, ← hp0, zero_mul, Real.log_zero, sub_self, zero_add, zero_sub, zero_div, φ]
        at hqm ⊢; rw [sq_abs]; nlinarith [hqpos]
    · have hid : (q a) ^ 2 * φ (p a / q a) = (2 * p a + 4 * q a) * kl a - 3 * (p a - q a) ^ 2 := by
        dsimp [φ, kl]; rw [Real.log_div hppos.ne' hqpos.ne']; field_simp [hqpos.ne']; ring
      rw [sq_abs]; linarith
  have hkl0 (a : α) : 0 ≤ kl a := by
    rcases eq_or_lt_of_le (hq.1 a) with hq0 | hqpos; · simp [kl, hac a hq0.symm, ← hq0]
    by_contra! hneg
    linarith [(hpt a).trans_lt (mul_neg_of_pos_of_neg (by linarith [hp.1 a]) hneg),
      sq_nonneg |p a - q a|]
  have hl1 : l1Norm (p - q) ^ 2 ≤ (∑ a : α, (2 * p a + 4 * q a) / 3) * ∑ a : α, kl a := by
    have hsum : l1Norm (p - q) ≤ ∑ a : α, √((2 * p a + 4 * q a) / 3) * √(kl a) :=
      Finset.sum_le_sum fun a _ ↦ by
        rw [← Real.sqrt_mul (by linarith [hp.1 a, hq.1 a])]
        exact Real.le_sqrt_of_sq_le (by simpa [PiLp.sub_apply] using hpt a)
    refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsum 2).trans
      ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_)
    congr 1 <;> exact Finset.sum_congr rfl fun a _ ↦
      Real.sq_sqrt (by linarith [hp.1 a, hq.1 a, hkl0 a])
  have hw : ∑ a : α, (2 * p a + 4 * q a) / 3 = 2 := by
    simp_rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hq.2]; norm_num
  have hkl : ∑ a : α, kl a = ∑ a : α, (p a * Real.log (p a) - p a * Real.log (q a)) := by
    simp only [kl, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp.2, hq.2, sub_self, add_zero]
  rw [hw, hkl] at hl1; linarith

/-- Entropic regularizer `negEntropyVec` is `1`-strongly convex wrt `l1Norm`
(`Body/Dynamics.tex:96`). -/
theorem isRegularizer_negEntropy (α : Type*) [Fintype α] [Nonempty α] :
    IsRegularizer (simplexSet α) l1Norm 1 (negEntropyVec (α := α)) := by
  refine ⟨simplexSet_nonempty α, simplexSet_isClosed α, simplexSet_convex α,
    (Convex.continuous_negEntropy α).continuousOn, one_pos, ⟨simplexSet_convex α, ?_⟩⟩
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | _; · simp [show b = 1 by linarith]
  rcases eq_or_lt_of_le hb with rfl | _; · simp [show a = 1 by linarith]
  let z := a • x + b • y; have hz := simplexSet_convex α hx hy ha hb hab
  have hpx := pinsker_relEntropy_simplex hx hz fun c hc ↦ by
    have : a * x c + b * y c = 0 := by simpa [z] using hc
    nlinarith [hx.1 c, hy.1 c]
  have hpy := pinsker_relEntropy_simplex hy hz fun c hc ↦ by
    have : a * x c + b * y c = 0 := by simpa [z] using hc
    nlinarith [hx.1 c, hy.1 c]
  have hlxz : l1Norm (x - z) = b * l1Norm (x - y) := by
    have : x - z = b • (x - y) := by ext c; simp [z]; linear_combination -x c * hab
    simp [this, l1Norm_def, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hb,
      ← Finset.mul_sum]
  have hlyz : l1Norm (y - z) = a * l1Norm (x - y) := by
    have : y - z = (-a) • (x - y) := by ext c; simp [z]; linear_combination -y c * hab
    simp [this, l1Norm_def, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_neg, abs_of_nonneg ha,
      ← Finset.mul_sum]
  have hsum : a * negEntropyVec x + b * negEntropyVec y - negEntropyVec z =
      a * (∑ c : α, (x c * Real.log (x c) - x c * Real.log (z c))) +
        b * (∑ c : α, (y c * Real.log (y c) - y c * Real.log (z c))) := by
    simp only [negEntropyVec_def, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by change a * (x c * Real.log (x c)) +
      b * (y c * Real.log (y c)) - (a * x c + b * y c) * Real.log (z c) = _; ring
  rw [hlxz] at hpx; rw [hlyz] at hpy
  have hid : (1 / 2 : ℝ) * a * b * l1Norm (x - y) ^ 2 = a * ((1 / 2 : ℝ) *
      (b * l1Norm (x - y)) ^ 2) + b * ((1 / 2 : ℝ) * (a * l1Norm (x - y)) ^ 2) := by
    calc _ = (1 / 2 : ℝ) * a * b * (a + b) * l1Norm (x - y) ^ 2 := by rw [hab, mul_one]
      _ = _ := by ring
  linarith [add_le_add (mul_le_mul_of_nonneg_left hpx ha) (mul_le_mul_of_nonneg_left hpy hb)]

theorem isRegularizerProfile_negEntropy {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] :
    IsRegularizerProfile (fun i ↦ negEntropyVec (α := A i)) :=
  fun i ↦ ⟨l1Norm, lInfNorm, 1, isDualNormPair_l1_lInf (A i), isRegularizer_negEntropy (A i)⟩

/-- Logit (softmax) choice map on `EuclideanSpace ℝ α` (`eq:logit`, `Body/Dynamics.tex:89`). -/
@[expose] def logitMap (α : Type*) [Fintype α] (y : EuclideanSpace ℝ α) : EuclideanSpace ℝ α :=
  WithLp.toLp 2 (Finset.univ.softmax y.ofLp)
@[simp] theorem logitMap_apply {α : Type*} [Fintype α] (y : EuclideanSpace ℝ α) (a : α) :
    logitMap α y a = Finset.univ.softmax y.ofLp a := rfl

theorem mirrorMap_negEntropy_eq_logitMap (α : Type*) [Fintype α] [Nonempty α]
    (y : EuclideanSpace ℝ α) : mirrorMap negEntropyVec (simplexSet α) y = logitMap α y := by
  symm; rw [eq_mirrorMap_iff (isDualNormPair_l1_lInf α) (isRegularizer_negEntropy α)]
  have hsm := (Finset.isSimplexWeightOn_iff).mp
    (Finset.isSimplexWeightOn_softmax (Finset.univ_nonempty (α := α)) y.ofLp)
  refine ⟨⟨fun a ↦ hsm.1 a (Finset.mem_univ a), hsm.2⟩, fun z hz ↦ ?_⟩
  have hle := Finset.sum_mul_sub_sum_mul_log_le_logSumExp
    (Finset.isSimplexWeightOn_iff.mpr ⟨fun a _ ↦ hz.1 a, hz.2⟩) y.ofLp
  have heq := (Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff
    (Finset.isSimplexWeightOn_softmax (Finset.univ_nonempty (α := α)) y.ofLp) y.ofLp).mpr
    (fun _ _ ↦ rfl)
  have hform (w : EuclideanSpace ℝ α) : ⟪y, w⟫_ℝ - negEntropyVec w =
      ∑ a : α, w a * y a - ∑ a : α, w a * Real.log (w a) := by
    rw [PiLp.inner_apply, negEntropyVec_def]; congr 1
  rw [hform z, hform (logitMap α y)]; exact hle.trans_eq heq.symm

/-- Entropic FTRL induces the multi-player replicator ODE (`Body/Dynamics.tex:96`). -/
theorem hasDerivAt_ftrlPrimalCurve_negEntropy_replicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (y₀ : StrategyAmbient A) (i : ι) (a : A i) (t : ℝ) :
    let x := ftrlPrimalCurve u (isRegularizerProfile_negEntropy (A := A)) y₀
    HasDerivAt (fun s ↦ x s i a) (x t i a *
      (playerPayoffField u i (x t) a - ⟪playerPayoffField u i (x t), x t i⟫_ℝ)) t := by
  intro x
  have hx_eq (s : ℝ) : x s i = logitMap (A i)
      (ftrlDualFlow u (isRegularizerProfile_negEntropy (A := A)) s y₀ i) := by
    simp [x, ftrlPrimalCurve, mirrorMap_negEntropy_eq_logitMap]
  have hy_deriv : HasDerivAt (fun s ↦
      (ftrlDualFlow u (isRegularizerProfile_negEntropy (A := A)) s y₀ i).ofLp)
      (playerPayoffField u i (x t)).ofLp t := hasDerivAt_pi.mpr fun b ↦
    (EuclideanSpace.proj (𝕜 := ℝ) b).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_ftrlDualFlow_apply u (isRegularizerProfile_negEntropy (A := A)) y₀ i t)
  have hrep := hasDerivAt_pi.mp (GameTheory.hasDerivAt_softmax_replicator hy_deriv) a
  have heq : (fun s ↦ x s i a) = fun s ↦ Finset.univ.softmax
      (ftrlDualFlow u (isRegularizerProfile_negEntropy (A := A)) s y₀ i).ofLp a :=
    funext fun s ↦ by rw [hx_eq s]; rfl
  rw [heq]; convert hrep using 1
  rw [GameTheory.replicatorParamField_apply, hx_eq t, logitMap_apply, PiLp.inner_apply]; congr 1
end EntropicFTRLAndReplicator

section ContinuousRegretBound
variable {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  [DecidableEq ι] [∀ i, DecidableEq (A i)]

private lemma hasDerivAt_fenchCoupling_ftrl (u : ι → (∀ j, A j) → ℝ)
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} (hr : IsRegularizerProfile h) (y₀ : StrategyAmbient A)
    (i : ι) (p : EuclideanSpace ℝ (A i)) (t : ℝ) :
    HasDerivAt (fun s ↦ fenchCoupling (h i) (simplexSet (A i)) p (ftrlDualFlow u hr s y₀ i))
      (⟪playerPayoffField u i (ftrlPrimalCurve u hr y₀ t),
        ftrlPrimalCurve u hr y₀ t i - p⟫_ℝ) t := by
  obtain ⟨_, _, _, hd, hri⟩ := hr i; have hy := hasDerivAt_ftrlDualFlow_apply u hr y₀ i t
  convert ((hasDerivAt_const t (h i p)).fun_add
    ((hasGradientAt_conjReg hd hri _).hasFDerivAt.comp_hasDerivAt t hy)).fun_sub
    ((innerSL ℝ p).hasFDerivAt.comp_hasDerivAt t hy) using 1
  · ext s; simp [fenchCoupling_def, real_inner_comm]
  · simp only [zero_add, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
      ftrlPrimalCurve, jointMirrorMap_apply]
    rw [inner_sub_right, real_inner_comm (playerPayoffField u i _), real_inner_comm p]

section RegretBounds
variable {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ}

theorem integral_inner_ftrl_eq_sub_fenchCoupling (u : ι → (∀ j, A j) → ℝ)
    (hr : IsRegularizerProfile h) (y₀ : StrategyAmbient A) (i : ι)
    (p : EuclideanSpace ℝ (A i)) (T : ℝ) :
    ∫ t in (0 : ℝ)..T,
        ⟪playerPayoffField u i (ftrlPrimalCurve u hr y₀ t), p - ftrlPrimalCurve u hr y₀ t i⟫_ℝ =
      fenchCoupling (h i) (simplexSet (A i)) p (y₀ i) -
        fenchCoupling (h i) (simplexSet (A i)) p (ftrlDualFlow u hr T y₀ i) := by
  have hint : IntervalIntegrable (fun t ↦ ⟪playerPayoffField u i (ftrlPrimalCurve u hr y₀ t),
      p - ftrlPrimalCurve u hr y₀ t i⟫_ℝ) volume 0 T :=
    (((continuous_playerPayoffField u i).comp (continuous_ftrlPrimalCurve u hr y₀)).inner
      (continuous_const.sub ((playerProjCLM A i).continuous.comp
        (continuous_ftrlPrimalCurve u hr y₀)))).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ by
    convert (hasDerivAt_fenchCoupling_ftrl u hr y₀ i p t).neg using 1
    rw [← inner_neg_right, neg_sub]) hint]; simp only [Pi.neg_apply, ftrlDualFlow_zero]; ring

theorem integral_inner_ftrl_le (u : ι → (∀ j, A j) → ℝ) (hr : IsRegularizerProfile h)
    (y₀ : StrategyAmbient A) (i : ι) {p : EuclideanSpace ℝ (A i)} (hp : p ∈ simplexSet (A i))
    (T : ℝ) : ∫ t in (0 : ℝ)..T,
      ⟪playerPayoffField u i (ftrlPrimalCurve u hr y₀ t), p - ftrlPrimalCurve u hr y₀ t i⟫_ℝ ≤
      fenchCoupling (h i) (simplexSet (A i)) p (y₀ i) := by
  obtain ⟨_, _, _, hd, hri⟩ := hr i; rw [integral_inner_ftrl_eq_sub_fenchCoupling]
  linarith [fenchCoupling_nonneg hd hri hp (ftrlDualFlow u hr T y₀ i)]

private lemma playerRegretCont_ftrl_bdd (u : ι → (∀ j, A j) → ℝ) (hr : IsRegularizerProfile h)
    (y₀ : StrategyAmbient A) (i : ι) (T : ℝ) :
    ∀ y ∈ Set.range (fun p : simplexSet (A i) ↦ ∫ t in (0 : ℝ)..T,
        ⟪playerPayoffField u i (ftrlPrimalCurve u hr y₀ t), p.1 - ftrlPrimalCurve u hr y₀ t i⟫_ℝ),
      y ≤ sSup ((fun q ↦ fenchCoupling (h i) (simplexSet (A i)) q (y₀ i)) '' simplexSet (A i)) :=
  fun _ ⟨p, hp⟩ ↦ by
    obtain ⟨_, _, _, _, hri⟩ := hr i
    have hbdd : BddAbove ((fun q ↦ fenchCoupling (h i) (simplexSet (A i)) q (y₀ i)) ''
        simplexSet (A i)) := by
      simp_rw [fenchCoupling_def]
      exact ((simplexSet_isCompact (A i)).image_of_continuousOn ((hri.continuousOn.fun_add
        continuousOn_const).fun_sub (continuous_const.inner continuous_id).continuousOn)).bddAbove
    exact hp ▸ (integral_inner_ftrl_le u hr y₀ i p.2 T).trans (le_csSup hbdd ⟨p.1, p.2, rfl⟩)

theorem playerRegretCont_ftrl_nonneg (u : ι → (∀ j, A j) → ℝ) (hr : IsRegularizerProfile h)
    (y₀ : StrategyAmbient A) (i : ι) (T : ℝ) :
    0 ≤ playerRegretCont u (ftrlPrimalCurve u hr y₀) i T := by
  obtain ⟨_, _, _, hd, hri⟩ := hr i; rw [playerRegretCont_eq_sSup_inner]
  let xT := ftrlPrimalCurve u hr y₀ T i; have hxT := ftrlPrimalCurve_mem_strategySpace u hr y₀ T i
  have hmem := le_csSup ⟨_, playerRegretCont_ftrl_bdd u hr y₀ i T⟩ ⟨⟨xT, hxT⟩, rfl⟩
  have heq0 := integral_inner_ftrl_eq_sub_fenchCoupling u hr y₀ i xT T
  have hzero : fenchCoupling (h i) (simplexSet (A i)) xT (ftrlDualFlow u hr T y₀ i) = 0 :=
    (fenchCoupling_eq_zero_iff hd hri hxT _).mpr rfl
  linarith [fenchCoupling_nonneg hd hri hxT (y₀ i)]

theorem playerRegretCont_ftrl_le (u : ι → (∀ j, A j) → ℝ) (hr : IsRegularizerProfile h)
    (y₀ : StrategyAmbient A) (i : ι) [Nonempty (A i)] (T : ℝ) :
    playerRegretCont u (ftrlPrimalCurve u hr y₀) i T ≤
      sSup ((fun p ↦ fenchCoupling (h i) (simplexSet (A i)) p (y₀ i)) '' simplexSet (A i)) :=
  let ⟨p₀, hp₀⟩ := simplexSet_nonempty (A i)
  (playerRegretCont_eq_sSup_inner u _ i T).symm ▸
    csSup_le ⟨_, ⟨⟨p₀, hp₀⟩, rfl⟩⟩ (playerRegretCont_ftrl_bdd u hr y₀ i T)

/-- **Continuous-time no-regret theorem for FTRL** (`thm:reg-cont`, `Body/Dynamics.tex:104-107`). -/
theorem playerRegretCont_ftrl_zero_le (u : ι → (∀ j, A j) → ℝ) (hr : IsRegularizerProfile h)
    (i : ι) [Nonempty (A i)] (T : ℝ) : playerRegretCont u (ftrlPrimalCurve u hr 0) i T ≤
      sSup (h i '' simplexSet (A i)) - sInf (h i '' simplexSet (A i)) := by
  obtain ⟨_, _, _, hd, hri⟩ := hr i; obtain ⟨p₀, hp₀⟩ := simplexSet_nonempty (A i)
  have himg := (simplexSet_isCompact (A i)).image_of_continuousOn hri.continuousOn
  refine (playerRegretCont_ftrl_le u hr 0 i T).trans (csSup_le ⟨_, ⟨p₀, hp₀, rfl⟩⟩ ?_)
  rintro _ ⟨p, hp, rfl⟩; dsimp only; rw [fenchCoupling_eq_sub_mirrorMap hd hri]
  simp only [PiLp.zero_apply, inner_zero_left, zero_sub, sub_neg_eq_add, neg_add_eq_sub]
  exact sub_le_sub (le_csSup himg.bddAbove ⟨p, hp, rfl⟩)
    (csInf_le himg.bddBelow ⟨_, mirrorMap_mem hd hri 0, rfl⟩)

theorem hasNoRegretCont_ftrl [∀ i, Nonempty (A i)] (u : ι → (∀ j, A j) → ℝ)
    (hr : IsRegularizerProfile h) (y₀ : StrategyAmbient A) (i : ι) :
    HasNoRegretCont u (ftrlPrimalCurve u hr y₀) i :=
  squeeze_zero' (eventually_atTop.2 ⟨1, fun T hT ↦
    div_nonneg (playerRegretCont_ftrl_nonneg u hr y₀ i T) (by linarith)⟩)
    (eventually_atTop.2 ⟨1, fun T hT ↦
      div_le_div_of_nonneg_right (playerRegretCont_ftrl_le u hr y₀ i T) (by linarith)⟩)
    (by simpa using tendsto_const_nhds.div_atTop tendsto_id)
end RegretBounds

private lemma intervalIntegral_finsetSum {κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset κ} {f : κ → ℝ → E} {a b : ℝ}
    (hf : ∀ k ∈ s, IntervalIntegrable (f k) volume a b) :
    ∫ t in a..b, ∑ k ∈ s, f k t = ∑ k ∈ s, ∫ t in a..b, f k t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert k s hks ih =>
    simpa [Finset.sum_insert hks, ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)] using
      intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s))
        (IntervalIntegrable.sum s fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))

private lemma sum_prod_mul_update_eq_mixedPayoffVec (u : ι → (∀ j, A j) → ℝ)
    {x : StrategyAmbient A} (hx : x ∈ strategySpace A) (i : ι) (b : A i) :
    ∑ a : (∀ j, A j), (∏ j, x j (a j)) * u i (Function.update a i b) =
      mixedPayoffVec u i (WithLp.toLp 2 (Function.update x.ofLp i (pureVec b))) := by
  have hrhs : mixedPayoffVec u i (WithLp.toLp 2 (Function.update x.ofLp i (pureVec b))) =
      playerPayoffField u i x b := by
    rw [mixedPayoffVec_update_eq_inner, PiLp.inner_apply, Finset.sum_eq_single b] <;>
      simp +contextual [RCLike.inner_apply, pureVec_apply]
  rw [hrhs, playerPayoffField_apply_eq_sum]
  rw [show ∑ a : (∀ j, A j), (∏ j, x j (a j)) * u i (Function.update a i b) =
      ∑ c : A i, ∑ a ∈ Finset.univ.filter (fun a : (∀ j, A j) ↦ a i = c),
        (∏ j, x j (a j)) * u i (Function.update a i b) by
    simpa only [Finset.mem_univ, forall_true_left] using (Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ) (t := Finset.univ) (g := fun a : ∀ j, A j ↦ a i)
      (fun _ _ ↦ Finset.mem_univ _) (fun a ↦ _)).symm]
  have heach (c : A i) : ∑ a ∈ Finset.univ.filter (fun a : (∀ j, A j) ↦ a i = c),
      (∏ j, x j (a j)) * u i (Function.update a i b) = x i c * ∑ a' : (∀ j, A j) with a' i = b,
        (∏ j ∈ Finset.univ.erase i, x j (a' j)) * u i a' := by
    rw [Finset.mul_sum]; refine Finset.sum_bij' (fun a _ ↦ Function.update a i b)
      (fun a' _ ↦ Function.update a' i c) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
      (fun a ha ↦ by ext k; rcases eq_or_ne k i with rfl | hk <;>
        [simp [(Finset.mem_filter.mp ha).2]; simp [hk]])
      (fun a' ha' ↦ by ext k; rcases eq_or_ne k i with rfl | hk <;>
        [simp [(Finset.mem_filter.mp ha').2]; simp [hk]])
      fun a ha ↦ by
        rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ x j (a j)) (Finset.mem_univ i),
          (Finset.mem_filter.mp ha).2]
        have hp : ∏ j ∈ Finset.univ.erase i, x j (a j) =
            ∏ j ∈ Finset.univ.erase i, x j (Function.update a i b j) :=
          Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hp]; ring
  simp_rw [heach, ← Finset.sum_mul, (hx i).2, one_mul]

/-- Time-averaged empirical joint distribution (`Body/Dynamics.tex:111`). -/
@[expose] def timeAvgJointDist (x : ℝ → StrategyAmbient A) (hx_cont : Continuous x)
    (hx_mem : ∀ t, x t ∈ strategySpace A) {T : ℝ} (hT : 0 < T) :
    Convexity.StdSimplex ℝ (∀ j, A j) where
  weights := Finsupp.equivFunOnFinite.symm fun a ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ∏ j, x t j (a j)
  nonneg a := mul_nonneg (inv_nonneg.mpr hT.le) (intervalIntegral.integral_nonneg hT.le
    fun t _ ↦ Finset.prod_nonneg fun j _ ↦ (hx_mem t j).1 (a j))
  total := by
    classical
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, ← Finset.mul_sum]
    rw [← intervalIntegral_finsetSum fun a _ ↦ (continuous_finsetProd _ fun j _ ↦
      ((PiLp.continuous_apply 2 _ (a j)).comp (PiLp.continuous_apply 2 _ j)).comp
        hx_cont).intervalIntegrable 0 T]
    have hsum : (fun t ↦ ∑ a : ∀ j, A j, ∏ j, x t j (a j)) = fun _ ↦ (1 : ℝ) := by
      ext t; rw [← Fintype.prod_sum fun j b ↦ x t j b]
      exact Finset.prod_eq_one fun j _ ↦ (hx_mem t j).2
    rw [hsum, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      inv_mul_cancel₀ hT.ne']

/-- Continuous-time FTRL empirical time average converges to CCE at `O(1/T)`
(`Body/Dynamics.tex:111`). -/
theorem isEpsCoarseCorrelatedEquilibrium_ftrl_cont
    (u : ι → (∀ j, A j) → ℝ) {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} (hr : IsRegularizerProfile h)
    {R : ℝ} (hR : ∀ i, sSup (h i '' simplexSet (A i)) - sInf (h i '' simplexSet (A i)) ≤ R)
    {T : ℝ} (hT : 0 < T) :
    GameTheory.IsEpsCoarseCorrelatedEquilibrium u (R / T)
      (timeAvgJointDist (ftrlPrimalCurve u hr 0) (continuous_ftrlPrimalCurve u hr 0)
        (ftrlPrimalCurve_mem_strategySpace u hr 0) hT) := by
  let x := ftrlPrimalCurve u hr 0; have hx := continuous_ftrlPrimalCurve u hr 0
  let μ := timeAvgJointDist x hx (ftrlPrimalCurve_mem_strategySpace u hr 0) hT
  rw [GameTheory.isEpsCoarseCorrelatedEquilibrium_iff]; intro i b; obtain ⟨_, _, _, hd, hri⟩ := hr i
  have havg (f : (∀ j, A j) → ℝ) : ∑ a : ∀ j, A j, μ.weights a * f a =
      T⁻¹ * ∫ t in (0 : ℝ)..T, ∑ a : ∀ j, A j, (∏ j, x t j (a j)) * f a := by
    simp only [μ, timeAvgJointDist, Finsupp.equivFunOnFinite_symm_apply_apply, mul_assoc,
      ← Finset.mul_sum]; congr 1; simp_rw [← intervalIntegral.integral_mul_const]
    exact (intervalIntegral_finsetSum fun a _ ↦ ((continuous_finsetProd _ fun j _ ↦
      ((PiLp.continuous_apply 2 _ (a j)).comp (PiLp.continuous_apply 2 _ j)).comp
        hx).intervalIntegrable 0 T).mul_const _).symm
  have hdev : ∑ a : ∀ j, A j, μ.weights a * u i (Function.update a i b) = T⁻¹ * ∫ t in (0 : ℝ)..T,
      mixedPayoffVec u i (WithLp.toLp 2 (Function.update (x t).ofLp i (pureVec b))) := by
    rw [havg]; congr 1; exact intervalIntegral.integral_congr fun t _ ↦
      sum_prod_mul_update_eq_mixedPayoffVec u (ftrlPrimalCurve_mem_strategySpace u hr 0 t) i b
  have hcur : ∑ a : ∀ j, A j, μ.weights a * u i a =
      T⁻¹ * ∫ t in (0 : ℝ)..T, mixedPayoffVec u i (x t) := by
    rw [havg]; congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [mixedPayoffVec_def, GameTheory.multilinearPayoff_apply]
  have hreg : (∫ t in (0 : ℝ)..T, mixedPayoffVec u i
      (WithLp.toLp 2 (Function.update (x t).ofLp i (pureVec b)))) -
      ∫ t in (0 : ℝ)..T, mixedPayoffVec u i (x t) ≤ R := by
    rw [← intervalIntegral.integral_sub
      (by simp_rw [mixedPayoffVec_update_eq_inner]; exact (((continuous_playerPayoffField u i).comp
        hx).inner continuous_const).intervalIntegrable 0 T)
      (by simp_rw [mixedPayoffVec_eq_inner_payoffField]
          exact (((continuous_playerPayoffField u i).comp hx).inner
            ((playerProjCLM A i).continuous.comp hx)).intervalIntegrable 0 T)]
    simp_rw [mixedPayoffVec_update_eq_inner, mixedPayoffVec_eq_inner_payoffField, ← inner_sub_right]
    have hle := integral_inner_ftrl_le u hr 0 i (pureVec_mem_simplexSet b) T
    have himg := (simplexSet_isCompact (A i)).image_of_continuousOn hri.continuousOn
    rw [fenchCoupling_eq_sub_mirrorMap hd hri] at hle
    simp only [PiLp.zero_apply, inner_zero_left, zero_sub, sub_neg_eq_add] at hle
    linarith [hR i, le_csSup himg.bddAbove ⟨pureVec b, pureVec_mem_simplexSet b, rfl⟩,
      csInf_le himg.bddBelow ⟨_, mirrorMap_mem hd hri 0, rfl⟩]
  rw [hdev, hcur]; have hbound := mul_le_mul_of_nonneg_left hreg (inv_nonneg.mpr hT.le)
  linarith [show T⁻¹ * R = R / T by ring]

/-- Witness showing `y₀ = 0` is necessary for the `max h - min h` regret bound (`thm:reg-cont`). -/
theorem exists_yInit_playerRegretCont_ftrl_gt_range :
    ∃ (u : Fin 1 → (∀ _ : Fin 1, Fin 2) → ℝ)
      (h : ∀ _ : Fin 1, EuclideanSpace ℝ (Fin 2) → ℝ) (hr : IsRegularizerProfile h)
      (y₀ : StrategyAmbient (fun _ : Fin 1 ↦ Fin 2)) (T : ℝ),
      sSup (h 0 '' simplexSet (Fin 2)) - sInf (h 0 '' simplexSet (Fin 2)) <
        playerRegretCont u (ftrlPrimalCurve u hr y₀) 0 T := by
  let u : Fin 1 → (∀ _ : Fin 1, Fin 2) → ℝ := fun _ a ↦ if a 0 = 0 then 1 else 0
  let h : ∀ _ : Fin 1, EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hr0 : ∀ i, IsRegularizer (simplexSet (Fin 2)) norm 1 (h i) := fun _ ↦ by
    refine ⟨simplexSet_nonempty _, simplexSet_isClosed _, simplexSet_convex _, by fun_prop, one_pos,
      ?_⟩
    rw [TauCeti.isStronglyConvexWrt_norm_iff, strongConvexOn_iff_convex]
    convert convexOn_const (0 : ℝ) (simplexSet_convex (Fin 2)) using 2; simp [h]
  let hr : IsRegularizerProfile h := fun i ↦ ⟨norm, norm, 1, TauCeti.isDualNormPair_norm, hr0 i⟩
  let y₀ : StrategyAmbient (fun _ : Fin 1 ↦ Fin 2) :=
    WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![0, (10 : ℝ)]
  let v0 : StrategyAmbient (fun _ : Fin 1 ↦ Fin 2) :=
    WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![1, (0 : ℝ)]
  refine ⟨u, h, hr, y₀, 2, ?_⟩
  have hv (z) : playerPayoffField u 0 z = WithLp.toLp 2 ![1, (0 : ℝ)] := by
    ext b; rw [playerPayoffField_apply_eq_sum]; fin_cases b
    · rw [Finset.sum_eq_single (fun _ ↦ 0)]; · simp [u]
      · exact fun a ha hne ↦
          absurd (funext fun j ↦ by fin_cases j; exact (Finset.mem_filter.mp ha).2) hne
      · intro h; simp at h
    · exact Finset.sum_eq_zero fun a ha ↦ by simp [u, (Finset.mem_filter.mp ha).2]
  let y : ℝ → StrategyAmbient (fun _ : Fin 1 ↦ Fin 2) := fun t ↦ y₀ + t • v0
  have hy_flow (t) : ftrlDualFlow u hr t y₀ = y t := by
    have hyd (s) : HasDerivAt y (dualField u h (y s)) s := by
      rw [show dualField u h (y s) = v0 by ext i b; fin_cases i; exact congrArg (· b) (hv _)]
      exact ((hasDerivAt_const s y₀).add ((hasDerivAt_id s).smul_const v0)).congr_deriv (by simp)
    simpa [y] using (eq_ftrlDualFlow_of_hasDerivAt u hr hyd t).symm
  have hQ_t : ∀ t ∈ Set.Icc (0 : ℝ) 2, ftrlPrimalCurve u hr y₀ t 0 = pureVec 1 := fun t ht ↦ by
    rw [ftrlPrimalCurve, jointMirrorMap_apply, hy_flow t]
    symm; rw [eq_mirrorMap_iff TauCeti.isDualNormPair_norm (hr0 0)]
    refine ⟨pureVec_mem_simplexSet 1, fun z hz ↦ ?_⟩
    have hz1 : z 0 + z 1 = 1 := by simpa [Fin.sum_univ_two] using hz.2
    simp only [h, PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, y, y₀, v0,
      pureVec_apply, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; nlinarith [ht.1, ht.2, hz.1 0, hz.1 1, sq_nonneg (z 0 - 1)]
  have hreg_ge : (2 : ℝ) ≤ playerRegretCont u (ftrlPrimalCurve u hr y₀) 0 2 := by
    rw [playerRegretCont_eq_sSup_inner]
    have hmem := le_csSup ⟨_, playerRegretCont_ftrl_bdd u hr y₀ 0 2⟩
      ⟨⟨pureVec 0, pureVec_mem_simplexSet 0⟩, rfl⟩
    have heq2 : ∫ t in (0 : ℝ)..2, ⟪playerPayoffField u 0 (ftrlPrimalCurve u hr y₀ t),
        pureVec 0 - ftrlPrimalCurve u hr y₀ t 0⟫_ℝ = 2 := by
      calc _ = ∫ _t in (0 : ℝ)..2, (1 : ℝ) := intervalIntegral.integral_congr fun t ht ↦ by
            rw [uIcc_of_le (by norm_num)] at ht; rw [hv, hQ_t t ht, PiLp.inner_apply]
            simp [Fin.sum_univ_two, pureVec_apply, RCLike.inner_apply]
        _ = 2 := by simp
    linarith
  have hup : sSup (h 0 '' simplexSet (Fin 2)) ≤ 1 := csSup_le ⟨_, ⟨pureVec 0,
    pureVec_mem_simplexSet 0, rfl⟩⟩ fun _ ⟨x, hx, hx_eq⟩ ↦ by
    have : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2
    rw [← hx_eq]; simp only [h, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
      sq_abs]; nlinarith [hx.1 0, hx.1 1]
  have hlo : 0 ≤ sInf (h 0 '' simplexSet (Fin 2)) := le_csInf ⟨_, ⟨pureVec 0,
    pureVec_mem_simplexSet 0, rfl⟩⟩ fun _ ⟨x, _, hx⟩ ↦ hx ▸ by dsimp [h]; positivity
  linarith
end ContinuousRegretBound

section ConstantOfMotion
variable {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]

/-- Weighted Fenchel coupling energy `H(y) = ∑ i, m_i * F_i(q_i, y_i)` (`eq:constant-fenchel`). -/
@[expose] def weightedFenchelEnergy (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (m : ι → ℝ) (q y : StrategyAmbient A) : ℝ :=
  ∑ i : ι, m i * fenchCoupling (h i) (simplexSet (A i)) (q i) (y i)
theorem hasDerivAt_weightedFenchelEnergy [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ}
    (hr : IsRegularizerProfile h) (m : ι → ℝ) (q y₀ : StrategyAmbient A) (t : ℝ) :
    HasDerivAt (fun s ↦ weightedFenchelEnergy h m q (ftrlDualFlow u hr s y₀))
      (∑ i : ι, m i * ⟪playerPayoffField u i (ftrlPrimalCurve u hr y₀ t),
        ftrlPrimalCurve u hr y₀ t i - q i⟫_ℝ) t :=
  HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_fenchCoupling_ftrl u hr y₀ i (q i) t).const_mul (m i)

theorem simplexInt_subset_intrinsicInterior (α : Type*) [Fintype α] :
    simplexInt α ⊆ intrinsicInterior ℝ (simplexSet α) := fun x hx ↦ by
  have hne : Nonempty α := by
    by_contra h; have hs := hx.1.2
    rw [Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h), Finset.sum_empty] at hs
    exact zero_ne_one hs
  let r := Finset.univ.inf' Finset.univ_nonempty (fun a ↦ x a)
  let S := AffineSubspace.mk' x (Convex.simplexTangent α)
  have hspan : affineSpan ℝ (simplexSet α) ≤ S := affineSpan_le.mpr fun y hy ↦ by
    simp [S, Convex.mem_simplexTangent_iff, hy.2, hx.1.2]
  refine mem_intrinsicInterior.mpr ⟨⟨x, subset_affineSpan ℝ _ hx.1⟩, mem_interior_iff_mem_nhds.mpr
    (mem_nhds_iff.mpr ⟨Metric.ball ⟨x, subset_affineSpan ℝ _ hx.1⟩ r, fun z hz ↦ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self
        ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun a _ ↦ hx.2 a)⟩), rfl⟩
  have hzS : ∑ a : α, ((z : EuclideanSpace ℝ α) a - x a) = 0 := by
    simpa [S, Convex.mem_simplexTangent_iff] using hspan z.2
  refine ⟨fun a ↦ ?_, by rw [Finset.sum_sub_distrib, hx.1.2, sub_eq_zero] at hzS; exact hzS⟩
  have hd : ‖(z : EuclideanSpace ℝ α) - x‖ < r := by simpa [Subtype.dist_eq, dist_eq_norm] using hz
  have hc : |(z : EuclideanSpace ℝ α) a - x a| ≤ ‖(z : EuclideanSpace ℝ α) - x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((z : EuclideanSpace ℝ α) - x) a
  linarith [(neg_le_abs _).trans (hc.trans hd.le), Finset.inf'_le (fun c ↦ x c) (Finset.mem_univ a)]

/-- **Constant of motion iff strategic center** (`App-Continuous.tex:108-130`). -/
theorem weightedFenchelEnergy_const_iff_isStrategicCenter [DecidableEq ι] [∀ i, DecidableEq (A i)]
    [∀ i, Nonempty (A i)] (u : ι → (∀ j, A j) → ℝ) {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ}
    (hr : IsRegularizerProfile h) {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {q : StrategyAmbient A} (hq : q ∈ strategySpaceInt A) :
    (∀ y₀ : StrategyAmbient A, ∀ t : ℝ,
      weightedFenchelEnergy h m q (ftrlDualFlow u hr t y₀) = weightedFenchelEnergy h m q y₀) ↔
      IsStrategicCenter u m q := by
  constructor
  · intro hconst; refine ⟨hm, hq, fun x hx ↦ ?_⟩
    have hrange (y₀ : StrategyAmbient A) : ∑ i : ι, m i * ⟪playerPayoffField u i
        (jointMirrorMap h y₀), jointMirrorMap h y₀ i - q i⟫_ℝ = 0 := by
      have hd := hasDerivAt_weightedFenchelEnergy u hr m q y₀ 0
      rw [ftrlPrimalCurve, ftrlDualFlow_zero] at hd
      exact hd.unique ((hasDerivAt_const 0 _).congr_of_eventuallyEq
        (Eventually.of_forall (hconst y₀)))
    have hint : ∀ z ∈ strategySpaceInt A,
        ∑ i : ι, m i * ⟪playerPayoffField u i z, z i - q i⟫_ℝ = 0 := fun z hz ↦ by
      have hy (i : ι) : ∃ y_i, mirrorMap (h i) (simplexSet (A i)) y_i = z i :=
        let ⟨_, _, _, hd, hri⟩ := hr i
        intrinsicInterior_subset_range_mirrorMap hd hri
          (simplexInt_subset_intrinsicInterior _ (hz i))
      choose y_i hy_i using hy
      have heq : jointMirrorMap h (WithLp.toLp 2 y_i) = z := by
        ext i a; change mirrorMap (h i) (simplexSet (A i)) (y_i i) a = z i a; rw [hy_i i]
      simpa [heq] using hrange (WithLp.toLp 2 y_i)
    have hseq : ∀ i, ∃ s_i : ℕ → EuclideanSpace ℝ (A i),
        (∀ n, s_i n ∈ simplexInt (A i)) ∧ Tendsto s_i atTop (𝓝 (x i)) := fun i ↦ by
      have hx' : x i ∈ Convex.probSimplex (A i) := by rw [Convex.mem_probSimplex_iff]; exact hx i
      rw [← Convex.closure_probSimplexInt_eq_probSimplex] at hx'
      refine mem_closure_iff_seq_limit.mp ?_
      convert hx' using 2; ext z; rw [Convex.mem_probSimplexInt_iff, mem_simplexInt_iff,
        Convex.mem_probSimplex_iff, mem_simplexSet_iff]
    choose s_i hs_mem hs_lim using hseq
    have hs_tend : Tendsto (fun n ↦ WithLp.toLp 2 fun i ↦ s_i i n) atTop (𝓝 x) := by
      have ht := (PiLp.continuous_toLp 2 (fun i ↦ EuclideanSpace ℝ (A i))).continuousAt.tendsto.comp
        (tendsto_pi_nhds.mpr hs_lim)
      convert ht using 1; ext i a; rfl
    have hcont : Continuous fun z : StrategyAmbient A ↦
        ∑ i : ι, m i * ⟪playerPayoffField u i z, z i - q i⟫_ℝ := continuous_finsetSum _ fun i _ ↦
      continuous_const.mul ((continuous_playerPayoffField u i).inner
        ((playerProjCLM A i).continuous.sub continuous_const))
    exact tendsto_nhds_unique ((hcont.continuousAt.tendsto.comp hs_tend).congr
      fun n ↦ hint _ fun i ↦ hs_mem i n) tendsto_const_nhds
  · intro ⟨_, _, hcenter⟩ y₀ t
    have hd0 : ∀ s : ℝ, HasDerivAt
        (fun r ↦ weightedFenchelEnergy h m q (ftrlDualFlow u hr r y₀)) 0 s := fun s ↦ by
      have hd := hasDerivAt_weightedFenchelEnergy u hr m q y₀ s
      rwa [hcenter _ (ftrlPrimalCurve_mem_strategySpace u hr y₀ s)] at hd
    have hc := is_const_of_deriv_eq_zero (fun s ↦ (hd0 s).differentiableAt)
      (fun s ↦ (hd0 s).deriv) t 0
    rwa [ftrlDualFlow_zero] at hc

theorem fenchCoupling_negEntropy_eq {α : Type*} [Fintype α] [Nonempty α]
    {q : EuclideanSpace ℝ α} (hq : q ∈ simplexInt α) (y : EuclideanSpace ℝ α) :
    fenchCoupling negEntropyVec (simplexSet α) q y =
      ∑ a : α, q a * Real.log (q a / logitMap α y a) := by
  have hconj : conjReg negEntropyVec (simplexSet α) y = Finset.univ.logSumExp y.ofLp := by
    rw [conjReg_eq_sub_mirrorMap (isDualNormPair_l1_lInf α) (isRegularizer_negEntropy α),
      mirrorMap_negEntropy_eq_logitMap, PiLp.inner_apply, negEntropyVec_def]
    simp only [logitMap_apply, RCLike.inner_apply, conj_trivial]
    exact (Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff
      (Finset.isSimplexWeightOn_softmax (Finset.univ_nonempty (α := α)) y.ofLp) y.ofLp).mpr
      (fun _ _ ↦ rfl)
  rw [fenchCoupling_def, negEntropyVec_def, hconj, PiLp.inner_apply]
  have hinner : ∑ a : α, ⟪y a, q a⟫_ℝ = ∑ a : α,
      q a * (Real.log (logitMap α y a) + Finset.univ.logSumExp y.ofLp) :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [RCLike.inner_apply, conj_trivial,
        Finset.eq_log_softmax_add_logSumExp (Finset.univ_nonempty (α := α)) y.ofLp a,
        logitMap_apply, mul_comm]
  rw [hinner]
  calc ∑ a : α, q a * Real.log (q a) + Finset.univ.logSumExp y.ofLp -
        ∑ a : α, q a * (Real.log (logitMap α y a) + Finset.univ.logSumExp y.ofLp)
      = ∑ a : α, (q a * Real.log (q a) - q a * Real.log (logitMap α y a)) := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hq.1.2, one_mul,
            Finset.sum_sub_distrib]; ring
    _ = _ := Finset.sum_congr rfl fun a _ ↦ by
          rw [logitMap_apply, Real.log_div (hq.2 a).ne'
            (Finset.softmax_pos (Finset.univ_nonempty (α := α)) y.ofLp a).ne', mul_sub]

/-- Entropic product constant of motion (`eq:energy-special`, `Body/Dynamics.tex:154-162`). -/
theorem entropicProductInvariant_const_of_isHarmonicWith [DecidableEq ι]
    [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
    {u : ι → (∀ j, A j) → ℝ} {μ : GameMeasure A} (hμ : IsHarmonicWith u μ)
    (y₀ : StrategyAmbient A) (t : ℝ) :
    let x := ftrlPrimalCurve u (isRegularizerProfile_negEntropy (A := A)) y₀
    (∏ i : ι, ∏ a : A i, (x t i a) ^ (μ.weights i a)) =
      ∏ i : ι, ∏ a : A i, (x 0 i a) ^ (μ.weights i a) := by
  intro x; let q := normalizedMeasureVec μ
  have hconst := (weightedFenchelEnergy_const_iff_isStrategicCenter u
    (isRegularizerProfile_negEntropy (A := A)) (fun i ↦ measureMass_pos μ i)
    (normalizedMeasureVec_mem_strategySpaceInt μ)).mpr
    ⟨fun i ↦ measureMass_pos μ i, normalizedMeasureVec_mem_strategySpaceInt μ,
      (harmonic_mixed_iff u μ).mp hμ⟩ y₀ t
  have hsum_eq (s : ℝ) : weightedFenchelEnergy (fun _ ↦ negEntropyVec) (measureMass μ) q
        (ftrlDualFlow u (isRegularizerProfile_negEntropy (A := A)) s y₀) =
      (∑ i : ι, ∑ a : A i, μ.weights i a * Real.log (q i a)) -
        ∑ i : ι, ∑ a : A i, μ.weights i a * Real.log (x s i a) := by
    rw [weightedFenchelEnergy, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fenchCoupling_negEntropy_eq (normalizedMeasureVec_mem_strategySpaceInt μ i),
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hxs : x s i a = logitMap (A i)
        (ftrlDualFlow u (isRegularizerProfile_negEntropy (A := A)) s y₀ i) a := by
      simp [x, ftrlPrimalCurve, mirrorMap_negEntropy_eq_logitMap]
    rw [hxs, logitMap_apply, Real.log_div ((normalizedMeasureVec_mem_strategySpaceInt μ i).2 a).ne'
      (Finset.softmax_pos (Finset.univ_nonempty (α := A i)) _ a).ne', ← mul_assoc]
    have hmq : measureMass μ i * q i a = μ.weights i a := by
      simp [q, normalizedMeasureVec_apply, mul_div_cancel₀ _ (measureMass_pos μ i).ne']
    rw [hmq, mul_sub]
  have h0 : weightedFenchelEnergy (fun _ ↦ negEntropyVec) (measureMass μ) q
      (ftrlDualFlow u (isRegularizerProfile_negEntropy (A := A)) t y₀) =
      weightedFenchelEnergy (fun _ ↦ negEntropyVec) (measureMass μ) q
        (ftrlDualFlow u (isRegularizerProfile_negEntropy (A := A)) 0 y₀) := by
    simpa [ftrlDualFlow_zero] using hconst
  rw [hsum_eq t, hsum_eq 0] at h0
  have hlog : ∑ i : ι, ∑ a : A i, μ.weights i a * Real.log (x t i a) =
      ∑ i : ι, ∑ a : A i, μ.weights i a * Real.log (x 0 i a) := by linarith
  have hexp (s : ℝ) : ∏ i : ι, ∏ a : A i, (x s i a) ^ (μ.weights i a) =
      Real.exp (∑ i : ι, ∑ a : A i, μ.weights i a * Real.log (x s i a)) := by
    rw [Real.exp_sum]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Real.exp_sum]; refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hxs : 0 < x s i a := by
      simp only [x, ftrlPrimalCurve, jointMirrorMap_apply, mirrorMap_negEntropy_eq_logitMap,
        logitMap_apply]; exact Finset.softmax_pos (Finset.univ_nonempty (α := A i)) _ a
    rw [Real.rpow_def_of_pos hxs, mul_comm]
  rw [hexp t, hexp 0, hlog]
end ConstantOfMotion

section DiffSpaceAndBoundedness
/-- **Related vector fields push orbits forward** (`lem:related-vector-fields`). -/
theorem orbit_comp_of_related {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {F : E₁ → E₂} {DF : E₁ → E₁ →L[ℝ] E₂}
    {V₁ : E₁ → E₁} {V₂ : E₂ → E₂} {y : ℝ → E₁} {t : ℝ} (hF : HasFDerivAt F (DF (y t)) (y t))
    (hy : HasDerivAt y (V₁ (y t)) t) (hrel : DF (y t) (V₁ (y t)) = V₂ (F (y t))) :
    HasDerivAt (fun s ↦ F (y s)) (V₂ (F (y t))) t := by rw [← hrel]; exact hF.comp_hasDerivAt t hy

/-- Player `i`'s payoff-difference hyperplane `Z_i ≅ ℝ^{|A_i| - 1}` (`App-Continuous.tex:195`). -/
abbrev DiffHyperplane (α : Type*) (a₀ : α) := EuclideanSpace ℝ {b : α // b ≠ a₀}
/-- Joint payoff-difference space `Z = ∏_i Z_i` realized as `EuclideanSpace ℝ`. -/
abbrev DiffSpace {ι : Type*} (A : ι → Type*) (a₀ : ∀ i, A i) :=
  EuclideanSpace ℝ (Σ i : ι, {b : A i // b ≠ a₀ i})

variable {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]

/-- Canonical surjection `Π : StrategyAmbient A →L[ℝ] DiffSpace A a₀` (`eq:Z-quotient`). -/
@[expose] def piDiffProd [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i) :
    StrategyAmbient A →L[ℝ] DiffSpace A a₀ := LinearMap.toContinuousLinearMap
  { toFun := fun y ↦ WithLp.toLp 2 fun p : Σ i, {b : A i // b ≠ a₀ i} ↦
      y p.1 p.2.1 - y p.1 (a₀ p.1)
    map_add' := fun _ _ ↦ by ext ⟨_, ⟨_, _⟩⟩; simp; ring
    map_smul' := fun _ _ ↦ by ext ⟨_, ⟨_, _⟩⟩; simp; ring }
@[simp] theorem piDiffProd_apply [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i)
    (y : StrategyAmbient A) (i : ι) (b : A i) (hb : b ≠ a₀ i) :
    piDiffProd a₀ y ⟨i, ⟨b, hb⟩⟩ = y i b - y i (a₀ i) := rfl

/-- Canonical right-inverse lift `DiffSpace A a₀ →L[ℝ] StrategyAmbient A` setting `a₀ i` to `0`. -/
@[expose] def coeDiff [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i) :
    DiffSpace A a₀ →L[ℝ] StrategyAmbient A := LinearMap.toContinuousLinearMap
  { toFun := fun z ↦ WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun a : A i ↦
      if h : a = a₀ i then 0 else z ⟨i, ⟨a, h⟩⟩
    map_add' := fun _ _ ↦ by ext _ _; dsimp; split_ifs <;> simp
    map_smul' := fun _ _ ↦ by ext _ _; dsimp; split_ifs <;> simp }
@[simp] theorem coeDiff_apply [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i) (z : DiffSpace A a₀)
    (i : ι) (a : A i) : coeDiff a₀ z i a = if h : a = a₀ i then 0 else z ⟨i, ⟨a, h⟩⟩ := rfl
@[simp] theorem piDiffProd_coeDiff [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i)
    (z : DiffSpace A a₀) : piDiffProd a₀ (coeDiff a₀ z) = z := by ext ⟨i, ⟨b, hb⟩⟩; simp [hb]
theorem coeDiff_piDiffProd_eq_add_const [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i)
    (y : StrategyAmbient A) (i : ι) (a : A i) :
    coeDiff a₀ (piDiffProd a₀ y) i a = y i a - y i (a₀ i) := by
  rw [coeDiff_apply]; split_ifs with h <;> simp [h]

theorem piDiffProd_eq_iff [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i) (y y' : StrategyAmbient A) :
    piDiffProd a₀ y = piDiffProd a₀ y' ↔ ∀ i, ∃ c : ℝ, ∀ a : A i, y' i a = y i a + c := by
  refine ⟨fun h i ↦ ⟨y' i (a₀ i) - y i (a₀ i), fun a ↦ ?_⟩, fun h ↦ ?_⟩
  · by_cases ha : a = a₀ i; · subst ha; ring
    have hc := congrArg (fun z : DiffSpace A a₀ ↦ z ⟨i, ⟨a, ha⟩⟩) h
    simp only [piDiffProd_apply] at hc; linarith
  · ext ⟨i, ⟨b, hb⟩⟩; obtain ⟨c, hc⟩ := h i; simp only [piDiffProd_apply, hc]; ring

/-- Adding a constant vector preserves `mirrorMap` (`lem:Q-invarianti-PI-fibers`). -/
theorem mirrorMap_add_const_eq {α : Type*} [Fintype α] {p d h : EuclideanSpace ℝ α → ℝ} {K : ℝ}
    (hd : TauCeti.IsDualNormPair p d) (hr : IsRegularizer (simplexSet α) p K h)
    (y : EuclideanSpace ℝ α) (c : ℝ) :
    mirrorMap h (simplexSet α) (WithLp.toLp 2 (fun a ↦ y a + c)) =
      mirrorMap h (simplexSet α) y := by
  symm; rw [eq_mirrorMap_iff hd hr]; refine ⟨mirrorMap_mem hd hr y, fun z hz ↦ ?_⟩
  have hmax := mirrorMap_isMaxOn hd hr y hz; rw [Set.mem_ofPred_eq] at hmax
  have hdot (w : EuclideanSpace ℝ α) (hw : w ∈ simplexSet α) :
      ⟪WithLp.toLp 2 (fun a ↦ y a + c), w⟫_ℝ = ⟪y, w⟫_ℝ + c := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_add, Finset.sum_add_distrib]
    congr 1; simp [← Finset.sum_mul, hw.2]
  linarith [hdot z hz, hdot _ (mirrorMap_mem hd hr y)]

/-- Effective mirror map `Q̂ : DiffSpace A a₀ → StrategyAmbient A` (`eq:effective-mirror`). -/
@[expose] def effMirrorProd [∀ i, DecidableEq (A i)] (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (a₀ : ∀ i, A i) (z : DiffSpace A a₀) : StrategyAmbient A := jointMirrorMap h (coeDiff a₀ z)
@[simp] theorem effMirrorProd_apply [∀ i, DecidableEq (A i)] (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (a₀ : ∀ i, A i) (z : DiffSpace A a₀) (i : ι) :
    effMirrorProd h a₀ z i = mirrorMap (h i) (simplexSet (A i)) (coeDiff a₀ z i) := rfl
@[simp] theorem effMirrorProd_piDiffProd [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i)
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} (hr : IsRegularizerProfile h) (y : StrategyAmbient A) :
    effMirrorProd h a₀ (piDiffProd a₀ y) = jointMirrorMap h y := by
  ext i a; obtain ⟨_, _, _, hd, hri⟩ := hr i
  have hvec : coeDiff a₀ (piDiffProd a₀ y) i = WithLp.toLp 2 (fun b ↦ y i b + (-y i (a₀ i))) := by
    ext b; rw [coeDiff_piDiffProd_eq_add_const]; simp [sub_eq_add_neg]
  rw [effMirrorProd_apply, hvec, mirrorMap_add_const_eq hd hri]; rfl
theorem effMirrorProd_mem_strategySpace [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i)
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} (hr : IsRegularizerProfile h) (z : DiffSpace A a₀) :
    effMirrorProd h a₀ z ∈ strategySpace A := jointMirrorMap_mem_strategySpace hr _
theorem exists_lipschitzWith_effMirrorProd [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i)
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} (hr : IsRegularizerProfile h) :
    ∃ L : ℝ≥0, LipschitzWith L (effMirrorProd h a₀) :=
  let ⟨L, hL⟩ := exists_lipschitzWith_jointMirrorMap hr
  ⟨L * ‖coeDiff a₀‖₊, hL.comp (coeDiff a₀).lipschitzWith⟩
@[fun_prop] theorem continuous_effMirrorProd [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i)
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} (hr : IsRegularizerProfile h) :
    Continuous (effMirrorProd h a₀) :=
  (exists_lipschitzWith_effMirrorProd a₀ hr).choose_spec.continuous

section
variable [DecidableEq ι] [∀ i, DecidableEq (A i)]
/-- Reduced FTRL vector field `W = Π ∘ v ∘ Q̂` on `DiffSpace A a₀` (`eq:Zdyn`). -/
@[expose] def diffVectorField (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (a₀ : ∀ i, A i) (z : DiffSpace A a₀) : DiffSpace A a₀ :=
  piDiffProd a₀ (payoffField u (effMirrorProd h a₀ z))
@[simp] theorem diffVectorField_apply (u : ι → (∀ j, A j) → ℝ)
    (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ) (a₀ : ∀ i, A i) (z : DiffSpace A a₀)
    (i : ι) (b : A i) (hb : b ≠ a₀ i) : diffVectorField u h a₀ z ⟨i, ⟨b, hb⟩⟩ =
      playerPayoffField u i (effMirrorProd h a₀ z) b -
        playerPayoffField u i (effMirrorProd h a₀ z) (a₀ i) := rfl
theorem playerPayoffField_eq_of_eq_ne (u : ι → (∀ j, A j) → ℝ) (i : ι)
    {x x' : StrategyAmbient A} (hxx' : ∀ j, j ≠ i → x j = x' j) :
    playerPayoffField u i x = playerPayoffField u i x' := by
  ext b; simp only [playerPayoffField_apply_eq_sum]
  exact Finset.sum_congr rfl fun a _ ↦ congrArg (· * u i a)
    (Finset.prod_congr rfl fun j hj ↦ by rw [hxx' j (Finset.ne_of_mem_erase hj)])
theorem exists_lipschitzWith_diffVectorField (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} (hr : IsRegularizerProfile h) :
    ∃ L : ℝ≥0, LipschitzWith L (diffVectorField u h a₀) :=
  let ⟨Ld, hLd⟩ := exists_lipschitzWith_dualField u hr
  ⟨‖piDiffProd a₀‖₊ * (Ld * ‖coeDiff a₀‖₊),
    (piDiffProd a₀).lipschitzWith.comp (hLd.comp (coeDiff a₀).lipschitzWith)⟩

/-- Global flow `Ψ` of `diffVectorField u h a₀` on `DiffSpace A a₀` (`eq:Z-dynamical-system`). -/
def diffFlow (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i) {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ}
    (hr : IsRegularizerProfile h) : Flow ℝ (DiffSpace A a₀) := TauCeti.flowOfLipschitz
  (diffVectorField u h a₀) (Classical.choose_spec (exists_lipschitzWith_diffVectorField u a₀ hr))
@[simp] theorem diffFlow_zero (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} (hr : IsRegularizerProfile h) (z₀ : DiffSpace A a₀) :
    diffFlow u a₀ hr 0 z₀ = z₀ := (diffFlow u a₀ hr).map_zero_apply z₀
theorem hasDerivAt_diffFlow (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} (hr : IsRegularizerProfile h) (z₀ : DiffSpace A a₀)
    (t : ℝ) : HasDerivAt (fun s ↦ diffFlow u a₀ hr s z₀)
      (diffVectorField u h a₀ (diffFlow u a₀ hr t z₀)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz _ z₀ t
theorem eq_diffFlow_of_hasDerivAt (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} (hr : IsRegularizerProfile h) {z : ℝ → DiffSpace A a₀}
    (hz : ∀ t : ℝ, HasDerivAt z (diffVectorField u h a₀ (z t)) t) (t : ℝ) :
    z t = diffFlow u a₀ hr t (z 0) := TauCeti.eq_flowOfLipschitz _ hz t

/-- Reduced dynamical system theorem (`eq:Z-dynamical-system`, `App-Continuous.tex:233-267`). -/
theorem piDiffProd_ftrlDualFlow_eq_diffFlow (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} (hr : IsRegularizerProfile h) (y₀ : StrategyAmbient A)
    (t : ℝ) : piDiffProd a₀ (ftrlDualFlow u hr t y₀) = diffFlow u a₀ hr t (piDiffProd a₀ y₀) := by
  have hd (s : ℝ) : HasDerivAt (fun r ↦ piDiffProd a₀ (ftrlDualFlow u hr r y₀))
      (diffVectorField u h a₀ (piDiffProd a₀ (ftrlDualFlow u hr s y₀))) s := by
    refine orbit_comp_of_related (DF := fun _ ↦ piDiffProd a₀) (V₁ := dualField u h)
      (V₂ := diffVectorField u h a₀) (piDiffProd a₀).hasFDerivAt
      (hasDerivAt_ftrlDualFlow u hr y₀ s) ?_
    change piDiffProd a₀ (payoffField u (ftrlPrimalCurve u hr y₀ s)) =
      piDiffProd a₀ (payoffField u (effMirrorProd h a₀ (piDiffProd a₀ (ftrlDualFlow u hr s y₀))))
    rw [effMirrorProd_piDiffProd a₀ hr]; rfl
  simpa only [ftrlDualFlow_zero] using eq_diffFlow_of_hasDerivAt u a₀ hr hd t

theorem ftrlPrimalCurve_eq_effMirrorProd_diffFlow (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} (hr : IsRegularizerProfile h) (y₀ : StrategyAmbient A)
    (t : ℝ) : ftrlPrimalCurve u hr y₀ t =
      effMirrorProd h a₀ (diffFlow u a₀ hr t (piDiffProd a₀ y₀)) := by
  rw [← piDiffProd_ftrlDualFlow_eq_diffFlow u a₀ hr y₀ t, effMirrorProd_piDiffProd a₀ hr]; rfl
end

/-- Pointwise bound on score differences from bounded Fenchel conjugate gap
(`lem:bounded-score-differences`). -/
theorem abs_sub_le_of_conjReg_sub_inner_le {α : Type*} [Fintype α]
    {p d h : EuclideanSpace ℝ α → ℝ} {K : ℝ} (hd : TauCeti.IsDualNormPair p d)
    (hr : IsRegularizer (simplexSet α) p K h) {q : EuclideanSpace ℝ α} (hq : q ∈ simplexInt α)
    {C : ℝ} {y : EuclideanSpace ℝ α} (hbdd : conjReg h (simplexSet α) y - ⟪y, q⟫_ℝ ≤ C)
    (a b : α) :
    let δ : ℝ := Finset.univ.inf' ⟨a, Finset.mem_univ a⟩ (fun c ↦ q c)
    |y a - y b| ≤ (2 / δ) * (C + sSup (h '' simplexSet α)) := by
  intro δ
  classical
  have hδ : 0 < δ := (Finset.lt_inf'_iff ⟨a, Finset.mem_univ a⟩).mpr fun c _ ↦ hq.2 c
  have himg := (simplexSet_isCompact α).image_of_continuousOn hr.continuousOn
  have hdiff (c e : α) : y c - y e ≤ (2 / δ) * (C + sSup (h '' simplexSet α)) := by
    by_cases hce : c = e
    · subst hce; rw [sub_self]; have h0 := sub_le_conjReg hd hr hq.1 y
      have hle := le_csSup himg.bddAbove ⟨q, hq.1, rfl⟩
      exact mul_nonneg (div_nonneg two_pos.le hδ.le) (by linarith)
    · let x' : EuclideanSpace ℝ α := q + (δ / 2) • pureVec c - (δ / 2) • pureVec e
      have hx' : x' ∈ simplexSet α := ⟨fun k ↦ by
        have hδ_le : δ ≤ q e := Finset.inf'_le _ (Finset.mem_univ e)
        simp only [x', PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pureVec_apply]
        by_cases hkc : k = c <;> by_cases hke : k = e
        · exact False.elim (hce (hkc.symm.trans hke))
        · subst hkc; simp only [ite_true, hke, ite_false]; linarith [hq.2 k, hδ]
        · subst hke; simp only [hkc, ite_false, ite_true]; linarith
        · simp only [hkc, hke, ite_false]; linarith [hq.2 k],
        by simp only [x', PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hq.1.2,
          (pureVec_mem_simplexSet c).2, (pureVec_mem_simplexSet e).2]; ring⟩
      have hpure (w : α) : ⟪y, pureVec w⟫_ℝ = y w := by
        rw [PiLp.inner_apply, Finset.sum_eq_single w] <;>
          simp +contextual [pureVec_apply, RCLike.inner_apply]
      have hdot : ⟪y, x'⟫_ℝ - ⟪y, q⟫_ℝ = (δ / 2) * (y c - y e) := by
        rw [← inner_sub_right, show x' - q = (δ / 2) • pureVec c - (δ / 2) • pureVec e by
          dsimp [x']; abel, inner_sub_right, inner_smul_right, inner_smul_right, hpure c, hpure e]
        ring
      have hsub := sub_le_conjReg hd hr hx' y; have hsup := le_csSup himg.bddAbove ⟨x', hx', rfl⟩
      have hinv := mul_le_mul_of_nonneg_left (show (δ / 2) * (y c - y e) ≤
        C + sSup (h '' simplexSet α) by linarith) (div_nonneg two_pos.le hδ.le)
      rwa [← mul_assoc, show (2 / δ) * (δ / 2) = 1 by field_simp [hδ.ne'], one_mul] at hinv
  exact abs_sub_le_iff.mpr ⟨hdiff a b, hdiff b a⟩

/-- Sequence form of bounded score differences (`lem:bounded-score-differences`). -/
theorem bounded_score_differences_of_bdd_conj_sub {α : Type*} [Fintype α]
    {p d h : EuclideanSpace ℝ α → ℝ} {K : ℝ} (hd : TauCeti.IsDualNormPair p d)
    (hr : IsRegularizer (simplexSet α) p K h) {q : EuclideanSpace ℝ α} (hq : q ∈ simplexInt α)
    {y : ℕ → EuclideanSpace ℝ α} {C : ℝ}
    (hbdd : ∀ n, |conjReg h (simplexSet α) (y n) - ⟪y n, q⟫_ℝ| ≤ C) :
    ∃ M : ℝ, ∀ n (a b : α), |y n a - y n b| ≤ M := by
  classical
  have hne : Nonempty α := by
    by_contra h; have hs := hq.1.2
    rw [Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h), Finset.sum_empty] at hs; simp at hs
  obtain ⟨a₀⟩ := hne
  exact ⟨(2 / Finset.univ.inf' ⟨a₀, Finset.mem_univ a₀⟩ (fun c ↦ q c)) *
    (C + sSup (h '' simplexSet α)), fun n a b ↦
    abs_sub_le_of_conjReg_sub_inner_le hd hr hq ((le_abs_self _).trans (hbdd n)) a b⟩

/-- Boundedness of `diffFlow` orbits when `weightedFenchelEnergy` is constant
(`lem:bounded-score-differences-1`). -/
theorem bounded_diffFlow_of_constant_energy [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i) {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ}
    (hr : IsRegularizerProfile h) {m : ι → ℝ} (hm : ∀ i, 0 < m i) {q : StrategyAmbient A}
    (hq : q ∈ strategySpaceInt A) (hconst : ∀ y₀ : StrategyAmbient A, ∀ t : ℝ,
      weightedFenchelEnergy h m q (ftrlDualFlow u hr t y₀) = weightedFenchelEnergy h m q y₀)
    (z₀ : DiffSpace A a₀) : ∃ R : ℝ, ∀ t : ℝ, ‖diffFlow u a₀ hr t z₀‖ ≤ R := by
  let y₀ := coeDiff a₀ z₀; let E₀ := weightedFenchelEnergy h m q y₀
  let M : ι → ℝ := fun i ↦ (2 / Finset.univ.inf' ⟨a₀ i, Finset.mem_univ (a₀ i)⟩ (fun c ↦ q i c)) *
    ((E₀ / m i - h i (q i)) + sSup (h i '' simplexSet (A i)))
  refine ⟨√(∑ p : Σ i, {b : A i // b ≠ a₀ i}, M p.1 ^ 2), fun t ↦ ?_⟩
  have hflow : diffFlow u a₀ hr t z₀ = piDiffProd a₀ (ftrlDualFlow u hr t y₀) := by
    rw [← piDiffProd_coeDiff a₀ z₀, piDiffProd_ftrlDualFlow_eq_diffFlow]
  have hcoord (p : Σ i, {b : A i // b ≠ a₀ i}) : |diffFlow u a₀ hr t z₀ p| ≤ M p.1 := by
    rcases p with ⟨i, ⟨b, _⟩⟩; obtain ⟨_, _, _, hd, hri⟩ := hr i
    have hsingle := Finset.single_le_sum (f := fun j ↦
        m j * fenchCoupling (h j) (simplexSet (A j)) (q j) (ftrlDualFlow u hr t y₀ j))
      (fun j _ ↦ let ⟨_, _, _, hdj, hrj⟩ := hr j; mul_nonneg (hm j).le
        (fenchCoupling_nonneg hdj hrj (hq j).1 _)) (Finset.mem_univ i)
    rw [← weightedFenchelEnergy, hconst y₀ t] at hsingle
    have hfi : fenchCoupling (h i) (simplexSet (A i)) (q i) (ftrlDualFlow u hr t y₀ i) ≤
        E₀ / m i := (le_div_iff₀ (hm i)).mpr (by linarith)
    rw [fenchCoupling_def] at hfi; rw [hflow, piDiffProd_apply]
    exact abs_sub_le_of_conjReg_sub_inner_le hd hri (hq i) (by linarith) b (a₀ i)
  rw [EuclideanSpace.norm_eq]; exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun p _ ↦ by
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord p) 2)

theorem bounded_diffFlow_of_isStrategicCenter [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i) {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ}
    (hr : IsRegularizerProfile h) {m : ι → ℝ} {q : StrategyAmbient A}
    (hsc : IsStrategicCenter u m q) (z₀ : DiffSpace A a₀) :
    ∃ R : ℝ, ∀ t : ℝ, ‖diffFlow u a₀ hr t z₀‖ ≤ R :=
  have _ : ∀ i, Nonempty (A i) := fun i ↦ ⟨a₀ i⟩
  bounded_diffFlow_of_constant_energy u a₀ hr hsc.1 hsc.2.1
    ((weightedFenchelEnergy_const_iff_isStrategicCenter u hr hsc.1 hsc.2.1).mpr hsc) z₀
end DiffSpaceAndBoundedness

end Papers.arxiv_2412_20203
end
