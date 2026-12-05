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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2409_03188.MASDynamics
public import Papers.arxiv_2409_03188.TBGStability

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient

/-!
# Counterexamples and Refutations for MAS (4.10) (Theorems 4.7 and 4.11)

Formal refutations under standard Lean axioms for the Resource Allocation Problem (RAP)
multi-agent system (4.10) (`\label{A1}`, `pre9.4.tex:538-548`) of `arXiv:2409.03188`:
- `disproof_rap_lyapunov_contraction_ivp`: refutes the multiplicative Lyapunov contraction
  envelope `V(t) ≤ C · V(0)` (`\label{lpjs}`, `pre9.4.tex:733`) on a unique global IVP trajectory.
- `disproof_rap_unstable_for_large_varrho`: constructs an explicit exponentially diverging unique
  global IVP trajectory of MAS (4.10) with unit initial norm `‖x0‖ = 1` on a strongly convex
  `1`-smooth two-agent instance, refuting Theorems 4.7 (`\label{thth1}`, `pre9.4.tex:564-567`) and
  4.11 (`\label{ehn1}`, `pre9.4.tex:940-943`) for all `tp, eps > 0`.
- `disproof_rap_tbg_no_equilibrium_convergence`: constructs an explicit unique global IVP trajectory
  of MAS (4.10) using Example 4.1's arctangent TBG gain for **every** `tp, alpha, varrho > 0`
  (arbitrarily large `alpha` and arbitrarily small `varrho`) on convex `1`-smooth constant cost
  `f_i ≡ 0` with `q = 0`, which fails to converge to any equilibrium (and whose `x`-component
  fails to converge to `0`) despite all hypotheses of Theorems 4.7 and 4.11 holding.
- `disproof_rap_nonconvex_multiple_equilibria`: exhibits two distinct constant stationary
  trajectories separated by distance `π` for a non-convex `1`-smooth cost on `K₂`.
- `rap_disproof_standing_hypotheses_witness`: non-vacuity witness jointly inhabiting the standing
  hypotheses of the refutations.
-/

public section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2409_03188

section RAPDisproofs

private def rapTwoAgentLaplacian : WeightedGraphLaplacian (Fin 2) where
  weight i j := if i = j then 0 else 1
  weight_nonneg i j := by split_ifs <;> norm_num
  weight_symm i j := by fin_cases i <;> fin_cases j <;> rfl
  weight_diag i := by simp

private lemma rapTwoAgentLaplacian_connected :
    ConnectedLaplacianData rapTwoAgentLaplacian.matrix := by
  have hmul : ∀ x : Fin 2 → ℝ,
      (rapTwoAgentLaplacian.matrix *ᵥ x) 0 = x 0 - x 1 ∧
      (rapTwoAgentLaplacian.matrix *ᵥ x) 1 = x 1 - x 0 := fun x ↦ by
    constructor <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rapTwoAgentLaplacian] <;> ring
  have hsymm : rapTwoAgentLaplacian.matrix.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rapTwoAgentLaplacian]
  refine ⟨by decide, hsymm, Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun x ↦ ?_⟩,
    fun x ↦ ?_, ⟨2, 4, by norm_num, by norm_num, fun x hsum ↦ ?_, fun x ↦ ?_⟩⟩
  · simp only [star_trivial, dotProduct, Fin.sum_univ_two, (hmul x).1, (hmul x).2]
    nlinarith [sq_nonneg (x 0 - x 1)]
  · constructor
    · intro h i j
      have h0 : x 0 - x 1 = 0 := by simpa [(hmul x).1] using congrFun h 0
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
    · intro h; ext i; fin_cases i <;> simp [(hmul x).1, (hmul x).2, h 0 1]
  · simp only [Fin.sum_univ_two] at hsum
    simp only [dotProduct, Fin.sum_univ_two, (hmul x).1, (hmul x).2]; nlinarith
  · simp only [dotProduct, Fin.sum_univ_two, (hmul x).1, (hmul x).2]
    nlinarith [sq_nonneg (x 0 + x 1)]

private lemma rapTwoAgentLaplacian_apply (v : Fin 2 → AgentVec 1) :
    graphLapApply rapTwoAgentLaplacian v 0 = v 0 - v 1 ∧
    graphLapApply rapTwoAgentLaplacian v 1 = v 1 - v 0 := by
  constructor <;> simp [Fin.sum_univ_two, rapTwoAgentLaplacian]

private lemma rapScaledNormSq_differentiable (c : ℝ) :
    Differentiable ℝ (fun w : AgentVec 1 ↦ c * ‖w‖ ^ 2) := fun z ↦ by
  have hd := (TauCeti.hasGradientAt_norm_sq_sub (0 : AgentVec 1) z).hasFDerivAt.const_mul c
  simpa [sub_zero] using hd.differentiableAt

private lemma rapHalfNormSq_grad (z : AgentVec 1) :
    gradient (fun w : AgentVec 1 ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) z = z := by
  have hg := ((TauCeti.hasGradientAt_norm_sq_sub (0 : AgentVec 1) z).hasFDerivAt.const_mul
    (1 / 2 : ℝ)).hasGradientAt
  simpa [sub_zero, smul_smul] using hg.gradient

private lemma rapHalfNormSq_isMSmooth :
    IsMSmooth 1 (fun z : AgentVec 1 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) := by
  rw [isMSmooth_iff]
  refine ⟨zero_lt_one, fun z₁ z₂ ↦ ?_, rapScaledNormSq_differentiable (1 / 2)⟩
  rw [rapHalfNormSq_grad z₁, rapHalfNormSq_grad z₂, one_mul]

private lemma rapScaledNormSq_grad (c : ℝ) (z : AgentVec 1) :
    gradient (fun w : AgentVec 1 ↦ c * ‖w‖ ^ 2) z = (2 * c) • z := by
  have hg := ((TauCeti.hasGradientAt_norm_sq_sub (0 : AgentVec 1) z).hasFDerivAt.const_mul
    c).hasGradientAt
  simpa [sub_zero, smul_smul, mul_comm] using hg.gradient

private noncomputable def rapUnitVec : AgentVec 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

private lemma rapUnitVec_apply : rapUnitVec.ofLp 0 = 1 := by simp [rapUnitVec]

private lemma norm_rapUnitVec : ‖rapUnitVec‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [rapUnitVec]

private noncomputable def rapTwoAgentInitState : Fin 2 → AgentVec 1 := fun i ↦
  if i = 0 then EuclideanSpace.single 0 1 else EuclideanSpace.single 0 (-1)

private lemma rapTwoAgentInitState_norm : ‖rapTwoAgentInitState‖ = 1 := by
  have h0 : ‖rapTwoAgentInitState 0‖ = 1 := by
    simp [rapTwoAgentInitState]
  have h1 : ‖rapTwoAgentInitState 1‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [rapTwoAgentInitState]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
  · fin_cases i
    · exact h0.le
    · exact h1.le
  · simpa [h0] using norm_le_pi_norm rapTwoAgentInitState 0

private lemma rapTwoAgentLaplacian_initState (i : Fin 2) :
    graphLapApply rapTwoAgentLaplacian rapTwoAgentInitState i =
      (2 : ℝ) • rapTwoAgentInitState i := by
  fin_cases i
  · change graphLapApply rapTwoAgentLaplacian rapTwoAgentInitState 0 =
      (2 : ℝ) • rapTwoAgentInitState 0
    rw [(rapTwoAgentLaplacian_apply rapTwoAgentInitState).1]
    ext k; fin_cases k; simp [rapTwoAgentInitState]; ring
  · change graphLapApply rapTwoAgentLaplacian rapTwoAgentInitState 1 =
      (2 : ℝ) • rapTwoAgentInitState 1
    rw [(rapTwoAgentLaplacian_apply rapTwoAgentInitState).2]
    ext k; fin_cases k; simp [rapTwoAgentInitState]; ring

private lemma exists_gt_ne_zero_of_hasDerivAt_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {t₀ : ℝ} {d : E}
    (hg : HasDerivAt g d t₀) (hg0 : g t₀ = 0) (hd : d ≠ 0) :
    ∃ t : ℝ, t₀ < t ∧ g t ≠ 0 := by
  by_contra h; push Not at h
  have hzero : HasDerivWithinAt g 0 (Set.Ici t₀) t₀ :=
    (hasDerivWithinAt_const t₀ (Set.Ici t₀) (0 : E)).congr
      (fun t ht ↦ (eq_or_lt_of_le ht).elim (fun h' ↦ h' ▸ hg0) (h t)) hg0
  have h1 : derivWithin g (Set.Ici t₀) t₀ = d :=
    (hg.hasDerivWithinAt (s := Set.Ici t₀)).derivWithin (uniqueDiffWithinAt_Ici t₀)
  have h2 : derivWithin g (Set.Ici t₀) t₀ = 0 :=
    hzero.derivWithin (uniqueDiffWithinAt_Ici t₀)
  exact hd (h1.symm.trans h2)

private lemma graphLapApply_smul_apply {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (W : WeightedGraphLaplacian V) (c : ℝ) (v : V → AgentVec n) (i : V) :
    graphLapApply W (fun j ↦ c • v j) i = c • graphLapApply W v i := by
  simp only [graphLapApply_apply, ← smul_sub, smul_comm _ c, Finset.smul_sum]

/-- Disproof of the Lyapunov contraction inequality `V(t) ≤ C · V(0)` (`\label{lpjs}`,
`pre9.4.tex:733`) on an actual unique global IVP trajectory of MAS (4.10) under all standing
hypotheses (`K₂`, strongly convex `1`-smooth and `(1, 0)`-generalized-smooth quadratic cost
`f_i(z) = (1 / 2) ‖z‖²`, `q = 0`, equilibrium `0`): starting from `(0, 0, z0, -z0)` gives
`V(0) = 0` yet `V(t) > 0` for some `t > 0`, refuting every multiplicative envelope `V(t) ≤ C V(0)`.
-/
theorem disproof_rap_lyapunov_contraction_ivp
    {rho beta gamma varrho : ℝ} {A : ℝ → ℝ}
    (hrho : 0 < rho) (hbeta : 0 < beta) (hgamma : 0 < gamma)
    (hA_cont : ContinuousOn A (Set.Ici 0)) (hA_pos : ∀ t : ℝ, 0 ≤ t → 0 < A t)
    (hvarrho : 0 < varrho) :
    ∃ (W : WeightedGraphLaplacian (Fin 2)) (f : Fin 2 → AgentVec 1 → ℝ)
      (q x0 y0 z0 u0 : Fin 2 → AgentVec 1) (x y z u : ℝ → Fin 2 → AgentVec 1),
      ConnectedLaplacianData W.matrix ∧
      (∀ i : Fin 2, IsMSmooth 1 (f i)) ∧ (∀ i : Fin 2, IsGenSmooth 1 0 (f i)) ∧
      (∀ i : Fin 2, ∀ z : AgentVec 1, f i 0 ≤ f i z) ∧
      IsRAPMASEquilibrium W f q (A 0) varrho 0 0 0 0 ∧
      (x 0 = x0 ∧ y 0 = y0 ∧ z 0 = z0 ∧ u 0 = u0) ∧
      IsRAPMASTrajectory W f q A varrho x y z u ∧
      (∀ x' y' z' u' : ℝ → Fin 2 → AgentVec 1,
        (x' 0 = x0 ∧ y' 0 = y0 ∧ z' 0 = z0 ∧ u' 0 = u0) →
        IsRAPMASTrajectory W f q A varrho x' y' z' u' →
        ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ y' t = y t ∧ z' t = z t ∧ u' t = u t) ∧
      rapLyapunovEnergy rho beta gamma (x 0) (y 0) (z 0) (u 0) = 0 ∧
      (∃ t : ℝ, 0 < t ∧ 0 < rapLyapunovEnergy rho beta gamma (x t) (y t) (z t) (u t)) ∧
      (∀ C : ℝ, ¬ ∀ t : ℝ, 0 ≤ t →
        rapLyapunovEnergy rho beta gamma (x t) (y t) (z t) (u t) ≤
          C * rapLyapunovEnergy rho beta gamma (x 0) (y 0) (z 0) (u 0)) := by
  let f : Fin 2 → AgentVec 1 → ℝ := fun _ z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  have hf : ∀ i : Fin 2, IsMSmooth 1 (f i) := fun _ ↦ rapHalfNormSq_isMSmooth
  have hf_min : ∀ i : Fin 2, ∀ z : AgentVec 1, f i 0 ≤ f i z := fun _ z ↦ by
    dsimp only [f]; rw [norm_zero]; norm_num
  have heq : IsRAPMASEquilibrium rapTwoAgentLaplacian f 0 (A 0) varrho 0 0 0 0 :=
    isRAPMASEquilibrium_iff.mpr fun i ↦ by
      have hgrad0 : gradient (f i) 0 = 0 := rapHalfNormSq_grad 0
      simp [hgrad0]
  let z0 := rapTwoAgentInitState
  obtain ⟨x, y, z, u, hinit, htraj, huniq⟩ := existsUnique_rapMASTrajectory rapTwoAgentLaplacian
    hf 0 hA_cont (fun t ht ↦ (hA_pos t ht).ne') varrho 0 0 z0 (-z0)
  have hV0 : rapLyapunovEnergy rho beta gamma (x 0) (y 0) (z 0) (u 0) = 0 := by
    rw [hinit.1, hinit.2.1, hinit.2.2.1, hinit.2.2.2]
    have hzu : ∀ i : Fin 2, consensusDisagree z0 i + consensusDisagree (-z0) i = 0 := fun i ↦ by
      simp only [consensusDisagree_apply, consensusAvg_apply, Pi.neg_apply,
        Finset.sum_neg_distrib, smul_neg]; abel
    rw [rapLyapunovEnergy_apply]
    simp only [hzu, Pi.zero_apply, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero, mul_zero]
  have hy0_deriv : HasDerivAt (fun s ↦ y s 0) ((2 * varrho) • rapUnitVec) 0 := by
    have hd := (isRAPMASTrajectory_iff.mp htraj 0 le_rfl 0).2.1
    have hLz0 : graphLapApply rapTwoAgentLaplacian z0 0 = (2 : ℝ) • rapUnitVec := by
      rw [(rapTwoAgentLaplacian_apply z0).1]
      ext k; fin_cases k; simp [z0, rapTwoAgentInitState, rapUnitVec]; ring
    have hsc : A 0 * (varrho / A 0 * 2) = 2 * varrho := by field_simp [(hA_pos 0 le_rfl).ne']
    convert hd using 1
    rw [hinit.1, hinit.2.1, hinit.2.2.1, hLz0]
    simp only [graphLapApply_apply, Pi.zero_apply, sub_zero, smul_zero, Finset.sum_const_zero,
      neg_zero, zero_add, smul_smul, hsc]
  have hd_ne : (2 * varrho) • rapUnitVec ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : AgentVec 1 ↦ v.ofLp 0) h0
    simp only [PiLp.smul_apply, rapUnitVec_apply, smul_eq_mul, mul_one, PiLp.zero_apply] at this
    linarith
  obtain ⟨t, ht_pos, hyt_ne⟩ := exists_gt_ne_zero_of_hasDerivAt_ne_zero hy0_deriv
    (by rw [hinit.2.1]; rfl) hd_ne
  have hVt_pos : 0 < rapLyapunovEnergy rho beta gamma (x t) (y t) (z t) (u t) := by
    have hSy_pos : 0 < ∑ i : Fin 2, ‖y t i‖ ^ 2 := by
      rw [Fin.sum_univ_two]; linarith [sq_pos_of_pos (norm_pos_iff.mpr hyt_ne), sq_nonneg ‖y t 1‖]
    have h1 : 0 ≤ ∑ i : Fin 2, ‖x t i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∑ i : Fin 2, ‖consensusDisagree (z t) i + consensusDisagree (u t) i‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h3 : 0 ≤ ∑ i : Fin 2, ‖x t i - y t i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [rapLyapunovEnergy_apply]; nlinarith
  refine ⟨rapTwoAgentLaplacian, f, 0, 0, 0, z0, -z0, x, y, z, u,
    rapTwoAgentLaplacian_connected, hf, fun i ↦ (hf i).isGenSmooth, hf_min, heq, hinit, htraj,
    huniq, hV0, ⟨t, ht_pos, hVt_pos⟩, fun C hC ↦ ?_⟩
  have hle := hC t ht_pos.le; rw [hV0, mul_zero] at hle; linarith

/-- Exponential instability disproof of Theorems 4.7 (`\label{thth1}`, `pre9.4.tex:564-567`) and
4.11 (`\label{ehn1}`, `pre9.4.tex:940-943`): for every positive constant gain `A0 > 0`, taking
`K₂`, the `(2 / 21)`-strongly-convex `1`-smooth quadratic cost `f_i(z) = (1 / 21) ‖z‖²`, `q = 0`,
and coupling `ϱ = 21 A0 > 0` yields an explicit unique global MAS (4.10) trajectory with unit
initial norm `‖x0‖ = 1` that grows exponentially as `‖x(t) - 0‖ = exp(2 A0 t) → +∞`, hence fails
asymptotic convergence to `0` and fails `AchievesPredefinedTimeOpt x 0 tp eps` for all
`tp, eps > 0`. -/
theorem disproof_rap_unstable_for_large_varrho {A0 : ℝ} (hA0 : 0 < A0) :
    ∃ (W : WeightedGraphLaplacian (Fin 2)) (f : Fin 2 → AgentVec 1 → ℝ)
      (q x0 y0 z0 u0 : Fin 2 → AgentVec 1) (varrho : ℝ)
      (x y z u : ℝ → Fin 2 → AgentVec 1),
      ConnectedLaplacianData W.matrix ∧
      0 < varrho ∧
      (∀ i : Fin 2, IsMSmooth 1 (f i)) ∧ (∀ i : Fin 2, IsGenSmooth 1 0 (f i)) ∧
      (∀ i : Fin 2, IsStrongConvexGrad (2 / 21) (f i)) ∧
      (∀ i : Fin 2, ∀ z : AgentVec 1, f i 0 ≤ f i z) ∧ IsRAPKKT f q 0 ∧
      IsRAPMASEquilibrium W f q A0 varrho 0 0 0 0 ∧
      (x 0 = x0 ∧ y 0 = y0 ∧ z 0 = z0 ∧ u 0 = u0) ∧
      ‖x0‖ = 1 ∧
      IsRAPMASTrajectory W f q (fun _ ↦ A0) varrho x y z u ∧
      (∀ x' y' z' u' : ℝ → Fin 2 → AgentVec 1,
        (x' 0 = x0 ∧ y' 0 = y0 ∧ z' 0 = z0 ∧ u' 0 = u0) →
        IsRAPMASTrajectory W f q (fun _ ↦ A0) varrho x' y' z' u' →
        ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ y' t = y t ∧ z' t = z t ∧ u' t = u t) ∧
      Tendsto (fun t ↦ ‖x t - 0‖) atTop atTop ∧
      ¬ Tendsto (fun t ↦ ‖x t - 0‖) atTop (𝓝 0) ∧
      ∀ tp eps : ℝ, 0 < tp → 0 < eps → ¬ AchievesPredefinedTimeOpt x 0 tp eps := by
  let f : Fin 2 → AgentVec 1 → ℝ := fun _ z ↦ (1 / 21 : ℝ) * ‖z‖ ^ 2
  let varrho : ℝ := 21 * A0
  have hvarrho : 0 < varrho := by positivity
  have hgrad : ∀ (i : Fin 2) (w : AgentVec 1), gradient (f i) w = (2 / 21 : ℝ) • w := fun _ w ↦ by
    dsimp only [f]; rw [rapScaledNormSq_grad]; norm_num
  have hf_diff : ∀ i : Fin 2, Differentiable ℝ (f i) :=
    fun _ ↦ rapScaledNormSq_differentiable (1 / 21)
  have hf : ∀ i : Fin 2, IsMSmooth 1 (f i) := fun i ↦ by
    rw [isMSmooth_iff]; refine ⟨zero_lt_one, fun z₁ z₂ ↦ ?_, hf_diff i⟩
    rw [hgrad i z₁, hgrad i z₂, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤
      2 / 21)]
    have hnn := norm_nonneg (z₁ - z₂)
    nlinarith
  have hsc : ∀ i : Fin 2, IsStrongConvexGrad (2 / 21) (f i) := fun i ↦ by
    rw [isStrongConvexGrad_iff]; refine ⟨by norm_num, fun z₁ z₂ ↦ ?_, hf_diff i⟩
    rw [hgrad i z₁, inner_smul_left, RCLike.conj_to_real]
    have hadd := norm_add_sq_real z₁ (z₂ - z₁)
    rw [add_sub_cancel] at hadd
    dsimp only [f]
    linarith
  have hf_min : ∀ i : Fin 2, ∀ z : AgentVec 1, f i 0 ≤ f i z := fun _ z ↦ by
    dsimp only [f]; rw [norm_zero]; norm_num
  have hkkt : IsRAPKKT f 0 0 := by
    rw [isRAPKKT_iff, isRAPFeasible_iff]
    exact ⟨rfl, ⟨0, fun i ↦ by rw [Pi.zero_apply, hgrad i 0, smul_zero, add_zero]⟩,
      fun i ↦ hf_diff i 0⟩
  have heq : IsRAPMASEquilibrium rapTwoAgentLaplacian f 0 A0 varrho 0 0 0 0 :=
    isRAPMASEquilibrium_iff.mpr fun i ↦ by simp [hgrad i 0]
  let x0 : Fin 2 → AgentVec 1 := rapTwoAgentInitState
  let y0 : Fin 2 → AgentVec 1 := (5 : ℝ) • x0
  let z0 : Fin 2 → AgentVec 1 := (1 / 2 : ℝ) • x0
  let u0 : Fin 2 → AgentVec 1 := (4 : ℝ) • x0
  let x : ℝ → Fin 2 → AgentVec 1 := fun t i ↦ Real.exp (2 * A0 * t) • x0 i
  let y : ℝ → Fin 2 → AgentVec 1 := fun t i ↦ Real.exp (2 * A0 * t) • y0 i
  let z : ℝ → Fin 2 → AgentVec 1 := fun t i ↦ Real.exp (2 * A0 * t) • z0 i
  let u : ℝ → Fin 2 → AgentVec 1 := fun t i ↦ Real.exp (2 * A0 * t) • u0 i
  have hinit : x 0 = x0 ∧ y 0 = y0 ∧ z 0 = z0 ∧ u 0 = u0 := by
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;>
      simp [x, y, z, u]
  have hexp_deriv : ∀ (t : ℝ) (v : AgentVec 1),
      HasDerivAt (fun s ↦ Real.exp (2 * A0 * s) • v)
        ((2 * A0 * Real.exp (2 * A0 * t)) • v) t := fun t v ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * A0 * s) (2 * A0) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * A0)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * A0 * s))
        (Real.exp (2 * A0 * t) * (2 * A0)) t := hlin.exp
    convert hexp.smul_const v using 1; ring_nf
  have hdiv : varrho / A0 = 21 := by dsimp only [varrho]; field_simp [hA0.ne']
  have htraj : IsRAPMASTrajectory rapTwoAgentLaplacian f 0 (fun _ ↦ A0) varrho x y z u :=
    isRAPMASTrajectory_iff.mpr fun t _ i ↦ by
      have hLx : graphLapApply rapTwoAgentLaplacian (x t) i =
          (2 * Real.exp (2 * A0 * t)) • x0 i := by
        dsimp only [x]
        rw [graphLapApply_smul_apply, rapTwoAgentLaplacian_initState i, smul_smul]; ring_nf; rfl
      have hLy : graphLapApply rapTwoAgentLaplacian (y t) i =
          (10 * Real.exp (2 * A0 * t)) • x0 i := by
        have hy_eq : y t = fun j ↦ (5 * Real.exp (2 * A0 * t)) • x0 j := funext fun j ↦ by
          dsimp only [y, y0]; simp only [Pi.smul_apply, smul_smul]; ring_nf
        rw [hy_eq, graphLapApply_smul_apply, rapTwoAgentLaplacian_initState i, smul_smul]
        ring_nf; rfl
      have hLz : graphLapApply rapTwoAgentLaplacian (z t) i = Real.exp (2 * A0 * t) • x0 i := by
        have hz_eq : z t = fun j ↦ (Real.exp (2 * A0 * t) * (1 / 2)) • x0 j := funext fun j ↦ by
          dsimp only [z, z0]; simp only [Pi.smul_apply, smul_smul]
        rw [hz_eq, graphLapApply_smul_apply, rapTwoAgentLaplacian_initState i, smul_smul]
        ring_nf; rfl
      have hLu : graphLapApply rapTwoAgentLaplacian (u t) i =
          (8 * Real.exp (2 * A0 * t)) • x0 i := by
        have hu_eq : u t = fun j ↦ (4 * Real.exp (2 * A0 * t)) • x0 j := funext fun j ↦ by
          dsimp only [u, u0]; simp only [Pi.smul_apply, smul_smul]; ring_nf
        rw [hu_eq, graphLapApply_smul_apply, rapTwoAgentLaplacian_initState i, smul_smul]
        ring_nf; rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · convert hexp_deriv t (x0 i) using 1
        dsimp only [x, y, y0]; rw [hgrad i, hdiv]; simp only [Pi.smul_apply]
        module
      · convert hexp_deriv t (y0 i) using 1
        rw [hLy, hLz, hdiv, Pi.zero_apply]; dsimp only [x, y0]; simp only [Pi.smul_apply]
        module
      · convert hexp_deriv t (z0 i) using 1
        rw [hLy, hLz, hLu]; dsimp only [z0]; simp only [Pi.smul_apply]
        module
      · convert hexp_deriv t (u0 i) using 1
        rw [hLy, hLx]; dsimp only [u0]; simp only [Pi.smul_apply]
        module
  obtain ⟨xb, yb, zb, ub, _, _, huniqb⟩ := existsUnique_rapMASTrajectory rapTwoAgentLaplacian
    hf 0 continuousOn_const (fun _ _ ↦ hA0.ne') varrho x0 y0 z0 u0
  have huniq : ∀ x' y' z' u' : ℝ → Fin 2 → AgentVec 1,
      (x' 0 = x0 ∧ y' 0 = y0 ∧ z' 0 = z0 ∧ u' 0 = u0) →
      IsRAPMASTrajectory rapTwoAgentLaplacian f 0 (fun _ ↦ A0) varrho x' y' z' u' →
      ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ y' t = y t ∧ z' t = z t ∧ u' t = u t :=
    fun x' y' z' u' hinit' htraj' t ht ↦ by
      have h1 := huniqb x' y' z' u' hinit' htraj' t ht
      have h2 := huniqb x y z u hinit htraj t ht
      exact ⟨h1.1.trans h2.1.symm, h1.2.1.trans h2.2.1.symm,
        h1.2.2.1.trans h2.2.2.1.symm, h1.2.2.2.trans h2.2.2.2.symm⟩
  have hnorm_eq : ∀ t : ℝ, ‖x t - 0‖ = Real.exp (2 * A0 * t) := fun t ↦ by
    have hxe : x t - 0 = Real.exp (2 * A0 * t) • x0 := by rw [sub_zero]; rfl
    rw [hxe, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), rapTwoAgentInitState_norm, mul_one]
  have htend_top : Tendsto (fun t ↦ ‖x t - 0‖) atTop atTop := by
    simp_rw [hnorm_eq]
    exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * A0))
  have hnot_zero : ¬ Tendsto (fun t ↦ ‖x t - 0‖) atTop (𝓝 0) := fun h0 ↦ by
    have hlt : ∀ᶠ t in atTop, ‖x t - 0‖ < 1 := h0.eventually (Iio_mem_nhds zero_lt_one)
    have hge : ∀ᶠ t in atTop, (1 : ℝ) ≤ ‖x t - 0‖ :=
      htend_top.eventually (eventually_ge_atTop 1)
    obtain ⟨t, ht1, ht2⟩ := (hlt.and hge).exists
    linarith
  refine ⟨rapTwoAgentLaplacian, f, 0, x0, y0, z0, u0, varrho, x, y, z, u,
    rapTwoAgentLaplacian_connected, hvarrho, hf, fun i ↦ (hf i).isGenSmooth, hsc, hf_min, hkkt,
    heq, hinit, rapTwoAgentInitState_norm, htraj, huniq, htend_top, hnot_zero,
    fun tp eps _ _ hopt ↦ hnot_zero (achievesPredefinedTimeOpt_iff.mp hopt).2.2.2⟩

private lemma rapCos_hasFDerivAt (z : AgentVec 1) :
    HasFDerivAt (fun w : AgentVec 1 ↦ Real.cos (w.ofLp 0))
      (InnerProductSpace.toDual ℝ (AgentVec 1) ((-Real.sin (z.ofLp 0)) • rapUnitVec)) z := by
  have hinner : ∀ w : AgentVec 1, inner ℝ rapUnitVec w = w.ofLp 0 := fun w ↦ by
    simp [rapUnitVec, PiLp.inner_apply]
  have hcos : HasDerivAt Real.cos (-Real.sin (z.ofLp 0)) (innerSL ℝ rapUnitVec z) := by
    simpa [innerSL_apply_apply, hinner z] using Real.hasDerivAt_cos (z.ofLp 0)
  have hcomp : HasFDerivAt (fun w ↦ Real.cos (innerSL ℝ rapUnitVec w))
      ((-Real.sin (z.ofLp 0)) • innerSL ℝ rapUnitVec) z :=
    hcos.comp_hasFDerivAt z ((innerSL ℝ rapUnitVec).hasFDerivAt (x := z))
  have hfn : (fun w : AgentVec 1 ↦ Real.cos (innerSL ℝ rapUnitVec w)) =
      (fun w : AgentVec 1 ↦ Real.cos (w.ofLp 0)) := funext fun w ↦ by
    simp [innerSL_apply_apply, hinner w]
  rw [hfn] at hcomp; convert hcomp using 1; ext w
  simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

private lemma rapCos_grad (z : AgentVec 1) :
    gradient (fun w : AgentVec 1 ↦ Real.cos (w.ofLp 0)) z =
      (-Real.sin (z.ofLp 0)) • rapUnitVec := by
  simpa using (rapCos_hasFDerivAt z).hasGradientAt.gradient

private lemma rapCos_isMSmooth :
    IsMSmooth 1 (fun z : AgentVec 1 ↦ Real.cos (z.ofLp 0)) := by
  rw [isMSmooth_iff]
  refine ⟨zero_lt_one, fun z₁ z₂ ↦ ?_, fun z ↦ (rapCos_hasFDerivAt z).differentiableAt⟩
  rw [rapCos_grad z₁, rapCos_grad z₂, ← sub_smul, norm_smul, norm_rapUnitVec, mul_one, one_mul,
    Real.norm_eq_abs]
  have hlip := Real.lipschitzWith_sin.dist_le_mul (z₁.ofLp 0) (z₂.ofLp 0)
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hlip
  have hneg : |-Real.sin (z₁.ofLp 0) - -Real.sin (z₂.ofLp 0)| =
      |Real.sin (z₁.ofLp 0) - Real.sin (z₂.ofLp 0)| := by rw [← abs_neg]; ring_nf
  rw [hneg]
  exact hlip.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z₁ - z₂) 0)

/-- Non-convex multi-equilibrium obstruction for MAS (4.5): for the non-convex
`1`-smooth and `(1, 0)`-generalized-smooth cost `f_i(z) = cos(z₀)` on `K₂` (attaining its global
minimum `-1` at `π e₀`) with `q = 0`, every positive constant gain `A₀ > 0` and coupling `ϱ > 0`
admits two distinct constant stationary RAP trajectories: `x₁ ≡ 0` (a strict local maximizer that
is KKT stationary yet not locally optimal) and `x₂ ≡ (π e₀, -π e₀)` (a global minimizer),
separated by `‖x₁(t) - x₂(t)‖ = π` for all `t ≥ 0`. -/
theorem disproof_rap_nonconvex_multiple_equilibria {A0 varrho : ℝ}
    (hA0 : 0 < A0) (hvarrho : 0 < varrho) :
    ∃ (W : WeightedGraphLaplacian (Fin 2)) (f : Fin 2 → AgentVec 1 → ℝ)
      (q x1Star x2Star y1Star z1Star u1Star y2Star z2Star u2Star : Fin 2 → AgentVec 1)
      (x1 y1 z1 u1 x2 y2 z2 u2 : ℝ → Fin 2 → AgentVec 1),
      ConnectedLaplacianData W.matrix ∧
      (∀ i : Fin 2, IsMSmooth 1 (f i)) ∧ (∀ i : Fin 2, IsGenSmooth 1 0 (f i)) ∧
      (∀ i : Fin 2, ¬ ConvexOn ℝ Set.univ (f i)) ∧
      (∀ i : Fin 2, ∃ z0 : AgentVec 1, ∀ z : AgentVec 1, f i z0 ≤ f i z) ∧
      IsRAPMASEquilibrium W f q A0 varrho x1Star y1Star z1Star u1Star ∧
      IsRAPMASEquilibrium W f q A0 varrho x2Star y2Star z2Star u2Star ∧
      IsRAPMASTrajectory W f q (fun _ ↦ A0) varrho x1 y1 z1 u1 ∧
      IsRAPMASTrajectory W f q (fun _ ↦ A0) varrho x2 y2 z2 u2 ∧
      (∀ t : ℝ, x1 t = x1Star) ∧ (∀ t : ℝ, x2 t = x2Star) ∧
      IsRAPKKT f q x1Star ∧ ¬ IsRAPLocalOptimal f q x1Star ∧
      IsRAPOptimal f q x2Star ∧ (∀ t : ℝ, 0 ≤ t → ‖x1 t - x2 t‖ = Real.pi) := by
  let f : Fin 2 → AgentVec 1 → ℝ := fun _ z ↦ Real.cos (z.ofLp 0)
  have hf : ∀ i : Fin 2, IsMSmooth 1 (f i) := fun _ ↦ rapCos_isMSmooth
  have hf_nc : ∀ i : Fin 2, ¬ ConvexOn ℝ Set.univ (f i) := fun _ hconv ↦ by
    have hmid := hconv.2 (Set.mem_univ (Real.pi • rapUnitVec))
      (Set.mem_univ ((-Real.pi) • rapUnitVec)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hcomb : (1 / 2 : ℝ) • (Real.pi • rapUnitVec) +
        (1 / 2 : ℝ) • ((-Real.pi) • rapUnitVec) = 0 := by module
    rw [hcomb] at hmid
    simp only [f, PiLp.zero_apply, Real.cos_zero, PiLp.smul_apply, rapUnitVec_apply,
      smul_eq_mul, mul_one, Real.cos_pi, Real.cos_neg] at hmid
    linarith
  have hf_min : ∀ i : Fin 2, ∃ z0 : AgentVec 1, ∀ z : AgentVec 1, f i z0 ≤ f i z := fun _ ↦
    ⟨Real.pi • rapUnitVec, fun z ↦ by
      simpa [f, rapUnitVec_apply, Real.cos_pi] using Real.neg_one_le_cos (z.ofLp 0)⟩
  let x2Star : Fin 2 → AgentVec 1 :=
    fun i ↦ if i = 0 then Real.pi • rapUnitVec else (-Real.pi) • rapUnitVec
  let c : ℝ := (3 * A0) / (2 * varrho)
  let z2Star : Fin 2 → AgentVec 1 := fun i ↦ c • x2Star i
  let u2Star : Fin 2 → AgentVec 1 := fun i ↦ (1 - c) • x2Star i
  have hLx2 : ∀ i : Fin 2, graphLapApply rapTwoAgentLaplacian x2Star i = (2 : ℝ) • x2Star i := by
    intro i; fin_cases i
    · change graphLapApply rapTwoAgentLaplacian x2Star 0 = (2 : ℝ) • x2Star 0
      rw [(rapTwoAgentLaplacian_apply x2Star).1]; simp only [x2Star, ↓reduceIte,
        Fin.one_eq_zero_iff, Nat.reduceEqDiff]; module
    · change graphLapApply rapTwoAgentLaplacian x2Star 1 = (2 : ℝ) • x2Star 1
      rw [(rapTwoAgentLaplacian_apply x2Star).2]; simp only [x2Star,
        Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]; module
  have hgrad1 : ∀ i : Fin 2, gradient (f i) 0 = 0 := fun _ ↦ by rw [rapCos_grad]; simp
  have hgrad2 : ∀ i : Fin 2, gradient (f i) (x2Star i) = 0 := fun i ↦ by
    rw [rapCos_grad]; fin_cases i <;> simp [x2Star, rapUnitVec_apply, Real.sin_pi]
  have heq1 : IsRAPMASEquilibrium rapTwoAgentLaplacian f 0 A0 varrho 0 0 0 0 :=
    isRAPMASEquilibrium_iff.mpr fun i ↦ by simp [hgrad1 i]
  have heq2 : IsRAPMASEquilibrium rapTwoAgentLaplacian f 0 A0 varrho
      x2Star x2Star z2Star u2Star :=
    isRAPMASEquilibrium_iff.mpr fun i ↦ by
      have hLz2 : graphLapApply rapTwoAgentLaplacian z2Star i = (2 * c) • x2Star i := by
        dsimp only [z2Star]; rw [graphLapApply_smul_apply, hLx2 i, smul_smul]; ring_nf
      have hLu2 : graphLapApply rapTwoAgentLaplacian u2Star i = (2 * (1 - c)) • x2Star i := by
        dsimp only [u2Star]; rw [graphLapApply_smul_apply, hLx2 i, smul_smul]; ring_nf
      have hsc : (varrho / A0) * (2 * c) = 3 := by dsimp only [c]; field_simp [hA0.ne', hvarrho.ne']
      exact ⟨by simp [hgrad2 i], by rw [hLx2 i, hLz2, Pi.zero_apply, smul_smul, hsc]; module,
        by rw [hLx2 i, hLz2, hLu2]; module, sub_self _⟩
  have hconst_traj : ∀ {xs ys zs us : Fin 2 → AgentVec 1},
      IsRAPMASEquilibrium rapTwoAgentLaplacian f 0 A0 varrho xs ys zs us →
      IsRAPMASTrajectory rapTwoAgentLaplacian f 0 (fun _ ↦ A0) varrho
        (fun _ ↦ xs) (fun _ ↦ ys) (fun _ ↦ zs) (fun _ ↦ us) := fun heq ↦
    isRAPMASTrajectory_iff.mpr fun t _ i ↦
      ⟨by rw [(isRAPMASEquilibrium_iff.mp heq i).1, smul_zero]; exact hasDerivAt_const t _,
       by rw [(isRAPMASEquilibrium_iff.mp heq i).2.1, smul_zero]; exact hasDerivAt_const t _,
       by rw [(isRAPMASEquilibrium_iff.mp heq i).2.2.1, smul_zero]; exact hasDerivAt_const t _,
       by rw [(isRAPMASEquilibrium_iff.mp heq i).2.2.2, smul_zero]; exact hasDerivAt_const t _⟩
  have hkkt1 : IsRAPKKT f 0 0 := by
    rw [isRAPKKT_iff, isRAPFeasible_iff]
    exact ⟨rfl, ⟨0, fun i ↦ by rw [Pi.zero_apply, hgrad1 i, add_zero]⟩,
      fun i ↦ (hf i).differentiable 0⟩
  have hnot_loc1 : ¬ IsRAPLocalOptimal f 0 0 := fun hloc ↦ by
    obtain ⟨_, r, hr, hmin⟩ := isRAPLocalOptimal_iff.mp hloc
    let δ : ℝ := min (r / 2) (Real.pi / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hr) (half_pos Real.pi_pos)
    have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    have hδ_le_pi : δ ≤ Real.pi := le_trans (min_le_right _ _) (by linarith [Real.pi_pos])
    let xp : Fin 2 → AgentVec 1 := fun i ↦ if i = 0 then δ • rapUnitVec else (-δ) • rapUnitVec
    have hfeas : IsRAPFeasible (0 : Fin 2 → AgentVec 1) xp := by
      rw [isRAPFeasible_iff, Fin.sum_univ_two, Fin.sum_univ_two]; simp [xp]
    have hnear : ∀ i : Fin 2, ‖xp i - (0 : Fin 2 → AgentVec 1) i‖ < r := fun i ↦ by
      fin_cases i <;> simp [xp, norm_smul, norm_rapUnitVec, abs_of_pos hδ_pos, hδ_lt_r]
    have hle := hmin xp hfeas hnear
    have hcos_lt : Real.cos δ < 1 := by
      simpa [Real.cos_zero] using
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hδ_pos.le, hδ_le_pi⟩ hδ_pos
    simp only [Fin.sum_univ_two, f, xp, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, Pi.zero_apply, PiLp.zero_apply, Real.cos_zero, PiLp.smul_apply,
      rapUnitVec_apply, smul_eq_mul, mul_one, Real.cos_neg] at hle
    linarith
  have hopt2 : IsRAPOptimal f 0 x2Star := by
    rw [isRAPOptimal_iff, isRAPFeasible_iff]
    refine ⟨by simp [Fin.sum_univ_two, x2Star], fun x _ ↦ Finset.sum_le_sum fun i _ ↦ ?_⟩
    fin_cases i <;> simpa [f, x2Star, rapUnitVec_apply, Real.cos_pi, Real.cos_neg] using
      Real.neg_one_le_cos ((x _).ofLp 0)
  have hsep : ∀ t : ℝ, 0 ≤ t → ‖(0 : Fin 2 → AgentVec 1) - x2Star‖ = Real.pi := fun _ _ ↦ by
    rw [zero_sub, norm_neg]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [x2Star, norm_smul, norm_rapUnitVec, abs_of_pos Real.pi_pos]
    · simpa [x2Star, norm_smul, norm_rapUnitVec, abs_of_pos Real.pi_pos] using
        norm_le_pi_norm x2Star 0
  exact ⟨rapTwoAgentLaplacian, f, 0, 0, x2Star, 0, 0, 0, x2Star, z2Star, u2Star,
    fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ x2Star, fun _ ↦ x2Star, fun _ ↦ z2Star,
    fun _ ↦ u2Star, rapTwoAgentLaplacian_connected, hf, fun i ↦ (hf i).isGenSmooth, hf_nc,
    hf_min, heq1, heq2, hconst_traj heq1, hconst_traj heq2, fun _ ↦ rfl, fun _ ↦ rfl, hkkt1,
    hnot_loc1, hopt2, hsep⟩

private noncomputable def rapProj0 : AgentVec 1 →L[ℝ] ℝ where
  toFun z := z.ofLp 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)

private lemma rapProj0_apply (z : AgentVec 1) : rapProj0 z = z.ofLp 0 := rfl

private lemma eventually_le_of_hasDerivAt_le_neg {φ φ' : ℝ → ℝ} (T c m : ℝ)
    (hm : 0 < m)
    (hderiv : ∀ t : ℝ, T ≤ t → HasDerivAt φ (φ' t) t)
    (hle : ∀ t : ℝ, T ≤ t → c ≤ φ t → φ' t ≤ -m) :
    ∃ T₁ ≥ T, ∀ t : ℝ, T₁ ≤ t → φ t ≤ c := by
  have hcont : ContinuousOn φ (Set.Ici T) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hbarrier : ∀ t₀ : ℝ, T ≤ t₀ → φ t₀ ≤ c → ∀ t : ℝ, t₀ ≤ t → φ t ≤ c := by
    intro t₀ ht₀ hφ₀ t₁ ht₀₁
    by_contra hlt; push Not at hlt
    let S : Set ℝ := Set.Icc t₀ t₁ ∩ φ ⁻¹' Set.Iic c
    have hS_closed : IsClosed S :=
      (hcont.mono fun _ (hs : _ ∈ Set.Icc t₀ t₁) ↦ ht₀.trans hs.1).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    have hS_ne : S.Nonempty := ⟨t₀, ⟨le_rfl, ht₀₁⟩, hφ₀⟩
    have hS_bdd : BddAbove S := ⟨t₁, fun _ hs ↦ hs.1.2⟩
    have hs₀_mem : sSup S ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    let s₀ := sSup S
    have hs₀_lt : s₀ < t₁ := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ by
      have : φ t₁ ≤ c := heq ▸ hs₀_mem.2; linarith
    have hgt : ∀ s ∈ Set.Ioo s₀ t₁, c < φ s := fun s hs ↦ by
      by_contra hle_s; push Not at hle_s
      have hs_mem : s ∈ S := ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2.le⟩, hle_s⟩
      exact absurd (le_csSup hS_bdd hs_mem) (not_le_of_gt hs.1)
    have htend : Tendsto φ (𝓝[>] s₀) (𝓝 (φ s₀)) :=
      (hderiv s₀ (ht₀.trans hs₀_mem.1.1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hge_c : c ≤ φ s₀ := ge_of_tendsto htend
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hs₀_lt) fun s hs ↦ (hgt s hs).le)
    have hφ_eq : φ s₀ = c := le_antisymm hs₀_mem.2 hge_c
    have hslope := (hasDerivAt_iff_tendsto_slope.mp
      (hderiv s₀ (ht₀.trans hs₀_mem.1.1))).mono_left
      (nhdsWithin_mono s₀ (s := Set.Ioi s₀) fun _ (hs : s₀ < _) ↦ ne_of_gt hs)
    have hslope_nn : 0 ≤ φ' s₀ := ge_of_tendsto hslope
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hs₀_lt) fun s hs ↦ by
        change 0 ≤ slope φ s₀ s
        rw [slope_def_field, hφ_eq]
        exact div_nonneg (sub_nonneg.mpr (hgt s hs).le) (sub_nonneg.mpr hs.1.le))
    linarith [hle s₀ (ht₀.trans hs₀_mem.1.1) hge_c]
  by_cases hex : ∃ t₀ : ℝ, T ≤ t₀ ∧ φ t₀ ≤ c
  · obtain ⟨t₀, ht₀, hφ₀⟩ := hex; exact ⟨t₀, ht₀, hbarrier t₀ ht₀ hφ₀⟩
  · push Not at hex
    let t₁ : ℝ := T + (φ T - c + 1) / m
    have hcT : c < φ T := hex T le_rfl
    have hnum : 0 < φ T - c + 1 := by linarith
    have hT1 : T < t₁ := by dsimp [t₁]; linarith [div_pos hnum hm]
    obtain ⟨s, hs, hs_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hT1
      (hcont.mono fun _ h ↦ h.1) (fun x hx ↦ hderiv x hx.1.le)
    have hle_s : φ' s ≤ -m := hle s hs.1.le (hex s hs.1.le).le
    have hmul : φ t₁ - φ T ≤ -m * (t₁ - T) := (div_le_iff₀ (sub_pos.mpr hT1)).mp (hs_eq ▸ hle_s)
    have hcalc : -m * (t₁ - T) = -(φ T - c + 1) := by
      have : t₁ - T = (φ T - c + 1) / m := by dsimp [t₁]; ring
      rw [this]; field_simp [hm.ne']
    have hcontra : φ t₁ ≤ c := by linarith
    exact absurd hcontra (not_le_of_gt (hex t₁ hT1.le))

/-- Unconditional TBG-gain refutation of Theorems 4.7 (`\label{thth1}`, `pre9.4.tex:564-567`)
and 4.11 (`\label{ehn1}`, `pre9.4.tex:940-943`) for **every** predefined time `tp > 0`, **every**
TBG gain `alpha > 0` (arbitrarily large), and **every** coupling `varrho > 0` (arbitrarily small):
on `K₂` with constant zero cost `f_i ≡ 0` (`1`-smooth, `(1, 0)`-generalized smooth, convex, and
globally minimized at `0`), `q = 0`, and Example 4.1's arctangent TBG gain
`A(t) = alpha * (arctanTBG0Deriv t / arctanTheta t)`, the unique global MAS (4.10) trajectory
from `(0, 0, 0, u0)` (`‖u0‖ = 1`) preserves `(u(t)_0 - u(t)_1) - 2(x(t)_0 - x(t)_1) = 2 e_0`,
fails to converge to any common equilibrium `(xStar, yStar, zStar, uStar)`, and its primary state
`x(t)` fails to converge to `0` (hence fails `AchievesPredefinedTimeOpt x 0 tp eps` for all
`eps > 0`). -/
theorem disproof_rap_tbg_no_equilibrium_convergence
    {tp alpha varrho : ℝ} (htp : 0 < tp) (halpha : 0 < alpha) (hvarrho : 0 < varrho) :
    let A : ℝ → ℝ := fun t ↦ alpha * (arctanTBG0Deriv t / arctanTheta t)
    IsGenTBGBoundB arctanTBGKernel arctanTBG0Deriv tp ∧
      ContinuousOn A (Set.Ici 0) ∧ (∀ t : ℝ, 0 ≤ t → 0 < A t) ∧
      ∃ (W : WeightedGraphLaplacian (Fin 2)) (f : Fin 2 → AgentVec 1 → ℝ)
        (q u0 : Fin 2 → AgentVec 1) (x y z u : ℝ → Fin 2 → AgentVec 1),
        ConnectedLaplacianData W.matrix ∧
        (∀ i : Fin 2, Differentiable ℝ (f i)) ∧
        (∀ i : Fin 2, IsMSmooth 1 (f i)) ∧ (∀ i : Fin 2, IsGenSmooth 1 0 (f i)) ∧
        (∀ i : Fin 2, ConvexOn ℝ Set.univ (f i)) ∧
        (∀ i : Fin 2, ∀ z : AgentVec 1, f i 0 ≤ f i z) ∧
        IsRAPKKT f q 0 ∧ IsRAPOptimal f q 0 ∧
        (∀ t : ℝ, 0 ≤ t → IsRAPMASEquilibrium W f q (A t) varrho 0 0 0 0) ∧
        (x 0 = 0 ∧ y 0 = 0 ∧ z 0 = 0 ∧ u 0 = u0) ∧
        ‖u0‖ = 1 ∧
        IsRAPMASTrajectory W f q A varrho x y z u ∧
        (∀ x' y' z' u' : ℝ → Fin 2 → AgentVec 1,
          (x' 0 = 0 ∧ y' 0 = 0 ∧ z' 0 = 0 ∧ u' 0 = u0) →
          IsRAPMASTrajectory W f q A varrho x' y' z' u' →
          ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ y' t = y t ∧ z' t = z t ∧ u' t = u t) ∧
        (∀ xStar yStar zStar uStar : Fin 2 → AgentVec 1,
          (∀ t : ℝ, 0 ≤ t → IsRAPMASEquilibrium W f q (A t) varrho xStar yStar zStar uStar) →
          ¬ (Tendsto x atTop (𝓝 xStar) ∧ Tendsto u atTop (𝓝 uStar))) ∧
        (∀ xStar yStar zStar uStar : Fin 2 → AgentVec 1,
          (∀ t : ℝ, 0 ≤ t → IsRAPMASEquilibrium W f q (A t) varrho xStar yStar zStar uStar) →
          ¬ Tendsto x atTop (𝓝 xStar)) ∧
        ¬ Tendsto x atTop (𝓝 0) ∧
        (∀ eps : ℝ, 0 < eps → ¬ AchievesPredefinedTimeOpt x 0 tp eps) := by
  intro A
  have hB : IsGenTBGBoundB arctanTBGKernel arctanTBG0Deriv tp :=
    isGenTBGBoundB_arctanTBGKernel htp
  have hTheta_cont : ContinuousOn arctanTheta (Set.Ici 0) :=
    fun t _ ↦ (hasDerivAt_arctanTheta t).continuousAt.continuousWithinAt
  have hA_cont : ContinuousOn A (Set.Ici 0) :=
    continuousOn_const.mul (hB.continuousOn_mu0Deriv.div hTheta_cont
      fun t _ ↦ (arctanTheta_pos t).ne')
  have hA_pos : ∀ t : ℝ, 0 ≤ t → 0 < A t := fun t _ ↦
    mul_pos halpha (lt_of_lt_of_le zero_lt_one (one_le_arctanTBG0Deriv_div t))
  have hA_ge : ∀ t : ℝ, alpha ≤ A t := fun t ↦ by
    have h1 := one_le_arctanTBG0Deriv_div t; dsimp only [A]; nlinarith
  let Amax : ℝ := alpha * (1 + 2 / Real.pi)
  have hAmax_pos : 0 < Amax := by positivity [Real.pi_pos]
  have hA_le : ∀ t : ℝ, 0 ≤ t → A t ≤ Amax := fun t ht ↦ by
    have hdiv_eq : arctanTBG0Deriv t / arctanTheta t =
        1 + 1 / ((Real.pi / 2 + Real.arctan t) * (1 + t ^ 2)) := by
      rw [arctanTBG0Deriv_def, arctanTheta_def]
      have hpi : (2 / Real.pi) * Real.exp t ≠ 0 := by positivity [Real.pi_pos]
      have harc : Real.pi / 2 + Real.arctan t ≠ 0 := by
        linarith [Real.pi_pos, Real.arctan_nonneg.mpr ht]
      have hsq : 1 + t ^ 2 ≠ 0 := by positivity
      field_simp [hpi, harc, hsq]
    have hden : Real.pi / 2 ≤ (Real.pi / 2 + Real.arctan t) * (1 + t ^ 2) := by
      have harc : Real.pi / 2 ≤ Real.pi / 2 + Real.arctan t := by
        linarith [Real.arctan_nonneg.mpr ht]
      have hsq : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
      nlinarith [Real.pi_pos]
    have hfrac : 1 / ((Real.pi / 2 + Real.arctan t) * (1 + t ^ 2)) ≤ 2 / Real.pi := by
      have h1 := one_div_le_one_div_of_le (by linarith [Real.pi_pos] : 0 < Real.pi / 2) hden
      linarith [show (1 : ℝ) / (Real.pi / 2) = 2 / Real.pi by ring]
    dsimp only [A, Amax]; rw [hdiv_eq]; nlinarith
  have hA0_eq : A 0 = alpha * (1 + 2 / Real.pi) := by
    dsimp only [A]
    rw [arctanTheta_zero, div_one, arctanTBG0Deriv_def, Real.exp_zero, Real.arctan_zero]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring
  have hA1_eq : A 1 = alpha * (1 + 2 / (3 * Real.pi)) := by
    dsimp only [A]
    rw [arctanTBG0Deriv_def, arctanTheta_def, Real.arctan_one]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hexp : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
    field_simp; ring
  have hA01_ne : A 0 ≠ A 1 := fun heq ↦ by
    rw [hA0_eq, hA1_eq] at heq
    have hmul := mul_left_cancel₀ halpha.ne' heq
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hpos : 0 < 4 / (3 * Real.pi) := by positivity [Real.pi_pos]
    have hdiff : (1 + 2 / Real.pi) - (1 + 2 / (3 * Real.pi)) = 4 / (3 * Real.pi) := by
      field_simp; ring
    linarith
  have hinv_ne : varrho / A 0 - varrho / A 1 ≠ 0 := fun hsub ↦ by
    have heq := sub_eq_zero.mp hsub
    have h0 : A 0 ≠ 0 := (hA_pos 0 le_rfl).ne'
    have h1 : A 1 ≠ 0 := (hA_pos 1 zero_le_one).ne'
    field_simp at heq
    exact hA01_ne heq.symm
  let f : Fin 2 → AgentVec 1 → ℝ := fun _ _ ↦ 0
  have hgrad : ∀ (i : Fin 2) (w : AgentVec 1), gradient (f i) w = 0 :=
    fun _ w ↦ gradient_const w 0
  have hf_diff : ∀ i : Fin 2, Differentiable ℝ (f i) := fun _ ↦ differentiable_const 0
  have hf : ∀ i : Fin 2, IsMSmooth 1 (f i) := fun i ↦
    isMSmooth_iff.mpr ⟨zero_lt_one, fun z₁ z₂ ↦ by simp [hgrad i], hf_diff i⟩
  have hf_conv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (f i) :=
    fun _ ↦ convexOn_const 0 convex_univ
  have hf_min : ∀ i : Fin 2, ∀ z : AgentVec 1, f i 0 ≤ f i z := fun _ _ ↦ le_rfl
  have hkkt : IsRAPKKT f 0 0 :=
    isRAPKKT_iff.mpr ⟨by simp, ⟨0, fun i ↦ by simp [hgrad i]⟩, fun i ↦ hf_diff i 0⟩
  have hopt : IsRAPOptimal f 0 0 := isRAPOptimal_iff.mpr ⟨by simp, fun _ _ ↦ le_rfl⟩
  have heq0 : ∀ t : ℝ, 0 ≤ t → IsRAPMASEquilibrium rapTwoAgentLaplacian f 0 (A t) varrho 0 0 0 0 :=
    fun t _ ↦ isRAPMASEquilibrium_iff.mpr fun i ↦ by simp [hgrad i]
  let u0 : Fin 2 → AgentVec 1 := rapTwoAgentInitState
  obtain ⟨x, y, z, u, hinit, htraj, huniq⟩ := existsUnique_rapMASTrajectory rapTwoAgentLaplacian
    hf 0 hA_cont (fun t ht ↦ (hA_pos t ht).ne') varrho 0 0 0 u0
  let g : ℝ → AgentVec 1 := fun s ↦ (u s 0 - u s 1) - (2 : ℝ) • (x s 0 - x s 1)
  have hg_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt g 0 t := fun t ht ↦ by
    have ht0 := isRAPMASTrajectory_iff.mp htraj t ht 0
    have ht1 := isRAPMASTrajectory_iff.mp htraj t ht 1
    convert (ht0.2.2.2.sub ht1.2.2.2).sub ((ht0.1.sub ht1.1).const_smul (2 : ℝ)) using 1
    rw [hgrad 0, hgrad 1, (rapTwoAgentLaplacian_apply (y t)).1,
      (rapTwoAgentLaplacian_apply (y t)).2, (rapTwoAgentLaplacian_apply (x t)).1,
      (rapTwoAgentLaplacian_apply (x t)).2]
    simp only [smul_zero, zero_add]; module
  have hg_const : ∀ t : ℝ, 0 ≤ t → g t = g 0 := fun t ht ↦ by
    ext k
    have hgk_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun r ↦ (g r).ofLp k) 0 s := fun s hs ↦ by
      fin_cases k
      have hk : HasDerivAt (fun r ↦ (g r).ofLp 0) (rapProj0 0) s :=
        rapProj0.hasFDerivAt.comp_hasDerivAt s (hg_deriv s hs)
      rwa [map_zero] at hk
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rfl
    · have hcont_k : ContinuousOn (fun r ↦ (g r).ofLp k) (Set.Icc 0 t) := fun s hs ↦
        (hgk_deriv s hs.1).continuousAt.continuousWithinAt
      obtain ⟨s, _, hs_eq⟩ := exists_hasDerivAt_eq_slope (fun r ↦ (g r).ofLp k) (fun _ ↦ 0)
        ht_pos hcont_k (fun s hs ↦ hgk_deriv s hs.1.le)
      have : (g t).ofLp k - (g 0).ofLp k = 0 :=
        (div_eq_zero_iff.mp hs_eq.symm).resolve_right (sub_ne_zero.mpr ht_pos.ne')
      exact sub_eq_zero.mp this
  have hg0 : g 0 = (2 : ℝ) • rapUnitVec := by
    change (u 0 0 - u 0 1) - (2 : ℝ) • (x 0 0 - x 0 1) = (2 : ℝ) • rapUnitVec
    rw [hinit.1, hinit.2.2.2]
    ext k; fin_cases k; simp [u0, rapTwoAgentInitState, rapUnitVec]; ring
  have h2u_ne : (2 : ℝ) • rapUnitVec ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun v : AgentVec 1 ↦ v.ofLp 0) h0
    simp [rapUnitVec_apply] at h
  have hnot_xi : ¬ Tendsto (fun s ↦ (x s 0 - x s 1).ofLp 0) atTop (𝓝 0) := by
    let xi : ℝ → ℝ := fun s ↦ (x s 0 - x s 1).ofLp 0
    let eta : ℝ → ℝ := fun s ↦ (y s 0 - y s 1).ofLp 0
    let delta : ℝ → ℝ := fun s ↦ (z s 0 - z s 1).ofLp 0
    let omega : ℝ → ℝ := fun s ↦ (u s 0 - u s 1).ofLp 0
    let E : ℝ → ℝ := fun s ↦ delta s - 2 * xi s
    have homega_eq : ∀ t : ℝ, 0 ≤ t → omega t = 2 + 2 * xi t := fun t ht ↦ by
      have hgt := congrArg (fun v : AgentVec 1 ↦ v.ofLp 0) ((hg_const t ht).trans hg0)
      change (u t 0 - u t 1).ofLp 0 - 2 * (x t 0 - x t 1).ofLp 0 = 2 * rapUnitVec.ofLp 0 at hgt
      rw [rapUnitVec_apply] at hgt; dsimp only [omega, xi]; linarith
    have hxi_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt xi (A t * (eta t - xi t)) t := fun t ht ↦ by
      have ht0 := (isRAPMASTrajectory_iff.mp htraj t ht 0).1
      have ht1 := (isRAPMASTrajectory_iff.mp htraj t ht 1).1
      have hk : HasDerivAt xi (rapProj0 _) t := rapProj0.hasFDerivAt.comp_hasDerivAt t (ht0.sub ht1)
      convert hk using 1; rw [hgrad 0, hgrad 1]; simp [rapProj0_apply, xi, eta]; ring
    have heta_deriv : ∀ t : ℝ, 0 ≤ t →
        HasDerivAt eta (-2 * A t * eta t - A t * xi t + 2 * varrho * delta t) t := fun t ht ↦ by
      have ht0 := (isRAPMASTrajectory_iff.mp htraj t ht 0).2.1
      have ht1 := (isRAPMASTrajectory_iff.mp htraj t ht 1).2.1
      have hk : HasDerivAt eta (rapProj0 _) t :=
        rapProj0.hasFDerivAt.comp_hasDerivAt t (ht0.sub ht1)
      convert hk using 1
      rw [(rapTwoAgentLaplacian_apply (y t)).1, (rapTwoAgentLaplacian_apply (y t)).2,
        (rapTwoAgentLaplacian_apply (z t)).1, (rapTwoAgentLaplacian_apply (z t)).2]
      simp only [rapProj0_apply, Pi.zero_apply, PiLp.sub_apply, PiLp.add_apply,
        PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, eta, xi, delta]
      field_simp [(hA_pos t ht).ne']; ring
    have hdelta_deriv : ∀ t : ℝ, 0 ≤ t →
        HasDerivAt delta (2 * A t * (eta t - delta t - omega t)) t := fun t ht ↦ by
      have ht0 := (isRAPMASTrajectory_iff.mp htraj t ht 0).2.2.1
      have ht1 := (isRAPMASTrajectory_iff.mp htraj t ht 1).2.2.1
      have hk : HasDerivAt delta (rapProj0 _) t :=
        rapProj0.hasFDerivAt.comp_hasDerivAt t (ht0.sub ht1)
      convert hk using 1
      rw [(rapTwoAgentLaplacian_apply (y t)).1, (rapTwoAgentLaplacian_apply (y t)).2,
        (rapTwoAgentLaplacian_apply (z t)).1, (rapTwoAgentLaplacian_apply (z t)).2,
        (rapTwoAgentLaplacian_apply (u t)).1, (rapTwoAgentLaplacian_apply (u t)).2]
      simp only [rapProj0_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, eta, delta, omega]
      ring
    have hE_deriv : ∀ t : ℝ, 0 ≤ t →
        HasDerivAt E (-2 * A t * E t - A t * (6 * xi t + 4)) t := fun t ht ↦ by
      convert (hdelta_deriv t ht).sub ((hxi_deriv t ht).const_mul 2) using 1
      rw [homega_eq t ht]; dsimp only [E]; ring
    intro htend_xi
    let eps0 : ℝ := min (1 / 6) (varrho / (3 * Amax))
    have heps0 : 0 < eps0 := lt_min (by norm_num) (by positivity)
    have hev_xi : ∀ᶠ t in atTop, |xi t| ≤ eps0 :=
      (htend_xi.eventually (Metric.closedBall_mem_nhds 0 heps0)).mono fun t ht ↦ by
        simpa [Real.dist_eq, xi] using ht
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hev_xi.and (eventually_ge_atTop (0 : ℝ)))
    have hT_xi : ∀ t : ℝ, T ≤ t → |xi t| ≤ eps0 := fun t ht ↦ (hT t ht).1
    have hT0 : 0 ≤ T := (hT T le_rfl).2
    obtain ⟨T1, hT1_ge, hT1_E⟩ := eventually_le_of_hasDerivAt_le_neg T (-1) alpha halpha
      (fun t ht ↦ hE_deriv t (hT0.trans ht)) fun t ht hEt ↦ by
        have hxi_bd := abs_le.mp ((hT_xi t ht).trans (min_le_left _ _))
        have hAt := hA_ge t
        nlinarith [hxi_bd.1, hA_pos t (hT0.trans ht)]
    let c : ℝ := varrho / (4 * Amax)
    have hc_pos : 0 < c := by positivity
    obtain ⟨T2, hT2_ge, hT2_eta⟩ := eventually_le_of_hasDerivAt_le_neg T1 (-c) (varrho / 2)
      (half_pos hvarrho)
        (fun t ht ↦ heta_deriv t (hT0.trans (hT1_ge.trans ht))) fun t ht heta_t ↦ by
        have htT : T ≤ t := hT1_ge.trans ht
        have ht0 : 0 ≤ t := hT0.trans htT
        have hxi_bd := abs_le.mp ((hT_xi t htT).trans (min_le_right _ _))
        have hxi16 : xi t ≤ 1 / 6 := (abs_le.mp ((hT_xi t htT).trans (min_le_left _ _))).2
        have hdelta_le : delta t ≤ -2 / 3 := by
          have := hT1_E t ht; dsimp only [E] at this; linarith
        have hAt_pos : 0 < A t := hA_pos t ht0
        have hAt_le : A t ≤ Amax := hA_le t ht0
        have h1 : -2 * A t * eta t ≤ varrho / 2 := by
          have hc_mul : 2 * Amax * c = varrho / 2 := by
            dsimp [c]; field_simp [hAmax_pos.ne']; norm_num
          nlinarith [show -2 * A t * eta t ≤ 2 * A t * c by nlinarith,
            show 2 * A t * c ≤ 2 * Amax * c by nlinarith]
        have h2 : -A t * xi t ≤ varrho / 3 := by
          have hmul : Amax * (varrho / (3 * Amax)) = varrho / 3 := by field_simp [hAmax_pos.ne']
          nlinarith [hxi_bd.1, hxi_bd.2]
        nlinarith [h1, h2, hdelta_le, hvarrho]
    have hev_xi2 : ∀ᶠ t in atTop, -c / 2 ≤ xi t :=
      (htend_xi.eventually (Ioi_mem_nhds (by linarith : -c / 2 < 0))).mono fun _ h ↦ h.le
    obtain ⟨T3, hT3⟩ := eventually_atTop.mp (hev_xi2.and (eventually_ge_atTop T2))
    have hT3_ge : T2 ≤ T3 := (hT3 T3 le_rfl).2
    have hT3_0 : 0 ≤ T3 := hT0.trans (hT1_ge.trans (hT2_ge.trans hT3_ge))
    obtain ⟨T4, hT4_ge, hT4_le⟩ := eventually_le_of_hasDerivAt_le_neg T3 (-c) (alpha * (c / 2))
      (by positivity) (fun t ht ↦ hxi_deriv t (hT3_0.trans ht)) fun t ht _ ↦ by
        have heta_t := hT2_eta t (hT3_ge.trans ht)
        have hxi_t := (hT3 t ht).1
        have hAt := hA_ge t
        nlinarith
    have hxi_T4 : -c / 2 ≤ xi T4 := (hT3 T4 hT4_ge).1
    linarith [hT4_le T4 le_rfl]
  have heq_char : ∀ xStar yStar zStar uStar : Fin 2 → AgentVec 1,
      (∀ t : ℝ, 0 ≤ t → IsRAPMASEquilibrium rapTwoAgentLaplacian f 0 (A t) varrho
        xStar yStar zStar uStar) →
      xStar 0 = 0 ∧ xStar 1 = 0 ∧ uStar 0 = uStar 1 := by
    intro xStar yStar zStar uStar heq
    have heq_0 := isRAPMASEquilibrium_iff.mp (heq 0 le_rfl)
    have heq_1 := isRAPMASEquilibrium_iff.mp (heq 1 zero_le_one)
    have hy_eq : ∀ i : Fin 2, yStar i = xStar i := fun i ↦ by
      have h1 := (heq_0 i).1; rw [hgrad i, smul_zero, zero_add] at h1; exact sub_eq_zero.mp h1
    have hLz0 : graphLapApply rapTwoAgentLaplacian zStar 0 = 0 := by
      have hsub : (varrho / A 0 - varrho / A 1) •
          graphLapApply rapTwoAgentLaplacian zStar 0 = 0 := by
        have hd := congrArg₂ (· - ·) (heq_0 0).2.1 (heq_1 0).2.1
        rw [sub_self] at hd; convert hd using 1; module
      exact (smul_eq_zero.mp hsub).resolve_left hinv_ne
    have hz_eq : zStar 0 = zStar 1 := by
      have h0 := hLz0; rw [(rapTwoAgentLaplacian_apply zStar).1] at h0; exact sub_eq_zero.mp h0
    have hLz1 : graphLapApply rapTwoAgentLaplacian zStar 1 = 0 := by
      rw [(rapTwoAgentLaplacian_apply zStar).2, hz_eq, sub_self]
    have e0_2 := (heq_0 0).2.1; have e1_2 := (heq_0 1).2.1
    rw [hLz0, smul_zero, add_zero, Pi.zero_apply, add_zero,
      (rapTwoAgentLaplacian_apply yStar).1, hy_eq 0, hy_eq 1] at e0_2
    rw [hLz1, smul_zero, add_zero, Pi.zero_apply, add_zero,
      (rapTwoAgentLaplacian_apply yStar).2, hy_eq 0, hy_eq 1] at e1_2
    have h0' : (2 : ℝ) • xStar 0 - xStar 1 = 0 := by rw [← neg_eq_zero, ← e0_2]; module
    have h1' : -xStar 0 + (2 : ℝ) • xStar 1 = 0 := by rw [← neg_eq_zero, ← e1_2]; module
    have hx0_smul : (3 : ℝ) • xStar 0 = 0 := by
      calc (3 : ℝ) • xStar 0
          = (2 : ℝ) • ((2 : ℝ) • xStar 0 - xStar 1) + (-xStar 0 + (2 : ℝ) • xStar 1) := by module
        _ = 0 := by rw [h0', h1', smul_zero, add_zero]
    have hx0 : xStar 0 = 0 := (smul_eq_zero.mp hx0_smul).resolve_left (by norm_num)
    have hx1 : xStar 1 = 0 := by rw [hx0, smul_zero, zero_sub, neg_eq_zero] at h0'; exact h0'
    have e0_3 := (heq_0 0).2.2.1
    rw [(rapTwoAgentLaplacian_apply yStar).1, hy_eq 0, hy_eq 1, hx0, hx1, sub_self, hLz0,
      sub_zero, zero_sub, neg_eq_zero, (rapTwoAgentLaplacian_apply uStar).1] at e0_3
    exact ⟨hx0, hx1, sub_eq_zero.mp e0_3⟩
  have hnot_x0 : ¬ Tendsto x atTop (𝓝 0) := fun htx ↦ by
    have hx0t := (continuous_apply (0 : Fin 2)).continuousAt.tendsto.comp htx
    have hx1t := (continuous_apply (1 : Fin 2)).continuousAt.tendsto.comp htx
    have hdiff : Tendsto (fun s ↦ (x s 0 - x s 1).ofLp 0) atTop (𝓝 0) := by
      have h1 : Tendsto (fun s ↦ rapProj0 (x s 0 - x s 1)) atTop (𝓝 (rapProj0 0)) :=
        (rapProj0.continuous.tendsto 0).comp (by simpa using hx0t.sub hx1t)
      simpa [rapProj0_apply] using h1
    exact hnot_xi hdiff
  refine ⟨hB, hA_cont, hA_pos, rapTwoAgentLaplacian, f, 0, u0, x, y, z, u,
    rapTwoAgentLaplacian_connected, hf_diff, hf, fun i ↦ (hf i).isGenSmooth, hf_conv, hf_min,
    hkkt, hopt, heq0, hinit, rapTwoAgentInitState_norm, htraj, huniq, ?_, ?_, hnot_x0, ?_⟩
  · intro xStar yStar zStar uStar heq ⟨htx, htu⟩
    obtain ⟨hx0, hx1, hu_eq⟩ := heq_char xStar yStar zStar uStar heq
    have hx0t := (continuous_apply (0 : Fin 2)).continuousAt.tendsto.comp htx
    have hx1t := (continuous_apply (1 : Fin 2)).continuousAt.tendsto.comp htx
    have hu0t := (continuous_apply (0 : Fin 2)).continuousAt.tendsto.comp htu
    have hu1t := (continuous_apply (1 : Fin 2)).continuousAt.tendsto.comp htu
    have hgt : Tendsto g atTop (𝓝 ((uStar 0 - uStar 1) - (2 : ℝ) • (xStar 0 - xStar 1))) :=
      (hu0t.sub hu1t).sub ((hx0t.sub hx1t).const_smul (2 : ℝ))
    have hlim0 : (uStar 0 - uStar 1) - (2 : ℝ) • (xStar 0 - xStar 1) = 0 := by
      rw [hu_eq, hx0, hx1]; simp
    rw [hlim0] at hgt
    have hgt_const : Tendsto g atTop (𝓝 ((2 : ℝ) • rapUnitVec)) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        ((hg_const t ht).trans hg0).symm)
    exact h2u_ne (tendsto_nhds_unique hgt_const hgt)
  · intro xStar yStar zStar uStar heq htx
    obtain ⟨hx0, hx1, _⟩ := heq_char xStar yStar zStar uStar heq
    have hxstar0 : xStar = 0 := funext fun i ↦ by fin_cases i <;> assumption
    exact hnot_x0 (hxstar0 ▸ htx)
  · intro eps _ hopt
    exact hnot_x0
      (tendsto_iff_norm_sub_tendsto_zero.mpr (achievesPredefinedTimeOpt_iff.mp hopt).2.2.2)

/-- Non-vacuity witness jointly inhabiting the standing and local hypotheses of the
Theorem 6 and Theorem 8 MAS (4.5) disproofs
(`disproof_rap_lyapunov_contraction_ivp`, `disproof_rap_unstable_for_large_varrho`,
`disproof_rap_tbg_no_equilibrium_convergence`, and `disproof_rap_nonconvex_multiple_equilibria`)
on `K₂` (`rapTwoAgentLaplacian`), quadratic cost `f_i(z) = (1 / 2) ‖z‖²`, `q = 0`, equilibrium
`(0, 0, 0, 0)`, `A(t) = 2`, `A₀ = 2`, `ϱ = 1`, `t_p = 1`, `ε = 1`, `ρ = 19`, `β = 4`, `γ = 2`,
the `arctanTBGKernel` TBG bound, and a unique global IVP trajectory from
`x(0) = rapTwoAgentInitState ≠ 0`. -/
theorem rap_disproof_standing_hypotheses_witness :
    ∃ (W : WeightedGraphLaplacian (Fin 2)) (f : Fin 2 → AgentVec 1 → ℝ)
      (q xStar yStar zStar uStar : Fin 2 → AgentVec 1) (A : ℝ → ℝ)
      (A0 varrho tp eps rho beta gamma : ℝ) (x y z u : ℝ → Fin 2 → AgentVec 1),
      ConnectedLaplacianData W.matrix ∧ 0 < A0 ∧ ContinuousOn A (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → 0 < A t) ∧ 0 < varrho ∧ 0 < tp ∧ 0 < eps ∧ 0 < rho ∧ 0 < beta ∧
      0 < gamma ∧ IsGenTBGBoundB arctanTBGKernel arctanTBG0Deriv tp ∧
      (∀ i : Fin 2, Differentiable ℝ (f i)) ∧ (∀ i : Fin 2, IsMSmooth 1 (f i)) ∧
      (∀ i : Fin 2, IsGenSmooth 1 0 (f i)) ∧ (∀ i : Fin 2, IsStrongConvexGrad 1 (f i)) ∧
      (∀ i : Fin 2, ∀ z : AgentVec 1, f i 0 ≤ f i z) ∧
      IsRAPKKT f q xStar ∧ IsRAPOptimal f q xStar ∧
      IsRAPMASEquilibrium W f q A0 varrho xStar yStar zStar uStar ∧
      IsRAPMASTrajectory W f q A varrho x y z u ∧ x 0 ≠ 0 := by
  let f : Fin 2 → AgentVec 1 → ℝ := fun _ z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  have hf_diff : ∀ i : Fin 2, Differentiable ℝ (f i) :=
    fun _ ↦ rapScaledNormSq_differentiable (1 / 2)
  have hf : ∀ i : Fin 2, IsMSmooth 1 (f i) := fun _ ↦ rapHalfNormSq_isMSmooth
  have hf_sc : ∀ i : Fin 2, IsStrongConvexGrad 1 (f i) := fun i ↦ by
    rw [isStrongConvexGrad_iff]
    refine ⟨zero_lt_one, fun z₁ z₂ ↦ ?_, hf_diff i⟩
    rw [rapHalfNormSq_grad z₁]
    have hadd := norm_add_sq_real z₁ (z₂ - z₁)
    rw [add_sub_cancel] at hadd
    dsimp only [f]
    linarith
  have hf_min : ∀ i : Fin 2, ∀ z : AgentVec 1, f i 0 ≤ f i z := fun _ z ↦ by
    dsimp only [f]; rw [norm_zero]; norm_num
  have hgrad0 : ∀ i : Fin 2, gradient (f i) 0 = 0 := fun _ ↦ rapHalfNormSq_grad 0
  have hkkt : IsRAPKKT f 0 0 :=
    isRAPKKT_iff.mpr ⟨by simp, ⟨0, fun i ↦ by simp [hgrad0 i]⟩, fun i ↦ hf_diff i 0⟩
  have hopt : IsRAPOptimal f 0 0 :=
    isRAPOptimal_iff.mpr ⟨by simp, fun x _ ↦ Finset.sum_le_sum fun i _ ↦ hf_min i (x i)⟩
  have heq : IsRAPMASEquilibrium rapTwoAgentLaplacian f 0 2 1 0 0 0 0 :=
    isRAPMASEquilibrium_iff.mpr fun i ↦ by simp [hgrad0 i]
  obtain ⟨x, y, z, u, hinit, htraj, _⟩ := existsUnique_rapMASTrajectory rapTwoAgentLaplacian
    hf 0 (A := fun _ ↦ 2) continuousOn_const (fun _ _ ↦ by norm_num) 1
    rapTwoAgentInitState 0 0 0
  have hx0_ne : x 0 ≠ 0 := fun h0 ↦ by
    have hn := rapTwoAgentInitState_norm
    rw [← hinit.1, h0, norm_zero] at hn
    norm_num at hn
  exact ⟨rapTwoAgentLaplacian, f, 0, 0, 0, 0, 0, fun _ ↦ 2, 2, 1, 1, 1, 19, 4, 2, x, y, z, u,
    rapTwoAgentLaplacian_connected, by norm_num, continuousOn_const, fun _ _ ↦ by norm_num,
    zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, by norm_num, by norm_num,
    isGenTBGBoundB_arctanTBGKernel zero_lt_one, hf_diff, hf, fun i ↦ (hf i).isGenSmooth,
    hf_sc, hf_min, hkkt, hopt, heq, htraj, hx0_ne⟩

end RAPDisproofs

end Papers.arxiv_2409_03188
