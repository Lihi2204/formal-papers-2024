module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Kriouile, Mohamad Assaad, Amira
   Alloum, Touraj Soleymani, "Optimal Denial-of-Service Attacks Against Partially-Observable
   Real-Time Monitoring Systems", arXiv:2409.16794 (v1), https://arxiv.org/abs/2409.16794.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16794.StationaryDistribution
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import PaperLib.Order.Filter.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Bellman Optimality Equation, Relative Value Iteration, and Threshold Policy Optimality

This module establishes existence, uniqueness, and strict monotonicity of the bounded Bellman
solution `(bellmanGain, bellmanPotential)` via span-contracting relative value iteration (RVI) on
`ℕ →ᵇ ℝ`, defines `bellmanThreshold : ℕ∞`, and proves optimality of
`thresholdPolicy (bellmanThreshold ...)` over all causal jamming policies under standard Lean
axioms (`main.tex`, `arXiv:2409.16794v1`, Section 2.4:
`\label{eq:bellman_general}`).

In Theorem 1 (`\label{theo:threshold_policy}`, `main.tex:300-302`), the source states `n ∈ ℕ` for
arbitrary `λ`, whereas for `q / (2 r) < λ` one has `ΔV(s_k) < 0` for all `k ∈ ℕ`, making
`n = ⊤ : ℕ∞` uniquely optimal and every finite `n ∈ ℕ` strictly suboptimal
(`bellmanThreshold_eq_top_of_gt`, `avgCausalReward_coe_lt_bellmanGain_of_gt`).
-/

public section

namespace Papers.arxiv_2409_16794

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BoundedContinuousFunction

section StateSetAndQValues

/-- Countable state space `𝕊 = {s_k | k ∈ ℕ}` of EAoII values (`main.tex:253-255`). -/
noncomputable def eaoiiStateSet (r : ℝ) : Set ℝ := Set.range (eaoii r)

/-- Definitional formula for `eaoiiStateSet`. -/
lemma eaoiiStateSet_def (r : ℝ) : eaoiiStateSet r = Set.range (eaoii r) := by rfl

/-- Membership characterization for `eaoiiStateSet`. -/
@[simp, grind =]
lemma mem_eaoiiStateSet_iff (r x : ℝ) : x ∈ eaoiiStateSet r ↔ ∃ k : ℕ, eaoii r k = x := by rfl

variable {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)

/-- Passive (`d = false`) average `Q`-value `V^0(s_k)` (`main.tex:275, 306`). -/
lemma averageQValue_eaoii_false (r lam : ℝ) (V : ℕ → ℝ) (k : ℕ) :
    averageQValue (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam V k false =
      eaoii r k + p * V 0 + (1 - p) * V (k + 1) := by
  simp [averageQValue_apply, actionCost_apply, jammingExpOp_apply_false]; ring

/-- Active jamming (`d = true`) average `Q`-value `V^1(s_k)` (`main.tex:276-277, 307-308`). -/
lemma averageQValue_eaoii_true (r lam : ℝ) (V : ℕ → ℝ) (k : ℕ) :
    averageQValue (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam V k true =
      eaoii r k - lam + p * (1 - q) * V 0 + (1 - p * (1 - q)) * V (k + 1) := by
  simp [averageQValue_apply, actionCost_apply, jammingExpOp_apply_true]; ring

/-- Marginal average `Q`-value `V^1(s_k) - V^0(s_k) = -λ + p q (V(s_{k+1}) - V(s_0))`. -/
lemma marginalAverageQValue_eaoii (r lam : ℝ) (V : ℕ → ℝ) (k : ℕ) :
    marginalAverageQValue (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam
      V k = -lam + p * q * (V (k + 1) - V 0) := by
  rw [marginalAverageQValue_apply, averageQValue_eaoii_true, averageQValue_eaoii_false]; ring

/-- Pointwise evaluation of `averageBellmanOp` on the single-source EAoII problem. -/
lemma averageBellmanOp_eaoii_apply (r lam : ℝ) (V : ℕ → ℝ) (k : ℕ) :
    averageBellmanOp (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam V k =
      max (eaoii r k + p * V 0 + (1 - p) * V (k + 1))
        (eaoii r k - lam + p * (1 - q) * V 0 + (1 - p * (1 - q)) * V (k + 1)) := by
  rw [averageBellmanOp_bool_apply, averageQValue_eaoii_false, averageQValue_eaoii_true]

end StateSetAndQValues

section BellmanTheory

private noncomputable def spanBCF (u : ℕ →ᵇ ℝ) : ℝ := sSup (Set.range u) - sInf (Set.range u)

private lemma spanBCF_nonneg (u : ℕ →ᵇ ℝ) : 0 ≤ spanBCF u :=
  sub_nonneg.mpr ((csInf_le u.isBounded_range.bddBelow ⟨0, rfl⟩).trans
    (le_csSup u.isBounded_range.bddAbove ⟨0, rfl⟩))

private lemma spanBCF_le_two_mul_norm (u : ℕ →ᵇ ℝ) : spanBCF u ≤ 2 * ‖u‖ := by
  have hsup : sSup (Set.range u) ≤ ‖u‖ := csSup_le ⟨u 0, 0, rfl⟩ fun _ ⟨k, hk⟩ ↦
    hk ▸ (le_abs_self _).trans (Real.norm_eq_abs _ ▸ u.norm_coe_le_norm k)
  have hinf : -‖u‖ ≤ sInf (Set.range u) := le_csInf ⟨u 0, 0, rfl⟩ fun _ ⟨k, hk⟩ ↦
    hk ▸ neg_le_of_abs_le (Real.norm_eq_abs _ ▸ u.norm_coe_le_norm k)
  dsimp [spanBCF]; linarith

private lemma norm_le_spanBCF_of_zero (u : ℕ →ᵇ ℝ) (hu0 : u 0 = 0) : ‖u‖ ≤ spanBCF u := by
  refine (BoundedContinuousFunction.norm_le (spanBCF_nonneg u)).mpr fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_le]; dsimp [spanBCF]
  exact ⟨by linarith [hu0 ▸ le_csSup u.isBounded_range.bddAbove ⟨0, rfl⟩,
      csInf_le u.isBounded_range.bddBelow ⟨k, rfl⟩],
    by linarith [le_csSup u.isBounded_range.bddAbove ⟨k, rfl⟩,
      hu0 ▸ csInf_le u.isBounded_range.bddBelow ⟨0, rfl⟩]⟩

private lemma integrable_traj_coord {μ : Measure (ℕ → ℕ × Bool)} [IsProbabilityMeasure μ]
    {f : ℕ × Bool → ℝ} {B : ℝ} (hf : ∀ z, |f z| ≤ B) (t : ℕ) :
    Integrable (fun ω : ℕ → ℕ × Bool ↦ f (ω t)) μ :=
  Integrable.of_bound ((Measurable.of_discrete (f := f)).comp
    (measurable_pi_apply t)).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hf (ω t))

variable {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
  (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2)

private lemma abs_averageBellmanOp_eaoii_le {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (lam : ℝ) (V : ℕ →ᵇ ℝ) (k : ℕ) :
    |averageBellmanOp (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam V k| ≤
      1 / (2 * r) + |lam| + ‖V‖ := by
  obtain ⟨h0l, h0u⟩ := abs_le.mp (Real.norm_eq_abs (V 0) ▸ V.norm_coe_le_norm 0)
  obtain ⟨hkl, hku⟩ := abs_le.mp (Real.norm_eq_abs (V (k + 1)) ▸ V.norm_coe_le_norm (k + 1))
  have hs0 := eaoii_nonneg hr₀ hr₁ k; have hs1 := eaoii_le hr₀ hr₁ k
  have hpq0 : 0 ≤ p * (1 - q) := (mul_pos hp₀ (sub_pos.mpr hq₁)).le
  have hpq1 : 0 ≤ 1 - p * (1 - q) := by nlinarith
  have hconv : p * (1 - q) * V 0 + (1 - p * (1 - q)) * V (k + 1) ≤ ‖V‖ :=
    (add_le_add (mul_le_mul_of_nonneg_left h0u hpq0)
      (mul_le_mul_of_nonneg_left hku hpq1)).trans_eq (by ring)
  rw [averageBellmanOp_eaoii_apply, abs_le]
  refine ⟨le_trans ?_ (le_max_left _ _), max_le ?_ ?_⟩
  · linarith [abs_nonneg lam, show -‖V‖ ≤ p * V 0 + (1 - p) * V (k + 1) by nlinarith]
  · linarith [abs_nonneg lam, show p * V 0 + (1 - p) * V (k + 1) ≤ ‖V‖ by nlinarith]
  · linarith [neg_le_abs lam, hconv]

/-- Reference-state relative value iteration (RVI) operator on `ℕ →ᵇ ℝ`, normalized at `0`. -/
noncomputable def rviOp {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (lam : ℝ) (V : ℕ →ᵇ ℝ) : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun k ↦
      averageBellmanOp (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam V k -
        averageBellmanOp (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam V 0)
    (2 * (1 / (2 * r) + |lam| + ‖V‖)) fun k ↦ Real.norm_eq_abs _ ▸
      ((abs_sub _ _).trans
        (add_le_add (abs_averageBellmanOp_eaoii_le hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam V k)
          (abs_averageBellmanOp_eaoii_le hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam V 0))).trans_eq
        (two_mul _).symm

/-- Definitional formula for `rviOp`. -/
lemma rviOp_def (lam : ℝ) (V : ℕ →ᵇ ℝ) :
    (rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam V : ℕ → ℝ) = fun k ↦
      averageBellmanOp (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam V k -
        averageBellmanOp (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam
          V 0 := by rfl

/-- Pointwise evaluation of `rviOp`. -/
@[simp, grind =]
lemma rviOp_apply (lam : ℝ) (V : ℕ →ᵇ ℝ) (k : ℕ) :
    rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam V k =
      averageBellmanOp (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam V k -
        averageBellmanOp (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam
          V 0 := by rfl

/-- Reference-state normalization `rviOp ... V 0 = 0`. -/
@[grind =]
lemma rviOp_zero (lam : ℝ) (V : ℕ →ᵇ ℝ) :
    rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam V 0 = 0 := by simp [rviOp_apply]

private lemma spanBCF_rviOp_sub_le (lam : ℝ) (V W : ℕ →ᵇ ℝ) :
    spanBCF (rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam V - rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam W) ≤
      (1 - p * (1 - q)) * spanBCF (V - W) := by
  let u := V - W; let M := sSup (Set.range u); let m := sInf (Set.range u)
  let α := 1 - p * (1 - q); let L := u 0 + α * (m - u 0); let U := u 0 + α * (M - u 0)
  let B (X : ℕ →ᵇ ℝ) (k : ℕ) :=
    averageBellmanOp (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam X k
  have hu0_M : 0 ≤ M - u 0 := sub_nonneg.mpr (le_csSup u.isBounded_range.bddAbove ⟨0, rfl⟩)
  have hm_u0 : m - u 0 ≤ 0 := sub_nonpos.mpr (csInf_le u.isBounded_range.bddBelow ⟨0, rfl⟩)
  have h1p : 0 < 1 - p := by linarith
  have h1p_α : 1 - p ≤ α := by dsimp [α]; nlinarith
  have hbell (k : ℕ) : L ≤ B V k - B W k ∧ B V k - B W k ≤ U := by
    have huk_M : u (k + 1) ≤ M := le_csSup u.isBounded_range.bddAbove ⟨k + 1, rfl⟩
    have hm_uk : m ≤ u (k + 1) := csInf_le u.isBounded_range.bddBelow ⟨k + 1, rfl⟩
    have hγ {γ : ℝ} (h₁ : 1 - p ≤ γ) (h₂ : γ ≤ α) :
        L ≤ u 0 + γ * (u (k + 1) - u 0) ∧ u 0 + γ * (u (k + 1) - u 0) ≤ U := by
      have hγ0 : 0 ≤ γ := h1p.le.trans h₁; dsimp only [L, U]
      exact ⟨by linarith [mul_le_mul_of_nonpos_right h₂ hm_u0,
          mul_le_mul_of_nonneg_left (show m - u 0 ≤ u (k + 1) - u 0 by linarith) hγ0],
        by linarith [mul_le_mul_of_nonneg_left (show u (k + 1) - u 0 ≤ M - u 0 by linarith) hγ0,
          mul_le_mul_of_nonneg_right h₂ hu0_M]⟩
    let a₁ := eaoii r k + p * V 0 + (1 - p) * V (k + 1)
    let a₂ := eaoii r k + p * W 0 + (1 - p) * W (k + 1)
    let b₁ := eaoii r k - lam + p * (1 - q) * V 0 + α * V (k + 1)
    let b₂ := eaoii r k - lam + p * (1 - q) * W 0 + α * W (k + 1)
    have ha : a₁ - a₂ = u 0 + (1 - p) * (u (k + 1) - u 0) := by
      simp only [a₁, a₂, u, sub_apply]; ring
    have hb : b₁ - b₂ = u 0 + α * (u (k + 1) - u 0) := by
      simp only [b₁, b₂, α, u, sub_apply]; ring
    obtain ⟨haL, haU⟩ := ha.symm ▸ hγ le_rfl h1p_α
    obtain ⟨hbL, hbU⟩ := hb.symm ▸ hγ h1p_α le_rfl
    dsimp only [B]; rw [averageBellmanOp_eaoii_apply, averageBellmanOp_eaoii_apply]
    change L ≤ max a₁ b₁ - max a₂ b₂ ∧ max a₁ b₁ - max a₂ b₂ ≤ U
    exact ⟨by linarith [show max a₂ b₂ ≤ max a₁ b₁ - L from
        max_le (by linarith [le_max_left a₁ b₁]) (by linarith [le_max_right a₁ b₁])],
      by linarith [show max a₁ b₁ ≤ max a₂ b₂ + U from
        max_le (by linarith [le_max_left a₂ b₂]) (by linarith [le_max_right a₂ b₂])]⟩
  let w := rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam V - rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam W
  let c := B V 0 - B W 0
  have hw_sup : sSup (Set.range w) ≤ U - c := csSup_le ⟨w 0, 0, rfl⟩ fun _ ⟨k, hk⟩ ↦ by
    rw [← hk]; simp only [w, sub_apply, rviOp_apply]; linarith [(hbell k).2]
  have hw_inf : L - c ≤ sInf (Set.range w) := le_csInf ⟨w 0, 0, rfl⟩ fun _ ⟨k, hk⟩ ↦ by
    rw [← hk]; simp only [w, sub_apply, rviOp_apply]; linarith [(hbell k).1]
  change sSup (Set.range w) - sInf (Set.range w) ≤ α * (M - m)
  linarith [show U - L = α * (M - m) by dsimp [U, L]; ring]

private lemma spanBCF_rviOp_iterate_sub_le (lam : ℝ) (V W : ℕ →ᵇ ℝ) (t : ℕ) :
    spanBCF ((rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)^[t] V -
        (rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)^[t] W) ≤
      (1 - p * (1 - q)) ^ t * spanBCF (V - W) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (spanBCF_rviOp_sub_le hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam _ _).trans
      (mul_le_mul_of_nonneg_left ih (by nlinarith))

/-- Uniform norm geometric contraction bound for iterates of `rviOp`. -/
theorem norm_rviOp_iterate_sub_le (lam : ℝ) (V W : ℕ →ᵇ ℝ) (t : ℕ) :
    ‖(rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)^[t] V - (rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)^[t] W‖ ≤
      2 * (1 - p * (1 - q)) ^ t * ‖V - W‖ := by
  cases t with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, mul_one]
    linarith [norm_nonneg (V - W)]
  | succ t =>
    have h0 : ((rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)^[t + 1] V -
        (rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)^[t + 1] W) 0 = 0 := by
      simp [Function.iterate_succ_apply']
    linarith [norm_le_spanBCF_of_zero _ h0,
      spanBCF_rviOp_iterate_sub_le hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam V W (t + 1),
      mul_le_mul_of_nonneg_left (spanBCF_le_two_mul_norm (V - W))
        (pow_nonneg (show 0 ≤ 1 - p * (1 - q) by nlinarith) (t + 1))]

private lemma continuous_rviOp (lam : ℝ) : Continuous (rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam) := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun V W ↦ ?_).continuous
  rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
  have h1 := norm_rviOp_iterate_sub_le hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam V W 1
  simp only [Function.iterate_one, pow_one] at h1
  exact h1.trans (by nlinarith [norm_nonneg (V - W), show 1 - p * (1 - q) ≤ 1 by nlinarith])

private lemma cauchySeq_rviOp_iterate_zero (lam : ℝ) :
    CauchySeq (fun t : ℕ ↦ (rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)^[t] 0) := by
  let T := rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam
  refine cauchySeq_of_le_geometric (1 - p * (1 - q)) (2 * ‖T 0‖) (by nlinarith) fun t ↦ ?_
  rw [dist_eq_norm, Function.iterate_succ_apply]
  have h := norm_rviOp_iterate_sub_le hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam 0 (T 0) t
  rw [zero_sub, norm_neg] at h; linarith

/-- Differential reward-to-go function `V : ℕ →ᵇ ℝ` solving the EAoII Bellman equation with
`V(s_0) = 0`, obtained as the uniform limit of relative value iteration starting from `0`. -/
noncomputable def bellmanPotential {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (lam : ℝ) : ℕ →ᵇ ℝ :=
  limUnder atTop (fun t : ℕ ↦ (rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)^[t] 0)

/-- Definitional formula for `bellmanPotential`. -/
lemma bellmanPotential_def (lam : ℝ) :
    bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam =
      limUnder atTop (fun t : ℕ ↦ (rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)^[t] 0) := by rfl

/-- Optimal average reward `θ` of the single-source EAoII Bellman equation
(`eq:bellman_general`). -/
noncomputable def bellmanGain {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (lam : ℝ) : ℝ :=
  averageBellmanOp (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam
    (bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam) 0

/-- Definitional formula for `bellmanGain`. -/
lemma bellmanGain_def (lam : ℝ) :
    bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam =
      averageBellmanOp (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam
        (bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam) 0 := by rfl

/-- Uniform convergence in `ℕ →ᵇ ℝ` of `(rviOp ...)^[t] 0` to `bellmanPotential`. -/
theorem tendsto_rviOp_iterate_zero (lam : ℝ) :
    Tendsto (fun t : ℕ ↦ (rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)^[t] 0) atTop
      (𝓝 (bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)) :=
  (cauchySeq_rviOp_iterate_zero hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam).tendsto_limUnder

/-- Pointwise convergence `V_t(s_k) → V(s_k)` of relative value iteration at each state
`k : ℕ`. -/
theorem tendsto_rviOp_iterate_zero_apply (lam : ℝ) (k : ℕ) :
    Tendsto (fun t : ℕ ↦ ((rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)^[t] 0) k) atTop
      (𝓝 (bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam k)) :=
  ((BoundedContinuousFunction.evalCLM ℝ k).continuous.tendsto _).comp
    (tendsto_rviOp_iterate_zero hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)

private lemma rviOp_iterate_zero_at_zero (lam : ℝ) (t : ℕ) :
    ((rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)^[t] 0) 0 = 0 := by
  cases t with | zero => rfl | succ t => simp [Function.iterate_succ_apply']

/-- Reference-state value `bellmanPotential ... lam 0 = 0`. -/
@[simp, grind =]
theorem bellmanPotential_zero (lam : ℝ) :
    bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam 0 = 0 :=
  tendsto_nhds_unique (tendsto_rviOp_iterate_zero_apply hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam 0)
    (by simpa only [rviOp_iterate_zero_at_zero] using tendsto_const_nhds)

/-- Fixed-point equation `rviOp ... (bellmanPotential ...) = bellmanPotential ...`. -/
theorem rviOp_bellmanPotential (lam : ℝ) :
    rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam (bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam) =
      bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam := by
  have hlim := tendsto_rviOp_iterate_zero hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam
  exact tendsto_nhds_unique
    ((((continuous_rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam).tendsto _).comp hlim).congr
      fun t ↦ (Function.iterate_succ_apply' _ t 0).symm)
    (hlim.comp (tendsto_add_atTop_nat 1))

/-- `(bellmanGain, bellmanPotential)` satisfies `SatisfiesACOE` (`eq:bellman_general`). -/
theorem satisfiesACOE_bellman (lam : ℝ) :
    SatisfiesACOE (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam
      (bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)
      (bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam) := fun k ↦ by
  have hfp := congr_arg (fun f : ℕ →ᵇ ℝ ↦ f k)
    (rviOp_bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)
  rw [rviOp_apply, ← bellmanGain_def] at hfp; linarith

/-- Explicit Bellman optimality equation (`main.tex:306-308`) at state `s_i`. -/
theorem bellman_eq_explicit (lam : ℝ) (i : ℕ) :
    bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam + bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam i =
      max (eaoii r i + p * bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam 0 +
          (1 - p) * bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam (i + 1))
        (eaoii r i - lam +
          (q + (1 - p) * (1 - q)) * bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam (i + 1) +
          (1 - q) * p * bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam 0) := by
  rw [satisfiesACOE_bellman hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam i, averageBellmanOp_eaoii_apply]
  congr 1; ring

/-- Uniqueness of the bounded Bellman solution: any bounded `(θ, V)` solving `SatisfiesACOE`
with `V 0 = 0` equals `(bellmanGain, bellmanPotential)`. -/
theorem bellman_unique_of_bounded (lam θ : ℝ) {V : ℕ → ℝ}
    (hACOE : SatisfiesACOE (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam
      θ V)
    (hV0 : V 0 = 0) (hV_bdd : ∃ B : ℝ, ∀ k, |V k| ≤ B) :
    θ = bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam ∧
      ∀ k : ℕ, V k = bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam k := by
  obtain ⟨B, hB⟩ := hV_bdd
  let Vbcf : ℕ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete V (max B 0) fun k ↦
    Real.norm_eq_abs (V k) ▸ (hB k).trans (le_max_left B 0)
  have hVbcf : (Vbcf : ℕ → ℝ) = V := rfl
  have hθ : θ = averageBellmanOp (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁)
      lam Vbcf 0 := by rw [hVbcf, ← hACOE 0, hV0, add_zero]
  have hfp : rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam Vbcf = Vbcf := by
    ext k; change rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam Vbcf k = V k
    rw [rviOp_apply, ← hθ, hVbcf, ← hACOE k]; ring
  have hiter (t : ℕ) : (rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)^[t] Vbcf = Vbcf := by
    induction t with | zero => rfl | succ t ih => rw [Function.iterate_succ_apply', ih, hfp]
  have hlim_zero : Tendsto (fun t : ℕ ↦ 2 * (1 - p * (1 - q)) ^ t * ‖Vbcf - 0‖) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by nlinarith) (by nlinarith))).mul_const ‖Vbcf - 0‖
  have hlim_V : Tendsto (fun t : ℕ ↦ (rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)^[t] 0) atTop (𝓝 Vbcf) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg) (fun t ↦ by
      rw [dist_comm, dist_eq_norm, ← hiter t]
      exact (norm_rviOp_iterate_sub_le hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam Vbcf 0 t).trans_eq
        (by rw [hiter t])) hlim_zero
  have heq := tendsto_nhds_unique hlim_V (tendsto_rviOp_iterate_zero hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)
  exact ⟨by rw [hθ, heq, bellmanGain_def], fun k ↦ congr_arg (fun f : ℕ →ᵇ ℝ ↦ f k) heq⟩

/-- Uniqueness of the bounded Bellman solution in `ℕ →ᵇ ℝ`. -/
theorem bellman_unique_bcf (lam θ : ℝ) {V : ℕ →ᵇ ℝ}
    (hACOE : SatisfiesACOE (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam
      θ V)
    (hV0 : V 0 = 0) :
    θ = bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam ∧
      V = bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam := by
  obtain ⟨hθ, hV⟩ := bellman_unique_of_bounded hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam θ hACOE hV0
    ⟨‖V‖, fun k ↦ Real.norm_eq_abs (V k) ▸ V.norm_coe_le_norm k⟩
  exact ⟨hθ, BoundedContinuousFunction.ext hV⟩

private lemma rviOp_monotone (lam : ℝ) {V : ℕ →ᵇ ℝ} (hV : Monotone V) :
    Monotone (rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam V) := fun i j hij ↦ by
  have hs := (eaoii_strictMono hr₀ hr₁).monotone hij
  have hV_step := hV (Nat.add_le_add_right hij 1)
  rw [rviOp_apply, rviOp_apply]; refine sub_le_sub_right ?_ _
  rw [averageBellmanOp_eaoii_apply, averageBellmanOp_eaoii_apply]
  exact max_le_max
    (by linarith [mul_le_mul_of_nonneg_left hV_step (show 0 ≤ 1 - p by linarith)])
    (by linarith [mul_le_mul_of_nonneg_left hV_step (show 0 ≤ 1 - p * (1 - q) by nlinarith)])

/-- Induction step of Lemma 2 (`main.tex:279-295`): every RVI iterate `V_t` is monotone. -/
theorem rviOp_iterate_zero_monotone (lam : ℝ) (t : ℕ) :
    Monotone ((rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)^[t] 0) := by
  induction t with
  | zero => intro _ _ _; rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']; exact rviOp_monotone hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ _ ih

/-- Lemma 2 (`lem:V_increasing`, non-strict form): `bellmanPotential` is monotone on `ℕ`. -/
theorem bellmanPotential_monotone (lam : ℝ) :
    Monotone (bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam) := fun i j hij ↦
  le_of_tendsto_of_tendsto
    (tendsto_rviOp_iterate_zero_apply hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam i)
    (tendsto_rviOp_iterate_zero_apply hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam j)
    (Eventually.of_forall fun t ↦ rviOp_iterate_zero_monotone hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam t hij)

/-- Nonnegativity `0 ≤ V(s_k)` of `bellmanPotential` at every state `k : ℕ`. -/
lemma bellmanPotential_nonneg (lam : ℝ) (k : ℕ) :
    0 ≤ bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam k := by
  rw [← bellmanPotential_zero hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam]
  exact bellmanPotential_monotone hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam (Nat.zero_le k)

/-- Lemma 2 (`lem:V_increasing`, strict form): `k ↦ V(s_k)` is strictly increasing on `ℕ`. -/
theorem bellmanPotential_strictMono (lam : ℝ) :
    StrictMono (bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam) := fun i j hij ↦ by
  let V := bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam
  have hs := eaoii_strictMono hr₀ hr₁ hij
  have hV_step : V (i + 1) ≤ V (j + 1) :=
    bellmanPotential_monotone hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam (Nat.add_le_add_right hij.le 1)
  have hi_eq := satisfiesACOE_bellman hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam i
  have hj_eq := satisfiesACOE_bellman hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam j
  rw [averageBellmanOp_eaoii_apply] at hi_eq hj_eq
  have h1 : eaoii r i + p * V 0 + (1 - p) * V (i + 1) <
      eaoii r j + p * V 0 + (1 - p) * V (j + 1) := by
    linarith [mul_le_mul_of_nonneg_left hV_step (show 0 ≤ 1 - p by linarith)]
  have h2 : eaoii r i - lam + p * (1 - q) * V 0 + (1 - p * (1 - q)) * V (i + 1) <
      eaoii r j - lam + p * (1 - q) * V 0 + (1 - p * (1 - q)) * V (j + 1) := by
    linarith [mul_le_mul_of_nonneg_left hV_step (show 0 ≤ 1 - p * (1 - q) by nlinarith)]
  have hlt :
      max (eaoii r i + p * V 0 + (1 - p) * V (i + 1))
        (eaoii r i - lam + p * (1 - q) * V 0 + (1 - p * (1 - q)) * V (i + 1)) <
      max (eaoii r j + p * V 0 + (1 - p) * V (j + 1))
        (eaoii r j - lam + p * (1 - q) * V 0 + (1 - p * (1 - q)) * V (j + 1)) :=
    max_lt (h1.trans_le (le_max_left _ _)) (h2.trans_le (le_max_right _ _))
  dsimp only [V] at hlt
  change bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam i <
    bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam j
  linarith

/-- Equivalence `V(s_i) ≤ V(s_j) ↔ s_i ≤ s_j` (`lem:V_increasing`). -/
theorem bellmanPotential_le_iff_eaoii_le (lam : ℝ) (i j : ℕ) :
    bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam i ≤
      bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam j ↔ eaoii r i ≤ eaoii r j :=
  ((bellmanPotential_strictMono hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam).le_iff_le).trans
    (eaoii_strictMono hr₀ hr₁).le_iff_le.symm

/-- Equivalence `V(s_i) < V(s_j) ↔ s_i < s_j` (`lem:V_increasing`). -/
theorem bellmanPotential_lt_iff_eaoii_lt (lam : ℝ) (i j : ℕ) :
    bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam i <
      bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam j ↔ eaoii r i < eaoii r j :=
  ((bellmanPotential_strictMono hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam).lt_iff_lt).trans
    (eaoii_strictMono hr₀ hr₁).lt_iff_lt.symm

/-- Lemma 2 (`lem:V_increasing`): `V(s_i)` is an increasing function with respect to `s_i`. -/
theorem bellmanPotential_mono_of_eaoii_le (lam : ℝ) {i j : ℕ} (hs : eaoii r i ≤ eaoii r j) :
    bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam i ≤
      bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam j :=
  (bellmanPotential_le_iff_eaoii_le hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam i j).mpr hs

/-- Marginal Bellman advantage `ΔV(s_k) = V^1(s_k) - V^0(s_k)` (`main.tex:312-316`). -/
noncomputable def bellmanAdvantage {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (lam : ℝ) (k : ℕ) : ℝ :=
  marginalAverageQValue (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam
    (bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam) k

/-- Definitional formula for `bellmanAdvantage`. -/
lemma bellmanAdvantage_def (lam : ℝ) :
    bellmanAdvantage hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam =
      marginalAverageQValue (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam
        (bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam) := by rfl

/-- Pointwise evaluation of `bellmanAdvantage`. -/
@[simp, grind =]
lemma bellmanAdvantage_apply (lam : ℝ) (k : ℕ) :
    bellmanAdvantage hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam k =
      marginalAverageQValue (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam
        (bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam) k := by rfl

/-- Closed-form expression `ΔV(s_k) = -λ + p q V(s_{k+1})` (`main.tex:316` with `V(s_0) = 0`). -/
theorem bellmanAdvantage_eq (lam : ℝ) (k : ℕ) :
    bellmanAdvantage hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam k =
      -lam + p * q * bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam (k + 1) := by
  rw [bellmanAdvantage_apply, marginalAverageQValue_eaoii,
    bellmanPotential_zero hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam, sub_zero]

/-- Strict monotonicity of `ΔV(s_k)` (`main.tex:318`). -/
theorem bellmanAdvantage_strictMono (lam : ℝ) :
    StrictMono (bellmanAdvantage hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam) := fun i j hij ↦ by
  rw [bellmanAdvantage_eq, bellmanAdvantage_eq]
  have hV := bellmanPotential_strictMono hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam (Nat.add_lt_add_right hij 1)
  linarith [mul_lt_mul_of_pos_left hV (mul_pos hp₀ hq₀)]

/-- Extended Bellman threshold in `ℕ∞`: `sInf` of all `k : ℕ` where `0 ≤ ΔV(s_k)`
(`⊤` if none). -/
noncomputable def bellmanThreshold {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (lam : ℝ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | 0 ≤ bellmanAdvantage hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam k})

/-- Definitional formula for `bellmanThreshold`. -/
lemma bellmanThreshold_def (lam : ℝ) :
    bellmanThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam =
      sInf ((Nat.cast : ℕ → ℕ∞) ''
        {k : ℕ | 0 ≤ bellmanAdvantage hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam k}) := by rfl

/-- Below `bellmanThreshold`, the marginal advantage `ΔV(s_k)` is strictly negative. -/
theorem bellmanAdvantage_neg_of_lt (lam : ℝ) {k : ℕ}
    (hk : (k : ℕ∞) < bellmanThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam) :
    bellmanAdvantage hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam k < 0 := by
  by_contra hge; rw [bellmanThreshold_def] at hk
  exact not_le_of_gt hk (sInf_le ⟨k, le_of_not_gt hge, rfl⟩)

/-- Below `bellmanThreshold`, the prescribed action is passive (`false`). -/
theorem thresholdPolicy_bellmanThreshold_of_lt (lam : ℝ) {k : ℕ}
    (hk : (k : ℕ∞) < bellmanThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam) :
    thresholdPolicy (bellmanThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam) k = false := by
  simp [thresholdPolicy_apply, not_le.mpr hk]

/-- At or above `bellmanThreshold`, the marginal advantage `ΔV(s_k)` is nonnegative. -/
theorem bellmanAdvantage_nonneg_of_le (lam : ℝ) {k : ℕ}
    (hk : bellmanThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam ≤ (k : ℕ∞)) :
    0 ≤ bellmanAdvantage hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam k := by
  by_contra hneg
  have hlb : ((k + 1 : ℕ) : ℕ∞) ≤ bellmanThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam := by
    rw [bellmanThreshold_def]; refine le_sInf ?_; rintro _ ⟨m, hm, rfl⟩
    rw [Set.mem_ofPred_eq] at hm; refine Nat.cast_le.mpr ?_; by_contra hmk
    linarith [(bellmanAdvantage_strictMono hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam).monotone
      (by omega : m ≤ k)]
  have := Nat.cast_le.mp (hlb.trans hk); omega

/-- At or above `bellmanThreshold`, the prescribed action is active (`true`). -/
theorem thresholdPolicy_bellmanThreshold_of_le (lam : ℝ) {k : ℕ}
    (hk : bellmanThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam ≤ (k : ℕ∞)) :
    thresholdPolicy (bellmanThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam) k = true := by
  simp [thresholdPolicy_apply, hk]

/-- `thresholdPolicy (bellmanThreshold ...)` is a canonical Bellman-maximizing policy. -/
theorem isCanonicalPolicy_bellmanThreshold (lam : ℝ) :
    IsCanonicalPolicy (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam
      (bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)
      (bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)
      (thresholdPolicy (bellmanThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)) := by
  refine ⟨satisfiesACOE_bellman hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam, fun k ↦ ?_⟩
  rw [satisfiesACOE_bellman hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam k, averageBellmanOp_bool_apply]
  rcases lt_or_ge (k : ℕ∞) (bellmanThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam) with hk | hk
  · rw [thresholdPolicy_bellmanThreshold_of_lt hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam hk]
    have hadv := bellmanAdvantage_neg_of_lt hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam hk
    rw [bellmanAdvantage_apply, marginalAverageQValue_apply] at hadv
    exact max_eq_left (by linarith)
  · rw [thresholdPolicy_bellmanThreshold_of_le hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam hk]
    have hadv := bellmanAdvantage_nonneg_of_le hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam hk
    rw [bellmanAdvantage_apply, marginalAverageQValue_apply] at hadv
    exact max_eq_right (by linarith)

/-- Finite-horizon causal expected total reward upper bound for any causal jamming policy `φ`. -/
theorem integral_sum_singleStepReward_le (lam : ℝ) (φ : CausalJammingPolicy)
    [∀ n, IsMarkovKernel (φ n)] (k₀ T : ℕ) :
    ∫ ω, (∑ t ∈ Finset.range T, singleStepReward r lam (ω t).1 (ω t).2)
        ∂(causalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ k₀) ≤
      (T : ℝ) * bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam +
        2 * ‖bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam‖ := by
  let μ := causalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ k₀
  let V := bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam
  let θ := bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam
  have hprob : IsProbabilityMeasure μ :=
    instIsProbabilityMeasureCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ k₀
  have hV_le (k : ℕ) : |V k| ≤ ‖V‖ := Real.norm_eq_abs (V k) ▸ V.norm_coe_le_norm k
  have hint_R (t : ℕ) : Integrable (fun ω ↦ singleStepReward r lam (ω t).1 (ω t).2) μ :=
    integrable_traj_coord (fun z ↦ abs_singleStepReward_le hr₀ hr₁ lam z.1 z.2) t
  have hint_V (t : ℕ) : Integrable (fun ω ↦ V (ω t).1) μ :=
    integrable_traj_coord (fun z ↦ hV_le z.1) t
  have hint_KV (t : ℕ) : Integrable (fun ω ↦ jammingExpOp hp₀ hp₁ hq₀ hq₁ (ω t).2 V (ω t).1) μ :=
    integrable_traj_coord (fun z ↦
      (isMarkovExpectationOp_jammingExpOp hp₀ hp₁ hq₀ hq₁ z.2).abs_apply_le hV_le z.1) t
  have htel (N : ℕ) : ∫ ω, (∑ t ∈ Finset.range N, singleStepReward r lam (ω t).1 (ω t).2) ∂μ ≤
      (N : ℝ) * θ + V k₀ - ∫ ω, V (ω N).1 ∂μ := by
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, integral_zero, Nat.cast_zero, zero_mul,
        zero_add]
      rw [integral_causalPolicyLaw_zero_state hp₀ hp₁ hq₀ hq₁ φ k₀ V, sub_self]
    | succ N ih =>
      have hint_sum : Integrable (fun ω ↦
          ∑ t ∈ Finset.range N, singleStepReward r lam (ω t).1 (ω t).2) μ := by
        clear ih; induction N with
        | zero => simp
        | succ m ihm => simp_rw [Finset.sum_range_succ]; exact ihm.add (hint_R m)
      simp_rw [Finset.sum_range_succ]; rw [integral_add hint_sum (hint_R N)]
      have hpt (ω : ℕ → ℕ × Bool) : singleStepReward r lam (ω N).1 (ω N).2 ≤
          θ + V (ω N).1 - jammingExpOp hp₀ hp₁ hq₀ hq₁ (ω N).2 V (ω N).1 := by
        have hle := (le_csSup (bddAbove_range_averageQValue_of_finite _ _ _ _ _ _)
          (Set.mem_range_self (ω N).2)).trans_eq
          (satisfiesACOE_bellman hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam (ω N).1).symm
        have hrew := netReward_eaoii_eq_singleStepReward r lam (ω N).1 (ω N).2
        rw [averageQValue_apply] at hle; rw [netReward_apply] at hrew; linarith
      have hint1 : Integrable (fun ω ↦ θ + V (ω N).1) μ := (integrable_const θ).add (hint_V N)
      have hint2 : Integrable
          (fun ω ↦ θ + V (ω N).1 - jammingExpOp hp₀ hp₁ hq₀ hq₁ (ω N).2 V (ω N).1) μ :=
        hint1.sub (hint_KV N)
      have hstep := (integral_mono (hint_R N) hint2 hpt).trans_eq <| by
        rw [integral_sub hint1 (hint_KV N), integral_add (integrable_const θ) (hint_V N),
          integral_const, smul_eq_mul, probReal_univ, one_mul,
          ← integral_causalPolicyLaw_succ_state hp₀ hp₁ hq₀ hq₁ φ k₀ N V ⟨‖V‖, hV_le⟩]
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; linarith
  have hnorm := norm_integral_le_of_norm_le_const (μ := μ) (C := ‖V‖)
    (Filter.Eventually.of_forall fun ω : ℕ → ℕ × Bool ↦ V.norm_coe_le_norm (ω T).1)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at hnorm
  linarith [htel T, (le_abs_self _).trans (hV_le k₀), neg_le_of_abs_le hnorm]

/-- Universal POMDP upper bound: for every causal jamming policy `φ` and initial state `k₀ : ℕ`,
`avgCausalReward ... φ k₀ ≤ bellmanGain ... lam`. -/
theorem avgCausalReward_le_bellmanGain (lam : ℝ) (φ : CausalJammingPolicy)
    [∀ n, IsMarkovKernel (φ n)] (k₀ : ℕ) :
    avgCausalReward hp₀ hp₁ hq₀ hq₁ r lam φ k₀ ≤ bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam := by
  let μ := causalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ k₀
  let V := bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam
  let θ := bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam
  let B := 1 / (2 * r) + |lam|
  have hprob : IsProbabilityMeasure μ :=
    instIsProbabilityMeasureCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ k₀
  have hf_bdd : ∀ᶠ T : ℕ in atTop,
      finiteHorizonCausalAvg hp₀ hp₁ hq₀ hq₁ r lam φ k₀ T ∈ Set.Icc (-B) B := by
    filter_upwards [eventually_gt_atTop 0] with T hT
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    rw [Set.mem_Icc, ← abs_le, finiteHorizonCausalAvg_def, abs_mul,
      abs_of_pos (one_div_pos.mpr hT_pos)]
    have hsum (ω : ℕ → ℕ × Bool) :
        ‖∑ t ∈ Finset.range T, singleStepReward r lam (ω t).1 (ω t).2‖ ≤ (T : ℝ) * B := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun t _ ↦
        Real.norm_eq_abs _ ▸ abs_singleStepReward_le hr₀ hr₁ lam (ω t).1 (ω t).2).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; rfl
    have hint := norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hsum)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at hint
    exact (mul_le_mul_of_nonneg_left hint (one_div_nonneg.mpr hT_pos.le)).trans_eq
      (by field_simp [hT_pos.ne'])
  have hg_bdd : ∀ᶠ T : ℕ in atTop, θ + 2 * ‖V‖ / (T : ℝ) ∈ Set.Icc θ (θ + 2 * ‖V‖) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
    exact ⟨by linarith [div_nonneg (show 0 ≤ 2 * ‖V‖ by positivity) (by linarith : (0 : ℝ) ≤ T)],
      by linarith [div_le_self (show 0 ≤ 2 * ‖V‖ by positivity) hT1]⟩
  have hfg : finiteHorizonCausalAvg hp₀ hp₁ hq₀ hq₁ r lam φ k₀ ≤ᶠ[atTop]
      fun T : ℕ ↦ θ + 2 * ‖V‖ / (T : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with T hT
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    rw [finiteHorizonCausalAvg_def]
    exact (mul_le_mul_of_nonneg_left
      (integral_sum_singleStepReward_le hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam φ k₀ T)
      (one_div_nonneg.mpr hT_pos.le)).trans_eq
        (by dsimp only [θ, V]; field_simp [hT_pos.ne'])
  have hg_lim : Tendsto (fun T : ℕ ↦ θ + 2 * ‖V‖ / (T : ℝ)) atTop (𝓝 θ) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := θ)).add
      ((tendsto_const_nhds (x := (2 * ‖V‖ : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  rw [avgCausalReward_def]
  change liminf (finiteHorizonCausalAvg hp₀ hp₁ hq₀ hq₁ r lam φ k₀) atTop ≤ θ
  rw [← hg_lim.liminf_eq]
  exact Filter.liminf_le_liminf_of_eventually_le_of_mem_Icc hf_bdd hg_bdd hfg

/-- Exact identification of `bellmanGain` with the steady-state threshold reward at
`bellmanThreshold`. -/
theorem bellmanGain_eq_thresholdSteady (lam : ℝ) :
    bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam =
      avgEAoII p q r (bellmanThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam) -
        lam * avgActiveTime p q (bellmanThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam) := by
  let n := bellmanThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam
  let V := bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam
  have hces := tendsto_cesaro_of_satisfiesPolicyPoisson
    (isMarkovExpectationOp_jammingExpOp hp₀ hp₁ hq₀ hq₁)
    (isCanonicalPolicy_bellmanThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam).2
    (fun y ↦ Real.norm_eq_abs (V y) ▸ V.norm_coe_le_norm y) 0
  refine tendsto_nhds_unique (hces.congr fun T ↦ ?_)
    (tendsto_finiteHorizonCausalAvg_threshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam n 0)
  rw [finiteHorizonCausalAvg_stationary hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam (thresholdPolicy n) 0 T,
    one_div_mul_eq_div]
  simp_rw [netReward_eaoii_eq_singleStepReward]; rfl

/-- The causal jamming policy induced by `thresholdPolicy (bellmanThreshold ...)` achieves
`bellmanGain` from every initial state `k₀ : ℕ`. -/
theorem avgCausalReward_bellmanThreshold (lam : ℝ) (k₀ : ℕ) :
    avgCausalReward hp₀ hp₁ hq₀ hq₁ r lam
        (stationaryCausalPolicy
          (thresholdPolicy (bellmanThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam))) k₀ =
      bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam := by
  rw [avgCausalReward_threshold_eq hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam _ k₀,
    bellmanGain_eq_thresholdSteady]

/-- Steady-state comparison: every threshold `m : ℕ∞` achieves steady-state average reward at
most `bellmanGain`. -/
theorem thresholdSteady_le_bellmanGain (lam : ℝ) (m : ℕ∞) :
    avgEAoII p q r m - lam * avgActiveTime p q m ≤ bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam := by
  rw [← avgCausalReward_threshold_eq hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam m 0]
  exact avgCausalReward_le_bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam
    (stationaryCausalPolicy (thresholdPolicy m)) 0

/-- Theorem 1 (`theo:threshold_policy`, repaired over `ℕ∞` and verified over all causal POMDP
policies): for any `lam : ℝ`, there exists an extended threshold `n : ℕ∞` such that
`thresholdPolicy n` is a canonical Bellman policy and maximizes `avgCausalReward` over all causal
jamming policies `φ` from every initial state `k₀ : ℕ`. -/
theorem exists_optimal_thresholdPolicy (lam : ℝ) :
    ∃ n : ℕ∞,
      IsCanonicalPolicy (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam
        (bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)
        (bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam) (thresholdPolicy n) ∧
      ∀ (φ : CausalJammingPolicy) [∀ t, IsMarkovKernel (φ t)] (k₀ : ℕ),
        avgCausalReward hp₀ hp₁ hq₀ hq₁ r lam φ k₀ ≤
          avgCausalReward hp₀ hp₁ hq₀ hq₁ r lam
            (stationaryCausalPolicy (thresholdPolicy n)) k₀ := by
  refine ⟨bellmanThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam,
    isCanonicalPolicy_bellmanThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam, fun φ _ k₀ ↦ ?_⟩
  rw [avgCausalReward_bellmanThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam k₀]
  exact avgCausalReward_le_bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam φ k₀

private lemma bellmanPotential_le_of_gt {lam : ℝ} (hlam : q / (2 * r) < lam) (k : ℕ) :
    bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam k ≤ 1 / (2 * r * p) := by
  have hiter_le (t j : ℕ) : ((rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)^[t] 0) j ≤ 1 / (2 * r * p) := by
    induction t generalizing j with
    | zero => change (0 : ℝ) ≤ 1 / (2 * r * p); positivity
    | succ t ih =>
      let V := (rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)^[t] 0
      have hV0 : V 0 = 0 := rviOp_iterate_zero_at_zero hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam t
      have hV1 : 0 ≤ V 1 :=
        hV0 ▸ rviOp_iterate_zero_monotone hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam t (Nat.zero_le 1)
      have hbell (m : ℕ) :
          averageBellmanOp (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam
            V m = eaoii r m + (1 - p) * V (m + 1) := by
        rw [averageBellmanOp_bool_apply]
        have hmul := mul_le_mul_of_nonneg_left (ih (m + 1)) (mul_pos hp₀ hq₀).le
        have hsimp : p * q * (1 / (2 * r * p)) = q / (2 * r) := by field_simp [hp₀.ne', hr₀.ne']
        have hadv : marginalAverageQValue (fun x _ ↦ eaoii r x) actionCost
            (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam V m < 0 := by
          rw [marginalAverageQValue_eaoii, hV0, sub_zero]; linarith
        rw [marginalAverageQValue_apply] at hadv
        rw [max_eq_left (by linarith), averageQValue_eaoii_false, hV0, mul_zero, add_zero]
      rw [Function.iterate_succ_apply']
      change rviOp hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam V j ≤ 1 / (2 * r * p)
      rw [rviOp_apply, hbell j, hbell 0, eaoii_zero, zero_add]
      have hsum : 1 / (2 * r) + (1 - p) * (1 / (2 * r * p)) = 1 / (2 * r * p) := by
        field_simp [hp₀.ne', hr₀.ne']; ring
      linarith [eaoii_le hr₀ hr₁ j,
        mul_le_mul_of_nonneg_left (ih (j + 1)) (show 0 ≤ 1 - p by linarith),
        mul_nonneg (show 0 ≤ 1 - p by linarith) hV1]
  exact le_of_tendsto (tendsto_rviOp_iterate_zero_apply hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam k)
    (Eventually.of_forall fun t ↦ hiter_le t k)

private lemma bellmanAdvantage_le_neg_sub_of_gt {lam : ℝ} (hlam : q / (2 * r) < lam) (i : ℕ) :
    bellmanAdvantage hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam i ≤ -(lam - q / (2 * r)) := by
  rw [bellmanAdvantage_eq]
  have hmul := mul_le_mul_of_nonneg_left
    (bellmanPotential_le_of_gt hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hlam (i + 1)) (mul_pos hp₀ hq₀).le
  have hsimp : p * q * (1 / (2 * r * p)) = q / (2 * r) := by field_simp [hp₀.ne', hr₀.ne']
  linarith

/-- When `q / (2 * r) < lam`, `bellmanThreshold ... lam = ⊤`. -/
theorem bellmanThreshold_eq_top_of_gt {lam : ℝ} (hlam : q / (2 * r) < lam) :
    bellmanThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam = ⊤ := by
  rw [bellmanThreshold_def]
  have hempty : ((Nat.cast : ℕ → ℕ∞) ''
      {k : ℕ | 0 ≤ bellmanAdvantage hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam k}) = ∅ := by
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨k, hk, -⟩; linarith [bellmanAdvantage_le_neg_sub_of_gt hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hlam k]
  rw [hempty, sInf_empty]

/-- Counterexample to finite-`ℕ` threshold optimality in Theorem 1 when `q / (2 * r) < lam`:
every finite threshold `n : ℕ` fails `IsCanonicalPolicy` and strictly underperforms
`bellmanGain`. -/
theorem avgCausalReward_coe_lt_bellmanGain_of_gt {lam : ℝ} (hlam : q / (2 * r) < lam)
    (n k₀ : ℕ) :
    ¬ IsCanonicalPolicy (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam
        (bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)
        (bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam) (thresholdPolicy (n : ℕ∞)) ∧
      avgCausalReward hp₀ hp₁ hq₀ hq₁ r lam
        (stationaryCausalPolicy (thresholdPolicy (n : ℕ∞))) k₀ <
        bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam := by
  let V := bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam
  let θ := bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam
  let δ := lam - q / (2 * r)
  let Q := averageQValue (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁)
  have hfalse_eq (i : ℕ) : θ + V i = Q lam V i false := by
    have hacoe : θ + V i = _ := satisfiesACOE_bellman hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam i
    have hadv := bellmanAdvantage_le_neg_sub_of_gt hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hlam i
    rw [bellmanAdvantage_apply, marginalAverageQValue_apply] at hadv
    rw [hacoe, averageBellmanOp_bool_apply, max_eq_left (by linarith)]
  refine ⟨fun hcan ↦ ?_, ?_⟩
  · have hpoiss := hcan.2 n
    rw [show thresholdPolicy (n : ℕ∞) n = true by simp [thresholdPolicy_apply]] at hpoiss
    have hadv := bellmanAdvantage_le_neg_sub_of_gt hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hlam n
    rw [bellmanAdvantage_apply, marginalAverageQValue_apply] at hadv
    linarith [hfalse_eq n]
  · have hACOE_shift : SatisfiesACOE (fun x _ ↦ eaoii r x) actionCost
        (jammingExpOp hp₀ hp₁ hq₀ hq₁) (lam - δ) θ V := fun i ↦ by
      rw [averageBellmanOp_bool_apply]
      have hf : Q (lam - δ) V i false = Q lam V i false := by
        simp [Q, averageQValue_apply, actionCost_apply]
      have ht : Q (lam - δ) V i true = Q lam V i true + δ := by
        simp [Q, averageQValue_apply, actionCost_apply]; ring
      have hadv := bellmanAdvantage_le_neg_sub_of_gt hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hlam i
      rw [bellmanAdvantage_apply, marginalAverageQValue_apply] at hadv
      change θ + V i = max (Q (lam - δ) V i false) (Q (lam - δ) V i true)
      rw [hf, ht, max_eq_left (by dsimp [Q, δ] at *; linarith), ← hfalse_eq i]
    have hθ_eq := (bellman_unique_bcf hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ (lam - δ) θ hACOE_shift
      (bellmanPotential_zero hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)).1
    have hsteady := thresholdSteady_le_bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ (lam - δ) (n : ℕ∞)
    rw [← hθ_eq] at hsteady
    rw [avgCausalReward_threshold_eq hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam (n : ℕ∞) k₀]
    change avgEAoII p q r (n : ℕ∞) - lam * avgActiveTime p q (n : ℕ∞) < θ
    nlinarith [avgActiveTime_pos hp₀ hp₁ hq₀ hq₁ n, sub_pos.mpr hlam]

end BellmanTheory

end Papers.arxiv_2409_16794

end
