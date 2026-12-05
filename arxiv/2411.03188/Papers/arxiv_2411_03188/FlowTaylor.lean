module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Gelfreich, A. Vieiro, "On exponentially
   accurate approximation of a near the identity map by an autonomous flow", arXiv:2411.03188,
   https://arxiv.org/abs/2411.03188v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import Papers.arxiv_2411_03188.VectorFieldBounds

import PaperLib.Analysis.BanachHolomorphic.Analyticity
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Autonomous Flows of Holomorphic Vector Fields and Taylor Jet Expansions

This module develops the autonomous ODE flow theory and Taylor jet expansion used in the proof of
Theorem 1 (`\label{Thm:alaNeishtadt}`, `main.tex:120, 217-256`) and Remark 2 (`main.tex:298-323`)
of V. Gelfreich and A. Vieiro, *"On exponentially accurate approximation of a near the identity
map by an autonomous flow"* (`arXiv:2411.03188`):

1. **Canonical autonomous ODE flow (`autonomousFlow`, `flowTimeOne`)**:
   - for a complex differentiable vector field `V : E → E` on an open set `U ⊆ E` into a complex
     Banach space `E`, `autonomousFlow V t x₀` (`\Phi^t_V(x_0)`, `main.tex:120`) is the unique
     trajectory value at time `t \ge 0` solving `\dot{x} = V(x)` with `x(0) = x_0`,
   - Picard–Lindelöf existence on `[0, T]` whenever `ball x₀ r ⊆ U`, `‖V x‖ ≤ M` on `U`, and
     `M * T < r` (`exists_isLocalForwardODESol_of_norm_le`, `autonomousFlow_isLocalForwardODESol`),
   - orbit displacement bound `\|\Phi^t_V(x_0) - x_0\| \le M t` (`norm_autonomousFlow_sub_le`,
     `main.tex:217-220`),
   - flow group and iteration property `\Phi^k_V(x_0) = (\Phi^1_V)^{[k]}(x_0)`
     (`autonomousFlow_natCast_eq_iterate_flowTimeOne`, `main.tex:242`).
2. **Holomorphic dependence on the complex parameter `\mu`
   (`differentiableOn_mu_autonomousFlow`)**:
   via uniform convergence of explicit Euler polygonal approximations on `\mathrm{ball}\ 0\ R_\mu`
   and `TendstoUniformlyOn.differentiableOn`, `\mu \mapsto \Phi^t_{V_\mu}(x_0)` is complex
   differentiable on `\mathrm{ball}\ 0\ R_\mu` (`main.tex:221, 264`).
3. **Lie derivatives (`lieDerivVec`, `iterLieDeriv`) and Taylor expansion of `\Phi^t_V(x_0)` in `t`
   (`norm_autonomousFlow_sub_taylorSum_le`)**:
   - `L_a g(x) = \mathrm{fderiv}\ \mathbb{C}\ g\ x\ (a(x))` and `L_V^k \xi` (`main.tex:231-236`),
   - telescoping Taylor remainder bound (`\label{Eq:PhiY}`, `main.tex:234-236`):
     `\|\Phi^t_V(x_0) - \sum_{k=0}^m \frac{t^k}{k!} (L_V^k \xi)(x_0)\| \le B \frac{t^{m+1}}{m!}`,
   - Cauchy inductive bound `\|(L_V^k \xi)(x)\| \le M (2M/\sigma)^{k-1}` on shrinking balls.

## Main declarations

- `Papers.arxiv_2411_03188.autonomousFlow`, `Papers.arxiv_2411_03188.flowTimeOne`:
  autonomous ODE flow `\Phi^t_V` and time-one map `\Phi^1_V`.
- `Papers.arxiv_2411_03188.autonomousFlow_isLocalForwardODESol`,
  `Papers.arxiv_2411_03188.norm_autonomousFlow_sub_le`,
  `Papers.arxiv_2411_03188.autonomousFlow_natCast_eq_iterate_flowTimeOne`:
  existence, displacement bound, and integer-time iteration identity.
- `Papers.arxiv_2411_03188.differentiableOn_mu_autonomousFlow`: complex differentiability of
  `\mu \mapsto \Phi^t_{V_\mu}(x_0)`.
- `Papers.arxiv_2411_03188.lieDerivVec`, `Papers.arxiv_2411_03188.iterLieDeriv`:
  directional Lie derivative `L_a g` and iterated Lie derivative `L_V^k \xi`.
- `Papers.arxiv_2411_03188.norm_autonomousFlow_sub_taylorSum_le`: Taylor expansion of
  `\Phi^t_V(x_0)` in `t` up to order `m`.
- `Papers.arxiv_2411_03188.norm_autonomousFlow_sub_autonomousFlow_le`: Grönwall stability bound
  comparing flows of two nearby vector fields (`main.tex:251-255`).

## Source correspondence

- `main.tex` (`arXiv:2411.03188`):
  - Line 120: `autonomousFlow`, `flowTimeOne`.
  - Lines 217–220: `autonomousFlow_isLocalForwardODESol`, `norm_autonomousFlow_sub_le`.
  - Lines 231–236: `lieDerivVec`, `iterLieDeriv`,
    `norm_autonomousFlow_sub_taylorSum_le`.
  - Line 242: `autonomousFlow_natCast_eq_iterate_flowTimeOne`.
  - Lines 251–255: `norm_autonomousFlow_sub_autonomousFlow_le`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function Metric Real Set
open scoped BigOperators ContDiff NNReal Topology

namespace Papers.arxiv_2411_03188

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### 1. Local Lipschitz Regularity of Holomorphic Vector Fields and Canonical Flow -/

/-- If `V : E → E` is complex differentiable on `ball x₀ r` (`0 < a < r`) and satisfies
`‖V x‖ ≤ M` (`0 ≤ M`) on `ball x₀ r`, then `V` is Lipschitz on `closedBall x₀ a` with Lipschitz
constant `2 * M / ((r - a) / 2)`. -/
theorem lipschitzOnWith_closedBall_of_differentiableOn_ball {V : E → E} {x₀ : E} {a r M : ℝ}
    (hM : 0 ≤ M) (har : a < r) (hV : DifferentiableOn ℂ V (ball x₀ r))
    (hbound : ∀ x ∈ ball x₀ r, ‖V x‖ ≤ M) :
    LipschitzOnWith (Real.toNNReal (2 * M / ((r - a) / 2))) V (closedBall x₀ a) := by
  let ρ : ℝ := (r - a) / 2
  have hρ : 0 < ρ := half_pos (sub_pos.mpr har)
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro y hy x hx
  rw [Real.coe_toNNReal _ (by positivity)]
  rcases lt_or_ge (dist y x) ρ with hlt | hge
  · have hsub : ball x ρ ⊆ ball x₀ r := fun z hz ↦ by
      rw [mem_ball] at hz ⊢
      rw [mem_closedBall] at hx
      calc dist z x₀ ≤ dist z x + dist x x₀ := dist_triangle z x x₀
        _ < ρ + a := add_lt_add_of_lt_of_le hz hx
        _ < r := by dsimp [ρ]; linarith
    have hmaps : MapsTo V (ball x ρ) (closedBall (V x) (2 * M)) := fun z hz ↦ by
      rw [mem_closedBall, dist_eq_norm]
      calc ‖V z - V x‖ ≤ ‖V z‖ + ‖V x‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hbound z (hsub hz)) (hbound x (hsub (mem_ball_self hρ)))
        _ = 2 * M := by ring
    exact Complex.dist_le_div_mul_dist_of_mapsTo_ball (hV.mono hsub) hmaps hlt
  · have hx_ball : x ∈ ball x₀ r := closedBall_subset_ball har hx
    have hy_ball : y ∈ ball x₀ r := closedBall_subset_ball har hy
    calc dist (V y) (V x) = ‖V y - V x‖ := dist_eq_norm _ _
      _ ≤ ‖V y‖ + ‖V x‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hbound y hy_ball) (hbound x hx_ball)
      _ = (2 * M / ρ) * ρ := by field_simp [hρ.ne']; ring
      _ ≤ (2 * M / ρ) * dist y x := mul_le_mul_of_nonneg_left hge (by positivity)

/-- Any complex differentiable vector field `V : E → E` on an open set `U ⊆ E` is locally
Lipschitz on `U`. -/
theorem locallyLipschitzOn_of_differentiableOn {U : Set E} (hU : IsOpen U) {V : E → E}
    (hV : DifferentiableOn ℂ V U) :
    LocallyLipschitzOn U V := by
  intro x₀ hx₀
  have hcont : ContinuousAt V x₀ := hV.continuousOn.continuousAt (hU.mem_nhds hx₀)
  obtain ⟨r₁, hr₁, hball₁⟩ := isOpen_iff.mp hU x₀ hx₀
  obtain ⟨r₂, hr₂, hbound₂⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hr_sub_U : ball x₀ r ⊆ U :=
    (ball_subset_ball (min_le_left r₁ r₂)).trans hball₁
  have hr_bound : ∀ y ∈ ball x₀ r, ‖V y‖ ≤ ‖V x₀‖ + 1 := fun y hy ↦ by
    have hy₂ : dist y x₀ < r₂ := (mem_ball.mp hy).trans_le (min_le_right r₁ r₂)
    have hdist := hbound₂ hy₂
    rw [dist_eq_norm] at hdist
    calc ‖V y‖ ≤ ‖V y - V x₀‖ + ‖V x₀‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + ‖V x₀‖ := add_le_add hdist.le le_rfl
      _ = ‖V x₀‖ + 1 := add_comm _ _
  have har : r / 2 < r := half_lt_self hr
  have hM : 0 ≤ ‖V x₀‖ + 1 := by positivity
  refine ⟨_, closedBall x₀ (r / 2),
    nhdsWithin_le_nhds (closedBall_mem_nhds x₀ (half_pos hr)),
    lipschitzOnWith_closedBall_of_differentiableOn_ball hM har (hV.mono hr_sub_U) hr_bound⟩

/-- **Autonomous flow `\Phi^t_V(x_0)` (`main.tex:120`)**: if there exists an open domain `U ⊆ E`
on which `V` is complex differentiable and a forward trajectory `\gamma : \mathbb{R} \to E` solving
`ODE.IsLocalForwardODESol V U x₀ t \gamma`, `autonomousFlow V t x₀` evaluates `\gamma(t)`;
otherwise it defaults to `x₀`. By local-Lipschitz uniqueness, this value is independent of the
choice of open domain `U` and trajectory `\gamma`. -/
noncomputable def autonomousFlow (V : E → E) (t : ℝ) (x₀ : E) : E := by
  classical
  exact if h : ∃ U : Set E, IsOpen U ∧ DifferentiableOn ℂ V U ∧
      ∃ γ : ℝ → E, ODE.IsLocalForwardODESol V U x₀ t γ then
    (Classical.choose (Classical.choose_spec h).2.2) t
  else x₀

/-- Time-one flow map `\Phi^1_V(x_0)` (`main.tex:131, 138`). -/
noncomputable def flowTimeOne (V : E → E) (x₀ : E) : E :=
  autonomousFlow V 1 x₀

theorem flowTimeOne_def (V : E → E) (x₀ : E) :
    flowTimeOne V x₀ = autonomousFlow V 1 x₀ := by
  rfl

@[simp, grind =]
theorem autonomousFlow_zero (V : E → E) (x₀ : E) :
    autonomousFlow V 0 x₀ = x₀ := by
  classical
  unfold autonomousFlow
  split_ifs with h
  · exact (Classical.choose_spec (Classical.choose_spec h).2.2).apply_zero
  · rfl

/-- If `\gamma` is a forward trajectory of a holomorphic vector field `V` on an open set `U` over
`[0, T]`, then `autonomousFlow V t x₀ = \gamma t` for every `t \in [0, T]`. -/
theorem autonomousFlow_eq_of_isLocalForwardODESol {U : Set E} (hU : IsOpen U) {V : E → E}
    (hV : DifferentiableOn ℂ V U) {x₀ : E} {T : ℝ} {γ : ℝ → E}
    (hγ : ODE.IsLocalForwardODESol V U x₀ T γ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    autonomousFlow V t x₀ = γ t := by
  classical
  have hγt : ODE.IsLocalForwardODESol V U x₀ t γ := hγ.restrict_Icc ht.1 ht.2
  have hex : ∃ U' : Set E, IsOpen U' ∧ DifferentiableOn ℂ V U' ∧
      ∃ γ' : ℝ → E, ODE.IsLocalForwardODESol V U' x₀ t γ' :=
    ⟨U, hU, hV, γ, hγt⟩
  unfold autonomousFlow
  split_ifs
  let U' := Classical.choose hex
  have hU' : IsOpen U' := (Classical.choose_spec hex).1
  have hV' : DifferentiableOn ℂ V U' := (Classical.choose_spec hex).2.1
  let γ' := Classical.choose (Classical.choose_spec hex).2.2
  have hγ' : ODE.IsLocalForwardODESol V U' x₀ t γ' :=
    Classical.choose_spec (Classical.choose_spec hex).2.2
  have hU_union : IsOpen (U ∪ U') := hU.union hU'
  have hV_union : DifferentiableOn ℂ V (U ∪ U') := by
    intro z hz
    rcases hz with hzU | hzU'
    · exact (hV.differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt
    · exact (hV'.differentiableAt (hU'.mem_nhds hzU')).differentiableWithinAt
  have hlip : LocallyLipschitzOn (U ∪ U') V :=
    locallyLipschitzOn_of_differentiableOn hU_union hV_union
  have heq := ODE.eqOn_Icc_of_locallyLipschitzOn hlip
    (hγ'.mono_domain subset_union_right) (hγt.mono_domain subset_union_left)
  exact heq ⟨ht.1, le_rfl⟩

/-- If `\gamma` is a forward trajectory of `V` on `U` over `[0, T]`, then
`t \mapsto autonomousFlow V t x₀` is a forward trajectory of `V` on `U` over `[0, T]`. -/
theorem isLocalForwardODESol_autonomousFlow_of_exists {U : Set E} (hU : IsOpen U) {V : E → E}
    (hV : DifferentiableOn ℂ V U) {x₀ : E} {T : ℝ} {γ : ℝ → E}
    (hγ : ODE.IsLocalForwardODESol V U x₀ T γ) :
    ODE.IsLocalForwardODESol V U x₀ T (fun t ↦ autonomousFlow V t x₀) :=
  hγ.congr fun _ ht ↦ autonomousFlow_eq_of_isLocalForwardODESol hU hV hγ ht

/-- **Semigroup property of `autonomousFlow`**: if `t \mapsto \Phi^t_V(x_0)` is a forward
trajectory on `[0, s + t]` (`s, t \ge 0`), then
`\Phi^{s + t}_V(x_0) = \Phi^t_V(\Phi^s_V(x_0))`. -/
theorem autonomousFlow_add_of_isLocalForwardODESol {U : Set E} (hU : IsOpen U) {V : E → E}
    (hV : DifferentiableOn ℂ V U) {x₀ : E} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {γ : ℝ → E} (hγ : ODE.IsLocalForwardODESol V U x₀ (s + t) γ) :
    autonomousFlow V (s + t) x₀ = autonomousFlow V t (autonomousFlow V s x₀) := by
  have hs_mem : s ∈ Icc 0 (s + t) := ⟨hs, by linarith⟩
  have hst_mem : s + t ∈ Icc 0 (s + t) := ⟨by linarith, le_rfl⟩
  have hshift : ODE.IsLocalForwardODESol V U (γ s) t (fun τ ↦ γ (τ + s)) := by
    have h1 := hγ.shift hs_mem
    rwa [add_sub_cancel_left] at h1
  rw [autonomousFlow_eq_of_isLocalForwardODESol hU hV hγ hst_mem,
    autonomousFlow_eq_of_isLocalForwardODESol hU hV hγ hs_mem,
    autonomousFlow_eq_of_isLocalForwardODESol hU hV hshift ⟨ht, le_rfl⟩, add_comm]

/-- **Integer-time iteration property (`main.tex:242`)**: if `t \mapsto \Phi^t_V(x_0)` is a forward
trajectory on `[0, m]`, then `\Phi^k_V(x_0) = (\Phi^1_V)^{[k]}(x_0)` for every `k \le m`. -/
theorem autonomousFlow_natCast_eq_iterate_flowTimeOne {U : Set E} (hU : IsOpen U) {V : E → E}
    (hV : DifferentiableOn ℂ V U) {x₀ : E} {m : ℕ} {γ : ℝ → E}
    (hγ : ODE.IsLocalForwardODESol V U x₀ (m : ℝ) γ) :
    ∀ k ≤ m, autonomousFlow V (k : ℝ) x₀ = (flowTimeOne V)^[k] x₀ := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hkm
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
    have hγ_k1 : ODE.IsLocalForwardODESol V U x₀ ((k : ℝ) + 1) γ := by
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [← hcast]
      exact hγ.restrict_Icc (by positivity) hk_le
    rw [Function.iterate_succ_apply', ← ih (by omega), flowTimeOne_def,
      ← autonomousFlow_add_of_isLocalForwardODESol hU hV (Nat.cast_nonneg k) zero_le_one hγ_k1,
      Nat.cast_add, Nat.cast_one]

/-! ### 2. Picard–Lindelöf Existence on `[0, T]` and Orbit Bounds -/

section PicardExistence

variable [CompleteSpace E]

/-- **Picard–Lindelöf existence on `[0, T]` under ball trapping (`main.tex:217-220`)**:
if `V` is complex differentiable on an open set `U ⊆ E`, `‖V x‖ ≤ M` (`0 ≤ M`) on `ball x₀ r ⊆ U`,
and `M * T < r` (`0 ≤ T`), then `t \mapsto autonomousFlow V t x₀` is a forward trajectory of `V`
on `[0, T]` staying in `ball x₀ r ⊆ U` and satisfying `‖autonomousFlow V t x₀ - x₀‖ ≤ M * t`
for all `t \in [0, T]`. -/
theorem autonomousFlow_isLocalForwardODESol {U : Set E} {V : E → E}
    (hV : DifferentiableOn ℂ V U) {x₀ : E} {r M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hball : ball x₀ r ⊆ U)
    (hbound : ∀ x ∈ ball x₀ r, ‖V x‖ ≤ M) (hMT : M * T < r) :
    ODE.IsLocalForwardODESol V (ball x₀ r) x₀ T (fun t ↦ autonomousFlow V t x₀) ∧
      ODE.IsLocalForwardODESol V U x₀ T (fun t ↦ autonomousFlow V t x₀) ∧
      ∀ t ∈ Icc 0 T, ‖autonomousFlow V t x₀ - x₀‖ ≤ M * t := by
  have hr : 0 < r := lt_of_le_of_lt (by positivity) hMT
  let a_val : ℝ := (M * T + r) / 2
  have ha_pos : 0 < a_val := by dsimp [a_val]; linarith [mul_nonneg hM hT]
  have hMT_lt_a : M * T < a_val := by dsimp [a_val]; linarith
  have ha_lt_r : a_val < r := by dsimp [a_val]; linarith
  have hcb_sub_ball : closedBall x₀ a_val ⊆ ball x₀ r := closedBall_subset_ball ha_lt_r
  have hlip_cb := lipschitzOnWith_closedBall_of_differentiableOn_ball hM ha_lt_r
    (hV.mono hball) hbound
  let a : ℝ≥0 := ⟨a_val, ha_pos.le⟩
  let L : ℝ≥0 := ⟨M, hM⟩
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  have hbound_cb : ∀ w ∈ closedBall x₀ (a : ℝ), ‖V w‖ ≤ (L : ℝ) :=
    fun w hw ↦ hbound w (hcb_sub_ball hw)
  have hmul : (L : ℝ) * max (T - (t₀ : ℝ)) ((t₀ : ℝ) - 0) ≤ (a : ℝ) - (0 : ℝ≥0) := by
    change M * max (T - 0) (0 - 0) ≤ a_val - 0
    rw [sub_zero, sub_self, max_eq_left hT]
    exact (sub_zero a_val).symm ▸ hMT_lt_a.le
  have hpl := IsPicardLindelof.of_time_independent (t₀ := t₀) (r := (0 : ℝ≥0))
    hbound_cb hlip_cb hmul
  have hx₀_mem : x₀ ∈ closedBall x₀ ((0 : ℝ≥0) : ℝ) := mem_closedBall_self le_rfl
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hpl hx₀_mem
  have hγ_ball : ODE.IsLocalForwardODESol V (ball x₀ r) x₀ T α.compProj := by
    refine ⟨hT, ?_, fun s _ ↦ hcb_sub_ball (α.compProj_mem_closedBall hpl.mul_max_le),
      fun t ht ↦ ?_⟩
    · change α.compProj t₀.1 = x₀
      rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
    · refine (ODE.hasDerivWithinAt_picard_Icc t₀.2 hpl.continuousOn_uncurry
        α.continuous_compProj.continuousOn (fun _ _ ↦ α.compProj_mem_closedBall hpl.mul_max_le)
        x₀ ht).congr_of_mem (fun t' ht' ↦ ?_) ht
      nth_rw 1 [← hα]
      rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
  have hflow_ball :
      ODE.IsLocalForwardODESol V (ball x₀ r) x₀ T (fun t ↦ autonomousFlow V t x₀) :=
    isLocalForwardODESol_autonomousFlow_of_exists isOpen_ball (hV.mono hball) hγ_ball
  refine ⟨hflow_ball, hflow_ball.mono_domain hball, fun t ht ↦ ?_⟩
  have hflow_t : ODE.IsLocalForwardODESol V (ball x₀ r) x₀ t (fun s ↦ autonomousFlow V s x₀) :=
    hflow_ball.restrict_Icc ht.1 ht.2
  have hdiff : ∀ s ∈ Ico 0 t,
      HasDerivWithinAt (fun τ ↦ autonomousFlow V τ x₀)
        (V (autonomousFlow V s x₀)) (Ici s) s :=
    fun s hs ↦ hflow_t.hasDerivWithinAt_Ici hs
  have hnorm_le : ∀ s ∈ Ico 0 t, ‖V (autonomousFlow V s x₀)‖ ≤ M :=
    fun s hs ↦ hbound _ (hflow_t.mem_domain ⟨hs.1, hs.2.le⟩)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun τ ↦ autonomousFlow V τ x₀) (f' := fun s ↦ V (autonomousFlow V s x₀))
    (s := Icc 0 t) (C := M)
    (fun s hs ↦ hflow_t.hasDerivWithinAt hs)
    (fun s hs ↦ hbound _ (hflow_t.mem_domain hs))
    (convex_Icc 0 t) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
  simpa [autonomousFlow_zero, Real.norm_of_nonneg ht.1] using hmvt

/-- Displacement bound `\|\Phi^t_V(x_0) - x_0\| \le M t` (`main.tex:219`). -/
theorem norm_autonomousFlow_sub_le {U : Set E} {V : E → E}
    (hV : DifferentiableOn ℂ V U) {x₀ : E} {r M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hball : ball x₀ r ⊆ U)
    (hbound : ∀ x ∈ ball x₀ r, ‖V x‖ ≤ M) (hMT : M * T < r)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖autonomousFlow V t x₀ - x₀‖ ≤ M * t :=
  (autonomousFlow_isLocalForwardODESol hV hM hT hball hbound hMT).2.2 t ht

/-! ### 3. Holomorphic Dependence of `\Phi^t_{V_\mu}(x_0)` on `\mu` via Euler Polygonal Limits -/

/-- Single explicit Euler step `x + h V(x)` with step size `h \in \mathbb{R}`. -/
private noncomputable def eulerStep (V : E → E) (h : ℝ) (x : E) : E :=
  x + (h : ℂ) • V x

/-- `k`-th explicit Euler iterate with step size `h = t / (N + 1)` starting at `x₀`. -/
private noncomputable def eulerApprox (V : E → E) (t : ℝ) (x₀ : E) (N k : ℕ) : E :=
  ((eulerStep V (t / ((N + 1 : ℕ) : ℝ)))^[k]) x₀

omit [CompleteSpace E] in
private theorem eulerApprox_zero (V : E → E) (t : ℝ) (x₀ : E) (N : ℕ) :
    eulerApprox V t x₀ N 0 = x₀ := rfl

omit [CompleteSpace E] in
private theorem eulerApprox_succ (V : E → E) (t : ℝ) (x₀ : E) (N k : ℕ) :
    eulerApprox V t x₀ N (k + 1) =
      eulerApprox V t x₀ N k +
        ((t / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) • V (eulerApprox V t x₀ N k) := by
  unfold eulerApprox
  rw [Function.iterate_succ_apply']
  rfl

omit [CompleteSpace E] in
private theorem eulerApprox_mem_closedBall_and_norm_sub_le
    {V : E → E} {x₀ : E} {r M t : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t) (hMt : M * t < r)
    (hbound : ∀ x ∈ ball x₀ r, ‖V x‖ ≤ M) (N : ℕ) :
    ∀ k ≤ N + 1,
      ‖eulerApprox V t x₀ N k - x₀‖ ≤ (k : ℝ) * (t / ((N + 1 : ℕ) : ℝ)) * M ∧
      eulerApprox V t x₀ N k ∈ closedBall x₀ (M * t) ∧
      eulerApprox V t x₀ N k ∈ ball x₀ r := by
  let h : ℝ := t / ((N + 1 : ℕ) : ℝ)
  have hh : 0 ≤ h := div_nonneg ht (by positivity)
  intro k
  induction k with
  | zero =>
    intro _
    have hr : 0 < r := lt_of_le_of_lt (by positivity) hMt
    refine ⟨by simp [eulerApprox_zero], ?_, mem_ball_self hr⟩
    rw [eulerApprox_zero, mem_closedBall, dist_self]
    positivity
  | succ k ih =>
    intro hkN
    obtain ⟨hk_norm, _, hk_ball⟩ := ih (by omega)
    have hstep : ‖eulerApprox V t x₀ N (k + 1) - eulerApprox V t x₀ N k‖ ≤ h * M := by
      rw [eulerApprox_succ, add_sub_cancel_left, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hh]
      exact mul_le_mul_of_nonneg_left (hbound _ hk_ball) hh
    have htot : ‖eulerApprox V t x₀ N (k + 1) - x₀‖ ≤ ((k + 1 : ℕ) : ℝ) * h * M := by
      calc ‖eulerApprox V t x₀ N (k + 1) - x₀‖
          = ‖(eulerApprox V t x₀ N (k + 1) - eulerApprox V t x₀ N k) +
              (eulerApprox V t x₀ N k - x₀)‖ := by abel_nf
        _ ≤ ‖eulerApprox V t x₀ N (k + 1) - eulerApprox V t x₀ N k‖ +
              ‖eulerApprox V t x₀ N k - x₀‖ := norm_add_le _ _
        _ ≤ h * M + (k : ℝ) * h * M := add_le_add hstep hk_norm
        _ = ((k + 1 : ℕ) : ℝ) * h * M := by push_cast; ring
    have hle_Mt : ((k + 1 : ℕ) : ℝ) * h * M ≤ M * t := by
      have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hkN
      have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      calc ((k + 1 : ℕ) : ℝ) * h * M
          ≤ ((N + 1 : ℕ) : ℝ) * (t / ((N + 1 : ℕ) : ℝ)) * M := by
            refine mul_le_mul_of_nonneg_right ?_ hM
            exact mul_le_mul_of_nonneg_right hk_le hh
        _ = M * t := by field_simp [hN_pos.ne']
    have hcb : eulerApprox V t x₀ N (k + 1) ∈ closedBall x₀ (M * t) := by
      rw [mem_closedBall, dist_eq_norm]
      exact htot.trans hle_Mt
    exact ⟨htot, hcb, closedBall_subset_ball hMt hcb⟩

omit [CompleteSpace E] in
private theorem differentiableOn_mu_eulerApprox
    {U : Set E} {V : ℂ → E → E} {x₀ : E} {R_μ r M t : ℝ}
    (hM : 0 ≤ M) (ht : 0 ≤ t) (hMt : M * t < r) (hball : ball x₀ r ⊆ U)
    (hV_uncurry : DifferentiableOn ℂ (fun p : ℂ × E ↦ V p.1 p.2) (ball 0 R_μ ×ˢ U))
    (hbound : ∀ μ ∈ ball 0 R_μ, ∀ x ∈ ball x₀ r, ‖V μ x‖ ≤ M) (N : ℕ) :
    ∀ k ≤ N + 1,
      DifferentiableOn ℂ (fun μ : ℂ ↦ eulerApprox (V μ) t x₀ N k) (ball 0 R_μ) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact differentiableOn_const x₀
  | succ k ih =>
    intro hkN
    have hk_diff := ih (by omega)
    have hk_maps : MapsTo (fun μ : ℂ ↦ (μ, eulerApprox (V μ) t x₀ N k))
        (ball 0 R_μ) (ball 0 R_μ ×ˢ U) := fun μ hμ ↦
      ⟨hμ, hball (eulerApprox_mem_closedBall_and_norm_sub_le hM ht hMt (hbound μ hμ) N k
        (by omega)).2.2⟩
    have hV_comp : DifferentiableOn ℂ (fun μ : ℂ ↦ V μ (eulerApprox (V μ) t x₀ N k))
        (ball 0 R_μ) :=
      hV_uncurry.comp (differentiableOn_id.prodMk hk_diff) hk_maps
    have hfun : (fun μ : ℂ ↦ eulerApprox (V μ) t x₀ N (k + 1)) =
        fun μ : ℂ ↦ eulerApprox (V μ) t x₀ N k +
          ((t / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) • V μ (eulerApprox (V μ) t x₀ N k) := by
      ext μ
      exact eulerApprox_succ (V μ) t x₀ N k
    rw [hfun]
    exact hk_diff.add (hV_comp.const_smul _)

/-- Global error bound between the `(N+1)`-step explicit Euler approximation and the exact
trajectory `autonomousFlow V t x₀` at time `t \in [0, T]`. -/
private theorem norm_eulerApprox_sub_autonomousFlow_le
    {U : Set E} {V : E → E} (hV : DifferentiableOn ℂ V U)
    {x₀ : E} {r M t : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t) (hball : ball x₀ r ⊆ U)
    (hbound : ∀ x ∈ ball x₀ r, ‖V x‖ ≤ M) (hMt : M * t < r) (N : ℕ) :
    let L : ℝ := 2 * M / ((r - M * t) / 2)
    ‖eulerApprox V t x₀ N (N + 1) - autonomousFlow V t x₀‖ ≤
      L * M * t ^ 2 * Real.exp (L * t) / ((N + 1 : ℕ) : ℝ) := by
  intro L
  have hρ_pos : 0 < (r - M * t) / 2 := half_pos (sub_pos.mpr hMt)
  have hL_nonneg : 0 ≤ L := by dsimp [L]; positivity
  have hlip_cb := lipschitzOnWith_closedBall_of_differentiableOn_ball hM hMt (hV.mono hball) hbound
  have hlip : ∀ y ∈ closedBall x₀ (M * t), ∀ z ∈ closedBall x₀ (M * t),
      ‖V y - V z‖ ≤ L * ‖y - z‖ := fun y hy z hz ↦ by
    have hd := hlip_cb.dist_le_mul y hy z hz
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL_nonneg] at hd
    exact hd
  have hsol := (autonomousFlow_isLocalForwardODESol hV hM ht hball hbound hMt).1
  have hsol_norm := (autonomousFlow_isLocalForwardODESol hV hM ht hball hbound hMt).2.2
  let h : ℝ := t / ((N + 1 : ℕ) : ℝ)
  have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hh : 0 ≤ h := div_nonneg ht hN_pos.le
  let γ : ℝ → E := fun s ↦ autonomousFlow V s x₀
  have hγ_cb : ∀ s ∈ Icc 0 t, γ s ∈ closedBall x₀ (M * t) := fun s hs ↦ by
    rw [mem_closedBall, dist_eq_norm]
    calc ‖γ s - x₀‖ ≤ M * s := hsol_norm s hs
      _ ≤ M * t := mul_le_mul_of_nonneg_left hs.2 hM
  have hγ_diff : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → ‖γ b - γ a‖ ≤ M * (b - a) := by
    intro a b ha hab hbt
    have hsub : Icc a b ⊆ Icc 0 t := fun s hs ↦ ⟨ha.trans hs.1, hs.2.trans hbt⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := γ) (f' := fun s ↦ V (γ s)) (s := Icc a b) (C := M)
      (fun s hs ↦ (hsol.hasDerivWithinAt (hsub hs)).mono hsub)
      (fun s hs ↦ hbound _ (hsol.mem_domain (hsub hs)))
      (convex_Icc a b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    rwa [Real.norm_of_nonneg (sub_nonneg.mpr hab)] at hmvt
  have hloc_trunc : ∀ k ≤ N,
      ‖γ (((k + 1 : ℕ) : ℝ) * h) - (γ ((k : ℝ) * h) + (h : ℂ) • V (γ ((k : ℝ) * h)))‖ ≤
        L * M * h ^ 2 := by
    intro k hkN
    let tk : ℝ := (k : ℝ) * h
    let tk1 : ℝ := ((k + 1 : ℕ) : ℝ) * h
    have hdiff_tk : tk1 - tk = h := by
      dsimp [tk, tk1]
      push_cast
      ring
    have htk_nonneg : 0 ≤ tk := by positivity
    have htk_le_tk1 : tk ≤ tk1 := by linarith
    have htk1_le_t : tk1 ≤ t := by
      dsimp [tk1, h]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hkN
      calc ((k + 1 : ℕ) : ℝ) * (t / ((N + 1 : ℕ) : ℝ))
          ≤ ((N + 1 : ℕ) : ℝ) * (t / ((N + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hk1 hh
        _ = t := mul_div_cancel₀ t hN_pos.ne'
    have hsub : Icc tk tk1 ⊆ Icc 0 t :=
      fun s hs ↦ ⟨htk_nonneg.trans hs.1, hs.2.trans htk1_le_t⟩
    let v₀ : E := V (γ tk)
    let ψ : ℝ → E := fun s ↦ γ s - ((s - tk : ℝ) : ℂ) • v₀
    have hψ_deriv : ∀ s ∈ Icc tk tk1,
        HasDerivWithinAt ψ (V (γ s) - v₀) (Icc tk tk1) s := fun s hs ↦ by
      have h1 : HasDerivWithinAt γ (V (γ s)) (Icc tk tk1) s :=
        (hsol.hasDerivWithinAt (hsub hs)).mono hsub
      have h2 : HasDerivWithinAt (fun τ : ℝ ↦ ((τ - tk : ℝ) : ℂ) • v₀) v₀ (Icc tk tk1) s := by
        have h2' : HasDerivWithinAt (fun τ : ℝ ↦ (τ - tk) • v₀) ((1 : ℝ) • v₀) (Icc tk tk1) s :=
          ((hasDerivWithinAt_id s (Icc tk tk1)).sub_const tk).smul_const v₀
        simpa only [Complex.coe_smul, one_smul] using h2'
      exact h1.sub h2
    have hψ_bound : ∀ s ∈ Icc tk tk1, ‖V (γ s) - v₀‖ ≤ L * M * h := fun s hs ↦ by
      have htk_mem : tk ∈ Icc 0 t := hsub ⟨le_rfl, htk_le_tk1⟩
      have hs_mem : s ∈ Icc 0 t := hsub hs
      have h1 : ‖V (γ s) - V (γ tk)‖ ≤ L * ‖γ s - γ tk‖ :=
        hlip (γ s) (hγ_cb s hs_mem) (γ tk) (hγ_cb tk htk_mem)
      have h2 : ‖γ s - γ tk‖ ≤ M * (s - tk) :=
        hγ_diff tk s htk_nonneg hs.1 hs_mem.2
      have h3 : s - tk ≤ h := by
        linarith [hs.2, hdiff_tk]
      calc ‖V (γ s) - v₀‖ ≤ L * ‖γ s - γ tk‖ := h1
        _ ≤ L * (M * (s - tk)) := mul_le_mul_of_nonneg_left h2 hL_nonneg
        _ ≤ L * (M * h) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h3 hM) hL_nonneg
        _ = L * M * h := by ring
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hψ_deriv hψ_bound (convex_Icc tk tk1) ⟨le_rfl, htk_le_tk1⟩ ⟨htk_le_tk1, le_rfl⟩
    have hψ_tk : ψ tk = γ tk := by simp [ψ]
    have hψ_tk1 : ψ tk1 = γ tk1 - (h : ℂ) • v₀ := by
      dsimp [ψ]
      rw [hdiff_tk]
    rw [hψ_tk1, hψ_tk, hdiff_tk, Real.norm_of_nonneg hh] at hmvt
    have heq_norm : ‖γ tk1 - (γ tk + (h : ℂ) • v₀)‖ = ‖(γ tk1 - (h : ℂ) • v₀) - γ tk‖ := by
      congr 1
      abel
    calc ‖γ tk1 - (γ tk + (h : ℂ) • v₀)‖
        = ‖(γ tk1 - (h : ℂ) • v₀) - γ tk‖ := heq_norm
      _ ≤ (L * M * h) * h := hmvt
      _ = L * M * h ^ 2 := by ring
  have hind : ∀ k ≤ N + 1,
      ‖eulerApprox V t x₀ N k - γ ((k : ℝ) * h)‖ ≤
        (k : ℝ) * Real.exp ((k : ℝ) * L * h) * (L * M * h ^ 2) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [eulerApprox_zero, γ]
    | succ k ih =>
      intro hkN
      have hk_ih := ih (by omega)
      have htrunc := hloc_trunc k (by omega)
      let uk : E := eulerApprox V t x₀ N k
      let gk : E := γ ((k : ℝ) * h)
      have huk_cb : uk ∈ closedBall x₀ (M * t) :=
        (eulerApprox_mem_closedBall_and_norm_sub_le hM ht hMt hbound N k (by omega)).2.1
      have hgk_cb : gk ∈ closedBall x₀ (M * t) := by
        apply hγ_cb
        refine ⟨by positivity, ?_⟩
        have hk_le : (k : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ N + 1)
        calc (k : ℝ) * h ≤ ((N + 1 : ℕ) : ℝ) * (t / ((N + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right hk_le hh
          _ = t := mul_div_cancel₀ t hN_pos.ne'
      have hstep_uk :
          ‖(uk + (h : ℂ) • V uk) - (gk + (h : ℂ) • V gk)‖ ≤ (1 + L * h) * ‖uk - gk‖ := by
        have hdecomp : (uk + (h : ℂ) • V uk) - (gk + (h : ℂ) • V gk) =
            (uk - gk) + (h : ℂ) • (V uk - V gk) := by
          rw [smul_sub]
          abel
        rw [hdecomp]
        calc ‖(uk - gk) + (h : ℂ) • (V uk - V gk)‖
            ≤ ‖uk - gk‖ + ‖(h : ℂ) • (V uk - V gk)‖ := norm_add_le _ _
          _ = ‖uk - gk‖ + h * ‖V uk - V gk‖ := by
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hh]
          _ ≤ ‖uk - gk‖ + h * (L * ‖uk - gk‖) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left (hlip uk huk_cb gk hgk_cb) hh)
          _ = (1 + L * h) * ‖uk - gk‖ := by ring
      have h1_le_exp : 1 + L * h ≤ Real.exp (L * h) := by
        linarith [Real.add_one_le_exp (L * h)]
      have hexp_pos : 0 ≤ Real.exp (((k + 1 : ℕ) : ℝ) * L * h) := (Real.exp_pos _).le
      have hexp_mul :
          Real.exp (L * h) * Real.exp ((k : ℝ) * L * h) =
            Real.exp (((k + 1 : ℕ) : ℝ) * L * h) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      have h1_le_exp_k1 : 1 ≤ Real.exp (((k + 1 : ℕ) : ℝ) * L * h) :=
        Real.one_le_exp (by positivity)
      calc ‖eulerApprox V t x₀ N (k + 1) - γ (((k + 1 : ℕ) : ℝ) * h)‖
          = ‖((uk + (h : ℂ) • V uk) - (gk + (h : ℂ) • V gk)) -
              (γ (((k + 1 : ℕ) : ℝ) * h) - (gk + (h : ℂ) • V gk))‖ := by
            rw [eulerApprox_succ]
            dsimp [uk, gk, h]
            abel_nf
        _ ≤ ‖(uk + (h : ℂ) • V uk) - (gk + (h : ℂ) • V gk)‖ +
              ‖γ (((k + 1 : ℕ) : ℝ) * h) - (gk + (h : ℂ) • V gk)‖ := norm_sub_le _ _
        _ ≤ (1 + L * h) * ‖uk - gk‖ + L * M * h ^ 2 := add_le_add hstep_uk htrunc
        _ ≤ Real.exp (L * h) * ((k : ℝ) * Real.exp ((k : ℝ) * L * h) * (L * M * h ^ 2)) +
              1 * (L * M * h ^ 2) := by
            refine add_le_add ?_ (by ring_nf; exact le_rfl)
            exact mul_le_mul h1_le_exp hk_ih (norm_nonneg _) (Real.exp_pos _).le
        _ = (k : ℝ) * (Real.exp (L * h) * Real.exp ((k : ℝ) * L * h)) * (L * M * h ^ 2) +
              1 * (L * M * h ^ 2) := by ring
        _ ≤ (k : ℝ) * Real.exp (((k + 1 : ℕ) : ℝ) * L * h) * (L * M * h ^ 2) +
              Real.exp (((k + 1 : ℕ) : ℝ) * L * h) * (L * M * h ^ 2) := by
            rw [hexp_mul]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h1_le_exp_k1 (by positivity))
        _ = ((k + 1 : ℕ) : ℝ) * Real.exp (((k + 1 : ℕ) : ℝ) * L * h) * (L * M * h ^ 2) := by
            push_cast
            ring
  have hfinal := hind (N + 1) le_rfl
  have hNh : ((N + 1 : ℕ) : ℝ) * h = t := mul_div_cancel₀ t hN_pos.ne'
  have hNhL : ((N + 1 : ℕ) : ℝ) * L * h = L * t := by
    calc ((N + 1 : ℕ) : ℝ) * L * h = L * (((N + 1 : ℕ) : ℝ) * h) := by ring
      _ = L * t := by rw [hNh]
  rw [hNh, hNhL] at hfinal
  refine hfinal.trans_eq ?_
  dsimp [h]
  field_simp [hN_pos.ne']

/-- **Complex differentiability of `\mu \mapsto \Phi^t_{V_\mu}(x_0)` (`main.tex:221, 264`)**:
if `(\mu, x) \mapsto V_\mu(x)` is complex differentiable on `\mathrm{ball}\ 0\ R_\mu \times U`,
`\|V_\mu(x)\| \le M` on `\mathrm{ball}\ 0\ R_\mu \times \mathrm{ball}\ x_0\ r`, and `M t < r`
(`t \ge 0`), then `\mu \mapsto \Phi^t_{V_\mu}(x_0)` is complex differentiable on
`\mathrm{ball}\ 0\ R_\mu`. -/
theorem differentiableOn_mu_autonomousFlow
    {U : Set E} {V : ℂ → E → E} {x₀ : E} {R_μ r M t : ℝ}
    (hM : 0 ≤ M) (ht : 0 ≤ t) (hMt : M * t < r) (hball : ball x₀ r ⊆ U)
    (hV : ∀ μ ∈ ball 0 R_μ, DifferentiableOn ℂ (V μ) U)
    (hV_uncurry : DifferentiableOn ℂ (fun p : ℂ × E ↦ V p.1 p.2) (ball 0 R_μ ×ˢ U))
    (hbound : ∀ μ ∈ ball 0 R_μ, ∀ x ∈ ball x₀ r, ‖V μ x‖ ≤ M) :
    DifferentiableOn ℂ (fun μ : ℂ ↦ autonomousFlow (V μ) t x₀) (ball 0 R_μ) := by
  let F : ℕ → ℂ → E := fun N μ ↦ eulerApprox (V μ) t x₀ N (N + 1)
  have hF_diff : ∀ N : ℕ, DifferentiableOn ℂ (F N) (ball 0 R_μ) :=
    fun N ↦ differentiableOn_mu_eulerApprox hM ht hMt hball hV_uncurry hbound N (N + 1) le_rfl
  let L : ℝ := 2 * M / ((r - M * t) / 2)
  let C : ℝ := L * M * t ^ 2 * Real.exp (L * t)
  have hρ_pos : 0 < (r - M * t) / 2 := half_pos (sub_pos.mpr hMt)
  have hC_nonneg : 0 ≤ C := by dsimp [C, L]; positivity
  have hunif : TendstoUniformlyOn F (fun μ : ℂ ↦ autonomousFlow (V μ) t x₀)
      atTop (ball 0 R_μ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C / ε)
    filter_upwards [eventually_ge_atTop N₀] with N hN μ hμ
    rw [dist_comm, dist_eq_norm]
    have herr := norm_eulerApprox_sub_autonomousFlow_le (hV μ hμ) hM ht hball
      (hbound μ hμ) hMt N
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hC_div_lt : C / ((N + 1 : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ hN1_pos]
      have h1 : C < (N₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₀
      have h2 : (N₀ : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ < N + 1)
      nlinarith
    exact herr.trans_lt hC_div_lt
  exact hunif.differentiableOn (Eventually.of_forall hF_diff) isOpen_ball

/-! ### 4. Grönwall Perturbation Bound for Time-One Maps -/

/-- **Grönwall stability bound comparing flows of two nearby vector fields (`main.tex:251-255`)**:
if `V` and `W` are complex differentiable on `U`, `‖V x‖ ≤ M` and `‖W x‖ ≤ M` on
`ball x₀ r ⊆ U` with `M * T < r` (`T \ge 0`), and `‖V x - W x‖ ≤ δ_V` on `closedBall x₀ (M * T)`,
then for every `t \in [0, T]`,
`‖autonomousFlow V t x₀ - autonomousFlow W t x₀‖ ≤ δ_V * t * exp (L * t)` where
`L = 2 * M / ((r - M * T) / 2)`. -/
theorem norm_autonomousFlow_sub_autonomousFlow_le
    {U : Set E} {V W : E → E}
    (hV : DifferentiableOn ℂ V U) (hW : DifferentiableOn ℂ W U)
    {x₀ : E} {r M T δ_V : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T) (hδ_V : 0 ≤ δ_V)
    (hball : ball x₀ r ⊆ U)
    (hV_bound : ∀ x ∈ ball x₀ r, ‖V x‖ ≤ M)
    (hW_bound : ∀ x ∈ ball x₀ r, ‖W x‖ ≤ M)
    (hMT : M * T < r)
    (hdiff_bound : ∀ x ∈ closedBall x₀ (M * T), ‖V x - W x‖ ≤ δ_V)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let L : ℝ := 2 * M / ((r - M * T) / 2)
    ‖autonomousFlow V t x₀ - autonomousFlow W t x₀‖ ≤ δ_V * t * Real.exp (L * t) := by
  intro L
  have hρ_pos : 0 < (r - M * T) / 2 := half_pos (sub_pos.mpr hMT)
  have hL_nonneg : 0 ≤ L := by dsimp [L]; positivity
  have hlip_cb := lipschitzOnWith_closedBall_of_differentiableOn_ball hM hMT (hV.mono hball)
    hV_bound
  have hV_sol := autonomousFlow_isLocalForwardODESol hV hM hT hball hV_bound hMT
  have hW_sol := autonomousFlow_isLocalForwardODESol hW hM hT hball hW_bound hMT
  let γV : ℝ → E := fun s ↦ autonomousFlow V s x₀
  let γW : ℝ → E := fun s ↦ autonomousFlow W s x₀
  have hV_cb : ∀ s ∈ Icc 0 T, γV s ∈ closedBall x₀ (M * T) := fun s hs ↦ by
    rw [mem_closedBall, dist_eq_norm]
    exact (hV_sol.2.2 s hs).trans (mul_le_mul_of_nonneg_left hs.2 hM)
  have hW_cb : ∀ s ∈ Icc 0 T, γW s ∈ closedBall x₀ (M * T) := fun s hs ↦ by
    rw [mem_closedBall, dist_eq_norm]
    exact (hW_sol.2.2 s hs).trans (mul_le_mul_of_nonneg_left hs.2 hM)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun s ↦ γV s - γW s) (f' := fun s ↦ V (γV s) - W (γW s))
    (δ := 0) (K := L) (ε := δ_V) (a := 0) (b := T)
    ((hV_sol.1.continuousOn).sub hW_sol.1.continuousOn)
    (fun s hs ↦ (hV_sol.1.hasDerivWithinAt_Ici hs).sub (hW_sol.1.hasDerivWithinAt_Ici hs))
    (by simp [γV, γW])
    (fun s hs ↦ by
      have hs_Icc : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
      have hlip : ‖V (γV s) - V (γW s)‖ ≤ L * ‖γV s - γW s‖ := by
        have hd := hlip_cb.dist_le_mul (γV s) (hV_cb s hs_Icc) (γW s) (hW_cb s hs_Icc)
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL_nonneg] at hd
        exact hd
      calc ‖V (γV s) - W (γW s)‖
          = ‖(V (γV s) - V (γW s)) + (V (γW s) - W (γW s))‖ := by abel_nf
        _ ≤ ‖V (γV s) - V (γW s)‖ + ‖V (γW s) - W (γW s)‖ := norm_add_le _ _
        _ ≤ L * ‖γV s - γW s‖ + δ_V := add_le_add hlip (hdiff_bound (γW s) (hW_cb s hs_Icc)))
    t ht
  rw [sub_zero] at hgron
  refine hgron.trans ?_
  by_cases hL0 : L = 0
  · rw [hL0, gronwallBound_K0]
    dsimp only
    rw [zero_add, zero_mul, Real.exp_zero, mul_one]
  · rw [gronwallBound_of_K_ne_0 hL0]
    dsimp only
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL0)
    rw [zero_mul, zero_add]
    have h1 : 1 - Real.exp (-(L * t)) ≤ L * t := by
      linarith [Real.add_one_le_exp (-(L * t))]
    have h2 : Real.exp (L * t) * (1 - Real.exp (-(L * t))) ≤ Real.exp (L * t) * (L * t) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    have h3 : Real.exp (L * t) * (1 - Real.exp (-(L * t))) = Real.exp (L * t) - 1 := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [h3] at h2
    calc δ_V / L * (Real.exp (L * t) - 1)
        ≤ δ_V / L * (Real.exp (L * t) * (L * t)) :=
          mul_le_mul_of_nonneg_left h2 (div_nonneg hδ_V hL_nonneg)
      _ = δ_V * t * Real.exp (L * t) := by
          field_simp [hL_pos.ne']

end PicardExistence

/-! ### 5. Lie Derivatives `L_a g` and Iterated Lie Derivatives `L_V^k \xi` -/

section LieDerivatives

/-- Directional Lie derivative `(L_a g)(x) = (a \cdot \nabla) g(x) = dg(x)(a(x))` of a vector-valued
map `g : E → E` along a vector field `a : E → E` (`main.tex:232`). -/
noncomputable def lieDerivVec (a g : E → E) (x : E) : E :=
  fderiv ℂ g x (a x)

theorem lieDerivVec_def (a g : E → E) (x : E) :
    lieDerivVec a g x = fderiv ℂ g x (a x) := by
  rfl

@[simp, grind =]
theorem lieDerivVec_id (a : E → E) (x : E) :
    lieDerivVec a id x = a x := by
  change fderiv ℂ (fun y ↦ y) x (a x) = a x
  rw [fderiv_fun_id, ContinuousLinearMap.id_apply]

@[simp, grind =]
theorem lieDerivVec_zero_left (g : E → E) (x : E) :
    lieDerivVec (fun _ ↦ 0) g x = 0 := by
  rw [lieDerivVec_def, map_zero]

@[simp]
theorem lieDerivVec_const_right (a : E → E) (c : E) (x : E) :
    lieDerivVec a (fun _ ↦ c) x = 0 := by
  rw [lieDerivVec_def, fderiv_const_apply]
  rfl

theorem lieDerivVec_add_left (a₁ a₂ g : E → E) (x : E) :
    lieDerivVec (fun y ↦ a₁ y + a₂ y) g x = lieDerivVec a₁ g x + lieDerivVec a₂ g x := by
  rw [lieDerivVec_def, lieDerivVec_def, lieDerivVec_def, map_add]

theorem lieDerivVec_smul_left (c : ℂ) (a g : E → E) (x : E) :
    lieDerivVec (fun y ↦ c • a y) g x = c • lieDerivVec a g x := by
  rw [lieDerivVec_def, lieDerivVec_def, map_smul]

theorem lieDerivVec_sum_left {ι : Type*} (s : Finset ι) (a : ι → E → E) (g : E → E) (x : E) :
    lieDerivVec (fun y ↦ ∑ i ∈ s, a i y) g x = ∑ i ∈ s, lieDerivVec (a i) g x := by
  rw [lieDerivVec_def, map_sum]
  rfl

theorem lieDerivVec_add_right {a g₁ g₂ : E → E} {x : E}
    (hg₁ : DifferentiableAt ℂ g₁ x) (hg₂ : DifferentiableAt ℂ g₂ x) :
    lieDerivVec a (fun y ↦ g₁ y + g₂ y) x = lieDerivVec a g₁ x + lieDerivVec a g₂ x := by
  rw [lieDerivVec_def, lieDerivVec_def, lieDerivVec_def, fderiv_fun_add hg₁ hg₂]
  rfl

theorem lieDerivVec_smul_right (c : ℂ) (a : E → E) {g : E → E} {x : E}
    (hg : DifferentiableAt ℂ g x) :
    lieDerivVec a (fun y ↦ c • g y) x = c • lieDerivVec a g x := by
  rw [lieDerivVec_def, lieDerivVec_def, fderiv_fun_const_smul hg]
  rfl

theorem lieDerivVec_sum_right {ι : Type*} (s : Finset ι) (a : E → E) (g : ι → E → E) {x : E}
    (hg : ∀ i ∈ s, DifferentiableAt ℂ (g i) x) :
    lieDerivVec a (fun y ↦ ∑ i ∈ s, g i y) x = ∑ i ∈ s, lieDerivVec a (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert i₀ s hi₀ ih =>
    have hfun : (fun y ↦ ∑ i ∈ insert i₀ s, g i y) =
        fun y ↦ g i₀ y + ∑ i ∈ s, g i y := by
      ext y
      exact sum_insert hi₀
    have hdiff_s : DifferentiableAt ℂ (fun y ↦ ∑ i ∈ s, g i y) x :=
      DifferentiableAt.fun_sum fun i hi ↦ hg i (mem_insert_of_mem hi)
    rw [hfun, lieDerivVec_add_right (hg i₀ (mem_insert_self i₀ s)) hdiff_s,
      ih (fun i hi ↦ hg i (mem_insert_of_mem hi)), sum_insert hi₀]

/-- Iterated Lie derivative `(L_V^k \xi)(x)` along a single vector field `V : E → E`
(`main.tex:235`):
`L_V^0 \xi(x) = x` and `L_V^{k+1} \xi(x) = L_V (L_V^k \xi)(x)`. -/
noncomputable def iterLieDeriv (V : E → E) : ℕ → E → E
  | 0 => id
  | k + 1 => lieDerivVec V (iterLieDeriv V k)

theorem iterLieDeriv_def (V : E → E) (k : ℕ) :
    iterLieDeriv V k =
      Nat.rec (motive := fun _ ↦ E → E) id (fun _ prev ↦ lieDerivVec V prev) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change lieDerivVec V (iterLieDeriv V k) = _
    rw [ih]

@[simp, grind =]
theorem iterLieDeriv_zero (V : E → E) (x : E) :
    iterLieDeriv V 0 x = x := by
  rfl

@[simp, grind =]
theorem iterLieDeriv_succ (V : E → E) (k : ℕ) (x : E) :
    iterLieDeriv V (k + 1) x = lieDerivVec V (iterLieDeriv V k) x := by
  rfl

@[grind =]
theorem iterLieDeriv_one (V : E → E) (x : E) :
    iterLieDeriv V 1 x = V x := by
  rw [iterLieDeriv_succ, show iterLieDeriv V 0 = id from rfl, lieDerivVec_id]

section CompleteSpaceLie

variable [CompleteSpace E]

/-- If `a` and `g` are complex differentiable on an open set `U ⊆ E`, then `lieDerivVec a g` is
complex differentiable on `U`. -/
theorem differentiableOn_lieDerivVec {U : Set E} (hU : IsOpen U) {a g : E → E}
    (ha : DifferentiableOn ℂ a U) (hg : DifferentiableOn ℂ g U) :
    DifferentiableOn ℂ (lieDerivVec a g) U := by
  have hg_cd : ContDiffOn ℂ 2 g U := hg.contDiffOn_of_completeSpace hU
  have hfderiv_cd : ContDiffOn ℂ 1 (fderiv ℂ g) U :=
    hg_cd.fderiv_of_isOpen hU (by decide)
  have hfderiv_diff : DifferentiableOn ℂ (fderiv ℂ g) U :=
    hfderiv_cd.differentiableOn one_ne_zero
  exact hfderiv_diff.clm_apply ha

/-- If `V` is complex differentiable on an open set `U ⊆ E`, then `iterLieDeriv V k` is complex
differentiable on `U` for all `k \in \mathbb{N}`. -/
theorem differentiableOn_iterLieDeriv {U : Set E} (hU : IsOpen U) {V : E → E}
    (hV : DifferentiableOn ℂ V U) (k : ℕ) :
    DifferentiableOn ℂ (iterLieDeriv V k) U := by
  induction k with
  | zero => exact differentiableOn_id
  | succ k ih =>
    have hfun : iterLieDeriv V (k + 1) = lieDerivVec V (iterLieDeriv V k) := by
      ext x; exact iterLieDeriv_succ V k x
    rw [hfun]
    exact differentiableOn_lieDerivVec hU hV ih

/-- **Cauchy inductive bound on iterated Lie derivatives**: if `V` is complex differentiable on an
open set `U ⊆ E` with `‖V y‖ ≤ M` (`0 ≤ M`) on `ball x₀ R ⊆ U`, then for every `k \ge 1`, `σ > 0`
with `((k - 1 : ℕ) : ℝ) * σ < R`, and every `x \in ball x₀ (R - ((k - 1 : ℕ) : ℝ) * σ)`,
`‖iterLieDeriv V k x‖ ≤ M * (2 * M / σ) ^ (k - 1)`. -/
theorem norm_iterLieDeriv_le_of_ball {U : Set E} (hU : IsOpen U) {V : E → E}
    (hV : DifferentiableOn ℂ V U) {x₀ : E} {R M σ : ℝ} (hM : 0 ≤ M) (hσ : 0 < σ)
    (hball : ball x₀ R ⊆ U) (hbound : ∀ y ∈ ball x₀ R, ‖V y‖ ≤ M) :
    ∀ k : ℕ, 1 ≤ k → ((k - 1 : ℕ) : ℝ) * σ < R →
      ∀ x ∈ ball x₀ (R - ((k - 1 : ℕ) : ℝ) * σ),
        ‖iterLieDeriv V k x‖ ≤ M * (2 * M / σ) ^ (k - 1) := by
  intro k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  induction n with
  | zero =>
    intro _ x hx
    rw [Nat.zero_add, iterLieDeriv_one, pow_zero, mul_one]
    simp only [CharP.cast_eq_zero, zero_mul, sub_zero] at hx
    exact hbound x hx
  | succ n ih =>
    intro hR x hx
    have hn_lt : (n : ℝ) * σ < R := by
      have : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
      nlinarith
    have hsub : ball x σ ⊆ ball x₀ (R - (n : ℝ) * σ) := fun y hy ↦ by
      rw [mem_ball] at hx hy ⊢
      calc dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
        _ < σ + (R - ((n + 1 : ℕ) : ℝ) * σ) := add_lt_add hy hx
        _ = R - (n : ℝ) * σ := by push_cast; ring
    have hsub_R : ball x₀ (R - (n : ℝ) * σ) ⊆ ball x₀ R :=
      ball_subset_ball (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hx_R : x ∈ ball x₀ R := hsub_R (hsub (mem_ball_self hσ))
    have hg_diff : DifferentiableOn ℂ (iterLieDeriv V (n + 1)) (ball x σ) :=
      (differentiableOn_iterLieDeriv hU hV (n + 1)).mono ((hsub.trans hsub_R).trans hball)
    have hca := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le hg_diff hσ
      (fun y hy ↦ ih (by omega) hn_lt y (hsub hy))
    rw [iterLieDeriv_succ, lieDerivVec_def]
    calc ‖fderiv ℂ (iterLieDeriv V (n + 1)) x (V x)‖
        ≤ ‖fderiv ℂ (iterLieDeriv V (n + 1)) x‖ * ‖V x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (2 * (M * (2 * M / σ) ^ n) / σ) * M :=
          mul_le_mul hca (hbound x hx_R) (norm_nonneg _) (by positivity)
      _ = M * (2 * M / σ) ^ (n + 1) := by
          rw [pow_succ]
          ring

/-- Along any trajectory `\gamma : \mathbb{R} \to E` solving
`HasDerivWithinAt \gamma (V (\gamma s)) S s` with `\gamma s \in U` (`U` open, `V` complex
differentiable on `U`), the composite `s \mapsto iterLieDeriv V k (\gamma s)` has derivative
`iterLieDeriv V (k + 1) (\gamma s)` within `S`. -/
theorem hasDerivWithinAt_iterLieDeriv_comp {U : Set E} (hU : IsOpen U) {V : E → E}
    (hV : DifferentiableOn ℂ V U) {γ : ℝ → E} {S : Set ℝ} {s : ℝ} (k : ℕ)
    (hmem : γ s ∈ U) (hγ : HasDerivWithinAt γ (V (γ s)) S s) :
    HasDerivWithinAt (fun τ ↦ iterLieDeriv V k (γ τ)) (iterLieDeriv V (k + 1) (γ s)) S s := by
  have hdiff_C : DifferentiableAt ℂ (iterLieDeriv V k) (γ s) :=
    (differentiableOn_iterLieDeriv hU hV k).differentiableAt (hU.mem_nhds hmem)
  have hfderiv_R : HasFDerivAt (iterLieDeriv V k)
      ((fderiv ℂ (iterLieDeriv V k) (γ s)).restrictScalars ℝ) (γ s) :=
    hdiff_C.hasFDerivAt.restrictScalars ℝ
  have hcomp := hfderiv_R.comp_hasDerivWithinAt s hγ
  rw [iterLieDeriv_succ, lieDerivVec_def]
  exact hcomp

/-- Telescoping partial sum `\Psi_d(s) = \sum_{j=0}^d \frac{(t - s)^j}{j!} (L_V^j \xi)(\gamma(s))`
for the Taylor remainder of an autonomous trajectory `\gamma`. -/
private noncomputable def taylorTelescope (V : E → E) (γ : ℝ → E) (t : ℝ) : ℕ → ℝ → E
  | 0, s => iterLieDeriv V 0 (γ s)
  | d + 1, s =>
      taylorTelescope V γ t d s +
        (((t - s) ^ (d + 1) / ((d + 1).factorial : ℝ) : ℝ) : ℂ) • iterLieDeriv V (d + 1) (γ s)

omit [CompleteSpace E] in
private theorem taylorTelescope_eq_sum (V : E → E) (γ : ℝ → E) (t : ℝ) (d : ℕ) (s : ℝ) :
    taylorTelescope V γ t d s =
      ∑ j ∈ range (d + 1),
        (((t - s) ^ j / (j.factorial : ℝ) : ℝ) : ℂ) • iterLieDeriv V j (γ s) := by
  induction d with
  | zero => simp [taylorTelescope]
  | succ d ih =>
    rw [taylorTelescope, ih, ← sum_range_succ]

omit [CompleteSpace E] in
private theorem taylorTelescope_at_self (V : E → E) (γ : ℝ → E) (t : ℝ) (d : ℕ) :
    taylorTelescope V γ t d t = γ t := by
  induction d with
  | zero => simp [taylorTelescope]
  | succ d ih =>
    rw [taylorTelescope, ih, sub_self, zero_pow (Nat.succ_ne_zero d), zero_div,
      Complex.ofReal_zero, zero_smul, add_zero]

private theorem hasDerivWithinAt_taylorTelescope {U : Set E} (hU : IsOpen U) {V : E → E}
    (hV : DifferentiableOn ℂ V U) {γ : ℝ → E} {t : ℝ} {S : Set ℝ} {s : ℝ}
    (hmem : γ s ∈ U) (hγ : HasDerivWithinAt γ (V (γ s)) S s) (d : ℕ) :
    HasDerivWithinAt (taylorTelescope V γ t d)
      ((((t - s) ^ d / (d.factorial : ℝ) : ℝ) : ℂ) • iterLieDeriv V (d + 1) (γ s)) S s := by
  induction d with
  | zero =>
    have h0 := hasDerivWithinAt_iterLieDeriv_comp hU hV 0 hmem hγ
    simpa [taylorTelescope] using h0
  | succ d ih =>
    have hcoeff :
        HasDerivWithinAt (fun τ : ℝ ↦ (t - τ) ^ (d + 1) / ((d + 1).factorial : ℝ))
          (-((t - s) ^ d / (d.factorial : ℝ))) S s := by
      have hsub : HasDerivWithinAt (fun τ : ℝ ↦ t - τ) (-1) S s := by
        simpa using (hasDerivWithinAt_id s S).const_sub t
      have hpow := (hsub.pow (d + 1)).div_const ((d + 1).factorial : ℝ)
      convert hpow using 1
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      have hne : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfac : (d.factorial : ℝ) ≠ 0 := by positivity
      push_cast at hne ⊢
      field_simp [hne, hfac]
    have hu := hasDerivWithinAt_iterLieDeriv_comp hU hV (d + 1) hmem hγ
    have hprod_R :
        HasDerivWithinAt
          (fun τ : ℝ ↦ ((t - τ) ^ (d + 1) / ((d + 1).factorial : ℝ)) •
            iterLieDeriv V (d + 1) (γ τ))
          (((t - s) ^ (d + 1) / ((d + 1).factorial : ℝ)) • iterLieDeriv V (d + 2) (γ s) +
            (-((t - s) ^ d / (d.factorial : ℝ))) • iterLieDeriv V (d + 1) (γ s)) S s :=
      hcoeff.smul hu
    have hprod_C :
        HasDerivWithinAt
          (fun τ : ℝ ↦ (((t - τ) ^ (d + 1) / ((d + 1).factorial : ℝ) : ℝ) : ℂ) •
            iterLieDeriv V (d + 1) (γ τ))
          ((((t - s) ^ (d + 1) / ((d + 1).factorial : ℝ) : ℝ) : ℂ) •
              iterLieDeriv V (d + 2) (γ s) -
            (((t - s) ^ d / (d.factorial : ℝ) : ℝ) : ℂ) •
              iterLieDeriv V (d + 1) (γ s)) S s := by
      simpa only [Complex.coe_smul, neg_smul, ← sub_eq_add_neg] using hprod_R
    have hadd :
        HasDerivWithinAt (taylorTelescope V γ t (d + 1))
          ((((t - s) ^ d / (d.factorial : ℝ) : ℝ) : ℂ) • iterLieDeriv V (d + 1) (γ s) +
            ((((t - s) ^ (d + 1) / ((d + 1).factorial : ℝ) : ℝ) : ℂ) •
                iterLieDeriv V (d + 2) (γ s) -
              (((t - s) ^ d / (d.factorial : ℝ) : ℝ) : ℂ) •
                iterLieDeriv V (d + 1) (γ s))) S s :=
      ih.add hprod_C
    convert hadd using 1
    abel

/-- **Taylor jet expansion of the autonomous flow `\Phi^t_V(x_0)` in `t` (`\label{Eq:PhiY}`,
`main.tex:234-236`)**:
if `t \mapsto \Phi^t_V(x_0)` is a forward trajectory of `V` on `[0, t]` (`t \ge 0`) in `U` and
`\|(L_V^{m+1} \xi)(\Phi^s_V(x_0))\| \le B` for all `s \in [0, t]`, then
`\|\Phi^t_V(x_0) - \sum_{j=0}^m \frac{t^j}{j!} (L_V^j \xi)(x_0)\| \le B \frac{t^{m+1}}{m!}`. -/
theorem norm_autonomousFlow_sub_taylorSum_le {U : Set E} (hU : IsOpen U) {V : E → E}
    (hV : DifferentiableOn ℂ V U) {x₀ : E} {t B : ℝ} (ht : 0 ≤ t)
    (hsol : ODE.IsLocalForwardODESol V U x₀ t (fun s ↦ autonomousFlow V s x₀))
    (m : ℕ) (hbound : ∀ s ∈ Icc 0 t, ‖iterLieDeriv V (m + 1) (autonomousFlow V s x₀)‖ ≤ B) :
    ‖autonomousFlow V t x₀ -
        ∑ j ∈ range (m + 1), (((t ^ j / (j.factorial : ℝ) : ℝ) : ℂ) • iterLieDeriv V j x₀)‖ ≤
      B * t ^ (m + 1) / (m.factorial : ℝ) := by
  let γ : ℝ → E := fun s ↦ autonomousFlow V s x₀
  let Ψ : ℝ → E := taylorTelescope V γ t m
  have hΨ_t : Ψ t = autonomousFlow V t x₀ := taylorTelescope_at_self V γ t m
  have hΨ_0 : Ψ 0 =
      ∑ j ∈ range (m + 1), (((t ^ j / (j.factorial : ℝ) : ℝ) : ℂ) • iterLieDeriv V j x₀) := by
    dsimp [Ψ]
    rw [taylorTelescope_eq_sum, sub_zero]
    refine sum_congr rfl fun j _ ↦ ?_
    dsimp [γ]
    rw [autonomousFlow_zero]
  have hΨ_deriv : ∀ s ∈ Icc 0 t,
      HasDerivWithinAt Ψ
        ((((t - s) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) • iterLieDeriv V (m + 1) (γ s))
        (Icc 0 t) s :=
    fun s hs ↦ hasDerivWithinAt_taylorTelescope hU hV (hsol.mem_domain hs)
      (hsol.hasDerivWithinAt hs) m
  have hΨ_bound : ∀ s ∈ Icc 0 t,
      ‖(((t - s) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) • iterLieDeriv V (m + 1) (γ s)‖ ≤
        (t ^ m / (m.factorial : ℝ)) * B := fun s hs ↦ by
    have hts_nonneg : 0 ≤ t - s := sub_nonneg.mpr hs.2
    have hts_le : t - s ≤ t := sub_le_self t hs.1
    have hcoeff_nonneg : 0 ≤ (t - s) ^ m / (m.factorial : ℝ) := by positivity
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hcoeff_nonneg]
    have hpow_le : (t - s) ^ m / (m.factorial : ℝ) ≤ t ^ m / (m.factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hts_nonneg hts_le m) (by positivity)
    exact mul_le_mul hpow_le (hbound s hs) (norm_nonneg _) (by positivity)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hΨ_deriv hΨ_bound (convex_Icc 0 t) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
  rw [hΨ_t, hΨ_0, sub_zero, Real.norm_of_nonneg ht] at hmvt
  refine hmvt.trans_eq ?_
  rw [pow_succ t m]
  ring

end CompleteSpaceLie

end LieDerivatives

end Papers.arxiv_2411_03188
