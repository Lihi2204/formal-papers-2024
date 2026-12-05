module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Hadadi, "Lyapunov stability of compact
   sets in locally compact metric spaces", arXiv:2412.07100, https://arxiv.org/abs/2412.07100v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_07100/README.md.
-/

public import Papers.arxiv_2412_07100.ConverseLyapunov
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Continuity of Global ODE Solutions and Asymptotic Stability via Differentiable Lyapunov Functions

Formalization of lines 547–598 of Reza Hadadi, *Lyapunov stability of compact sets in locally
compact metric spaces* (`arXiv:2412.07100`), establishing:

1. Global ODE solution families `odeSol` on an open domain `D` under global existence and
   uniqueness (`HasUniqueGlobalODESol`), together with the group identity
   `odeSol (s + t) x₀ = odeSol s (odeSol t x₀)` (lines 547–570).
2. Joint continuity of global ODE solutions `continuous_odeSol : Continuous (fun p : ℝ × D ↦
   odeSol V D huniq p.1 p.2)` in time and initial state (`\thlabel{T24}`, lines 553–559), proved
   via the Arzelà–Ascoli compactness theorem
   (`ArzelaAscoli.isCompact_closure_range_of_equicontinuous`) and the integral formulation of
   $\dot{x} = V(x)$.
3. The continuous dynamical system `odeFlow : Flow ℝ D` induced by a globally uniquely solvable
   continuous vector field on an open domain `D` (lines 561–570).
4. The main ODE asymptotic stability theorem (`isAsymptoticallyStable_odeFlow_of_fderiv_neg` and
   its inner-product / $\mathbb{R}^n$ gradient specializations
   `isAsymptoticallyStable_odeFlow_of_gradient_inner_neg` and
   `isAsymptoticallyStable_odeFlow_euclideanSpace_of_gradient_inner_neg`, lines 574–597): a
   nonempty compact subset $M \subset D$ admitting a $C^1$ Lyapunov function $L$ on a
   neighborhood of $M$ with $L|_M = 0$, $L > 0$ outside $M$, and $\nabla L(x)^\top V(x) < 0$
   outside $M$ is asymptotically stable for the induced flow.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_07100.HasUniqueGlobalODESol`,
  `Papers.arxiv_2412_07100.hasUniqueGlobalODESol_def`,
  `Papers.arxiv_2412_07100.hasUniqueGlobalODESol_iff`:
  global existence and uniqueness of trajectories of $\dot{x} = V(x)$ in $D$.
* `Papers.arxiv_2412_07100.odeSol`,
  `Papers.arxiv_2412_07100.odeSol_zero`,
  `Papers.arxiv_2412_07100.hasDerivAt_odeSol`,
  `Papers.arxiv_2412_07100.eq_odeSol_of_hasDerivAt`,
  `Papers.arxiv_2412_07100.odeSol_add`:
  the solution map $\varphi : \mathbb{R} \times D \to D$, its differential equation, uniqueness
  characterization, and group property.
* `Papers.arxiv_2412_07100.continuous_odeSol`,
  `Papers.arxiv_2412_07100.continuous_odeSol_euclideanSpace`:
  joint continuity of $(t, x_0) \mapsto \varphi(t, x_0)$ on $\mathbb{R} \times D$ (`\thlabel{T24}`).
* `Papers.arxiv_2412_07100.odeFlow`,
  `Papers.arxiv_2412_07100.odeFlow_apply`:
  the continuous `Flow ℝ D` induced by $\dot{x} = V(x)$.
* `Papers.arxiv_2412_07100.isAsymptoticallyStable_odeFlow_of_fderiv_neg`,
  `Papers.arxiv_2412_07100.isAsymptoticallyStable_odeFlow_of_gradient_inner_neg`,
  `Papers.arxiv_2412_07100.isAsymptoticallyStable_odeFlow_euclideanSpace_of_gradient_inner_neg`:
  asymptotic stability of compact subsets of $D$ admitting a continuously differentiable strict
  Lyapunov function (main theorem, lines 574–597).
* `Papers.arxiv_2412_07100.exists_odeFlow_asymptoticallyStable_origin_witness`:
  concrete realization on $\mathbb{R}$ with $V(x) = -x$, $M = \{0\}$, and $L(x) = x^2$.

## Source correspondence

* System (13) and global solution family (lines 547–552): `HasUniqueGlobalODESol`, `odeSol`,
  `odeSol_zero`, `hasDerivAt_odeSol`, `eq_odeSol_of_hasDerivAt`.
* Theorem 24 (`\thlabel{T24}`, lines 553–559): `continuous_odeSol`,
  `continuous_odeSol_euclideanSpace`.
* Induced flow and group property (lines 561–570): `odeSol_add`, `odeFlow`, `odeFlow_apply`.
* Main ODE asymptotic stability theorem (lines 574–597):
  `isAsymptoticallyStable_odeFlow_of_fderiv_neg`,
  `isAsymptoticallyStable_odeFlow_of_gradient_inner_neg`,
  `isAsymptoticallyStable_odeFlow_euclideanSpace_of_gradient_inner_neg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_07100

open Filter Function InnerProductSpace MeasureTheory Metric Set Topology _root_.Flow
open scoped NNReal

/-! ### Global ODE solutions on an open domain -/

section GlobalODESol

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global existence and uniqueness of solutions to the autonomous differential equation
$\dot{x} = V(x)$ inside $D$: for every initial state $x_0 \in D$, there exists a unique curve
$x : \mathbb{R} \to E$ with $x(0) = x_0$, $x(t) \in D$, and $\dot{x}(t) = V(x(t))$ for all
$t \in \mathbb{R}$. -/
def HasUniqueGlobalODESol (V : E → E) (D : Set E) : Prop :=
  ∀ x₀ ∈ D, ∃! x : ℝ → E, x 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt x (V (x t)) t ∧ x t ∈ D

/-- Definitional unfolding of `HasUniqueGlobalODESol`. -/
theorem hasUniqueGlobalODESol_def (V : E → E) (D : Set E) :
    HasUniqueGlobalODESol V D ↔
      ∀ x₀ ∈ D, ∃! x : ℝ → E, x 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt x (V (x t)) t ∧ x t ∈ D :=
  Iff.rfl

/-- Characterization of `HasUniqueGlobalODESol`. -/
@[simp, grind =]
theorem hasUniqueGlobalODESol_iff {V : E → E} {D : Set E} :
    HasUniqueGlobalODESol V D ↔
      ∀ x₀ ∈ D, ∃! x : ℝ → E, x 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt x (V (x t)) t ∧ x t ∈ D :=
  Iff.rfl

/-- The global solution map $\varphi(t, x_0) \in D$ of $\dot{x} = V(x)$ starting at
$\varphi(0, x_0) = x_0$, selected via `HasUniqueGlobalODESol`. -/
noncomputable def odeSol (V : E → E) (D : Set E) (huniq : HasUniqueGlobalODESol V D)
    (t : ℝ) (x₀ : D) : D :=
  ⟨Classical.choose (huniq x₀.1 x₀.2) t,
    ((Classical.choose_spec (huniq x₀.1 x₀.2)).1.2 t).2⟩

/-- Ambient-space value of `odeSol` at $t = 0$. -/
theorem coe_odeSol_zero (V : E → E) (D : Set E) (huniq : HasUniqueGlobalODESol V D) (x₀ : D) :
    (odeSol V D huniq 0 x₀ : E) = x₀.1 :=
  (Classical.choose_spec (huniq x₀.1 x₀.2)).1.1

/-- Identity property $\varphi(0, x_0) = x_0$ of the global ODE solution map. -/
@[simp]
theorem odeSol_zero (V : E → E) (D : Set E) (huniq : HasUniqueGlobalODESol V D) (x₀ : D) :
    odeSol V D huniq 0 x₀ = x₀ :=
  Subtype.ext (coe_odeSol_zero V D huniq x₀)

/-- Each trajectory $t \mapsto \varphi(t, x_0)$ is differentiable everywhere on $\mathbb{R}$ with
derivative $V(\varphi(t, x_0))$. -/
theorem hasDerivAt_odeSol (V : E → E) (D : Set E) (huniq : HasUniqueGlobalODESol V D)
    (t : ℝ) (x₀ : D) :
    HasDerivAt (fun s ↦ (odeSol V D huniq s x₀ : E)) (V (odeSol V D huniq t x₀)) t :=
  ((Classical.choose_spec (huniq x₀.1 x₀.2)).1.2 t).1

/-- For each fixed initial state $x_0 \in D$, the trajectory $t \mapsto \varphi(t, x_0)$ is
continuous on $\mathbb{R}$. -/
theorem continuous_odeSol_fst (V : E → E) (D : Set E) (huniq : HasUniqueGlobalODESol V D)
    (x₀ : D) : Continuous (fun t : ℝ ↦ odeSol V D huniq t x₀) :=
  (continuous_iff_continuousAt.mpr
    fun t ↦ (hasDerivAt_odeSol V D huniq t x₀).continuousAt).subtype_mk _

/-- Uniqueness characterization: any curve $x : \mathbb{R} \to E$ remaining in $D$ with
$x(0) = x_0$ and $\dot{x}(t) = V(x(t))$ for all $t \in \mathbb{R}$ coincides with
$t \mapsto \varphi(t, x_0)$. -/
theorem eq_odeSol_of_hasDerivAt {V : E → E} {D : Set E} (huniq : HasUniqueGlobalODESol V D)
    {x₀ : D} {x : ℝ → E} (hx0 : x 0 = x₀.1)
    (hx : ∀ t : ℝ, HasDerivAt x (V (x t)) t ∧ x t ∈ D) (t : ℝ) :
    x t = (odeSol V D huniq t x₀ : E) :=
  congrFun ((Classical.choose_spec (huniq x₀.1 x₀.2)).2 x ⟨hx0, hx⟩) t

/-- Group property $\varphi(s + t, x_0) = \varphi(s, \varphi(t, x_0))$ for global ODE solutions. -/
theorem odeSol_add (V : E → E) (D : Set E) (huniq : HasUniqueGlobalODESol V D)
    (s t : ℝ) (x₀ : D) :
    odeSol V D huniq (s + t) x₀ = odeSol V D huniq s (odeSol V D huniq t x₀) := by
  apply Subtype.ext
  refine (eq_odeSol_of_hasDerivAt huniq (x₀ := odeSol V D huniq t x₀)
    (x := fun u ↦ (odeSol V D huniq (u + t) x₀ : E)) ?_ (fun u ↦ ⟨?_, ?_⟩) s)
  · simp [zero_add]
  · have h1 : HasDerivAt (fun s : ℝ ↦ s + t) (1 : ℝ) u := (hasDerivAt_id u).add_const t
    have h2 := (hasDerivAt_odeSol V D huniq (u + t) x₀).scomp u h1
    simpa only [Function.comp_def, one_smul] using h2
  · exact (odeSol V D huniq (u + t) x₀).2

private lemma hasDerivAt_odeSol_sub_const {V : E → E} {D : Set E}
    (huniq : HasUniqueGlobalODESol V D) (x : D) (c t : ℝ) :
    HasDerivAt (fun s ↦ (odeSol V D huniq (s - c) x : E))
      (V (odeSol V D huniq (t - c) x)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s - c) (1 : ℝ) t := (hasDerivAt_id t).sub_const c
  have h2 := (hasDerivAt_odeSol V D huniq (t - c) x).scomp t h1
  simpa only [Function.comp_def, one_smul] using h2

end GlobalODESol

/-! ### Joint continuity of global ODE solutions (`\thlabel{T24}`) -/

section JointContinuity

private noncomputable def clampIcc (a b t : ℝ) : ℝ :=
  max a (min b t)

private lemma clampIcc_mem_Icc {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    clampIcc a b t ∈ Set.Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma clampIcc_of_mem_Icc {a b t : ℝ} (ht : t ∈ Set.Icc a b) :
    clampIcc a b t = t := by
  simp [clampIcc, min_eq_right ht.2, max_eq_right ht.1]

private lemma lipschitzWith_clampIcc (a b : ℝ) : LipschitzWith 1 (clampIcc a b) := by
  intro s t
  simp only [clampIcc, edist_dist, Real.dist_eq, ENNReal.coe_one, one_mul,
    ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
  have hmin : ∀ u v : ℝ, min b u - min b v ≤ |u - v| := by
    intro u v
    rw [sub_le_iff_le_add]
    rcases min_choice b v with hv | hv <;> rw [hv]
    · linarith [min_le_left b u, abs_nonneg (u - v)]
    · linarith [min_le_right b u, le_abs_self (u - v)]
  have h1 : |min b s - min b t| ≤ |s - t| :=
    abs_le.mpr ⟨by linarith [hmin t s, abs_sub_comm s t], hmin s t⟩
  have hmax : ∀ u v : ℝ, max a u - max a v ≤ |u - v| := by
    intro u v
    rw [sub_le_iff_le_add]
    refine max_le ?_ ?_
    · linarith [le_max_left a v, abs_nonneg (u - v)]
    · linarith [le_max_right a v, le_abs_self (u - v)]
  exact (abs_le.mpr
    ⟨by linarith [hmax (min b t) (min b s), abs_sub_comm (min b s) (min b t)],
     hmax (min b s) (min b t)⟩).trans h1

private lemma lipschitzWith_comp_clampIcc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {y : ℝ → E} {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt y (V (y t)) t)
    (hbound : ∀ t ∈ Set.Icc a b, ‖V (y t)‖ ≤ M) :
    LipschitzWith ⟨M, hM⟩ (fun t : ℝ ↦ y (clampIcc a b t)) := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  have hs := clampIcc_mem_Icc hab s
  have ht := clampIcc_mem_Icc hab t
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu ↦ (hderiv u hu).hasDerivWithinAt) hbound (convex_Icc a b) ht hs
  rw [dist_eq_norm, dist_eq_norm]
  calc ‖y (clampIcc a b s) - y (clampIcc a b t)‖
      ≤ M * ‖clampIcc a b s - clampIcc a b t‖ := hmv
    _ ≤ M * ‖s - t‖ := by
        gcongr
        simpa [dist_eq_norm] using (lipschitzWith_clampIcc a b).dist_le_mul s t

private lemma integral_eq_sub_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {V : E → E} {D : Set E} (hV : ContinuousOn V D)
    {y : ℝ → E} {a b : ℝ} (ha0 : a ≤ 0) (h0b : 0 ≤ b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt y (V (y t)) t)
    (hyD : ∀ t ∈ Set.Icc a b, y t ∈ D) :
    ∀ t ∈ Set.Icc a b, y t = y 0 + ∫ u in (0 : ℝ)..t, V (y u) := by
  intro t ht
  have huIcc : Set.uIcc 0 t ⊆ Set.Icc a b := by
    rcases le_total 0 t with h0t | ht0
    · rw [Set.uIcc_of_le h0t]
      exact Set.Icc_subset_Icc ha0 ht.2
    · rw [Set.uIcc_of_ge ht0]
      exact Set.Icc_subset_Icc ht.1 h0b
  have hcont_y : ContinuousOn y (Set.Icc a b) :=
    fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt
  have hcont_Vy : ContinuousOn (fun u ↦ V (y u)) (Set.uIcc 0 t) :=
    (hV.comp hcont_y hyD).mono huIcc
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ hderiv u (huIcc hu)) hcont_Vy.intervalIntegrable
  calc y t = y 0 + (y t - y 0) := (add_sub_cancel (y 0) (y t)).symm
    _ = y 0 + ∫ u in (0 : ℝ)..t, V (y u) := by rw [hint]

private lemma hasDerivAt_of_integral_eq_on_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {V : E → E} {D : Set E} (hV : ContinuousOn V D)
    {g : ℝ → E} {x₀ : E} {a b : ℝ} (hab : a ≤ b)
    (hg_cont : Continuous g) (hgD : ∀ t : ℝ, g t ∈ D)
    (hint : ∀ t ∈ Set.Icc a b, g t = x₀ + ∫ u in (0 : ℝ)..t, V (g u)) :
    (∀ t ∈ Set.Ioo a b, HasDerivAt g (V (g t)) t) ∧
      HasDerivWithinAt g (V (g a)) (Set.Icc a b) a ∧
      HasDerivWithinAt g (V (g b)) (Set.Icc a b) b := by
  let G : ℝ → E := fun t ↦ x₀ + ∫ u in (0 : ℝ)..t, V (g u)
  have hVg : Continuous (fun u ↦ V (g u)) := hV.comp_continuous hg_cont hgD
  have hG : ∀ t : ℝ, HasDerivAt G (V (g t)) t := fun t ↦ by
    simpa [G] using (intervalIntegral.integral_hasDerivAt_right
      (hVg.intervalIntegrable 0 t) (hVg.stronglyMeasurableAtFilter _ _)
      (hVg.continuousAt)).const_add x₀
  refine ⟨fun t ht ↦ ?_, ?_, ?_⟩
  · exact (hG t).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2)
        fun u hu ↦ hint u (Ioo_subset_Icc_self hu))
  · exact (hG a).hasDerivWithinAt.congr_of_eventuallyEq
      (eventuallyEq_of_mem self_mem_nhdsWithin fun u hu ↦ hint u hu)
      (hint a (left_mem_Icc.mpr hab))
  · exact (hG b).hasDerivWithinAt.congr_of_eventuallyEq
      (eventuallyEq_of_mem self_mem_nhdsWithin fun u hu ↦ hint u hu)
      (hint b (right_mem_Icc.mpr hab))

private lemma tendsto_integral_of_tendstoUniformly_on_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : E → E} {K : Set E} (hK : IsCompact K)
    (hVK : ContinuousOn V K) {T : ℝ} (hT : 0 ≤ T)
    {z : ℕ → ℝ → E} {g : ℝ → E}
    (hz_cont : ∀ k, ContinuousOn (z k) (Set.Icc (-T) T))
    (hg_cont : ContinuousOn g (Set.Icc (-T) T))
    (hzK : ∀ k, ∀ t ∈ Set.Icc (-T) T, z k t ∈ K)
    (hgK : ∀ t ∈ Set.Icc (-T) T, g t ∈ K)
    (hunif : TendstoUniformlyOn z g atTop (Set.Icc (-T) T))
    {t : ℝ} (ht : t ∈ Set.Icc (-T) T) :
    Tendsto (fun k ↦ ∫ u in (0 : ℝ)..t, V (z k u)) atTop (𝓝 (∫ u in (0 : ℝ)..t, V (g u))) := by
  have huIcc : Set.uIcc 0 t ⊆ Set.Icc (-T) T := by
    rcases le_total 0 t with h0t | ht0
    · rw [Set.uIcc_of_le h0t]
      exact Set.Icc_subset_Icc (neg_nonpos.mpr hT) ht.2
    · rw [Set.uIcc_of_ge ht0]
      exact Set.Icc_subset_Icc ht.1 hT
  have hV_unif : UniformContinuousOn V K := hK.uniformContinuousOn_of_continuous hVK
  have h_int_g : IntervalIntegrable (fun u ↦ V (g u)) volume 0 t :=
    ((hVK.comp hg_cont hgK).mono huIcc).intervalIntegrable
  have h_int_z : ∀ k, IntervalIntegrable (fun u ↦ V (z k u)) volume 0 t := fun k ↦
    ((hVK.comp (hz_cont k) (hzK k)).mono huIcc).intervalIntegrable
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hT1 : 0 < T + 1 := by linarith
  have hη : 0 < ε / (T + 1) := div_pos hε hT1
  obtain ⟨δ, hδ, hδV⟩ := Metric.uniformContinuousOn_iff.mp hV_unif (ε / (T + 1)) hη
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif δ hδ)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (h_int_z k) h_int_g]
  have hbound : ∀ u ∈ Set.uIoc 0 t, ‖V (z k u) - V (g u)‖ ≤ ε / (T + 1) := by
    intro u hu
    have hu' : u ∈ Set.Icc (-T) T := huIcc (Set.Ioc_subset_Icc_self hu)
    rw [← dist_eq_norm]
    exact (hδV (z k u) (hzK k u hu') (g u) (hgK u hu')
      (by rw [dist_comm]; exact hN k hk u hu')).le
  have htabs : |t - 0| ≤ T := by
    rw [sub_zero, abs_le]
    exact ⟨ht.1, ht.2⟩
  calc ‖∫ u in (0 : ℝ)..t, (V (z k u) - V (g u))‖
      ≤ (ε / (T + 1)) * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ ≤ (ε / (T + 1)) * T := by gcongr
    _ < (ε / (T + 1)) * (T + 1) := by gcongr; linarith
    _ = ε := div_mul_cancel₀ ε hT1.ne'

private lemma subseq_tendstoUniformlyOn_Icc_of_lipschitzWith {E : Type*} [NormedAddCommGroup E]
    {K : Set E} (hK : IsCompact K) {T : ℝ} (hT : 0 ≤ T) {M : ℝ≥0}
    (z : ℕ → ℝ → E) (hLip : ∀ k, LipschitzWith M (z k))
    (hzK : ∀ k, ∀ t ∈ Set.Icc (-T) T, z k t ∈ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : C(Set.Icc (-T) T, E),
      TendstoUniformlyOn (fun n ↦ z (φ n))
        (fun t ↦ g ⟨clampIcc (-T) T t, clampIcc_mem_Icc (by linarith) t⟩) atTop
        (Set.Icc (-T) T) := by
  let I := Set.Icc (-T) T
  let G : ℕ → C(I, E) := fun k ↦
    ⟨fun t : I ↦ z k t.1, ((hLip k).continuous.comp continuous_subtype_val)⟩
  have hG_lip : ∀ k, LipschitzWith M (G k) := fun k s t ↦ hLip k s.1 t.1
  have hequi : Equicontinuous fun k ↦ ⇑(G k) :=
    (LipschitzWith.uniformEquicontinuous (fun k ↦ ⇑(G k)) M hG_lip).equicontinuous
  have hpt : ∀ t : I, ∃ Q, IsCompact Q ∧ ∀ k, G k t ∈ Q := fun t ↦
    ⟨K, hK, fun k ↦ hzK k t.1 t.2⟩
  obtain ⟨g, -, φ, hφ, hlim⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi hpt).tendsto_subseq
      (fun n ↦ subset_closure (mem_range_self n))
  have hunif : TendstoUniformly (fun n (t : I) ↦ z (φ n) t.1) g atTop :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mp hlim
  refine ⟨φ, hφ, g, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  rw [Metric.tendstoUniformly_iff] at hunif
  intro ε hε
  filter_upwards [hunif ε hε] with n hn t ht
  have hmem : clampIcc (-T) T t ∈ I := clampIcc_mem_Icc (by linarith) t
  have heq : (⟨clampIcc (-T) T t, hmem⟩ : I) = ⟨t, ht⟩ :=
    Subtype.ext (clampIcc_of_mem_Icc ht)
  rw [heq]
  exact hn ⟨t, ht⟩

private lemma exists_unique_odeSol_glue_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {V : E → E} {D : Set E} (hV : ContinuousOn V D)
    (huniq : HasUniqueGlobalODESol V D) {x₀ : D} {σ : ℝ} (hσ : 0 < σ)
    {g : ℝ → E} (hg_cont : Continuous g) (hgD : ∀ t : ℝ, g t ∈ D)
    (hint : ∀ t ∈ Set.Icc 0 σ, g t = x₀.1 + ∫ u in (0 : ℝ)..t, V (g u)) :
    g σ = (odeSol V D huniq σ x₀ : E) := by
  have hg0 : g 0 = x₀.1 := by simpa using hint 0 (left_mem_Icc.mpr hσ.le)
  obtain ⟨hderiv_oo, hderiv_0, hderiv_σ⟩ :=
    hasDerivAt_of_integral_eq_on_Icc hV hσ.le hg_cont hgD hint
  have hderiv_0_Ici : HasDerivWithinAt g (V (g 0)) (Set.Ici 0) 0 :=
    hderiv_0.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hσ)
  have hderiv_σ_Iic : HasDerivWithinAt g (V (g σ)) (Set.Iic σ) σ :=
    hderiv_σ.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hσ)
  let xσ : D := ⟨g σ, hgD σ⟩
  let w : ℝ → E := fun t ↦
    if t ≤ 0 then (odeSol V D huniq t x₀ : E)
    else if t ≤ σ then g t
    else (odeSol V D huniq (t - σ) xσ : E)
  have hw0 : w 0 = x₀.1 := by simp [w]
  have hw_le0 : ∀ t ≤ 0, w t = (odeSol V D huniq t x₀ : E) := fun t ht ↦ by simp [w, ht]
  have hw_Icc : ∀ t ∈ Set.Icc 0 σ, w t = g t := by
    intro t ht
    by_cases ht0 : t ≤ 0
    · have hteq : t = 0 := le_antisymm ht0 ht.1
      subst hteq
      simp [w, hg0]
    · simp [w, ht0, ht.2]
  have hw_geσ : ∀ t ≥ σ, w t = (odeSol V D huniq (t - σ) xσ : E) := by
    intro t ht
    have ht0 : ¬ t ≤ 0 := not_le.mpr (hσ.trans_le ht)
    by_cases htσ : t ≤ σ
    · have hteq : t = σ := le_antisymm htσ ht
      subst hteq
      simp [w, ht0, xσ]
    · simp [w, ht0, htσ]
  have hw_eq : w σ = (odeSol V D huniq σ x₀ : E) := by
    refine eq_odeSol_of_hasDerivAt huniq hw0 (fun t ↦ ⟨?_, ?_⟩) σ
    · rcases lt_trichotomy t 0 with ht0 | rfl | ht0
      · have hev : w =ᶠ[𝓝 t] fun s ↦ (odeSol V D huniq s x₀ : E) :=
          Filter.eventuallyEq_of_mem (Iio_mem_nhds ht0) fun s hs ↦ hw_le0 s (le_of_lt hs)
        rw [hw_le0 t ht0.le]
        exact (hasDerivAt_odeSol V D huniq t x₀).congr_of_eventuallyEq hev
      · have hleft : HasDerivWithinAt w (V (w 0)) (Set.Iic 0) 0 := by
          rw [hw_le0 0 le_rfl]
          exact (hasDerivAt_odeSol V D huniq 0 x₀).hasDerivWithinAt.congr_of_eventuallyEq
            (eventuallyEq_of_mem self_mem_nhdsWithin hw_le0) (hw_le0 0 le_rfl)
        have hright : HasDerivWithinAt w (V (w 0)) (Set.Ici 0) 0 := by
          rw [hw_Icc 0 (left_mem_Icc.mpr hσ.le)]
          refine hderiv_0_Ici.congr_of_eventuallyEq ?_ (hw_Icc 0 (left_mem_Icc.mpr hσ.le))
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hσ)] with s hs1 hs2
          exact hw_Icc s ⟨hs1, hs2.le⟩
        have hunion := hleft.union hright
        rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      · rcases lt_trichotomy t σ with htσ | htσ_eq | htσ
        · have hev : w =ᶠ[𝓝 t] g :=
            Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht0 htσ) fun s hs ↦
              hw_Icc s (Ioo_subset_Icc_self hs)
          rw [hw_Icc t ⟨ht0.le, htσ.le⟩]
          exact (hderiv_oo t ⟨ht0, htσ⟩).congr_of_eventuallyEq hev
        · rw [htσ_eq]
          have hleft : HasDerivWithinAt w (V (w σ)) (Set.Iic σ) σ := by
            rw [hw_Icc σ (right_mem_Icc.mpr hσ.le)]
            refine hderiv_σ_Iic.congr_of_eventuallyEq ?_ (hw_Icc σ (right_mem_Icc.mpr hσ.le))
            filter_upwards [self_mem_nhdsWithin,
              nhdsWithin_le_nhds (Ioi_mem_nhds hσ)] with s hs1 hs2
            exact hw_Icc s ⟨hs2.le, hs1⟩
          have hright : HasDerivWithinAt w (V (w σ)) (Set.Ici σ) σ := by
            rw [hw_geσ σ le_rfl]
            exact (hasDerivAt_odeSol_sub_const huniq xσ σ σ).hasDerivWithinAt.congr_of_eventuallyEq
              (eventuallyEq_of_mem self_mem_nhdsWithin hw_geσ) (hw_geσ σ le_rfl)
          have hunion := hleft.union hright
          rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
        · have hev : w =ᶠ[𝓝 t] fun s ↦ (odeSol V D huniq (s - σ) xσ : E) :=
            Filter.eventuallyEq_of_mem (Ioi_mem_nhds htσ) fun s hs ↦ hw_geσ s (le_of_lt hs)
          rw [hw_geσ t htσ.le]
          exact (hasDerivAt_odeSol_sub_const huniq xσ σ t).congr_of_eventuallyEq hev
    · dsimp only [w]
      split_ifs
      · exact (odeSol V D huniq t x₀).2
      · exact hgD t
      · exact (odeSol V D huniq (t - σ) xσ).2
  simpa [hw_Icc σ (right_mem_Icc.mpr hσ.le)] using hw_eq

private lemma exists_unique_odeSol_glue_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {V : E → E} {D : Set E} (hV : ContinuousOn V D)
    (huniq : HasUniqueGlobalODESol V D) {x₀ : D} {σ : ℝ} (hσ : σ < 0)
    {g : ℝ → E} (hg_cont : Continuous g) (hgD : ∀ t : ℝ, g t ∈ D)
    (hint : ∀ t ∈ Set.Icc σ 0, g t = x₀.1 + ∫ u in (0 : ℝ)..t, V (g u)) :
    g σ = (odeSol V D huniq σ x₀ : E) := by
  have hg0 : g 0 = x₀.1 := by simpa using hint 0 (right_mem_Icc.mpr hσ.le)
  obtain ⟨hderiv_oo, hderiv_σ, hderiv_0⟩ :=
    hasDerivAt_of_integral_eq_on_Icc hV hσ.le hg_cont hgD hint
  have hderiv_σ_Ici : HasDerivWithinAt g (V (g σ)) (Set.Ici σ) σ :=
    hderiv_σ.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hσ)
  have hderiv_0_Iic : HasDerivWithinAt g (V (g 0)) (Set.Iic 0) 0 :=
    hderiv_0.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hσ)
  let xσ : D := ⟨g σ, hgD σ⟩
  let w : ℝ → E := fun t ↦
    if t ≤ σ then (odeSol V D huniq (t - σ) xσ : E)
    else if t ≤ 0 then g t
    else (odeSol V D huniq t x₀ : E)
  have hw0 : w 0 = x₀.1 := by
    have h0σ : ¬ (0 : ℝ) ≤ σ := not_le.mpr hσ
    simp [w, h0σ, hg0]
  have hw_leσ : ∀ t ≤ σ, w t = (odeSol V D huniq (t - σ) xσ : E) := fun t ht ↦ by simp [w, ht]
  have hw_Icc : ∀ t ∈ Set.Icc σ 0, w t = g t := by
    intro t ht
    by_cases htσ : t ≤ σ
    · have hteq : t = σ := le_antisymm htσ ht.1
      subst hteq
      simp [w, xσ]
    · simp [w, htσ, ht.2]
  have hw_ge0 : ∀ t ≥ 0, w t = (odeSol V D huniq t x₀ : E) := by
    intro t ht
    have htσ : ¬ t ≤ σ := not_le.mpr (hσ.trans_le ht)
    by_cases ht0 : t ≤ 0
    · have hteq : t = 0 := le_antisymm ht0 ht
      subst hteq
      simp [w, htσ, hg0]
    · simp [w, htσ, ht0]
  have hw_eq : w σ = (odeSol V D huniq σ x₀ : E) := by
    refine eq_odeSol_of_hasDerivAt huniq hw0 (fun t ↦ ⟨?_, ?_⟩) σ
    · rcases lt_trichotomy t σ with htσ | htσ_eq | htσ
      · have hev : w =ᶠ[𝓝 t] fun s ↦ (odeSol V D huniq (s - σ) xσ : E) :=
          Filter.eventuallyEq_of_mem (Iio_mem_nhds htσ) fun s hs ↦ hw_leσ s (le_of_lt hs)
        rw [hw_leσ t htσ.le]
        exact (hasDerivAt_odeSol_sub_const huniq xσ σ t).congr_of_eventuallyEq hev
      · rw [htσ_eq]
        have hleft : HasDerivWithinAt w (V (w σ)) (Set.Iic σ) σ := by
          rw [hw_leσ σ le_rfl]
          exact (hasDerivAt_odeSol_sub_const huniq xσ σ σ).hasDerivWithinAt.congr_of_eventuallyEq
            (eventuallyEq_of_mem self_mem_nhdsWithin hw_leσ) (hw_leσ σ le_rfl)
        have hright : HasDerivWithinAt w (V (w σ)) (Set.Ici σ) σ := by
          rw [hw_Icc σ (left_mem_Icc.mpr hσ.le)]
          refine hderiv_σ_Ici.congr_of_eventuallyEq ?_ (hw_Icc σ (left_mem_Icc.mpr hσ.le))
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hσ)] with s hs1 hs2
          exact hw_Icc s ⟨hs1, hs2.le⟩
        have hunion := hleft.union hright
        rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      · rcases lt_trichotomy t 0 with ht0 | rfl | ht0
        · have hev : w =ᶠ[𝓝 t] g :=
            Filter.eventuallyEq_of_mem (Ioo_mem_nhds htσ ht0) fun s hs ↦
              hw_Icc s (Ioo_subset_Icc_self hs)
          rw [hw_Icc t ⟨htσ.le, ht0.le⟩]
          exact (hderiv_oo t ⟨htσ, ht0⟩).congr_of_eventuallyEq hev
        · have hleft : HasDerivWithinAt w (V (w 0)) (Set.Iic 0) 0 := by
            rw [hw_Icc 0 (right_mem_Icc.mpr hσ.le)]
            refine hderiv_0_Iic.congr_of_eventuallyEq ?_ (hw_Icc 0 (right_mem_Icc.mpr hσ.le))
            filter_upwards [self_mem_nhdsWithin,
              nhdsWithin_le_nhds (Ioi_mem_nhds hσ)] with s hs1 hs2
            exact hw_Icc s ⟨hs2.le, hs1⟩
          have hright : HasDerivWithinAt w (V (w 0)) (Set.Ici 0) 0 := by
            rw [hw_ge0 0 le_rfl]
            exact (hasDerivAt_odeSol V D huniq 0 x₀).hasDerivWithinAt.congr_of_eventuallyEq
              (eventuallyEq_of_mem self_mem_nhdsWithin hw_ge0) (hw_ge0 0 le_rfl)
          have hunion := hleft.union hright
          rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
        · have hev : w =ᶠ[𝓝 t] fun s ↦ (odeSol V D huniq s x₀ : E) :=
            Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht0) fun s hs ↦ hw_ge0 s (le_of_lt hs)
          rw [hw_ge0 t ht0.le]
          exact (hasDerivAt_odeSol V D huniq t x₀).congr_of_eventuallyEq hev
    · dsimp only [w]
      split_ifs
      · exact (odeSol V D huniq (t - σ) xσ).2
      · exact hgD t
      · exact (odeSol V D huniq t x₀).2
  simpa [hw_Icc σ (left_mem_Icc.mpr hσ.le)] using hw_eq

private lemma eventually_odeSol_mem_cthickening_on_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {V : E → E} {D : Set E}
    (hV : ContinuousOn V D) (huniq : HasUniqueGlobalODESol V D)
    {x₀ : D} {x : ℕ → D} (hx : Tendsto x atTop (𝓝 x₀))
    {T r : ℝ} (hT : 0 < T) (hr : 0 < r)
    (hK_comp : IsCompact (Metric.cthickening r
      ((fun t : ℝ ↦ (odeSol V D huniq t x₀ : E)) '' Set.Icc (-T) T)))
    (hKD : Metric.cthickening r
      ((fun t : ℝ ↦ (odeSol V D huniq t x₀ : E)) '' Set.Icc (-T) T) ⊆ D) :
    ∀ᶠ k in atTop, ∀ t ∈ Set.Icc (-T) T,
      (odeSol V D huniq t (x k) : E) ∈
        Metric.cthickening r ((fun s : ℝ ↦ (odeSol V D huniq s x₀ : E)) '' Set.Icc (-T) T) := by
  let Γ₀ : Set E := (fun t : ℝ ↦ (odeSol V D huniq t x₀ : E)) '' Set.Icc (-T) T
  let K : Set E := Metric.cthickening r Γ₀
  have hΓ₀_ne : Γ₀.Nonempty := ⟨(x₀ : E), ⟨0, ⟨by linarith, by linarith⟩, by simp⟩⟩
  have hΓ₀_comp : IsCompact Γ₀ :=
    isCompact_Icc.image (continuous_subtype_val.comp (continuous_odeSol_fst V D huniq x₀))
  have hx0_Γ₀ : (x₀ : E) ∈ Γ₀ := ⟨0, ⟨by linarith, by linarith⟩, by simp⟩
  have hK_ne : K.Nonempty := ⟨(x₀ : E), Metric.self_subset_cthickening Γ₀ hx0_Γ₀⟩
  obtain ⟨M₀, hM₀⟩ := hK_comp.bddAbove_image (hV.mono hKD).norm
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hVK_bound : ∀ y ∈ K, ‖V y‖ ≤ M :=
    fun y hy ↦ (hM₀ (mem_image_of_mem _ hy)).trans (le_max_left _ _)
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  obtain ⟨ψ, hψ, hbad⟩ := extraction_of_frequently_atTop hnot
  have hxψ : Tendsto (fun k ↦ (x (ψ k) : E)) atTop (𝓝 (x₀ : E)) :=
    (continuous_subtype_val.tendsto x₀).comp (hx.comp hψ.tendsto_atTop)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hxψ r hr
  have hexit : ∀ k ≥ N₀, ∃ σ ∈ Set.Icc (-T) T,
      Metric.infDist (odeSol V D huniq σ (x (ψ k)) : E) Γ₀ = r ∧
      ∀ t ∈ Set.Icc (min 0 σ) (max 0 σ), (odeSol V D huniq t (x (ψ k)) : E) ∈ K := by
    intro k hk
    let y : ℝ → E := fun t ↦ (odeSol V D huniq t (x (ψ k)) : E)
    have hy_cont : Continuous y :=
      continuous_subtype_val.comp (continuous_odeSol_fst V D huniq (x (ψ k)))
    let S : Set ℝ := {t ∈ Set.Icc (-T) T | r ≤ Metric.infDist (y t) Γ₀}
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter
        (isClosed_le continuous_const ((Metric.continuous_infDist_pt Γ₀).comp hy_cont))
    have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed (fun _ ht ↦ ht.1)
    have hk_not := hbad k
    push Not at hk_not
    obtain ⟨t₁, ht₁_Icc, ht₁_notK⟩ := hk_not
    rw [← setOf_infDist_le_eq_cthickening hΓ₀_ne hr.le, mem_ofPred_eq, not_le] at ht₁_notK
    have hS_ne : S.Nonempty := ⟨t₁, ht₁_Icc, ht₁_notK.le⟩
    obtain ⟨σ, hσS, hσmin⟩ := hS_comp.exists_isMinOn hS_ne continuous_abs.continuousOn
    have h0_lt : Metric.infDist (y 0) Γ₀ < r := by
      calc Metric.infDist (y 0) Γ₀ ≤ dist (y 0) (x₀ : E) := Metric.infDist_le_dist_of_mem hx0_Γ₀
        _ = dist (x (ψ k) : E) (x₀ : E) := by simp [y]
        _ < r := hN₀ k hk
    have hσ_ne0 : σ ≠ 0 := by
      rintro rfl
      linarith [hσS.2]
    have h_open_lt : ∀ t ∈ Set.Ioo (min 0 σ) (max 0 σ), Metric.infDist (y t) Γ₀ < r := by
      intro t ht
      have ht_Icc : t ∈ Set.Icc (-T) T := by
        rcases le_total 0 σ with h0σ | hσ0
        · rw [min_eq_left h0σ, max_eq_right h0σ] at ht
          exact ⟨by linarith [ht.1], ht.2.le.trans hσS.1.2⟩
        · rw [min_eq_right hσ0, max_eq_left hσ0] at ht
          exact ⟨hσS.1.1.trans ht.1.le, by linarith [ht.2]⟩
      have ht_abs : |t| < |σ| := by
        rcases lt_or_gt_of_ne hσ_ne0 with hσ0 | h0σ
        · rw [min_eq_right hσ0.le, max_eq_left hσ0.le] at ht
          rw [abs_of_neg hσ0, abs_of_neg ht.2]
          linarith [ht.1]
        · rw [min_eq_left h0σ.le, max_eq_right h0σ.le] at ht
          rw [abs_of_pos h0σ, abs_of_pos ht.1]
          linarith [ht.2]
      by_contra hge
      push Not at hge
      exact not_le.mpr ht_abs (hσmin ⟨ht_Icc, hge⟩)
    have h_Icc_le : ∀ t ∈ Set.Icc (min 0 σ) (max 0 σ), Metric.infDist (y t) Γ₀ ≤ r := by
      have hcont_d : Continuous (fun t ↦ Metric.infDist (y t) Γ₀) :=
        (Metric.continuous_infDist_pt Γ₀).comp hy_cont
      have hcl : closure (Set.Ioo (min 0 σ) (max 0 σ)) = Set.Icc (min 0 σ) (max 0 σ) :=
        closure_Ioo (min_lt_max.mpr hσ_ne0.symm).ne
      intro t ht
      rw [← hcl] at ht
      exact isClosed_le hcont_d continuous_const |>.closure_subset_iff.mpr
        (fun u hu ↦ (h_open_lt u hu).le) ht
    refine ⟨σ, hσS.1, le_antisymm (h_Icc_le σ ⟨min_le_right _ _, le_max_right _ _⟩) hσS.2,
      fun t ht ↦ ?_⟩
    dsimp only [K]
    rw [← setOf_infDist_le_eq_cthickening hΓ₀_ne hr.le]
    exact h_Icc_le t ht
  choose! σ hσ_Icc hσ_dist hσ_mem using hexit
  let z : ℕ → ℝ → E := fun k t ↦
    let m := k + N₀
    (odeSol V D huniq (clampIcc (min 0 (σ m)) (max 0 (σ m)) t) (x (ψ m)) : E)
  have hzK : ∀ k, ∀ t ∈ Set.Icc (-T) T, z k t ∈ K := by
    intro k _ _
    exact hσ_mem (k + N₀) (by omega) _ (clampIcc_mem_Icc min_le_max _)
  have hz_lip : ∀ k, LipschitzWith ⟨M, hM⟩ (z k) := by
    intro k
    let m := k + N₀
    refine lipschitzWith_comp_clampIcc min_le_max hM
      (fun t _ ↦ hasDerivAt_odeSol V D huniq t (x (ψ m)))
      (fun t ht ↦ hVK_bound _ (hσ_mem m (by omega) t ht))
  obtain ⟨α, hα, g, hunif⟩ :=
    subseq_tendstoUniformlyOn_Icc_of_lipschitzWith hK_comp hT.le z hz_lip hzK
  obtain ⟨σ₀, hσ₀_Icc, β, hβ, hσ_lim⟩ :=
    isCompact_Icc.tendsto_subseq (fun n ↦ hσ_Icc (α n + N₀) (by omega))
  have hTT : -T ≤ T := by linarith
  let gExt : ℝ → E := fun t ↦ g ⟨clampIcc (-T) T t, clampIcc_mem_Icc hTT t⟩
  have hgExt_cont : Continuous gExt :=
    g.continuous.comp ((lipschitzWith_clampIcc (-T) T).continuous.subtype_mk _)
  have hgExt_K : ∀ t : ℝ, gExt t ∈ K := fun t ↦ by
    have ht_mem : clampIcc (-T) T t ∈ Set.Icc (-T) T := clampIcc_mem_Icc hTT t
    have hlim : Tendsto (fun n ↦ z (α n) (clampIcc (-T) T t)) atTop (𝓝 (gExt t)) := by
      simpa [gExt, clampIcc_of_mem_Icc ht_mem] using
        hunif.tendsto_at (x := clampIcc (-T) T t) ht_mem
    exact hK_comp.isClosed.mem_of_tendsto hlim
      (Eventually.of_forall fun n ↦ hzK (α n) _ ht_mem)
  have hgExt_D : ∀ t : ℝ, gExt t ∈ D := fun t ↦ hKD (hgExt_K t)
  have hunif_β : TendstoUniformlyOn (fun n ↦ z (α (β n))) gExt atTop (Set.Icc (-T) T) := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    filter_upwards [hβ.tendsto_atTop.eventually (hunif ε hε)] with n hn t ht
    simpa [gExt, clampIcc_of_mem_Icc ht] using hn t ht
  have hgExt_lim : Tendsto (fun n ↦ z (α (β n)) (σ (α (β n) + N₀))) atTop (𝓝 (gExt σ₀)) :=
    hunif_β.tendsto_comp hgExt_cont.continuousWithinAt
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hσ_lim
        (Eventually.of_forall fun n ↦ hσ_Icc (α (β n) + N₀) (by omega)))
  have hgExt_dist : Metric.infDist (gExt σ₀) Γ₀ = r := by
    refine tendsto_nhds_unique
      (((Metric.continuous_infDist_pt Γ₀).tendsto (gExt σ₀)).comp hgExt_lim) ?_
    have hconst : ∀ n, Metric.infDist (z (α (β n)) (σ (α (β n) + N₀))) Γ₀ = r := by
      intro n
      have hmem : σ (α (β n) + N₀) ∈
          Set.Icc (min 0 (σ (α (β n) + N₀))) (max 0 (σ (α (β n) + N₀))) :=
        ⟨min_le_right _ _, le_max_right _ _⟩
      dsimp only [z]
      rw [clampIcc_of_mem_Icc hmem]
      exact hσ_dist (α (β n) + N₀) (by omega)
    simp [Function.comp_def, hconst]
  have hgExt_0 : gExt 0 = (x₀ : E) := by
    have h0Icc : (0 : ℝ) ∈ Set.Icc (-T) T := ⟨by linarith, hT.le⟩
    refine tendsto_nhds_unique (hunif.tendsto_at h0Icc) ?_
    have h0_eq : (fun n ↦ z (α n) 0) = fun n ↦ (x (ψ (α n + N₀)) : E) := by
      ext n
      have hmem : (0 : ℝ) ∈ Set.Icc (min 0 (σ (α n + N₀))) (max 0 (σ (α n + N₀))) :=
        ⟨min_le_left _ _, le_max_left _ _⟩
      simp [z, clampIcc_of_mem_Icc hmem]
    rw [h0_eq]
    exact hxψ.comp ((hα.add_const N₀).tendsto_atTop)
  have hσ₀_ne0 : σ₀ ≠ 0 := by
    rintro rfl
    rw [hgExt_0, Metric.infDist_zero_of_mem hx0_Γ₀] at hgExt_dist
    linarith
  have hV_unif : UniformContinuousOn V K := hK_comp.uniformContinuousOn_of_continuous (hV.mono hKD)
  rcases lt_or_gt_of_ne hσ₀_ne0 with hσ₀_neg | hσ₀_pos
  · have hev_neg : ∀ᶠ n in atTop, σ (α (β n) + N₀) < 0 := hσ_lim.eventually (Iio_mem_nhds hσ₀_neg)
    have hint_Ioc : ∀ t ∈ Set.Ioc σ₀ 0, gExt t = (x₀ : E) + ∫ u in (0 : ℝ)..t, V (gExt u) := by
      intro t ht
      have ht_Icc : t ∈ Set.Icc (-T) T := ⟨hσ₀_Icc.1.trans ht.1.le, by linarith [ht.2]⟩
      have hev_t : ∀ᶠ n in atTop, t ∈
          Set.Icc (min 0 (σ (α (β n) + N₀))) (max 0 (σ (α (β n) + N₀))) := by
        filter_upwards [hev_neg, hσ_lim.eventually (Iio_mem_nhds ht.1)] with n hn1 hn2
        rw [min_eq_right hn1.le, max_eq_left hn1.le]
        exact ⟨hn2.le, ht.2⟩
      have h_lhs : Tendsto (fun n ↦ z (α (β n)) t) atTop (𝓝 (gExt t)) :=
        hunif_β.tendsto_at ht_Icc
      have h_rhs : Tendsto (fun n ↦ (x (ψ (α (β n) + N₀)) : E) +
          ∫ u in (0 : ℝ)..t, V (z (α (β n)) u)) atTop
          (𝓝 ((x₀ : E) + ∫ u in (0 : ℝ)..t, V (gExt u))) := by
        refine (hxψ.comp (((hα.comp hβ).add_const N₀).tendsto_atTop)).add ?_
        exact tendsto_integral_of_tendstoUniformly_on_Icc hK_comp (hV.mono hKD) hT.le
          (fun n u _ ↦ (hz_lip (α (β n))).continuous.continuousWithinAt)
          hgExt_cont.continuousOn (fun n ↦ hzK (α (β n)))
          (fun u _ ↦ hgExt_K u) hunif_β ht_Icc
      have hev_eq : ∀ᶠ n in atTop, z (α (β n)) t =
          (x (ψ (α (β n) + N₀)) : E) + ∫ u in (0 : ℝ)..t, V (z (α (β n)) u) := by
        filter_upwards [hev_t] with n hn
        let m := α (β n) + N₀
        have hz_eq : EqOn (z (α (β n))) (fun u ↦ (odeSol V D huniq u (x (ψ m)) : E))
            (Set.Icc (min 0 (σ m)) (max 0 (σ m))) := fun u hu ↦ by
          simp [z, m, clampIcc_of_mem_Icc hu]
        have huIcc : Set.uIcc 0 t ⊆ Set.Icc (min 0 (σ m)) (max 0 (σ m)) := by
          rw [Set.uIcc_of_ge ht.2]
          exact Set.Icc_subset_Icc hn.1 (le_max_left _ _)
        have hint_y := integral_eq_sub_of_hasDerivAt_zero hV (min_le_left _ _) (le_max_left _ _)
          (fun u _ ↦ hasDerivAt_odeSol V D huniq u (x (ψ m)))
          (fun u _ ↦ (odeSol V D huniq u (x (ψ m))).2) t hn
        rw [hz_eq hn]
        have hint_congr : ∫ u in (0 : ℝ)..t, V (z (α (β n)) u) =
            ∫ u in (0 : ℝ)..t, V (odeSol V D huniq u (x (ψ m)) : E) := by
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          rw [hz_eq (huIcc hu)]
        rw [hint_congr]
        simpa [m] using hint_y
      exact tendsto_nhds_unique h_lhs (h_rhs.congr' (hev_eq.mono fun _ h ↦ h.symm))
    have hint_Icc : ∀ t ∈ Set.Icc σ₀ 0, gExt t = (x₀ : E) + ∫ u in (0 : ℝ)..t, V (gExt u) := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
      · have hVg : Continuous (fun u ↦ V (gExt u)) := hV.comp_continuous hgExt_cont hgExt_D
        have hG_cont : Continuous (fun s ↦ (x₀ : E) + ∫ u in (0 : ℝ)..s, V (gExt u)) :=
          continuous_const.add
            (intervalIntegral.continuous_primitive (fun a b ↦ hVg.intervalIntegrable a b) 0)
        have hcl : σ₀ ∈ closure (Set.Ioc σ₀ 0) := by
          rw [closure_Ioc hσ₀_neg.ne]
          exact left_mem_Icc.mpr hσ₀_neg.le
        exact isClosed_eq hgExt_cont hG_cont |>.closure_subset_iff.mpr hint_Ioc hcl
      · exact hint_Ioc t ⟨ht_gt, ht.2⟩
    have hsol_eq := exists_unique_odeSol_glue_neg hV huniq hσ₀_neg hgExt_cont hgExt_D hint_Icc
    have hmem_Γ₀ : gExt σ₀ ∈ Γ₀ := ⟨σ₀, hσ₀_Icc, hsol_eq.symm⟩
    rw [Metric.infDist_zero_of_mem hmem_Γ₀] at hgExt_dist
    linarith
  · have hev_pos : ∀ᶠ n in atTop, 0 < σ (α (β n) + N₀) := hσ_lim.eventually (Ioi_mem_nhds hσ₀_pos)
    have hint_Ico : ∀ t ∈ Set.Ico 0 σ₀, gExt t = (x₀ : E) + ∫ u in (0 : ℝ)..t, V (gExt u) := by
      intro t ht
      have ht_Icc : t ∈ Set.Icc (-T) T := ⟨by linarith [ht.1], ht.2.le.trans hσ₀_Icc.2⟩
      have hev_t : ∀ᶠ n in atTop, t ∈
          Set.Icc (min 0 (σ (α (β n) + N₀))) (max 0 (σ (α (β n) + N₀))) := by
        filter_upwards [hev_pos, hσ_lim.eventually (Ioi_mem_nhds ht.2)] with n hn1 hn2
        rw [min_eq_left hn1.le, max_eq_right hn1.le]
        exact ⟨ht.1, hn2.le⟩
      have h_lhs : Tendsto (fun n ↦ z (α (β n)) t) atTop (𝓝 (gExt t)) :=
        hunif_β.tendsto_at ht_Icc
      have h_rhs : Tendsto (fun n ↦ (x (ψ (α (β n) + N₀)) : E) +
          ∫ u in (0 : ℝ)..t, V (z (α (β n)) u)) atTop
          (𝓝 ((x₀ : E) + ∫ u in (0 : ℝ)..t, V (gExt u))) := by
        refine (hxψ.comp (((hα.comp hβ).add_const N₀).tendsto_atTop)).add ?_
        exact tendsto_integral_of_tendstoUniformly_on_Icc hK_comp (hV.mono hKD) hT.le
          (fun n u _ ↦ (hz_lip (α (β n))).continuous.continuousWithinAt)
          hgExt_cont.continuousOn (fun n ↦ hzK (α (β n)))
          (fun u _ ↦ hgExt_K u) hunif_β ht_Icc
      have hev_eq : ∀ᶠ n in atTop, z (α (β n)) t =
          (x (ψ (α (β n) + N₀)) : E) + ∫ u in (0 : ℝ)..t, V (z (α (β n)) u) := by
        filter_upwards [hev_t] with n hn
        let m := α (β n) + N₀
        have hz_eq : EqOn (z (α (β n))) (fun u ↦ (odeSol V D huniq u (x (ψ m)) : E))
            (Set.Icc (min 0 (σ m)) (max 0 (σ m))) := fun u hu ↦ by
          simp [z, m, clampIcc_of_mem_Icc hu]
        have huIcc : Set.uIcc 0 t ⊆ Set.Icc (min 0 (σ m)) (max 0 (σ m)) := by
          rw [Set.uIcc_of_le ht.1]
          exact Set.Icc_subset_Icc (min_le_left _ _) hn.2
        have hint_y := integral_eq_sub_of_hasDerivAt_zero hV (min_le_left _ _) (le_max_left _ _)
          (fun u _ ↦ hasDerivAt_odeSol V D huniq u (x (ψ m)))
          (fun u _ ↦ (odeSol V D huniq u (x (ψ m))).2) t hn
        rw [hz_eq hn]
        have hint_congr : ∫ u in (0 : ℝ)..t, V (z (α (β n)) u) =
            ∫ u in (0 : ℝ)..t, V (odeSol V D huniq u (x (ψ m)) : E) := by
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          rw [hz_eq (huIcc hu)]
        rw [hint_congr]
        simpa [m] using hint_y
      exact tendsto_nhds_unique h_lhs (h_rhs.congr' (hev_eq.mono fun _ h ↦ h.symm))
    have hint_Icc : ∀ t ∈ Set.Icc 0 σ₀, gExt t = (x₀ : E) + ∫ u in (0 : ℝ)..t, V (gExt u) := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with hteq | ht_lt
      · have hVg : Continuous (fun u ↦ V (gExt u)) := hV.comp_continuous hgExt_cont hgExt_D
        have hG_cont : Continuous (fun s ↦ (x₀ : E) + ∫ u in (0 : ℝ)..s, V (gExt u)) :=
          continuous_const.add
            (intervalIntegral.continuous_primitive (fun a b ↦ hVg.intervalIntegrable a b) 0)
        have hcl : σ₀ ∈ closure (Set.Ico 0 σ₀) := by
          rw [closure_Ico (by linarith : (0 : ℝ) ≠ σ₀)]
          exact right_mem_Icc.mpr hσ₀_pos.le
        rw [hteq]
        exact isClosed_eq hgExt_cont hG_cont |>.closure_subset_iff.mpr hint_Ico hcl
      · exact hint_Ico t ⟨ht.1, ht_lt⟩
    have hsol_eq := exists_unique_odeSol_glue_pos hV huniq hσ₀_pos hgExt_cont hgExt_D hint_Icc
    have hmem_Γ₀ : gExt σ₀ ∈ Γ₀ := ⟨σ₀, hσ₀_Icc, hsol_eq.symm⟩
    rw [Metric.infDist_zero_of_mem hmem_Γ₀] at hgExt_dist
    linarith

private lemma seqContinuous_odeSol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {V : E → E} {D : Set E} (hD : IsOpen D)
    (hV : ContinuousOn V D) (huniq : HasUniqueGlobalODESol V D) :
    SeqContinuous (fun p : ℝ × D ↦ odeSol V D huniq p.1 p.2) := by
  intro p ⟨τ, x₀⟩ hp
  have ht : Tendsto (fun k ↦ (p k).1) atTop (𝓝 τ) := continuous_fst.tendsto (τ, x₀) |>.comp hp
  have hx : Tendsto (fun k ↦ (p k).2) atTop (𝓝 x₀) := continuous_snd.tendsto (τ, x₀) |>.comp hp
  let T : ℝ := |τ| + 1
  have hT : 0 < T := by positivity
  have hτ_mem : τ ∈ Set.Ioo (-T) T := by
    refine ⟨?_, ?_⟩ <;> linarith [neg_abs_le τ, le_abs_self τ]
  let Γ₀ : Set E := (fun t : ℝ ↦ (odeSol V D huniq t x₀ : E)) '' Set.Icc (-T) T
  have hΓ₀_comp : IsCompact Γ₀ :=
    isCompact_Icc.image (continuous_subtype_val.comp (continuous_odeSol_fst V D huniq x₀))
  have hΓ₀_ne : Γ₀.Nonempty := ⟨(x₀ : E), ⟨0, ⟨by linarith, by linarith⟩, by simp⟩⟩
  have hΓ₀_D : Γ₀ ⊆ D := by
    rintro _ ⟨t, _, rfl⟩
    exact (odeSol V D huniq t x₀).2
  obtain ⟨r, hr, hK_comp, hKD⟩ :=
    exists_isCompact_cthickening_subset hΓ₀_comp hΓ₀_ne (hD.mem_nhdsSet.mpr hΓ₀_D)
  let K : Set E := Metric.cthickening r Γ₀
  obtain ⟨M₀, hM₀⟩ := hK_comp.bddAbove_image (hV.mono hKD).norm
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hVK_bound : ∀ y ∈ K, ‖V y‖ ≤ M :=
    fun y hy ↦ (hM₀ (mem_image_of_mem _ hy)).trans (le_max_left _ _)
  have hev_K := eventually_odeSol_mem_cthickening_on_Icc hV huniq hx hT hr hK_comp hKD
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_K
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ht.eventually (Ioo_mem_nhds hτ_mem.1 hτ_mem.2))
  let N : ℕ := max N₀ N₁
  refine Filter.tendsto_of_subseq_tendsto fun ψ hψ ↦ ?_
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hψ.eventually (eventually_ge_atTop N))
  let z : ℕ → ℝ → E := fun k t ↦
    (odeSol V D huniq (clampIcc (-T) T t) (p (ψ (k + K₀))).2 : E)
  have hzK : ∀ k, ∀ t ∈ Set.Icc (-T) T, z k t ∈ K := by
    intro k _ _
    have hkN : N₀ ≤ ψ (k + K₀) := (le_max_left N₀ N₁).trans (hK₀ (k + K₀) (Nat.le_add_left K₀ k))
    exact hN₀ (ψ (k + K₀)) hkN _ (clampIcc_mem_Icc (by linarith) _)
  have hz_lip : ∀ k, LipschitzWith ⟨M, hM⟩ (z k) := by
    intro k
    have hkN : N₀ ≤ ψ (k + K₀) := (le_max_left N₀ N₁).trans (hK₀ (k + K₀) (Nat.le_add_left K₀ k))
    refine lipschitzWith_comp_clampIcc (by linarith) hM
      (fun t _ ↦ hasDerivAt_odeSol V D huniq t (p (ψ (k + K₀))).2)
      (fun t ht ↦ hVK_bound _ (hN₀ (ψ (k + K₀)) hkN t ht))
  obtain ⟨α, hα, g, hunif⟩ :=
    subseq_tendstoUniformlyOn_Icc_of_lipschitzWith hK_comp hT.le z hz_lip hzK
  have hTT : -T ≤ T := by linarith
  let gExt : ℝ → E := fun t ↦ g ⟨clampIcc (-T) T t, clampIcc_mem_Icc hTT t⟩
  have hgExt_cont : Continuous gExt :=
    g.continuous.comp ((lipschitzWith_clampIcc (-T) T).continuous.subtype_mk _)
  have hgExt_K : ∀ t : ℝ, gExt t ∈ K := fun t ↦ by
    have ht_mem : clampIcc (-T) T t ∈ Set.Icc (-T) T := clampIcc_mem_Icc hTT t
    have hlim : Tendsto (fun n ↦ z (α n) (clampIcc (-T) T t)) atTop (𝓝 (gExt t)) := by
      simpa [gExt, clampIcc_of_mem_Icc ht_mem] using
        hunif.tendsto_at (x := clampIcc (-T) T t) ht_mem
    exact hK_comp.isClosed.mem_of_tendsto hlim
      (Eventually.of_forall fun n ↦ hzK (α n) _ ht_mem)
  have hgExt_D : ∀ t : ℝ, gExt t ∈ D := fun t ↦ hKD (hgExt_K t)
  have hψ_shift : Tendsto (fun n ↦ ψ (α n + K₀)) atTop atTop :=
    (hψ.comp (tendsto_add_atTop_nat K₀)).comp hα.tendsto_atTop
  have hx_sub : Tendsto (fun n ↦ ((p (ψ (α n + K₀))).2 : E)) atTop (𝓝 (x₀ : E)) :=
    (continuous_subtype_val.tendsto x₀).comp (hx.comp hψ_shift)
  have hint_Icc : ∀ t ∈ Set.Icc (-T) T, gExt t = (x₀ : E) + ∫ u in (0 : ℝ)..t, V (gExt u) := by
    intro t ht
    have h_lhs : Tendsto (fun n ↦ z (α n) t) atTop (𝓝 (gExt t)) := hunif.tendsto_at ht
    have h_rhs : Tendsto (fun n ↦ ((p (ψ (α n + K₀))).2 : E) +
        ∫ u in (0 : ℝ)..t, V (z (α n) u)) atTop
        (𝓝 ((x₀ : E) + ∫ u in (0 : ℝ)..t, V (gExt u))) := by
      refine hx_sub.add ?_
      exact tendsto_integral_of_tendstoUniformly_on_Icc hK_comp (hV.mono hKD) hT.le
        (fun n u _ ↦ (hz_lip (α n)).continuous.continuousWithinAt)
        hgExt_cont.continuousOn (fun n ↦ hzK (α n)) (fun u _ ↦ hgExt_K u) hunif ht
    have h_eq : ∀ n, z (α n) t =
        ((p (ψ (α n + K₀))).2 : E) + ∫ u in (0 : ℝ)..t, V (z (α n) u) := by
      intro n
      have hz_eq : EqOn (z (α n)) (fun u ↦ (odeSol V D huniq u (p (ψ (α n + K₀))).2 : E))
          (Set.Icc (-T) T) := fun u hu ↦ by simp [z, clampIcc_of_mem_Icc hu]
      have huIcc : Set.uIcc 0 t ⊆ Set.Icc (-T) T := by
        rcases le_total 0 t with h0t | ht0
        · rw [Set.uIcc_of_le h0t]
          exact Set.Icc_subset_Icc (by linarith) ht.2
        · rw [Set.uIcc_of_ge ht0]
          exact Set.Icc_subset_Icc ht.1 (by linarith)
      have hint_y := integral_eq_sub_of_hasDerivAt_zero hV (by linarith) (by linarith)
        (fun u _ ↦ hasDerivAt_odeSol V D huniq u (p (ψ (α n + K₀))).2)
        (fun u _ ↦ (odeSol V D huniq u (p (ψ (α n + K₀))).2).2) t ht
      rw [hz_eq ht]
      have hint_congr : ∫ u in (0 : ℝ)..t, V (z (α n) u) =
          ∫ u in (0 : ℝ)..t, V (odeSol V D huniq u (p (ψ (α n + K₀))).2 : E) := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [hz_eq (huIcc hu)]
      rw [hint_congr]
      simpa using hint_y
    exact tendsto_nhds_unique h_lhs (h_rhs.congr fun n ↦ (h_eq n).symm)
  have hgExt_0 : gExt 0 = (x₀ : E) := by
    simpa using hint_Icc 0 ⟨by linarith, by linarith⟩
  obtain ⟨hderiv_oo, hderiv_negT, hderiv_posT⟩ :=
    hasDerivAt_of_integral_eq_on_Icc hV (by linarith : -T ≤ T) hgExt_cont hgExt_D hint_Icc
  have hderiv_negT_Ici : HasDerivWithinAt gExt (V (gExt (-T))) (Set.Ici (-T)) (-T) :=
    hderiv_negT.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by linarith))
  have hderiv_posT_Iic : HasDerivWithinAt gExt (V (gExt T)) (Set.Iic T) T :=
    hderiv_posT.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by linarith))
  let x_neg : D := ⟨gExt (-T), hgExt_D (-T)⟩
  let x_pos : D := ⟨gExt T, hgExt_D T⟩
  let w : ℝ → E := fun t ↦
    if t ≤ -T then (odeSol V D huniq (t - (-T)) x_neg : E)
    else if t ≤ T then gExt t
    else (odeSol V D huniq (t - T) x_pos : E)
  have hw_le : ∀ t ≤ -T, w t = (odeSol V D huniq (t - (-T)) x_neg : E) := fun t ht ↦ by simp [w, ht]
  have hw_Icc : ∀ t ∈ Set.Icc (-T) T, w t = gExt t := by
    intro t ht
    by_cases ht1 : t ≤ -T
    · have hteq : t = -T := le_antisymm ht1 ht.1
      subst hteq
      simp [w, x_neg]
    · simp [w, ht1, ht.2]
  have hw_ge : ∀ t ≥ T, w t = (odeSol V D huniq (t - T) x_pos : E) := by
    intro t ht
    have ht1 : ¬ t ≤ -T := not_le.mpr (by linarith)
    by_cases ht2 : t ≤ T
    · have hteq : t = T := le_antisymm ht2 ht
      subst hteq
      simp [w, ht1, x_pos]
    · simp [w, ht1, ht2]
  have hw0 : w 0 = x₀.1 := by
    rw [hw_Icc 0 ⟨by linarith, by linarith⟩, hgExt_0]
  have hw_eq : ∀ t : ℝ, w t = (odeSol V D huniq t x₀ : E) := by
    refine eq_odeSol_of_hasDerivAt huniq hw0 fun t ↦ ⟨?_, ?_⟩
    · rcases lt_trichotomy t (-T) with ht1 | ht1_eq | ht1
      · have hev : w =ᶠ[𝓝 t] fun s ↦ (odeSol V D huniq (s - (-T)) x_neg : E) :=
          Filter.eventuallyEq_of_mem (Iio_mem_nhds ht1) fun s hs ↦ hw_le s (le_of_lt hs)
        rw [hw_le t ht1.le]
        exact (hasDerivAt_odeSol_sub_const huniq x_neg (-T) t).congr_of_eventuallyEq hev
      · rw [ht1_eq]
        have hleft : HasDerivWithinAt w (V (w (-T))) (Set.Iic (-T)) (-T) := by
          rw [hw_le (-T) le_rfl]
          have hder :=
            (hasDerivAt_odeSol_sub_const huniq x_neg (-T) (-T)).hasDerivWithinAt (s := Set.Iic (-T))
          exact hder.congr_of_eventuallyEq
            (eventuallyEq_of_mem self_mem_nhdsWithin hw_le) (hw_le (-T) le_rfl)
        have hright : HasDerivWithinAt w (V (w (-T))) (Set.Ici (-T)) (-T) := by
          rw [hw_Icc (-T) (left_mem_Icc.mpr (by linarith))]
          refine hderiv_negT_Ici.congr_of_eventuallyEq ?_
            (hw_Icc (-T) (left_mem_Icc.mpr (by linarith)))
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : -T < T))] with s hs1 hs2
          exact hw_Icc s ⟨hs1, hs2.le⟩
        have hunion := hleft.union hright
        rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      · rcases lt_trichotomy t T with ht2 | ht2_eq | ht2
        · have hev : w =ᶠ[𝓝 t] gExt :=
            Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht1 ht2) fun s hs ↦
              hw_Icc s (Ioo_subset_Icc_self hs)
          rw [hw_Icc t ⟨ht1.le, ht2.le⟩]
          exact (hderiv_oo t ⟨ht1, ht2⟩).congr_of_eventuallyEq hev
        · rw [ht2_eq]
          have hleft : HasDerivWithinAt w (V (w T)) (Set.Iic T) T := by
            rw [hw_Icc T (right_mem_Icc.mpr (by linarith))]
            refine hderiv_posT_Iic.congr_of_eventuallyEq ?_
              (hw_Icc T (right_mem_Icc.mpr (by linarith)))
            filter_upwards [self_mem_nhdsWithin,
              nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_self hT))] with s hs1 hs2
            exact hw_Icc s ⟨hs2.le, hs1⟩
          have hright : HasDerivWithinAt w (V (w T)) (Set.Ici T) T := by
            rw [hw_ge T le_rfl]
            have hder :=
              (hasDerivAt_odeSol_sub_const huniq x_pos T T).hasDerivWithinAt (s := Set.Ici T)
            exact hder.congr_of_eventuallyEq
              (eventuallyEq_of_mem self_mem_nhdsWithin hw_ge) (hw_ge T le_rfl)
          have hunion := hleft.union hright
          rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
        · have hev : w =ᶠ[𝓝 t] fun s ↦ (odeSol V D huniq (s - T) x_pos : E) :=
            Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht2) fun s hs ↦ hw_ge s (le_of_lt hs)
          rw [hw_ge t ht2.le]
          exact (hasDerivAt_odeSol_sub_const huniq x_pos T t).congr_of_eventuallyEq hev
    · dsimp only [w]
      split_ifs
      · exact (odeSol V D huniq (t - (-T)) x_neg).2
      · exact hgExt_D t
      · exact (odeSol V D huniq (t - T) x_pos).2
  refine ⟨fun n ↦ α n + K₀, ?_⟩
  rw [tendsto_subtype_rng]
  have ht_sub : Tendsto (fun n ↦ (p (ψ (α n + K₀))).1) atTop (𝓝 τ) :=
    ht.comp hψ_shift
  have h_lim : Tendsto (fun n ↦ z (α n) (p (ψ (α n + K₀))).1) atTop (𝓝 (gExt τ)) :=
    hunif.tendsto_comp
      (f := fun t ↦ g ⟨clampIcc (-T) T t, clampIcc_mem_Icc hTT t⟩)
      (hgExt_cont.continuousWithinAt)
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_sub
        (Eventually.of_forall fun n ↦ by
          have hkN : N₁ ≤ ψ (α n + K₀) :=
            (le_max_right N₀ N₁).trans (hK₀ _ (Nat.le_add_left K₀ _))
          exact Ioo_subset_Icc_self (hN₁ _ hkN)))
  have h_eq_fn : (fun n ↦ (odeSol V D huniq (p (ψ (α n + K₀))).1 (p (ψ (α n + K₀))).2 : E)) =
      fun n ↦ z (α n) (p (ψ (α n + K₀))).1 := by
    ext n
    have hkN : N₁ ≤ ψ (α n + K₀) := (le_max_right N₀ N₁).trans (hK₀ _ (Nat.le_add_left K₀ _))
    have hmem : (p (ψ (α n + K₀))).1 ∈ Set.Icc (-T) T := Ioo_subset_Icc_self (hN₁ _ hkN)
    simp [z, clampIcc_of_mem_Icc hmem]
  have hgExt_τ : gExt τ = (odeSol V D huniq τ x₀ : E) := by
    rw [← hw_Icc τ (Ioo_subset_Icc_self hτ_mem), hw_eq τ]
  dsimp only [Function.comp_def]
  rw [h_eq_fn, ← hgExt_τ]
  exact h_lim

/-- **Theorem 24 (`\thlabel{T24}`):** If $D \subseteq E$ is open in a finite-dimensional normed
space $E$, $V : E \to E$ is continuous on $D$, and $\dot{x} = V(x)$ admits a unique global
solution in $D$ through every initial condition $x_0 \in D$, then the solution map
$(t, x_0) \mapsto \varphi(t, x_0)$ is jointly continuous on $\mathbb{R} \times D$. -/
theorem continuous_odeSol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {V : E → E} {D : Set E} (hD : IsOpen D)
    (hV : ContinuousOn V D) (huniq : HasUniqueGlobalODESol V D) :
    Continuous (fun p : ℝ × D ↦ odeSol V D huniq p.1 p.2) :=
  (seqContinuous_odeSol hD hV huniq).continuous

/-- Specialization of Theorem 24 (`\thlabel{T24}`) to Euclidean space $\mathbb{R}^n$. -/
theorem continuous_odeSol_euclideanSpace {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    (hV : ContinuousOn V D) (huniq : HasUniqueGlobalODESol V D) :
    Continuous (fun p : ℝ × D ↦ odeSol V D huniq p.1 p.2) :=
  continuous_odeSol hD hV huniq

end JointContinuity

/-! ### Induced flow on an open domain -/

section InducedFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The continuous dynamical system `Flow ℝ D` induced on an open domain $D \subseteq E$ by a
continuous vector field $V$ having unique global solutions in $D$. -/
@[expose] noncomputable def odeFlow (V : E → E) (D : Set E) (hD : IsOpen D)
    (hV : ContinuousOn V D) (huniq : HasUniqueGlobalODESol V D) : Flow ℝ D where
  toFun t x₀ := odeSol V D huniq t x₀
  cont' := continuous_odeSol hD hV huniq
  map_add' s t x₀ := odeSol_add V D huniq s t x₀
  map_zero' x₀ := odeSol_zero V D huniq x₀

/-- Evaluation of the induced ODE flow `odeFlow`. -/
@[simp]
theorem odeFlow_apply (V : E → E) (D : Set E) (hD : IsOpen D)
    (hV : ContinuousOn V D) (huniq : HasUniqueGlobalODESol V D) (t : ℝ) (x₀ : D) :
    odeFlow V D hD hV huniq t x₀ = odeSol V D huniq t x₀ :=
  rfl

end InducedFlow

/-! ### Main ODE asymptotic stability theorem (lines 574–597) -/

section ODEAsymptoticStability

private lemma fderiv_apply_nonpos_on_nhds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : E → E} {D : Set E} (hD : IsOpen D) (hV : ContinuousOn V D)
    {M : Set E} {N : Set E}
    {L : E → ℝ} {L' : E → E →L[ℝ] ℝ}
    (hL_fderiv : ∀ x ∈ N, HasFDerivAt L (L' x) x)
    (hL'_cont : ContinuousOn L' N)
    (hL_zero : ∀ x ∈ M, L x = 0)
    (hL_neg : ∀ x ∈ N \ M, L' x (V x) < 0) :
    ∀ x ∈ interior N ∩ D, L' x (V x) ≤ 0 := by
  let N₁ : Set E := interior N ∩ D
  have hN₁_open : IsOpen N₁ := isOpen_interior.inter hD
  have hN₁_sub_N : N₁ ⊆ N := inter_subset_left.trans interior_subset
  let ψ : E → ℝ := fun x ↦ L' x (V x)
  have hψ_cont : ContinuousOn ψ N₁ :=
    (hL'_cont.mono hN₁_sub_N).clm_apply (hV.mono inter_subset_right)
  intro x hx
  by_cases hxM : x ∈ M
  · by_cases hxInt : x ∈ interior M
    · have hM_nhds : M ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hxInt
      have hL_ev : L =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventuallyEq_of_mem hM_nhds fun y hy ↦ hL_zero y hy
      have hder0 : HasFDerivAt L (0 : E →L[ℝ] ℝ) x :=
        (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hL_ev
      have hL'_eq : L' x = 0 := (hL_fderiv x (hN₁_sub_N hx)).unique hder0
      simp [hL'_eq]
    · have hx_cl : x ∈ closure (N₁ \ M) := by
        rw [mem_closure_iff_nhds]
        intro U hU
        by_contra hdisj
        rw [Set.not_nonempty_iff_eq_empty] at hdisj
        have hsub : U ∩ N₁ ⊆ M := by
          intro y hy
          by_contra hyM
          have : y ∈ U ∩ (N₁ \ M) := ⟨hy.1, hy.2, hyM⟩
          rw [hdisj] at this
          exact this
        have hM_nhds : M ∈ 𝓝 x :=
          Filter.mem_of_superset (Filter.inter_mem hU (hN₁_open.mem_nhds hx)) hsub
        exact hxInt (mem_interior_iff_mem_nhds.mpr hM_nhds)
      have hne_nhds : NeBot (𝓝[N₁ \ M] x) := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
      have htend : Tendsto ψ (𝓝[N₁ \ M] x) (𝓝 (ψ x)) :=
        (hψ_cont x hx).mono_left (nhdsWithin_mono x sdiff_subset)
      have hev_neg : ∀ᶠ y in 𝓝[N₁ \ M] x, ψ y ≤ 0 := by
        refine eventually_nhdsWithin_of_forall fun y hy ↦ ?_
        exact (hL_neg y ⟨hN₁_sub_N hy.1, hy.2⟩).le
      exact le_of_tendsto htend hev_neg
  · exact (hL_neg x ⟨hN₁_sub_N hx, hxM⟩).le

/-- **Main ODE Asymptotic Stability Theorem (lines 574–597):** Let $D \subseteq E$ be an open
domain in a finite-dimensional normed space $E$, let $V : E \to E$ be continuous on $D$ with
unique global solutions in $D$, and let $M \subseteq D$ be a nonempty compact set. Suppose there
exists a continuously differentiable function $L : E \to \mathbb{R}$ on a neighborhood $N$ of $M$
such that:
1. $L(x) = 0$ for all $x \in M$, and $L(x) > 0$ for all $x \in N \setminus M$;
2. $DL(x)(V(x)) < 0$ for all $x \in N \setminus M$.

Then $M$ (viewed inside $D$) is asymptotically stable for the induced ODE flow `odeFlow`. -/
theorem isAsymptoticallyStable_odeFlow_of_fderiv_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {V : E → E} {D : Set E} (hD : IsOpen D)
    (hV : ContinuousOn V D) (huniq : HasUniqueGlobalODESol V D)
    {M : Set E} (hM : IsCompact M) (hne : M.Nonempty) (hMD : M ⊆ D)
    {N : Set E} (hN : N ∈ 𝓝ˢ M) {L : E → ℝ} {L' : E → E →L[ℝ] ℝ}
    (hL_fderiv : ∀ x ∈ N, HasFDerivAt L (L' x) x)
    (hL'_cont : ContinuousOn L' N)
    (hL_zero : ∀ x ∈ M, L x = 0)
    (hL_pos : ∀ x ∈ N \ M, 0 < L x)
    (hL_neg : ∀ x ∈ N \ M, L' x (V x) < 0) :
    IsAsymptoticallyStable (odeFlow V D hD hV huniq) {x : D | (x : E) ∈ M} := by
  have : LocallyCompactSpace D := hD.locallyCompactSpace
  let M_D : Set D := {x : D | (x : E) ∈ M}
  have hM_D_comp : IsCompact M_D := by
    have hpre : M_D = Subtype.val ⁻¹' M := rfl
    rw [hpre]
    exact Topology.IsInducing.subtypeVal.isCompact_preimage' hM
      (by simpa [Subtype.range_coe] using hMD)
  have hM_D_ne : M_D.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨⟨x₀, hMD hx₀⟩, hx₀⟩
  let N₁ : Set E := interior N ∩ D
  have hN₁_open : IsOpen N₁ := isOpen_interior.inter hD
  have hN₁_sub_N : N₁ ⊆ N := inter_subset_left.trans interior_subset
  have hMN₁ : M ⊆ N₁ := fun x hx ↦
    ⟨mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp hN x hx), hMD hx⟩
  let N_D : Set D := {x : D | (x : E) ∈ N₁}
  have hN_D_open : IsOpen N_D := hN₁_open.preimage continuous_subtype_val
  have hMN_D : M_D ⊆ N_D := fun x hx ↦ hMN₁ hx
  have hN_D_nhds : N_D ∈ 𝓝ˢ M_D := hN_D_open.mem_nhdsSet.mpr hMN_D
  let ψ : E → ℝ := fun x ↦ L' x (V x)
  have hψ_cont : ContinuousOn ψ N₁ :=
    (hL'_cont.mono hN₁_sub_N).clm_apply (hV.mono inter_subset_right)
  have hψ_nonpos : ∀ x ∈ N₁, ψ x ≤ 0 :=
    fderiv_apply_nonpos_on_nhds hD hV hL_fderiv hL'_cont hL_zero hL_neg
  have hL_cont : ContinuousOn L N₁ := fun x hx ↦
    (hL_fderiv x (hN₁_sub_N hx)).continuousAt.continuousWithinAt
  refine isAsymptoticallyStable_of_lyapunov hM_D_comp hM_D_ne ⟨N_D, hN_D_nhds, fun x : D ↦ L x.1,
    hL_cont.comp continuous_subtype_val.continuousOn (fun _ hx ↦ hx),
    fun x hx ↦ hL_zero x.1 hx,
    fun x hx ↦ hL_pos x.1 ⟨hN₁_sub_N hx.1, hx.2⟩,
    fun x hx t ht htraj ↦ ?_⟩
  let γ : ℝ → E := fun s ↦ (odeFlow V D hD hV huniq s x : E)
  have hγ_N₁ : ∀ s ∈ Set.Icc (0 : ℝ) t, γ s ∈ N₁ := fun s hs ↦ htraj s hs
  have hγ_cont : Continuous γ :=
    continuous_subtype_val.comp (continuous_odeSol_fst V D huniq x)
  have hLγ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt (fun u ↦ L (γ u)) (ψ (γ s)) s := by
    intro s hs
    exact (hL_fderiv (γ s) (hN₁_sub_N (hγ_N₁ s hs))).comp_hasDerivAt s
      (hasDerivAt_odeSol V D huniq s x)
  have hψγ_cont : ContinuousOn (fun s ↦ ψ (γ s)) (Set.Icc (0 : ℝ) t) :=
    hψ_cont.comp hγ_cont.continuousOn hγ_N₁
  have hftc : ∫ s in (0 : ℝ)..t, ψ (γ s) = L (γ t) - L (γ 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ L (γ u)) ?_ ?_
    · intro s hs
      rw [Set.uIcc_of_le ht.le] at hs
      exact hLγ_deriv s hs
    · exact hψγ_cont.intervalIntegrable_of_Icc ht.le
  let f : ℝ → ℝ := fun s ↦ -ψ (γ s)
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) t) := hψγ_cont.neg
  have hf_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ f s := fun s hs ↦
    neg_nonneg.mpr (hψ_nonpos (γ s) (hγ_N₁ s hs))
  have hf_0_pos : 0 < f 0 := by
    have hγ0 : γ 0 = x.1 := by simp [γ]
    dsimp only [f, ψ]
    rw [hγ0]
    exact neg_pos.mpr (hL_neg x.1 ⟨hN₁_sub_N hx.1, hx.2⟩)
  have hev_pos : ∀ᶠ s in 𝓝[Set.Icc (0 : ℝ) t] (0 : ℝ), 0 < f s :=
    (hf_cont 0 (left_mem_Icc.mpr ht.le)).eventually (Ioi_mem_nhds hf_0_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_pos
  obtain ⟨δ, hδ, hδ_pos⟩ := hev_pos
  let c : ℝ := min t (δ / 2)
  have hc_pos : 0 < c := lt_min ht (half_pos hδ)
  have hct : c ≤ t := min_le_left _ _
  have hc_int_pos : 0 < ∫ s in (0 : ℝ)..c, f s := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hf_cont.mono (Set.Icc_subset_Icc_right hct)).intervalIntegrable_of_Icc hc_pos.le)
      (fun s hs ↦ ?_) hc_pos
    refine hδ_pos ?_ ⟨hs.1.le, hs.2.le.trans hct⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
    exact hs.2.trans ((min_le_right _ _).trans_lt (half_lt_self hδ))
  have hct_int_nonneg : 0 ≤ ∫ s in c..t, f s := by
    refine intervalIntegral.integral_nonneg hct fun s hs ↦ ?_
    exact hf_nonneg s ⟨hc_pos.le.trans hs.1, hs.2⟩
  have h_int_pos : 0 < ∫ s in (0 : ℝ)..t, f s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hf_cont.mono (Set.Icc_subset_Icc_right hct)).intervalIntegrable_of_Icc hc_pos.le)
      ((hf_cont.mono (Set.Icc_subset_Icc_left hc_pos.le)).intervalIntegrable_of_Icc hct)]
    linarith
  have h_neg_int : -(∫ s in (0 : ℝ)..t, ψ (γ s)) = ∫ s in (0 : ℝ)..t, f s := by
    simp [f, intervalIntegral.integral_neg]
  have hγ0 : γ 0 = x.1 := by simp [γ]
  have hlt : L (γ t) < L (γ 0) := by linarith
  rw [hγ0] at hlt
  simpa only [γ, odeFlow_apply] using hlt

/-- Inner-product gradient formulation of the main ODE asymptotic stability theorem
(lines 574–597): if $\langle \nabla L(x), V(x) \rangle < 0$ for all $x \in N \setminus M$, then
$M$ is asymptotically stable. -/
theorem isAsymptoticallyStable_odeFlow_of_gradient_inner_neg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {V : H → H} {D : Set H} (hD : IsOpen D)
    (hV : ContinuousOn V D) (huniq : HasUniqueGlobalODESol V D)
    {M : Set H} (hM : IsCompact M) (hne : M.Nonempty) (hMD : M ⊆ D)
    {N : Set H} (hN : N ∈ 𝓝ˢ M) {L : H → ℝ}
    (hL_grad : ∀ x ∈ N, HasGradientAt L (gradient L x) x)
    (hL'_cont : ContinuousOn (gradient L) N)
    (hL_zero : ∀ x ∈ M, L x = 0)
    (hL_pos : ∀ x ∈ N \ M, 0 < L x)
    (hL_neg : ∀ x ∈ N \ M, ⟪gradient L x, V x⟫_ℝ < 0) :
    IsAsymptoticallyStable (odeFlow V D hD hV huniq) {x : D | (x : H) ∈ M} := by
  refine isAsymptoticallyStable_odeFlow_of_fderiv_neg hD hV huniq hM hne hMD hN
    (L' := fun x ↦ toDual ℝ H (gradient L x))
    (fun x hx ↦ (hL_grad x hx).hasFDerivAt)
    ((toDual ℝ H).continuous.comp_continuousOn hL'_cont)
    hL_zero hL_pos (fun x hx ↦ ?_)
  simpa [toDual_apply_apply] using hL_neg x hx

/-- Euclidean $\mathbb{R}^n$ gradient specialization of the main ODE asymptotic stability theorem
(lines 574–597). -/
theorem isAsymptoticallyStable_odeFlow_euclideanSpace_of_gradient_inner_neg {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    (hV : ContinuousOn V D) (huniq : HasUniqueGlobalODESol V D)
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM : IsCompact M) (hne : M.Nonempty) (hMD : M ⊆ D)
    {N : Set (EuclideanSpace ℝ (Fin n))} (hN : N ∈ 𝓝ˢ M) {L : EuclideanSpace ℝ (Fin n) → ℝ}
    (hL_grad : ∀ x ∈ N, HasGradientAt L (gradient L x) x)
    (hL'_cont : ContinuousOn (gradient L) N)
    (hL_zero : ∀ x ∈ M, L x = 0)
    (hL_pos : ∀ x ∈ N \ M, 0 < L x)
    (hL_neg : ∀ x ∈ N \ M, ⟪gradient L x, V x⟫_ℝ < 0) :
    IsAsymptoticallyStable (odeFlow V D hD hV huniq) {x : D | (x : EuclideanSpace ℝ (Fin n)) ∈ M} :=
  isAsymptoticallyStable_odeFlow_of_gradient_inner_neg hD hV huniq hM hne hMD hN
    hL_grad hL'_cont hL_zero hL_pos hL_neg

/-- Concrete non-vacuity realization on $E = \mathbb{R}$, $D = \mathbb{R}$, $V(x) = -x$,
$M = \{0\}$, and $L(x) = x^2$: all hypotheses of the main ODE asymptotic stability theorem hold
jointly and yield asymptotic stability of $\{0\}$. -/
theorem exists_odeFlow_asymptoticallyStable_origin_witness :
    ∃ (V : ℝ → ℝ) (D : Set ℝ) (hD : IsOpen D) (hV : ContinuousOn V D)
      (huniq : HasUniqueGlobalODESol V D),
      IsAsymptoticallyStable (odeFlow V D hD hV huniq) {x : D | (x : ℝ) ∈ ({0} : Set ℝ)} := by
  let V : ℝ → ℝ := fun x ↦ -x
  let D : Set ℝ := Set.univ
  have hD : IsOpen D := isOpen_univ
  have hV : ContinuousOn V D := continuous_neg.continuousOn
  have huniq : HasUniqueGlobalODESol V D := by
    intro x₀ _
    refine ⟨fun t ↦ Real.exp (-t) * x₀, ⟨by simp, fun t ↦ ⟨?_, trivial⟩⟩, ?_⟩
    · have hd := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).mul_const x₀
      simpa [V, mul_comm, mul_left_comm, mul_assoc] using hd
    · rintro y ⟨hy0, hy⟩
      let h : ℝ → ℝ := fun t ↦ Real.exp t * y t
      have hh_deriv : ∀ t : ℝ, HasDerivAt h 0 t := by
        intro t
        have hd := (Real.hasDerivAt_exp t).mul (hy t).1
        convert hd using 1
        dsimp only [V]
        ring
      have hh_const : ∀ t : ℝ, h t = h 0 := fun t ↦
        is_const_of_deriv_eq_zero (fun s ↦ (hh_deriv s).differentiableAt)
          (fun s ↦ (hh_deriv s).deriv) t 0
      ext t
      have ht := hh_const t
      dsimp only [h] at ht
      rw [Real.exp_zero, one_mul, hy0] at ht
      calc y t = Real.exp (-t) * (Real.exp t * y t) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ = Real.exp (-t) * x₀ := by rw [ht]
  refine ⟨V, D, hD, hV, huniq, ?_⟩
  let L : ℝ → ℝ := fun x ↦ x ^ 2
  let L' : ℝ → ℝ →L[ℝ] ℝ := fun x ↦ (2 * x) • ContinuousLinearMap.id ℝ ℝ
  refine isAsymptoticallyStable_odeFlow_of_fderiv_neg hD hV huniq
    isCompact_singleton (Set.singleton_nonempty 0) (Set.subset_univ _) Filter.univ_mem
    (L := L) (L' := L') (fun x _ ↦ ?_) ?_ (by simp [L]) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hd : HasDerivAt L (2 * x) x := by
      have hid : (fun y : ℝ ↦ y * y) = (id * id) := rfl
      have hmul := (hasDerivAt_id x).mul (hasDerivAt_id x)
      rw [← hid, _root_.id_def, show (1 : ℝ) * x + x * 1 = 2 * x by ring] at hmul
      simpa [L, sq] using hmul
    have hclm : ContinuousLinearMap.toSpanSingleton ℝ (2 * x) = L' x := by
      ext
      simp [L', mul_comm]
    simpa [hclm] using hd.hasFDerivAt
  · exact ((continuous_const.mul continuous_id).smul continuous_const).continuousOn
  · exact sq_pos_of_ne_zero hx.2
  · have hx0 : x ≠ 0 := hx.2
    have hsq : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
    have heval : L' x (V x) = -(2 * x ^ 2) := by
      simp only [L', V, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      ring
    linarith

end ODEAsymptoticStability

end Papers.arxiv_2412_07100
