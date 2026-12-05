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

public import Papers.arxiv_2412_07100.ODEStability
public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.ControlBarrier

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Forward-Only ODE Asymptotic Stability and Backward-Blowup Separation

Formalization of the forward-solution formulation of the main ODE asymptotic stability theorem
(lines 574–597 of Reza Hadadi, *Lyapunov stability of compact sets in locally compact metric
spaces*, `arXiv:2412.07100`):

1. `HasUniqueForwardODESol`: existence and uniqueness of forward trajectories
   `ODE.IsGlobalForwardODESol V D x₀` on $[0, \infty)$ inside $D$ for every $x_0 \in D$, without
   requiring backward-in-time existence on $(-\infty, 0)$.
2. `forwardOdeSol`, `forwardOdeSol_add`: the forward solution map $\varphi : [0, \infty) \times D
   \to D$ and its semigroup property $\varphi(s + t, x_0) = \varphi(s, \varphi(t, x_0))$.
3. `isSetAsympStableOn_of_fderiv_neg`, `isSetAsympStableOn_of_gradient_inner_neg`,
   `isSetAsympStableOn_euclideanSpace_of_gradient_inner_neg`: asymptotic stability of a nonempty
   compact set $M \subset D$ in the canonical forward-ODE sense (`ODE.IsSetAsympStableOn V D M`),
   proved directly from forward existence/uniqueness and the differentiable Lyapunov function $L$.
4. `exists_forwardUnique_backwardBlowup_origin_witness`: concrete realization on $D = \mathbb{R}$,
   $V(x) = -x^3$, $M = \{0\}$, and $L(x) = x^2$, showing that `HasUniqueForwardODESol V D` and
   `ODE.IsSetAsympStableOn V D {0}` hold while `HasUniqueGlobalODESol V D` fails (backward
   trajectories from $x_0 \ne 0$ blow up in finite negative time $t = -1 / (2 x_0^2)$).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_07100.HasUniqueForwardODESol`,
  `Papers.arxiv_2412_07100.hasUniqueForwardODESol_def`,
  `Papers.arxiv_2412_07100.hasUniqueForwardODESol_iff`:
  forward existence and uniqueness of trajectories of $\dot{x} = V(x)$ on $[0, \infty)$ inside $D$.
* `Papers.arxiv_2412_07100.forwardOdeSol`,
  `Papers.arxiv_2412_07100.forwardOdeSol_zero`,
  `Papers.arxiv_2412_07100.eq_forwardOdeSol_of_isGlobalForwardODESol`,
  `Papers.arxiv_2412_07100.forwardOdeSol_add`:
  forward ODE solution family and semigroup law on $[0, \infty) \times D$.
* `Papers.arxiv_2412_07100.isSetAsympStableOn_of_fderiv_neg`,
  `Papers.arxiv_2412_07100.isSetAsympStableOn_of_gradient_inner_neg`,
  `Papers.arxiv_2412_07100.isSetAsympStableOn_euclideanSpace_of_gradient_inner_neg`:
  forward-only main ODE asymptotic stability theorem (lines 574–597) in `ODE.IsSetAsympStableOn`.
* `Papers.arxiv_2412_07100.exists_forwardUnique_backwardBlowup_origin_witness`:
  separation witness $V(x) = -x^3$ with unique forward solutions, asymptotic stability of $\{0\}$,
  and finite-time backward blowup.

## Source correspondence

* Forward-solution hypothesis and main ODE asymptotic stability theorem (lines 574–597):
  `HasUniqueForwardODESol`, `forwardOdeSol`, `forwardOdeSol_add`,
  `isSetAsympStableOn_of_fderiv_neg`, `isSetAsympStableOn_of_gradient_inner_neg`,
  `isSetAsympStableOn_euclideanSpace_of_gradient_inner_neg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_07100

open Filter Function InnerProductSpace MeasureTheory Metric Set Topology _root_.Flow
open scoped NNReal

/-! ### Forward-only ODE solutions -/

section ForwardODESol

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Forward existence and uniqueness of solutions to $\dot{x} = V(x)$ on $[0, \infty)$ inside
$D$: for every initial state $x_0 \in D$, there exists a unique curve $x : \mathbb{R} \to E$
satisfying `ODE.IsGlobalForwardODESol V D x₀ x` (with canonical zero extension on $(-\infty, 0)$
so uniqueness holds on the full function space `ℝ → E`). -/
def HasUniqueForwardODESol (V : E → E) (D : Set E) : Prop :=
  ∀ x₀ ∈ D, ∃! x : ℝ → E, ODE.IsGlobalForwardODESol V D x₀ x ∧ ∀ t < (0 : ℝ), x t = 0

/-- Definitional unfolding of `HasUniqueForwardODESol`. -/
theorem hasUniqueForwardODESol_def (V : E → E) (D : Set E) :
    HasUniqueForwardODESol V D ↔
      ∀ x₀ ∈ D, ∃! x : ℝ → E, ODE.IsGlobalForwardODESol V D x₀ x ∧ ∀ t < (0 : ℝ), x t = 0 :=
  Iff.rfl

/-- Characterization of `HasUniqueForwardODESol`. -/
@[simp, grind =]
theorem hasUniqueForwardODESol_iff {V : E → E} {D : Set E} :
    HasUniqueForwardODESol V D ↔
      ∀ x₀ ∈ D, ∃! x : ℝ → E, ODE.IsGlobalForwardODESol V D x₀ x ∧ ∀ t < (0 : ℝ), x t = 0 :=
  Iff.rfl

/-- Every globally uniquely solvable ODE (`HasUniqueGlobalODESol`) induces `HasUniqueForwardODESol`
by restricting trajectories to $[0, \infty)$ (extending by `0` on $(-\infty, 0)$). -/
theorem HasUniqueGlobalODESol.hasUniqueForwardODESol {V : E → E} {D : Set E}
    (huniq : HasUniqueGlobalODESol V D) : HasUniqueForwardODESol V D := by
  rw [hasUniqueForwardODESol_iff]
  intro x₀ hx₀
  let x₀D : D := ⟨x₀, hx₀⟩
  let x : ℝ → E := fun t ↦ if 0 ≤ t then (odeSol V D huniq t x₀D : E) else 0
  have hx_nonneg : ∀ t ≥ (0 : ℝ), x t = (odeSol V D huniq t x₀D : E) := by
    intro t ht
    dsimp only [x]
    split_ifs with h
    · rfl
    · exact absurd ht h
  have hx_neg : ∀ t < (0 : ℝ), x t = 0 := by
    intro t ht
    dsimp only [x]
    split_ifs with h
    · linarith
    · rfl
  have hx_sol : ODE.IsGlobalForwardODESol V D x₀ x := by
    refine ⟨?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hx_nonneg 0 le_rfl, odeSol_zero]
    · rw [hx_nonneg t ht]
      exact (odeSol V D huniq t x₀D).2
    · rw [hx_nonneg t ht]
      refine (hasDerivAt_odeSol V D huniq t x₀D).hasDerivWithinAt.congr_of_eventuallyEq ?_
        (hx_nonneg t ht)
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hx_nonneg s hs
  refine ⟨x, ⟨hx_sol, hx_neg⟩, ?_⟩
  rintro y ⟨hy_sol, hy_neg⟩
  ext t
  rcases lt_or_ge t 0 with ht | ht
  · rw [hy_neg t ht, hx_neg t ht]
  · rw [hx_nonneg t ht]
    let w : ℝ → E := fun s ↦ if 0 ≤ s then y s else (odeSol V D huniq s x₀D : E)
    have hw_nonneg : ∀ s ≥ (0 : ℝ), w s = y s := by
      intro s hs
      dsimp only [w]
      split_ifs with h
      · rfl
      · exact absurd hs h
    have hw_neg : ∀ s < (0 : ℝ), w s = (odeSol V D huniq s x₀D : E) := by
      intro s hs
      dsimp only [w]
      split_ifs with h
      · linarith
      · rfl
    have hw0 : w 0 = x₀ := by rw [hw_nonneg 0 le_rfl, hy_sol.apply_zero]
    have hw_eq : w t = (odeSol V D huniq t x₀D : E) := by
      refine eq_odeSol_of_hasDerivAt huniq hw0 (fun s ↦ ⟨?_, ?_⟩) t
      · rcases lt_trichotomy s 0 with hs | rfl | hs
        · have hev : w =ᶠ[𝓝 s] fun u ↦ (odeSol V D huniq u x₀D : E) :=
            Filter.eventuallyEq_of_mem (Iio_mem_nhds hs) fun u hu ↦ hw_neg u hu
          rw [hw_neg s hs]
          exact (hasDerivAt_odeSol V D huniq s x₀D).congr_of_eventuallyEq hev
        · have hleft : HasDerivWithinAt w (V (w 0)) (Set.Iic 0) 0 := by
            have hw_le : ∀ u ≤ (0 : ℝ), w u = (odeSol V D huniq u x₀D : E) := by
              intro u hu
              rcases eq_or_lt_of_le hu with rfl | hu0
              · rw [hw_nonneg 0 le_rfl, hy_sol.apply_zero, odeSol_zero]
              · exact hw_neg u hu0
            rw [hw_le 0 le_rfl]
            exact (hasDerivAt_odeSol V D huniq 0 x₀D).hasDerivWithinAt.congr_of_eventuallyEq
              (eventuallyEq_of_mem self_mem_nhdsWithin hw_le) (hw_le 0 le_rfl)
          have hright : HasDerivWithinAt w (V (w 0)) (Set.Ici 0) 0 := by
            rw [hw_nonneg 0 le_rfl]
            exact (hy_sol.hasDerivWithinAt le_rfl).congr_of_eventuallyEq
              (eventuallyEq_of_mem self_mem_nhdsWithin hw_nonneg) (hw_nonneg 0 le_rfl)
          have hunion := hleft.union hright
          rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
        · have hev : w =ᶠ[𝓝 s] y :=
            Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) fun u hu ↦ hw_nonneg u hu.le
          rw [hw_nonneg s hs.le]
          exact (hy_sol.hasDerivAt hs).congr_of_eventuallyEq hev
      · dsimp only [w]
        split_ifs with hs
        · exact hy_sol.mem_domain hs
        · exact (odeSol V D huniq s x₀D).2
    simpa [w, ht] using hw_eq

/-- Forward solution map $\varphi(t, x_0) \in D$ for $t \in [0, \infty)$ and $x_0 \in D$. -/
noncomputable def forwardOdeSol (V : E → E) (D : Set E) (huniq : HasUniqueForwardODESol V D)
    (t : AddSubmonoid.nonneg ℝ) (x₀ : D) : D :=
  ⟨Classical.choose (hasUniqueForwardODESol_iff.mp huniq x₀.1 x₀.2) t.1,
    (Classical.choose_spec (hasUniqueForwardODESol_iff.mp huniq x₀.1 x₀.2)).1.1.mem_domain t.2⟩

/-- Identity property $\varphi(0, x_0) = x_0$ of `forwardOdeSol`. -/
@[simp]
theorem forwardOdeSol_zero (V : E → E) (D : Set E) (huniq : HasUniqueForwardODESol V D) (x₀ : D) :
    forwardOdeSol V D huniq 0 x₀ = x₀ :=
  Subtype.ext
    (Classical.choose_spec (hasUniqueForwardODESol_iff.mp huniq x₀.1 x₀.2)).1.1.apply_zero

/-- Forward derivative of $t \mapsto \varphi(t, x_0)$ on $[0, \infty)$. -/
theorem hasDerivWithinAt_forwardOdeSol (V : E → E) (D : Set E) (huniq : HasUniqueForwardODESol V D)
    (t : AddSubmonoid.nonneg ℝ) (x₀ : D) :
    HasDerivWithinAt
      (fun s : ℝ ↦ (Classical.choose (hasUniqueForwardODESol_iff.mp huniq x₀.1 x₀.2) s : E))
      (V (forwardOdeSol V D huniq t x₀)) (Set.Ici 0) t.1 :=
  (Classical.choose_spec (hasUniqueForwardODESol_iff.mp huniq x₀.1 x₀.2)).1.1.hasDerivWithinAt t.2

/-- Interior derivative of $t \mapsto \varphi(t, x_0)$ for $t > 0$. -/
theorem hasDerivAt_forwardOdeSol_of_pos (V : E → E) (D : Set E)
    (huniq : HasUniqueForwardODESol V D) {t : ℝ} (ht : 0 < t) (x₀ : D) :
    HasDerivAt
      (fun s : ℝ ↦ (Classical.choose (hasUniqueForwardODESol_iff.mp huniq x₀.1 x₀.2) s : E))
      (V (Classical.choose (hasUniqueForwardODESol_iff.mp huniq x₀.1 x₀.2) t)) t :=
  (Classical.choose_spec (hasUniqueForwardODESol_iff.mp huniq x₀.1 x₀.2)).1.1.hasDerivAt ht

/-- Uniqueness characterization: any `ODE.IsGlobalForwardODESol V D x₀.1 x` coincides on
$[0, \infty)$ with `forwardOdeSol V D huniq`. -/
theorem eq_forwardOdeSol_of_isGlobalForwardODESol {V : E → E} {D : Set E}
    (huniq : HasUniqueForwardODESol V D) {x₀ : D} {x : ℝ → E}
    (hx : ODE.IsGlobalForwardODESol V D x₀.1 x) (t : AddSubmonoid.nonneg ℝ) :
    x t.1 = (forwardOdeSol V D huniq t x₀ : E) := by
  let x' : ℝ → E := fun s ↦ if 0 ≤ s then x s else 0
  have hx' : ODE.IsGlobalForwardODESol V D x₀.1 x' := by
    refine hx.congr fun s hs ↦ ?_
    dsimp only [x']
    split_ifs with h
    · rfl
    · exact absurd hs h
  have heq := (Classical.choose_spec (hasUniqueForwardODESol_iff.mp huniq x₀.1 x₀.2)).2 x'
    ⟨hx', fun s hs ↦ by
      dsimp only [x']
      split_ifs with h
      · linarith
      · rfl⟩
  have h1 := congrFun heq t.1
  dsimp only [x'] at h1
  split_ifs at h1 with h
  · exact h1
  · exact absurd t.2 h

/-- Semigroup property $\varphi(s + t, x_0) = \varphi(s, \varphi(t, x_0))$ for forward ODE
solutions (`s, t ≥ 0`). -/
theorem forwardOdeSol_add (V : E → E) (D : Set E) (huniq : HasUniqueForwardODESol V D)
    (s t : AddSubmonoid.nonneg ℝ) (x₀ : D) :
    forwardOdeSol V D huniq (s + t) x₀ =
      forwardOdeSol V D huniq s (forwardOdeSol V D huniq t x₀) := by
  apply Subtype.ext
  have hbase := (Classical.choose_spec (hasUniqueForwardODESol_iff.mp huniq x₀.1 x₀.2)).1.1
  have hshift : ODE.IsGlobalForwardODESol V D (forwardOdeSol V D huniq t x₀).1
      (fun u ↦ Classical.choose (hasUniqueForwardODESol_iff.mp huniq x₀.1 x₀.2) (u + t.1)) :=
    hbase.shift t.2
  simpa [forwardOdeSol, add_comm] using eq_forwardOdeSol_of_isGlobalForwardODESol huniq hshift s

end ForwardODESol

/-! ### Forward-only ODE asymptotic stability theorem (`\thlabel{T25}` forward formulation) -/

section ForwardODEAsymptoticStability

private lemma forward_fderiv_apply_nonpos_on_nhds {E : Type*} [NormedAddCommGroup E]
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

private lemma lyapunov_strict_decrease_along_forward_segment {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : E → E} {D : Set E}
    {M : Set E} {N : Set E} {L : E → ℝ} {L' : E → E →L[ℝ] ℝ}
    (hL_fderiv : ∀ x ∈ N, HasFDerivAt L (L' x) x)
    (hL'_cont : ContinuousOn L' N)
    (hV : ContinuousOn V D)
    (hψ_nonpos : ∀ x ∈ interior N ∩ D, L' x (V x) ≤ 0)
    (hL_neg : ∀ x ∈ N \ M, L' x (V x) < 0)
    {x₀ : E} (hx₀_N₁ : x₀ ∈ interior N ∩ D) (hx₀_notM : x₀ ∉ M)
    {x : ℝ → E} (hx : ODE.IsGlobalForwardODESol V D x₀ x)
    {t : ℝ} (ht : 0 < t) (htraj : ∀ s ∈ Set.Icc (0 : ℝ) t, x s ∈ interior N ∩ D) :
    L (x t) < L x₀ := by
  let N₁ : Set E := interior N ∩ D
  have hN₁_sub_N : N₁ ⊆ N := inter_subset_left.trans interior_subset
  let ψ : E → ℝ := fun y ↦ L' y (V y)
  have hψ_cont : ContinuousOn ψ N₁ :=
    (hL'_cont.mono hN₁_sub_N).clm_apply (hV.mono inter_subset_right)
  have hL_cont : ContinuousOn L N₁ := fun y hy ↦
    (hL_fderiv y (hN₁_sub_N hy)).continuousAt.continuousWithinAt
  have hx_cont : ContinuousOn x (Set.Icc (0 : ℝ) t) :=
    hx.continuousOn.mono Icc_subset_Ici_self
  have hLx_cont : ContinuousOn (fun s ↦ L (x s)) (Set.Icc (0 : ℝ) t) :=
    hL_cont.comp hx_cont htraj
  have hψx_cont : ContinuousOn (fun s ↦ ψ (x s)) (Set.Icc (0 : ℝ) t) :=
    hψ_cont.comp hx_cont htraj
  have hderiv_oo : ∀ s ∈ Set.Ioo (0 : ℝ) t, HasDerivAt (fun u ↦ L (x u)) (ψ (x s)) s := by
    intro s hs
    have hs_pos : 0 < s := hs.1
    exact (hL_fderiv (x s) (hN₁_sub_N (htraj s (Ioo_subset_Icc_self hs)))).comp_hasDerivAt s
      (hx.hasDerivAt hs_pos)
  have hftc : ∫ s in (0 : ℝ)..t, ψ (x s) = L (x t) - L (x 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hLx_cont ?_ ?_
    · intro s hs
      exact hderiv_oo s hs
    · exact hψx_cont.intervalIntegrable_of_Icc ht.le
  let f : ℝ → ℝ := fun s ↦ -ψ (x s)
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) t) := hψx_cont.neg
  have hf_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ f s := fun s hs ↦
    neg_nonneg.mpr (hψ_nonpos (x s) (htraj s hs))
  have hf_0_pos : 0 < f 0 := by
    dsimp only [f, ψ]
    rw [hx.apply_zero]
    exact neg_pos.mpr (hL_neg x₀ ⟨hN₁_sub_N hx₀_N₁, hx₀_notM⟩)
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
  have h_neg_int : -(∫ s in (0 : ℝ)..t, ψ (x s)) = ∫ s in (0 : ℝ)..t, f s := by
    simp [f, intervalIntegral.integral_neg]
  rw [hx.apply_zero] at hftc
  linarith

private lemma lyapunov_antitone_along_forward_orbit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : E → E} {D : Set E}
    {N : Set E} {L : E → ℝ} {L' : E → E →L[ℝ] ℝ}
    (hL_fderiv : ∀ x ∈ N, HasFDerivAt L (L' x) x)
    (hL'_cont : ContinuousOn L' N)
    (hV : ContinuousOn V D)
    (hψ_nonpos : ∀ x ∈ interior N ∩ D, L' x (V x) ≤ 0)
    {x₀ : E} {x : ℝ → E} (hx : ODE.IsGlobalForwardODESol V D x₀ x)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (htraj : ∀ s ∈ Set.Icc a b, x s ∈ interior N ∩ D) :
    L (x b) ≤ L (x a) := by
  let N₁ : Set E := interior N ∩ D
  have hN₁_sub_N : N₁ ⊆ N := inter_subset_left.trans interior_subset
  let ψ : E → ℝ := fun y ↦ L' y (V y)
  have hψ_cont : ContinuousOn ψ N₁ :=
    (hL'_cont.mono hN₁_sub_N).clm_apply (hV.mono inter_subset_right)
  have hL_cont : ContinuousOn L N₁ := fun y hy ↦
    (hL_fderiv y (hN₁_sub_N hy)).continuousAt.continuousWithinAt
  have hx_cont : ContinuousOn x (Set.Icc a b) :=
    hx.continuousOn.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ha))
  have hLx_cont : ContinuousOn (fun s ↦ L (x s)) (Set.Icc a b) :=
    hL_cont.comp hx_cont htraj
  have hψx_cont : ContinuousOn (fun s ↦ ψ (x s)) (Set.Icc a b) :=
    hψ_cont.comp hx_cont htraj
  have hftc : ∫ s in a..b, ψ (x s) = L (x b) - L (x a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hLx_cont ?_ ?_
    · intro s hs
      have hs_pos : 0 < s := lt_of_le_of_lt ha hs.1
      exact (hL_fderiv (x s) (hN₁_sub_N (htraj s (Ioo_subset_Icc_self hs)))).comp_hasDerivAt s
        (hx.hasDerivAt hs_pos)
    · exact hψx_cont.intervalIntegrable_of_Icc hab
  have hint_nonpos : ∫ s in a..b, ψ (x s) ≤ 0 := by
    have h0 : ∫ s in a..b, ψ (x s) ≤ ∫ _ in a..b, (0 : ℝ) :=
      intervalIntegral.integral_mono_on hab (hψx_cont.intervalIntegrable_of_Icc hab)
        intervalIntegrable_const fun s hs ↦ hψ_nonpos (x s) (htraj s hs)
    simpa using h0
  linarith

private lemma forward_lyapunov_ivt_contradiction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : E → E} {D : Set E}
    {M : Set E} {N : Set E} {L : E → ℝ} {L' : E → E →L[ℝ] ℝ}
    (hL_fderiv : ∀ x ∈ N, HasFDerivAt L (L' x) x)
    (hL'_cont : ContinuousOn L' N)
    (hV : ContinuousOn V D)
    (hψ_nonpos : ∀ x ∈ interior N ∩ D, L' x (V x) ≤ 0)
    (hL_zero : ∀ x ∈ M, L x = 0)
    (hL_pos : ∀ x ∈ N \ M, 0 < L x)
    (hL_neg : ∀ x ∈ N \ M, L' x (V x) < 0)
    {x₀ : E} (hx₀ : x₀ ∈ M) {x : ℝ → E} (hx : ODE.IsGlobalForwardODESol V D x₀ x)
    {t₁ : ℝ} (ht₁ : 0 < t₁) (ht₁_sub : ∀ s ∈ Set.Icc (0 : ℝ) t₁, x s ∈ interior N ∩ D)
    (ht₁_notM : x t₁ ∉ M) : False := by
  let N₁ : Set E := interior N ∩ D
  have hN₁_sub_N : N₁ ⊆ N := inter_subset_left.trans interior_subset
  have hL_cont : ContinuousOn L N₁ := fun y hy ↦
    (hL_fderiv y (hN₁_sub_N hy)).continuousAt.continuousWithinAt
  have hpos : 0 < L (x t₁) :=
    hL_pos (x t₁) ⟨hN₁_sub_N (ht₁_sub t₁ (right_mem_Icc.mpr ht₁.le)), ht₁_notM⟩
  have h0 : L (x 0) = 0 := by
    rw [hx.apply_zero]
    exact hL_zero x₀ hx₀
  have hcont : ContinuousOn (fun s : ℝ ↦ L (x s)) (Set.Icc (0 : ℝ) t₁) :=
    hL_cont.comp (hx.continuousOn.mono Icc_subset_Ici_self) ht₁_sub
  have hmid : L (x t₁) / 2 ∈ Set.Icc (L (x 0)) (L (x t₁)) := by
    rw [h0]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨t', ht'_Icc, ht'_eq⟩ := intermediate_value_Icc ht₁.le hcont hmid
  have ht'_pos : 0 < t' := by
    rcases eq_or_lt_of_le ht'_Icc.1 with rfl | h
    · linarith [h0, ht'_eq]
    · exact h
  have ht'_lt : t' < t₁ := by
    rcases eq_or_lt_of_le ht'_Icc.2 with rfl | h
    · linarith
    · exact h
  have ht'_notM : x t' ∉ M := fun hm ↦ by linarith [hL_zero (x t') hm, ht'_eq]
  have hshift : ODE.IsGlobalForwardODESol V D (x t') (fun u ↦ x (u + t')) :=
    hx.shift ht'_Icc.1
  have hsub' : ∀ s ∈ Set.Icc (0 : ℝ) (t₁ - t'), x (s + t') ∈ N₁ := fun s hs ↦
    ht₁_sub (s + t') ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hlt := lyapunov_strict_decrease_along_forward_segment hL_fderiv hL'_cont hV hψ_nonpos hL_neg
    (ht₁_sub t' ht'_Icc) ht'_notM hshift (sub_pos.mpr ht'_lt) hsub'
  rw [sub_add_cancel] at hlt
  linarith

private lemma forwardInvariantOn_of_fderiv_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : E → E} {D : Set E} (hD : IsOpen D) (hV : ContinuousOn V D)
    {M : Set E} (hM_closed : IsClosed M) (hMD : M ⊆ D) {N : Set E} (hN : N ∈ 𝓝ˢ M)
    {L : E → ℝ} {L' : E → E →L[ℝ] ℝ}
    (hL_fderiv : ∀ x ∈ N, HasFDerivAt L (L' x) x)
    (hL'_cont : ContinuousOn L' N)
    (hψ_nonpos : ∀ x ∈ interior N ∩ D, L' x (V x) ≤ 0)
    (hL_zero : ∀ x ∈ M, L x = 0)
    (hL_pos : ∀ x ∈ N \ M, 0 < L x)
    (hL_neg : ∀ x ∈ N \ M, L' x (V x) < 0) :
    ODE.IsForwardInvariantOn V D M := by
  intro x₀ hx₀ x hx t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa only [hx.apply_zero] using hx₀
  · by_contra hnot
    let N₁ : Set E := interior N ∩ D
    have hN₁_open : IsOpen N₁ := isOpen_interior.inter hD
    have hMN₁ : M ⊆ N₁ := fun y hy ↦
      ⟨mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp hN y hy), hMD hy⟩
    by_cases hall : ∀ s ∈ Set.Icc (0 : ℝ) t, x s ∈ N₁
    · exact forward_lyapunov_ivt_contradiction hL_fderiv hL'_cont hV hψ_nonpos hL_zero
        hL_pos hL_neg hx₀ hx ht_pos hall hnot
    · push Not at hall
      obtain ⟨t₂, ht₂_Icc, ht₂_notN₁⟩ := hall
      let E₀ : Set ℝ := Set.Icc (0 : ℝ) t₂ ∩ x ⁻¹' N₁ᶜ
      have hE₀_closed : IsClosed E₀ :=
        (hx.continuousOn.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
          isClosed_Icc hN₁_open.isClosed_compl
      have hE₀_comp : IsCompact E₀ :=
        isCompact_Icc.of_isClosed_subset hE₀_closed Set.inter_subset_left
      have hE₀_ne : E₀.Nonempty := ⟨t₂, ⟨right_mem_Icc.mpr ht₂_Icc.1, ht₂_notN₁⟩⟩
      let b : ℝ := sInf E₀
      have hb_mem : b ∈ E₀ := hE₀_comp.sInf_mem hE₀_ne
      have hb_pos : 0 < b := by
        rcases eq_or_lt_of_le hb_mem.1.1 with hb0 | hpos
        · exfalso
          apply hb_mem.2
          rw [← hb0, hx.apply_zero]
          exact hMN₁ hx₀
        · exact hpos
      have hIco_N₁ : ∀ r ∈ Set.Ico (0 : ℝ) b, x r ∈ N₁ := by
        intro r hr
        by_contra hr_notN₁
        have hr_mem : r ∈ E₀ := ⟨⟨hr.1, hr.2.le.trans hb_mem.1.2⟩, hr_notN₁⟩
        have hle := csInf_le ⟨(0 : ℝ), fun s (hs : s ∈ E₀) ↦ hs.1.1⟩ hr_mem
        linarith [hr.2]
      have hex_notM : ∃ t₁ ∈ Set.Ioo (0 : ℝ) b, x t₁ ∉ M := by
        by_contra hno
        push Not at hno
        have ht_lim : Tendsto x (𝓝[<] b) (𝓝 (x b)) := by
          have ht0 : Tendsto x (𝓝[Set.Ioo 0 b] b) (𝓝 (x b)) :=
            ((hx.continuousOn b hb_mem.1.1).tendsto).mono_left
              (nhdsWithin_mono b fun s (hs : s ∈ Set.Ioo 0 b) ↦ hs.1.le)
          rwa [nhdsWithin_Ioo_eq_nhdsLT hb_pos] at ht0
        have hev : ∀ᶠ s in 𝓝[<] b, x s ∈ M := by
          filter_upwards [Ioo_mem_nhdsLT hb_pos] with s hs using hno s hs
        have hbM : x b ∈ M := hM_closed.mem_of_tendsto ht_lim hev
        exact hb_mem.2 (hMN₁ hbM)
      obtain ⟨t₁, ht₁_Ioo, ht₁_notM⟩ := hex_notM
      exact forward_lyapunov_ivt_contradiction hL_fderiv hL'_cont hV hψ_nonpos hL_zero
        hL_pos hL_neg hx₀ hx ht₁_Ioo.1
        (fun s hs ↦ hIco_N₁ s ⟨hs.1, lt_of_le_of_lt hs.2 ht₁_Ioo.2⟩) ht₁_notM

private lemma exists_first_exit_of_continuousOn {φ : ℝ → ℝ} {T r : ℝ} (hT : 0 ≤ T)
    (hφ : ContinuousOn φ (Set.Icc 0 T)) (h0 : φ 0 < r) (hT_ge : r ≤ φ T) :
    ∃ tstar ∈ Set.Ioc 0 T, φ tstar = r ∧ ∀ s ∈ Set.Ico 0 tstar, φ s < r := by
  let S : Set ℝ := Set.Icc (0 : ℝ) T ∩ φ ⁻¹' Set.Ici r
  have hS_closed : IsClosed S := hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed Set.inter_subset_left
  have hS_ne : S.Nonempty := ⟨T, ⟨right_mem_Icc.mpr hT, hT_ge⟩⟩
  let tstar : ℝ := sInf S
  have htstar_mem : tstar ∈ S := hS_comp.sInf_mem hS_ne
  have htstar_pos : 0 < tstar := by
    rcases eq_or_lt_of_le htstar_mem.1.1 with h0' | hpos
    · exfalso
      have hge : r ≤ φ 0 := by
        have : φ tstar ≥ r := htstar_mem.2
        rwa [← h0'] at this
      linarith
    · exact hpos
  have hbefore : ∀ s ∈ Set.Ico (0 : ℝ) tstar, φ s < r := by
    intro s hs
    by_contra hge
    push Not at hge
    have hs_mem : s ∈ S := ⟨⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩, hge⟩
    have hle := csInf_le ⟨(0 : ℝ), fun u (hu : u ∈ S) ↦ hu.1.1⟩ hs_mem
    linarith [hs.2]
  have htstar_eq : φ tstar = r := by
    refine le_antisymm ?_ htstar_mem.2
    have ht_lim : Tendsto φ (𝓝[<] tstar) (𝓝 (φ tstar)) := by
      have ht0 : Tendsto φ (𝓝[Set.Ioo 0 tstar] tstar) (𝓝 (φ tstar)) :=
        ((hφ tstar htstar_mem.1).tendsto).mono_left
          (nhdsWithin_mono tstar fun s (hs : s ∈ Set.Ioo 0 tstar) ↦
            ⟨hs.1.le, hs.2.le.trans htstar_mem.1.2⟩)
      rwa [nhdsWithin_Ioo_eq_nhdsLT htstar_pos] at ht0
    have hev : ∀ᶠ s in 𝓝[<] tstar, φ s ≤ r := by
      filter_upwards [Ioo_mem_nhdsLT htstar_pos] with s hs using (hbefore s ⟨hs.1.le, hs.2⟩).le
    exact le_of_tendsto ht_lim hev
  exact ⟨tstar, ⟨htstar_pos, htstar_mem.1.2⟩, htstar_eq, hbefore⟩

/-- **Forward-Only Main ODE Asymptotic Stability Theorem (lines 574–597):** Let $D \subseteq E$ be
an open domain in a finite-dimensional normed space $E$, let $V : E \to E$ be continuous on $D$,
and let $M \subseteq D$ be a nonempty compact set. Suppose there exists a continuously
differentiable function $L : E \to \mathbb{R}$ on a neighborhood $N$ of $M$ such that:
1. $L(x) = 0$ for all $x \in M$, and $L(x) > 0$ for all $x \in N \setminus M$;
2. $DL(x)(V(x)) < 0$ for all $x \in N \setminus M$.

Then $M$ is asymptotically stable in the forward-ODE sense (`ODE.IsSetAsympStableOn V D M`), with
zero backward-time existence or uniqueness assumption. -/
theorem isSetAsympStableOn_of_fderiv_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {V : E → E} {D : Set E} (hD : IsOpen D)
    (hV : ContinuousOn V D) {M : Set E} (hM : IsCompact M) (hne : M.Nonempty) (hMD : M ⊆ D)
    {N : Set E} (hN : N ∈ 𝓝ˢ M) {L : E → ℝ} {L' : E → E →L[ℝ] ℝ}
    (hL_fderiv : ∀ x ∈ N, HasFDerivAt L (L' x) x)
    (hL'_cont : ContinuousOn L' N)
    (hL_zero : ∀ x ∈ M, L x = 0)
    (hL_pos : ∀ x ∈ N \ M, 0 < L x)
    (hL_neg : ∀ x ∈ N \ M, L' x (V x) < 0) :
    ODE.IsSetAsympStableOn V D M := by
  let N₁ : Set E := interior N ∩ D
  have hN₁_open : IsOpen N₁ := isOpen_interior.inter hD
  have hN₁_sub_N : N₁ ⊆ N := inter_subset_left.trans interior_subset
  have hMN₁ : M ⊆ N₁ := fun x hx ↦
    ⟨mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp hN x hx), hMD hx⟩
  have hN₁_nhds : N₁ ∈ 𝓝ˢ M := hN₁_open.mem_nhdsSet.mpr hMN₁
  have hψ_nonpos : ∀ x ∈ N₁, L' x (V x) ≤ 0 :=
    forward_fderiv_apply_nonpos_on_nhds hD hV hL_fderiv hL'_cont hL_zero hL_neg
  have hL_cont : ContinuousOn L N₁ := fun x hx ↦
    (hL_fderiv x (hN₁_sub_N hx)).continuousAt.continuousWithinAt
  have hM_inv : ODE.IsForwardInvariantOn V D M :=
    forwardInvariantOn_of_fderiv_neg hD hV hM.isClosed hMD hN hL_fderiv hL'_cont hψ_nonpos
      hL_zero hL_pos hL_neg
  have hex_trap : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ ∈ D, Metric.infDist x₀ M < δ →
      ∀ x : ℝ → E, ODE.IsGlobalForwardODESol V D x₀ x →
        ∀ t ≥ (0 : ℝ), x t ∈ N₁ ∧ Metric.infDist (x t) M < ε := by
    intro ε hε
    obtain ⟨r₁, hr₁, hSr₁_comp, hSr₁_sub⟩ :=
      exists_isCompact_cthickening_subset hM hne
        (Filter.inter_mem hN₁_nhds (hD.mem_nhdsSet.mpr hMD))
    obtain ⟨r₂, hr₂, hr₂_sub⟩ := exists_thickening_subset_of_isOpen hM
      (Metric.isOpen_thickening (δ := ε))
      (fun x hx ↦ Metric.self_subset_thickening (δ := ε) hε M hx)
    let r : ℝ := min r₁ (min (r₂ / 2) (ε / 2))
    have hr : 0 < r := lt_min hr₁ (lt_min (half_pos hr₂) (half_pos hε))
    have hr_le_r₁ : r ≤ r₁ := min_le_left _ _
    have hSr_comp : IsCompact (Metric.cthickening r M) :=
      hSr₁_comp.of_isClosed_subset Metric.isClosed_cthickening (Metric.cthickening_mono hr_le_r₁ _)
    have hSr_sub : Metric.cthickening r M ⊆ N₁ :=
      (Metric.cthickening_mono hr_le_r₁ _).trans (hSr₁_sub.trans inter_subset_left)
    have hSr_lt_ε : ∀ y ∈ Metric.cthickening r M, Metric.infDist y M < ε := by
      intro y hy
      rw [← setOf_infDist_le_eq_cthickening hne hr.le] at hy
      exact hy.trans_lt
        ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε)))
    by_cases hH : (infDistSphere M r).Nonempty
    · have hH_comp : IsCompact (infDistSphere M r) :=
        hSr_comp.of_isClosed_subset (isClosed_infDistSphere M r) fun z hz ↦ by
          rw [← setOf_infDist_le_eq_cthickening hne hr.le]
          exact le_of_eq hz
      obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
        hH_comp.exists_isMinOn hH (hL_cont.mono fun z hz ↦ hSr_sub (by
          rw [← setOf_infDist_le_eq_cthickening hne hr.le]
          exact le_of_eq hz))
      have hz₀_notM : z₀ ∉ M := by
        intro hm
        have hd0 : Metric.infDist z₀ M = 0 := Metric.infDist_zero_of_mem hm
        have hdr : Metric.infDist z₀ M = r := hz₀_mem
        linarith
      have hz₀_N : z₀ ∈ N \ M :=
        ⟨hN₁_sub_N (hSr_sub (by
          rw [← setOf_infDist_le_eq_cthickening hne hr.le]
          exact le_of_eq hz₀_mem)), hz₀_notM⟩
      have hα_pos : 0 < L z₀ := hL_pos z₀ hz₀_N
      let β : ℝ := L z₀ / 2
      have hβ_pos : 0 < β := half_pos hα_pos
      have hβ_lt : β < L z₀ := half_lt_self hα_pos
      have hopen_sub : ∃ δ > (0 : ℝ), Metric.thickening δ M ⊆
          Metric.thickening r M ∩ {y | L y < β} := by
        let U : Set E := Metric.thickening r M ∩ {y ∈ N₁ | L y < β}
        have hU_open : IsOpen U :=
          Metric.isOpen_thickening.inter (hL_cont.isOpen_inter_preimage hN₁_open isOpen_Iio)
        have hMU : M ⊆ U := fun m hm ↦
          ⟨Metric.self_subset_thickening (δ := r) hr M hm, hMN₁ hm,
            by rw [hL_zero m hm]; exact hβ_pos⟩
        obtain ⟨δ, hδ, hδU⟩ := exists_thickening_subset_of_isOpen hM hU_open hMU
        exact ⟨δ, hδ, fun y hy ↦ ⟨(hδU hy).1, (hδU hy).2.2⟩⟩
      obtain ⟨δ, hδ, hδ_sub⟩ := hopen_sub
      refine ⟨δ, hδ, fun x₀ hx₀ hdist x hx t ht ↦ ?_⟩
      have hx₀_thick : x₀ ∈ Metric.thickening δ M := by
        rw [← setOf_infDist_lt_eq_thickening hne (r := δ)]
        exact hdist
      have hx₀_r : x₀ ∈ Metric.thickening r M := (hδ_sub hx₀_thick).1
      have hx₀_L : L x₀ < β := (hδ_sub hx₀_thick).2
      have hstay_cthick : ∀ s ≥ (0 : ℝ), x s ∈ Metric.cthickening r M := by
        intro s hs
        by_contra hnot_cthick
        have hinf_gt : r < Metric.infDist (x s) M := by
          rw [← setOf_infDist_le_eq_cthickening hne hr.le, mem_ofPred_eq, not_le] at hnot_cthick
          exact hnot_cthick
        have hinf_0 : Metric.infDist (x 0) M < r := by
          rw [hx.apply_zero]
          rwa [← setOf_infDist_lt_eq_thickening hne (r := r)] at hx₀_r
        obtain ⟨tstar, htstar_Ioc, htstar_eq, hbefore⟩ :=
          exists_first_exit_of_continuousOn hs
            ((Metric.continuous_infDist_pt M).comp_continuousOn
              (hx.continuousOn.mono Icc_subset_Ici_self))
            hinf_0 hinf_gt.le
        have hIcc_N₁ : ∀ u ∈ Set.Icc (0 : ℝ) tstar, x u ∈ N₁ := by
          intro u hu
          rcases eq_or_lt_of_le hu.2 with rfl | hult
          · refine hSr_sub ?_
            rw [← setOf_infDist_le_eq_cthickening hne hr.le]
            exact le_of_eq htstar_eq
          · refine hSr_sub ?_
            rw [← setOf_infDist_le_eq_cthickening hne hr.le]
            exact (hbefore u ⟨hu.1, hult⟩).le
        have hL_anti := lyapunov_antitone_along_forward_orbit hL_fderiv hL'_cont hV hψ_nonpos
          hx le_rfl htstar_Ioc.1.le hIcc_N₁
        rw [hx.apply_zero] at hL_anti
        have hz₀_le : L z₀ ≤ L (x tstar) := hz₀_min htstar_eq
        linarith
      exact ⟨hSr_sub (hstay_cthick t ht), hSr_lt_ε (x t) (hstay_cthick t ht)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hH
      refine ⟨r, hr, fun x₀ hx₀ hdist x hx t ht ↦ ?_⟩
      have hstay : ∀ s ≥ (0 : ℝ), x s ∈ Metric.cthickening r M := by
        intro s hs
        by_contra hnot_cthick
        have hinf_gt : r < Metric.infDist (x s) M := by
          rw [← setOf_infDist_le_eq_cthickening hne hr.le, mem_ofPred_eq, not_le] at hnot_cthick
          exact hnot_cthick
        have hinf_0 : Metric.infDist (x 0) M < r := by
          rw [hx.apply_zero]
          exact hdist
        obtain ⟨tstar, _, htstar_eq, _⟩ :=
          exists_first_exit_of_continuousOn hs
            ((Metric.continuous_infDist_pt M).comp_continuousOn
              (hx.continuousOn.mono Icc_subset_Ici_self))
            hinf_0 hinf_gt.le
        have : x tstar ∈ infDistSphere M r := htstar_eq
        rw [hH] at this
        exact this
      exact ⟨hSr_sub (hstay t ht), hSr_lt_ε (x t) (hstay t ht)⟩
  have hlyap : ODE.IsSetLyapunovStableOn V D M := by
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := hex_trap ε hε
    exact ⟨δ, hδ, fun x₀ hx₀ hdist x hx t ht ↦ (hbound x₀ hx₀ hdist x hx t ht).2⟩
  refine ⟨hlyap, ?_⟩
  obtain ⟨r₁, hr₁, hSr₁_comp, hSr₁_sub⟩ :=
    exists_isCompact_cthickening_subset hM hne (Filter.inter_mem hN₁_nhds (hD.mem_nhdsSet.mpr hMD))
  obtain ⟨δ₀, hδ₀, htrap₀⟩ := hex_trap r₁ hr₁
  refine ⟨δ₀, hδ₀, fun x₀ hx₀ hdist x hx ↦ ?_⟩
  have hstay_N₁ : ∀ t ≥ (0 : ℝ), x t ∈ N₁ := fun t ht ↦ (htrap₀ x₀ hx₀ hdist x hx t ht).1
  have hstay_Sr₁ : ∀ t ≥ (0 : ℝ), x t ∈ Metric.cthickening r₁ M := by
    intro t ht
    rw [← setOf_infDist_le_eq_cthickening hne hr₁.le]
    exact (htrap₀ x₀ hx₀ hdist x hx t ht).2.le
  have hL_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ L (x t) := by
    intro t ht
    by_cases hxtM : x t ∈ M
    · exact le_of_eq (hL_zero (x t) hxtM).symm
    · exact (hL_pos (x t) ⟨hN₁_sub_N (hstay_N₁ t ht), hxtM⟩).le
  have hL_anti : AntitoneOn (fun t ↦ L (x t)) (Set.Ici 0) := fun a ha b hb hab ↦
    lyapunov_antitone_along_forward_orbit hL_fderiv hL'_cont hV hψ_nonpos hx ha hab
      (fun s hs ↦ hstay_N₁ s (ha.trans hs.1))
  have hL_tendsto : Tendsto (fun t ↦ L (x t)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    suffices hsmall : ∃ T ≥ (0 : ℝ), L (x T) < η by
      obtain ⟨T, hT0, hLT⟩ := hsmall
      refine ⟨T, fun t ht ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hL_nonneg t (hT0.trans ht))]
      exact (hL_anti hT0 (hT0.trans ht) ht).trans_lt hLT
    by_contra hno
    push Not at hno
    let A : Set E := Metric.cthickening r₁ M ∩ {y ∈ N₁ | η ≤ L y}
    have hA_eq : A = Metric.cthickening r₁ M ∩ L ⁻¹' Set.Ici η := by
      ext y
      simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, (hSr₁_sub h.1).1, h.2⟩⟩
    have hA_closed : IsClosed A :=
      hA_eq ▸ (hL_cont.mono fun y hy ↦ (hSr₁_sub hy).1).preimage_isClosed_of_isClosed
        Metric.isClosed_cthickening isClosed_Ici
    have hA_comp : IsCompact A :=
      hSr₁_comp.of_isClosed_subset hA_closed (hA_eq ▸ Set.inter_subset_left)
    have hA_ne : A.Nonempty := ⟨x 0, hstay_Sr₁ 0 le_rfl, hstay_N₁ 0 le_rfl, hno 0 le_rfl⟩
    let ψ : E → ℝ := fun y ↦ L' y (V y)
    have hψ_cont : ContinuousOn ψ N₁ :=
      (hL'_cont.mono hN₁_sub_N).clm_apply (hV.mono inter_subset_right)
    obtain ⟨w₀, hw₀_mem, hw₀_max⟩ :=
      hA_comp.exists_isMaxOn hA_ne (hψ_cont.mono fun y hy ↦ hy.2.1)
    have hw₀_notM : w₀ ∉ M := by
      intro hm
      have hL0 := hL_zero w₀ hm
      linarith [hw₀_mem.2.2]
    have hc_pos : 0 < -ψ w₀ := neg_pos.mpr (hL_neg w₀ ⟨hN₁_sub_N hw₀_mem.2.1, hw₀_notM⟩)
    let c : ℝ := -ψ w₀
    have hxt_A : ∀ t ≥ (0 : ℝ), x t ∈ A := fun t ht ↦
      ⟨hstay_Sr₁ t ht, hstay_N₁ t ht, hno t ht⟩
    have hψ_le_negc : ∀ t ≥ (0 : ℝ), ψ (x t) ≤ -c := by
      intro t ht
      have hmax : ψ (x t) ≤ ψ w₀ := hw₀_max (hxt_A t ht)
      dsimp only [c]
      linarith
    let T₁ : ℝ := max 0 ((L x₀ + 1) / c)
    have hT₁ : 0 ≤ T₁ := le_max_left _ _
    have hx_cont : ContinuousOn x (Set.Icc 0 T₁) :=
      hx.continuousOn.mono Icc_subset_Ici_self
    have hLx_cont : ContinuousOn (fun s ↦ L (x s)) (Set.Icc 0 T₁) :=
      hL_cont.comp hx_cont (fun s hs ↦ hstay_N₁ s hs.1)
    have hψx_cont : ContinuousOn (fun s ↦ ψ (x s)) (Set.Icc 0 T₁) :=
      hψ_cont.comp hx_cont (fun s hs ↦ hstay_N₁ s hs.1)
    have hftc : ∫ s in (0 : ℝ)..T₁, ψ (x s) = L (x T₁) - L (x 0) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT₁ hLx_cont ?_ ?_
      · intro s hs
        exact (hL_fderiv (x s) (hN₁_sub_N (hstay_N₁ s hs.1.le))).comp_hasDerivAt s
          (hx.hasDerivAt hs.1)
      · exact hψx_cont.intervalIntegrable_of_Icc hT₁
    have hint_le : ∫ s in (0 : ℝ)..T₁, ψ (x s) ≤ ∫ s in (0 : ℝ)..T₁, (-c) :=
      intervalIntegral.integral_mono_on hT₁ (hψx_cont.intervalIntegrable_of_Icc hT₁)
        intervalIntegrable_const (fun s hs ↦ hψ_le_negc s hs.1)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le
    rw [hx.apply_zero] at hftc
    have h2 : L x₀ + 1 ≤ c * T₁ :=
      (mul_div_cancel₀ (L x₀ + 1) hc_pos.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hc_pos.le)
    linarith [hL_nonneg T₁ hT₁]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let r : ℝ := min r₁ (ε / 2)
  have hr : 0 < r := lt_min hr₁ (half_pos hε)
  let B : Set E := Metric.cthickening r₁ M \ Metric.thickening r M
  have hB_closed : IsClosed B :=
    Metric.isClosed_cthickening.sdiff Metric.isOpen_thickening
  have hB_comp : IsCompact B :=
    hSr₁_comp.of_isClosed_subset hB_closed Set.sdiff_subset
  by_cases hB_ne : B.Nonempty
  · obtain ⟨w₁, hw₁_mem, hw₁_min⟩ :=
      hB_comp.exists_isMinOn hB_ne (hL_cont.mono fun y hy ↦ (hSr₁_sub hy.1).1)
    have hw₁_notM : w₁ ∉ M := fun hm ↦
      hw₁_mem.2 (Metric.self_subset_thickening (δ := r) hr M hm)
    have hη_pos : 0 < L w₁ := hL_pos w₁ ⟨hN₁_sub_N (hSr₁_sub hw₁_mem.1).1, hw₁_notM⟩
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hL_tendsto (L w₁) hη_pos
    refine ⟨max T 0, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
    have hLt : L (x t) < L w₁ := by
      have h1 := hT t ((le_max_left T 0).trans ht)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hL_nonneg t ht0)] at h1
    have hxt_thick : x t ∈ Metric.thickening r M := by
      by_contra hnot_thick
      have hxt_B : x t ∈ B := ⟨hstay_Sr₁ t ht0, hnot_thick⟩
      have hmin : L w₁ ≤ L (x t) := hw₁_min hxt_B
      linarith
    rw [← setOf_infDist_lt_eq_thickening hne (r := r)] at hxt_thick
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
    exact hxt_thick.trans_le ((min_le_right _ _).trans (half_lt_self hε).le)
  · rw [Set.not_nonempty_iff_eq_empty] at hB_ne
    refine ⟨0, fun t ht ↦ ?_⟩
    have hxt_thick : x t ∈ Metric.thickening r M := by
      by_contra hnot_thick
      have hxt_B : x t ∈ B := ⟨hstay_Sr₁ t ht, hnot_thick⟩
      rw [hB_ne] at hxt_B
      exact hxt_B
    rw [← setOf_infDist_lt_eq_thickening hne (r := r)] at hxt_thick
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
    exact hxt_thick.trans_le ((min_le_right _ _).trans (half_lt_self hε).le)

/-- Inner-product gradient formulation of the forward-only main ODE asymptotic stability theorem
(lines 574–597). -/
theorem isSetAsympStableOn_of_gradient_inner_neg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {V : H → H} {D : Set H} (hD : IsOpen D)
    (hV : ContinuousOn V D) {M : Set H} (hM : IsCompact M) (hne : M.Nonempty) (hMD : M ⊆ D)
    {N : Set H} (hN : N ∈ 𝓝ˢ M) {L : H → ℝ}
    (hL_grad : ∀ x ∈ N, HasGradientAt L (gradient L x) x)
    (hL'_cont : ContinuousOn (gradient L) N)
    (hL_zero : ∀ x ∈ M, L x = 0)
    (hL_pos : ∀ x ∈ N \ M, 0 < L x)
    (hL_neg : ∀ x ∈ N \ M, ⟪gradient L x, V x⟫_ℝ < 0) :
    ODE.IsSetAsympStableOn V D M := by
  refine isSetAsympStableOn_of_fderiv_neg hD hV hM hne hMD hN
    (L' := fun x ↦ toDual ℝ H (gradient L x))
    (fun x hx ↦ (hL_grad x hx).hasFDerivAt)
    ((toDual ℝ H).continuous.comp_continuousOn hL'_cont)
    hL_zero hL_pos (fun x hx ↦ ?_)
  simpa [toDual_apply_apply] using hL_neg x hx

/-- Euclidean $\mathbb{R}^n$ gradient specialization of the forward-only main ODE asymptotic
stability theorem (lines 574–597). -/
theorem isSetAsympStableOn_euclideanSpace_of_gradient_inner_neg {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    (hV : ContinuousOn V D) {M : Set (EuclideanSpace ℝ (Fin n))} (hM : IsCompact M)
    (hne : M.Nonempty) (hMD : M ⊆ D)
    {N : Set (EuclideanSpace ℝ (Fin n))} (hN : N ∈ 𝓝ˢ M) {L : EuclideanSpace ℝ (Fin n) → ℝ}
    (hL_grad : ∀ x ∈ N, HasGradientAt L (gradient L x) x)
    (hL'_cont : ContinuousOn (gradient L) N)
    (hL_zero : ∀ x ∈ M, L x = 0)
    (hL_pos : ∀ x ∈ N \ M, 0 < L x)
    (hL_neg : ∀ x ∈ N \ M, ⟪gradient L x, V x⟫_ℝ < 0) :
    ODE.IsSetAsympStableOn V D M :=
  isSetAsympStableOn_of_gradient_inner_neg hD hV hM hne hMD hN
    hL_grad hL'_cont hL_zero hL_pos hL_neg

/-- Separation witness on $D = \mathbb{R}$ for $V(x) = -x^3$, $M = \{0\}$, and $L(x) = x^2$:
1. Unique forward solutions exist on $[0, \infty)$ for every $x_0 \in \mathbb{R}$
   (`HasUniqueForwardODESol V Set.univ`), given explicitly by
   $x(t) = x_0 / \sqrt{1 + 2 x_0^2 t}$.
2. The origin $\{0\}$ is asymptotically stable (`ODE.IsSetAsympStableOn V Set.univ {0}`).
3. No global two-sided solution exists (`¬ HasUniqueGlobalODESol V Set.univ`), because any
   trajectory starting at $x_0 = 1$ satisfies $1 / x(t)^2 = 1 + 2t$ and therefore blows up at
   $t = -1/2$. -/
theorem exists_forwardUnique_backwardBlowup_origin_witness :
    ∃ (V : ℝ → ℝ) (D : Set ℝ), IsOpen D ∧ ContinuousOn V D ∧
      HasUniqueForwardODESol V D ∧ ¬ HasUniqueGlobalODESol V D ∧
      ODE.IsSetAsympStableOn V D ({0} : Set ℝ) := by
  let V : ℝ → ℝ := fun x ↦ -x ^ 3
  let D : Set ℝ := Set.univ
  have hD : IsOpen D := isOpen_univ
  have hV : ContinuousOn V D := (continuous_id.pow 3).neg.continuousOn
  have hfwd : HasUniqueForwardODESol V D := by
    rw [hasUniqueForwardODESol_iff]
    intro x₀ _
    let f : ℝ → ℝ := fun t ↦ x₀ / Real.sqrt (1 + 2 * x₀ ^ 2 * t)
    let x : ℝ → ℝ := fun t ↦ if 0 ≤ t then f t else 0
    have hx_nonneg : ∀ t ≥ (0 : ℝ), x t = f t := by
      intro t ht
      dsimp only [x]
      split_ifs with h
      · rfl
      · exact absurd ht h
    have hx_neg : ∀ t < (0 : ℝ), x t = 0 := by
      intro t ht
      dsimp only [x]
      split_ifs with h
      · linarith
      · rfl
    have hden_pos : ∀ t ≥ (0 : ℝ), 0 < 1 + 2 * x₀ ^ 2 * t := fun t ht ↦ by
      have : 0 ≤ 2 * x₀ ^ 2 * t := by positivity
      linarith
    have hf_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt f (V (f t)) t := by
      intro t ht
      have hpos : 0 < 1 + 2 * x₀ ^ 2 * t := hden_pos t ht
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 + 2 * x₀ ^ 2 * s) (2 * x₀ ^ 2) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 * x₀ ^ 2)).const_add 1
      have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + 2 * x₀ ^ 2 * s))
          ((2 * x₀ ^ 2) / (2 * Real.sqrt (1 + 2 * x₀ ^ 2 * t))) t :=
        hlin.sqrt hpos.ne'
      have hdiv : HasDerivAt f
          ((0 * Real.sqrt (1 + 2 * x₀ ^ 2 * t) -
              x₀ * ((2 * x₀ ^ 2) / (2 * Real.sqrt (1 + 2 * x₀ ^ 2 * t)))) /
            (Real.sqrt (1 + 2 * x₀ ^ 2 * t)) ^ 2) t :=
        (hasDerivAt_const t x₀).div hsqrt (Real.sqrt_ne_zero'.mpr hpos)
      convert hdiv using 1
      have hsq : Real.sqrt (1 + 2 * x₀ ^ 2 * t) ^ 2 = 1 + 2 * x₀ ^ 2 * t :=
        Real.sq_sqrt hpos.le
      have hne0 : Real.sqrt (1 + 2 * x₀ ^ 2 * t) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
      dsimp only [V, f]
      field_simp [hne0, hsq]
      ring
    have hx_sol : ODE.IsGlobalForwardODESol V D x₀ x := by
      refine ⟨?_, fun _ _ ↦ trivial, fun t ht ↦ ?_⟩
      · rw [hx_nonneg 0 le_rfl]
        simp [f]
      · rw [hx_nonneg t ht]
        refine (hf_deriv t ht).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hx_nonneg t ht)
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact hx_nonneg s hs
    refine ⟨x, ⟨hx_sol, hx_neg⟩, ?_⟩
    rintro y ⟨hy_sol, hy_neg⟩
    ext t
    rcases lt_or_ge t 0 with ht | ht
    · rw [hy_neg t ht, hx_neg t ht]
    · rw [hx_nonneg t ht]
      rcases eq_or_ne x₀ 0 with rfl | hx₀
      · have hy2_deriv : ∀ s > (0 : ℝ), HasDerivAt (fun u ↦ y u ^ 2) (-2 * y s ^ 4) s := by
          intro s hs
          have hmul := (hy_sol.hasDerivAt hs).mul (hy_sol.hasDerivAt hs)
          convert hmul using 1
          · ext u; simp [sq]
          · dsimp only [V]; ring
        have hcont_y2 : ContinuousOn (fun u ↦ y u ^ 2) (Set.Icc 0 t) :=
          (hy_sol.continuousOn.mono Icc_subset_Ici_self).pow 2
        have hcont_d : ContinuousOn (fun u ↦ -2 * y u ^ 4) (Set.Icc 0 t) :=
          continuousOn_const.mul ((hy_sol.continuousOn.mono Icc_subset_Ici_self).pow 4)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont_y2
          (fun s hs ↦ hy2_deriv s hs.1) (hcont_d.intervalIntegrable_of_Icc ht)
        have hint_le : ∫ s in (0 : ℝ)..t, (-2 * y s ^ 4) ≤ ∫ _ in (0 : ℝ)..t, (0 : ℝ) :=
          intervalIntegral.integral_mono_on ht (hcont_d.intervalIntegrable_of_Icc ht)
            intervalIntegrable_const fun s _ ↦ by
              have : 0 ≤ 2 * y s ^ 4 := by positivity
              linarith
        rw [hy_sol.apply_zero] at hftc
        rw [intervalIntegral.integral_zero] at hint_le
        have hy0 : y t ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
        simp [f, sq_eq_zero_iff.mp hy0]
      · let q : ℝ → ℝ := fun s ↦ (y s ^ 2)⁻¹ - 2 * s
        have hq_deriv : ∀ s > (0 : ℝ), y s ≠ 0 → HasDerivAt q 0 s := by
          intro s hs hys
          have hy2 : HasDerivAt (fun u ↦ y u ^ 2) (-2 * y s ^ 4) s := by
            have hmul := (hy_sol.hasDerivAt hs).mul (hy_sol.hasDerivAt hs)
            convert hmul using 1
            · ext u; simp [sq]
            · dsimp only [V]; ring
          have hinv := (hy2.inv (pow_ne_zero 2 hys)).sub ((hasDerivAt_id s).const_mul 2)
          dsimp only [q]
          convert hinv using 1
          · ext u; simp
          · field_simp [hys]; ring
        have hq_const : ∀ r ≥ (0 : ℝ), (∀ u ∈ Set.Icc 0 r, y u ≠ 0) → q r = q 0 := by
          intro r hr hne_r
          have hcont_q : ContinuousOn q (Set.Icc 0 r) :=
            ((hy_sol.continuousOn.mono Icc_subset_Ici_self).pow 2).inv₀
              (fun u hu ↦ pow_ne_zero 2 (hne_r u hu)) |>.sub
              (continuous_const.mul continuous_id).continuousOn
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hcont_q
            (fun u hu ↦ hq_deriv u hu.1 (hne_r u (Ioo_subset_Icc_self hu)))
            intervalIntegrable_const
          rw [intervalIntegral.integral_zero] at hftc
          linarith
        have hy_ne : ∀ s ≥ (0 : ℝ), y s ≠ 0 := by
          intro s hs hys0
          let Z : Set ℝ := Set.Icc (0 : ℝ) s ∩ y ⁻¹' {(0 : ℝ)}
          have hZ_closed : IsClosed Z :=
            (hy_sol.continuousOn.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
              isClosed_Icc isClosed_singleton
          have hZ_comp : IsCompact Z :=
            isCompact_Icc.of_isClosed_subset hZ_closed Set.inter_subset_left
          have hZ_ne : Z.Nonempty := ⟨s, ⟨right_mem_Icc.mpr hs, hys0⟩⟩
          let b : ℝ := sInf Z
          have hb_mem : b ∈ Z := hZ_comp.sInf_mem hZ_ne
          have hb_pos : 0 < b := by
            rcases eq_or_lt_of_le hb_mem.1.1 with hb0 | hpos
            · exfalso
              have hyb : y b = 0 := hb_mem.2
              rw [← hb0, hy_sol.apply_zero] at hyb
              exact hx₀ hyb
            · exact hpos
          have hne_before : ∀ u ∈ Set.Ico (0 : ℝ) b, y u ≠ 0 := by
            intro u hu hyu0
            have hu_mem : u ∈ Z := ⟨⟨hu.1, hu.2.le.trans hb_mem.1.2⟩, hyu0⟩
            have hle := csInf_le ⟨(0 : ℝ), fun w (hw : w ∈ Z) ↦ hw.1.1⟩ hu_mem
            linarith [hu.2]
          have hrel_before : ∀ r ∈ Set.Ioo (0 : ℝ) b, (1 + 2 * x₀ ^ 2 * r) * y r ^ 2 = x₀ ^ 2 := by
            intro r hr
            have hqr := hq_const r hr.1.le fun u hu ↦ hne_before u ⟨hu.1, hu.2.trans_lt hr.2⟩
            dsimp only [q] at hqr
            rw [mul_zero, sub_zero, hy_sol.apply_zero] at hqr
            have hyr : y r ≠ 0 := hne_before r ⟨hr.1.le, hr.2⟩
            have hyr2 : y r ^ 2 ≠ 0 := pow_ne_zero 2 hyr
            have hx02 : x₀ ^ 2 ≠ 0 := pow_ne_zero 2 hx₀
            have hqr' : ((y r ^ 2)⁻¹ * y r ^ 2) * x₀ ^ 2 - 2 * r * x₀ ^ 2 * y r ^ 2 =
                ((x₀ ^ 2)⁻¹ * x₀ ^ 2) * y r ^ 2 := by
              linear_combination (x₀ ^ 2 * y r ^ 2) * hqr
            rw [inv_mul_cancel₀ hyr2, inv_mul_cancel₀ hx02] at hqr'
            linarith
          have hcont_rel : ContinuousOn (fun r ↦ (1 + 2 * x₀ ^ 2 * r) * y r ^ 2) (Set.Icc 0 b) :=
            ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn).mul
              ((hy_sol.continuousOn.mono Icc_subset_Ici_self).pow 2)
          have ht_lim : Tendsto (fun r ↦ (1 + 2 * x₀ ^ 2 * r) * y r ^ 2) (𝓝[<] b)
              (𝓝 ((1 + 2 * x₀ ^ 2 * b) * y b ^ 2)) := by
            have ht0 : Tendsto (fun r ↦ (1 + 2 * x₀ ^ 2 * r) * y r ^ 2) (𝓝[Set.Ioo 0 b] b)
                (𝓝 ((1 + 2 * x₀ ^ 2 * b) * y b ^ 2)) :=
              ((hcont_rel b (right_mem_Icc.mpr hb_pos.le)).tendsto).mono_left
                (nhdsWithin_mono b fun r (hr : r ∈ Set.Ioo 0 b) ↦ ⟨hr.1.le, hr.2.le⟩)
            rwa [nhdsWithin_Ioo_eq_nhdsLT hb_pos] at ht0
          have hev : ∀ᶠ r in 𝓝[<] b, (1 + 2 * x₀ ^ 2 * r) * y r ^ 2 = x₀ ^ 2 := by
            filter_upwards [Ioo_mem_nhdsLT hb_pos] with r hr using hrel_before r hr
          have hlim_eq : (1 + 2 * x₀ ^ 2 * b) * y b ^ 2 = x₀ ^ 2 :=
            tendsto_nhds_unique ht_lim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
          have hyb : y b = 0 := hb_mem.2
          rw [hyb] at hlim_eq
          have hzero : 0 = x₀ ^ 2 := by linarith
          exact hx₀ (sq_eq_zero_iff.mp hzero.symm)
        have hqt := hq_const t ht fun u hu ↦ hy_ne u hu.1
        dsimp only [q] at hqt
        rw [mul_zero, sub_zero, hy_sol.apply_zero] at hqt
        have hpos : 0 < 1 + 2 * x₀ ^ 2 * t := hden_pos t ht
        have hyt2 : y t ^ 2 ≠ 0 := pow_ne_zero 2 (hy_ne t ht)
        have hx02 : x₀ ^ 2 ≠ 0 := pow_ne_zero 2 hx₀
        have hy_rel : (1 + 2 * x₀ ^ 2 * t) * y t ^ 2 = x₀ ^ 2 := by
          have hqt' : ((y t ^ 2)⁻¹ * y t ^ 2) * x₀ ^ 2 - 2 * t * x₀ ^ 2 * y t ^ 2 =
              ((x₀ ^ 2)⁻¹ * x₀ ^ 2) * y t ^ 2 := by
            linear_combination (x₀ ^ 2 * y t ^ 2) * hqt
          rw [inv_mul_cancel₀ hyt2, inv_mul_cancel₀ hx02] at hqt'
          linarith
        have hy_sq : y t ^ 2 = f t ^ 2 := by
          dsimp only [f]
          rw [div_pow, Real.sq_sqrt hpos.le]
          exact eq_div_of_mul_eq hpos.ne' (by linarith)
        have hsign : ∀ s ∈ Set.Icc 0 t, 0 < x₀ * y s := by
          intro s hs
          by_contra hnot_pos
          push Not at hnot_pos
          have h0_pos : 0 < (fun u ↦ x₀ * y u) 0 := by
            dsimp only
            rw [hy_sol.apply_zero]
            exact mul_self_pos.mpr hx₀
          have hcont_prod : ContinuousOn (fun u ↦ x₀ * y u) (Set.Icc 0 s) :=
            continuousOn_const.mul (hy_sol.continuousOn.mono Icc_subset_Ici_self)
          obtain ⟨u, hu_Icc, hu0⟩ :=
            intermediate_value_Icc' hs.1 hcont_prod ⟨hnot_pos, h0_pos.le⟩
          rcases mul_eq_zero.mp hu0 with rfl | hyu0
          · exact hx₀ rfl
          · exact hy_ne u hu_Icc.1 hyu0
        have hxy_pos : 0 < x₀ * y t := hsign t (right_mem_Icc.mpr ht)
        have hxf_pos : 0 < x₀ * f t := by
          dsimp only [f]
          rw [← mul_div_assoc]
          exact div_pos (mul_self_pos.mpr hx₀) (Real.sqrt_pos.mpr hpos)
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with h_eq | h_neg
        · exact h_eq
        · exfalso
          rw [h_neg] at hxy_pos
          nlinarith
  have hnot_glob : ¬ HasUniqueGlobalODESol V D := by
    intro hglob
    obtain ⟨x, ⟨hx0, hx⟩, _⟩ := hasUniqueGlobalODESol_iff.mp hglob 1 trivial
    have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun u ↦ (hx u).1.continuousAt
    let q : ℝ → ℝ := fun t ↦ (x t ^ 2)⁻¹ - 2 * t
    have hq_deriv : ∀ t : ℝ, x t ≠ 0 → HasDerivAt q 0 t := by
      intro t hxt
      have hx2 : HasDerivAt (fun s ↦ x s ^ 2) (-2 * x t ^ 4) t := by
        have hmul := (hx t).1.mul (hx t).1
        convert hmul using 1
        · ext s; simp [sq]
        · dsimp only [V]; ring
      have hinv := (hx2.inv (pow_ne_zero 2 hxt)).sub ((hasDerivAt_id t).const_mul 2)
      dsimp only [q]
      convert hinv using 1
      · ext s; simp
      · field_simp [hxt]; ring
    have hq_const : ∀ r ≤ (0 : ℝ), (∀ u ∈ Set.Icc r 0, x u ≠ 0) → q 0 = q r := by
      intro r hr hne_r
      have hcont_q : ContinuousOn q (Set.Icc r 0) :=
        ((hx_cont.continuousOn).pow 2).inv₀
          (fun u hu ↦ pow_ne_zero 2 (hne_r u hu)) |>.sub
          (continuous_const.mul continuous_id).continuousOn
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hcont_q
        (fun u hu ↦ hq_deriv u (hne_r u (Ioo_subset_Icc_self hu)))
        intervalIntegrable_const
      rw [intervalIntegral.integral_zero] at hftc
      linarith
    let Z : Set ℝ := Set.Icc (-1 / 2 : ℝ) 0 ∩ x ⁻¹' {(0 : ℝ)}
    have hZ_closed : IsClosed Z :=
      hx_cont.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hZ_comp : IsCompact Z :=
      isCompact_Icc.of_isClosed_subset hZ_closed Set.inter_subset_left
    by_cases hZ_ne : Z.Nonempty
    · let b : ℝ := sSup Z
      have hb_mem : b ∈ Z := hZ_comp.sSup_mem hZ_ne
      have hb_neg : b < 0 := by
        rcases eq_or_lt_of_le hb_mem.1.2 with hb0 | hneg
        · exfalso
          have hxb : x b = 0 := hb_mem.2
          rw [hb0, hx0] at hxb
          norm_num at hxb
        · exact hneg
      have hne_after : ∀ u ∈ Set.Ioc b 0, x u ≠ 0 := by
        intro u hu hxu0
        have hu_mem : u ∈ Z := ⟨⟨hb_mem.1.1.trans hu.1.le, hu.2⟩, hxu0⟩
        have hle := le_csSup ⟨(0 : ℝ), fun w (hw : w ∈ Z) ↦ hw.1.2⟩ hu_mem
        linarith [hu.1]
      have hrel_after : ∀ r ∈ Set.Ioo b 0, (1 + 2 * r) * x r ^ 2 = 1 := by
        intro r hr
        have hqr := hq_const r hr.2.le fun u hu ↦ hne_after u ⟨hr.1.trans_le hu.1, hu.2⟩
        dsimp only [q] at hqr
        rw [hx0, one_pow, inv_one, mul_zero, sub_zero] at hqr
        have hxr : x r ≠ 0 := hne_after r ⟨hr.1, hr.2.le⟩
        have hxr2 : x r ^ 2 ≠ 0 := pow_ne_zero 2 hxr
        have hqr' : 1 * x r ^ 2 = ((x r ^ 2)⁻¹ - 2 * r) * x r ^ 2 := by
          linear_combination x r ^ 2 * hqr
        rw [sub_mul, inv_mul_cancel₀ hxr2] at hqr'
        linarith
      have hcont_rel : ContinuousOn (fun r ↦ (1 + 2 * r) * x r ^ 2) (Set.Icc b 0) :=
        ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn).mul
          (hx_cont.continuousOn.pow 2)
      have ht_lim : Tendsto (fun r ↦ (1 + 2 * r) * x r ^ 2) (𝓝[>] b)
          (𝓝 ((1 + 2 * b) * x b ^ 2)) := by
        have ht0 : Tendsto (fun r ↦ (1 + 2 * r) * x r ^ 2) (𝓝[Set.Ioo b 0] b)
            (𝓝 ((1 + 2 * b) * x b ^ 2)) :=
          ((hcont_rel b (left_mem_Icc.mpr hb_neg.le)).tendsto).mono_left
            (nhdsWithin_mono b fun r (hr : r ∈ Set.Ioo b 0) ↦ ⟨hr.1.le, hr.2.le⟩)
        rwa [nhdsWithin_Ioo_eq_nhdsGT hb_neg] at ht0
      have hev : ∀ᶠ r in 𝓝[>] b, (1 + 2 * r) * x r ^ 2 = 1 := by
        filter_upwards [Ioo_mem_nhdsGT hb_neg] with r hr using hrel_after r hr
      have hlim_eq : (1 + 2 * b) * x b ^ 2 = 1 :=
        tendsto_nhds_unique ht_lim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
      have hxb : x b = 0 := hb_mem.2
      rw [hxb] at hlim_eq
      norm_num at hlim_eq
    · rw [Set.not_nonempty_iff_eq_empty] at hZ_ne
      have hne_all : ∀ u ∈ Set.Icc (-1 / 2 : ℝ) 0, x u ≠ 0 := by
        intro u hu hxu0
        have hu_mem : u ∈ Z := ⟨hu, hxu0⟩
        rw [hZ_ne] at hu_mem
        exact hu_mem
      have hq_half := hq_const (-1 / 2) (by norm_num) hne_all
      dsimp only [q] at hq_half
      rw [hx0, one_pow, inv_one, mul_zero, sub_zero] at hq_half
      have hxh : x (-1 / 2) ≠ 0 := hne_all (-1 / 2) ⟨le_rfl, by norm_num⟩
      have hxh2 : x (-1 / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hxh
      have hq_half' : 1 * x (-1 / 2) ^ 2 =
          ((x (-1 / 2) ^ 2)⁻¹ - 2 * (-1 / 2)) * x (-1 / 2) ^ 2 := by
        linear_combination x (-1 / 2) ^ 2 * hq_half
      rw [sub_mul, inv_mul_cancel₀ hxh2] at hq_half'
      linarith
  let L : ℝ → ℝ := fun x ↦ x ^ 2
  let L' : ℝ → ℝ →L[ℝ] ℝ := fun x ↦ (2 * x) • ContinuousLinearMap.id ℝ ℝ
  have hstab : ODE.IsSetAsympStableOn V D ({0} : Set ℝ) := by
    refine isSetAsympStableOn_of_fderiv_neg hD hV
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
      have hpow : 0 < x ^ 4 := by positivity
      have heval : L' x (V x) = -(2 * x ^ 4) := by
        simp only [L', V, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        ring
      linarith
  exact ⟨V, D, hD, hV, hfwd, hnot_glob, hstab⟩

end ForwardODEAsymptoticStability

end Papers.arxiv_2412_07100
