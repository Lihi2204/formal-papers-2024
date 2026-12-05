module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa M. Bednarczuk, Giovanni Bruccola,
   Jean-Christophe Pesquet, Krzysztof Rutkowski, "Outer Approximation Scheme for Weakly Convex
   Constrained Optimization Problems", arXiv:2409.14895, https://arxiv.org/abs/2409.14895v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2409_14895.CuttingSpheres
public import Papers.arxiv_2409_14895.OuterApproximation

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Global Error Bounds for Weakly Convex Constraint Systems

Formalizes Section 6.2 of `CopyWeakConv.tex`: the global error
bound property, the convexified feasible set, the Lewis–Pang global error bound via Hahn–Banach
separation under standard Lean axioms, and an explicit counterexample and repair for the
violated-index specialization.

## Main declarations

* `maxPosViolation`, `HasGlobalErrorBound`, `convexifiedFeasibleSet`,
  `convexifiedFeasibleSet_subset_feasibleSet`,
  `infDist_feasibleSet_le_infDist_convexifiedFeasibleSet`:
  global error bound and convexified feasible set inclusion .
* `lewis_pang_error_bound`, `lewis_pang_error_bound_real`,
  `hasGlobalErrorBound_quadTilt_of_lewis_pang`:
  Proposition  (direct Hahn–Banach proof under standard Lean axioms)
  and its `HasGlobalErrorBound` corollary.
* `error_bound_all_constraints_repair`, `counterexample_error_bound_violated_only`:
  sharp all-constraints repair and explicit counterexample to restricting the maximum to
  `i ∈ I(x_k)` at `CopyWeakConv.tex:1493-1499`.

## Source correspondence

Formalizes Section 6.2 of `CopyWeakConv.tex` (`arXiv:2409.14895v1`):
global error bound , inclusion , Proposition
 (L1433–1491), and consequence L1493–1500.

## Formalization notes

* At `CopyWeakConv.tex:1493-1499`, restricting the error-bound maximum to `i ∈ I(x_k)` omits
  satisfied constraints with `f_i(x_k) + (ρ_i / 2) ‖x_k‖^2 > 0` and fails for the constant `τ`
  from  (`counterexample_error_bound_violated_only`). Taking the
  maximum over all `i ∈ I` gives the valid bound `error_bound_all_constraints_repair`.
-/

public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2409_14895

/-! ### Section 6.2: Global Error Bounds and Proposition  -/

section GlobalErrorBound

variable {E : Type*}

private lemma ereal_coe_max (a b : ℝ) :
    ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.mpr h)]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.mpr h)]

/-- Maximum positive constraint violation `max_{i ∈ ι} (f_i(x))_+` in `EReal`. -/
def maxPosViolation {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → E → EReal) (x : E) : EReal :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ max (0 : EReal) (f i x))

theorem maxPosViolation_def {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → E → EReal) (x : E) :
    maxPosViolation f x =
      Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ max (0 : EReal) (f i x)) := by rfl

theorem maxPosViolation_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → E → EReal) (x : E) :
    (0 : EReal) ≤ maxPosViolation f x := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact le_trans (le_max_left 0 (f i₀ x))
    (Finset.le_sup' (fun i : ι ↦ max (0 : EReal) (f i x)) (Finset.mem_univ i₀))

/-- Global error bound property (equation ): the feasible set
`feasibleSet f` is nonempty and there exists `τ > 0` such that
`dist(x, A) ≤ τ * max_{i ∈ ι} (f_i(x))_+` for all `x ∈ E`. -/
def HasGlobalErrorBound [PseudoMetricSpace E] {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → E → EReal) : Prop :=
  (feasibleSet f).Nonempty ∧ ∃ τ : ℝ, 0 < τ ∧ ∀ x : E,
    ((Metric.infDist x (feasibleSet f) : ℝ) : EReal) ≤ (τ : EReal) * maxPosViolation f x

theorem hasGlobalErrorBound_iff [PseudoMetricSpace E] {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → E → EReal} :
    HasGlobalErrorBound f ↔
      (feasibleSet f).Nonempty ∧ ∃ τ : ℝ, 0 < τ ∧ ∀ x : E,
        ((Metric.infDist x (feasibleSet f) : ℝ) : EReal) ≤
          (τ : EReal) * maxPosViolation f x := Iff.rfl

/-- A constraint system enjoying the global error bound property has a nonempty feasible set. -/
theorem HasGlobalErrorBound.nonempty_feasibleSet [PseudoMetricSpace E] {ι : Type*}
    [Fintype ι] [Nonempty ι] {f : ι → E → EReal} (h : HasGlobalErrorBound f) :
    (feasibleSet f).Nonempty :=
  h.1

example : ¬ HasGlobalErrorBound (fun (_ : Unit) (_ : ℝ) ↦ (1 : EReal)) := by
  rintro ⟨⟨x, hx⟩, _⟩
  have h1 : ((1 : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) := mem_feasibleSet_iff.mp hx ()
  rw [EReal.coe_le_coe_iff] at h1
  norm_num at h1

/-- Convexified feasible set `\widetilde{A} = {x | ∀ i, f_i(x) + (ρ_i / 2) ‖x‖^2 ≤ 0}`. -/
def convexifiedFeasibleSet [NormedAddCommGroup E] {ι : Type*} (ρ : ι → ℝ)
    (f : ι → E → EReal) : Set E := {x : E | ∀ i : ι, quadTilt (ρ i / 2) (f i) x ≤ 0}

theorem convexifiedFeasibleSet_def [NormedAddCommGroup E] {ι : Type*} (ρ : ι → ℝ)
    (f : ι → E → EReal) :
    convexifiedFeasibleSet ρ f = {x : E | ∀ i : ι, quadTilt (ρ i / 2) (f i) x ≤ 0} := by rfl

@[simp]
theorem mem_convexifiedFeasibleSet_iff [NormedAddCommGroup E] {ι : Type*} {ρ : ι → ℝ}
    {f : ι → E → EReal} {x : E} :
    x ∈ convexifiedFeasibleSet ρ f ↔ ∀ i : ι, quadTilt (ρ i / 2) (f i) x ≤ 0 := Iff.rfl

/-- Inclusion : when `ρ i ≥ 0` for all `i`, `\widetilde{A} ⊆ A`. -/
theorem convexifiedFeasibleSet_subset_feasibleSet [NormedAddCommGroup E] {ι : Type*} {ρ : ι → ℝ}
    {f : ι → E → EReal} (hρ : ∀ i : ι, 0 ≤ ρ i) :
    convexifiedFeasibleSet ρ f ⊆ feasibleSet f := fun x hx ↦ by
  rw [mem_feasibleSet_iff]; intro i
  have hle : quadTilt (ρ i / 2) (f i) x ≤ 0 := hx i
  rw [quadTilt_apply] at hle
  have hq : (0 : EReal) ≤ (((ρ i / 2) * ‖x‖ ^ 2 : ℝ) : EReal) := by
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact mul_nonneg (div_nonneg (hρ i) (by norm_num)) (sq_nonneg _)
  exact le_trans (by simpa using add_le_add_right hq (f i x)) hle

/-- Distance comparison induced by `\widetilde{A} ⊆ A`:
`dist(x, A) ≤ dist(x, \widetilde{A})` whenever `\widetilde{A}` is nonempty and `ρ i ≥ 0`. -/
theorem infDist_feasibleSet_le_infDist_convexifiedFeasibleSet [NormedAddCommGroup E] {ι : Type*}
    {ρ : ι → ℝ} {f : ι → E → EReal} (hρ : ∀ i : ι, 0 ≤ ρ i)
    (hne : (convexifiedFeasibleSet ρ f).Nonempty) (x : E) :
    Metric.infDist x (feasibleSet f) ≤ Metric.infDist x (convexifiedFeasibleSet ρ f) :=
  Metric.infDist_le_infDist_of_subset (convexifiedFeasibleSet_subset_feasibleSet hρ) hne

theorem isClosed_convexifiedFeasibleSet [NormedAddCommGroup E] {ι : Type*} {ρ : ι → ℝ}
    {f : ι → E → EReal} (hbot : ∀ i : ι, ∀ x : E, f i x ≠ ⊥)
    (hlsc : ∀ i : ι, LowerSemicontinuous (f i)) : IsClosed (convexifiedFeasibleSet ρ f) := by
  rw [show convexifiedFeasibleSet ρ f =
    ⋂ i : ι, {x : E | quadTilt (ρ i / 2) (f i) x ≤ (0 : EReal)} by
      ext x; simp [convexifiedFeasibleSet_def]]
  exact isClosed_iInter fun i ↦
    (lowerSemicontinuous_quadTilt (hbot i) (hlsc i)).isClosed_preimage (0 : EReal)

theorem convex_convexifiedFeasibleSet [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}
    {ρ : ι → ℝ} {f : ι → E → EReal} (hwc : ∀ i : ι, IsWeaklyConvexEReal (ρ i) (f i)) :
    Convex ℝ (convexifiedFeasibleSet ρ f) := fun x hx y hy a b ha hb hab i ↦ by
  simpa only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
    smul_zero, add_zero, EReal.coe_zero] using
    (isWeaklyConvexEReal_iff.mp (hwc i))
      (show (x, (0 : ℝ)) ∈ {p : E × ℝ | quadTilt (ρ i / 2) (f i) p.1 ≤ p.2} by
        simpa only [Set.mem_ofPred_eq, EReal.coe_zero] using hx i)
      (show (y, (0 : ℝ)) ∈ {p : E × ℝ | quadTilt (ρ i / 2) (f i) p.1 ≤ p.2} by
        simpa only [Set.mem_ofPred_eq, EReal.coe_zero] using hy i) ha hb hab

private lemma infDist_eq_norm_sub_of_isMinOn_quadObj [NormedAddCommGroup E]
    {S : Set E} {x xBar : E} (hxBar : xBar ∈ S) (hmin : IsMinOn (quadObj x) S xBar) :
    Metric.infDist x S = ‖x - xBar‖ := by
  refine le_antisymm ?_ ((Metric.le_infDist ⟨xBar, hxBar⟩).mpr fun y hy ↦ ?_)
  · rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hxBar
  · have hq : quadObj x xBar ≤ quadObj x y := hmin hy
    rw [quadObj_apply, quadObj_apply] at hq
    have hle : ‖xBar - x‖ ≤ ‖y - x‖ := by
      nlinarith [norm_nonneg (xBar - x), norm_nonneg (y - x)]
    rw [norm_sub_rev xBar x, norm_sub_rev y x] at hle
    rwa [dist_eq_norm]

private lemma mem_frontier_of_isMinOn_quadObj [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {x xBar : E} (hx : x ∉ S) (hxBar : xBar ∈ S)
    (hmin : IsMinOn (quadObj x) S xBar) : xBar ∈ frontier S := by
  refine ⟨subset_closure hxBar, fun hint ↦ ?_⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior xBar hint
  have hdist_pos : 0 < ‖x - xBar‖ := by
    rw [norm_pos_iff, sub_ne_zero]; intro heq; exact hx (heq ▸ hxBar)
  let t : ℝ := min (1 / 2) (r / (2 * ‖x - xBar‖))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr_pos (by positivity))
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let y : E := xBar + t • (x - xBar)
  have hy_ball : y ∈ Metric.ball xBar r := by
    rw [Metric.mem_ball, dist_eq_norm, show y - xBar = t • (x - xBar) by simp [y],
      norm_smul, Real.norm_of_nonneg ht_pos.le]
    have h1 := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (r / (2 * ‖x - xBar‖)))
      hdist_pos.le
    have h2 : r / (2 * ‖x - xBar‖) * ‖x - xBar‖ = r / 2 := by field_simp [hdist_pos.ne']
    linarith
  have hy_norm : ‖y - x‖ = (1 - t) * ‖x - xBar‖ := by
    have heq : y - x = (1 - t) • (xBar - x) := by
      dsimp only [y]; rw [sub_smul, one_smul, smul_sub, smul_sub]; abel
    rw [heq, norm_smul, Real.norm_of_nonneg (by linarith), norm_sub_rev]
  have hmin_y : quadObj x xBar ≤ quadObj x y := hmin (interior_subset (hr_sub hy_ball))
  rw [quadObj_apply, quadObj_apply, hy_norm, norm_sub_rev] at hmin_y
  have h1 : (1 - t) ^ 2 < 1 := by nlinarith
  have h2 : 0 < ‖x - xBar‖ ^ 2 := sq_pos_of_pos hdist_pos
  nlinarith

private lemma maxPosViolation_eq_coe_of_finite {ι : Type*} [Fintype ι] [Nonempty ι]
    {g : ι → E → EReal} {x : E} (hbot : ∀ i : ι, g i x ≠ ⊥) (htop : ∀ i : ι, g i x ≠ ⊤) :
    maxPosViolation g x =
      ((Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ max 0 (g i x).toReal) : ℝ) : EReal) := by
  obtain ⟨i₀, hi₀, hsup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : ι ↦ max 0 (g j x).toReal)
  refine le_antisymm ?_ ?_
  · rw [maxPosViolation_def, Finset.sup'_le_iff]
    intro i hi
    have heq_i : max (0 : EReal) (g i x) = ((max 0 (g i x).toReal : ℝ) : EReal) := by
      rw [ereal_coe_max, EReal.coe_zero, EReal.coe_toReal (htop i) (hbot i)]
    rw [heq_i, EReal.coe_le_coe_iff]
    exact Finset.le_sup' (fun j : ι ↦ max 0 (g j x).toReal) hi
  · rw [hsup]
    have heq_i : ((max 0 (g i₀ x).toReal : ℝ) : EReal) = max (0 : EReal) (g i₀ x) := by
      rw [ereal_coe_max, EReal.coe_zero, EReal.coe_toReal (htop i₀) (hbot i₀)]
    rw [heq_i, maxPosViolation_def]
    exact Finset.le_sup' (fun j : ι ↦ max (0 : EReal) (g j x)) hi₀

/-- Proposition  (`CopyWeakConv.tex:1475-1491`, proved directly via
Hahn–Banach separation under standard Lean axioms): if `int \widetilde{A} = {x | ∀ i, f̃_i(x) < 0}`
is nonempty and satisfies the boundary regularity condition  with
constant `κ > 0`, then for `τ = κ > 0` and every `x ∈ E`,
`dist(x, A) ≤ dist(x, \widetilde{A}) ≤ τ * max_i (f̃_i(x))_+`. -/
theorem lewis_pang_error_bound [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [Nonempty ι]
    {ρ : ι → ℝ} {f : ι → E → EReal} {κ : ℝ}
    (hρ : ∀ i : ι, 0 ≤ ρ i) (hprop : ∀ i : ι, IsProperEReal (f i))
    (hlsc : ∀ i : ι, LowerSemicontinuous (f i)) (hwc : ∀ i : ι, IsWeaklyConvexEReal (ρ i) (f i))
    (hint_eq : interior (convexifiedFeasibleSet ρ f) =
      {x : E | ∀ i : ι, quadTilt (ρ i / 2) (f i) x < 0})
    (hint_ne : (interior (convexifiedFeasibleSet ρ f)).Nonempty) (hκ : 0 < κ)
    (hbd : ∀ xBar ∈ frontier (convexifiedFeasibleSet ρ f),
      ∃ aBar ∈ interior (convexifiedFeasibleSet ρ f),
        ‖xBar - aBar‖ /
          Finset.univ.inf' Finset.univ_nonempty
            (fun i : ι ↦ -(quadTilt (ρ i / 2) (f i) aBar).toReal) ≤ κ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ x : E,
      ((Metric.infDist x (feasibleSet f) : ℝ) : EReal) ≤
        ((Metric.infDist x (convexifiedFeasibleSet ρ f) : ℝ) : EReal) ∧
      ((Metric.infDist x (convexifiedFeasibleSet ρ f) : ℝ) : EReal) ≤
        (τ : EReal) * maxPosViolation (fun i ↦ quadTilt (ρ i / 2) (f i)) x := by
  let fTilde : ι → E → EReal := fun i ↦ quadTilt (ρ i / 2) (f i)
  let ATilde : Set E := convexifiedFeasibleSet ρ f
  have hATilde_ne : ATilde.Nonempty := hint_ne.mono interior_subset
  have hATilde_closed : IsClosed ATilde :=
    isClosed_convexifiedFeasibleSet (fun i ↦ (hprop i).ne_bot) hlsc
  refine ⟨κ, hκ, fun x ↦ ⟨EReal.coe_le_coe_iff.mpr
    (infDist_feasibleSet_le_infDist_convexifiedFeasibleSet hρ hATilde_ne x), ?_⟩⟩
  by_cases hx_mem : x ∈ ATilde
  · rw [Metric.infDist_zero_of_mem hx_mem, EReal.coe_zero]
    exact mul_nonneg (EReal.coe_nonneg.mpr hκ.le) (maxPosViolation_nonneg fTilde x)
  · by_cases htop : ∃ i : ι, fTilde i x = ⊤
    · obtain ⟨i₀, hi₀⟩ := htop
      have hmax_top : maxPosViolation fTilde x = ⊤ := top_le_iff.mp <| by
        have hle := Finset.le_sup' (fun i : ι ↦ max (0 : EReal) (fTilde i x)) (Finset.mem_univ i₀)
        rwa [hi₀, max_top_right] at hle
      rw [hmax_top, EReal.coe_mul_top_of_pos hκ]; exact le_top
    · push Not at htop
      obtain ⟨xBar, hxBar_mem, hxBar_min⟩ :=
        exists_isMinOn_quadObj_of_isClosed x hATilde_closed hATilde_ne
      have hdist_eq := infDist_eq_norm_sub_of_isMinOn_quadObj hxBar_mem hxBar_min
      have hdist_pos : 0 < ‖x - xBar‖ := by
        rw [norm_pos_iff, sub_ne_zero]; intro heq; exact hx_mem (heq ▸ hxBar_mem)
      let K : Set (E × ℝ) := {p : E × ℝ | ∀ i : ι, fTilde i p.1 ≤ (p.2 : EReal)}
      have hK_conv : Convex ℝ K := by
        rw [show K = ⋂ i : ι, {p : E × ℝ | fTilde i p.1 ≤ (p.2 : EReal)} by ext p; simp [K]]
        exact convex_iInter fun i ↦ isWeaklyConvexEReal_iff.mp (hwc i)
      let U : Set (E × ℝ) := Metric.ball x ‖x - xBar‖ ×ˢ Set.Iio (0 : ℝ)
      have hdisj : Disjoint U K := Set.disjoint_left.mpr fun ⟨y, r⟩ ⟨hy_ball, hr_neg⟩ hyK ↦ by
        have hy_mem : y ∈ ATilde := fun i ↦
          le_trans (hyK i) (EReal.coe_nonpos.mpr (le_of_lt hr_neg))
        have hle : ‖x - xBar‖ ≤ dist x y := hdist_eq ▸ Metric.infDist_le_dist_of_mem hy_mem
        have hlt : dist y x < ‖x - xBar‖ := Metric.mem_ball.mp hy_ball
        rw [dist_comm] at hlt; linarith
      obtain ⟨L, c, hLU, hLK⟩ := geometric_hahn_banach_open
        ((convex_ball x ‖x - xBar‖).prod (convex_Iio 0))
        (Metric.isOpen_ball.prod isOpen_Iio) hK_conv hdisj
      let L₁ : StrongDual ℝ E := L.comp (ContinuousLinearMap.inl ℝ E ℝ)
      let α : ℝ := L (0, 1)
      have hL_split : ∀ (y : E) (r : ℝ), L (y, r) = L₁ y + r * α := fun y r ↦ by
        have hpair : (y, r) = (y, (0 : ℝ)) + r • ((0 : E), (1 : ℝ)) := by ext <;> simp
        rw [hpair, map_add, map_smul, smul_eq_mul]; rfl
      have hc_eq : c = L₁ xBar := le_antisymm
        (by
          have h := hLK (xBar, 0) (fun i ↦ by simpa only [EReal.coe_zero] using hxBar_mem i)
          rw [hL_split, zero_mul, add_zero] at h; exact h)
        (by
          have hclU : (xBar, (0 : ℝ)) ∈ closure U := by
            rw [closure_prod_eq, closure_ball x hdist_pos.ne', closure_Iio]
            exact ⟨by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev], le_rfl⟩
          have h : L (xBar, 0) ≤ c :=
            ((isClosed_le L.continuous continuous_const).closure_subset_iff.mpr
              fun p hp ↦ le_of_lt (hLU p hp)) hclU
          rw [hL_split, zero_mul, add_zero] at h; exact h)
      let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ max 0 (fTilde i x).toReal)
      have hM_nonneg : 0 ≤ M := by
        obtain ⟨i₀⟩ := ‹Nonempty ι›
        exact le_trans (le_max_left 0 _)
          (Finset.le_sup' (fun i : ι ↦ max 0 (fTilde i x).toReal) (Finset.mem_univ i₀))
      have hxM_memK : (x, M) ∈ K := fun i ↦ by
        rw [← EReal.coe_toReal (htop i) ((hprop i).quadTilt.ne_bot x), EReal.coe_le_coe_iff]
        exact le_trans (le_max_right 0 _)
          (Finset.le_sup' (fun j : ι ↦ max 0 (fTilde j x).toReal) (Finset.mem_univ i))
      have hα_pos : 0 < α := by
        have h1 := hLU (x, -1) ⟨Metric.mem_ball_self hdist_pos, by norm_num⟩
        have h2 := hLK (x, M) hxM_memK; rw [hL_split] at h1 h2; nlinarith
      let g : E := (InnerProductSpace.toDual ℝ E).symm (-(α⁻¹) • L₁)
      have hg_inner : ∀ y : E, L₁ y = -α * ⟪g, y⟫ := fun y ↦ by
        have happ := congrArg (fun f : StrongDual ℝ E ↦ f y)
          ((InnerProductSpace.toDual ℝ E).apply_symm_apply (-(α⁻¹) • L₁))
        change ⟪g, y⟫ = (-(α⁻¹) • L₁) y at happ; rw [smul_apply, smul_eq_mul] at happ
        rw [happ]; field_simp [hα_pos.ne']
      have hK_ineq : ∀ y : E, ∀ r : ℝ, (y, r) ∈ K → ⟪g, y - xBar⟫ ≤ r := fun y r hyr ↦ by
        have h := hLK (y, r) hyr
        rw [hL_split, hc_eq, hg_inner y, hg_inner xBar] at h; rw [inner_sub_right]; nlinarith
      have hU_ineq : ∀ y ∈ Metric.closedBall x ‖x - xBar‖, 0 ≤ ⟪g, y - xBar⟫ := by
        have hball : ∀ y ∈ Metric.ball x ‖x - xBar‖, 0 ≤ ⟪g, y - xBar⟫ := fun y hy ↦ by
          by_contra hneg; push Not at hneg; rw [inner_sub_right] at hneg
          let ε : ℝ := -(⟪g, y⟫ - ⟪g, xBar⟫) / 2
          have hε_pos : 0 < ε := by dsimp only [ε]; linarith
          have hlt := hLU (y, -ε) ⟨hy, show -ε < 0 by linarith⟩
          rw [hL_split, hc_eq, hg_inner y, hg_inner xBar] at hlt
          have hdiv : -(⟪g, y⟫ - ⟪g, xBar⟫) < ε := by nlinarith
          dsimp only [ε] at hdiv; linarith
        have hcl : IsClosed {y : E | (0 : ℝ) ≤ ⟪g, y - xBar⟫} :=
          isClosed_le continuous_const
            (continuous_const.inner (continuous_id.sub continuous_const))
        have hsub := hcl.closure_subset_iff.mpr hball
        rwa [closure_ball x hdist_pos.ne'] at hsub
      obtain ⟨aBar, haBar_int, haBar_bound⟩ :=
        hbd xBar (mem_frontier_of_isMinOn_quadObj hx_mem hxBar_mem hxBar_min)
      let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : ι ↦ -(fTilde i aBar).toReal)
      have hμ_pos : 0 < μ := by
        rw [Finset.lt_inf'_iff]; intro i _
        have hlt0 : fTilde i aBar < 0 := (hint_eq ▸ haBar_int) i
        have htoReal_neg : (fTilde i aBar).toReal < 0 := by
          rw [← EReal.coe_lt_coe_iff, EReal.coe_zero,
            EReal.coe_toReal (ne_top_of_lt hlt0) ((hprop i).quadTilt.ne_bot aBar)]
          exact hlt0
        linarith
      have haBar_memK : (aBar, -μ) ∈ K := fun i ↦ by
        have hlt0 : fTilde i aBar < 0 := (hint_eq ▸ haBar_int) i
        rw [← EReal.coe_toReal (ne_top_of_lt hlt0) ((hprop i).quadTilt.ne_bot aBar),
          EReal.coe_le_coe_iff]
        linarith [Finset.inf'_le (fun j : ι ↦ -(fTilde j aBar).toReal) (Finset.mem_univ i)]
      have hg_norm_lb : 1 ≤ ‖g‖ * κ := by
        have h1 := hK_ineq aBar (-μ) haBar_memK
        have h2 : μ ≤ ⟪g, xBar - aBar⟫ := by
          rw [show xBar - aBar = -(aBar - xBar) by abel, inner_neg_right]; linarith
        have hcs := real_inner_le_norm g (xBar - aBar)
        have hxa : ‖xBar - aBar‖ ≤ κ * μ := (div_le_iff₀ hμ_pos).mp haBar_bound
        have hmul : μ ≤ (‖g‖ * κ) * μ := by
          linarith [mul_le_mul_of_nonneg_left hxa (norm_nonneg g)]
        nlinarith
      have hg_pos : 0 < ‖g‖ := by
        by_contra h0
        rw [le_antisymm (not_lt.mp h0) (norm_nonneg g), zero_mul] at hg_norm_lb; linarith
      let y₀ : E := x - (‖x - xBar‖ / ‖g‖) • g
      have hinner_ge : ‖g‖ * ‖x - xBar‖ ≤ ⟪g, x - xBar⟫ := by
        have hy₀_mem : y₀ ∈ Metric.closedBall x ‖x - xBar‖ := by
          rw [Metric.mem_closedBall, dist_eq_norm,
            show y₀ - x = -((‖x - xBar‖ / ‖g‖) • g) by dsimp only [y₀]; abel,
            norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg hdist_pos.le hg_pos.le),
            div_mul_cancel₀ _ hg_pos.ne']
        have h0 := hU_ineq y₀ hy₀_mem
        rw [show y₀ - xBar = (x - xBar) - (‖x - xBar‖ / ‖g‖) • g by dsimp only [y₀]; abel,
          inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at h0
        have hcalc : (‖x - xBar‖ / ‖g‖) * ‖g‖ ^ 2 = ‖g‖ * ‖x - xBar‖ := by field_simp [hg_pos.ne']
        linarith
      rw [hdist_eq, maxPosViolation_eq_coe_of_finite (fun i ↦ (hprop i).quadTilt.ne_bot x) htop,
        ← EReal.coe_mul, EReal.coe_le_coe_iff]
      nlinarith [hK_ineq x M hxM_memK]

/-- Real-valued specialization of Proposition  at points `x` where all
constraint functions are finite (`f i x ≠ ⊤`). -/
theorem lewis_pang_error_bound_real [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [Nonempty ι] {ρ : ι → ℝ} {f : ι → E → EReal}
    {κ : ℝ} (hρ : ∀ i : ι, 0 ≤ ρ i) (hprop : ∀ i : ι, IsProperEReal (f i))
    (hlsc : ∀ i : ι, LowerSemicontinuous (f i)) (hwc : ∀ i : ι, IsWeaklyConvexEReal (ρ i) (f i))
    (hint_eq : interior (convexifiedFeasibleSet ρ f) =
      {x : E | ∀ i : ι, quadTilt (ρ i / 2) (f i) x < 0})
    (hint_ne : (interior (convexifiedFeasibleSet ρ f)).Nonempty) (hκ : 0 < κ)
    (hbd : ∀ xBar ∈ frontier (convexifiedFeasibleSet ρ f),
      ∃ aBar ∈ interior (convexifiedFeasibleSet ρ f), ‖xBar - aBar‖ /
        Finset.univ.inf' Finset.univ_nonempty
          (fun i : ι ↦ -(quadTilt (ρ i / 2) (f i) aBar).toReal) ≤ κ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ x : E, (∀ i : ι, f i x ≠ ⊤) →
      Metric.infDist x (feasibleSet f) ≤ Metric.infDist x (convexifiedFeasibleSet ρ f) ∧
      Metric.infDist x (convexifiedFeasibleSet ρ f) ≤ τ * Finset.univ.sup' Finset.univ_nonempty
        (fun i : ι ↦ max 0 (quadTilt (ρ i / 2) (f i) x).toReal) := by
  obtain ⟨τ, hτ, hbound⟩ := lewis_pang_error_bound hρ hprop hlsc hwc hint_eq hint_ne hκ hbd
  refine ⟨τ, hτ, fun x hfin ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hbound x
  rw [maxPosViolation_eq_coe_of_finite (fun i ↦ (hprop i).quadTilt.ne_bot x)
    (fun i ↦ quadTilt_ne_top_iff.mpr (hfin i)), ← EReal.coe_mul, EReal.coe_le_coe_iff] at h2
  exact ⟨EReal.coe_le_coe_iff.mp h1, h2⟩

/-- Corollary of Proposition : the convexified constraint system
`fun i ↦ quadTilt (ρ i / 2) (f i)` satisfies `HasGlobalErrorBound`. -/
theorem hasGlobalErrorBound_quadTilt_of_lewis_pang [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [Nonempty ι] {ρ : ι → ℝ} {f : ι → E → EReal}
    {κ : ℝ} (hρ : ∀ i : ι, 0 ≤ ρ i) (hprop : ∀ i : ι, IsProperEReal (f i))
    (hlsc : ∀ i : ι, LowerSemicontinuous (f i)) (hwc : ∀ i : ι, IsWeaklyConvexEReal (ρ i) (f i))
    (hint_eq : interior (convexifiedFeasibleSet ρ f) =
      {x : E | ∀ i : ι, quadTilt (ρ i / 2) (f i) x < 0})
    (hint_ne : (interior (convexifiedFeasibleSet ρ f)).Nonempty) (hκ : 0 < κ)
    (hbd : ∀ xBar ∈ frontier (convexifiedFeasibleSet ρ f),
      ∃ aBar ∈ interior (convexifiedFeasibleSet ρ f), ‖xBar - aBar‖ /
        Finset.univ.inf' Finset.univ_nonempty
          (fun i : ι ↦ -(quadTilt (ρ i / 2) (f i) aBar).toReal) ≤ κ) :
    HasGlobalErrorBound (fun i ↦ quadTilt (ρ i / 2) (f i)) := by
  obtain ⟨τ, hτ, hbound⟩ := lewis_pang_error_bound hρ hprop hlsc hwc hint_eq hint_ne hκ hbd
  have hfeas : feasibleSet (fun i ↦ quadTilt (ρ i / 2) (f i)) = convexifiedFeasibleSet ρ f := by
    ext x; simp [mem_feasibleSet_iff, mem_convexifiedFeasibleSet_iff]
  exact ⟨hfeas ▸ hint_ne.mono interior_subset, τ, hτ, fun x ↦ by rw [hfeas]; exact (hbound x).2⟩

/-- Sharp repair of the consequence at `CopyWeakConv.tex:1493-1499`: taking the maximum over all
constraints `i ∈ I` (instead of restricting to `i ∈ I(x)`) yields a valid upper bound on
`dist(x, A)` directly from Proposition . -/
theorem error_bound_all_constraints_repair [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [Nonempty ι] {ρ : ι → ℝ} {f : ι → E → EReal}
    {κ : ℝ} (hρ : ∀ i : ι, 0 ≤ ρ i) (hprop : ∀ i : ι, IsProperEReal (f i))
    (hlsc : ∀ i : ι, LowerSemicontinuous (f i)) (hwc : ∀ i : ι, IsWeaklyConvexEReal (ρ i) (f i))
    (hint_eq : interior (convexifiedFeasibleSet ρ f) =
      {x : E | ∀ i : ι, quadTilt (ρ i / 2) (f i) x < 0})
    (hint_ne : (interior (convexifiedFeasibleSet ρ f)).Nonempty) (hκ : 0 < κ)
    (hbd : ∀ xBar ∈ frontier (convexifiedFeasibleSet ρ f),
      ∃ aBar ∈ interior (convexifiedFeasibleSet ρ f), ‖xBar - aBar‖ /
        Finset.univ.inf' Finset.univ_nonempty
          (fun i : ι ↦ -(quadTilt (ρ i / 2) (f i) aBar).toReal) ≤ κ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ x : E, (∀ i : ι, f i x ≠ ⊤) →
      Metric.infDist x (feasibleSet f) ≤ τ * Finset.univ.sup' Finset.univ_nonempty
        (fun i : ι ↦ max 0 ((f i x).toReal + (ρ i / 2) * ‖x‖ ^ 2)) := by
  obtain ⟨τ, hτ, hbound⟩ := lewis_pang_error_bound_real hρ hprop hlsc hwc hint_eq hint_ne hκ hbd
  refine ⟨τ, hτ, fun x hfin ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hbound x hfin
  rw [show Finset.univ.sup' Finset.univ_nonempty
        (fun i : ι ↦ max 0 ((f i x).toReal + (ρ i / 2) * ‖x‖ ^ 2)) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : ι ↦ max 0 (quadTilt (ρ i / 2) (f i) x).toReal) by
    congr 1; ext i; rw [toReal_quadTilt (hfin i) ((hprop i).ne_bot x)]]
  exact le_trans h1 h2

/-! ### Counterexample to Violated-Index Restriction (`CopyWeakConv.tex:1493-1499`) -/

/-- Explicit counterexample to restricting the error-bound maximum to `i ∈ I(x_k)`
(`CopyWeakConv.tex:1498`): on `ℝ` with `ι = Fin 2`, `ρ = ![0, 4]`, `f₀(x) = (1/10)(x - 10)`, and
`f₁(x) = -x² - 1`, both constraints are finite everywhere, all hypotheses of Proposition
 and its conclusion  hold with
`κ = τ = 1`, `I(11) = {0}` is nonempty, and `dist(11, A) = 1`, yet
`1 * (f₀(11) + (ρ₀ / 2) ‖11‖²) = 1 / 10 < 1`. -/
theorem counterexample_error_bound_violated_only :
    ∃ (ρ : Fin 2 → ℝ) (f : Fin 2 → ℝ → EReal) (x₀ : ℝ),
      (∀ i : Fin 2, 0 ≤ ρ i) ∧ (∀ i : Fin 2, IsProperEReal (f i)) ∧
      (∀ i : Fin 2, ∀ x : ℝ, f i x ≠ ⊤ ∧ f i x ≠ ⊥) ∧
      (∀ i : Fin 2, LowerSemicontinuous (f i)) ∧ (∀ i : Fin 2, IsWeaklyConvexEReal (ρ i) (f i)) ∧
      interior (convexifiedFeasibleSet ρ f) =
        {x : ℝ | ∀ i : Fin 2, quadTilt (ρ i / 2) (f i) x < 0} ∧
      (interior (convexifiedFeasibleSet ρ f)).Nonempty ∧
      (∀ xBar ∈ frontier (convexifiedFeasibleSet ρ f),
        ∃ aBar ∈ interior (convexifiedFeasibleSet ρ f),
          ‖xBar - aBar‖ /
            Finset.univ.inf' Finset.univ_nonempty
              (fun i : Fin 2 ↦ -(quadTilt (ρ i / 2) (f i) aBar).toReal) ≤ (1 : ℝ)) ∧
      (∀ x : ℝ,
        ((Metric.infDist x (feasibleSet f) : ℝ) : EReal) ≤
          ((Metric.infDist x (convexifiedFeasibleSet ρ f) : ℝ) : EReal) ∧
        ((Metric.infDist x (convexifiedFeasibleSet ρ f) : ℝ) : EReal) ≤
          (1 : EReal) * maxPosViolation (fun i ↦ quadTilt (ρ i / 2) (f i)) x) ∧
      violatedSet f x₀ = {0} ∧ Metric.infDist x₀ (feasibleSet f) = 1 ∧
      ∀ i ∈ violatedSet f x₀,
        (1 : ℝ) * ((f i x₀).toReal + (ρ i / 2) * ‖x₀‖ ^ 2) <
          Metric.infDist x₀ (feasibleSet f) := by
  let ρ : Fin 2 → ℝ := ![0, 4]
  let f : Fin 2 → ℝ → EReal := ![fun x ↦ (((1 / 10 : ℝ) * (x - 10) : ℝ) : EReal),
    fun x ↦ ((-x ^ 2 - 1 : ℝ) : EReal)]
  have hρ : ∀ i : Fin 2, 0 ≤ ρ i := Fin.forall_fin_two.mpr ⟨by norm_num [ρ], by norm_num [ρ]⟩
  have hfin : ∀ i : Fin 2, ∀ x : ℝ, f i x ≠ ⊤ ∧ f i x ≠ ⊥ := Fin.forall_fin_two.mpr
    ⟨fun _ ↦ ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩,
     fun _ ↦ ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩⟩
  have hprop : ∀ i : Fin 2, IsProperEReal (f i) := Fin.forall_fin_two.mpr
    ⟨isProperEReal_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩,
     isProperEReal_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩⟩
  have hlsc : ∀ i : Fin 2, LowerSemicontinuous (f i) := Fin.forall_fin_two.mpr
    ⟨(continuous_coe_real_ereal.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).lowerSemicontinuous,
     (continuous_coe_real_ereal.comp
      ((continuous_id.pow 2).neg.sub continuous_const)).lowerSemicontinuous⟩
  have htilt0 : ∀ x : ℝ, quadTilt (ρ 0 / 2) (f 0) x = (((1 / 10 : ℝ) * (x - 10) : ℝ) : EReal) :=
    fun x ↦ by simp [ρ, f, quadTilt_apply]
  have htilt1 : ∀ x : ℝ, quadTilt (ρ 1 / 2) (f 1) x = ((x ^ 2 - 1 : ℝ) : EReal) := fun x ↦ by
    rw [quadTilt_apply]
    simp only [ρ, f, Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
    rw [← EReal.coe_add]; congr 1; ring
  have hwc : ∀ i : Fin 2, IsWeaklyConvexEReal (ρ i) (f i) := by
    rw [Fin.forall_fin_two]
    refine ⟨isWeaklyConvexEReal_iff.mpr ?_, isWeaklyConvexEReal_iff.mpr ?_⟩
    · rintro ⟨x, r⟩ hxr ⟨y, s⟩ hys a b ha hb hab
      change quadTilt (ρ 0 / 2) (f 0) x ≤ (r : EReal) at hxr
      change quadTilt (ρ 0 / 2) (f 0) y ≤ (s : EReal) at hys
      change quadTilt (ρ 0 / 2) (f 0) (a * x + b * y) ≤ ((a * r + b * s : ℝ) : EReal)
      rw [htilt0, EReal.coe_le_coe_iff] at hxr hys ⊢; nlinarith
    · rintro ⟨x, r⟩ hxr ⟨y, s⟩ hys a b ha hb hab
      change quadTilt (ρ 1 / 2) (f 1) x ≤ (r : EReal) at hxr
      change quadTilt (ρ 1 / 2) (f 1) y ≤ (s : EReal) at hys
      change quadTilt (ρ 1 / 2) (f 1) (a * x + b * y) ≤ ((a * r + b * s : ℝ) : EReal)
      rw [htilt1, EReal.coe_le_coe_iff] at hxr hys ⊢
      have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
        calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
            = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
          _ = a * b * (x - y) ^ 2 := by ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  have hATilde_eq : convexifiedFeasibleSet ρ f = Set.Icc (-1 : ℝ) 1 := by
    ext x
    simp only [mem_convexifiedFeasibleSet_iff, Fin.forall_fin_two, htilt0, htilt1,
      ← EReal.coe_zero, EReal.coe_le_coe_iff, Set.mem_Icc]
    exact ⟨fun ⟨_, h1⟩ ↦ abs_le.mp (by nlinarith [sq_abs x, abs_nonneg x]),
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by nlinarith⟩⟩
  have hA_eq : feasibleSet f = Set.Iic (10 : ℝ) := by
    ext x
    simp only [mem_feasibleSet_iff, Fin.forall_fin_two, f, Matrix.cons_val_zero,
      Matrix.cons_val_one, ← EReal.coe_zero, EReal.coe_le_coe_iff, Set.mem_Iic]
    exact ⟨fun h ↦ by linarith [h.1], fun hx ↦ ⟨by linarith, by nlinarith [sq_nonneg x]⟩⟩
  have hint_eq : interior (convexifiedFeasibleSet ρ f) =
      {x : ℝ | ∀ i : Fin 2, quadTilt (ρ i / 2) (f i) x < 0} := by
    rw [hATilde_eq, interior_Icc]; ext x
    simp only [Set.mem_Ioo, Set.mem_ofPred_eq, Fin.forall_fin_two, htilt0, htilt1,
      ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by nlinarith⟩,
      fun ⟨_, h1⟩ ↦ abs_lt.mp (by nlinarith [sq_abs x, abs_nonneg x])⟩
  have hint_ne : (interior (convexifiedFeasibleSet ρ f)).Nonempty := by
    rw [hATilde_eq, interior_Icc]; exact ⟨0, by norm_num⟩
  have hbd : ∀ xBar ∈ frontier (convexifiedFeasibleSet ρ f),
      ∃ aBar ∈ interior (convexifiedFeasibleSet ρ f),
        ‖xBar - aBar‖ / Finset.univ.inf' Finset.univ_nonempty
            (fun i : Fin 2 ↦ -(quadTilt (ρ i / 2) (f i) aBar).toReal) ≤ (1 : ℝ) := by
    intro xBar hxBar
    rw [hATilde_eq, frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)] at hxBar
    refine ⟨0, by rw [hATilde_eq, interior_Icc]; norm_num, ?_⟩
    have hinf_eq : Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin 2 ↦ -(quadTilt (ρ i / 2) (f i) 0).toReal) = 1 := by
      have hall : ∀ j : Fin 2, (1 : ℝ) ≤ -(quadTilt (ρ j / 2) (f j) 0).toReal :=
        Fin.forall_fin_two.mpr ⟨by rw [htilt0, EReal.toReal_coe]; norm_num,
          by rw [htilt1, EReal.toReal_coe]; norm_num⟩
      refine le_antisymm ?_ (by rw [Finset.le_inf'_iff]; exact fun i _ ↦ hall i)
      have h0 := Finset.inf'_le (fun i : Fin 2 ↦ -(quadTilt (ρ i / 2) (f i) 0).toReal)
        (Finset.mem_univ (0 : Fin 2))
      rw [htilt0, EReal.toReal_coe] at h0; linarith
    rw [hinf_eq, div_one, sub_zero]; rcases hxBar with rfl | rfl <;> norm_num
  have hbound : ∀ x : ℝ,
      ((Metric.infDist x (feasibleSet f) : ℝ) : EReal) ≤
        ((Metric.infDist x (convexifiedFeasibleSet ρ f) : ℝ) : EReal) ∧
      ((Metric.infDist x (convexifiedFeasibleSet ρ f) : ℝ) : EReal) ≤
        (1 : EReal) * maxPosViolation (fun i ↦ quadTilt (ρ i / 2) (f i)) x := fun x ↦ by
    refine ⟨EReal.coe_le_coe_iff.mpr
      (infDist_feasibleSet_le_infDist_convexifiedFeasibleSet hρ (hint_ne.mono interior_subset) x),
      ?_⟩
    rw [one_mul, hATilde_eq]
    have hle_max : ((Metric.infDist x (Set.Icc (-1 : ℝ) 1) : ℝ) : EReal) ≤
        max (0 : EReal) (quadTilt (ρ 1 / 2) (f 1) x) := by
      rw [htilt1, ← EReal.coe_zero, ← ereal_coe_max, EReal.coe_le_coe_iff]
      by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
      · rw [Metric.infDist_zero_of_mem hx]; exact le_max_left 0 _
      · refine le_trans ?_ (le_max_right 0 _)
        rcases lt_or_ge x (-1) with hlt | hge1
        · have h1 := Metric.infDist_le_dist_of_mem (x := x) (y := (-1 : ℝ))
            (s := Set.Icc (-1 : ℝ) 1) (by norm_num)
          rw [Real.dist_eq, abs_of_neg (by linarith)] at h1; nlinarith
        · have hgt : 1 < x := by by_contra hle; exact hx ⟨hge1, not_lt.mp hle⟩
          have h1 := Metric.infDist_le_dist_of_mem (x := x) (y := (1 : ℝ))
            (s := Set.Icc (-1 : ℝ) 1) (by norm_num)
          rw [Real.dist_eq, abs_of_pos (by linarith)] at h1; nlinarith
    exact le_trans hle_max (Finset.le_sup' (fun i : Fin 2 ↦
      max (0 : EReal) (quadTilt (ρ i / 2) (f i) x)) (Finset.mem_univ (1 : Fin 2)))
  have hviol : violatedSet f (11 : ℝ) = {0} := by
    ext i
    have hall : ∀ j : Fin 2, j ∈ violatedSet f (11 : ℝ) ↔ j = 0 := Fin.forall_fin_two.mpr ⟨by
      simp only [mem_violatedSet_iff, f, Matrix.cons_val_zero]
      exact iff_true_intro (EReal.coe_lt_coe_iff.mpr (by norm_num)), by
      simp only [mem_violatedSet_iff, f, Matrix.cons_val_one, Matrix.cons_val_zero,
        Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, iff_false, not_lt]
      exact EReal.coe_le_coe_iff.mpr (by norm_num)⟩
    exact hall i
  have hdist11 : Metric.infDist (11 : ℝ) (feasibleSet f) = 1 := by
    rw [hA_eq]
    refine le_antisymm ?_ ((Metric.le_infDist ⟨(10 : ℝ), le_rfl⟩).mpr fun y hy ↦ by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [Set.mem_Iic.mp hy])]
      linarith [Set.mem_Iic.mp hy])
    have h := Metric.infDist_le_dist_of_mem (x := (11 : ℝ)) (y := (10 : ℝ))
      (s := Set.Iic (10 : ℝ)) le_rfl
    rw [Real.dist_eq] at h; norm_num at h; exact h
  refine ⟨ρ, f, 11, hρ, hprop, hfin, hlsc, hwc, hint_eq, hint_ne, hbd, hbound, hviol, hdist11, ?_⟩
  intro i hi; rw [hviol, Set.mem_singleton_iff] at hi; subst hi; rw [hdist11]
  simp only [ρ, f, Matrix.cons_val_zero, EReal.toReal_coe]; norm_num

end GlobalErrorBound

end Papers.arxiv_2409_14895
