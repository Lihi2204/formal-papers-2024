module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurij Salmaniw, Alexander P Browning,
   "Structural identifiability of linear-in-parameter parabolic PDEs through auxiliary elliptic
   operators", arXiv:2411.17553, https://arxiv.org/abs/2411.17553. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17553.NeumannRobinPeriodic
public import Papers.arxiv_2411_17553.PracticalIdentifiability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic Parabolic Uniqueness, Canonical 1D Flow, and Section 3.1 Identifiability Hierarchy

This module formalizes periodic parabolic uniqueness, canonical classical 1D flow well-posedness,
and the Section 3.1 identifiability-hierarchy conclusions (`main.tex:305--309`) across all four 1D
boundary conditions (Dirichlet, Neumann, Robin, and $2\pi$-periodic) under standard Lean axioms:

1. **Periodic maximum-principle uniqueness and canonical 1D flow**:
   `eq_of_isLinearParabolicSol_periodic1D`, `classicalFlow1D`, `classicalFlow1D_agrees`, and
   `classicalFlow1D_periodic_agrees`.
2. **Dirichlet Section 3.1 hierarchy**: `dirichlet1D_isIdentifiableSomeICOn`,
   `dirichlet1D_noDrift_isIdentifiableSomeICOn`,
   `dirichlet1D_isIdentifiableFromICOn_of_not_ker`,
   `dirichlet1D_not_isUnconditionallyIdentifiableOn`, and
   `classicalFlow1D_dirichlet_not_isUnconditionallyIdentifiableOn`.
3. **Neumann, Robin ($\sigma > 0$), and $2\pi$-periodic Section 3.1 hierarchy**:
   `neumann1D_isIdentifiableSomeICOn`, `neumann1D_noDrift_isIdentifiableSomeICOn`,
   `robin1D_isIdentifiableSomeICOn`, `robin1D_noDrift_isIdentifiableSomeICOn`,
   `periodic1D_isIdentifiableSomeICOn`, and `periodic1D_classicalFlow_isIdentifiableSomeICOn`.

## Main declarations

* `Papers.«arxiv-2411.17553».eq_of_isLinearParabolicSol_periodic1D`, `classicalFlow1D`,
  `classicalFlow1D_agrees`, `classicalFlow1D_periodic_agrees`.
* `Papers.«arxiv-2411.17553».dirichlet1D_isIdentifiableSomeICOn`,
  `dirichlet1D_noDrift_isIdentifiableSomeICOn`,
  `dirichlet1D_isIdentifiableFromICOn_of_not_ker`,
  `dirichlet1D_not_isUnconditionallyIdentifiableOn`,
  `classicalFlow1D_dirichlet_not_isUnconditionallyIdentifiableOn`.
* `Papers.«arxiv-2411.17553».neumann1D_isIdentifiableSomeICOn`,
  `neumann1D_noDrift_isIdentifiableSomeICOn`,
  `robin1D_isIdentifiableSomeICOn`, `robin1D_noDrift_isIdentifiableSomeICOn`,
  `periodic1D_isIdentifiableSomeICOn`, `periodic1D_classicalFlow_isIdentifiableSomeICOn`.

## Source correspondence

Formalizes Section 3.1 summary bullets (`main.tex:305--309`) across Sections 3.3--3.4 of
`arXiv:2411.17553` (`main.tex`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_17553

open Filter
open scoped Topology

private lemma flow_hasDerivAt_rexp_mul (μ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (μ * s)) (μ * Real.exp (μ * t)) t :=
  (((hasDerivAt_id' t).const_mul μ).congr_deriv (mul_one μ)).exp.congr_deriv (mul_comm _ _)

private lemma flow_hasDerivAt_sin_mul (ω x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (ω * Real.cos (ω * x)) x :=
  (((hasDerivAt_id' x).const_mul ω).congr_deriv (mul_one ω)).sin.congr_deriv (mul_comm _ _)

private lemma flow_hasDerivAt_cos_mul (ω x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-(ω * Real.sin (ω * x))) x := by
  convert (((hasDerivAt_id' x).const_mul ω).congr_deriv (mul_one ω)).cos using 1; ring

private lemma flow_param1D_eq_triple (A : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    A = param1D A.1 (A.2.1 0) A.2.2 := by
  refine Prod.ext (param1D_fst ..).symm (Prod.ext ?_ (param1D_growth ..).symm)
  ext i; fin_cases i; exact (param1D_drift_zero ..).symm

private lemma flow_param1D_zero_eq {A : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hb : A.2.1 = 0) :
    param1D A.1 0 A.2.2 = A := by
  refine Prod.ext (param1D_fst ..) (Prod.ext ?_ (param1D_growth ..))
  ext i; fin_cases i; simp [hb]


/-! ### 3. Periodic Parabolic Uniqueness, Canonical 1D Flow, and Section 3.1 Summary -/

private lemma flow_isMaxOn_Ioc_deriv_nonneg {t₁ tm dt : ℝ} (htm : tm ∈ Set.Ioc 0 t₁) {f : ℝ → ℝ}
    (hmax : IsMaxOn f (Set.Icc 0 t₁) tm) (hd : HasDerivAt f dt tm) : 0 ≤ dt := by
  have hcl : tm ∈ closure (Set.Ioo 0 tm) := by
    rw [closure_Ioo htm.1.ne]; exact ⟨htm.1.le, le_rfl⟩
  have : NeBot (nhdsWithin tm (Set.Ioo 0 tm)) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have htend : Tendsto (slope f tm) (nhdsWithin tm (Set.Ioo 0 tm)) (nhds dt) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivWithinAt).mono_left
      (nhdsWithin_mono tm fun _ hx ↦ ⟨hx, hx.2.ne⟩)
  refine ge_of_tendsto htend (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax ⟨ht.1.le, ht.2.le.trans htm.2⟩))
    (sub_nonpos.mpr ht.2.le)

private lemma flow_isMax_second_deriv_nonpos {sm : ℝ} {h : ℝ → ℝ} (hcd : ContDiff ℝ 2 h)
    (hmax : ∀ s : ℝ, h s ≤ h sm) : deriv h sm = 0 ∧ iteratedDeriv 2 h sm ≤ 0 := by
  have hd0 : deriv h sm = 0 := IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall hmax)
  refine ⟨hd0, ?_⟩
  by_contra! hpos
  have hcd_at : ContDiffAt ℝ 2 h sm := hcd.contDiffAt
  have hd2 : HasDerivAt (deriv h) (iteratedDeriv 2 h sm) sm := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hcd_at.derivWithin le_rfl).differentiableAt one_ne_zero |>.hasDerivAt
  have hcl : sm ∈ closure (Set.Ioi sm) := by
    rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl
  have : NeBot (nhdsWithin sm (Set.Ioi sm)) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have htend : Tendsto (slope (deriv h) sm) (nhdsWithin sm (Set.Ioi sm))
      (nhds (iteratedDeriv 2 h sm)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd2.hasDerivWithinAt).mono_left
      (nhdsWithin_mono sm fun _ hx ↦ ⟨Set.mem_univ _, ne_of_gt hx⟩)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
    (htend.eventually (isOpen_Ioi.mem_nhds hpos))
  let y₀ : ℝ := sm + δ / 2
  have hy₀_gt : sm < y₀ := by dsimp [y₀]; linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h (deriv h) hy₀_gt
    hcd.continuous.continuousOn fun y _ ↦ (hcd.differentiable (by norm_num) y).hasDerivAt
  have hc_ball : c ∈ Metric.ball sm δ ∩ Set.Ioi sm := by
    refine ⟨?_, hc.1⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
    have : c < sm + δ / 2 := hc.2
    linarith
  have hpos_slope : 0 < slope (deriv h) sm c := hδ hc_ball
  rw [slope_def_field, hd0, sub_zero] at hpos_slope
  have hdc_pos : 0 < deriv h c := by
    have hmul := mul_pos (sub_pos.mpr hc.1) hpos_slope
    rwa [mul_div_cancel₀ _ (sub_pos.mpr hc.1).ne'] at hmul
  have hdiff_pos : 0 < (y₀ - sm) * ((h y₀ - h sm) / (y₀ - sm)) :=
    mul_pos (sub_pos.mpr hy₀_gt) (hslope ▸ hdc_pos)
  rw [mul_div_cancel₀ _ (sub_pos.mpr hy₀_gt).ne'] at hdiff_pos
  linarith [hmax y₀]

private lemma le_of_isLinearParabolicSol_periodic1D {P T : ℝ} (hP : 0 < P)
    {A : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hd : 0 < A.1)
    {u₀ : EuclideanSpace ℝ (Fin 1) → ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    (h₁ : IsLinearParabolicSol Set.univ T (periodicBC (fun _ ↦ P)) A u₀ u₁)
    (h₂ : IsLinearParabolicSol Set.univ T (periodicBC (fun _ ↦ P)) A u₀ u₂) :
    ∀ x : EuclideanSpace ℝ (Fin 1), ∀ t ∈ Set.Ico 0 T, u₁ x t ≤ u₂ x t := by
  rw [isLinearParabolicSol_iff] at h₁ h₂
  intro x₀ t₀ ht₀
  rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_pos
  · exact le_of_eq ((h₁.2.2.2.2 x₀ (by simp)).1.trans (h₂.2.2.2.2 x₀ (by simp)).1.symm)
  by_contra! hgt
  let d : ℝ := A.1; let b : ℝ := A.2.1 0; let c : ℝ := A.2.2
  let α : ℝ := c + 1
  let v : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x t ↦ u₁ x t - u₂ x t
  let w : ℝ × ℝ → ℝ := fun q ↦ Real.exp (-α * q.2) * v (euclideanFin1EquivReal.symm q.1) q.2
  have hper_v : ∀ t ∈ Set.Ioo 0 T,
      Function.Periodic (fun s ↦ v (euclideanFin1EquivReal.symm s) t) P := by
    intro t ht s
    have h1 := (periodicBC_lift1D_iff P (unlift1D fun x ↦ u₁ x t)).mp
      (by simpa only [lift1D_unlift1D] using h₁.2.2.2.1 t ht) s
    have h2 := (periodicBC_lift1D_iff P (unlift1D fun x ↦ u₂ x t)).mp
      (by simpa only [lift1D_unlift1D] using h₂.2.2.2.1 t ht) s
    simp only [unlift1D_apply] at h1 h2
    dsimp only [v]
    rw [h1, h2]
  have ht₀_oo : t₀ ∈ Set.Ioo 0 T := ⟨ht₀_pos, ht₀.2⟩
  obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := (hper_v t₀ ht₀_oo).exists_mem_Ico₀ hP (x₀ 0)
  have hv_x₀ : v (euclideanFin1EquivReal.symm y₀) t₀ = v x₀ t₀ := by
    dsimp only at hy₀_eq
    rw [← hy₀_eq, show euclideanFin1EquivReal.symm (x₀ 0) = x₀ by
      rw [← euclideanFin1EquivReal_apply x₀, euclideanFin1EquivReal.symm_apply_apply]]
  let K : Set (ℝ × ℝ) := Set.Icc 0 P ×ˢ Set.Icc 0 t₀
  have hw_cont : ContinuousOn w K := by
    have hv_cont : ContinuousOn (fun q : ℝ × ℝ ↦ v (euclideanFin1EquivReal.symm q.1) q.2) K := by
      have hsub := h₁.1.sub h₂.1
      rw [closure_univ] at hsub
      exact hsub.comp
        ((euclideanFin1EquivReal.symm.continuous.comp continuous_fst).prodMk
          continuous_snd).continuousOn
        fun q hq ↦ ⟨Set.mem_univ _, hq.2.1, hq.2.2.trans_lt ht₀.2⟩
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn.mul hv_cont
  obtain ⟨⟨sm, tm⟩, hmem, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(y₀, t₀), Set.Ico_subset_Icc_self hy₀_mem, ht₀_pos.le, le_rfl⟩ hw_cont
  have hwm_pos : 0 < w (sm, tm) :=
    (mul_pos (Real.exp_pos _) (hv_x₀ ▸ sub_pos.mpr hgt)).trans_le
      (hmax ⟨Set.Ico_subset_Icc_self hy₀_mem, ht₀_pos.le, le_rfl⟩)
  have htm_pos : 0 < tm := by
    by_contra! hle
    have htm0 : tm = 0 := le_antisymm hle hmem.2.1
    have hv0 : v (euclideanFin1EquivReal.symm sm) tm = 0 := by
      rw [htm0]
      exact sub_eq_zero.mpr ((h₁.2.2.2.2 _ (by simp)).1.trans (h₂.2.2.2.2 _ (by simp)).1.symm)
    have hwm0 : w (sm, tm) = 0 := by dsimp [w]; rw [hv0, mul_zero]
    linarith
  have htm_oo : tm ∈ Set.Ioo 0 T := ⟨htm_pos, hmem.2.2.trans_lt ht₀.2⟩
  let g : ℝ → ℝ := fun s ↦ v (euclideanFin1EquivReal.symm s) tm
  let h : ℝ → ℝ := fun s ↦ Real.exp (-α * tm) * g s
  have hg_cd : ContDiff ℝ 2 g := by
    have h1 := (contDiffOn_univ.mp (h₁.2.1 tm htm_oo).2).comp
      euclideanFin1EquivReal.symm.contDiff
    have h2 := (contDiffOn_univ.mp (h₂.2.1 tm htm_oo).2).comp
      euclideanFin1EquivReal.symm.contDiff
    exact h1.sub h2
  have hh_max : ∀ s : ℝ, h s ≤ h sm := fun s ↦ by
    have hper_h : Function.Periodic h P := fun t ↦ by
      dsimp only [h, g]
      rw [show v (euclideanFin1EquivReal.symm (t + P)) tm = v (euclideanFin1EquivReal.symm t) tm
        from hper_v tm htm_oo t]
    obtain ⟨y, hy_mem, hy_eq⟩ := hper_h.exists_mem_Ico₀ hP s
    rw [hy_eq]
    exact show w (y, tm) ≤ w (sm, tm) from hmax ⟨Set.Ico_subset_Icc_self hy_mem, hmem.2⟩
  obtain ⟨hh_d1, hh_d2⟩ := flow_isMax_second_deriv_nonpos (hg_cd.const_smul (Real.exp (-α * tm)))
    hh_max
  have hfn_h : (fun y ↦ Real.exp (-α * tm) • g y) = h := rfl
  rw [hfn_h] at hh_d1 hh_d2
  have hg_d1 : deriv g sm = 0 := by
    have hmul : Real.exp (-α * tm) * deriv g sm = 0 := by
      have hd_h := ((hg_cd.differentiable (by norm_num) sm).hasDerivAt.const_mul
        (Real.exp (-α * tm))).deriv
      change deriv h sm = _ at hd_h; linarith
    exact (mul_eq_zero.mp hmul).resolve_left (Real.exp_ne_zero _)
  have hg_d2 : iteratedDeriv 2 g sm ≤ 0 := by
    have hd_h : iteratedDeriv 2 h sm = Real.exp (-α * tm) * iteratedDeriv 2 g sm := by
      change iteratedDeriv 2 (Real.exp (-α * tm) • g) sm = _
      rw [iteratedDeriv_const_smul_field, smul_eq_mul]
    exact nonpos_of_mul_nonpos_right (hd_h ▸ hh_d2) (Real.exp_pos _)
  let xm := euclideanFin1EquivReal.symm sm
  have ht_max : IsMaxOn (fun t ↦ w (sm, t)) (Set.Icc 0 t₀) tm :=
    fun t ht ↦ hmax ⟨hmem.1, ht⟩
  have hv_der : HasDerivAt (v xm) (ellipticOp A (fun y ↦ v y tm) xm) tm := by
    have h1x := (h₁.2.1 tm htm_oo).2.contDiffAt (x := xm) (by simp)
    have h2x := (h₂.2.1 tm htm_oo).2.contDiffAt (x := xm) (by simp)
    have hsub := (h₁.2.2.1 xm (Set.mem_univ _) tm htm_oo).sub
      (h₂.2.2.1 xm (Set.mem_univ _) tm htm_oo)
    rwa [← ellipticOp_fun_sub A h1x h2x] at hsub
  have hw_t_der : HasDerivAt (fun t ↦ w (sm, t))
      (Real.exp (-α * tm) * (ellipticOp A (fun y ↦ v y tm) xm - α * v xm tm)) tm := by
    have hexp_t := flow_hasDerivAt_rexp_mul (-α) tm
    exact (hexp_t.fun_mul hv_der).congr_deriv (by ring)
  have hwt_nn := flow_isMaxOn_Ioc_deriv_nonneg ⟨htm_pos, hmem.2.2⟩ ht_max hw_t_der
  have hop_eq : ellipticOp A (fun y ↦ v y tm) xm = SturmLiouville.advDiffOp1D d b c g sm := by
    rw [show (fun y ↦ v y tm) = fun y ↦ g (y 0) from funext fun y ↦ by
      simp [g, show euclideanFin1EquivReal.symm (y 0) = y by
        rw [← euclideanFin1EquivReal_apply y, euclideanFin1EquivReal.symm_apply_apply]]]
    dsimp only [d, b, c]
    rw [show sm = xm 0 by simp [xm]]
    exact ellipticOp_oneDim_eq_advDiffOp1D A g xm
  rw [hop_eq, show v xm tm = g sm from rfl, SturmLiouville.advDiffOp1D_apply, hg_d1,
    mul_zero, add_zero] at hwt_nn
  have hneg : d * iteratedDeriv 2 g sm + c * g sm - α * g sm < 0 := by
    have h1 : d * iteratedDeriv 2 g sm ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd.le hg_d2
    have hg_pos : 0 < g sm := pos_of_mul_pos_right hwm_pos (Real.exp_pos _).le
    dsimp [α]; linarith
  linarith [mul_neg_of_pos_of_neg (Real.exp_pos (-α * tm)) hneg]

/-- Classical parabolic IBVP uniqueness on $\mathbb{R}$ for $P$-periodic solutions ($P > 0$,
$d > 0$). -/
theorem eq_of_isLinearParabolicSol_periodic1D {P T : ℝ} (hP : 0 < P)
    {A : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hd : 0 < A.1)
    {u₀ : EuclideanSpace ℝ (Fin 1) → ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    (h₁ : IsLinearParabolicSol Set.univ T (periodicBC (fun _ ↦ P)) A u₀ u₁)
    (h₂ : IsLinearParabolicSol Set.univ T (periodicBC (fun _ ↦ P)) A u₀ u₂) :
    ∀ x : EuclideanSpace ℝ (Fin 1), ∀ t ∈ Set.Ico 0 T, u₁ x t = u₂ x t := fun x t ht ↦
  le_antisymm (le_of_isLinearParabolicSol_periodic1D hP hd h₁ h₂ x t ht)
    (le_of_isLinearParabolicSol_periodic1D hP hd h₂ h₁ x t ht)

/-- Canonical parabolic solution flow selecting an existing `IsLinearParabolicSol` on `(Ω, T, bc)`
when one exists. -/
def classicalFlow1D (Ω : Set (EuclideanSpace ℝ (Fin 1))) (T : ℝ)
    (bc : (EuclideanSpace ℝ (Fin 1) → ℝ) → Prop)
    (A : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (u₀ : EuclideanSpace ℝ (Fin 1) → ℝ) :
    EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
  @dite (EuclideanSpace ℝ (Fin 1) → ℝ → ℝ) (∃ u, IsLinearParabolicSol Ω T bc A u₀ u)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ _ _ ↦ 0)

/-- Agreement of `classicalFlow1D` with any classical 1D interval solution for $d > 0$ under
Dirichlet, outward Neumann, or outward Robin ($\sigma \ge 0$) boundary conditions. -/
theorem classicalFlow1D_agrees {ℓ T : ℝ} (hℓ : 0 < ℓ)
    {bc : (EuclideanSpace ℝ (Fin 1) → ℝ) → Prop}
    (hbc : bc = dirichletBC (boundary1D ℓ) ∨
      bc = neumannBC (boundary1D ℓ) (outwardNormal1D ℓ) ∨
      ∃ σ : ℝ, 0 ≤ σ ∧ bc = robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ)
    {A : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hd : 0 < A.1)
    {u₀ : EuclideanSpace ℝ (Fin 1) → ℝ} {u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    (hu : IsLinearParabolicSol (openInterval1D ℓ) T bc A u₀ u) :
    ∀ x ∈ closure (openInterval1D ℓ), ∀ t ∈ Set.Ico 0 T,
      classicalFlow1D (openInterval1D ℓ) T bc A u₀ x t = u x t := by
  have hex : ∃ v, IsLinearParabolicSol (openInterval1D ℓ) T bc A u₀ v := ⟨u, hu⟩
  rw [classicalFlow1D, dite_eq_left hex]
  exact eq_of_isLinearParabolicSol_interval1D hℓ hbc hd (Classical.choose_spec hex) hu

/-- Agreement of `classicalFlow1D` with any classical $P$-periodic solution for $P > 0$ and
$d > 0$. -/
theorem classicalFlow1D_periodic_agrees {P T : ℝ} (hP : 0 < P)
    {A : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hd : 0 < A.1)
    {u₀ : EuclideanSpace ℝ (Fin 1) → ℝ} {u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    (hu : IsLinearParabolicSol Set.univ T (periodicBC (fun _ ↦ P)) A u₀ u) :
    ∀ x : EuclideanSpace ℝ (Fin 1), ∀ t ∈ Set.Ico 0 T,
      classicalFlow1D Set.univ T (periodicBC (fun _ ↦ P)) A u₀ x t = u x t := by
  have hex : ∃ v, IsLinearParabolicSol Set.univ T (periodicBC (fun _ ↦ P)) A u₀ v := ⟨u, hu⟩
  rw [classicalFlow1D, dite_eq_left hex]
  exact eq_of_isLinearParabolicSol_periodic1D hP hd (Classical.choose_spec hex) hu

-- Clean helper turning agreement with a well-posed flow into common IsLinearParabolicSol
private lemma flow_common_sol_from_flow {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : IsOpen Ω)
    {T : ℝ} {bc : (EuclideanSpace ℝ (Fin 1) → ℝ) → Prop}
    {A₁ A₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (flow : (ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) →
      (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
    {u₀ : EuclideanSpace ℝ (Fin 1) → ℝ} {u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    (hu₁ : IsLinearParabolicSol Ω T bc A₁ u₀ u)
    (hf₂ : IsLinearParabolicSol Ω T bc A₂ u₀ (flow A₂ u₀))
    (heq : ∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T, u x t = flow A₂ u₀ x t) :
    IsLinearParabolicSol Ω T bc A₂ u₀ u := by
  rw [isLinearParabolicSol_iff] at hu₁ hf₂ ⊢
  refine ⟨hu₁.1, hu₁.2.1, fun x hx t ht ↦ ?_, hu₁.2.2.2.1, hu₁.2.2.2.2⟩
  rw [ellipticOp_congr_of_isOpen hΩ A₂ (fun y hy ↦ heq y hy t ht) hx]
  refine (hf₂.2.2.1 x hx t ht).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact heq x hx s hs

/-- Section 3.1 Summary Bullet 1 (`main.tex:306`) for 1D Dirichlet on `posDiffDomain 1`:
any flow solving `IsLinearParabolicSol` on $C^2$ compatible Dirichlet initial profiles is
identifiable in the sense of Definition 3.3 (`IsIdentifiableSomeICOn`) over `posDiffDomain 1`,
without any extra $t \to 0^+$ limit hypothesis. -/
theorem dirichlet1D_isIdentifiableSomeICOn {ℓ T : ℝ} (hℓ : 0 < ℓ) (hT : 0 < T)
    (flow : (ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) →
      (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
    (hsol : ∀ A ∈ posDiffDomain 1, ∀ u₀ : ℝ → ℝ, ContDiff ℝ 2 u₀ → (u₀ 0 = 0 ∧ u₀ ℓ = 0) →
      IsLinearParabolicSol (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ))
        A (lift1D u₀) (flow A (lift1D u₀))) :
    IsIdentifiableSomeICOn (openInterval1D ℓ) T flow (posDiffDomain 1) := by
  rw [isIdentifiableSomeICOn_iff]
  intro A₁ hA₁ A₂ hA₂ hne
  have hd₁ : 0 < A₁.1 := mem_posDiffDomain_iff.mp hA₁
  have hd₂ : 0 < A₂.1 := mem_posDiffDomain_iff.mp hA₂
  let d₁ := A₁.1; let b₁ := A₁.2.1 0; let c₁ := A₁.2.2
  let φ₁ := SturmLiouville.dirichletEigenfun1D ℓ d₁ b₁ 1
  let φ₂ := SturmLiouville.dirichletEigenfun1D ℓ d₁ b₁ 2
  have hp₁ := (SturmLiouville.isDirichletEigenpair1D_iff _ _ _ _ _).mp
    (SturmLiouville.isDirichletEigenpair1D_dirichletEigenfun1D (b := b₁) hd₁ hℓ one_pos)
  have hp₂ := (SturmLiouville.isDirichletEigenpair1D_iff _ _ _ _ _).mp
    (SturmLiouville.isDirichletEigenpair1D_dirichletEigenfun1D (n := 2) (b := b₁) hd₁ hℓ
      (by decide))
  by_contra! hall
  have hker_of : ∀ (n : ℕ) (hn : 0 < n),
      let φ := SturmLiouville.dirichletEigenfun1D ℓ d₁ b₁ n
      ∀ s ∈ Set.Icc 0 ℓ,
        SturmLiouville.advDiffOp1D (A₁.1 - A₂.1) (A₁.2.1 0 - A₂.2.1 0) (A₁.2.2 - A₂.2.2) φ s = 0 :=
    fun n hn ↦ by
      let φ := SturmLiouville.dirichletEigenfun1D ℓ d₁ b₁ n
      have hp := (SturmLiouville.isDirichletEigenpair1D_iff _ _ _ _ _).mp
        (SturmLiouville.isDirichletEigenpair1D_dirichletEigenfun1D (b := b₁) hd₁ hℓ hn)
      let lam := SturmLiouville.dirichletEigenval1D ℓ d₁ b₁ n
      let u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
        fun x t ↦ 1 * Real.exp ((c₁ - lam) * t) * φ (x 0)
      have hu₁ : IsLinearParabolicSol (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ))
          A₁ (lift1D φ) u := by
        have hsep := interval1D_isLinearParabolicSol_sep (Ω := openInterval1D ℓ) (T := T)
          (bc := dirichletBC (boundary1D ℓ)) (d := d₁) (b := b₁) (c := c₁) (c₀ := 1)
          (μ := c₁ - lam) hp.1
          (fun a ↦ (dirichletBC_lift1D_iff ℓ _).mpr
            ⟨by rw [hp.2.2.1, mul_zero, mul_zero],
              by rw [hp.2.2.2.1, mul_zero, mul_zero]⟩)
          fun x hx ↦ by
            have hL := hp.2.1 (x 0) (Set.Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx))
            rw [SturmLiouville.advDiffOp1D_apply] at hL ⊢; linarith
        rw [show (fun s ↦ (1 : ℝ) * φ s) = φ from funext fun _ ↦ one_mul _] at hsep
        dsimp only [d₁, b₁, c₁] at hsep
        rwa [← flow_param1D_eq_triple A₁] at hsep
      have heq_f1 := eq_of_isLinearParabolicSol_interval1D hℓ (Or.inl rfl) hd₁
        (hsol A₁ hA₁ φ hp.1 ⟨hp.2.2.1, hp.2.2.2.1⟩) hu₁
      have heq_u2 : ∀ x ∈ openInterval1D ℓ, ∀ t ∈ Set.Ioo 0 T,
          u x t = flow A₂ (lift1D φ) x t := fun x hx t ht ↦
        (heq_f1 x (subset_closure hx) t ⟨ht.1.le, ht.2⟩).symm.trans
          (hall (lift1D φ) x hx t ht)
      have hu₂ := flow_common_sol_from_flow (isOpen_openInterval1D ℓ) flow hu₁
        (hsol A₂ hA₂ φ hp.1 ⟨hp.2.2.1, hp.2.2.2.1⟩) heq_u2
      have hslice := memEllipticKer_slice_of_common_sol hu₁ hu₂ ⟨half_pos hT, half_lt_self hT⟩
      have hode := ((memEllipticKer_iff _ _ _ _).mp hslice).2.2.2
      have hconst := Real.exp_ne_zero ((c₁ - lam) * (T / 2))
      have hIoo : Set.EqOn
          (SturmLiouville.advDiffOp1D (A₁.1 - A₂.1) (A₁.2.1 0 - A₂.2.1 0) (A₁.2.2 - A₂.2.2) φ)
          0 (Set.Ioo 0 ℓ) := fun s hs ↦ by
        let xs := euclideanFin1EquivReal.symm s
        have hx := hode xs (mem_openInterval1D_iff.mpr (by simpa [xs] using hs))
        have hu_eq : (fun y ↦ u y (T / 2)) = lift1D (Real.exp ((c₁ - lam) * (T / 2)) • φ) :=
          funext fun y ↦ by simp [u, lift1D_apply]
        rw [hu_eq, flow_param1D_eq_triple A₁, flow_param1D_eq_triple A₂, param1D_sub,
          ellipticOp_param1D_lift1D,
          SturmLiouville.advDiffOp1D_fun_smul _ _ _ _ hp.1.contDiffAt,
          show xs 0 = s by simp [xs]] at hx
        exact (mul_eq_zero.mp hx).resolve_left hconst
      have hcont : Continuous
          (SturmLiouville.advDiffOp1D (A₁.1 - A₂.1) (A₁.2.1 0 - A₂.2.1 0) (A₁.2.2 - A₂.2.2) φ) := by
        rw [SturmLiouville.advDiffOp1D_def]
        have hd2 : Continuous (iteratedDeriv 2 φ) := by
          rw [show iteratedDeriv 2 φ = deriv (deriv φ) from
            funext fun t ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
          exact ((hp.1.deriv' (n := 1)).deriv' (n := 0)).continuous
        exact ((continuous_const.mul hd2).add
          (continuous_const.mul (hp.1.deriv' (n := 1)).continuous)).add
          (continuous_const.mul hp.1.continuous)
      exact hIoo.of_subset_closure hcont.continuousOn continuousOn_const Set.Ioo_subset_Icc_self
        (closure_Ioo hℓ.ne).ge
  have hlindep : ∀ α₁ α₂ : ℝ, (∀ s ∈ Set.Icc 0 ℓ, α₁ * φ₁ s + α₂ * φ₂ s = 0) →
      α₁ = 0 ∧ α₂ = 0 := fun α₁ α₂ hlin ↦ by
    have hhalf := hlin (ℓ / 2) ⟨(half_pos hℓ).le, (half_lt_self hℓ).le⟩
    have h1 : Real.sin ((1 : ℕ) * Real.pi * (ℓ / 2) / ℓ) = 1 := by
      simp [show Real.pi * (ℓ / 2) / ℓ = Real.pi / 2 by field_simp [hℓ.ne']]
    have h2 : Real.sin ((2 : ℕ) * Real.pi * (ℓ / 2) / ℓ) = 0 := by
      simp [show (2 : ℝ) * Real.pi * (ℓ / 2) / ℓ = Real.pi by field_simp [hℓ.ne']]
    simp only [φ₁, φ₂, SturmLiouville.dirichletEigenfun1D_apply, h1, h2, mul_one, mul_zero,
      add_zero] at hhalf
    have hα₁ : α₁ = 0 :=
      (mul_eq_zero.mp hhalf).resolve_right (Real.exp_ne_zero _)
    have hq := hlin (ℓ / 4) ⟨by positivity, by linarith⟩
    have h2q : Real.sin ((2 : ℕ) * Real.pi * (ℓ / 4) / ℓ) = 1 := by
      simp [show (2 : ℝ) * Real.pi * (ℓ / 4) / ℓ = Real.pi / 2 by field_simp [hℓ.ne']; norm_num]
    simp only [hα₁, zero_mul, zero_add, φ₂, SturmLiouville.dirichletEigenfun1D_apply, h2q,
      mul_one] at hq
    exact ⟨hα₁, (mul_eq_zero.mp hq).resolve_right (Real.exp_ne_zero _)⟩
  have heq_p := dirichlet_two_experiment_identifiable hℓ hp₁.1 hp₂.1 ⟨hp₁.2.2.1, hp₁.2.2.2.1⟩
    ⟨hp₂.2.2.1, hp₂.2.2.2.1⟩ hlindep (hker_of 1 one_pos) (hker_of 2 (by decide))
  rcases Prod.mk.inj heq_p with ⟨hd_eq, hbc_eq⟩
  rcases Prod.mk.inj hbc_eq with ⟨hb_eq, hc_eq⟩
  exact hne (Prod.ext hd_eq (Prod.ext (by ext i; fin_cases i; exact hb_eq) hc_eq))

/-- Zero-hypothesis practical Dirichlet some-IC identifiability for `classicalFlow1D` on
drift-free parameters `{A ∈ posDiffDomain 1 | A.2.1 = 0}` using `practicalTruncatedIC` with
modes $1$ and $2$. -/
theorem dirichlet1D_noDrift_isIdentifiableSomeICOn {ℓ T : ℝ} (hℓ : 0 < ℓ) (hT : 0 < T) :
    IsIdentifiableSomeICOn (openInterval1D ℓ) T
      (classicalFlow1D (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ)))
      {A ∈ posDiffDomain 1 | A.2.1 = 0} := by
  rw [isIdentifiableSomeICOn_iff]
  rintro A₁ ⟨hA₁, hb₁⟩ A₂ ⟨hA₂, hb₂⟩ hne
  have hd₁ : 0 < A₁.1 := mem_posDiffDomain_iff.mp hA₁
  have hd₂ : 0 < A₂.1 := mem_posDiffDomain_iff.mp hA₂
  let C : ℕ → ℝ := fun _ ↦ 1
  let u₀ := practicalTruncatedIC ℓ 2 C
  refine ⟨u₀, ?_⟩
  by_contra! hall
  have h1 := isLinearParabolicSol_practicalTruncatedSol hℓ A₁.1 A₁.2.2 T 2 C
  have h2 := isLinearParabolicSol_practicalTruncatedSol hℓ A₂.1 A₂.2.2 T 2 C
  rw [flow_param1D_zero_eq hb₁] at h1
  rw [flow_param1D_zero_eq hb₂] at h2
  have heq : ∀ x ∈ openInterval1D ℓ, ∀ t ∈ Set.Ioo 0 T,
      practicalTruncatedSol ℓ A₁.1 A₁.2.2 2 C x t =
        practicalTruncatedSol ℓ A₂.1 A₂.2.2 2 C x t := fun x hx t ht ↦ by
    have hf1 :=
      classicalFlow1D_agrees hℓ (Or.inl rfl) hd₁ h1 x (subset_closure hx) t ⟨ht.1.le, ht.2⟩
    have hf2 :=
      classicalFlow1D_agrees hℓ (Or.inl rfl) hd₂ h2 x (subset_closure hx) t ⟨ht.1.le, ht.2⟩
    exact hf1.symm.trans ((hall x hx t ht).trans hf2)
  obtain ⟨hd_eq, hc_eq⟩ := practicalTruncatedSol_identifiable_of_two_modes hℓ hT
    le_rfl (by decide) le_rfl one_ne_zero one_ne_zero heq
  exact hne (Prod.ext hd_eq (Prod.ext (hb₁.trans hb₂.symm) hc_eq))

/-- Single-experiment Dirichlet identifiability on `openInterval1D ℓ` from any regular nontrivial
initial condition avoiding all nonzero auxiliary Dirichlet elliptic kernels (`hnot_ker`). -/
theorem dirichlet1D_isIdentifiableFromICOn_of_not_ker {ℓ T : ℝ} (hT : 0 < T)
    {Γ : Set (ℝ × EuclideanSpace ℝ (Fin 1) × ℝ)}
    {flow : (ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) →
      (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin 1) → ℝ} (hu₀_ne : ∃ x ∈ openInterval1D ℓ, u₀ x ≠ 0)
    (hu₀_reg : ContinuousOn u₀ (closure (openInterval1D ℓ)) ∧
      ContDiffOn ℝ 2 u₀ (openInterval1D ℓ))
    (hu₀_bc : dirichletBC (boundary1D ℓ) u₀)
    (hnot_ker : ∀ A ∈ auxKernelSet (openInterval1D ℓ) (dirichletBC (boundary1D ℓ)), A ≠ 0 →
      ¬ MemEllipticKer (openInterval1D ℓ) (dirichletBC (boundary1D ℓ)) A u₀)
    (hsol : ∀ A ∈ Γ,
      IsLinearParabolicSol (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ)) A u₀ (flow A u₀)) :
    IsIdentifiableFromICOn (openInterval1D ℓ) T flow Γ u₀ := by
  rw [isIdentifiableFromICOn_iff]
  intro A₁ hA₁ A₂ hA₂ hne
  by_contra! hall
  have h1 := hsol A₁ hA₁
  have h2 := flow_common_sol_from_flow (isOpen_openInterval1D ℓ) flow h1 (hsol A₂ hA₂) hall
  exact thm_main_theorem_1b_identifiable_of_not_memEllipticKer (isOpen_openInterval1D ℓ) hT
    hu₀_ne hu₀_reg hu₀_bc hnot_ker hne h1 h2

/-- Section 3.1 Summary Bullet 2 (`main.tex:307--309`): 1D Dirichlet is never unconditionally
identifiable on `posDiffDomain 1` for any well-posed flow matching `IsLinearParabolicSol` on
`posDiffDomain 1`. -/
theorem dirichlet1D_not_isUnconditionallyIdentifiableOn {ℓ T : ℝ} (hℓ : 0 < ℓ)
    (flow : (ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) →
      (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
    (huniq : ∀ A ∈ posDiffDomain 1, ∀ u₀ u,
      IsLinearParabolicSol (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ)) A u₀ u →
      ∀ x ∈ openInterval1D ℓ, ∀ t ∈ Set.Ioo 0 T, flow A u₀ x t = u x t) :
    ¬ IsUnconditionallyIdentifiableOn (openInterval1D ℓ) T flow (posDiffDomain 1) := by
  intro huncond
  rw [isUnconditionallyIdentifiableOn_iff] at huncond
  let A₁ := param1D 2 0 ((Real.pi / ℓ) ^ 2)
  let A₂ := param1D 1 0 0
  let u₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 * Real.sin (1 * Real.pi * x 0 / ℓ)
  have hA₁ : A₁ ∈ posDiffDomain 1 := mem_posDiffDomain_iff.mpr (by rw [param1D_fst]; norm_num)
  have hA₂ : A₂ ∈ posDiffDomain 1 := mem_posDiffDomain_iff.mpr (by rw [param1D_fst]; norm_num)
  have hne : A₁ ≠ A₂ := fun h ↦ by have h1 := (param1D_inj.mp h).1; norm_num at h1
  let x₀ := euclideanFin1EquivReal.symm (ℓ / 2)
  have hx₀ : x₀ ∈ openInterval1D ℓ := mem_openInterval1D_iff.mpr (by
    dsimp [x₀]; rw [euclideanFin1EquivReal_symm_apply]; exact ⟨half_pos hℓ, half_lt_self hℓ⟩)
  have hu₀ : u₀ x₀ ≠ 0 := by
    simp only [u₀, x₀, one_mul, euclideanFin1EquivReal_symm_apply,
      show Real.pi * (ℓ / 2) / ℓ = Real.pi / 2 by field_simp [hℓ.ne'], Real.sin_pi_div_two]
    exact one_ne_zero
  have hpair := isLinearParabolicSol_dirichletNoDriftModeSol_pair (d₁ := 2)
    (c₁ := (Real.pi / ℓ) ^ 2) (d₂ := 1) (c₂ := 0) hℓ 1 T 1 (by simp; ring)
  obtain ⟨x, hx, t, ht, hdiff⟩ := huncond A₁ hA₁ A₂ hA₂ hne u₀ ⟨x₀, hx₀, hu₀⟩
  have hf1 := huniq A₁ hA₁ u₀ _ (by simpa only [Nat.cast_one] using hpair.1) x hx t ht
  have hf2 := huniq A₂ hA₂ u₀ _ (by simpa only [Nat.cast_one] using hpair.2) x hx t ht
  exact hdiff (hf1.trans hf2.symm)

/-- Concrete zero-hypothesis disproof of unconditional 1D Dirichlet identifiability for
`classicalFlow1D` on `posDiffDomain 1`. -/
theorem classicalFlow1D_dirichlet_not_isUnconditionallyIdentifiableOn {ℓ T : ℝ} (hℓ : 0 < ℓ) :
    ¬ IsUnconditionallyIdentifiableOn (openInterval1D ℓ) T
      (classicalFlow1D (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ))) (posDiffDomain 1) :=
  dirichlet1D_not_isUnconditionallyIdentifiableOn hℓ _ fun _A hA _u₀ _u hu x hx t ht ↦
    classicalFlow1D_agrees hℓ (Or.inl rfl) (mem_posDiffDomain_iff.mp hA) hu
      x (subset_closure hx) t ⟨ht.1.le, ht.2⟩

private lemma flow_ker_of_sep_flow {ℓ T μ : ℝ} (hℓ : 0 < ℓ) (hT : 0 < T)
    {bc : (EuclideanSpace ℝ (Fin 1) → ℝ) → Prop}
    (hbc_eq : bc = dirichletBC (boundary1D ℓ) ∨
      bc = neumannBC (boundary1D ℓ) (outwardNormal1D ℓ) ∨
      ∃ σ : ℝ, 0 ≤ σ ∧ bc = robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ)
    {flow : (ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) →
      (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    {A₁ A₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hd₁ : 0 < A₁.1) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hbc_φ : bc (lift1D φ))
    (hsep : IsLinearParabolicSol (openInterval1D ℓ) T bc A₁ (lift1D φ)
      (fun x t ↦ Real.exp (μ * t) * φ (x 0)))
    (hf1 : IsLinearParabolicSol (openInterval1D ℓ) T bc A₁ (lift1D φ) (flow A₁ (lift1D φ)))
    (hf2 : IsLinearParabolicSol (openInterval1D ℓ) T bc A₂ (lift1D φ) (flow A₂ (lift1D φ)))
    (hall : ∀ x ∈ openInterval1D ℓ, ∀ t ∈ Set.Ioo 0 T,
      flow A₁ (lift1D φ) x t = flow A₂ (lift1D φ) x t) :
    MemEllipticKer (openInterval1D ℓ) bc (A₁ - A₂) (lift1D φ) ∧
      ∀ s ∈ Set.Icc 0 ℓ,
        SturmLiouville.advDiffOp1D (A₁.1 - A₂.1) (A₁.2.1 0 - A₂.2.1 0) (A₁.2.2 - A₂.2.2) φ s =
          0 := by
  let u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x t ↦ Real.exp (μ * t) * φ (x 0)
  have heq_f1 := eq_of_isLinearParabolicSol_interval1D hℓ hbc_eq hd₁ hf1 hsep
  have heq_u2 : ∀ x ∈ openInterval1D ℓ, ∀ t ∈ Set.Ioo 0 T,
      u x t = flow A₂ (lift1D φ) x t := fun x hx t ht ↦
    (heq_f1 x (subset_closure hx) t ⟨ht.1.le, ht.2⟩).symm.trans (hall x hx t ht)
  have hu₂ := flow_common_sol_from_flow (isOpen_openInterval1D ℓ) flow hsep hf2 heq_u2
  have hslice := memEllipticKer_slice_of_common_sol hsep hu₂ ⟨half_pos hT, half_lt_self hT⟩
  have hode := ((memEllipticKer_iff _ _ _ _).mp hslice).2.2.2
  have hconst := Real.exp_ne_zero (μ * (T / 2))
  have hIoo : Set.EqOn
      (SturmLiouville.advDiffOp1D (A₁.1 - A₂.1) (A₁.2.1 0 - A₂.2.1 0) (A₁.2.2 - A₂.2.2) φ)
      0 (Set.Ioo 0 ℓ) := fun s hs ↦ by
    let xs := euclideanFin1EquivReal.symm s
    have hx := hode xs (mem_openInterval1D_iff.mpr (by simpa [xs] using hs))
    have hu_eq : (fun y ↦ u y (T / 2)) = lift1D (Real.exp (μ * (T / 2)) • φ) :=
      funext fun y ↦ by simp [u, lift1D_apply]
    rw [hu_eq, flow_param1D_eq_triple A₁, flow_param1D_eq_triple A₂, param1D_sub,
      ellipticOp_param1D_lift1D,
      SturmLiouville.advDiffOp1D_fun_smul _ _ _ _ hφ.contDiffAt,
      show xs 0 = s by simp [xs]] at hx
    exact (mul_eq_zero.mp hx).resolve_left hconst
  have hcont : Continuous
      (SturmLiouville.advDiffOp1D (A₁.1 - A₂.1) (A₁.2.1 0 - A₂.2.1 0) (A₁.2.2 - A₂.2.2) φ) := by
    rw [SturmLiouville.advDiffOp1D_def]
    have hd2 : Continuous (iteratedDeriv 2 φ) := by
      rw [show iteratedDeriv 2 φ = deriv (deriv φ) from
        funext fun t ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
      exact ((hφ.deriv' (n := 1)).deriv' (n := 0)).continuous
    exact ((continuous_const.mul hd2).add
      (continuous_const.mul (hφ.deriv' (n := 1)).continuous)).add
      (continuous_const.mul hφ.continuous)
  have hIcc := hIoo.of_subset_closure hcont.continuousOn continuousOn_const Set.Ioo_subset_Icc_self
    (closure_Ioo hℓ.ne).ge
  refine ⟨(memEllipticKer_iff _ _ _ _).mpr ⟨(contDiff_lift1D_iff.mpr hφ).continuous.continuousOn,
    contDiffOn_lift1D hφ _, hbc_φ, fun x hx ↦ ?_⟩, hIcc⟩
  rw [flow_param1D_eq_triple A₁, flow_param1D_eq_triple A₂, param1D_sub,
    ellipticOp_param1D_lift1D]
  exact hIcc (Set.Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx))

/-- Section 3.1 Summary Bullet 1 for 1D outward-normal Neumann on `posDiffDomain 1`: any flow
solving `IsLinearParabolicSol` on $C^2$ compatible Neumann initial profiles is identifiable in
the sense of Definition 3.3 (`IsIdentifiableSomeICOn`) over `posDiffDomain 1`. -/
theorem neumann1D_isIdentifiableSomeICOn {ℓ T : ℝ} (hℓ : 0 < ℓ) (hT : 0 < T)
    (flow : (ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) →
      (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
    (hsol : ∀ A ∈ posDiffDomain 1, ∀ u₀ : ℝ → ℝ, ContDiff ℝ 2 u₀ →
      (deriv u₀ 0 = 0 ∧ deriv u₀ ℓ = 0) →
      IsLinearParabolicSol (openInterval1D ℓ) T
        (neumannBC (boundary1D ℓ) (outwardNormal1D ℓ)) A (lift1D u₀) (flow A (lift1D u₀))) :
    IsIdentifiableSomeICOn (openInterval1D ℓ) T flow (posDiffDomain 1) := by
  rw [isIdentifiableSomeICOn_iff]
  intro A₁ hA₁ A₂ hA₂ hne
  have hd₁ : 0 < A₁.1 := mem_posDiffDomain_iff.mp hA₁
  let d₁ := A₁.1; let b₁ := A₁.2.1 0; let c₁ := A₁.2.2
  by_contra! hall
  let φ₀ : ℝ → ℝ := fun _ ↦ 1
  have hφ₀_cd : ContDiff ℝ 2 φ₀ := contDiff_const
  have hbc₀ : neumannBC (boundary1D ℓ) (outwardNormal1D ℓ) (lift1D φ₀) :=
    (neumannBC_lift1D_iff_of_diff hℓ (differentiable_const _ 0) (differentiable_const _ ℓ)).mpr
      ⟨by simp, by simp⟩
  have hsep₀ : IsLinearParabolicSol (openInterval1D ℓ) T
      (neumannBC (boundary1D ℓ) (outwardNormal1D ℓ)) A₁ (lift1D φ₀)
      (fun x t ↦ Real.exp (c₁ * t) * φ₀ (x 0)) := by
    have hs := neumann1D_const_isLinearParabolicSol (T := T) (d := d₁) (b := b₁) (c := c₁)
      (y₀ := 1) hℓ
    have hlift : (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) = lift1D φ₀ :=
      funext fun _ ↦ by simp [lift1D_apply, φ₀]
    have hmul : (fun (_ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) ↦ 1 * Real.exp (c₁ * t)) =
        fun x t ↦ Real.exp (c₁ * t) * φ₀ (x 0) := funext fun _ ↦ funext fun _ ↦ by simp [φ₀]
    dsimp only [d₁, b₁, c₁] at hs
    rwa [← flow_param1D_eq_triple A₁, hlift, hmul] at hs
  have hker₀ := (flow_ker_of_sep_flow hℓ hT (Or.inr (Or.inl rfl)) hd₁ hφ₀_cd hbc₀ hsep₀
    (hsol A₁ hA₁ φ₀ hφ₀_cd ⟨by simp [φ₀], by simp [φ₀]⟩)
    (hsol A₂ hA₂ φ₀ hφ₀_cd ⟨by simp [φ₀], by simp [φ₀]⟩)
    (hall (lift1D φ₀))).2 0 ⟨le_rfl, hℓ.le⟩
  dsimp only [φ₀] at hker₀
  simp only [SturmLiouville.advDiffOp1D_apply, iteratedDeriv_succ, iteratedDeriv_zero,
    deriv_const', deriv_const, mul_zero, add_zero, zero_add, mul_one] at hker₀
  have hc_eq : A₁.2.2 = A₂.2.2 := sub_eq_zero.mp hker₀
  let φ₁ := SturmLiouville.neumannEigenfun1D ℓ d₁ b₁ 1
  let lam₁ := SturmLiouville.dirichletEigenval1D ℓ d₁ b₁ 1
  have hp₁ := (SturmLiouville.isNeumannEigenpair1D_iff _ _ _ _ _).mp
    (SturmLiouville.isNeumannEigenpair1D_neumannEigenfun1D (b := b₁) hd₁ hℓ one_pos)
  have hbc₁ : neumannBC (boundary1D ℓ) (outwardNormal1D ℓ) (lift1D φ₁) :=
    (neumannBC_lift1D_iff_of_diff hℓ (hp₁.1.differentiable (by norm_num) 0)
      (hp₁.1.differentiable (by norm_num) ℓ)).mpr ⟨hp₁.2.2.1, hp₁.2.2.2.1⟩
  have hsep₁ : IsLinearParabolicSol (openInterval1D ℓ) T
      (neumannBC (boundary1D ℓ) (outwardNormal1D ℓ)) A₁ (lift1D φ₁)
      (fun x t ↦ Real.exp ((c₁ - lam₁) * t) * φ₁ (x 0)) := by
    have hs := interval1D_isLinearParabolicSol_sep (Ω := openInterval1D ℓ) (T := T)
      (bc := neumannBC (boundary1D ℓ) (outwardNormal1D ℓ)) (d := d₁) (b := b₁) (c := c₁)
      (c₀ := 1) (μ := c₁ - lam₁) hp₁.1
      (fun a ↦ by
        rw [show (fun s ↦ a * (1 * φ₁ s)) = (a * 1) • φ₁ from
          funext fun _ ↦ (mul_assoc _ _ _).symm]
        refine (neumannBC_lift1D_iff_of_diff hℓ
          ((hp₁.1.const_smul (a * 1)).differentiable (by norm_num) 0)
          ((hp₁.1.const_smul (a * 1)).differentiable (by norm_num) ℓ)).mpr
          ⟨by
            have hd := ((hp₁.1.differentiable (by norm_num) 0).hasDerivAt.const_mul (a * 1)).deriv
            change deriv (fun s ↦ (a * 1) * φ₁ s) 0 = _ at hd
            change deriv (fun s ↦ (a * 1) * φ₁ s) 0 = 0
            rw [hd, hp₁.2.2.1, mul_zero],
          by
            have hd := ((hp₁.1.differentiable (by norm_num) ℓ).hasDerivAt.const_mul (a * 1)).deriv
            change deriv (fun s ↦ (a * 1) * φ₁ s) ℓ = _ at hd
            change deriv (fun s ↦ (a * 1) * φ₁ s) ℓ = 0
            rw [hd, hp₁.2.2.2.1, mul_zero]⟩)
      fun x hx ↦ by
        have hL := hp₁.2.1 (x 0) (Set.Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx))
        rw [SturmLiouville.advDiffOp1D_apply] at hL ⊢; linarith
    simpa only [d₁, b₁, c₁, ← flow_param1D_eq_triple A₁, one_mul, lift1D_def] using hs
  have hode₁ := (flow_ker_of_sep_flow hℓ hT (Or.inr (Or.inl rfl)) hd₁ hp₁.1 hbc₁ hsep₁
    (hsol A₁ hA₁ φ₁ hp₁.1 ⟨hp₁.2.2.1, hp₁.2.2.2.1⟩)
    (hsol A₂ hA₂ φ₁ hp₁.1 ⟨hp₁.2.2.1, hp₁.2.2.2.1⟩) (hall (lift1D φ₁))).2
  rw [hc_eq, sub_self] at hode₁
  obtain ⟨⟨s₁, hs₁, hpos₁⟩, ⟨s₂, hs₂, hneg₂⟩⟩ :=
    SturmLiouville.exists_pos_and_neg_neumannEigenfun1D_of_pos (b := b₁) hd₁ hℓ one_pos
  change 0 < φ₁ s₁ at hpos₁; change φ₁ s₂ < 0 at hneg₂
  have hconst_contra : (∃ α : ℝ, ∀ s ∈ Set.Icc 0 ℓ, φ₁ s = α) → False := by
    rintro ⟨α, hα⟩
    have h1 := hα s₁ (Set.Ioo_subset_Icc_self hs₁)
    have h2 := hα s₂ (Set.Ioo_subset_Icc_self hs₂)
    linarith
  rcases lt_trichotomy (A₁.1 - A₂.1) 0 with hd_neg | hd_zero | hd_pos
  · have hode_neg : ∀ s ∈ Set.Icc 0 ℓ,
        SturmLiouville.advDiffOp1D (A₂.1 - A₁.1) (A₂.2.1 0 - A₁.2.1 0) 0 φ₁ s = 0 := by
      intro s hs; have h := hode₁ s hs; rw [SturmLiouville.advDiffOp1D_apply] at h ⊢; linarith
    obtain ⟨α, hα⟩ := SturmLiouville.exists_smul_eq_of_advDiffOp1D_eq_zero (d := A₂.1 - A₁.1)
      (b := A₂.2.1 0 - A₁.2.1 0) (c := 0) (φ₁ := φ₀) (by linarith) hφ₀_cd hp₁.1
      (fun s _ ↦ by dsimp [φ₀]; simp [SturmLiouville.advDiffOp1D_apply, iteratedDeriv_succ])
      hode_neg
      ⟨0, ⟨le_rfl, hℓ.le⟩, by
        rw [TauCeti.scalarWronskian_apply, hp₁.2.2.1]; dsimp [φ₀]; simp⟩
      ⟨0, ⟨le_rfl, hℓ.le⟩, by dsimp [φ₀]; simp⟩
    exact hconst_contra ⟨α, fun s hs ↦ by
      have h := hα s hs; dsimp only [φ₀] at h; rwa [mul_one] at h⟩
  · have hb_ne : A₁.2.1 0 - A₂.2.1 0 ≠ 0 := fun hb ↦ hne (Prod.ext (sub_eq_zero.mp hd_zero)
      (Prod.ext (by ext i; fin_cases i; exact sub_eq_zero.mp hb) hc_eq))
    have hderiv0 : ∀ s ∈ Set.Icc 0 ℓ, deriv φ₁ s = 0 := fun s hs ↦ by
      have h := hode₁ s hs
      rw [hd_zero, SturmLiouville.advDiffOp1D_apply, zero_mul, zero_mul, zero_add, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hb_ne
    have hconst_oo : ∀ s ∈ Set.Ioo 0 ℓ, φ₁ s = φ₁ (ℓ / 2) := fun s hs ↦
      IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
        (hp₁.1.differentiable (by norm_num)).differentiableOn
        (fun t ht ↦ hderiv0 t (Set.Ioo_subset_Icc_self ht)) hs ⟨half_pos hℓ, half_lt_self hℓ⟩
    have hconst_cc : Set.EqOn φ₁ (fun _ ↦ φ₁ (ℓ / 2)) (Set.Icc 0 ℓ) :=
      Set.EqOn.of_subset_closure hconst_oo hp₁.1.continuous.continuousOn continuousOn_const
        Set.Ioo_subset_Icc_self (closure_Ioo hℓ.ne).ge
    exact hconst_contra ⟨φ₁ (ℓ / 2), fun s hs ↦ hconst_cc hs⟩
  · obtain ⟨α, hα⟩ := SturmLiouville.exists_smul_eq_of_advDiffOp1D_eq_zero
      (d := A₁.1 - A₂.1) (b := A₁.2.1 0 - A₂.2.1 0) (c := 0) (φ₁ := φ₀) hd_pos hφ₀_cd hp₁.1
      (fun s _ ↦ by dsimp [φ₀]; simp [SturmLiouville.advDiffOp1D_apply, iteratedDeriv_succ])
      hode₁
      ⟨0, ⟨le_rfl, hℓ.le⟩, by
        rw [TauCeti.scalarWronskian_apply, hp₁.2.2.1]; dsimp [φ₀]; simp⟩
      ⟨0, ⟨le_rfl, hℓ.le⟩, by dsimp [φ₀]; simp⟩
    exact hconst_contra ⟨α, fun s hs ↦ by
      have h := hα s hs; dsimp only [φ₀] at h; rwa [mul_one] at h⟩

/-- Zero-hypothesis practical Neumann some-IC identifiability for `classicalFlow1D` on
drift-free parameters `{A ∈ posDiffDomain 1 | A.2.1 = 0}` using
$u_0(x) = 1 + \cos(\pi x_0 / \ell)$. -/
theorem neumann1D_noDrift_isIdentifiableSomeICOn {ℓ T : ℝ} (hℓ : 0 < ℓ) (hT : 0 < T) :
    IsIdentifiableSomeICOn (openInterval1D ℓ) T
      (classicalFlow1D (openInterval1D ℓ) T (neumannBC (boundary1D ℓ) (outwardNormal1D ℓ)))
      {A ∈ posDiffDomain 1 | A.2.1 = 0} := by
  rw [isIdentifiableSomeICOn_iff]
  rintro A₁ ⟨hA₁, hb₁⟩ A₂ ⟨hA₂, hb₂⟩ hne
  have hd₁ : 0 < A₁.1 := mem_posDiffDomain_iff.mp hA₁
  have hd₂ : 0 < A₂.1 := mem_posDiffDomain_iff.mp hA₂
  let ω := Real.pi / ℓ
  let φ₁ : ℝ → ℝ := fun _ ↦ 1
  let φ₂ : ℝ → ℝ := fun s ↦ Real.cos (ω * s)
  let u₀ : EuclideanSpace ℝ (Fin 1) → ℝ := lift1D (fun s ↦ φ₁ s + φ₂ s)
  let usol : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun d c x t ↦
    Real.exp (c * t) + Real.exp ((c - d * ω ^ 2) * t) * Real.cos (ω * x 0)
  have husol : ∀ d c : ℝ, IsLinearParabolicSol (openInterval1D ℓ) T
      (neumannBC (boundary1D ℓ) (outwardNormal1D ℓ)) (param1D d 0 c) u₀ (usol d c) :=
    fun d c ↦ by
      have hs1 := neumann1D_const_isLinearParabolicSol (T := T) (d := d) (b := 0) (c := c)
        (y₀ := 1) hℓ
      have hφ₂ : ContDiff ℝ 2 φ₂ := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
      have hbc₂ : ∀ a : ℝ, neumannBC (boundary1D ℓ) (outwardNormal1D ℓ)
          (lift1D (fun s ↦ a * (1 * φ₂ s))) := fun a ↦ by
        have hd_s : ∀ s : ℝ, deriv (fun t ↦ a * (1 * φ₂ t)) s =
            -(a * ω * Real.sin (ω * s)) := fun s ↦ by
          have hd0 := ((flow_hasDerivAt_cos_mul ω s).const_mul (a * 1)).deriv
          rw [show (fun t ↦ a * 1 * φ₂ t) = fun t ↦ a * (1 * φ₂ t) from
            funext fun _ ↦ mul_assoc _ _ _] at hd0
          rw [hd0]; ring
        have hdiff_s : ∀ s : ℝ, DifferentiableAt ℝ (fun t ↦ a * (1 * φ₂ t)) s :=
          fun s ↦ ((hφ₂.differentiable (by norm_num) s).const_mul 1).const_mul a
        rw [neumannBC_lift1D_iff_of_diff hℓ (hdiff_s 0) (hdiff_s ℓ), hd_s 0, hd_s ℓ]
        simp [ω, div_mul_cancel₀ _ hℓ.ne']
      have hs2 := interval1D_isLinearParabolicSol_sep (Ω := openInterval1D ℓ) (T := T)
        (bc := neumannBC (boundary1D ℓ) (outwardNormal1D ℓ)) (d := d) (b := 0) (c := c)
        (c₀ := 1) (μ := c - d * ω ^ 2) hφ₂ hbc₂ fun x _ ↦ by
          have hid2 : iteratedDeriv 2 φ₂ (x 0) = -(ω ^ 2 * φ₂ (x 0)) := by
            rw [iteratedDeriv_succ, iteratedDeriv_one,
              show deriv φ₂ = fun s ↦ -ω * Real.sin (ω * s) from
                funext fun s ↦ by rw [(flow_hasDerivAt_cos_mul ω s).deriv]; ring]
            convert ((flow_hasDerivAt_sin_mul ω (x 0)).const_mul (-ω)).deriv using 1
            dsimp [φ₂]; ring
          rw [SturmLiouville.advDiffOp1D_apply, zero_mul, add_zero, hid2]; ring
      rw [isLinearParabolicSol_iff] at hs1 hs2 ⊢
      have hcont_add : ContinuousOn (Function.uncurry (usol d c))
          (closure (openInterval1D ℓ) ×ˢ Set.Ico 0 T) := by
        have hfn : Function.uncurry (usol d c) =
            (Function.uncurry fun (_ : EuclideanSpace ℝ (Fin 1)) t ↦ 1 * Real.exp (c * t)) +
              (Function.uncurry fun x t ↦ 1 * Real.exp ((c - d * ω ^ 2) * t) * φ₂ (x 0)) :=
          funext fun ⟨x, t⟩ ↦ by simp [usol, φ₂]
        rw [hfn]; exact hs1.1.add hs2.1
      refine ⟨hcont_add, fun t ht ↦ ?_, fun x hx t ht ↦ ?_, fun t ht ↦ ?_, fun x hx ↦ ?_⟩
      · have hfn_t : (fun y ↦ usol d c y t) =
            (fun _ ↦ (1 : ℝ) * Real.exp (c * t)) +
              (fun y ↦ 1 * Real.exp ((c - d * ω ^ 2) * t) * φ₂ (y 0)) :=
          funext fun y ↦ by simp [usol, φ₂]
        rw [hfn_t]
        exact ⟨(hs1.2.1 t ht).1.add (hs2.2.1 t ht).1, (hs1.2.1 t ht).2.add (hs2.2.1 t ht).2⟩
      · have hopen := (isOpen_openInterval1D ℓ).mem_nhds hx
        have heq_f : (fun y ↦ usol d c y t) =
            (fun _ ↦ (1 : ℝ) * Real.exp (c * t)) +
              (fun y ↦ 1 * Real.exp ((c - d * ω ^ 2) * t) * φ₂ (y 0)) :=
          funext fun y ↦ by simp [usol, φ₂]
        rw [heq_f, ellipticOp_fun_add _ ((hs1.2.1 t ht).2.contDiffAt hopen)
          ((hs2.2.1 t ht).2.contDiffAt hopen)]
        exact ((hs1.2.2.1 x hx t ht).add (hs2.2.2.1 x hx t ht)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by simp [usol, φ₂])
      · rw [neumannBC_iff]; intro x hx
        have h1 := (neumannBC_iff _ _ _).mp (hs1.2.2.2.1 t ht) x hx
        have h2 := (neumannBC_iff _ _ _).mp (hs2.2.2.2.1 t ht) x hx
        have hfn_t : (fun y ↦ usol d c y t) =
            (fun _ ↦ 1 * Real.exp (c * t)) +
              (fun y ↦ 1 * Real.exp ((c - d * ω ^ 2) * t) * φ₂ (y 0)) :=
          funext fun y ↦ by simp [usol, φ₂]
        rw [hfn_t]
        refine ⟨h1.1.add h2.1, ?_⟩
        rw [TauCeti.gradient_add h1.1 h2.1, inner_add_left, h1.2, h2.2, add_zero]
      · have h1 := hs1.2.2.2.2 x hx; have h2 := hs2.2.2.2.2 x hx
        refine ⟨?_, ?_⟩
        · simp [usol, φ₁, φ₂, u₀, lift1D_apply]
        · have hfn_x : usol d c x =
              (fun t ↦ 1 * Real.exp (c * t)) +
                fun t ↦ 1 * Real.exp ((c - d * ω ^ 2) * t) * φ₂ (x 0) :=
            funext fun _ ↦ by simp [usol, φ₂]
          rw [hfn_x]; exact h1.2.add h2.2
  refine ⟨u₀, ?_⟩
  by_contra! hall
  have h1 := husol A₁.1 A₁.2.2
  have h2 := husol A₂.1 A₂.2.2
  rw [flow_param1D_zero_eq hb₁] at h1
  rw [flow_param1D_zero_eq hb₂] at h2
  let x₁ := euclideanFin1EquivReal.symm (ℓ / 3)
  let x₂ := euclideanFin1EquivReal.symm (2 * ℓ / 3)
  have hx₁ : x₁ ∈ openInterval1D ℓ := mem_openInterval1D_iff.mpr (by
    dsimp [x₁]; rw [euclideanFin1EquivReal_symm_apply]; exact ⟨by linarith, by linarith⟩)
  have hx₂ : x₂ ∈ openInterval1D ℓ := mem_openInterval1D_iff.mpr (by
    dsimp [x₂]; rw [euclideanFin1EquivReal_symm_apply]; exact ⟨by linarith, by linarith⟩)
  have ht : T / 2 ∈ Set.Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  have heq_eval (x) (hx : x ∈ openInterval1D ℓ) :
      usol A₁.1 A₁.2.2 x (T / 2) = usol A₂.1 A₂.2.2 x (T / 2) :=
    (classicalFlow1D_agrees hℓ (Or.inr (Or.inl rfl)) hd₁ h1 x (subset_closure hx)
      (T / 2) ⟨ht.1.le, ht.2⟩).symm.trans ((hall x hx (T / 2) ht).trans
        (classicalFlow1D_agrees hℓ (Or.inr (Or.inl rfl)) hd₂ h2 x (subset_closure hx)
          (T / 2) ⟨ht.1.le, ht.2⟩))
  have e1 := heq_eval x₁ hx₁; have e2 := heq_eval x₂ hx₂
  have hc1 : Real.cos (ω * x₁ 0) = 1 / 2 := by
    simp only [ω, x₁, euclideanFin1EquivReal_symm_apply,
      show Real.pi / ℓ * (ℓ / 3) = Real.pi / 3 by field_simp [hℓ.ne'], Real.cos_pi_div_three]
  have hc2 : Real.cos (ω * x₂ 0) = -(1 / 2) := by
    rw [show ω * x₂ 0 = Real.pi - Real.pi / 3 by
        dsimp [ω, x₂]; rw [euclideanFin1EquivReal_symm_apply]; field_simp [hℓ.ne']; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  dsimp only [usol] at e1 e2; rw [hc1] at e1; rw [hc2] at e2
  have hc_eq : A₁.2.2 = A₂.2.2 := mul_right_cancel₀ (half_pos hT).ne'
    (Real.exp_injective (by linarith : Real.exp (A₁.2.2 * (T / 2)) = Real.exp (A₂.2.2 * (T / 2))))
  have hexp_diff :
      Real.exp ((A₁.2.2 - A₁.1 * ω ^ 2) * (T / 2)) =
        Real.exp ((A₂.2.2 - A₂.1 * ω ^ 2) * (T / 2)) := by linarith
  have hrate := mul_right_cancel₀ (half_pos hT).ne' (Real.exp_injective hexp_diff)
  have hω_ne : ω ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero Real.pi_ne_zero hℓ.ne')
  have hd_eq : A₁.1 = A₂.1 :=
    mul_right_cancel₀ hω_ne (by linarith : A₁.1 * ω ^ 2 = A₂.1 * ω ^ 2)
  exact hne (Prod.ext hd_eq (Prod.ext (hb₁.trans hb₂.symm) hc_eq))

private lemma flow_robin1D_contradict_of_two_ker {ℓ σ : ℝ} (hℓ : 0 < ℓ) (hσ : 0 < σ)
    {d₁ b₁ lam₀ lam₁ : ℝ} {φ₀ φ₁ : ℝ → ℝ} (hlam : lam₀ < lam₁)
    (hp₀ : SturmLiouville.IsRobinEigenpair1D ℓ σ d₁ b₁ lam₀ φ₀)
    (hp₁ : SturmLiouville.IsRobinEigenpair1D ℓ σ d₁ b₁ lam₁ φ₁)
    {A₁ A₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hne : A₁ ≠ A₂)
    (hker₀ : MemEllipticKer (openInterval1D ℓ)
      (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) (A₁ - A₂) (lift1D φ₀))
    (hker₁ : MemEllipticKer (openInterval1D ℓ)
      (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) (A₁ - A₂) (lift1D φ₁)) :
    False := by
  have hφ₀ := (SturmLiouville.isRobinEigenpair1D_iff _ _ _ _ _ _).mp hp₀
  have hφ₁ := (SturmLiouville.isRobinEigenpair1D_iff _ _ _ _ _ _).mp hp₁
  have hne_oo : ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → (∃ s ∈ Set.Icc 0 ℓ, φ s ≠ 0) →
      ∃ s₀ ∈ Set.Ioo 0 ℓ, φ s₀ ≠ 0 := fun φ hφ ⟨s, hs, hs_ne⟩ ↦ by
    by_contra hall; push Not at hall
    exact hs_ne (Set.EqOn.of_subset_closure hall hφ.continuous.continuousOn continuousOn_const
      Set.Ioo_subset_Icc_self (closure_Ioo hℓ.ne).ge hs)
  obtain ⟨s₀, hs₀_oo, hs₀_ne⟩ := hne_oo φ₀ hφ₀.1 hφ₀.2.2.2.2
  let x₀ := euclideanFin1EquivReal.symm s₀
  have hx₀ : x₀ ∈ openInterval1D ℓ := mem_openInterval1D_iff.mpr
    (by dsimp [x₀]; rw [euclideanFin1EquivReal_symm_apply]; exact hs₀_oo)
  have hx₀_ne : lift1D φ₀ x₀ ≠ 0 := by simpa [lift1D_apply, x₀] using hs₀_ne
  have hsub_eq : A₁ - A₂ = param1D (A₁.1 - A₂.1) (A₁.2.1 0 - A₂.2.1 0) (A₁.2.2 - A₂.2.2) := by
    rw [← param1D_sub, ← flow_param1D_eq_triple A₁, ← flow_param1D_eq_triple A₂]
  have h_one_dim : ∀ {B : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ},
      0 < B.1 → MemEllipticKer (openInterval1D ℓ)
        (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) B (lift1D φ₀) →
      MemEllipticKer (openInterval1D ℓ)
        (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) B (lift1D φ₁) → False :=
    fun {B} hB hk₀ hk₁ ↦ by
      have hB_eq := flow_param1D_eq_triple B
      rw [hB_eq] at hk₀ hk₁
      obtain ⟨α, hα⟩ := robin1D_outward_eigenspace_one_dim hℓ hσ.ne' hB hk₀
        ⟨x₀, hx₀, hx₀_ne⟩ hk₁
      have hα_eq : ∀ s ∈ Set.Icc 0 ℓ, φ₁ s = α * φ₀ s := fun s hs ↦ by
        have hx := hα (euclideanFin1EquivReal.symm s) (by rw [closure_openInterval1D hℓ]; simpa)
        simpa only [lift1D_apply, euclideanFin1EquivReal_symm_apply] using hx
      let y : ℝ → ℝ := fun s ↦ φ₁ s - α * φ₀ s
      have hy_zero : Set.EqOn y 0 (Set.Ioo 0 ℓ) :=
        fun s hs ↦ sub_eq_zero.mpr (hα_eq s (Set.Ioo_subset_Icc_self hs))
      have hy_nhds : y =ᶠ[nhds s₀] 0 :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs₀_oo) hy_zero
      have hy_d1 : deriv y s₀ = 0 := by rw [hy_nhds.deriv_eq]; simp
      have hy_d2 : iteratedDeriv 2 y s₀ = 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hev_d1 : deriv y =ᶠ[nhds s₀] 0 := by
          filter_upwards [isOpen_Ioo.mem_nhds hs₀_oo] with s hs
          have hy_s : y =ᶠ[nhds s] 0 := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hy_zero
          rw [hy_s.deriv_eq]; simp
        rw [hev_d1.deriv_eq]; simp
      have hy_op : SturmLiouville.advDiffOp1D d₁ b₁ lam₁ y s₀ = 0 := by
        rw [SturmLiouville.advDiffOp1D_apply, hy_d1, hy_d2, hy_zero hs₀_oo]; simp
      have hy_split : SturmLiouville.advDiffOp1D d₁ b₁ lam₁ y s₀ =
          SturmLiouville.advDiffOp1D d₁ b₁ lam₁ φ₁ s₀ -
            α * SturmLiouville.advDiffOp1D d₁ b₁ lam₁ φ₀ s₀ := by
        have hsub : y = φ₁ - α • φ₀ := funext fun _ ↦ rfl
        rw [hsub, SturmLiouville.advDiffOp1D_fun_sub d₁ b₁ lam₁ (φ₁ := φ₁) (φ₂ := α • φ₀)
            hφ₁.1.contDiffAt (hφ₀.1.const_smul α).contDiffAt,
          SturmLiouville.advDiffOp1D_fun_smul _ _ _ α hφ₀.1.contDiffAt]
      have h0_s₀ := hφ₀.2.1 s₀ (Set.Ioo_subset_Icc_self hs₀_oo)
      have h1_s₀ := hφ₁.2.1 s₀ (Set.Ioo_subset_Icc_self hs₀_oo)
      have hshift : SturmLiouville.advDiffOp1D d₁ b₁ lam₁ φ₀ s₀ = (lam₁ - lam₀) * φ₀ s₀ := by
        rw [SturmLiouville.advDiffOp1D_apply] at h0_s₀ ⊢; linarith
      rw [hy_split, h1_s₀, hshift, zero_sub, neg_eq_zero] at hy_op
      have hα0 : α = 0 :=
        (mul_eq_zero.mp hy_op).resolve_right (mul_ne_zero (sub_ne_zero.mpr hlam.ne') hs₀_ne)
      obtain ⟨s₁, hs₁, hs₁_ne⟩ := hφ₁.2.2.2.2
      exact hs₁_ne (by rw [hα_eq s₁ hs₁, hα0, zero_mul])
  rcases lt_trichotomy (A₁.1 - A₂.1) 0 with hd_neg | hd_zero | hd_pos
  · exact h_one_dim (B := A₂ - A₁) (by change 0 < A₂.1 - A₁.1; linarith)
      ((memEllipticKer_neg_iff ..).mp (by rwa [neg_sub]))
      ((memEllipticKer_neg_iff ..).mp (by rwa [neg_sub]))
  · rw [hsub_eq, hd_zero] at hker₀
    by_cases hb : A₁.2.1 0 - A₂.2.1 0 ≠ 0
    · exact hx₀_ne (robin1D_outward_zero_diff_trivial hℓ hb hker₀ x₀ (subset_closure hx₀))
    · push Not at hb
      have hc_ne : A₁.2.2 - A₂.2.2 ≠ 0 := fun hc ↦ hne (by
        rw [flow_param1D_eq_triple A₁, flow_param1D_eq_triple A₂, param1D_inj]
        exact ⟨sub_eq_zero.mp hd_zero, sub_eq_zero.mp hb, sub_eq_zero.mp hc⟩)
      have hode := ((memEllipticKer_iff _ _ _ _).mp hker₀).2.2.2 x₀ hx₀
      rw [hb, ellipticOp_param1D_lift1D, SturmLiouville.advDiffOp1D_apply, zero_mul, zero_mul,
        add_zero, zero_add] at hode
      exact hx₀_ne (by simpa [lift1D_apply, x₀] using (mul_eq_zero.mp hode).resolve_left hc_ne)
  · exact h_one_dim hd_pos hker₀ hker₁

/-- Section 3.1 Summary Bullet 1 for 1D outward-normal Robin on `posDiffDomain 1` ($\sigma > 0$).
-/
theorem robin1D_isIdentifiableSomeICOn {ℓ σ T : ℝ} (hℓ : 0 < ℓ) (hσ : 0 < σ) (hT : 0 < T)
    (flow : (ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) →
      (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
    (hsol : ∀ A ∈ posDiffDomain 1, ∀ u₀ : ℝ → ℝ, ContDiff ℝ 2 u₀ →
      (u₀ 0 - σ * deriv u₀ 0 = 0 ∧ u₀ ℓ + σ * deriv u₀ ℓ = 0) →
      IsLinearParabolicSol (openInterval1D ℓ) T
        (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) A (lift1D u₀) (flow A (lift1D u₀))) :
    IsIdentifiableSomeICOn (openInterval1D ℓ) T flow (posDiffDomain 1) := by
  rw [isIdentifiableSomeICOn_iff]
  intro A₁ hA₁ A₂ hA₂ hne
  have hd₁ : 0 < A₁.1 := mem_posDiffDomain_iff.mp hA₁
  let d₁ := A₁.1; let b₁ := A₁.2.1 0; let c₁ := A₁.2.2
  obtain ⟨lam, hmono, _, _, heig, _⟩ := SturmLiouville.exists_robinEigenvalue1D_seq hℓ hσ hd₁ b₁
  obtain ⟨φ₀, hp₀⟩ := (SturmLiouville.isRobinEigenvalue1D_iff ℓ σ d₁ b₁ (lam 0)).mp (heig 0)
  obtain ⟨φ₁, hp₁⟩ := (SturmLiouville.isRobinEigenvalue1D_iff ℓ σ d₁ b₁ (lam 1)).mp (heig 1)
  have hker_of : ∀ (l : ℝ) (φ : ℝ → ℝ), SturmLiouville.IsRobinEigenpair1D ℓ σ d₁ b₁ l φ →
      (∀ x ∈ openInterval1D ℓ, ∀ t ∈ Set.Ioo 0 T,
        flow A₁ (lift1D φ) x t = flow A₂ (lift1D φ) x t) →
      MemEllipticKer (openInterval1D ℓ)
        (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) (A₁ - A₂) (lift1D φ) :=
    fun l φ hp hall_φ ↦ by
      have hφ := (SturmLiouville.isRobinEigenpair1D_iff _ _ _ _ _ _).mp hp
      have hbc_φ : robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ (lift1D φ) :=
        (robinBC_outward_lift1D_iff_of_diff hℓ σ (hφ.1.differentiable (by norm_num) 0)
          (hφ.1.differentiable (by norm_num) ℓ)).mpr ⟨hφ.2.2.1, hφ.2.2.2.1⟩
      have hsep : IsLinearParabolicSol (openInterval1D ℓ) T
          (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) A₁ (lift1D φ)
          (fun x t ↦ Real.exp ((c₁ - l) * t) * φ (x 0)) := by
        have hs := interval1D_isLinearParabolicSol_sep (Ω := openInterval1D ℓ) (T := T)
          (bc := robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) (d := d₁) (b := b₁) (c := c₁)
          (c₀ := 1) (μ := c₁ - l) hφ.1
          (fun a ↦ by
            rw [show (fun s ↦ a * (1 * φ s)) = fun s ↦ (a * 1) • φ s from
              funext fun _ ↦ (mul_assoc _ _ _).symm]
            refine (robinBC_outward_lift1D_iff_of_diff hℓ σ
              ((hφ.1.const_smul (a * 1)).differentiable (by norm_num) 0)
              ((hφ.1.const_smul (a * 1)).differentiable (by norm_num) ℓ)).mpr
              ⟨by
                have hd :=
                  ((hφ.1.differentiable (by norm_num) 0).hasDerivAt.const_mul (a * 1)).deriv
                change deriv (fun y ↦ (a * 1) • φ y) 0 = _ at hd
                rw [hd]; linear_combination (a * 1) * hφ.2.2.1,
              by
                have hd :=
                  ((hφ.1.differentiable (by norm_num) ℓ).hasDerivAt.const_mul (a * 1)).deriv
                change deriv (fun y ↦ (a * 1) • φ y) ℓ = _ at hd
                rw [hd]; linear_combination (a * 1) * hφ.2.2.2.1⟩)
          fun x hx ↦ by
            have hL := hφ.2.1 (x 0) (Set.Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx))
            rw [SturmLiouville.advDiffOp1D_apply] at hL ⊢; linarith
        simpa only [d₁, b₁, c₁, ← flow_param1D_eq_triple A₁, one_mul, lift1D_def] using hs
      exact (flow_ker_of_sep_flow hℓ hT (Or.inr (Or.inr ⟨σ, hσ.le, rfl⟩)) hd₁ hφ.1 hbc_φ hsep
        (hsol A₁ hA₁ φ hφ.1 ⟨hφ.2.2.1, hφ.2.2.2.1⟩)
        (hsol A₂ hA₂ φ hφ.1 ⟨hφ.2.2.1, hφ.2.2.2.1⟩) hall_φ).1
  by_contra! hall
  exact flow_robin1D_contradict_of_two_ker hℓ hσ (hmono zero_lt_one) hp₀ hp₁ hne
    (hker_of (lam 0) φ₀ hp₀ (hall (lift1D φ₀)))
    (hker_of (lam 1) φ₁ hp₁ (hall (lift1D φ₁)))

/-- Zero-hypothesis practical outward-normal Robin some-IC identifiability for `classicalFlow1D`
on drift-free parameters `{A ∈ posDiffDomain 1 | A.2.1 = 0}` ($\sigma > 0$). -/
theorem robin1D_noDrift_isIdentifiableSomeICOn {ℓ σ T : ℝ} (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hT : 0 < T) :
    IsIdentifiableSomeICOn (openInterval1D ℓ) T
      (classicalFlow1D (openInterval1D ℓ) T
        (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ))
      {A ∈ posDiffDomain 1 | A.2.1 = 0} := by
  rw [isIdentifiableSomeICOn_iff]
  rintro A₁ ⟨hA₁, hb₁⟩ A₂ ⟨hA₂, hb₂⟩ hne
  have hd₁ : 0 < A₁.1 := mem_posDiffDomain_iff.mp hA₁
  have hd₂ : 0 < A₂.1 := mem_posDiffDomain_iff.mp hA₂
  obtain ⟨lam, hmono, _, _, heig, _⟩ :=
    SturmLiouville.exists_robinEigenvalue1D_seq hℓ hσ zero_lt_one 0
  obtain ⟨φ₀, hp₀⟩ := (SturmLiouville.isRobinEigenvalue1D_iff ℓ σ 1 0 (lam 0)).mp (heig 0)
  obtain ⟨φ₁, hp₁⟩ := (SturmLiouville.isRobinEigenvalue1D_iff ℓ σ 1 0 (lam 1)).mp (heig 1)
  have hφ₀ := (SturmLiouville.isRobinEigenpair1D_iff _ _ _ _ _ _).mp hp₀
  have hφ₁ := (SturmLiouville.isRobinEigenpair1D_iff _ _ _ _ _ _).mp hp₁
  let u₀ := lift1D (fun s ↦ φ₀ s + φ₁ s)
  let uSol : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun d c x t ↦
    Real.exp ((c - d * lam 0) * t) * φ₀ (x 0) + Real.exp ((c - d * lam 1) * t) * φ₁ (x 0)
  have huSol : ∀ d c : ℝ, IsLinearParabolicSol (openInterval1D ℓ) T
      (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) (param1D d 0 c) u₀ (uSol d c) :=
    fun d c ↦ by
      have hsingle : ∀ l : ℝ, ∀ φ : ℝ → ℝ, SturmLiouville.IsRobinEigenpair1D ℓ σ 1 0 l φ →
          IsLinearParabolicSol (openInterval1D ℓ) T
            (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) (param1D d 0 c) (lift1D φ)
            (fun x t ↦ Real.exp ((c - d * l) * t) * φ (x 0)) := fun l φ hp ↦ by
        have hφ := (SturmLiouville.isRobinEigenpair1D_iff _ _ _ _ _ _).mp hp
        have hs := interval1D_isLinearParabolicSol_sep (Ω := openInterval1D ℓ) (T := T)
          (bc := robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) (d := d) (b := 0) (c := c)
          (c₀ := 1) (μ := c - d * l) hφ.1
          (fun a ↦ by
            rw [show (fun s ↦ a * (1 * φ s)) = fun s ↦ (a * 1) • φ s from
              funext fun _ ↦ (mul_assoc _ _ _).symm]
            refine (robinBC_outward_lift1D_iff_of_diff hℓ σ
              ((hφ.1.const_smul (a * 1)).differentiable (by norm_num) 0)
              ((hφ.1.const_smul (a * 1)).differentiable (by norm_num) ℓ)).mpr
              ⟨by
                have hd :=
                  ((hφ.1.differentiable (by norm_num) 0).hasDerivAt.const_mul (a * 1)).deriv
                change deriv (fun y ↦ (a * 1) • φ y) 0 = _ at hd
                rw [hd]; linear_combination (a * 1) * hφ.2.2.1,
              by
                have hd :=
                  ((hφ.1.differentiable (by norm_num) ℓ).hasDerivAt.const_mul (a * 1)).deriv
                change deriv (fun y ↦ (a * 1) • φ y) ℓ = _ at hd
                rw [hd]; linear_combination (a * 1) * hφ.2.2.2.1⟩)
          fun x hx ↦ by
            have hL := hφ.2.1 (x 0) (Set.Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx))
            rw [SturmLiouville.advDiffOp1D_apply, zero_mul, add_zero, one_mul] at hL
            rw [SturmLiouville.advDiffOp1D_apply, zero_mul, add_zero]
            linear_combination d * hL
        simpa only [one_mul, lift1D_def] using hs
      have h0 := hsingle (lam 0) φ₀ hp₀; have h1 := hsingle (lam 1) φ₁ hp₁
      rw [isLinearParabolicSol_iff] at h0 h1 ⊢
      have hcont : ContinuousOn (Function.uncurry (uSol d c))
          (closure (openInterval1D ℓ) ×ˢ Set.Ico 0 T) := by
        have hfn : Function.uncurry (uSol d c) =
            (Function.uncurry fun x t ↦ Real.exp ((c - d * lam 0) * t) * φ₀ (x 0)) +
              (Function.uncurry fun x t ↦ Real.exp ((c - d * lam 1) * t) * φ₁ (x 0)) :=
          funext fun ⟨x, t⟩ ↦ rfl
        rw [hfn]; exact h0.1.add h1.1
      refine ⟨hcont, fun t ht ↦ ?_, fun x hx t ht ↦ ?_, fun t ht ↦ ?_, fun x hx ↦ ?_⟩
      · have hfn_t : (fun y ↦ uSol d c y t) =
            (fun y ↦ Real.exp ((c - d * lam 0) * t) * φ₀ (y 0)) +
              (fun y ↦ Real.exp ((c - d * lam 1) * t) * φ₁ (y 0)) := funext fun _ ↦ rfl
        rw [hfn_t]
        exact ⟨(h0.2.1 t ht).1.add (h1.2.1 t ht).1, (h0.2.1 t ht).2.add (h1.2.1 t ht).2⟩
      · have hopen := (isOpen_openInterval1D ℓ).mem_nhds hx
        have hfn_t : (fun y ↦ uSol d c y t) =
            (fun y ↦ Real.exp ((c - d * lam 0) * t) * φ₀ (y 0)) +
              (fun y ↦ Real.exp ((c - d * lam 1) * t) * φ₁ (y 0)) := funext fun _ ↦ rfl
        rw [hfn_t, ellipticOp_fun_add _ ((h0.2.1 t ht).2.contDiffAt hopen)
          ((h1.2.1 t ht).2.contDiffAt hopen)]
        exact (h0.2.2.1 x hx t ht).add (h1.2.2.1 x hx t ht)
      · rw [robinBC_iff]; intro x hx
        have b0 := (robinBC_iff _ _ _ _).mp (h0.2.2.2.1 t ht) x hx
        have b1 := (robinBC_iff _ _ _ _).mp (h1.2.2.2.1 t ht) x hx
        have hfn_t : (fun y ↦ uSol d c y t) =
            (fun y ↦ Real.exp ((c - d * lam 0) * t) * φ₀ (y 0)) +
              (fun y ↦ Real.exp ((c - d * lam 1) * t) * φ₁ (y 0)) := funext fun _ ↦ rfl
        rw [hfn_t]
        refine ⟨fun hσ0 ↦ (b0.1 hσ0).add (b1.1 hσ0), ?_⟩
        rw [TauCeti.gradient_add (b0.1 hσ.ne') (b1.1 hσ.ne'), inner_add_left]
        dsimp only [uSol] at b0 b1 ⊢
        linarith [b0.2, b1.2]
      · have i0 := h0.2.2.2.2 x hx; have i1 := h1.2.2.2.2 x hx
        exact ⟨by simp [uSol, u₀, lift1D_apply], i0.2.add i1.2⟩
  refine ⟨u₀, ?_⟩
  by_contra! hall
  have hs1 := huSol A₁.1 A₁.2.2; have hs2 := huSol A₂.1 A₂.2.2
  rw [flow_param1D_zero_eq hb₁] at hs1; rw [flow_param1D_zero_eq hb₂] at hs2
  have heq_u2 : ∀ x ∈ openInterval1D ℓ, ∀ t ∈ Set.Ioo 0 T,
      uSol A₁.1 A₁.2.2 x t =
        classicalFlow1D (openInterval1D ℓ) T
          (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) A₂ u₀ x t := fun x hx t ht ↦
    (classicalFlow1D_agrees hℓ (Or.inr (Or.inr ⟨σ, hσ.le, rfl⟩)) hd₁ hs1 x
      (subset_closure hx) t ⟨ht.1.le, ht.2⟩).symm.trans (hall x hx t ht)
  have hs1_as_2 := flow_common_sol_from_flow (isOpen_openInterval1D ℓ)
    (fun A _ ↦ uSol A.1 A.2.2) hs1 hs2 fun x hx t ht ↦ (heq_u2 x hx t ht).trans
      (classicalFlow1D_agrees hℓ (Or.inr (Or.inr ⟨σ, hσ.le, rfl⟩)) hd₂ hs2 x
        (subset_closure hx) t ⟨ht.1.le, ht.2⟩)
  have ht1 : T / 3 ∈ Set.Ioo 0 T := ⟨by linarith, by linarith⟩
  have ht2 : 2 * T / 3 ∈ Set.Ioo 0 T := ⟨by linarith, by linarith⟩
  have hslice1 := memEllipticKer_slice_of_common_sol hs1 hs1_as_2 ht1
  have hslice2 := memEllipticKer_slice_of_common_sol hs1 hs1_as_2 ht2
  let μ₀ := A₁.2.2 - A₁.1 * lam 0; let μ₁ := A₁.2.2 - A₁.1 * lam 1
  have hμ_ne : μ₁ ≠ μ₀ := fun h ↦ (hmono zero_lt_one).ne' (mul_left_cancel₀ hd₁.ne' (by linarith))
  have hcomb : ∀ (k : ℝ) (hk : k ≠ 0) (w : ℝ → ℝ) (hw : ContDiff ℝ 2 w)
      (hw_bc : w 0 - σ * deriv w 0 = 0 ∧ w ℓ + σ * deriv w ℓ = 0),
      (∀ x ∈ openInterval1D ℓ, ellipticOp (A₁ - A₂) (fun y ↦ k * w (y 0)) x = 0) →
      MemEllipticKer (openInterval1D ℓ)
        (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) (A₁ - A₂) (lift1D w) :=
    fun k hk w hw hw_bc hop ↦
      (memEllipticKer_iff _ _ _ _).mpr ⟨(contDiff_lift1D_iff.mpr hw).continuous.continuousOn,
        contDiffOn_lift1D hw _,
        (robinBC_outward_lift1D_iff_of_diff hℓ σ (hw.differentiable (by norm_num) 0)
          (hw.differentiable (by norm_num) ℓ)).mpr hw_bc,
        fun x hx ↦ by
          have hx0 := hop x hx
          rw [show (fun y ↦ k * w (y 0)) = k • lift1D w from funext fun _ ↦ by simp [lift1D_apply],
            ellipticOp_fun_smul _ _ ((contDiffOn_lift1D hw _).contDiffAt
              ((isOpen_openInterval1D ℓ).mem_nhds hx))] at hx0
          exact (mul_eq_zero.mp hx0).resolve_left hk⟩
  have hzero_op : ∀ a₁ a₂ : ℝ, ∀ x ∈ openInterval1D ℓ,
      ellipticOp (A₁ - A₂) (fun y ↦ a₁ * uSol A₁.1 A₁.2.2 y (T / 3) -
        a₂ * uSol A₁.1 A₁.2.2 y (2 * T / 3)) x = 0 := fun a₁ a₂ x hx ↦ by
    have hopen := (isOpen_openInterval1D ℓ).mem_nhds hx
    have hcd1 : ContDiffAt ℝ 2 (fun y ↦ uSol A₁.1 A₁.2.2 y (T / 3)) x :=
      ((memEllipticKer_iff _ _ _ _).mp hslice1).2.1.contDiffAt hopen
    have hcd2 : ContDiffAt ℝ 2 (fun y ↦ uSol A₁.1 A₁.2.2 y (2 * T / 3)) x :=
      ((memEllipticKer_iff _ _ _ _).mp hslice2).2.1.contDiffAt hopen
    have hsm1 : ContDiffAt ℝ 2 (a₁ • fun y ↦ uSol A₁.1 A₁.2.2 y (T / 3)) x := hcd1.const_smul a₁
    have hsm2 : ContDiffAt ℝ 2 (a₂ • fun y ↦ uSol A₁.1 A₁.2.2 y (2 * T / 3)) x := hcd2.const_smul a₂
    have hfn : (fun y ↦ a₁ * uSol A₁.1 A₁.2.2 y (T / 3) - a₂ * uSol A₁.1 A₁.2.2 y (2 * T / 3)) =
        (a₁ • fun y ↦ uSol A₁.1 A₁.2.2 y (T / 3)) -
          (a₂ • fun y ↦ uSol A₁.1 A₁.2.2 y (2 * T / 3)) := rfl
    rw [hfn, ellipticOp_fun_sub _ hsm1 hsm2,
      ellipticOp_fun_smul _ _ hcd1, ellipticOp_fun_smul _ _ hcd2,
      ((memEllipticKer_iff _ _ _ _).mp hslice1).2.2.2 x hx,
      ((memEllipticKer_iff _ _ _ _).mp hslice2).2.2.2 x hx, mul_zero, mul_zero, sub_self]
  let c₀ := Real.exp (μ₁ * (2 * T / 3)) * Real.exp (μ₀ * (T / 3)) -
    Real.exp (μ₁ * (T / 3)) * Real.exp (μ₀ * (2 * T / 3))
  let c₁ := Real.exp (μ₀ * (2 * T / 3)) * Real.exp (μ₁ * (T / 3)) -
    Real.exp (μ₀ * (T / 3)) * Real.exp (μ₁ * (2 * T / 3))
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0
    have hpow := Real.exp_injective (show Real.exp (μ₁ * (2 * T / 3) + μ₀ * (T / 3)) =
        Real.exp (μ₁ * (T / 3) + μ₀ * (2 * T / 3)) by
      rw [Real.exp_add, Real.exp_add]; linarith)
    exact hμ_ne (mul_right_cancel₀ (div_pos hT (by norm_num : (0 : ℝ) < 3)).ne'
      (by linarith : μ₁ * (T / 3) = μ₀ * (T / 3)))
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ hc₀_ne (by dsimp [c₀, c₁] at h0 ⊢; linarith)
  have hker₀ := hcomb c₀ hc₀_ne φ₀ hφ₀.1 ⟨hφ₀.2.2.1, hφ₀.2.2.2.1⟩ fun x hx ↦ by
    have h := hzero_op (Real.exp (μ₁ * (2 * T / 3))) (Real.exp (μ₁ * (T / 3))) x hx
    rwa [show (fun y ↦ Real.exp (μ₁ * (2 * T / 3)) * uSol A₁.1 A₁.2.2 y (T / 3) -
        Real.exp (μ₁ * (T / 3)) * uSol A₁.1 A₁.2.2 y (2 * T / 3)) = fun y ↦ c₀ * φ₀ (y 0) from
      funext fun y ↦ by dsimp [c₀, uSol, μ₀, μ₁]; ring] at h
  have hker₁ := hcomb c₁ hc₁_ne φ₁ hφ₁.1 ⟨hφ₁.2.2.1, hφ₁.2.2.2.1⟩ fun x hx ↦ by
    have h := hzero_op (Real.exp (μ₀ * (2 * T / 3))) (Real.exp (μ₀ * (T / 3))) x hx
    rwa [show (fun y ↦ Real.exp (μ₀ * (2 * T / 3)) * uSol A₁.1 A₁.2.2 y (T / 3) -
        Real.exp (μ₀ * (T / 3)) * uSol A₁.1 A₁.2.2 y (2 * T / 3)) = fun y ↦ c₁ * φ₁ (y 0) from
      funext fun y ↦ by dsimp [c₁, uSol, μ₀, μ₁]; ring] at h
  exact flow_robin1D_contradict_of_two_ker hℓ hσ (hmono zero_lt_one) hp₀ hp₁ hne hker₀ hker₁

private lemma flow_periodic1D_const_sol {T d b c : ℝ} :
    IsLinearParabolicSol Set.univ T (periodicBC (fun _ ↦ 2 * Real.pi)) (param1D d b c)
      (lift1D fun _ ↦ 1) (fun _ t ↦ Real.exp (c * t)) := by
  have hsep := interval1D_isLinearParabolicSol_sep (Ω := Set.univ) (T := T)
    (bc := periodicBC (fun _ ↦ 2 * Real.pi)) (d := d) (b := b) (c := c) (c₀ := 1) (μ := c)
    (φ := fun _ ↦ 1) contDiff_const (fun a ↦ (periodicBC_lift1D_iff _ _).mpr fun _ ↦ rfl)
    fun _ _ ↦ by
      simp [SturmLiouville.advDiffOp1D_apply, iteratedDeriv_succ]
  simpa only [one_mul, mul_one] using hsep

private lemma flow_periodic1D_cos_sol {T d b c : ℝ} :
    IsLinearParabolicSol Set.univ T (periodicBC (fun _ ↦ 2 * Real.pi)) (param1D d b c)
      (lift1D Real.cos) (fun x t ↦ Real.exp ((c - d) * t) * Real.cos (x 0 + b * t)) := by
  rw [isLinearParabolicSol_iff]
  have hcont_u : Continuous (Function.uncurry fun (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) ↦
      Real.exp ((c - d) * t) * Real.cos (x 0 + b * t)) := by
    rw [show (Function.uncurry fun (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) ↦
        Real.exp ((c - d) * t) * Real.cos (x 0 + b * t)) =
        fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦
          Real.exp ((c - d) * q.2) * Real.cos (euclideanFin1EquivReal q.1 + b * q.2) from
        funext fun q ↦ by rw [Function.uncurry_apply_pair, euclideanFin1EquivReal_apply]]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
      (Real.continuous_cos.comp
        ((euclideanFin1EquivReal.continuous.comp continuous_fst).add
          (continuous_const.mul continuous_snd)))
  refine ⟨hcont_u.continuousOn, fun t _ ↦ ?_, fun x _ t _ ↦ ?_, fun t _ ↦ ?_,
    fun x _ ↦ ⟨by simp [lift1D_apply], ?_⟩⟩
  · let φt : ℝ → ℝ := fun s ↦ Real.exp ((c - d) * t) * Real.cos (s + b * t)
    have hcd : ContDiff ℝ 2 (lift1D φt) := contDiff_lift1D_iff.mpr
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_id.add contDiff_const)))
    have hfn : (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp ((c - d) * t) *
        Real.cos (x 0 + b * t)) = lift1D φt :=
      funext fun _ ↦ by simp [lift1D_apply, φt]
    rw [hfn]
    exact ⟨hcd.continuous.continuousOn, hcd.contDiffOn⟩
  · let φt : ℝ → ℝ := fun s ↦ Real.exp ((c - d) * t) * Real.cos (s + b * t)
    have hcos_d1 : ∀ s : ℝ, HasDerivAt (fun r ↦ Real.cos (r + b * t)) (-Real.sin (s + b * t)) s :=
      fun s ↦ by
        convert ((hasDerivAt_id' s).add_const (b * t)).cos using 1; ring
    have hd1 : deriv φt = fun s ↦ -(Real.exp ((c - d) * t) * Real.sin (s + b * t)) :=
      funext fun s ↦ (((hcos_d1 s).const_mul (Real.exp ((c - d) * t))).congr_deriv
        (by ring)).deriv
    have hsin_d1 : ∀ s : ℝ, HasDerivAt (fun r ↦ Real.sin (r + b * t)) (Real.cos (s + b * t)) s :=
      fun s ↦ by convert ((hasDerivAt_id' s).add_const (b * t)).sin using 1; ring
    have hd2 : iteratedDeriv 2 φt (x 0) =
        -(Real.exp ((c - d) * t) * Real.cos (x 0 + b * t)) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
      exact (((hsin_d1 (x 0)).const_mul (Real.exp ((c - d) * t))).neg.congr_deriv
        (by ring)).deriv
    have hop : ellipticOp (param1D d b c) (fun y ↦ Real.exp ((c - d) * t) *
        Real.cos (y 0 + b * t)) x =
        (c - d) * Real.exp ((c - d) * t) * Real.cos (x 0 + b * t) -
          b * Real.exp ((c - d) * t) * Real.sin (x 0 + b * t) := by
      rw [show (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.exp ((c - d) * t) *
          Real.cos (y 0 + b * t)) = lift1D φt from funext fun _ ↦ by simp [lift1D_apply, φt],
        ellipticOp_param1D_lift1D, SturmLiouville.advDiffOp1D_apply, hd2, hd1]
      dsimp [φt]; ring
    rw [hop]
    have hcos_t : HasDerivAt (fun s : ℝ ↦ Real.cos (x 0 + b * s))
        (-b * Real.sin (x 0 + b * t)) t := by
      have harg : HasDerivAt (fun s : ℝ ↦ x 0 + b * s) b t := by
        convert (hasDerivAt_const t (x 0)).add ((hasDerivAt_id' t).const_mul b) using 1; ring
      convert harg.cos using 1; ring
    exact ((flow_hasDerivAt_rexp_mul (c - d) t).fun_mul hcos_t).congr_deriv (by ring)
  · rw [show (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp ((c - d) * t) *
        Real.cos (x 0 + b * t)) = lift1D (fun s ↦ Real.exp ((c - d) * t) *
        Real.cos (s + b * t)) from funext fun _ ↦ by simp [lift1D_apply],
      periodicBC_lift1D_iff]
    intro s; dsimp; rw [show s + 2 * Real.pi + b * t = s + b * t + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.add (continuous_const.mul continuous_id))))
      |>.continuousAt.continuousWithinAt

private lemma flow_periodic1D_separate_of_sols {T : ℝ} (hT : 0 < T)
    {A₁ A₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hne : A₁ ≠ A₂)
    (hc_eq : Real.exp (A₁.2.2 * (T / 2)) = Real.exp (A₂.2.2 * (T / 2)))
    (hcos : ∀ x : EuclideanSpace ℝ (Fin 1), ∀ t ∈ Set.Ioo 0 T,
      Real.exp ((A₁.2.2 - A₁.1) * t) * Real.cos (x 0 + A₁.2.1 0 * t) =
        Real.exp ((A₂.2.2 - A₂.1) * t) * Real.cos (x 0 + A₂.2.1 0 * t)) :
    False := by
  have hc : A₁.2.2 = A₂.2.2 := mul_right_cancel₀ (half_pos hT).ne' (Real.exp_injective hc_eq)
  let t₀ := min (T / 2) (Real.pi / (2 * (|A₁.2.1 0 - A₂.2.1 0| + 1)))
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hT) (div_pos Real.pi_pos (by positivity))
  have ht₀_mem : t₀ ∈ Set.Ioo 0 T := ⟨ht₀_pos, (min_le_left _ _).trans_lt (half_lt_self hT)⟩
  let x₁ := euclideanFin1EquivReal.symm (Real.pi / 2 - A₁.2.1 0 * t₀)
  have heq₁ := hcos x₁ t₀ ht₀_mem
  have hx1_eq : x₁ 0 + A₁.2.1 0 * t₀ = Real.pi / 2 := by
    simp [x₁, euclideanFin1EquivReal_symm_apply]
  rw [hx1_eq, Real.cos_pi_div_two, mul_zero] at heq₁
  have hcos_0 : Real.cos (x₁ 0 + A₂.2.1 0 * t₀) = 0 :=
    (mul_eq_zero.mp heq₁.symm).resolve_left (Real.exp_ne_zero _)
  have hsin_0 : Real.sin ((A₁.2.1 0 - A₂.2.1 0) * t₀) = 0 := by
    rw [show x₁ 0 + A₂.2.1 0 * t₀ = Real.pi / 2 - (A₁.2.1 0 - A₂.2.1 0) * t₀ by
        dsimp [x₁]; rw [euclideanFin1EquivReal_symm_apply]; ring,
      Real.cos_pi_div_two_sub] at hcos_0
    exact hcos_0
  have habs_lt : |(A₁.2.1 0 - A₂.2.1 0) * t₀| < Real.pi := by
    rw [abs_mul, abs_of_pos ht₀_pos]
    have ht₀_le : t₀ ≤ Real.pi / (2 * (|A₁.2.1 0 - A₂.2.1 0| + 1)) := min_le_right _ _
    have hmul_le : |A₁.2.1 0 - A₂.2.1 0| * t₀ ≤
        |A₁.2.1 0 - A₂.2.1 0| * (Real.pi / (2 * (|A₁.2.1 0 - A₂.2.1 0| + 1))) :=
      mul_le_mul_of_nonneg_left ht₀_le (abs_nonneg _)
    have hden_pos : 0 < |A₁.2.1 0 - A₂.2.1 0| + 1 := by positivity
    have hfrac : |A₁.2.1 0 - A₂.2.1 0| * (Real.pi / (2 * (|A₁.2.1 0 - A₂.2.1 0| + 1))) ≤
        Real.pi / 2 := by
      rw [show |A₁.2.1 0 - A₂.2.1 0| * (Real.pi / (2 * (|A₁.2.1 0 - A₂.2.1 0| + 1))) =
          (|A₁.2.1 0 - A₂.2.1 0| / (|A₁.2.1 0 - A₂.2.1 0| + 1)) * (Real.pi / 2) by
        field_simp]
      exact mul_le_of_le_one_left (half_pos Real.pi_pos).le
        ((div_le_one hden_pos).mpr (by linarith))
    linarith [Real.pi_pos]
  have harg0 : (A₁.2.1 0 - A₂.2.1 0) * t₀ = 0 := by
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_0
    have hk_eq : k = 0 := by
      by_contra hkn
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hkn
      have hk_abs : Real.pi ≤ |(A₁.2.1 0 - A₂.2.1 0) * t₀| := by
        rw [← hk, abs_mul, abs_of_pos Real.pi_pos]
        exact le_mul_of_one_le_left Real.pi_pos.le hk1
      linarith
    rw [hk_eq, Int.cast_zero, zero_mul] at hk; exact hk.symm
  have hb : A₁.2.1 0 = A₂.2.1 0 := sub_eq_zero.mp ((mul_eq_zero.mp harg0).resolve_right ht₀_pos.ne')
  let x₂ := euclideanFin1EquivReal.symm (-(A₁.2.1 0 * t₀))
  have heq₂ := hcos x₂ t₀ ht₀_mem
  have hx2_1 : x₂ 0 + A₁.2.1 0 * t₀ = 0 := by simp [x₂, euclideanFin1EquivReal_symm_apply]
  have hx2_2 : x₂ 0 + A₂.2.1 0 * t₀ = 0 := by
    rw [← hb]; simp [x₂, euclideanFin1EquivReal_symm_apply]
  rw [hx2_1, hx2_2, Real.cos_zero, mul_one, mul_one] at heq₂
  have hd_eq : A₁.1 = A₂.1 := by
    have hdiff := mul_right_cancel₀ ht₀_pos.ne' (Real.exp_injective heq₂)
    linarith
  exact hne (Prod.ext hd_eq (Prod.ext (by ext i; fin_cases i; exact hb) hc))

/-- Section 3.1 Summary Bullet 1 for 1D $2\pi$-periodic equations on full `posDiffDomain 1`
(including arbitrary drift $b \in \mathbb{R}$). -/
theorem periodic1D_isIdentifiableSomeICOn {T : ℝ} (hT : 0 < T)
    (flow : (ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) →
      (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
    (hsol : ∀ A ∈ posDiffDomain 1, ∀ u₀ : ℝ → ℝ, ContDiff ℝ 2 u₀ →
      Function.Periodic u₀ (2 * Real.pi) →
      IsLinearParabolicSol Set.univ T (periodicBC (fun _ ↦ 2 * Real.pi))
        A (lift1D u₀) (flow A (lift1D u₀))) :
    IsIdentifiableSomeICOn Set.univ T flow (posDiffDomain 1) := by
  rw [isIdentifiableSomeICOn_iff]
  intro A₁ hA₁ A₂ hA₂ hne
  have hd₁ : 0 < A₁.1 := mem_posDiffDomain_iff.mp hA₁
  have hd₂ : 0 < A₂.1 := mem_posDiffDomain_iff.mp hA₂
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  by_contra! hall
  have hc1 := flow_periodic1D_const_sol (T := T) (d := A₁.1) (b := A₁.2.1 0) (c := A₁.2.2)
  have hc2 := flow_periodic1D_const_sol (T := T) (d := A₂.1) (b := A₂.2.1 0) (c := A₂.2.2)
  rw [← flow_param1D_eq_triple A₁] at hc1; rw [← flow_param1D_eq_triple A₂] at hc2
  have hf_c1 := eq_of_isLinearParabolicSol_periodic1D h2pi hd₁
    (hsol A₁ hA₁ _ contDiff_const fun _ ↦ rfl) hc1
  have hf_c2 := eq_of_isLinearParabolicSol_periodic1D h2pi hd₂
    (hsol A₂ hA₂ _ contDiff_const fun _ ↦ rfl) hc2
  have ht : T / 2 ∈ Set.Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  have hc_eq : Real.exp (A₁.2.2 * (T / 2)) = Real.exp (A₂.2.2 * (T / 2)) := by
    calc
      Real.exp (A₁.2.2 * (T / 2)) = flow A₁ (lift1D fun _ ↦ 1) 0 (T / 2) :=
        (hf_c1 0 (T / 2) ⟨ht.1.le, ht.2⟩).symm
      _ = flow A₂ (lift1D fun _ ↦ 1) 0 (T / 2) := hall (lift1D fun _ ↦ 1) 0 trivial (T / 2) ht
      _ = Real.exp (A₂.2.2 * (T / 2)) := hf_c2 0 (T / 2) ⟨ht.1.le, ht.2⟩
  have hm1 := flow_periodic1D_cos_sol (T := T) (d := A₁.1) (b := A₁.2.1 0) (c := A₁.2.2)
  have hm2 := flow_periodic1D_cos_sol (T := T) (d := A₂.1) (b := A₂.2.1 0) (c := A₂.2.2)
  rw [← flow_param1D_eq_triple A₁] at hm1; rw [← flow_param1D_eq_triple A₂] at hm2
  have hf_m1 := eq_of_isLinearParabolicSol_periodic1D h2pi hd₁
    (hsol A₁ hA₁ Real.cos Real.contDiff_cos Real.cos_periodic) hm1
  have hf_m2 := eq_of_isLinearParabolicSol_periodic1D h2pi hd₂
    (hsol A₂ hA₂ Real.cos Real.contDiff_cos Real.cos_periodic) hm2
  exact flow_periodic1D_separate_of_sols hT hne hc_eq fun x t ht' ↦
    (hf_m1 x t ⟨ht'.1.le, ht'.2⟩).symm.trans ((hall (lift1D Real.cos) x trivial t ht').trans
      (hf_m2 x t ⟨ht'.1.le, ht'.2⟩))

/-- Zero-hypothesis practical $2\pi$-periodic some-IC identifiability for `classicalFlow1D`
across the full `posDiffDomain 1` (arbitrary $d > 0, b \in \mathbb{R}, c \in \mathbb{R}$),
using only $\{1, \cos(x_0)\}$. -/
theorem periodic1D_classicalFlow_isIdentifiableSomeICOn {T : ℝ} (hT : 0 < T) :
    IsIdentifiableSomeICOn Set.univ T
      (classicalFlow1D Set.univ T (periodicBC (fun _ ↦ 2 * Real.pi))) (posDiffDomain 1) := by
  rw [isIdentifiableSomeICOn_iff]
  intro A₁ hA₁ A₂ hA₂ hne
  have hd₁ : 0 < A₁.1 := mem_posDiffDomain_iff.mp hA₁
  have hd₂ : 0 < A₂.1 := mem_posDiffDomain_iff.mp hA₂
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  by_contra! hall
  have hc1 := flow_periodic1D_const_sol (T := T) (d := A₁.1) (b := A₁.2.1 0) (c := A₁.2.2)
  have hc2 := flow_periodic1D_const_sol (T := T) (d := A₂.1) (b := A₂.2.1 0) (c := A₂.2.2)
  rw [← flow_param1D_eq_triple A₁] at hc1; rw [← flow_param1D_eq_triple A₂] at hc2
  have ht : T / 2 ∈ Set.Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  have hc_eq : Real.exp (A₁.2.2 * (T / 2)) = Real.exp (A₂.2.2 * (T / 2)) :=
    (classicalFlow1D_periodic_agrees h2pi hd₁ hc1 0 (T / 2) ⟨ht.1.le, ht.2⟩).symm.trans
      ((hall (lift1D fun _ ↦ 1) 0 trivial (T / 2) ht).trans
        (classicalFlow1D_periodic_agrees h2pi hd₂ hc2 0 (T / 2) ⟨ht.1.le, ht.2⟩))
  have hm1 := flow_periodic1D_cos_sol (T := T) (d := A₁.1) (b := A₁.2.1 0) (c := A₁.2.2)
  have hm2 := flow_periodic1D_cos_sol (T := T) (d := A₂.1) (b := A₂.2.1 0) (c := A₂.2.2)
  rw [← flow_param1D_eq_triple A₁] at hm1; rw [← flow_param1D_eq_triple A₂] at hm2
  exact flow_periodic1D_separate_of_sols hT hne hc_eq fun x t ht' ↦
    (classicalFlow1D_periodic_agrees h2pi hd₁ hm1 x t ⟨ht'.1.le, ht'.2⟩).symm.trans
      ((hall (lift1D Real.cos) x trivial t ht').trans
        (classicalFlow1D_periodic_agrees h2pi hd₂ hm2 x t ⟨ht'.1.le, ht'.2⟩))

end Papers.arxiv_2411_17553
