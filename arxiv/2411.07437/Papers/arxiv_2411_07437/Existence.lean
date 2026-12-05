module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David John Needham, John Christopher Meyer,
   "A note on time-asymptotic bounds with a sharp algebraic rate and a transitional exponent for
   the sublinear Fujita problem", arXiv:2411.07437 (v1), https://arxiv.org/abs/2411.07437, DOI:
   https://doi.org/10.1017/prm.2025.10111. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07437.SublinearPDE
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
public import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Basic

import PaperLib.Analysis.PDE.SemilinearHeat.Existence
import Papers.arxiv_2411_07437.Comparison
import Papers.arxiv_2411_07437.HeatDiffusion
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.HeatEquation

/-!
# Global Classical Existence and Canonical Solution for the Sublinear Fujita Problem

This module constructs the canonical global classical solution
`Papers.«arxiv-2411.07437».sublinearFujitaSol` to the one-dimensional sublinear Fujita evolution
problem $[F(p)]$ studied in Needham and Meyer (`arXiv:2411.07437v1`),
$$u_t - u_{xx} = [u^p]^+, \qquad 0 < p < 1, \qquad u_0 \in K^+(\mathbb{R}),$$
and proves global classical existence and uniqueness in $C(\overline{D}_\infty) \cap
C^{2,1}(D_\infty)$ under standard Lean axioms.

Because $[u^p]^+$ is $p$-Hölder rather than Lipschitz near $u = 0$, the canonical solution is
obtained via monotone Duhamel iteration above the spatially homogeneous background state
$u_h(t) = ((1 - p)t)^{1 / (1 - p)}$, uniformly bounded above on every slab by the ODE barrier
$\overline{u}_{\mathrm{ODE}}(p, u_0, t) = (\|u_0\|_\infty^{1 - p} + (1 - p)t)^{1 / (1 - p)}$.
Monotone and dominated convergence yield the mild Duhamel fixed-point equation on
$\overline{D}_\infty$, after which spatial gradient bounds, $p$-Hölder composition, and parabolic
Schauder estimates for the Duhamel volume potential upgrade the limit to a classical global
$C^{2,1}$ solution.

## Main declarations

* `Papers.«arxiv-2411.07437».sublinearDuhamelIter`,
  `Papers.«arxiv-2411.07437».sublinearDuhamelIter_zero`,
  `Papers.«arxiv-2411.07437».sublinearDuhamelIter_succ`: monotone Duhamel approximation sequence
  starting from the spatially homogeneous state $u_h(t)$ for $t > 0$.
* `Papers.«arxiv-2411.07437».sublinearFujitaSol`,
  `Papers.«arxiv-2411.07437».sublinearFujitaSol_def`,
  `Papers.«arxiv-2411.07437».sublinearFujitaSol_of_nonpos`,
  `Papers.«arxiv-2411.07437».sublinearFujitaSol_zero`,
  `Papers.«arxiv-2411.07437».sublinearFujitaSol_of_pos`: canonical global solution $u(x, t)$
  constructed as the pointwise supremum of the monotone Duhamel iterates for $t > 0$ and equal to
  $u_0(x)$ for $t \le 0$.
* `Papers.«arxiv-2411.07437».sublinearFujitaSol_duhamel_eq`: Duhamel integral fixed-point equation
  satisfied by `sublinearFujitaSol` on $\overline{D}_\infty$.
* `Papers.«arxiv-2411.07437».isSublinearFujitaGlobalSol_sublinearFujitaSol`,
  `Papers.«arxiv-2411.07437».eq_sublinearFujitaSol_of_isSublinearFujitaGlobalSol`,
  `Papers.«arxiv-2411.07437».exists_isSublinearFujitaGlobalSol`,
  `Papers.«arxiv-2411.07437».existsUnique_isSublinearFujitaGlobalSol`: global classical existence
  and uniqueness for $[F(p)]$.

## Source correspondence

* `\label{thm1.1}` (item 1): `sublinearFujitaSol`, `sublinearFujitaSol_duhamel_eq`,
  `isSublinearFujitaGlobalSol_sublinearFujitaSol`,
  `eq_sublinearFujitaSol_of_isSublinearFujitaGlobalSol`, `exists_isSublinearFujitaGlobalSol`,
  `existsUnique_isSublinearFujitaGlobalSol`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_07437

open Filter InnerProductSpace Laplacian MeasureTheory Real Set Topology TauCeti.PDE
open scoped ContDiff Convolution Interval NNReal

/-! ### 1. Monotone Duhamel Iteration and Canonical Global Solution -/

section Definition

/-- Monotone Duhamel approximation sequence for the sublinear Fujita problem $[F(p)]$ in
space-first coordinates `(x, t)`, initialized at the spatially homogeneous state
$u_h(t) = ((1 - p)t)^{1 / (1 - p)}$ for $t > 0$ (and $0$ for $t \le 0$) and iterated via the
Cauchy--Duhamel heat operator. -/
def sublinearDuhamelIter (p : ℝ) (u₀ : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, _, t => if t ≤ 0 then 0 else homogeneousSublinearState p t
  | n + 1, x, t =>
      if t ≤ 0 then u₀ x
      else TauCeti.heatCauchyPotential u₀ t x +
        TauCeti.heatDuhamelPotential
          (fun s y ↦ sublinearReaction p (sublinearDuhamelIter p u₀ n y s)) t x

@[simp, grind =]
theorem sublinearDuhamelIter_zero (p : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) :
    sublinearDuhamelIter p u₀ 0 x t = if t ≤ 0 then 0 else homogeneousSublinearState p t := by rfl

@[simp, grind =]
theorem sublinearDuhamelIter_succ (p : ℝ) (u₀ : ℝ → ℝ) (n : ℕ) (x t : ℝ) :
    sublinearDuhamelIter p u₀ (n + 1) x t =
      if t ≤ 0 then u₀ x
      else TauCeti.heatCauchyPotential u₀ t x +
        TauCeti.heatDuhamelPotential
          (fun s y ↦ sublinearReaction p (sublinearDuhamelIter p u₀ n y s)) t x := by rfl

/-- Canonical global solution $u(x, t)$ to the one-dimensional sublinear Fujita problem $[F(p)]$,
equal to $u_0(x)$ for $t \le 0$ and defined for $t > 0$ as the pointwise supremum of the monotone
Duhamel iterates `sublinearDuhamelIter p u₀ n x t`. -/
def sublinearFujitaSol (p : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
    if t ≤ 0 then u₀ x else ⨆ n : ℕ, sublinearDuhamelIter p u₀ n x t

theorem sublinearFujitaSol_def (p : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) :
    sublinearFujitaSol p u₀ x t =
      if t ≤ 0 then u₀ x else ⨆ n : ℕ, sublinearDuhamelIter p u₀ n x t := by rfl

@[simp, grind =]
theorem sublinearFujitaSol_of_nonpos {p : ℝ} {u₀ : ℝ → ℝ} {x t : ℝ} (ht : t ≤ 0) :
    sublinearFujitaSol p u₀ x t = u₀ x := by
  rw [sublinearFujitaSol_def]
  simp [ht]

/-- At the initial time $t = 0$, `sublinearFujitaSol p u₀` coincides pointwise with $u_0$. -/
@[grind =]
theorem sublinearFujitaSol_zero (p : ℝ) (u₀ : ℝ → ℝ) (x : ℝ) :
    sublinearFujitaSol p u₀ x 0 = u₀ x :=
  sublinearFujitaSol_of_nonpos le_rfl

/-- For $t > 0$, `sublinearFujitaSol p u₀ x t` is the supremum of its monotone Duhamel iterates. -/
theorem sublinearFujitaSol_of_pos {p : ℝ} {u₀ : ℝ → ℝ} {x t : ℝ} (ht : 0 < t) :
    sublinearFujitaSol p u₀ x t = ⨆ n : ℕ, sublinearDuhamelIter p u₀ n x t := by
  rw [sublinearFujitaSol_def]
  simp [ht.not_ge]

end Definition

/-! ### 2. Monotonicity, ODE Barrier Bounds, and Mild Fixed-Point Identity -/

section DuhamelFixedPoint

private lemma heatDuhamelPotential_space_const (h : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    TauCeti.heatDuhamelPotential (fun s (_ : ℝ) ↦ h s) t x = ∫ s in (0 : ℝ)..t, h s := by
  rw [TauCeti.heatDuhamelPotential_def]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le ht, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [integral_mul_const, TauCeti.integral_heatKernel (sub_pos.mpr hs.2), one_mul]

private lemma integral_sublinearReaction_iter_zero {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (u₀ : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, sublinearReaction p (sublinearDuhamelIter p u₀ 0 0 s)) =
      homogeneousSublinearState p t := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hq : 0 < p / (1 - p) := div_pos hp₀ h1p
  have heq : (∫ s in (0 : ℝ)..t, sublinearReaction p (sublinearDuhamelIter p u₀ 0 0 s)) =
      ∫ s in (0 : ℝ)..t, ((1 - p) * s) ^ (p / (1 - p)) := by
    refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le ht, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [sublinearDuhamelIter_zero]
    simp only [hs.1.not_ge, ↓reduceIte]
    rw [sublinearReaction_of_nonneg (homogeneousSublinearState_pos hp₁ hs.1).le,
      homogeneousSublinearState_def, ← Real.rpow_mul (mul_pos h1p hs.1).le, one_div_mul_eq_div]
  have hcont_uh : Continuous (homogeneousSublinearState p) := by
    rw [funext (homogeneousSublinearState_def p)]
    exact (continuous_const.mul continuous_id).rpow_const fun _ ↦ Or.inr (one_div_pos.mpr h1p).le
  have hcont_rhs : Continuous (fun s : ℝ ↦ ((1 - p) * s) ^ (p / (1 - p))) :=
    (continuous_const.mul continuous_id).rpow_const fun _ ↦ Or.inr hq.le
  rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont_uh.continuousOn
    (fun s hs ↦ hasDerivAt_homogeneousSublinearState hp₁ hs.1)
    (hcont_rhs.intervalIntegrable 0 t), homogeneousSublinearState_zero hp₁, sub_zero]

private lemma integral_sublinearReaction_upperODEBarrier {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, sublinearReaction p (upperODEBarrier p u₀ s)) =
      upperODEBarrier p u₀ t - supNorm u₀ := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hcont_b : Continuous (upperODEBarrier p u₀) := by
    rw [funext (upperODEBarrier_def p u₀)]
    exact (continuous_const.add (continuous_const.mul continuous_id)).rpow_const
      fun _ ↦ Or.inr (one_div_pos.mpr h1p).le
  have heq : (∫ s in (0 : ℝ)..t, sublinearReaction p (upperODEBarrier p u₀ s)) =
      ∫ s in (0 : ℝ)..t, (upperODEBarrier p u₀ s) ^ p := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    exact sublinearReaction_of_nonneg (upperODEBarrier_pos hp₁ hu₀ hs.1).le
  rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ by
      rw [uIcc_of_le ht] at hs
      exact hasDerivAt_upperODEBarrier hp₁ hu₀ hs.1)
    ((hcont_b.rpow_const fun _ ↦ Or.inr hp₀.le).intervalIntegrable 0 t),
    upperODEBarrier_zero hp₁]

private lemma sublinearReaction_le_of_nonneg_le {p u B : ℝ} (hp₀ : 0 < p) (hB : 0 ≤ B)
    (hu : u ≤ B) : |sublinearReaction p u| ≤ B ^ p := by
  rw [abs_of_nonneg (sublinearReaction_nonneg p u), ← sublinearReaction_of_nonneg hB]
  exact sublinearReaction_mono hp₀.le hu

private lemma sublinearDuhamelIter_bounds {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) (n : ℕ) :
    StronglyMeasurable (fun q : ℝ × ℝ ↦ sublinearDuhamelIter p u₀ n q.2 q.1) ∧
      (∀ x t, 0 ≤ sublinearDuhamelIter p u₀ n x t) ∧
      (∀ x t, sublinearDuhamelIter p u₀ n x t ≤ upperODEBarrier p u₀ (max t 0)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  induction n with
  | zero =>
      refine ⟨?_, fun x t ↦ ?_, fun x t ↦ ?_⟩
      · have heq : (fun q : ℝ × ℝ ↦ sublinearDuhamelIter p u₀ 0 q.2 q.1) =
            fun q : ℝ × ℝ ↦ homogeneousSublinearState p (max q.1 0) := by
          ext ⟨t, x⟩
          rw [sublinearDuhamelIter_zero]
          rcases le_or_gt t 0 with ht | ht
          · simp [ht, homogeneousSublinearState_zero hp₁]
          · simp [ht.not_ge, max_eq_left ht.le]
        rw [heq]
        have hc : Continuous (fun q : ℝ × ℝ ↦ ((1 - p) * max q.1 0) ^ (1 / (1 - p))) :=
          (continuous_const.mul (continuous_fst.max continuous_const)).rpow_const
            fun _ ↦ Or.inr (one_div_pos.mpr h1p).le
        exact (hc.congr fun q ↦ (homogeneousSublinearState_def p (max q.1 0)).symm
          ).stronglyMeasurable
      · rw [sublinearDuhamelIter_zero]
        split_ifs with ht
        · exact le_rfl
        · exact homogeneousSublinearState_nonneg hp₁.le (not_le.mp ht).le
      · rw [sublinearDuhamelIter_zero]
        split_ifs with ht
        · exact (upperODEBarrier_pos hp₁ hu₀ (le_max_right t 0)).le
        · have ht_pos : 0 < t := not_le.mp ht
          rw [max_eq_left ht_pos.le, homogeneousSublinearState_def, upperODEBarrier_def]
          exact Real.rpow_le_rpow (mul_nonneg h1p.le ht_pos.le)
            (le_add_of_nonneg_left (Real.rpow_nonneg (supNorm_nonneg u₀) _))
            (one_div_pos.mpr h1p).le
  | succ n ih =>
      obtain ⟨hsm_n, _, hle_n⟩ := ih
      set fn : ℝ → ℝ → ℝ := fun s y ↦ sublinearReaction p (sublinearDuhamelIter p u₀ n y s)
      have hfn_sm : StronglyMeasurable (Function.uncurry fn) :=
        (continuous_sublinearReaction hp₀).comp_stronglyMeasurable hsm_n
      have hfn_bdd : ∀ T > 0, ∃ M : ℝ, ∀ s ∈ Icc 0 T, ∀ y : ℝ, |fn s y| ≤ M := fun T hT ↦
        ⟨(upperODEBarrier p u₀ T) ^ p, fun s hs y ↦
          sublinearReaction_le_of_nonneg_le hp₀ (upperODEBarrier_pos hp₁ hu₀ hT.le).le
            ((hle_n y s).trans (by
              rw [max_eq_left hs.1]
              exact upperODEBarrier_mono hp₁ hu₀ hs.1 hs.2))⟩
      have hnorm_u₀ : ∀ y, ‖u₀ y‖ ≤ supNorm u₀ := fun y ↦ by
        simpa [Real.norm_eq_abs] using hu₀.abs_le_supNorm y
      refine ⟨?_, fun x t ↦ ?_, fun x t ↦ ?_⟩
      · set S : Set (ℝ × ℝ) := Iic 0 ×ˢ univ
        have hcont_pos : ContinuousOn (fun q : ℝ × ℝ ↦
            TauCeti.heatCauchyPotential u₀ q.1 q.2 + TauCeti.heatDuhamelPotential fn q.1 q.2)
            (Ici 0 ×ˢ univ) :=
          (TauCeti.continuous_heatCauchyPotential hu₀.continuous hnorm_u₀).continuousOn.add
            (continuousOn_heatDuhamelPotential_Ici hfn_sm hfn_bdd)
        have hmeas : Measurable (S.piecewise (fun q : ℝ × ℝ ↦ u₀ q.2)
            (fun q : ℝ × ℝ ↦ TauCeti.heatCauchyPotential u₀ q.1 q.2 +
              TauCeti.heatDuhamelPotential fn q.1 q.2)) :=
          ContinuousOn.measurable_piecewise (hu₀.continuous.comp continuous_snd).continuousOn
            (hcont_pos.mono fun q hq ↦ ⟨(not_le.mp fun h ↦ hq ⟨h, trivial⟩).le, trivial⟩)
            (measurableSet_Iic.prod MeasurableSet.univ)
        have hpiece_eq : (fun q : ℝ × ℝ ↦ sublinearDuhamelIter p u₀ (n + 1) q.2 q.1) =
            S.piecewise (fun q : ℝ × ℝ ↦ u₀ q.2)
              (fun q : ℝ × ℝ ↦ TauCeti.heatCauchyPotential u₀ q.1 q.2 +
                TauCeti.heatDuhamelPotential fn q.1 q.2) := by
          ext ⟨t, x⟩
          rw [sublinearDuhamelIter_succ]
          by_cases ht : t ≤ 0
          · have hmem : (t, x) ∈ S := ⟨ht, trivial⟩
            simp [Set.piecewise, hmem, ht]
          · have hmem : (t, x) ∉ S := fun h ↦ ht h.1
            simp [Set.piecewise, hmem, ht, fn]
        rw [hpiece_eq]
        exact hmeas.stronglyMeasurable
      · rw [sublinearDuhamelIter_succ]
        split_ifs with ht
        · exact hu₀.nonneg x
        · exact add_nonneg (heatCauchyPotential_nonneg hu₀.nonneg t x)
            (heatDuhamelPotential_nonneg (not_le.mp ht).le
              (fun _ _ _ ↦ sublinearReaction_nonneg _ _) x)
      · rw [sublinearDuhamelIter_succ]
        split_ifs with ht
        · rw [max_eq_right ht, upperODEBarrier_zero hp₁]
          exact hu₀.le_supNorm x
        · have ht_pos : 0 < t := not_le.mp ht
          rw [max_eq_left ht_pos.le]
          have hcauchy : TauCeti.heatCauchyPotential u₀ t x ≤ supNorm u₀ :=
            (le_abs_self _).trans
              (by simpa [Real.norm_eq_abs] using TauCeti.norm_heatCauchyPotential_le hnorm_u₀ t x)
          set B : ℝ := (upperODEBarrier p u₀ t) ^ p
          have hgh_sm : StronglyMeasurable
              (Function.uncurry fun s (_ : ℝ) ↦ sublinearReaction p (upperODEBarrier p u₀ s)) := by
            have hc : Continuous (fun s : ℝ ↦ sublinearReaction p (upperODEBarrier p u₀ s)) :=
              (continuous_sublinearReaction hp₀).comp <| by
                rw [funext (upperODEBarrier_def p u₀)]
                exact (continuous_const.add (continuous_const.mul continuous_id)).rpow_const
                  fun _ ↦ Or.inr (one_div_pos.mpr h1p).le
            exact (hc.comp continuous_fst).stronglyMeasurable
          have hduh_le : TauCeti.heatDuhamelPotential fn t x ≤
              TauCeti.heatDuhamelPotential
                (fun s (_ : ℝ) ↦ sublinearReaction p (upperODEBarrier p u₀ s)) t x :=
            heatDuhamelPotential_mono (M₁ := B) (M₂ := B) hfn_sm
              ((ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun s hs ↦
                ae_of_all _ fun y ↦ sublinearReaction_le_of_nonneg_le hp₀
                  (upperODEBarrier_pos hp₁ hu₀ ht_pos.le).le
                  ((hle_n y s).trans (by
                    rw [max_eq_left hs.1.le]
                    exact upperODEBarrier_mono hp₁ hu₀ hs.1.le hs.2.le)))
              hgh_sm
              ((ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun s hs ↦
                ae_of_all _ fun _ ↦ sublinearReaction_le_of_nonneg_le hp₀
                  (upperODEBarrier_pos hp₁ hu₀ ht_pos.le).le
                  (upperODEBarrier_mono hp₁ hu₀ hs.1.le hs.2.le))
              (fun s hs y ↦ sublinearReaction_mono hp₀.le <| by
                simpa [max_eq_left hs.1.le] using hle_n y s)
              ht_pos.le x
          rw [heatDuhamelPotential_space_const _ ht_pos.le x,
            integral_sublinearReaction_upperODEBarrier hp₀ hp₁ hu₀ ht_pos.le] at hduh_le
          linarith

private lemma sublinearDuhamelIter_mono {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) (n : ℕ) (x t : ℝ) :
    sublinearDuhamelIter p u₀ n x t ≤ sublinearDuhamelIter p u₀ (n + 1) x t := by
  induction n generalizing x t with
  | zero =>
      rw [sublinearDuhamelIter_zero, sublinearDuhamelIter_succ]
      split_ifs with ht
      · exact hu₀.nonneg x
      · have ht_pos : 0 < t := not_le.mp ht
        have hcauchy : 0 ≤ TauCeti.heatCauchyPotential u₀ t x :=
          heatCauchyPotential_nonneg hu₀.nonneg t x
        have hconst : (fun s (_ : ℝ) ↦ sublinearReaction p (sublinearDuhamelIter p u₀ 0 0 s)) =
            fun s y ↦ sublinearReaction p (sublinearDuhamelIter p u₀ 0 y s) := by
          ext s y
          simp only [sublinearDuhamelIter_zero]
        rw [← hconst, heatDuhamelPotential_space_const _ ht_pos.le x,
          integral_sublinearReaction_iter_zero hp₀ hp₁ u₀ ht_pos.le]
        linarith
  | succ n ih =>
      rw [sublinearDuhamelIter_succ, sublinearDuhamelIter_succ]
      split_ifs with ht
      · exact le_rfl
      · have ht_pos : 0 < t := not_le.mp ht
        obtain ⟨hsm_n, _, hle_n⟩ := sublinearDuhamelIter_bounds hp₀ hp₁ hu₀ n
        obtain ⟨hsm_n1, _, hle_n1⟩ := sublinearDuhamelIter_bounds hp₀ hp₁ hu₀ (n + 1)
        set B : ℝ := (upperODEBarrier p u₀ t) ^ p
        have hduh := heatDuhamelPotential_mono
          (f := fun s y ↦ sublinearReaction p (sublinearDuhamelIter p u₀ n y s))
          (g := fun s y ↦ sublinearReaction p (sublinearDuhamelIter p u₀ (n + 1) y s))
          (M₁ := B) (M₂ := B)
          ((continuous_sublinearReaction hp₀).comp_stronglyMeasurable hsm_n)
          ((ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun s hs ↦
            ae_of_all _ fun y ↦ sublinearReaction_le_of_nonneg_le hp₀
              (upperODEBarrier_pos hp₁ hu₀ ht_pos.le).le
              ((hle_n y s).trans (by
                rw [max_eq_left hs.1.le]
                exact upperODEBarrier_mono hp₁ hu₀ hs.1.le hs.2.le)))
          ((continuous_sublinearReaction hp₀).comp_stronglyMeasurable hsm_n1)
          ((ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun s hs ↦
            ae_of_all _ fun y ↦ sublinearReaction_le_of_nonneg_le hp₀
              (upperODEBarrier_pos hp₁ hu₀ ht_pos.le).le
              ((hle_n1 y s).trans (by
                rw [max_eq_left hs.1.le]
                exact upperODEBarrier_mono hp₁ hu₀ hs.1.le hs.2.le)))
          (fun s _ y ↦ sublinearReaction_mono hp₀.le (ih y s)) ht_pos.le x
        linarith

private lemma tendsto_sublinearDuhamelIter_of_pos {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n ↦ sublinearDuhamelIter p u₀ n x t) atTop
      (𝓝 (sublinearFujitaSol p u₀ x t)) := by
  rw [sublinearFujitaSol_of_pos ht]
  refine tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n ↦
    sublinearDuhamelIter_mono hp₀ hp₁ hu₀ n x t) ⟨upperODEBarrier p u₀ (max t 0), ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (sublinearDuhamelIter_bounds hp₀ hp₁ hu₀ n).2.2 x t

private lemma tendsto_sublinearDuhamelIter_succ {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) (x t : ℝ) :
    Tendsto (fun n ↦ sublinearDuhamelIter p u₀ (n + 1) x t) atTop
      (𝓝 (sublinearFujitaSol p u₀ x t)) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [sublinearFujitaSol_of_nonpos ht]
    exact tendsto_const_nhds.congr fun n ↦ by simp [ht]
  · exact (tendsto_sublinearDuhamelIter_of_pos hp₀ hp₁ hu₀ x ht).comp (tendsto_add_atTop_nat 1)

private lemma sublinearFujitaSol_meas_and_bounds {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) :
    StronglyMeasurable (fun q : ℝ × ℝ ↦ sublinearFujitaSol p u₀ q.2 q.1) ∧
      (∀ x t, 0 ≤ sublinearFujitaSol p u₀ x t) ∧
      (∀ x t, sublinearFujitaSol p u₀ x t ≤ upperODEBarrier p u₀ (max t 0)) := by
  refine ⟨stronglyMeasurable_of_tendsto atTop
      (fun n ↦ (sublinearDuhamelIter_bounds hp₀ hp₁ hu₀ (n + 1)).1)
      (tendsto_pi_nhds.mpr fun q ↦ tendsto_sublinearDuhamelIter_succ hp₀ hp₁ hu₀ q.2 q.1),
    fun x t ↦ ge_of_tendsto (tendsto_sublinearDuhamelIter_succ hp₀ hp₁ hu₀ x t)
      (Eventually.of_forall fun n ↦ (sublinearDuhamelIter_bounds hp₀ hp₁ hu₀ (n + 1)).2.1 x t),
    fun x t ↦ le_of_tendsto (tendsto_sublinearDuhamelIter_succ hp₀ hp₁ hu₀ x t)
      (Eventually.of_forall fun n ↦ (sublinearDuhamelIter_bounds hp₀ hp₁ hu₀ (n + 1)).2.2 x t)⟩

/-- Duhamel integral fixed-point equation satisfied by `sublinearFujitaSol p u₀` for $0 < p < 1$,
$u_0 \in K^+(\mathbb{R})$, $x \in \mathbb{R}$, and $t \ge 0$. -/
theorem sublinearFujitaSol_duhamel_eq {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    sublinearFujitaSol p u₀ x t =
      TauCeti.heatCauchyPotential u₀ t x +
        TauCeti.heatDuhamelPotential
          (fun s y ↦ sublinearReaction p (sublinearFujitaSol p u₀ y s)) t x := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  set fn : ℕ → ℝ → ℝ → ℝ :=
    fun n s y ↦ sublinearReaction p (sublinearDuhamelIter p u₀ n y s)
  set f : ℝ → ℝ → ℝ := fun s y ↦ sublinearReaction p (sublinearFujitaSol p u₀ y s)
  set B : ℝ := (upperODEBarrier p u₀ t) ^ p
  have hfn_sm : ∀ n, StronglyMeasurable (Function.uncurry (fn n)) := fun n ↦
    (continuous_sublinearReaction hp₀).comp_stronglyMeasurable
      (sublinearDuhamelIter_bounds hp₀ hp₁ hu₀ n).1
  have hfn_bd : ∀ n, ∀ s ∈ Ioo 0 t, ∀ y, ‖fn n s y‖ ≤ B := fun n s hs y ↦ by
    rw [Real.norm_eq_abs]
    exact sublinearReaction_le_of_nonneg_le hp₀ (upperODEBarrier_pos hp₁ hu₀ ht_pos.le).le
      (((sublinearDuhamelIter_bounds hp₀ hp₁ hu₀ n).2.2 y s).trans <| by
        rw [max_eq_left hs.1.le]
        exact upperODEBarrier_mono hp₁ hu₀ hs.1.le hs.2.le)
  have hinner : ∀ s ∈ Ioo 0 t,
      Tendsto (fun n ↦ (TauCeti.heatKernel (t - s) ⋆ fn n s) x) atTop
        (𝓝 ((TauCeti.heatKernel (t - s) ⋆ f s) x)) := by
    intro s hs
    have hτ : 0 < t - s := sub_pos.mpr hs.2
    simp_rw [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦ TauCeti.heatKernel (t - s) y * B)
      (fun n ↦ (((TauCeti.contDiff_heatKernel (E := ℝ) (k := 0) (t - s)).continuous
        ).stronglyMeasurable.mul ((hfn_sm n).comp_measurable
          (measurable_const.prodMk (measurable_const.sub measurable_id)))).aestronglyMeasurable)
      ((TauCeti.integrable_heatKernel hτ).mul_const B)
      (fun n ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos hτ y).le]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using hfn_bd n s hs (x - y))
          (TauCeti.heatKernel_pos hτ y).le)
      (ae_of_all _ fun y ↦ (((continuous_sublinearReaction hp₀).tendsto _).comp
        (tendsto_sublinearDuhamelIter_of_pos hp₀ hp₁ hu₀ (x - y) hs.1)).const_mul _)
  have houter : Tendsto (fun n ↦ TauCeti.heatDuhamelPotential (fn n) t x) atTop
      (𝓝 (TauCeti.heatDuhamelPotential f t x)) := by
    have hrep : ∀ g : ℝ → ℝ → ℝ,
        TauCeti.heatDuhamelPotential g t x =
          ∫ s in Ioo 0 t, (TauCeti.heatKernel (t - s) ⋆ g s) x := fun g ↦ by
      rw [TauCeti.heatDuhamelPotential_def, intervalIntegral.integral_of_le ht_pos.le,
        integral_Ioc_eq_integral_Ioo]
    simp_rw [hrep]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      (fun n ↦ ((TauCeti.intervalIntegrable_heatKernel_convolution (M := B) (hfn_sm n)
        ((ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun s hs ↦
          ae_of_all _ fun y ↦ hfn_bd n s hs y) ht_pos x).1.mono_set
        Ioo_subset_Ioc_self).aestronglyMeasurable)
      (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      (fun n ↦ (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        rw [← TauCeti.heatCauchyPotential_eq_convolution (fn n s) (sub_pos.mpr hs.2) x]
        exact TauCeti.norm_heatCauchyPotential_le (fun y ↦ hfn_bd n s hs y) (t - s) x)
      ((ae_restrict_mem measurableSet_Ioo).mono hinner)
  exact tendsto_nhds_unique (tendsto_sublinearDuhamelIter_succ hp₀ hp₁ hu₀ x t)
    ((tendsto_const_nhds.add houter).congr fun n ↦ by simp [ht_pos.not_ge, fn])

end DuhamelFixedPoint

/-! ### 3. Schauder Bootstrap and Global Classical Well-Posedness -/

section ClassicalBootstrap

private lemma laplacian_eq_deriv_deriv_real' (g : ℝ → ℝ) (x : ℝ) :
    Δ g x = deriv (deriv g) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]

private lemma deriv_deriv_eq_iteratedFDeriv_apply_one (g : ℝ → ℝ) (x : ℝ) :
    deriv (deriv g) x =
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ) ℝ (fun _ ↦ 1)
        (iteratedFDeriv ℝ 2 g x) := by
  have h2 : iteratedDeriv 2 g x = deriv (deriv g) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [← h2, iteratedDeriv_eq_iteratedFDeriv]
  rfl

private lemma exists_holderWith_reaction_slice {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) {T : ℝ} (hT : 0 < T) :
    ∃ Hf : ℝ≥0, ∀ s ∈ Icc 0 T,
      HolderWith Hf ⟨p, hp₀.le⟩ (fun y ↦ sublinearReaction p (sublinearFujitaSol p u₀ y s)) := by
  obtain ⟨hsm_w, _, hle_w⟩ := sublinearFujitaSol_meas_and_bounds hp₀ hp₁ hu₀
  set f : ℝ → ℝ → ℝ := fun s y ↦ sublinearReaction p (sublinearFujitaSol p u₀ y s)
  have hf_sm : StronglyMeasurable (Function.uncurry f) :=
    (continuous_sublinearReaction hp₀).comp_stronglyMeasurable hsm_w
  set M_T : ℝ := (upperODEBarrier p u₀ T) ^ p
  have hM_T_nn : 0 ≤ M_T := Real.rpow_nonneg (upperODEBarrier_pos hp₁ hu₀ hT.le).le p
  have hf_bd : ∀ r ∈ Icc 0 T, ∀ y, ‖f r y‖ ≤ M_T := fun r hr y ↦ by
    rw [Real.norm_eq_abs]
    exact sublinearReaction_le_of_nonneg_le hp₀ (upperODEBarrier_pos hp₁ hu₀ hT.le).le
      ((hle_w y r).trans (by
        rw [max_eq_left hr.1]
        exact upperODEBarrier_mono hp₁ hu₀ hr.1 hr.2))
  obtain ⟨L₀, hL₀⟩ := hu₀.exists_holderWith_one
  obtain ⟨Cd, hCd⟩ := TauCeti.exists_norm_fderiv_heatDuhamelPotential_le (E := ℝ) (F := ℝ)
  set Kd : ℝ := max Cd 0 * M_T * √T
  have hKd : 0 ≤ Kd := by positivity
  set Kw : ℝ≥0 := L₀ + ⟨Kd, hKd⟩
  have hw_lip : ∀ s ∈ Icc 0 T, HolderWith Kw 1 (fun y ↦ sublinearFujitaSol p u₀ y s) := by
    intro s hs
    have hc_lip : HolderWith L₀ 1 (TauCeti.heatCauchyPotential u₀ s) :=
      hL₀.heatCauchyPotential hu₀.continuous s
    have hd_lip : HolderWith ⟨Kd, hKd⟩ 1 (TauCeti.heatDuhamelPotential f s) := by
      refine (LipschitzWith.of_dist_le_mul fun x y ↦ ?_).holderWith
      change dist (TauCeti.heatDuhamelPotential f s x) (TauCeti.heatDuhamelPotential f s y) ≤
        Kd * dist x y
      rcases hs.1.eq_or_lt with rfl | hs_pos
      · simp only [TauCeti.heatDuhamelPotential_zero, Pi.zero_apply, dist_self]
        positivity
      · have hfM_s : ∀ᵐ r ∂volume.restrict (Ioo 0 s), ∀ᵐ z, ‖f r z‖ ≤ M_T :=
          (ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun r hr ↦
            ae_of_all _ fun z ↦ hf_bd r ⟨hr.1.le, hr.2.le.trans hs.2⟩ z
        have hcd := TauCeti.contDiff_heatDuhamelPotential hf_sm hfM_s hs_pos
        have hmvt := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_fderiv_le
          (C := Kd) (fun z _ ↦ hcd.differentiable one_ne_zero z)
          (fun z _ ↦ (hCd hf_sm hfM_s hs_pos z).trans <| by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left Cd 0) hM_T_nn)
              (Real.sqrt_le_sqrt hs.2) (Real.sqrt_nonneg s) (by positivity))
          (mem_univ y) (mem_univ x)
        simpa only [dist_eq_norm] using hmvt
    rw [← holderOnWith_univ]
    refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
    rw [sublinearFujitaSol_duhamel_eq hp₀ hp₁ hu₀ x hs.1,
      sublinearFujitaSol_duhamel_eq hp₀ hp₁ hu₀ y hs.1, dist_eq_norm,
      show (TauCeti.heatCauchyPotential u₀ s x + TauCeti.heatDuhamelPotential f s x) -
          (TauCeti.heatCauchyPotential u₀ s y + TauCeti.heatDuhamelPotential f s y) =
          (TauCeti.heatCauchyPotential u₀ s x - TauCeti.heatCauchyPotential u₀ s y) +
            (TauCeti.heatDuhamelPotential f s x - TauCeti.heatDuhamelPotential f s y) by ring]
    have h1 := hc_lip.dist_le x y
    have h2 := hd_lip.dist_le x y
    simp only [dist_eq_norm, NNReal.coe_one, Real.rpow_one] at h1 h2 ⊢
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    rw [← add_mul]
    rfl
  set α : ℝ≥0 := ⟨p, hp₀.le⟩
  refine ⟨1 * Kw ^ (α : ℝ), fun s hs ↦ ?_⟩
  have hc := (holderWith_sublinearReaction hp₀ hp₁.le).comp (hw_lip s hs)
  have hexp : α * 1 = α := Subtype.ext (mul_one p)
  change HolderWith (1 * Kw ^ (α : ℝ)) (α * 1)
    (fun y ↦ sublinearReaction p (sublinearFujitaSol p u₀ y s)) at hc
  rwa [hexp] at hc

private lemma isParabolicC21Global_and_pde_duhamelPart {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) :
    let f : ℝ → ℝ → ℝ := fun s y ↦ sublinearReaction p (sublinearFujitaSol p u₀ y s)
    let V : ℝ → ℝ → ℝ := fun x t ↦ if t ≤ 0 then 0 else TauCeti.heatDuhamelPotential f t x
    IsParabolicC21Global 0 V ∧
      ∀ x, ∀ t > 0, deriv (V x) t =
        deriv (deriv (fun y ↦ V y t)) x + sublinearReaction p (sublinearFujitaSol p u₀ x t) := by
  intro f V
  obtain ⟨hsm_w, _, hle_w⟩ := sublinearFujitaSol_meas_and_bounds hp₀ hp₁ hu₀
  have hf_sm : StronglyMeasurable (Function.uncurry f) :=
    (continuous_sublinearReaction hp₀).comp_stronglyMeasurable hsm_w
  have hf_slab_bdd : ∀ T > 0, ∃ M : ℝ, ∀ s ∈ Icc 0 T, ∀ y : ℝ, |f s y| ≤ M := fun T hT ↦
    ⟨(upperODEBarrier p u₀ T) ^ p, fun s hs y ↦
      sublinearReaction_le_of_nonneg_le hp₀ (upperODEBarrier_pos hp₁ hu₀ hT.le).le
        ((hle_w y s).trans (by
          rw [max_eq_left hs.1]
          exact upperODEBarrier_mono hp₁ hu₀ hs.1 hs.2))⟩
  have hV_eq_nonneg : ∀ x, ∀ t ≥ 0, V x t = TauCeti.heatDuhamelPotential f t x := by
    intro x t ht
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp [V]
    · simp [V, ht_pos.not_ge]
  have hV_cont : ContinuousOn (Function.uncurry V) (Set.univ ×ˢ Set.Ici 0) :=
    ((continuousOn_heatDuhamelPotential_Ici hf_sm hf_slab_bdd).comp continuous_swap.continuousOn
      (fun (q : ℝ × ℝ) (hq : q ∈ Set.univ ×ˢ Set.Ici 0) ↦ ⟨hq.2, trivial⟩)).congr
      fun q hq ↦ hV_eq_nonneg q.1 q.2 hq.2
  have hw_cont : ContinuousOn (Function.uncurry (sublinearFujitaSol p u₀))
      (Set.univ ×ˢ Set.Ici 0) :=
    ((isParabolicC21Global_heatDiffusionSol hu₀).continuousOn.add hV_cont).congr
      fun ⟨x, t⟩ ⟨_, ht⟩ ↦ by
        dsimp only [Function.uncurry_apply_pair, Pi.add_apply]
        rw [sublinearFujitaSol_duhamel_eq hp₀ hp₁ hu₀ x ht,
          heatDiffusionSol_eq_heatCauchyPotential hu₀ x ht, hV_eq_nonneg x t ht]
  have hf_cont_swap : ContinuousOn (fun q : ℝ × ℝ ↦ f q.2 q.1) (Set.univ ×ˢ Set.Ici 0) :=
    (continuous_sublinearReaction hp₀).comp_continuousOn hw_cont
  set α : ℝ≥0 := ⟨p, hp₀.le⟩
  have hα₀ : 0 < α := hp₀
  have hα₁ : α < 1 := hp₁
  have hα₂ : α < 2 := by exact_mod_cast hp₁.trans one_lt_two
  have hV_cd : ∀ t > 0, ContDiff ℝ 2 (fun y ↦ V y t) := by
    intro t ht
    obtain ⟨Hf, hHf⟩ := exists_holderWith_reaction_slice hp₀ hp₁ hu₀ ht
    obtain ⟨M, hM⟩ := hf_slab_bdd t ht
    have hfun : (fun y ↦ V y t) = TauCeti.heatDuhamelPotential f t :=
      funext fun y ↦ by simp [V, ht.not_ge]
    rw [hfun]
    exact TauCeti.contDiff_heatDuhamelPotential_of_holderWith (M := M) hf_sm
      ((ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun s hs ↦
        ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hM s ⟨hs.1.le, hs.2.le⟩ y)
      ((ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun s hs ↦
        hHf s ⟨hs.1.le, hs.2.le⟩)
      hα₀ ht
  have hV_uxx : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (deriv (fun y ↦ V y q.2)) q.1)
      (Set.univ ×ˢ Set.Ioi 0) := by
    rintro ⟨x₀, t₀⟩ ⟨-, ht₀ : 0 < t₀⟩
    set T : ℝ := t₀ + 1
    have hT : 0 < T := by linarith
    obtain ⟨M, hM⟩ := hf_slab_bdd T hT
    obtain ⟨Hf, hHf⟩ := exists_holderWith_reaction_slice hp₀ hp₁ hu₀ hT
    obtain ⟨Cs, hCs⟩ :=
      TauCeti.exists_holderWith_iteratedFDeriv_two_heatDuhamelPotential (E := ℝ) (F := ℝ) hα₀ hα₁
    obtain ⟨Ct, hCt⟩ :=
      TauCeti.exists_holderOnWith_iteratedFDeriv_two_heatDuhamelPotential (E := ℝ) (F := ℝ) hα₀ hα₂
    have hfM_T : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ᵐ y, ‖f s y‖ ≤ M :=
      (ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun s hs ↦
        ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hM s ⟨hs.1.le, hs.2.le⟩ y
    have hH_T : ∀ᵐ s ∂volume.restrict (Ioo 0 T), HolderWith Hf α (f s) :=
      (ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun s hs ↦ hHf s ⟨hs.1.le, hs.2.le⟩
    have hifd_ca : ContinuousAt
        (fun q : ℝ × ℝ ↦ iteratedFDeriv ℝ 2 (TauCeti.heatDuhamelPotential f q.2) q.1)
        (x₀, t₀) := by
      rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      set g : ℝ × ℝ → ℝ := fun q ↦
        (Cs * Hf : ℝ≥0) * dist q.1 x₀ ^ p + (Ct * Hf : ℝ≥0) * dist q.2 t₀ ^ (p / 2)
      have hg_cont : Continuous g :=
        (continuous_const.mul ((continuous_fst.dist continuous_const).rpow_const
          fun _ ↦ Or.inr hp₀.le)).add
          (continuous_const.mul ((continuous_snd.dist continuous_const).rpow_const
            fun _ ↦ Or.inr (half_pos hp₀).le))
      have hg0 : Tendsto g (𝓝 (x₀, t₀)) (𝓝 0) := by
        simpa [g, Real.zero_rpow hp₀.ne', Real.zero_rpow (half_pos hp₀).ne'] using
          hg_cont.tendsto (x₀, t₀)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hg0
      filter_upwards [((isOpen_univ (X := ℝ)).prod (isOpen_Ioo (a := 0) (b := T))).mem_nhds
        ⟨trivial, ht₀, lt_add_one t₀⟩] with ⟨x, t⟩ ⟨_, ht_mem⟩
      have hsp := (hCs hf_sm
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht_mem.2.le) hfM_T)
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht_mem.2.le) hH_T)
        ht_mem.1).dist_le x x₀
      have htm := (hCt hf_sm hfM_T hH_T x₀).dist_le (x := t) (y := t₀)
        ⟨ht_mem.1.le, ht_mem.2.le⟩ ⟨ht₀.le, (lt_add_one t₀).le⟩
      rw [dist_eq_norm] at hsp htm
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (iteratedFDeriv ℝ 2 (TauCeti.heatDuhamelPotential f t) x)
        (iteratedFDeriv ℝ 2 (TauCeti.heatDuhamelPotential f t) x₀)
        (iteratedFDeriv ℝ 2 (TauCeti.heatDuhamelPotential f t₀) x₀)
      have hexp2 : ((α / 2 : ℝ≥0) : ℝ) = p / 2 := rfl
      rw [hexp2] at htm
      exact htri.trans (add_le_add hsp htm)
    have hdxx_ca : ContinuousAt
        (fun q : ℝ × ℝ ↦ deriv (deriv (TauCeti.heatDuhamelPotential f q.2)) q.1) (x₀, t₀) := by
      have heval := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ) ℝ
        (fun _ ↦ 1)).continuous.continuousAt.comp hifd_ca
      exact heval.congr (Eventually.of_forall fun q ↦
        (deriv_deriv_eq_iteratedFDeriv_apply_one _ _).symm)
    refine (hdxx_ca.congr ?_).continuousWithinAt
    filter_upwards [((isOpen_univ (X := ℝ)).prod (isOpen_Ioi (a := (0 : ℝ)))).mem_nhds
      ⟨trivial, ht₀⟩] with ⟨x, t⟩ ⟨_, ht⟩
    have hfun : (fun y ↦ V y t) = TauCeti.heatDuhamelPotential f t :=
      funext fun y ↦ by simp [V, ht.not_ge]
    rw [hfun]
  have hV_hasDeriv : ∀ x, ∀ t > 0,
      HasDerivAt (V x) (deriv (deriv (fun y ↦ V y t)) x + f t x) t := by
    intro x t ht
    set T : ℝ := t + 1
    have hT : 0 < T := by linarith
    obtain ⟨M, hM⟩ := hf_slab_bdd T hT
    obtain ⟨Hf, hHf⟩ := exists_holderWith_reaction_slice hp₀ hp₁ hu₀ hT
    have hfx_ca : ContinuousAt (fun s ↦ f s x) t := by
      have hca := (hf_cont_swap.mono (prod_mono le_rfl Ioi_subset_Ici_self)).continuousAt
        (((isOpen_univ (X := ℝ)).prod (isOpen_Ioi (a := (0 : ℝ)))).mem_nhds
          (x := (x, t)) ⟨trivial, ht⟩)
      exact hca.comp (continuous_const.prodMk continuous_id).continuousAt
    have hda := TauCeti.hasDerivAt_heatDuhamelPotential (M := M) hf_sm
      ((ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun s hs ↦
        ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hM s ⟨hs.1.le, hs.2.le⟩ y)
      ((ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun s hs ↦
        hHf s ⟨hs.1.le, hs.2.le⟩)
      hα₀ hα₂ ⟨ht, lt_add_one t⟩ hfx_ca
    have hfun : (fun y ↦ V y t) = TauCeti.heatDuhamelPotential f t :=
      funext fun y ↦ by simp [V, ht.not_ge]
    rw [laplacian_eq_deriv_deriv_real', ← hfun] at hda
    exact hda.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ by simp [V, hs.not_ge])
  have hpde : ∀ x, ∀ t > 0, deriv (V x) t = deriv (deriv (fun y ↦ V y t)) x + f t x :=
    fun x t ht ↦ (hV_hasDeriv x t ht).deriv
  have hV_ut : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (V q.1) q.2) (Set.univ ×ˢ Set.Ioi 0) :=
    (hV_uxx.add (hf_cont_swap.mono (prod_mono le_rfl Ioi_subset_Ici_self))).congr
      fun ⟨x, t⟩ ⟨_, ht⟩ ↦ by
        dsimp only [Pi.add_apply]
        exact hpde x t ht
  exact ⟨IsParabolicC21Global.of_uxx_ut hV_cont hV_cd
    (fun x t ht ↦ (hV_hasDeriv x t ht).differentiableAt) hV_uxx hV_ut, hpde⟩

/-- For $0 < p < 1$ and $u_0 \in K^+(\mathbb{R})$, `sublinearFujitaSol p u₀` is a global classical
solution to the sublinear Fujita problem $[F(p)]$. -/
theorem isSublinearFujitaGlobalSol_sublinearFujitaSol {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) :
    IsSublinearFujitaGlobalSol p u₀ (sublinearFujitaSol p u₀) := by
  set f : ℝ → ℝ → ℝ := fun s y ↦ sublinearReaction p (sublinearFujitaSol p u₀ y s)
  set V : ℝ → ℝ → ℝ := fun x t ↦ if t ≤ 0 then 0 else TauCeti.heatDuhamelPotential f t x
  obtain ⟨hV_reg, hV_pde⟩ := isParabolicC21Global_and_pde_duhamelPart hp₀ hp₁ hu₀
  have hD_reg : IsParabolicC21Global 0 (heatDiffusionSol u₀) :=
    isParabolicC21Global_heatDiffusionSol hu₀
  have hdecomp : sublinearFujitaSol p u₀ = fun x t ↦ heatDiffusionSol u₀ x t + V x t := by
    ext x t
    rcases le_or_gt t 0 with ht | ht
    · simp [V, ht]
    · simp [V, ht.not_ge, sublinearFujitaSol_duhamel_eq hp₀ hp₁ hu₀ x ht.le,
        heatDiffusionSol_eq_heatCauchyPotential hu₀ x ht.le, f]
  have hu_reg : IsParabolicC21Global 0 (sublinearFujitaSol p u₀) := by
    rw [hdecomp]
    exact hD_reg.add hV_reg
  obtain ⟨_, hnn_w, hle_w⟩ := sublinearFujitaSol_meas_and_bounds hp₀ hp₁ hu₀
  rw [isSublinearFujitaGlobalSol_def]
  refine ⟨hu_reg, fun T hT ↦ ?_, sublinearFujitaSol_zero p u₀, fun x t ht ↦ ?_⟩
  · rw [isBoundedOnSlab_def]
    refine ⟨upperODEBarrier p u₀ T, fun x t ht ↦ ?_⟩
    rw [abs_of_nonneg (hnn_w x t)]
    exact (hle_w x t).trans (by
      rw [max_eq_left ht.1]
      exact upperODEBarrier_mono hp₁ hu₀ ht.1 ht.2)
  · rw [sublinearFujitaOp_def]
    have hdt : deriv (sublinearFujitaSol p u₀ x) t =
        deriv (heatDiffusionSol u₀ x) t + deriv (V x) t := by
      rw [hdecomp]
      exact deriv_fun_add (hD_reg.differentiableAt_time x ht) (hV_reg.differentiableAt_time x ht)
    have hdxx : deriv (deriv (fun y ↦ sublinearFujitaSol p u₀ y t)) x =
        deriv (deriv (fun y ↦ heatDiffusionSol u₀ y t)) x + deriv (deriv (fun y ↦ V y t)) x := by
      have hd1 : deriv (fun y ↦ sublinearFujitaSol p u₀ y t) =
          fun y ↦ deriv (fun z ↦ heatDiffusionSol u₀ z t) y + deriv (fun z ↦ V z t) y := by
        ext y
        rw [hdecomp]
        exact deriv_fun_add ((hD_reg.contDiff_space ht).differentiable (by norm_num) y)
          ((hV_reg.contDiff_space ht).differentiable (by norm_num) y)
      rw [hd1]
      exact deriv_fun_add ((hD_reg.contDiff_space ht).differentiable_deriv_two x)
        ((hV_reg.contDiff_space ht).differentiable_deriv_two x)
    rw [hdt, hdxx, deriv_time_heatDiffusionSol hu₀ x ht, hV_pde x t ht]
    ring

/-- Every global classical solution $u$ to $[F(p)]$ with $0 < p < 1$ and $u_0 \in K^+(\mathbb{R})$
coincides with `sublinearFujitaSol p u₀` on $\overline{D}_\infty$. -/
theorem eq_sublinearFujitaSol_of_isSublinearFujitaGlobalSol {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) {u : ℝ → ℝ → ℝ}
    (hu : IsSublinearFujitaGlobalSol p u₀ u) :
    ∀ x, ∀ t ≥ 0, u x t = sublinearFujitaSol p u₀ x t :=
  eq_of_isSublinearFujitaGlobalSol hp₀ hp₁ hu₀ hu
    (isSublinearFujitaGlobalSol_sublinearFujitaSol hp₀ hp₁ hu₀)

/-- Global classical existence for $[F(p)]$: for $0 < p < 1$ and $u_0 \in K^+(\mathbb{R})$, there
exists a global classical solution $u : \overline{D}_\infty \to \mathbb{R}$ to $[F(p)]$. -/
theorem exists_isSublinearFujitaGlobalSol {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) :
    ∃ u : ℝ → ℝ → ℝ, IsSublinearFujitaGlobalSol p u₀ u :=
  ⟨sublinearFujitaSol p u₀, isSublinearFujitaGlobalSol_sublinearFujitaSol hp₀ hp₁ hu₀⟩

/-- Global classical existence and uniqueness on $\overline{D}_\infty$ for $[F(p)]$: for
$0 < p < 1$ and $u_0 \in K^+(\mathbb{R})$, there exists a global classical solution $u$ to
$[F(p)]$, and every global classical solution agrees with $u$ for all $x \in \mathbb{R}$ and
$t \ge 0$. -/
theorem existsUnique_isSublinearFujitaGlobalSol {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsSublinearInitialData u₀) :
    ∃ u : ℝ → ℝ → ℝ, IsSublinearFujitaGlobalSol p u₀ u ∧
      ∀ v, IsSublinearFujitaGlobalSol p u₀ v → ∀ x, ∀ t ≥ 0, v x t = u x t :=
  ⟨sublinearFujitaSol p u₀, isSublinearFujitaGlobalSol_sublinearFujitaSol hp₀ hp₁ hu₀,
    fun _ hv ↦ eq_sublinearFujitaSol_of_isSublinearFujitaGlobalSol hp₀ hp₁ hu₀ hv⟩

end ClassicalBootstrap

end Papers.arxiv_2411_07437

end
