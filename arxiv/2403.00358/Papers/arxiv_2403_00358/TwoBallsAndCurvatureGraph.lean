module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuniyasu Misu, "A game-theoretic approach
   to the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow
   equation", arXiv:2403.00358, https://arxiv.org/abs/2403.00358. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00358.AsymptoticsNoForce
public import Papers.arxiv_2403_00358.Defs
public import Papers.arxiv_2403_00358.TwoBallsGame

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2403_00358.EvolutionUniqueness
import Papers.arxiv_2403_00358.GameInitialAndConvergence
import Papers.arxiv_2403_00358.PacmanEvolution
import Papers.arxiv_2403_00358.SignedDistData

/-!
# Two Small Balls Evolution and Bounded-Curvature Component Graph

Full asymptotic evolution theorem `prop_twoBalls`, bounded-curvature
component graph `curvObstacleGraph`, and connectivity under `(A2)` (`0_main.tex:1155-1216`) in
Section 4.2 of Kuniyasu Misu, *"A game-theoretic approach to the asymptotic behavior of solutions
to an obstacle problem for the mean curvature flow equation"* (`arXiv:2403.00358`), under standard
Lean axioms.

## Main declarations

* `prop_twoBalls`: full `prop:twoBalls` asymptotic evolution sandwich under `(A1)` and `(A2)`.
* `curvObstacleGraph`, `curvObstacleGraph_def`, `curvObstacleGraph_adj_iff`: bounded-curvature
  component connectivity graph `G = (V, E)` (`0_main.tex:1210-1216`).
* `curvObstacleGraph_connected_of_condA2`: connectedness of `curvObstacleGraph` on
  `twoBallsObstacle d_sep r` under `(A2)`.

## Source correspondence

* `0_main.tex`:
  - `1155–1209`: `\label{prop:twoBalls}` (`prop_twoBalls`).
  - `1210–1216`: Bounded-curvature connectivity graph remark (`curvObstacleGraph`,
    `curvObstacleGraph_connected_of_condA2`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00358

open Bornology Filter Metric Set Topology
open scoped RealInnerProductSpace

/-! ### File-Local Helpers -/

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma ne_univ_of_bounded {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsBounded S) :
    S ≠ Set.univ := fun hu ↦ by
  obtain ⟨R, hR⟩ := hS.subset_ball (0 : EuclideanSpace ℝ (Fin 2))
  let w : EuclideanSpace ℝ (Fin 2) := !₂[0, max R 0 + 1]
  have hw : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR (hu ▸ mem_univ w)
  have hsq : ‖w‖ ^ 2 = (max R 0 + 1) ^ 2 := by rw [norm_sq_fin2]; simp [w]
  have hnorm : ‖w‖ = max R 0 + 1 := by nlinarith [norm_nonneg w, le_max_right R 0]
  linarith [le_max_left R 0]

/-! ### Two Small Balls Evolution (`prop:twoBalls`, `0_main.tex:1155-1209`) -/

/-- Full Two Small Balls asymptotic evolution theorem (`prop:twoBalls`, `0_main.tex:1155-1209`):
assuming `(A1)` and `(A2)`, both `D_t` and `E_t` satisfy `A^{int} ⊆ liminfSets · ⊆ limsupSets · ⊆ A`
for `A = nuHull ν (twoBallsObstacle d_sep r)`. -/
theorem prop_twoBalls {ν d_sep r : ℝ} (hν : 0 < ν) (hd : 0 < d_sep) (hr : 0 < r)
    {D0 : Set (EuclideanSpace ℝ (Fin 2))} (hD0_open : IsOpen D0)
    (hSub : twoBallsObstacle d_sep r ⊆ D0) (hA1 : CondA1 ν D0) (hA2 : CondA2 ν d_sep r D0)
    {D E : ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsOpenEvolution ν D0 (twoBallsObstacle d_sep r) Set.univ D)
    (hE : IsClosedEvolution ν (closure D0) (closure (twoBallsObstacle d_sep r)) Set.univ E) :
    let A := nuHull ν (twoBallsObstacle d_sep r)
    (interior A ⊆ liminfSets D ∧ liminfSets D ⊆ limsupSets D ∧ limsupSets D ⊆ A) ∧
      (interior A ⊆ liminfSets E ∧ liminfSets E ⊆ limsupSets E ∧ limsupSets E ⊆ A) := by
  intro A
  have ha : (-1 : ℝ) < 0 := by norm_num
  have hOM_open := isOpen_twoBallsObstacle d_sep r
  obtain ⟨_, _, _, hD0_ball_z⟩ := (condA1_iff ν D0).mp hA1
  have hD0_bdd : IsBounded D0 := Metric.isBounded_ball.subset hD0_ball_z
  obtain ⟨R₁, hR₁⟩ := hD0_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin 2))
  set R₀ := max R₁ 1; have hR₀ : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R₁ 1)
  have hD0_ball : D0 ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀ :=
    hR₁.trans (Metric.ball_subset_ball (le_max_left _ _))
  set ψMinus : EuclideanSpace ℝ (Fin 2) → ℝ := signedDistPlateau (-1) (twoBallsObstacle d_sep r)
  set ψPlus : EuclideanSpace ℝ (Fin 2) → ℝ := canonicalUpperObs (-1) R₀ Set.univ
  set u0 : EuclideanSpace ℝ (Fin 2) → ℝ := signedDistPlateau (-1) D0
  have hψp_eq : ∀ y, ψPlus y = max (2 * R₀ + 2) 2 := fun y ↦ by
    dsimp only [ψPlus]; rw [canonicalUpperObs_def, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    norm_num
  have hD0_u : D0 ≠ Set.univ := ne_univ_of_bounded hD0_bdd
  obtain ⟨_, R_om, hR_om, hom_ext⟩ :=
    initialPlateau_iff.mp (initialPlateau_signedDistPlateau ha (hD0_bdd.subset hSub))
  have hcompat : ∀ y, ψMinus y ≤ u0 y ∧ u0 y ≤ ψPlus y := fun y ↦
    ⟨signedDistPlateau_mono ha hSub hD0_u y,
      signedDistPlateau_le_canonicalUpperObs (by decide) ha hR₀ hD0_ball (subset_univ _) y⟩
  have hobs_ext : ∃ R_e > 0, ∀ y, y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R_e →
      ψMinus y ≤ -1 ∧ -1 ≤ ψPlus y :=
    ⟨R_om, hR_om, fun y hy ↦ ⟨(hom_ext y hy).le, le_canonicalUpperObs ha R₀ Set.univ y⟩⟩
  have hψp_c : Continuous ψPlus := (lipschitzWith_canonicalUpperObs (-1) R₀ Set.univ).continuous
  have hψp_pos : ∃ m_plus > 0, ∀ y, m_plus ≤ ψPlus y :=
    ⟨2, two_pos, fun y ↦ by rw [hψp_eq]; exact le_max_right _ _⟩
  have hD_lower : interior A ⊆ liminfSets D := fun x hx ↦ by
    obtain ⟨τ, hτ, c, hc, ε₀, hε₀, hgame⟩ := twoBalls_paul_gameValue_bound hν hd hr ha hD0_open
      hSub hA1 hA2 hψp_c hψp_pos hx
    rw [liminfSets_def, mem_iUnion₂]
    refine ⟨τ, hτ, mem_iInter₂.mpr fun t ht ↦ mem_openEvolution_of_eventually_gameValue_ge
      (by decide) ν ⟨2, lipschitzWith_signedDistPlateau (-1) _⟩
      ⟨2, lipschitzWith_canonicalUpperObs (-1) R₀ Set.univ⟩ (continuous_signedDistPlateau (-1) D0)
      (initialPlateau_signedDistPlateau ha hD0_bdd) hcompat hobs_ext
      (setOf_pos_signedDistPlateau ha hD0_open).symm
      (setOf_pos_signedDistPlateau ha hOM_open).symm
      (setOf_pos_canonicalUpperObs ha isOpen_univ).symm hD (hτ.trans ht).le hc
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hε₀) (hgame t ht))⟩
  have hE_upper : limsupSets E ⊆ A := lem_gote1011 hν hD0_open hOM_open hSub hA1 hE
  have hDE : ∀ t > 0, D t ⊆ E t := fun t ht ↦
    isOpenEvolution_subset_isClosedEvolution hD hE subset_closure subset_closure Subset.rfl t ht.le
  exact ⟨⟨hD_lower, liminfSets_subset_limsupSets D, (limsupSets_mono hDE).trans hE_upper⟩,
    ⟨hD_lower.trans (liminfSets_mono hDE), liminfSets_subset_limsupSets E, hE_upper⟩⟩

/-! ### Bounded-Curvature Component Graph (`0_main.tex:1210-1216`) -/

private lemma hasBoundedCurvatureCurve_reverse {ν : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : HasBoundedCurvatureCurve ν γ) :
    HasBoundedCurvatureCurve ν (fun t ↦ γ (1 - t)) := by
  obtain ⟨hcd, hreg, hκ⟩ := (hasBoundedCurvatureCurve_def ν γ).mp hγ
  have hmaps : MapsTo (fun u : ℝ ↦ 1 - u) (Icc 0 1) (Icc 0 1) :=
    fun u ⟨hu0, hu1⟩ ↦ ⟨by linarith, by linarith⟩
  have hsub_cd : ContDiff ℝ 2 (fun u : ℝ ↦ 1 - u) := contDiff_const.sub contDiff_id
  have hsub_deriv : ∀ u : ℝ, HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) u := fun u ↦ by
    have h1 := (hasDerivAt_id u).const_sub (1 : ℝ)
    simpa using h1
  refine (hasBoundedCurvatureCurve_def ν _).mpr ⟨hcd.comp hsub_cd.contDiffOn hmaps, fun t ht ↦ ?_,
    fun t ht ↦ ?_⟩
  · set s := 1 - t
    have hs : s ∈ Icc (0 : ℝ) 1 := hmaps ht
    have hdiff_s : DifferentiableWithinAt ℝ γ (Icc 0 1) s :=
      hcd.differentiableOn (by norm_num) s hs
    have hcomp := hdiff_s.hasDerivWithinAt.scomp t (hsub_deriv t).hasDerivWithinAt hmaps
    rw [show (fun u ↦ γ (1 - u)) = (γ ∘ fun s ↦ 1 - s) from rfl,
      hcomp.derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) t ht),
      show (-1 : ℝ) • derivWithin γ (Icc 0 1) s = -derivWithin γ (Icc 0 1) s by simp]
    exact neg_ne_zero.mpr (hreg s hs)
  · have h1mt : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1mt_mem : Icc (0 : ℝ) 1 ∈ 𝓝 (1 - t) := Icc_mem_nhds h1mt.1 h1mt.2
    have hcd_loc : ContDiffAt ℝ 2 γ (1 - t) := hcd.contDiffAt h1mt_mem
    have hderiv_ev :
        (fun s ↦ deriv (fun u ↦ γ (1 - u)) s) =ᶠ[𝓝 t] fun s ↦ -deriv γ (1 - s) := by
      have hopen : Ioo (0 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
      filter_upwards [hopen] with s hs
      have hs1 : 1 - s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hd_s : HasDerivAt γ (deriv γ (1 - s)) (1 - s) :=
        ((hcd.contDiffAt (Icc_mem_nhds hs1.1 hs1.2)).differentiableAt (by norm_num)).hasDerivAt
      exact (hd_s.scomp s (hsub_deriv s)).deriv.trans (by simp)
    have huTan_ev :
        (fun s ↦ ‖deriv (fun u ↦ γ (1 - u)) s‖⁻¹ • deriv (fun u ↦ γ (1 - u)) s) =ᶠ[𝓝 t]
          fun s ↦ -(‖deriv γ (1 - s)‖⁻¹ • deriv γ (1 - s)) := by
      filter_upwards [hderiv_ev] with s hs
      rw [hs, norm_neg, smul_neg]
    let uTan : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ ‖deriv γ s‖⁻¹ • deriv γ s
    have hne_s : deriv γ (1 - t) ≠ 0 := by
      have h1 := hreg (1 - t) (Ioo_subset_Icc_self h1mt)
      rwa [derivWithin_of_mem_nhds h1mt_mem] at h1
    have hg'_diff : DifferentiableAt ℝ (deriv γ) (1 - t) :=
      (hcd_loc.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hnrm : HasDerivAt (fun s ↦ ‖deriv γ s‖)
        (2 * ⟪deriv γ (1 - t), deriv (deriv γ) (1 - t)⟫ /
          (2 * Real.sqrt (‖deriv γ (1 - t)‖ ^ 2))) (1 - t) := by
      have h1 := hg'_diff.hasDerivAt.norm_sq.sqrt
        (ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hne_s)))
      rwa [show (fun s ↦ Real.sqrt (‖deriv γ s‖ ^ 2)) = (fun s ↦ ‖deriv γ s‖) from
        funext fun s ↦ Real.sqrt_sq (norm_nonneg _)] at h1
    have huTan_diff : DifferentiableAt ℝ uTan (1 - t) :=
      ((hnrm.inv (norm_ne_zero_iff.mpr hne_s)).smul hg'_diff.hasDerivAt).differentiableAt
    have hrev_tan : deriv (fun s ↦ -(uTan (1 - s))) t = deriv uTan (1 - t) := by
      have h1 := (huTan_diff.hasDerivAt.scomp t (hsub_deriv t)).neg
      exact h1.deriv.trans (by simp)
    have h1 := Filter.EventuallyEq.deriv_eq huTan_ev
    have hdv : deriv (fun u ↦ γ (1 - u)) t = -deriv γ (1 - t) := mem_of_mem_nhds hderiv_ev
    rw [h1, hrev_tan, hdv, norm_neg]
    exact hκ (1 - t) h1mt

/-- Bounded-curvature component connectivity graph `G = (V, E)` (`0_main.tex:1210-1216`):
distinct connected components `O, P` of `OMinus` are adjacent iff there exist `x ∈ O`, `y ∈ P`,
and a `ν`-curvature-bounded curve `γ ∈ C²([0, 1]; ℝ²)` with `γ 0 = x`, `γ 1 = y`, and
`γ([0, 1]) ⊆ D0`. -/
def curvObstacleGraph (ν : ℝ) (OMinus D0 : Set (EuclideanSpace ℝ (Fin 2))) :
    SimpleGraph (ObstacleComponent OMinus) where
  Adj O P := O ≠ P ∧ ∃ x ∈ O.1, ∃ y ∈ P.1, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
    HasBoundedCurvatureCurve ν γ ∧ γ 0 = x ∧ γ 1 = y ∧ (γ '' Icc 0 1) ⊆ D0
  symm := {
    symm := fun _ _ ⟨hne, x, hx, y, hy, γ, hγ, h0, h1, him⟩ ↦
      ⟨hne.symm, y, hy, x, hx, fun t ↦ γ (1 - t), hasBoundedCurvatureCurve_reverse hγ,
        by simpa using h1, by simpa using h0, fun z ⟨t, ht, hzt⟩ ↦
          him ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, hzt⟩⟩ }
  loopless := { irrefl := fun _ ⟨hne, _⟩ ↦ hne rfl }

theorem curvObstacleGraph_def (ν : ℝ) (OMinus D0 : Set (EuclideanSpace ℝ (Fin 2))) :
    (curvObstacleGraph ν OMinus D0).Adj = fun O P ↦
      O ≠ P ∧ ∃ x ∈ O.1, ∃ y ∈ P.1, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
        HasBoundedCurvatureCurve ν γ ∧ γ 0 = x ∧ γ 1 = y ∧ (γ '' Icc 0 1) ⊆ D0 := by
  rw [curvObstacleGraph]

@[simp]
theorem curvObstacleGraph_adj_iff (ν : ℝ) (OMinus D0 : Set (EuclideanSpace ℝ (Fin 2)))
    (O P : ObstacleComponent OMinus) :
    (curvObstacleGraph ν OMinus D0).Adj O P ↔
      O ≠ P ∧ ∃ x ∈ O.1, ∃ y ∈ P.1, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
        HasBoundedCurvatureCurve ν γ ∧ γ 0 = x ∧ γ 1 = y ∧ (γ '' Icc 0 1) ⊆ D0 := by
  rw [curvObstacleGraph_def]

private lemma graph_curve_endpoints_aux {ν a_p b_p : ℝ} {f : ℝ → ℝ} (hab : a_p < b_p)
    {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓ_def : Γ = {w : EuclideanSpace ℝ (Fin 2) | a_p ≤ w 0 ∧ w 0 ≤ b_p ∧ w 1 = f (w 0)})
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : HasBoundedCurvatureCurve ν γ)
    (hΓ_eq : Γ = γ '' Icc 0 1) :
    (γ 0 = !₂[a_p, f a_p] ∧ γ 1 = !₂[b_p, f b_p]) ∨
      (γ 0 = !₂[b_p, f b_p] ∧ γ 1 = !₂[a_p, f a_p]) := by
  obtain ⟨hγ_cd, hγ_reg, _⟩ := (hasBoundedCurvatureCurve_def ν γ).mp hγ
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, a_p ≤ γ t 0 ∧ γ t 0 ≤ b_p ∧ γ t 1 = f (γ t 0) :=
    fun t ht ↦ by have : γ t ∈ Γ := hΓ_eq ▸ ⟨t, ht, rfl⟩; rwa [hΓ_def] at this
  have hno_extr : ∀ (σ t₀ : ℝ), σ ^ 2 = 1 → t₀ ∈ Ioo (0 : ℝ) 1 →
      ¬ (∀ t ∈ Icc (0 : ℝ) 1, σ * γ t 0 ≤ σ * γ t₀ 0) := fun σ t₀ hσ ht₀ hmax ↦ by
    have hσ_ne : σ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hσ; norm_num at hσ
    have hcd_int : ∀ s ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 γ s :=
      fun s hs ↦ hγ_cd.contDiffAt (Icc_mem_nhds hs.1 hs.2)
    have hd_coord : ∀ (i : Fin 2), ∀ s ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun u ↦ γ u i) ((deriv γ s) i) s := fun i s hs ↦ by
      let ei : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1
      simpa [ei, EuclideanSpace.inner_single_left] using (hasDerivAt_const s ei).inner ℝ
        ((hcd_int s hs).differentiableAt (by norm_num)).hasDerivAt
    have hlmax : IsLocalMax (fun u ↦ σ * γ u 0) t₀ :=
      Filter.eventually_of_mem (Icc_mem_nhds ht₀.1 ht₀.2) hmax
    have hd0_zero : (deriv γ t₀) 0 = 0 := (mul_eq_zero.mp
      (IsLocalMax.hasDerivAt_eq_zero hlmax ((hd_coord 0 t₀ ht₀).const_mul σ))).resolve_left hσ_ne
    have hd_ne : deriv γ t₀ ≠ 0 := by
      have h1 := hγ_reg t₀ ⟨ht₀.1.le, ht₀.2.le⟩
      rwa [derivWithin_of_mem_nhds (Icc_mem_nhds ht₀.1 ht₀.2)] at h1
    have hd1_ne : (deriv γ t₀) 1 ≠ 0 := fun h10 ↦ hd_ne (by ext i; fin_cases i <;> assumption)
    let sgn1 : ℝ := if 0 < (deriv γ t₀) 1 then 1 else -1
    have hsgn1_pos : 0 < sgn1 * (deriv γ t₀) 1 := by
      dsimp only [sgn1]; split_ifs with h <;>
        [linarith; linarith [lt_of_le_of_ne (not_lt.mp h) hd1_ne]]
    have hcont_d1 : ContinuousAt (fun s ↦ sgn1 * (deriv γ s) 1) t₀ :=
      continuousAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.continuousAt.comp
        ((hcd_int t₀ ht₀).derivWithin (m := 1) (by norm_num)).continuousAt)
    obtain ⟨δ_c, _, hpos_nb⟩ := Metric.continuousAt_iff.mp hcont_d1 _ hsgn1_pos
    set η : ℝ := min (δ_c / 2) (min (t₀ / 2) ((1 - t₀) / 2))
    have hη_pos : 0 < η :=
      lt_min (by positivity) (lt_min (by linarith [ht₀.1]) (by linarith [ht₀.2]))
    have hη_t0 : η ≤ t₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hη_1t0 : η ≤ (1 - t₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hη_δc : η ≤ δ_c / 2 := min_le_left _ _
    have hJ_sub : Icc (t₀ - η) (t₀ + η) ⊆ Ioo 0 1 := fun s ⟨hs1, hs2⟩ ↦
      ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
    have hmono_y : StrictMonoOn (fun s ↦ sgn1 * γ s 1) (Icc (t₀ - η) (t₀ + η)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuousOn_const.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp_continuousOn hγ_cd.continuousOn).mono
          fun u hu ↦ ⟨(hJ_sub hu).1.le, (hJ_sub hu).2.le⟩)) fun s hs ↦ ?_
      rw [interior_Icc] at hs
      rw [((hd_coord 1 s (hJ_sub ⟨hs.1.le, hs.2.le⟩)).const_mul sgn1).deriv]
      have hd_lt : dist s t₀ < δ_c := by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hb := hpos_nb hd_lt; rw [Real.dist_eq] at hb; linarith [(abs_lt.mp hb).1]
    have hinj_y : Set.InjOn (fun s ↦ γ s 1) (Icc (t₀ - η) (t₀ + η)) :=
      fun s₁ hs₁ s₂ hs₂ heq ↦ hmono_y.injOn hs₁ hs₂ (by simp [heq])
    have hlt_side : ∀ s ∈ Icc (t₀ - η) (t₀ + η), s ≠ t₀ → σ * γ s 0 < σ * γ t₀ 0 :=
      fun s hs hne ↦ (hmax s ⟨(hJ_sub hs).1.le, (hJ_sub hs).2.le⟩).lt_of_ne fun heq ↦ hne <|
        hinj_y hs ⟨by linarith, by linarith⟩ <| by
          dsimp only; rw [(hγ_mem s ⟨(hJ_sub hs).1.le, (hJ_sub hs).2.le⟩).2.2,
            (hγ_mem t₀ ⟨ht₀.1.le, ht₀.2.le⟩).2.2, mul_left_cancel₀ hσ_ne heq]
    set m_val := max (σ * γ (t₀ - η) 0) (σ * γ (t₀ + η) 0)
    have hm_lt : m_val < σ * γ t₀ 0 := max_lt (hlt_side _ ⟨le_rfl, by linarith⟩ (by linarith))
      (hlt_side _ ⟨by linarith, le_rfl⟩ (by linarith))
    have hcont_x : ContinuousOn (fun s ↦ σ * γ s 0) (Icc 0 1) := continuousOn_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn hγ_cd.continuousOn)
    obtain ⟨s₁, hs₁, hs₁_eq⟩ := intermediate_value_Icc (by linarith : t₀ - η ≤ t₀)
      (hcont_x.mono fun u hu ↦ ⟨(hJ_sub ⟨hu.1, by linarith [hu.2]⟩).1.le,
        (hJ_sub ⟨hu.1, by linarith [hu.2]⟩).2.le⟩) ⟨le_max_left _ _, hm_lt.le⟩
    obtain ⟨s₂, hs₂, hs₂_eq⟩ := intermediate_value_Icc' (by linarith : t₀ ≤ t₀ + η)
      (hcont_x.mono fun u hu ↦ ⟨(hJ_sub ⟨by linarith [hu.1], hu.2⟩).1.le,
        (hJ_sub ⟨by linarith [hu.1], hu.2⟩).2.le⟩) ⟨le_max_right _ _, hm_lt.le⟩
    have hx12 : γ s₁ 0 = γ s₂ 0 := mul_left_cancel₀ hσ_ne (hs₁_eq.trans hs₂_eq.symm)
    have hy12 : γ s₁ 1 = γ s₂ 1 := by
      have hs₁_J : s₁ ∈ Icc (t₀ - η) (t₀ + η) := ⟨hs₁.1, hs₁.2.trans (by linarith)⟩
      have hs₂_J : s₂ ∈ Icc (t₀ - η) (t₀ + η) := ⟨(by linarith : t₀ - η ≤ t₀).trans hs₂.1, hs₂.2⟩
      rw [(hγ_mem s₁ ⟨(hJ_sub hs₁_J).1.le, (hJ_sub hs₁_J).2.le⟩).2.2,
        (hγ_mem s₂ ⟨(hJ_sub hs₂_J).1.le, (hJ_sub hs₂_J).2.le⟩).2.2, hx12]
    have hs₁_lt : s₁ < t₀ := hs₁.2.lt_of_ne fun h ↦ by rw [h] at hs₁_eq; linarith
    have hs₂_gt : t₀ < s₂ := hs₂.1.lt_of_ne fun h ↦ by rw [← h] at hs₂_eq; linarith
    have hs12 : s₁ = s₂ := hinj_y ⟨hs₁.1, hs₁.2.trans (by linarith)⟩
      ⟨(by linarith : t₀ - η ≤ t₀).trans hs₂.1, hs₂.2⟩ hy12
    linarith
  obtain ⟨t_a, ht_a, hγa⟩ : (!₂[a_p, f a_p] : EuclideanSpace ℝ (Fin 2)) ∈ γ '' Icc 0 1 := by
    rw [← hΓ_eq, hΓ_def]; simp [hab.le]
  obtain ⟨t_b, ht_b, hγb⟩ : (!₂[b_p, f b_p] : EuclideanSpace ℝ (Fin 2)) ∈ γ '' Icc 0 1 := by
    rw [← hΓ_eq, hΓ_def]; simp [hab.le]
  have hta_end : t_a = 0 ∨ t_a = 1 := by
    by_contra hnot; push Not at hnot
    exact hno_extr (-1) t_a (by norm_num)
      ⟨ht_a.1.lt_of_ne (Ne.symm hnot.1), ht_a.2.lt_of_ne hnot.2⟩ fun t ht ↦ by
        have h0 : γ t_a 0 = a_p := by rw [hγa]; simp
        linarith [(hγ_mem t ht).1]
  have htb_end : t_b = 0 ∨ t_b = 1 := by
    by_contra hnot; push Not at hnot
    exact hno_extr 1 t_b (by norm_num)
      ⟨ht_b.1.lt_of_ne (Ne.symm hnot.1), ht_b.2.lt_of_ne hnot.2⟩ fun t ht ↦ by
        have h0 : γ t_b 0 = b_p := by rw [hγb]; simp
        linarith [(hγ_mem t ht).2.1]
  have htab_ne : t_a ≠ t_b := fun heq ↦ by
    have h1 : γ t_a 0 = a_p := by rw [hγa]; simp
    have h2 : γ t_b 0 = b_p := by rw [hγb]; simp
    rw [heq, h2] at h1; linarith
  rcases hta_end with rfl | rfl <;> rcases htb_end with rfl | rfl <;>
    first | exact absurd rfl htab_ne | exact Or.inl ⟨hγa, hγb⟩ | exact Or.inr ⟨hγb, hγa⟩

/-- Under `(A2)`, the bounded-curvature component graph
`curvObstacleGraph ν (twoBallsObstacle d_sep r) D0` is connected (`0_main.tex:1210-1216`). -/
theorem curvObstacleGraph_connected_of_condA2 {ν d_sep r : ℝ} (hr : 0 < r)
    {D0 : Set (EuclideanSpace ℝ (Fin 2))} (hA2 : CondA2 ν d_sep r D0) :
    (curvObstacleGraph ν (twoBallsObstacle d_sep r) D0).Connected := by
  set OMinus := twoBallsObstacle d_sep r
  let cL : EuclideanSpace ℝ (Fin 2) := !₂[-d_sep, 0]
  let cR : EuclideanSpace ℝ (Fin 2) := !₂[d_sep, 0]
  have hcL_sub : Metric.ball cL r ⊆ OMinus := fun _ h ↦ by
    dsimp only [OMinus]; rw [twoBallsObstacle_def]; exact Or.inl h
  have hcR_sub : Metric.ball cR r ⊆ OMinus := fun _ h ↦ by
    dsimp only [OMinus]; rw [twoBallsObstacle_def]; exact Or.inr h
  have hcL : cL ∈ OMinus := hcL_sub (Metric.mem_ball_self hr)
  have hcR : cR ∈ OMinus := hcR_sub (Metric.mem_ball_self hr)
  let O_L : ObstacleComponent OMinus := ⟨connectedComponentIn OMinus cL, cL, hcL, rfl⟩
  let O_R : ObstacleComponent OMinus := ⟨connectedComponentIn OMinus cR, cR, hcR, rfl⟩
  have hball_comp : ∀ (c : EuclideanSpace ℝ (Fin 2)), Metric.ball c r ⊆ OMinus →
      ∀ w ∈ Metric.ball c r, connectedComponentIn OMinus w = connectedComponentIn OMinus c :=
    fun c hc_sub w hw ↦ (connectedComponentIn_eq
      ((convex_ball c r).isPreconnected.subset_connectedComponentIn (Metric.mem_ball_self hr)
        hc_sub hw)).symm
  have hvertex : ∀ P : ObstacleComponent OMinus, P = O_L ∨ P = O_R := fun P ↦ by
    obtain ⟨w, hw, hw_eq⟩ := P.2
    dsimp only [OMinus] at hw; rw [twoBallsObstacle_def] at hw
    rcases hw with hwL | hwR
    · exact Or.inl (Subtype.ext (hw_eq.trans (hball_comp cL hcL_sub w hwL)))
    · exact Or.inr (Subtype.ext (hw_eq.trans (hball_comp cR hcR_sub w hwR)))
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨O_L, fun P ↦ ?_⟩
  rcases hvertex P with rfl | rfl
  · exact SimpleGraph.Reachable.refl _
  · by_cases heq : O_L = O_R
    · rw [heq]
    · obtain ⟨a_p, b_p, f, hab, hΓ_L, ha_ball, hb_ball, hΓ_D0⟩ := (condA2_iff ν d_sep r D0).mp hA2
      obtain ⟨γ, hγ, hΓ_eq⟩ := (mem_curveClassL_iff ν _).mp hΓ_L
      have ha_mem : !₂[a_p, f a_p] ∈ O_L.1 := by
        dsimp only [O_L]; rw [← hball_comp cL hcL_sub _ ha_ball]
        exact mem_connectedComponentIn (hcL_sub ha_ball)
      have hb_mem : !₂[b_p, f b_p] ∈ O_R.1 := by
        dsimp only [O_R]; rw [← hball_comp cR hcR_sub _ hb_ball]
        exact mem_connectedComponentIn (hcR_sub hb_ball)
      rcases graph_curve_endpoints_aux hab rfl hγ hΓ_eq with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact SimpleGraph.Adj.reachable
          ⟨heq, !₂[a_p, f a_p], ha_mem, !₂[b_p, f b_p], hb_mem, γ, hγ, h0, h1, hΓ_eq ▸ hΓ_D0⟩
      · exact SimpleGraph.Adj.reachable
          ⟨heq, !₂[a_p, f a_p], ha_mem, !₂[b_p, f b_p], hb_mem, fun t ↦ γ (1 - t),
            hasBoundedCurvatureCurve_reverse hγ, by simpa using h1, by simpa using h0,
            fun z ⟨t, ht, hzt⟩ ↦ hΓ_D0 (hΓ_eq ▸ ⟨1 - t,
              ⟨by linarith [ht.2], by linarith [ht.1]⟩, hzt⟩)⟩

end Papers.arxiv_2403_00358
