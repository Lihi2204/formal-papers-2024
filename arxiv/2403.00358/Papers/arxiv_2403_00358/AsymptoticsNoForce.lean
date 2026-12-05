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

public import Papers.arxiv_2403_00358.SetAndGraphProps

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.Topology
import Papers.arxiv_2403_00358.GameInitialAndConvergence
import Papers.arxiv_2403_00358.JordanArcTrap
import Papers.arxiv_2403_00358.PolygonalAndCurveClass

/-!
# Asymptotic Behavior of Obstacle Mean Curvature Flow Without Driving Force

Asymptotic upper and lower set-limit theorems (`\nu = 0`, one-sided lower obstacle
`O_+ = C_+ = \mathbb{R}^d`), component connectivity graph `G = (V, E)`, convex-hull convergence in
dimension two, finite-time sticking under the uniform interior osculating-ball condition, and a
one-dimensional counterexample showing `2 \le d` is sharp, for Kuniyasu Misu, *"A game-theoretic
approach to the asymptotic behavior of solutions to an obstacle problem for the mean curvature
flow equation"* (`arXiv:2403.00358`), under standard Lean axioms.

## Main declarations

* `lem_elgeom`: asymptotic upper bound `\limsup_{t \to \infty} E_t \subseteq \mathrm{Co}(C_-)` for
  `2 \le d`.
* `lem_elgeom_d1_counterexample`: genuine `d = 1` counterexample where both open and closed
  evolutions remain frozen at their initial sets for all `t \ge 0`, refuting `\label{lem:elgeom}`
  and `\label{thm:stick}` when `d = 1`.
* `ObstacleComponent`, `obstacleGraph`, `obstacleGraph_adj_iff`: connected-component vertex type
  and segment-visibility simple graph `G = (V, E)` (`0_main.tex:532–535`).
* `thm_conv_general`: planar asymptotic convex-hull sandwich for `D_t` and `E_t` when
  `obstacleGraph OMinus D0` is connected.
* `thm_conv`, `cor_conv_connected`: planar convex-hull convergence corollaries under
  `\mathrm{Co}(O_-) \subseteq D_0` and connectedness of `O_-`
  (`0_main.tex:634–637`).
* `thm_stick`: multi-dimensional (`2 \le d`) finite-time sticking `D_t = O_-` and
  `E_t = \overline{O_-}` under `SatisfiesInballCondition OMinus`.

## Source correspondence

* `0_main.tex`:
  - `457–472`: `\label{lem:elgeom}` (`lem_elgeom`).
  - `532–535`: `G = (V, E)` (`ObstacleComponent`, `obstacleGraph`).
  - `537–606`: `\label{thm:conv_general}` (`thm_conv_general`).
  - `612–637`: `\label{thm:conv}` (`thm_conv`) and connected-obstacle corollary
    (`cor_conv_connected`).
  - `763–786`: `\eqref{cond:inball}` and `\label{thm:stick}` (`thm_stick`).

## Formalization Notes

* `\label{lem:elgeom}` (`0_main.tex:457–472`) and `\label{thm:stick}` (`0_main.tex:769–786`)
  require dimension `2 \le d` (used via `\tau = 2 R (R + r) / (d - 1)` at `0_main.tex:464`): in
  dimension `d = 1`, the `(d - 1)`-dimensional tangential move space vanishes and concentric
  evolutions remain stationary (`lem_elgeom_d1_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00358

open Bornology Filter Metric Set Topology
open scoped RealInnerProductSpace

/-! ### Part 1: Asymptotic Convex-Hull Upper Bound and One-Dimensional Counterexample -/

private lemma setOf_nonneg_signedDistPlateau_of_isClosed {X : Type*} [PseudoMetricSpace X]
    {a : ℝ} (ha : a < 0) {S : Set X} (hS : IsClosed S) :
    {x | 0 ≤ signedDistPlateau a S x} = S := by
  by_cases h0 : S = ∅
  · subst h0; ext x; simp [ha.not_ge]
  · by_cases hu : S = Set.univ
    · subst hu
      ext x
      have : Nonempty X := ⟨x⟩
      simp [signedDistPlateau_univ, le_trans zero_le_one (le_max_left 1 (-a))]
    · have hS_ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr h0
      ext x
      change 0 ≤ signedDistPlateau a S x ↔ x ∈ S
      by_cases hx : x ∈ S
      · rw [signedDistPlateau_of_mem ha hu hx]
        exact iff_of_true Metric.infDist_nonneg hx
      · rw [signedDistPlateau_of_notMem a hS_ne hx]
        have hpos : 0 < Metric.infDist x S := (hS.notMem_iff_infDist_pos hS_ne).mp hx
        exact iff_of_false (not_le.mpr (max_lt ha (neg_lt_zero.mpr hpos))) hx

private lemma plateau_exterior_setup {d : ℕ} (hd : 1 ≤ d)
    {S₀ S₁ : Set (EuclideanSpace ℝ (Fin d))}
    (hS₀_bdd : IsBounded S₀) (hS₁_sub : S₁ ⊆ S₀) :
    ∃ R₀ > 0, S₀ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀ ∧
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀ ≠ Set.univ ∧
      S₀ ≠ Set.univ ∧ S₁ ≠ Set.univ ∧
      (∀ y, R₀ + 1 ≤ ‖y‖ → signedDistPlateau (-1) S₀ y = -1) ∧
      (∀ y, signedDistPlateau (-1) S₀ y ≤ max (2 * R₀ + 2) 2) ∧
      (∃ R_e > 0, ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R_e,
        signedDistPlateau (-1) S₁ y ≤ -1) := by
  have ha : (-1 : ℝ) < 0 := by norm_num
  obtain ⟨R₁, hR₁⟩ := hS₀_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  set R₀ := max R₁ 1
  have hR₀ : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R₁ 1)
  have hS₀_ball : S₀ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀ :=
    hR₁.trans (Metric.ball_subset_ball (le_max_left R₁ 1))
  have hBall_u : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀ ≠ Set.univ := fun hu ↦ by
    let e₀ : EuclideanSpace ℝ (Fin d) := R₀ • EuclideanSpace.single ⟨0, hd⟩ 1
    have he₀ : e₀ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀ := by
      simp [e₀, Metric.mem_ball, dist_eq_norm, norm_smul, Real.norm_of_nonneg hR₀.le]
    exact he₀ (hu ▸ mem_univ e₀)
  have hS₀_u : S₀ ≠ Set.univ := fun hu ↦ hBall_u (eq_univ_of_univ_subset (hu ▸ hS₀_ball))
  have hS₁_u : S₁ ≠ Set.univ := fun hu ↦ hS₀_u (eq_univ_of_univ_subset (hu ▸ hS₁_sub))
  obtain ⟨_, R_e, hR_e, hS₁_ext⟩ :=
    initialPlateau_iff.mp (initialPlateau_signedDistPlateau ha (hS₀_bdd.subset hS₁_sub))
  refine ⟨R₀, hR₀, hS₀_ball, hBall_u, hS₀_u, hS₁_u, fun y hy ↦ ?_, fun y ↦ ?_,
    ⟨R_e, hR_e, fun y hy ↦ (hS₁_ext y hy).le⟩⟩
  · have hle := signedDistPlateau_mono ha hS₀_ball hBall_u y
    rw [signedDistPlateau_ball_zero hd ha hR₀ y, max_eq_left (by linarith)] at hle
    exact le_antisymm hle (le_signedDistPlateau ha S₀ y)
  · exact (signedDistPlateau_le_of_subset_ball hd ha hR₀ hS₀_ball y).trans
      (by linarith [le_max_left (2 * R₀ + 2) (2 : ℝ)])

private lemma exists_separating_ball_of_notMem_convexHull {d : ℕ} (hd : 1 ≤ d)
    {CMinus : Set (EuclideanSpace ℝ (Fin d))} (hCM_compact : IsCompact CMinus)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ convexHull ℝ CMinus) :
    ∃ (z : EuclideanSpace ℝ (Fin d)) (δ : ℝ),
      0 < δ ∧ δ ≤ 1 ∧ δ < ‖x - z‖ ∧ CMinus ⊆ Metric.ball z (‖x - z‖ - δ) := by
  rcases CMinus.eq_empty_or_nonempty with rfl | hCM_ne
  · refine ⟨x - (2 : ℝ) • EuclideanSpace.single ⟨0, hd⟩ 1, 1, zero_lt_one, le_rfl, ?_,
      empty_subset _⟩
    simp [norm_smul]
  · let K := convexHull ℝ CMinus
    have hK_cp : IsCompact K := hCM_compact.convexHull
    obtain ⟨p, hpK, hp_min⟩ := hK_cp.exists_isMinOn hCM_ne.convexHull
      ((continuous_id.sub continuous_const).norm.pow 2).continuousOn
    set η := ‖p - x‖
    have hη_pos : 0 < η := norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hx (heq ▸ hpK))
    have hinner_ge : ∀ y ∈ K, 0 ≤ ⟪p - x, y - p⟫ := fun y hyK ↦ by
      by_contra! hneg
      let D := ‖y - p‖ ^ 2 + 1
      have hD_pos : 0 < D := by dsimp only [D]; positivity
      let s := min (1 / 2 : ℝ) (-⟪p - x, y - p⟫ / D)
      have hs_pos : 0 < s := lt_min (by norm_num) (div_pos (neg_pos.mpr hneg) hD_pos)
      have hs_lt1 : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have hmin_q : ‖p - x‖ ^ 2 ≤ ‖(1 - s) • p + s • y - x‖ ^ 2 := hp_min
        ((convex_convexHull ℝ CMinus) hpK hyK (sub_nonneg.mpr hs_lt1.le) hs_pos.le
          (sub_add_cancel 1 s))
      have hexp : ‖(1 - s) • p + s • y - x‖ ^ 2 =
          ‖p - x‖ ^ 2 + 2 * s * ⟪p - x, y - p⟫ + s ^ 2 * ‖y - p‖ ^ 2 := by
        rw [show (1 - s) • p + s • y - x = (p - x) + s • (y - p) by module,
          norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hs_pos.le]
        ring
      have h1 : s * D ≤ -⟪p - x, y - p⟫ := (le_div_iff₀ hD_pos).mp (min_le_right _ _)
      have hs_yp : s * ‖y - p‖ ^ 2 < -⟪p - x, y - p⟫ := by
        dsimp only [D] at h1; nlinarith [hs_pos]
      nlinarith [mul_lt_mul_of_pos_left hs_yp hs_pos]
    let u : EuclideanSpace ℝ (Fin d) := η⁻¹ • (x - p)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη_pos.le), norm_sub_rev,
        inv_mul_cancel₀ hη_pos.ne']
    have hsep : ∀ y ∈ K, ⟪y - x, u⟫ ≤ -η := fun y hyK ↦ by
      have hid : ⟪y - x, p - x⟫ = ⟪p - x, y - p⟫ + η ^ 2 := by
        rw [show y - x = (y - p) + (p - x) by abel, inner_add_left,
          real_inner_comm (y - p) (p - x), real_inner_self_eq_norm_sq]
      have h1 : ⟪y - x, u⟫ = -(η⁻¹ * ⟪y - x, p - x⟫) := by
        dsimp only [u]
        rw [show x - p = -(p - x) by abel, smul_neg, inner_neg_right, real_inner_smul_right]
      have h3 : η⁻¹ * η ^ 2 ≤ η⁻¹ * (⟪p - x, y - p⟫ + η ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [hinner_ge y hyK]) (inv_nonneg.mpr hη_pos.le)
      have h4 : η⁻¹ * η ^ 2 = η := by field_simp [hη_pos.ne']
      rw [h1, hid]; linarith
    obtain ⟨M₀, hM₀⟩ := hK_cp.exists_bound_of_continuousOn
      (continuous_id.sub (continuous_const : Continuous fun _ ↦ x)).norm.continuousOn
    let M := max M₀ 0
    let L : ℝ := (M ^ 2 + 2) / (2 * η) + η + 2
    have hL_gt2 : 2 < L := by
      have : 0 ≤ (M ^ 2 + 2) / (2 * η) := div_nonneg (by positivity) (by linarith)
      dsimp only [L]; linarith
    let z : EuclideanSpace ℝ (Fin d) := x - L • u
    have hxz : ‖x - z‖ = L := by
      rw [show x - z = L • u by dsimp only [z]; abel, norm_smul,
        Real.norm_of_nonneg (by linarith), hu_norm, mul_one]
    have hK_ball : ∀ y ∈ K, ‖y - z‖ ^ 2 < L ^ 2 - 1 := fun y hyK ↦ by
      have hyM : ‖y - x‖ ≤ M :=
        (by simpa [Real.norm_eq_abs] using hM₀ y hyK : ‖y - x‖ ≤ M₀).trans (le_max_left _ _)
      have hyM_sq : ‖y - x‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyM 2
      have hyz_sq : ‖y - z‖ ^ 2 = ‖y - x‖ ^ 2 + 2 * L * ⟪y - x, u⟫ + L ^ 2 := by
        rw [show y - z = (y - x) + L • u by dsimp only [z]; abel, norm_add_sq_real,
          real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by linarith), hu_norm, mul_one]
        ring
      have h2Lη : M ^ 2 + 2 < 2 * L * η := by
        have hcalc : 2 * (((M ^ 2 + 2) / (2 * η) + η + 2)) * η =
            M ^ 2 + 2 + 2 * η ^ 2 + 4 * η := by field_simp [hη_pos.ne']; ring
        dsimp only [L]; linarith [sq_nonneg η]
      have hcross : 2 * L * ⟪y - x, u⟫ ≤ -(2 * L * η) := by
        have := mul_le_mul_of_nonneg_left (hsep y hyK) (by linarith : 0 ≤ 2 * L); linarith
      linarith
    let r_in := Real.sqrt (L ^ 2 - 1)
    have hr_in_lt : r_in < L := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ L)]
      exact Real.sqrt_lt_sqrt (by nlinarith) (by linarith)
    refine ⟨z, min 1 ((L - r_in) / 2), lt_min zero_lt_one (half_pos (sub_pos.mpr hr_in_lt)),
      min_le_left _ _, by rw [hxz]; linarith [min_le_left 1 ((L - r_in) / 2)], fun y hyCM ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, hxz]
    have hy_lt : ‖y - z‖ < r_in := by
      rw [← Real.sqrt_sq (norm_nonneg (y - z))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (hK_ball y (subset_convexHull ℝ CMinus hyCM))
    linarith [min_le_right 1 ((L - r_in) / 2)]

private lemma carol_ball_exclusion_closed {d : ℕ} (hd : 2 ≤ d)
    {E0 CMinus : Set (EuclideanSpace ℝ (Fin d))}
    {ψMinus u0 : EuclideanSpace ℝ (Fin d) → ℝ} {R₀ R_z : ℝ}
    (hR₀ : 0 < R₀) (hRz : 0 ≤ R_z)
    (hψm_lip : ∃ C, LipschitzWith C ψMinus) (hu0 : Continuous u0)
    (hu0_plat : InitialPlateau (-1) u0)
    (hu0_ball : ∀ y, R₀ + 1 ≤ ‖y‖ → u0 y = -1)
    (hcompat_m : ∀ y, ψMinus y ≤ u0 y)
    (hu0_ub : ∀ y, u0 y ≤ max (2 * R₀ + 2) 2)
    (hobs_ext : ∃ R_ext > 0, ∀ y, y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R_ext →
      ψMinus y ≤ -1)
    (hE0_eq : E0 = {y | 0 ≤ u0 y}) (hCM_eq : CMinus = {y | 0 ≤ ψMinus y})
    {E : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hE : IsClosedEvolution 0 E0 CMinus Set.univ E)
    {x z : EuclideanSpace ℝ (Fin d)} (hz_norm : ‖z‖ ≤ R_z)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    (hψm_out : ∀ y, ‖x - z‖ ≤ ‖y - z‖ → ψMinus y ≤ -δ)
    {t : ℝ} (ht : ((R₀ + 2 + R_z) ^ 2 + 1) / 2 ≤ t) :
    x ∉ E t := by
  have hd1 : 1 ≤ d := by omega
  have ha : (-1 : ℝ) < 0 := by norm_num
  let ψPlus : EuclideanSpace ℝ (Fin d) → ℝ := canonicalUpperObs (-1) R₀ Set.univ
  have hψPlus_eq : ∀ y : EuclideanSpace ℝ (Fin d), ψPlus y = max (2 * R₀ + 2) 2 := fun y ↦ by
    dsimp only [ψPlus]
    rw [canonicalUpperObs_def, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]; norm_num
  obtain ⟨R_ext, hR_ext, hψm_ext⟩ := hobs_ext
  refine notMem_closedEvolution_of_eventually_gameValue_le hd1 0 hψm_lip
    ⟨2, lipschitzWith_canonicalUpperObs (-1) R₀ Set.univ⟩ hu0 hu0_plat
    (fun y ↦ ⟨hcompat_m y, (hu0_ub y).trans_eq (hψPlus_eq y).symm⟩)
    ⟨R_ext, hR_ext, fun y hy ↦ ⟨hψm_ext y hy, le_canonicalUpperObs ha R₀ Set.univ y⟩⟩
    hE0_eq hCM_eq
    (by rw [show {y | 0 ≤ ψPlus y} = {y | 0 ≤ canonicalUpperObs (-1) R₀ Set.univ y} from rfl,
      setOf_nonneg_canonicalUpperObs ha isOpen_univ, closure_univ])
    hE (lt_of_lt_of_le (by positivity) ht).le (neg_lt_zero.mpr hδ_pos) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε_pos, _⟩
  rw [gameValue_def]
  set N := numRounds t ε
  set r := ‖x - z‖
  let S : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦
    {y | r ^ 2 ≤ ‖y - z‖ ^ 2 ∧ r ^ 2 + 2 * (N : ℝ) * ε ^ 2 ≤ ‖y - z‖ ^ 2 + 2 * (k : ℝ) * ε ^ 2}
  refine gameValueRounds_le_of_carol_invariant le_rfl hd1 S (fun y hy0 ↦ ?_)
    (fun k y hy_succ ↦ ?_) N x ⟨le_rfl, le_rfl⟩
  · have hN_t : t ≤ (N : ℝ) * ε ^ 2 := le_numRounds_mul_sq hε_pos
    have hy_sq : (R₀ + 2 + R_z) ^ 2 < ‖y - z‖ ^ 2 := by
      have h2 := hy0.2; simp only [Nat.cast_zero, mul_zero] at h2; nlinarith [sq_nonneg r]
    have hy_dist : R₀ + 2 + R_z < ‖y - z‖ := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ R₀ + 2 + R_z), ← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_lt_sqrt (by positivity) hy_sq
    have hy_tri : ‖y - z‖ ≤ ‖y‖ + ‖z‖ := norm_sub_le y z
    rw [hu0_ball y (by linarith)]; linarith
  · have hy_r : ‖x - z‖ ≤ ‖y - z‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (x - z)), ← Real.sqrt_sq (norm_nonneg (y - z))]
      exact Real.sqrt_le_sqrt hy_succ.1
    refine ⟨hψm_out y hy_r, Or.inr fun v w hv hw ↦ ?_⟩
    obtain ⟨b, hb⟩ := exists_isCarolConcentric y z 0 ε v w
    have hstep := norm_sq_carolConcentric_step hε_pos.le hv hw hb
    simp only [abs_zero, zero_mul, sub_zero] at hstep
    have hd_sub : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_sub_one_of_lt hd
    have hstep2 : ‖y - z‖ ^ 2 + 2 * ε ^ 2 ≤ ‖y + playerStep ε 0 v w b - z‖ ^ 2 := by
      nlinarith [sq_nonneg ε]
    have hsucc_bound := hy_succ.2; rw [Nat.cast_succ] at hsucc_bound
    exact ⟨b, by linarith [hy_succ.1, sq_nonneg ε], by linarith⟩

/-- For dimension `2 ≤ d`, any bounded closed initial set `E0` and closed lower obstacle
`CMinus ⊆ E0` have asymptotic upper limit `limsupSets E ⊆ convexHull ℝ CMinus` under the
zero-force closed obstacle mean curvature flow evolution. -/
theorem lem_elgeom {d : ℕ} (hd : 2 ≤ d)
    {E0 CMinus : Set (EuclideanSpace ℝ (Fin d))}
    (hE0_closed : IsClosed E0) (hE0_bdd : IsBounded E0)
    (hCM_closed : IsClosed CMinus) (hCM_sub : CMinus ⊆ E0)
    {E : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hE : IsClosedEvolution 0 E0 CMinus Set.univ E) :
    limsupSets E ⊆ convexHull ℝ CMinus := by
  have hd1 : 1 ≤ d := by omega
  have ha : (-1 : ℝ) < 0 := by norm_num
  obtain ⟨R₀, hR₀_pos, _, _, hE0_u, hCM_u, hu0_ball, hu0_ub, hobs_ext⟩ :=
    plateau_exterior_setup hd1 hE0_bdd hCM_sub
  have hCM_compact : IsCompact CMinus :=
    Metric.isCompact_of_isClosed_isBounded hCM_closed (hE0_bdd.subset hCM_sub)
  intro x hx_limsup; by_contra hx_not
  obtain ⟨z, δ, hδ_pos, hδ_le1, _, hCM_ball⟩ :=
    exists_separating_ball_of_notMem_convexHull hd1 hCM_compact hx_not
  have hψm_out : ∀ y, ‖x - z‖ ≤ ‖y - z‖ → signedDistPlateau (-1) CMinus y ≤ -δ := fun y hy_r ↦ by
    refine signedDistPlateau_le_neg_of_notMem_thickening hδ_pos (by linarith) hCM_u ?_
    rw [Metric.mem_thickening_iff]; rintro ⟨q, hqCM, hyq⟩
    have hqz : dist q z < ‖x - z‖ - δ := Metric.mem_ball.mp (hCM_ball hqCM)
    have htri : ‖y - z‖ ≤ dist y q + dist q z := (dist_eq_norm y z) ▸ dist_triangle y q z
    linarith
  let τ := ((R₀ + 2 + ‖z‖) ^ 2 + 1) / 2
  rw [limsupSets_def, mem_iInter₂] at hx_limsup
  obtain ⟨t, ht_gt, hxt⟩ := mem_iUnion₂.mp (hx_limsup τ (by dsimp only [τ]; positivity))
  exact carol_ball_exclusion_closed hd hR₀_pos (norm_nonneg z)
    ⟨2, lipschitzWith_signedDistPlateau (-1) CMinus⟩ (continuous_signedDistPlateau (-1) E0)
    (initialPlateau_signedDistPlateau ha hE0_bdd) hu0_ball
    (signedDistPlateau_mono ha hCM_sub hE0_u) hu0_ub hobs_ext
    (setOf_nonneg_signedDistPlateau_of_isClosed ha hE0_closed).symm
    (setOf_nonneg_signedDistPlateau_of_isClosed ha hCM_closed).symm
    hE le_rfl hδ_pos hδ_le1 hψm_out ht_gt.le hxt

private lemma gameValue_fin1_eq_u0 {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hcompat : ∀ y, ψMinus y ≤ u0 y ∧ u0 y ≤ ψPlus y) (ε : ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    gameValueRounds 0 ψMinus ψPlus u0 0 ε n x = u0 x := by
  have hstep0 : ∀ (v : Fin 0 → EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin 1))
      (b : Fin 0 → Bool), playerStep ε 0 v w b = 0 := fun v w b ↦ by
    rw [playerStep_def, Finset.sum_eq_zero fun j _ ↦ False.elim (Nat.not_lt_zero j.1 j.isLt),
      smul_zero, zero_mul, zero_smul, add_zero]
  induction n with
  | zero => rw [gameValueRounds_zero]
  | succ n ih =>
    rw [gameValueRounds_succ, bellmanStep_def, ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim)]
    have hconst : ∀ p : PaulDriftMove 1, (⨅ b : Fin 0 → Bool,
        gameValueRounds 0 ψMinus ψPlus u0 0 ε n (x + playerStep ε 0 p.1.1 p.1.2 b)) =
        u0 x := fun p ↦ by
      have hfn : (fun b : Fin 0 → Bool ↦
          gameValueRounds 0 ψMinus ψPlus u0 0 ε n (x + playerStep ε 0 p.1.1 p.1.2 b)) =
          fun _ ↦ u0 x := by ext b; rw [hstep0, add_zero, ih]
      rw [hfn, ciInf_const]
    have : Nonempty (PaulDriftMove 1) :=
      ⟨⟨(Fin.elim0, EuclideanSpace.single 0 1), ⟨fun i ↦ Fin.elim0 i, fun i _ ↦ Fin.elim0 i⟩,
        by simp⟩⟩
    simp only [Pi.zero_apply, mul_zero, add_zero, hconst, ciSup_const]
    rw [min_eq_right (hcompat x).2, max_eq_right (hcompat x).1]

/-- One-dimensional counterexample showing `2 ≤ d` is necessary for both `lem_elgeom` and
`thm_stick`: on `EuclideanSpace ℝ (Fin 1)` with `OMinus = ball 0 1` and `D0 = ball 0 2`, all
standing hypotheses (including `SatisfiesInballCondition OMinus`) hold, yet `D t = D0` and
`E t = closure D0` for every `t ≥ 0`. -/
theorem lem_elgeom_d1_counterexample :
    let OMinus : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let D0 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 2
    let CMinus : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let E0 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2
    IsOpen D0 ∧ IsBounded D0 ∧ IsOpen OMinus ∧ OMinus.Nonempty ∧ OMinus ⊆ D0 ∧
      SatisfiesInballCondition OMinus ∧
      ∃ (D E : ℝ → Set (EuclideanSpace ℝ (Fin 1))),
        IsOpenEvolution 0 D0 OMinus Set.univ D ∧
        IsClosedEvolution 0 E0 CMinus Set.univ E ∧
        (∀ t ≥ 0, D t = D0 ∧ E t = E0) ∧
        ¬ (limsupSets E ⊆ convexHull ℝ CMinus) ∧
        ¬ (∃ τ > 0, ∀ t ≥ τ, D t = OMinus) := by
  let OMinus : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
  let D0 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 2
  let CMinus : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let E0 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2
  have hD0_open : IsOpen D0 := Metric.isOpen_ball
  have hD0_bdd : IsBounded D0 := Metric.isBounded_ball
  have hOM_open : IsOpen OMinus := Metric.isOpen_ball
  have hOM_ne : OMinus.Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hOM_sub : OMinus ⊆ D0 := Metric.ball_subset_ball (by norm_num)
  have hInball : SatisfiesInballCondition OMinus := by
    rw [satisfiesInballCondition_iff]
    refine ⟨4, by norm_num, fun w hw ↦ ?_⟩
    have hw_cl : w ∈ CMinus := isClosed_closedBall.closure_subset_iff.mpr
      Metric.ball_subset_closedBall hw.1
    have hw_not : w ∉ OMinus := fun hmem ↦ hw.2 (interior_maximal Subset.rfl hOM_open hmem)
    have hw_norm : ‖w‖ = 1 := by
      have hle : ‖w‖ ≤ 1 := by simpa [CMinus, Metric.mem_closedBall, dist_zero_right] using hw_cl
      have hge : 1 ≤ ‖w‖ := by
        simpa [OMinus, Metric.mem_ball, dist_zero_right, not_lt] using hw_not
      linarith
    let z : EuclideanSpace ℝ (Fin 1) := (-2 : ℝ) • w
    have hzw : ‖z - w‖ = 3 := by
      rw [show z - w = (-3 : ℝ) • w by dsimp only [z]; module, norm_smul,
        Real.norm_eq_abs, abs_of_neg (by norm_num), hw_norm]
      norm_num
    refine ⟨z, by rw [Metric.mem_ball, dist_eq_norm, hzw]; norm_num, fun y hy ↦ ?_⟩
    have hy1 : ‖y‖ < 1 := by simpa [OMinus, Metric.mem_ball, dist_zero_right] using hy
    rw [Metric.mem_ball, dist_eq_norm, hzw]
    calc ‖y - z‖ ≤ ‖y‖ + ‖z‖ := norm_sub_le y z
      _ < 1 + ‖(-2 : ℝ) • w‖ := by linarith
      _ = 3 := by rw [norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num), hw_norm]; norm_num
  have ha : (-1 : ℝ) < 0 := by norm_num
  let ψMinus := signedDistPlateau (-1) OMinus
  let ψPlus := canonicalUpperObs (-1) 2 (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
  let u0 := signedDistPlateau (-1) D0
  have hD0_u : D0 ≠ Set.univ := fun hu ↦ by
    let e₀ : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • EuclideanSpace.single 0 1
    have hmem : e₀ ∈ D0 := hu ▸ mem_univ e₀
    have hlt : ‖e₀‖ < 2 := by simpa [D0, Metric.mem_ball, dist_zero_right] using hmem
    simp [e₀, norm_smul] at hlt
  have hcompat : ∀ x, ψMinus x ≤ u0 x ∧ u0 x ≤ ψPlus x := fun x ↦
    ⟨signedDistPlateau_mono ha hOM_sub hD0_u x,
      signedDistPlateau_le_canonicalUpperObs (by norm_num) ha zero_lt_two
        Subset.rfl (subset_univ _) x⟩
  obtain ⟨_, R_om, hR_om, hom_ext⟩ :=
    initialPlateau_iff.mp (initialPlateau_signedDistPlateau ha (hD0_bdd.subset hOM_sub))
  have hobs_ext : ∃ R₀ > 0, ∀ y, y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R₀ →
      ψMinus y ≤ -1 ∧ -1 ≤ ψPlus y :=
    ⟨R_om, hR_om, fun y hy ↦ ⟨(hom_ext y hy).le, le_canonicalUpperObs ha 2 Set.univ y⟩⟩
  let u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := barU 0 ψMinus ψPlus u0 0
  have hu_eq : ∀ x, ∀ t ≥ 0, u x t = u0 x := fun x t _ ↦ by
    have hlim := gameValue_tendsto_pt (by norm_num) 0
      ⟨2, lipschitzWith_signedDistPlateau (-1) OMinus⟩
      ⟨2, lipschitzWith_canonicalUpperObs (-1) 2 Set.univ⟩
      (continuous_signedDistPlateau (-1) D0)
      (initialPlateau_signedDistPlateau ha hD0_bdd) hcompat hobs_ext x t
    have heq : (fun ε ↦ gameValue 0 ψMinus ψPlus u0 0 x t ε) = fun _ ↦ u0 x := by
      ext ε; rw [gameValue_def, gameValue_fin1_eq_u0 hcompat]
    rw [heq] at hlim; exact (tendsto_const_nhds_iff.mp hlim).symm
  let D : ℝ → Set (EuclideanSpace ℝ (Fin 1)) := fun t ↦ {x | 0 < u x t}
  let E : ℝ → Set (EuclideanSpace ℝ (Fin 1)) := fun t ↦ {x | 0 ≤ u x t}
  have hD_bar := isOpenEvolution_barU_pos (by norm_num) 0
    ⟨2, lipschitzWith_signedDistPlateau (-1) OMinus⟩
    ⟨2, lipschitzWith_canonicalUpperObs (-1) 2 Set.univ⟩
    (continuous_signedDistPlateau (-1) D0) (initialPlateau_signedDistPlateau ha hD0_bdd)
    hcompat hobs_ext
  have hE_bar := isClosedEvolution_barU_nonneg (by norm_num) 0
    ⟨2, lipschitzWith_signedDistPlateau (-1) OMinus⟩
    ⟨2, lipschitzWith_canonicalUpperObs (-1) 2 Set.univ⟩
    (continuous_signedDistPlateau (-1) D0) (initialPlateau_signedDistPlateau ha hD0_bdd)
    hcompat hobs_ext
  have hcl_D0 : closure D0 = E0 := closure_ball (0 : EuclideanSpace ℝ (Fin 1)) (by norm_num)
  have hcl_OM : closure OMinus = CMinus := closure_ball (0 : EuclideanSpace ℝ (Fin 1)) one_ne_zero
  rw [setOf_pos_signedDistPlateau ha hD0_open, setOf_pos_signedDistPlateau ha hOM_open,
    setOf_pos_canonicalUpperObs ha isOpen_univ] at hD_bar
  rw [setOf_nonneg_signedDistPlateau ha hD0_open, setOf_nonneg_signedDistPlateau ha hOM_open,
    setOf_nonneg_canonicalUpperObs ha isOpen_univ, hcl_D0, hcl_OM, closure_univ] at hE_bar
  have hDt_eq : ∀ t ≥ 0, D t = D0 := fun t ht ↦ by
    have heq : D t = {x | 0 < u0 x} := by ext x; simp [D, hu_eq x t ht]
    rwa [setOf_pos_signedDistPlateau ha hD0_open] at heq
  have hEt_eq : ∀ t ≥ 0, E t = E0 := fun t ht ↦ by
    have heq : E t = {x | 0 ≤ u0 x} := by ext x; simp [E, hu_eq x t ht]
    rwa [setOf_nonneg_signedDistPlateau ha hD0_open, hcl_D0] at heq
  let p : EuclideanSpace ℝ (Fin 1) := (3 / 2 : ℝ) • EuclideanSpace.single 0 1
  have hp_norm : ‖p‖ = 3 / 2 := by simp [p, norm_smul]
  refine ⟨hD0_open, hD0_bdd, hOM_open, hOM_ne, hOM_sub, hInball, D, E, hD_bar, hE_bar,
    fun t ht ↦ ⟨hDt_eq t ht, hEt_eq t ht⟩, fun hsub ↦ ?_, fun ⟨τ, hτ, hstick⟩ ↦ ?_⟩
  · have hp_E0 : p ∈ E0 := by simp [E0, Metric.mem_closedBall, dist_zero_right, hp_norm]; norm_num
    have hp_lim : p ∈ limsupSets E := by
      rw [limsupSets_def, mem_iInter₂]
      exact fun τ _ ↦ mem_iUnion₂.mpr ⟨τ + 1, lt_add_one τ,
        (hEt_eq (τ + 1) (by linarith)).symm ▸ hp_E0⟩
    have hp_hull := hsub hp_lim
    rw [(convex_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).convexHull_eq] at hp_hull
    have hp_le : ‖p‖ ≤ 1 := by
      simpa [CMinus, Metric.mem_closedBall, dist_zero_right] using hp_hull
    linarith
  · have hp_D : p ∈ D τ := by
      rw [hDt_eq τ hτ.le]; simp [D0, Metric.mem_ball, dist_zero_right, hp_norm]; norm_num
    rw [hstick τ le_rfl] at hp_D
    have hp_lt : ‖p‖ < 1 := by simpa [OMinus, Metric.mem_ball, dist_zero_right] using hp_D
    linarith

/-! ### Part 2: Component Connectivity Graph and Planar Convex-Hull Convergence -/

/-- The type of connected components of `OMinus` in `ℝ^d` (`V` in `0_main.tex:533`). -/
abbrev ObstacleComponent {d : ℕ} (OMinus : Set (EuclideanSpace ℝ (Fin d))) : Type :=
  {C : Set (EuclideanSpace ℝ (Fin d)) // ∃ x ∈ OMinus, C = connectedComponentIn OMinus x}

/-- Component connectivity graph `G = (V, E)` (`0_main.tex:532-535`): distinct connected
components `O, P` of `OMinus` are adjacent iff some closed segment between `O` and `P` lies inside
`D0`. -/
def obstacleGraph {d : ℕ} (OMinus D0 : Set (EuclideanSpace ℝ (Fin d))) :
    SimpleGraph (ObstacleComponent OMinus) where
  Adj O P := O ≠ P ∧ ∃ x ∈ O.1, ∃ y ∈ P.1, segment ℝ x y ⊆ D0
  symm := { symm := fun _ _ ⟨hne, x, hx, y, hy, hseg⟩ ↦
    ⟨hne.symm, y, hy, x, hx, (segment_symm ℝ x y) ▸ hseg⟩ }
  loopless := { irrefl := fun _ ⟨hne, _⟩ ↦ hne rfl }

/-- Unfolding lemma for `obstacleGraph`. -/
theorem obstacleGraph_def {d : ℕ} (OMinus D0 : Set (EuclideanSpace ℝ (Fin d))) :
    (obstacleGraph OMinus D0).Adj = fun O P ↦
      O ≠ P ∧ ∃ x ∈ O.1, ∃ y ∈ P.1, segment ℝ x y ⊆ D0 := by
  rfl

/-- Characterization of adjacency in the component connectivity graph
`obstacleGraph OMinus D0`. -/
@[simp]
theorem obstacleGraph_adj_iff {d : ℕ} (OMinus D0 : Set (EuclideanSpace ℝ (Fin d)))
    (O P : ObstacleComponent OMinus) :
    (obstacleGraph OMinus D0).Adj O P ↔
      O ≠ P ∧ ∃ x ∈ O.1, ∃ y ∈ P.1, segment ℝ x y ⊆ D0 :=
  Iff.rfl

private def gluePolygonalChain {d : ℕ} {k₁ k₂ : ℕ}
    (h₁ : Fin (k₁ + 1) → EuclideanSpace ℝ (Fin d))
    (h₂ : Fin (k₂ + 1) → EuclideanSpace ℝ (Fin d)) :
    Fin (k₁ + k₂ + 1) → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ if hi : i.1 ≤ k₁ then h₁ ⟨i.1, Nat.lt_succ_of_le hi⟩ else h₂ ⟨i.1 - k₁, by omega⟩

private lemma gluePolygonalChain_zero {d k₁ k₂ : ℕ}
    (h₁ : Fin (k₁ + 1) → EuclideanSpace ℝ (Fin d))
    (h₂ : Fin (k₂ + 1) → EuclideanSpace ℝ (Fin d)) :
    gluePolygonalChain h₁ h₂ 0 = h₁ 0 := by
  dsimp only [gluePolygonalChain]; simp

private lemma gluePolygonalChain_last {d k₁ k₂ : ℕ}
    (h₁ : Fin (k₁ + 1) → EuclideanSpace ℝ (Fin d))
    (h₂ : Fin (k₂ + 1) → EuclideanSpace ℝ (Fin d)) (hmid : h₁ (Fin.last k₁) = h₂ 0) :
    gluePolygonalChain h₁ h₂ (Fin.last (k₁ + k₂)) = h₂ (Fin.last k₂) := by
  dsimp only [gluePolygonalChain]
  by_cases hk₂ : k₂ = 0
  · subst hk₂; simp only [add_zero, Fin.val_last, le_refl, ↓reduceDIte]; exact hmid
  · have hnot : ¬ (k₁ + k₂ ≤ k₁) := by omega
    simp only [Fin.val_last, hnot, ↓reduceDIte]; exact congrArg h₂ (Fin.ext (by simp))

private lemma gluePolygonalChain_verts {d k₁ k₂ : ℕ}
    {h₁ : Fin (k₁ + 1) → EuclideanSpace ℝ (Fin d)}
    {h₂ : Fin (k₂ + 1) → EuclideanSpace ℝ (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hs₁ : ∀ i, h₁ i ∈ S) (hs₂ : ∀ i, h₂ i ∈ S) (i : Fin (k₁ + k₂ + 1)) :
    gluePolygonalChain h₁ h₂ i ∈ S := by
  dsimp only [gluePolygonalChain]; split_ifs <;> [exact hs₁ _; exact hs₂ _]

private lemma gluePolygonalChain_segs {d k₁ k₂ : ℕ}
    {h₁ : Fin (k₁ + 1) → EuclideanSpace ℝ (Fin d)}
    {h₂ : Fin (k₂ + 1) → EuclideanSpace ℝ (Fin d)} (hmid : h₁ (Fin.last k₁) = h₂ 0)
    {A : Set (EuclideanSpace ℝ (Fin d))} (ha₁ : IsPolygonalLine A h₁) (ha₂ : IsPolygonalLine A h₂)
    (i : Fin (k₁ + k₂)) :
    segment ℝ (gluePolygonalChain h₁ h₂ i.castSucc) (gluePolygonalChain h₁ h₂ i.succ) ⊆ A := by
  dsimp only [gluePolygonalChain]
  rcases lt_trichotomy i.1 k₁ with hi_lt | hi_eq | hi_gt
  · have h1 : i.castSucc.1 ≤ k₁ := by simp only [Fin.val_castSucc]; omega
    have h2 : i.succ.1 ≤ k₁ := by simp only [Fin.val_succ]; omega
    simp only [h1, h2, ↓reduceDIte]; exact (isPolygonalLine_iff A h₁).mp ha₁ ⟨i.1, hi_lt⟩
  · have hk₂ : 0 < k₂ := by omega
    have h1 : i.castSucc.1 ≤ k₁ := by simp only [Fin.val_castSucc]; omega
    have h2 : ¬ (i.succ.1 ≤ k₁) := by simp only [Fin.val_succ]; omega
    simp only [h1, h2, ↓reduceDIte]
    have heq1 : h₁ ⟨i.castSucc.1, Nat.lt_succ_of_le h1⟩ = h₂ 0 := by
      rw [← hmid]; congr 1; exact Fin.ext (by simp [hi_eq])
    have heq2 : h₂ ⟨i.succ.1 - k₁, by omega⟩ = h₂ ⟨1, Nat.succ_lt_succ hk₂⟩ := by
      congr 1; exact Fin.ext (by simp [hi_eq])
    rw [heq1, heq2]; exact (isPolygonalLine_iff A h₂).mp ha₂ ⟨0, hk₂⟩
  · have h1 : ¬ (i.castSucc.1 ≤ k₁) := by simp only [Fin.val_castSucc]; omega
    have h2 : ¬ (i.succ.1 ≤ k₁) := by simp only [Fin.val_succ]; omega
    simp only [h1, h2, ↓reduceDIte]
    have heq1 : (⟨i.castSucc.1 - k₁, by omega⟩ : Fin (k₂ + 1)) =
        (⟨i.1 - k₁, by omega⟩ : Fin k₂).castSucc := Fin.ext (by simp)
    have heq2 : (⟨i.succ.1 - k₁, by omega⟩ : Fin (k₂ + 1)) =
        (⟨i.1 - k₁, by omega⟩ : Fin k₂).succ := Fin.ext (by simp; omega)
    rw [heq1, heq2]; exact (isPolygonalLine_iff A h₂).mp ha₂ ⟨i.1 - k₁, by omega⟩

private lemma exists_obstacle_polygonal_chain_of_walk {d : ℕ}
    {OMinus D0 : Set (EuclideanSpace ℝ (Fin d))}
    (hOM_open : IsOpen OMinus) (hOM_sub : OMinus ⊆ D0) :
    ∀ {O P : ObstacleComponent OMinus} (_w : (obstacleGraph OMinus D0).Walk O P),
      ∀ u ∈ O.1, ∀ v ∈ P.1,
        ∃ (k : ℕ) (h : Fin (k + 1) → EuclideanSpace ℝ (Fin d)),
          h 0 = u ∧ h (Fin.last k) = v ∧ (∀ i, h i ∈ OMinus) ∧ IsPolygonalLine D0 h := by
  have hverts_in : ∀ (S : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ)
      (h : Fin (k + 1) → EuclideanSpace ℝ (Fin d)),
      S ⊆ OMinus → h 0 ∈ S → IsPolygonalLine S h → ∀ i, h i ∈ OMinus :=
    fun S k h hsub h0 hp i ↦ by
      rcases i.1.eq_zero_or_pos with hi0 | hpos
      · exact hsub ((Fin.ext hi0 : i = 0) ▸ h0)
      · let j : Fin k := ⟨i.1 - 1, by omega⟩
        have hj : j.succ = i := Fin.ext (Nat.sub_add_cancel hpos)
        exact hsub ((isPolygonalLine_iff S h).mp hp j
          (hj ▸ right_mem_segment ℝ (h j.castSucc) (h j.succ)))
  intro O P w
  induction w with
  | nil =>
    intro u₀ hu₀ v hv; rename_i Q; obtain ⟨x₀, hx₀_OM, hx₀_eq⟩ := Q.2
    have hcomp_open : IsOpen Q.1 := hx₀_eq ▸ hOM_open.connectedComponentIn
    have hcomp_conn : IsConnected Q.1 :=
      hx₀_eq ▸ isConnected_connectedComponentIn_iff.mpr hx₀_OM
    have hcomp_sub : Q.1 ⊆ OMinus := hx₀_eq ▸ connectedComponentIn_subset _ _
    obtain ⟨k, h, hh0, hhlast, hpoly⟩ := (isPolygonalLineConnected_iff Q.1).mp
      ((open_connected_iff_polygonalLineConnected_of_nonempty hcomp_open ⟨u₀, hu₀⟩).mp hcomp_conn)
      u₀ hu₀ v hv
    exact ⟨k, h, hh0, hhlast, hverts_in Q.1 k h hcomp_sub (hh0 ▸ hu₀) hpoly,
      (isPolygonalLine_iff D0 h).mpr fun i ↦
        ((isPolygonalLine_iff Q.1 h).mp hpoly i).trans (hcomp_sub.trans hOM_sub)⟩
  | @cons O R P hadj _ ih =>
    intro u₀ hu₀ v hv
    obtain ⟨_, x', hx', y', hy', hseg⟩ := (obstacleGraph_adj_iff OMinus D0 O R).mp hadj
    obtain ⟨x₀, hx₀_OM, hx₀_eq⟩ := O.2
    have hcomp_open : IsOpen O.1 := hx₀_eq ▸ hOM_open.connectedComponentIn
    have hcomp_sub : O.1 ⊆ OMinus := hx₀_eq ▸ connectedComponentIn_subset _ _
    have hcomp_conn : IsConnected O.1 :=
      hx₀_eq ▸ isConnected_connectedComponentIn_iff.mpr hx₀_OM
    obtain ⟨k₁, h₁, hh₁_0, hh₁_last, hpoly₁⟩ := (isPolygonalLineConnected_iff O.1).mp
      ((open_connected_iff_polygonalLineConnected_of_nonempty hcomp_open ⟨u₀, hu₀⟩).mp hcomp_conn)
      u₀ hu₀ x' hx'
    obtain ⟨k₂, h₂, hh₂_0, hh₂_last, h₂_OM, hpoly₂⟩ := ih y' hy' v hv
    let hb : Fin 2 → EuclideanSpace ℝ (Fin d) := ![x', y']
    have hb_OM : ∀ i : Fin 2, hb i ∈ OMinus := fun i ↦ by
      fin_cases i
      · exact hcomp_sub hx'
      · obtain ⟨r₀, _, hr₀_eq⟩ := R.2; exact (hr₀_eq ▸ connectedComponentIn_subset _ _) hy'
    have hpoly_b : IsPolygonalLine D0 hb :=
      (isPolygonalLine_iff D0 hb).mpr fun i ↦ by fin_cases i; simpa [hb] using hseg
    let h₁b := gluePolygonalChain h₁ hb
    have hmid₁ : h₁ (Fin.last k₁) = hb 0 := by simp [hb, hh₁_last]
    have h₁b_last : h₁b (Fin.last (k₁ + 1)) = h₂ 0 := by
      dsimp only [h₁b]; rw [gluePolygonalChain_last h₁ hb hmid₁, hh₂_0]; rfl
    have hpoly₁_D0 : IsPolygonalLine D0 h₁ := (isPolygonalLine_iff D0 h₁).mpr fun i ↦
      ((isPolygonalLine_iff O.1 h₁).mp hpoly₁ i).trans (hcomp_sub.trans hOM_sub)
    refine ⟨k₁ + 1 + k₂, gluePolygonalChain h₁b h₂, ?_, ?_,
      gluePolygonalChain_verts
        (gluePolygonalChain_verts (hverts_in O.1 k₁ h₁ hcomp_sub (hh₁_0 ▸ hu₀) hpoly₁) hb_OM)
        h₂_OM,
      (isPolygonalLine_iff D0 (gluePolygonalChain h₁b h₂)).mpr
        (gluePolygonalChain_segs h₁b_last
          ((isPolygonalLine_iff D0 h₁b).mpr (gluePolygonalChain_segs hmid₁ hpoly₁_D0 hpoly_b))
          hpoly₂)⟩
    · dsimp only [h₁b]; rw [gluePolygonalChain_zero, gluePolygonalChain_zero, hh₁_0]
    · rw [gluePolygonalChain_last h₁b h₂ h₁b_last, hh₂_last]

private lemma segment_sub_set_exists_L_props {d : ℕ}
    {OMinus D0 : Set (EuclideanSpace ℝ (Fin d))}
    (hOM_open : IsOpen OMinus) (hD0_open : IsOpen D0) (hOM_sub : OMinus ⊆ D0)
    (hG_conn : (obstacleGraph OMinus D0).Connected) :
    let L := {z : EuclideanSpace ℝ (Fin d) |
      ∃ p ∈ OMinus, ∃ q ∈ OMinus, segment ℝ p q ⊆ D0 ∧ z ∈ segment ℝ p q}
    OMinus ⊆ L ∧ L ⊆ D0 ∧ L ⊆ convexHull ℝ OMinus ∧ IsOpen L ∧ IsConnected L := by
  intro L
  have hOM_L : OMinus ⊆ L := fun z hz ↦
    ⟨z, hz, z, hz, by simpa only [segment_same, singleton_subset_iff] using hOM_sub hz,
      left_mem_segment ℝ z z⟩
  have hL_D0 : L ⊆ D0 := fun z ⟨_, _, _, _, hseg, hz⟩ ↦ hseg hz
  have hL_conv : L ⊆ convexHull ℝ OMinus := fun z ⟨p, hp, q, hq, _, hz⟩ ↦
    (convex_convexHull ℝ OMinus).segment_subset
      (subset_convexHull ℝ OMinus hp) (subset_convexHull ℝ OMinus hq) hz
  have hL_open : IsOpen L := by
    rw [Metric.isOpen_iff]
    rintro z ⟨p, hp, q, hq, hseg, hz⟩
    obtain ⟨δ₁, hδ₁, hth⟩ :=
      exists_thickening_subset_of_isCompact_isOpen (TauCeti.isCompact_segment ℝ p q) hD0_open hseg
    obtain ⟨δ₂, hδ₂, hbp⟩ := Metric.isOpen_iff.mp hOM_open p hp
    obtain ⟨δ₃, hδ₃, hbq⟩ := Metric.isOpen_iff.mp hOM_open q hq
    refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun w hw ↦ ?_⟩
    let v := w - z
    have hv_norm : ‖v‖ < min δ₁ (min δ₂ δ₃) := by
      simpa [v, Metric.mem_ball, dist_eq_norm] using hw
    have hp' : p + v ∈ OMinus := hbp (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hv_norm.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hq' : q + v ∈ OMinus := hbq (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hv_norm.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hseg' : segment ℝ (p + v) (q + v) ⊆ D0 := fun y hy ↦ by
      rw [segment_eq_image] at hy; obtain ⟨t, ht, hy_eq'⟩ := hy
      let y₀ := (1 - t) • p + t • q
      have hy_eq : y = y₀ + v := by
        rw [← hy_eq']; dsimp only [y₀]
        calc (1 - t) • (p + v) + t • (q + v)
            = ((1 - t) • p + t • q) + ((1 - t) + t) • v := by module
          _ = ((1 - t) • p + t • q) + v := by rw [sub_add_cancel, one_smul]
      refine hth (Metric.mem_thickening_iff.mpr ⟨y₀, segment_eq_image ℝ p q ▸ ⟨t, ht, rfl⟩, ?_⟩)
      rw [hy_eq, dist_eq_norm, add_sub_cancel_left]; exact hv_norm.trans_le (min_le_left _ _)
    refine ⟨p + v, hp', q + v, hq', hseg', ?_⟩
    rw [segment_eq_image] at hz ⊢; obtain ⟨s, hs, rfl⟩ := hz
    refine ⟨s, hs, ?_⟩; dsimp only [v]
    calc (1 - s) • (p + (w - ((1 - s) • p + s • q))) + s • (q + (w - ((1 - s) • p + s • q)))
        = ((1 - s) • p + s • q) + ((1 - s) + s) • (w - ((1 - s) • p + s • q)) := by module
      _ = w := by rw [sub_add_cancel, one_smul]; abel
  have hL_conn : IsConnected L := by
    obtain ⟨O₀⟩ := hG_conn.nonempty; obtain ⟨x₀, hx₀, _⟩ := O₀.2
    have hjoined_OM : ∀ u ∈ OMinus, ∀ v ∈ OMinus, JoinedIn L u v := fun u hu v hv ↦ by
      obtain ⟨w⟩ := hG_conn ⟨connectedComponentIn OMinus u, u, hu, rfl⟩
        ⟨connectedComponentIn OMinus v, v, hv, rfl⟩
      obtain ⟨k, h, hh0, hhlast, h_OM, hpoly⟩ :=
        exists_obstacle_polygonal_chain_of_walk hOM_open hOM_sub w u
          (mem_connectedComponentIn hu) v (mem_connectedComponentIn hv)
      have hpoly_L : IsPolygonalLine L h := (isPolygonalLine_iff L h).mpr fun i y hy ↦
        ⟨h i.castSucc, h_OM i.castSucc, h i.succ, h_OM i.succ,
          (isPolygonalLine_iff D0 h).mp hpoly i, hy⟩
      rw [← hh0, ← hhlast]; exact hpoly_L.joinedIn (hh0 ▸ hOM_L hu)
    refine IsPathConnected.isConnected ⟨x₀, hOM_L hx₀, fun z hz ↦ ?_⟩
    obtain ⟨p, hp, q, hq, hseg, hz_seg⟩ := hz
    have hpz_sub : segment ℝ p z ⊆ segment ℝ p q :=
      (convex_segment p q).segment_subset (left_mem_segment ℝ p q) hz_seg
    exact (hjoined_OM x₀ hx₀ p hp).trans
      (JoinedIn.of_segment_subset fun y hy ↦ ⟨p, hp, q, hq, hseg, hpz_sub hy⟩)
  exact ⟨hOM_L, hL_D0, hL_conv, hL_open, hL_conn⟩

private lemma paul_segment_tube_invariant_step {ψMinus : EuclideanSpace ℝ (Fin 2) → ℝ}
    {OMinus : Set (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} {δ : ℝ} (hδ : 0 < δ)
    (hp_ball : Metric.ball p (3 * δ) ⊆ OMinus) (hq_ball : Metric.ball q (3 * δ) ⊆ OMinus)
    (hψm_ball : ∀ y, Metric.ball y δ ⊆ OMinus → δ / 2 ≤ ψMinus y)
    {ε : ℝ} (hε0 : 0 < ε) (hε_lt : ε < δ / Real.sqrt 2)
    {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ Metric.thickening δ (segment ℝ p q) ∪ Metric.ball p (2 * δ) ∪
      Metric.ball q (2 * δ)) :
    δ / 2 ≤ ψMinus y ∨
      ∃ (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)),
        Orthonormal ℝ v ∧ ‖w‖ = 1 ∧ ∀ b : Fin 1 → Bool,
          y + playerStep ε 0 v w b ∈
            Metric.thickening δ (segment ℝ p q) ∪ Metric.ball p (2 * δ) ∪
              Metric.ball q (2 * δ) := by
  by_cases hyp : y ∈ Metric.ball p (2 * δ)
  · refine Or.inl (hψm_ball y (fun z hz ↦ hp_ball (Metric.mem_ball.mpr ?_)))
    rw [Metric.mem_ball] at hz hyp; exact (dist_triangle z y p).trans_lt (by linarith)
  · by_cases hyq : y ∈ Metric.ball q (2 * δ)
    · refine Or.inl (hψm_ball y (fun z hz ↦ hq_ball (Metric.mem_ball.mpr ?_)))
      rw [Metric.mem_ball] at hz hyq; exact (dist_triangle z y q).trans_lt (by linarith)
    · have hy_tube : y ∈ Metric.thickening δ (segment ℝ p q) := by
        rcases hy with (h1 | h2) | h3
        · exact h1
        · exact (hyp h2).elim
        · exact (hyq h3).elim
      by_cases hpq : p = q
      · subst hpq
        rw [segment_same, Metric.mem_thickening_iff] at hy_tube
        obtain ⟨z₀, hz₀, hyz⟩ := hy_tube
        rw [mem_singleton_iff] at hz₀; subst hz₀
        exact (hyp (Metric.mem_ball.mpr (by linarith))).elim
      · right
        set L_pq := ‖q - p‖
        have hL_pos : 0 < L_pq := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hpq))
        let u : EuclideanSpace ℝ (Fin 2) := L_pq⁻¹ • (q - p)
        have hu : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le),
            inv_mul_cancel₀ hL_pos.ne']
        have hqp : q - p = L_pq • u := by
          dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hL_pos.ne', one_smul]
        let n := perp2 u
        have hn : ‖n‖ = 1 := by rw [norm_perp2, hu]
        have hun : ⟪u, n⟫ = 0 := inner_self_perp2 u
        have hdecomp : ∀ x : EuclideanSpace ℝ (Fin 2), x = ⟪x, u⟫ • u + ⟪x, n⟫ • n := fun x ↦ by
          have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
            have h := congrArg (· ^ 2) hu
            rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
              star_trivial, dotProduct, Fin.sum_univ_two] at h
            linarith
          have h1 : ⟪x, u⟫ = x 0 * u 0 + x 1 * u 1 := by
            simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
              Fin.sum_univ_two]; ring
          have h2 : ⟪x, n⟫ = -x 0 * u 1 + x 1 * u 0 := by
            simp only [n, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
              Fin.sum_univ_two, perp2_apply_zero, perp2_apply_one]; ring
          ext i; fin_cases i
          · change x 0 = ⟪x, u⟫ * u 0 + ⟪x, n⟫ * n 0
            simp only [n, perp2_apply_zero]; rw [h1, h2]; linear_combination -x 0 * hu2
          · change x 1 = ⟪x, u⟫ * u 1 + ⟪x, n⟫ * n 1
            simp only [n, perp2_apply_one]; rw [h1, h2]; linear_combination -x 1 * hu2
        have hsq_un : ∀ a b : ℝ, ‖a • u + b • n‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by
          rw [norm_add_sq_real, norm_smul, hu, mul_one, Real.norm_eq_abs, norm_smul, hn, mul_one,
            Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, hun]
          ring
        have hsq_ball : ∀ v c : EuclideanSpace ℝ (Fin 2),
            ‖v - c‖ ^ 2 < (2 * δ) ^ 2 → v ∈ Metric.ball c (2 * δ) := fun v c h ↦ by
          rw [Metric.mem_ball, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _),
            ← Real.sqrt_sq (by linarith : 0 ≤ 2 * δ)]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) h
        obtain ⟨z₀, hz₀, hyz⟩ := Metric.mem_thickening_iff.mp hy_tube
        rw [segment_eq_image] at hz₀; obtain ⟨s, hs, rfl⟩ := hz₀
        let α := ⟪y - p, u⟫; let β := ⟪y - p, n⟫; let s' := s * L_pq
        have hyz_eq : y - ((1 - s) • p + s • q) = (α - s') • u + β • n := by
          calc y - ((1 - s) • p + s • q) = (y - p) - s • (q - p) := by module
            _ = (α • u + β • n) - s' • u := by rw [← hdecomp (y - p), hqp, smul_smul]
            _ = (α - s') • u + β • n := by module
        have hdist_sq : (α - s') ^ 2 + β ^ 2 < δ ^ 2 := by
          rw [← hsq_un (α - s') β, ← hyz_eq, ← dist_eq_norm]
          exact pow_lt_pow_left₀ hyz dist_nonneg two_ne_zero
        have hβ_sq : β ^ 2 < δ ^ 2 := by linarith [sq_nonneg (α - s')]
        have hα_pos : 0 < α := by
          by_contra! hle
          have h1 : α ^ 2 ≤ (α - s') ^ 2 := by nlinarith [mul_nonneg hs.1 hL_pos.le, hle]
          refine hyp (hsq_ball y p ?_)
          rw [hdecomp (y - p), hsq_un]; nlinarith [h1, hdist_sq, sq_pos_of_pos hδ]
        have hα_lt : α < L_pq := by
          by_contra! hge
          have h1 : (α - L_pq) ^ 2 ≤ (α - s') ^ 2 := by
            nlinarith [mul_le_of_le_one_left hL_pos.le hs.2, hge]
          have hyq_eq : y - q = (α - L_pq) • u + β • n := by
            rw [show y - q = (y - p) - (q - p) by abel]
            conv_lhs => rw [hdecomp (y - p), hqp]
            module
          refine hyq (hsq_ball y q ?_)
          rw [hyq_eq, hsq_un]; nlinarith [h1, hdist_sq, sq_pos_of_pos hδ]
        refine ⟨fun _ ↦ u, u, (orthonormal_fin1_iff _).mpr hu, hu, fun b ↦ ?_⟩
        have hb_eq : b = fun _ ↦ b 0 := by ext i; fin_cases i; rfl
        have hstep_eq : playerStep ε 0 (fun _ ↦ u) u b =
            (Real.sqrt 2 * ε * signReal (b 0)) • u := by
          conv_lhs => rw [hb_eq, ← playerStep2_eq_playerStep, playerStep2_def]
          simp only [zero_mul, zero_smul, add_zero]
        let α' := α + Real.sqrt 2 * ε * signReal (b 0)
        have hstep_sub : y + playerStep ε 0 (fun _ ↦ u) u b - p = α' • u + β • n := by
          rw [show y + playerStep ε 0 (fun _ ↦ u) u b - p = (y - p) + playerStep ε 0
            (fun _ ↦ u) u b by abel, hstep_eq]
          conv_lhs => rw [hdecomp (y - p)]
          dsimp only [α']; module
        have hdiff_abs : |Real.sqrt 2 * ε * signReal (b 0)| < δ := by
          rw [abs_mul, abs_signReal, mul_one,
            abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hε0.le)]
          exact (lt_div_iff₀' (Real.sqrt_pos.mpr zero_lt_two)).mp hε_lt
        rcases le_or_gt 0 α' with hα'_ge0 | hα'_lt0
        · rcases le_or_gt α' L_pq with hα'_leL | hα'_gtL
          · refine Or.inl (Or.inl (Metric.mem_thickening_iff.mpr ?_))
            let t' := α' / L_pq
            refine ⟨(1 - t') • p + t' • q, segment_eq_image ℝ p q ▸
              ⟨t', ⟨div_nonneg hα'_ge0 hL_pos.le, (div_le_one hL_pos).mpr hα'_leL⟩, rfl⟩, ?_⟩
            have hz_sub : (1 - t') • p + t' • q - p = α' • u := by
              rw [show (1 - t') • p + t' • q - p = t' • (q - p) by module, hqp, smul_smul]
              dsimp only [t']; rw [div_mul_cancel₀ _ hL_pos.ne']
            have hdiff_z : y + playerStep ε 0 (fun _ ↦ u) u b - ((1 - t') • p + t' • q) =
                β • n := by
              rw [show y + playerStep ε 0 (fun _ ↦ u) u b - ((1 - t') • p + t' • q) =
                (y + playerStep ε 0 (fun _ ↦ u) u b - p) - ((1 - t') • p + t' • q - p) by abel,
                hstep_sub, hz_sub]; module
            rw [dist_eq_norm, hdiff_z, norm_smul, hn, mul_one, Real.norm_eq_abs,
              ← Real.sqrt_sq (abs_nonneg β), ← Real.sqrt_sq hδ.le, sq_abs]
            exact Real.sqrt_lt_sqrt (sq_nonneg _) hβ_sq
          · refine Or.inr (hsq_ball _ q ?_)
            have hα'_q : y + playerStep ε 0 (fun _ ↦ u) u b - q = (α' - L_pq) • u + β • n := by
              rw [show y + playerStep ε 0 (fun _ ↦ u) u b - q =
                (y + playerStep ε 0 (fun _ ↦ u) u b - p) - (q - p) by abel, hstep_sub, hqp]
              module
            have h1 : α' - L_pq < δ := by have := (abs_lt.mp hdiff_abs).2; linarith
            have hgap : (α' - L_pq) ^ 2 < δ ^ 2 := by nlinarith
            rw [hα'_q, hsq_un]; nlinarith [hgap, hβ_sq, sq_pos_of_pos hδ]
        · refine Or.inl (Or.inr (hsq_ball _ p ?_))
          have h1 : -δ < α' := by have := (abs_lt.mp hdiff_abs).1; linarith
          have hgap : α' ^ 2 < δ ^ 2 := by nlinarith
          rw [hstep_sub, hsq_un]; nlinarith [hgap, hβ_sq, sq_pos_of_pos hδ]

private lemma ball_two_delta_u0_le {D0 OMinus : Set (EuclideanSpace ℝ (Fin 2))}
    {u0 : EuclideanSpace ℝ (Fin 2) → ℝ} (hD0_u : D0 ≠ Set.univ) (hOM_sub : OMinus ⊆ D0)
    (hu0_eq : u0 = signedDistPlateau (-1) D0) {δ : ℝ} (hδ : 0 < δ)
    {c y : EuclideanSpace ℝ (Fin 2)} (hc : Metric.ball c (3 * δ) ⊆ OMinus)
    (hy : y ∈ Metric.ball c (2 * δ)) : δ / 2 ≤ u0 y := by
  rw [hu0_eq]
  refine (lt_signedDistPlateau_of_ball_subset (by norm_num) (half_pos hδ) (half_lt_self hδ) hD0_u
    fun z hz ↦ hOM_sub (hc (Metric.mem_ball.mpr ?_))).le
  exact (dist_triangle z y c).trans_lt
    (by linarith [Metric.mem_ball.mp hz, Metric.mem_ball.mp hy])

private lemma paul_segment_tube_gameValue {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin 2) → ℝ}
    {D0 OMinus : Set (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} {δ : ℝ} (hδ : 0 < δ)
    (hD0_u : D0 ≠ Set.univ) (hOM_u : OMinus ≠ Set.univ) (hOM_sub : OMinus ⊆ D0)
    (hψm_eq : ψMinus = signedDistPlateau (-1) OMinus)
    (hu0_eq : u0 = signedDistPlateau (-1) D0)
    (hp_ball : Metric.ball p (3 * δ) ⊆ OMinus) (hq_ball : Metric.ball q (3 * δ) ⊆ OMinus)
    (hseg_D0 : Metric.thickening (2 * δ) (segment ℝ p q) ⊆ D0)
    (hψ_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      |ψMinus y| ≤ M ∧ |ψPlus y| ≤ M)
    (hu_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      |u0 y| ≤ M)
    (hψp_lb : ∀ y, δ / 2 ≤ ψPlus y)
    {ε : ℝ} (hε0 : 0 < ε) (hε_lt : ε < δ / Real.sqrt 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.thickening δ (segment ℝ p q))
    (k : ℕ) :
    δ / 2 ≤ gameValueRounds 0 ψMinus ψPlus u0 0 ε k x := by
  have ha : (-1 : ℝ) < 0 := by norm_num
  have hψm_ball : ∀ y, Metric.ball y δ ⊆ OMinus → δ / 2 ≤ ψMinus y := fun y hy ↦ by
    rw [hψm_eq]
    exact (lt_signedDistPlateau_of_ball_subset ha (half_pos hδ) (half_lt_self hδ) hOM_u hy).le
  let T := Metric.thickening δ (segment ℝ p q) ∪ Metric.ball p (2 * δ) ∪ Metric.ball q (2 * δ)
  refine le_gameValueRounds_of_paul_invariant le_rfl (by norm_num) hψ_loc hu_loc hε0.le
    (fun _ ↦ T) (fun y hy ↦ ?_) (fun _ y hy ↦ ?_) k x (Or.inl (Or.inl hx))
  · rcases hy with (hy_t | hy_p) | hy_q
    · rw [hu0_eq]
      exact (half_le_self hδ.le).trans
        (le_signedDistPlateau_of_thickening_subset ha hδ hD0_u hseg_D0 hy_t)
    · exact ball_two_delta_u0_le hD0_u hOM_sub hu0_eq hδ hp_ball hy_p
    · exact ball_two_delta_u0_le hD0_u hOM_sub hu0_eq hδ hq_ball hy_q
  · rcases paul_segment_tube_invariant_step hδ hp_ball hq_ball hψm_ball hε0 hε_lt hy
      with hquit | ⟨v, w, hv, hw, hstay⟩
    · exact Or.inl hquit
    · exact Or.inr ⟨hψp_lb y, v, w, hv, hw, hstay⟩

private lemma paul_trap_case3_step {OMinus : Set (EuclideanSpace ℝ (Fin 2))}
    {ψMinus ψPlus : EuclideanSpace ℝ (Fin 2) → ℝ}
    {m : ℕ} {g : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)}
    (Γ₀ Tube : Set (EuclideanSpace ℝ (Fin 2)))
    {x z : EuclideanSpace ℝ (Fin 2)} {δ ε₀ ε R : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hOM_u : OMinus ≠ Set.univ) (hψm_eq : ψMinus = signedDistPlateau (-1) OMinus)
    (hδ : 0 < δ) (hε₀_le : ε₀ ≤ δ / Real.sqrt 2)
    (hε0 : 0 < ε) (hε_lt : ε < ε₀)
    (hψp_lb : ∀ w', δ / 2 ≤ ψPlus w')
    (hvert_ball : ∀ j : Fin (m + 1), Metric.ball (g j) (3 * δ) ⊆ OMinus)
    (htrap : ∀ ε' ∈ Set.Ioo 0 ε₀, ∀ w' ∈ ({x} ∪ Ω) \ Metric.thickening δ Γ₀,
      ∀ (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)),
        IsPaulConcentric w' z v w → ∀ b, w' + playerStep ε' 0 v w b ∈ Ω)
    (hΓ₀_sub_Γ : Γ₀ ⊆ ⋃ i : Fin m, segment ℝ (g i.castSucc) (g i.succ))
    (hTube_eq : Tube = ⋃ i : Fin m,
      Metric.thickening δ (segment ℝ (g i.castSucc) (g i.succ)) ∪
        Metric.ball (g i.castSucc) (2 * δ) ∪ Metric.ball (g i.succ) (2 * δ))
    (N k_rem : ℕ) (w' : EuclideanSpace ℝ (Fin 2))
    (hw' : w' ∈ Tube ∨ (w' ∈ ({x} ∪ Ω) \ Metric.thickening δ Γ₀ ∧
        R ^ 2 + 2 * ((N : ℝ) - ((k_rem + 1 : ℕ) : ℝ)) * ε ^ 2 ≤ ‖w' - z‖ ^ 2)) :
    δ / 2 ≤ ψMinus w' ∨
      (δ / 2 ≤ ψPlus w' ∧ ∃ (v : Fin 1 → EuclideanSpace ℝ (Fin 2))
        (w_dir : EuclideanSpace ℝ (Fin 2)), Orthonormal ℝ v ∧ ‖w_dir‖ = 1 ∧
        ∀ b : Fin 1 → Bool,
          w' + playerStep ε 0 v w_dir b ∈ Tube ∨
            (w' + playerStep ε 0 v w_dir b ∈ ({x} ∪ Ω) \ Metric.thickening δ Γ₀ ∧
              R ^ 2 + 2 * ((N : ℝ) - (k_rem : ℝ)) * ε ^ 2 ≤
                ‖w' + playerStep ε 0 v w_dir b - z‖ ^ 2)) := by
  have hψm_ball : ∀ q', Metric.ball q' δ ⊆ OMinus → δ / 2 ≤ ψMinus q' := fun q' hq' ↦ by
    rw [hψm_eq]
    exact (lt_signedDistPlateau_of_ball_subset (by norm_num) (half_pos hδ) (half_lt_self hδ)
      hOM_u hq').le
  rcases hw' with htube | ⟨hw'_trap, hdist⟩
  · rw [hTube_eq] at htube
    obtain ⟨i, hi⟩ := mem_iUnion.mp htube
    rcases paul_segment_tube_invariant_step hδ (hvert_ball i.castSucc) (hvert_ball i.succ)
        hψm_ball hε0 (lt_of_lt_of_le hε_lt hε₀_le) hi with hquit | ⟨v, w_dir, hv, hw_dir, hstay⟩
    · exact Or.inl hquit
    · exact Or.inr ⟨hψp_lb w', v, w_dir, hv, hw_dir, fun b ↦
        Or.inl (hTube_eq ▸ mem_iUnion.mpr ⟨i, hstay b⟩)⟩
  · right
    obtain ⟨v, w_dir, hpc⟩ := exists_isPaulConcentric (by norm_num) w' z
    have hpc' := (isPaulConcentric_def w' z v w_dir).mp hpc
    refine ⟨hψp_lb w', v, w_dir, hpc'.1, hpc'.2.1, fun b ↦ ?_⟩
    by_cases hhit : w' + playerStep ε 0 v w_dir b ∈ Metric.thickening δ Γ₀
    · obtain ⟨q, hqΓ₀, hdist_q⟩ := Metric.mem_thickening_iff.mp hhit
      obtain ⟨i, hqi⟩ := mem_iUnion.mp (hΓ₀_sub_Γ hqΓ₀)
      exact Or.inl (hTube_eq ▸ mem_iUnion.mpr ⟨i, Or.inl (Or.inl (Metric.mem_thickening_iff.mpr
        ⟨q, hqi, hdist_q⟩))⟩)
    · have hstep_sq := norm_sq_paulConcentric_step (ε := ε) (ν := 0) hpc b
      simp only [zero_mul, sub_zero, Nat.reduceSub, Nat.cast_one, mul_one] at hstep_sq
      rw [Nat.cast_succ] at hdist
      exact Or.inr ⟨⟨Or.inr (htrap ε ⟨hε0, hε_lt⟩ w' hw'_trap v w_dir hpc b), hhit⟩,
        by rw [hstep_sq]; linarith⟩

private lemma paul_trap_case3_gameValue {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin 2) → ℝ}
    {D0 OMinus : Set (EuclideanSpace ℝ (Fin 2))}
    (hD0_open : IsOpen D0) (hOM_open : IsOpen OMinus)
    (hD0_u : D0 ≠ Set.univ) (hOM_u : OMinus ≠ Set.univ) (hOM_sub : OMinus ⊆ D0)
    (hψm_eq : ψMinus = signedDistPlateau (-1) OMinus)
    (hu0_eq : u0 = signedDistPlateau (-1) D0)
    (hψp_eq : ∃ M_p : ℝ, 2 ≤ M_p ∧ ∀ y, ψPlus y = M_p)
    (hψ_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      |ψMinus y| ≤ M ∧ |ψPlus y| ≤ M)
    (hu_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      |u0 y| ≤ M)
    {x a₀ b₀ : EuclideanSpace ℝ (Fin 2)} (ha₀b₀ : a₀ ≠ b₀) (hx_open : x ∈ openSegment ℝ a₀ b₀)
    {m : ℕ} (g y : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
    (hy0 : y 0 = a₀) (hylast : y (Fin.last m) = b₀)
    (hg_OM : ∀ j : Fin (m + 1), g j ∈ OMinus)
    (hg_segs : ∀ i : Fin m, segment ℝ (g i.castSucc) (g i.succ) ⊆ D0)
    (hy_sub_g : ∀ i : Fin m,
      segment ℝ (y i.castSucc) (y i.succ) ⊆ segment ℝ (g i.castSucc) (g i.succ))
    (hx_not_Γ : x ∉ ⋃ i : Fin m, segment ℝ (g i.castSucc) (g i.succ)) :
    ∃ τ > 0, ∃ c > 0, ∃ ε₀ > 0, ∀ t > τ, ∀ ε ∈ Set.Ioo 0 ε₀,
      c ≤ gameValue 0 ψMinus ψPlus u0 0 x t ε := by
  have ha : (-1 : ℝ) < 0 := by norm_num
  obtain ⟨M_p, hMp_ge2, hψp_val⟩ := hψp_eq
  set Γ := ⋃ i : Fin m, segment ℝ (g i.castSucc) (g i.succ)
  set Γ₀ := ⋃ i : Fin m, segment ℝ (y i.castSucc) (y i.succ)
  have hΓ₀_sub_Γ : Γ₀ ⊆ Γ := iUnion_mono hy_sub_g
  have hx_not_Γ₀ : x ∉ Γ₀ := fun h ↦ hx_not_Γ (hΓ₀_sub_Γ h)
  have hΓ_cp : IsCompact Γ := isCompact_iUnion fun i ↦ TauCeti.isCompact_segment ℝ _ _
  obtain ⟨δ₁, hδ₁, hΓ_th⟩ :=
    exists_thickening_subset_of_isCompact_isOpen hΓ_cp hD0_open (iUnion_subset hg_segs)
  obtain ⟨δ_x, hδx_pos, hball_x⟩ :=
    Metric.isOpen_iff.mp hΓ_cp.isClosed.isOpen_compl x hx_not_Γ
  obtain ⟨r_v, hr_v_pos, hr_v_sub⟩ :
      ∃ r_v > 0, ∀ j : Fin (m + 1), Metric.ball (g j) r_v ⊆ OMinus := by
    choose rf hrf_pos hrf_sub using fun j ↦ Metric.isOpen_iff.mp hOM_open (g j) (hg_OM j)
    refine ⟨Finset.univ.inf' Finset.univ_nonempty rf, ?_, fun j ↦
      (Metric.ball_subset_ball (Finset.inf'_le rf (Finset.mem_univ j))).trans (hrf_sub j)⟩
    obtain ⟨j₀, _, heq⟩ := Finset.univ.exists_mem_eq_inf' Finset.univ_nonempty rf
    exact heq ▸ hrf_pos j₀
  let δ := min 1 (min (δ₁ / 2) (min (δ_x / 2) (r_v / 3)))
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min (half_pos hδ₁)
    (lt_min (half_pos hδx_pos) (by positivity)))
  have hδ_x_out₀ : x ∉ Metric.thickening δ Γ₀ := fun h ↦ by
    obtain ⟨q, hq₀, hxq⟩ := Metric.mem_thickening_iff.mp h
    have hδ_lt_x : δ < δ_x := by
      have := (min_le_right 1 (min (δ₁ / 2) (min (δ_x / 2) (r_v / 3)))).trans
        ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    exact hball_x (Metric.mem_ball.mpr (by rw [dist_comm]; exact hxq.trans hδ_lt_x))
      (hΓ₀_sub_Γ hq₀)
  obtain ⟨z, R, ε₀, Ω, _, hxz_norm, hε₀_pos, hε₀_le, _, hΩ_bdd, htrap⟩ :=
    exists_jordan_arc_trap_for_concentric ha₀b₀ hx_open y hy0 hylast hx_not_Γ₀ hδ
  obtain ⟨M_Ω, hM_Ω⟩ := hΩ_bdd.subset_ball z
  obtain ⟨M₁, hM₁_pos, hΩ_ball⟩ : ∃ M₁ > 0, Ω ⊆ Metric.ball z M₁ :=
    ⟨max M_Ω 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      hM_Ω.trans (Metric.ball_subset_ball (le_max_left _ _))⟩
  let τ := (M₁ ^ 2 + 1) / 2
  have hψp_lb : ∀ y', δ / 2 ≤ ψPlus y' := fun y' ↦ by
    rw [hψp_val y']; have := min_le_left 1 (min (δ₁ / 2) (min (δ_x / 2) (r_v / 3))); linarith
  have hvert_ball : ∀ j : Fin (m + 1), Metric.ball (g j) (3 * δ) ⊆ OMinus := fun j ↦ by
    have : 3 * δ ≤ r_v := by
      have := (min_le_right 1 (min (δ₁ / 2) (min (δ_x / 2) (r_v / 3)))).trans
        ((min_le_right _ _).trans (min_le_right _ _))
      linarith
    exact (Metric.ball_subset_ball this).trans (hr_v_sub j)
  have hseg_D0 : ∀ i : Fin m,
      Metric.thickening (2 * δ) (segment ℝ (g i.castSucc) (g i.succ)) ⊆ D0 := fun i y' hy' ↦ by
    obtain ⟨q, hq, hyq⟩ := Metric.mem_thickening_iff.mp hy'
    have : 2 * δ ≤ δ₁ := by
      have := (min_le_right 1 (min (δ₁ / 2) (min (δ_x / 2) (r_v / 3)))).trans (min_le_left _ _)
      linarith
    exact hΓ_th (Metric.mem_thickening_iff.mpr ⟨q, mem_iUnion.mpr ⟨i, hq⟩, by linarith⟩)
  refine ⟨τ, by dsimp only [τ]; positivity, δ / 2, half_pos hδ, ε₀, hε₀_pos,
    fun t ht ε ⟨hε0, hε_lt⟩ ↦ ?_⟩
  rw [gameValue_def]; set N := numRounds t ε
  let Tube : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ i : Fin m,
    Metric.thickening δ (segment ℝ (g i.castSucc) (g i.succ)) ∪
      Metric.ball (g i.castSucc) (2 * δ) ∪ Metric.ball (g i.succ) (2 * δ)
  let S : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k_rem ↦
    {w' | w' ∈ Tube ∨ (w' ∈ ({x} ∪ Ω) \ Metric.thickening δ Γ₀ ∧
        R ^ 2 + 2 * ((N : ℝ) - (k_rem : ℝ)) * ε ^ 2 ≤ ‖w' - z‖ ^ 2)}
  have hS0 : ∀ w' ∈ S 0, δ / 2 ≤ u0 w' := fun w' hw' ↦ by
    rcases hw' with htube | ⟨⟨hw'_u, _⟩, hdist⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp htube
      rcases hi with (ht_i | hb1) | hb2
      · rw [hu0_eq]; exact (half_le_self hδ.le).trans
          (le_signedDistPlateau_of_thickening_subset ha hδ hD0_u (hseg_D0 i) ht_i)
      · exact ball_two_delta_u0_le hD0_u hOM_sub hu0_eq hδ (hvert_ball i.castSucc) hb1
      · exact ball_two_delta_u0_le hD0_u hOM_sub hu0_eq hδ (hvert_ball i.succ) hb2
    · exfalso
      have hN_t : t ≤ (N : ℝ) * ε ^ 2 := le_numRounds_mul_sq hε0
      simp only [Nat.cast_zero, sub_zero] at hdist
      have hM_lt : M₁ ^ 2 < 2 * (N : ℝ) * ε ^ 2 := by dsimp only [τ] at ht; linarith
      rcases hw'_u with rfl | hw'_Ω
      · rw [hxz_norm] at hdist; nlinarith [sq_pos_of_pos hM₁_pos]
      · have hw'_ball : ‖w' - z‖ < M₁ := by
          simpa [Metric.mem_ball, dist_eq_norm] using hΩ_ball hw'_Ω
        have hsq_lt : ‖w' - z‖ ^ 2 < M₁ ^ 2 :=
          pow_lt_pow_left₀ hw'_ball (norm_nonneg _) two_ne_zero
        nlinarith [sq_nonneg R]
  exact le_gameValueRounds_of_paul_invariant le_rfl (by norm_num) hψ_loc hu_loc hε0.le S hS0
    (fun k_rem w' hw' ↦ paul_trap_case3_step Γ₀ Tube hOM_u hψm_eq hδ hε₀_le hε0 hε_lt hψp_lb
      hvert_ball htrap hΓ₀_sub_Γ rfl N k_rem w' hw')
    N x (Or.inr ⟨⟨Or.inl rfl, hδ_x_out₀⟩, by simp [hxz_norm]⟩)

private lemma paul_conv_general_lower {D0 OMinus : Set (EuclideanSpace ℝ (Fin 2))}
    (hD0_open : IsOpen D0) (hD0_bdd : IsBounded D0)
    (hOM_open : IsOpen OMinus) (hOM_sub : OMinus ⊆ D0)
    (hG_conn : (obstacleGraph OMinus D0).Connected)
    {D : ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsOpenEvolution 0 D0 OMinus Set.univ D) :
    convexHull ℝ OMinus ⊆ liminfSets D := by
  have ha : (-1 : ℝ) < 0 := by norm_num
  obtain ⟨R₀, hR₀_pos, hD0_ball, _, hD0_u, hOM_u, _, _, R_om, hR_om, hom_ext'⟩ :=
    plateau_exterior_setup (by norm_num) hD0_bdd hOM_sub
  set ψMinus := signedDistPlateau (-1) OMinus
  set ψPlus := canonicalUpperObs (-1) R₀ Set.univ
  set u0 := signedDistPlateau (-1) D0
  have hcompat : ∀ y, ψMinus y ≤ u0 y ∧ u0 y ≤ ψPlus y := fun y ↦
    ⟨signedDistPlateau_mono ha hOM_sub hD0_u y,
      signedDistPlateau_le_canonicalUpperObs (by norm_num) ha hR₀_pos hD0_ball (subset_univ _) y⟩
  have hobs_ext : ∃ R_e > 0, ∀ y, y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R_e →
      ψMinus y ≤ -1 ∧ -1 ≤ ψPlus y :=
    ⟨R_om, hR_om, fun y hy ↦ ⟨hom_ext' y hy, le_canonicalUpperObs ha R₀ Set.univ y⟩⟩
  have hψp_eq : ∀ y, ψPlus y = max (2 * R₀ + 2) 2 := fun y ↦ by
    dsimp only [ψPlus]; rw [canonicalUpperObs_def, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    norm_num
  have hψ_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      |ψMinus y| ≤ M ∧ |ψPlus y| ≤ M := fun R ↦ by
    obtain ⟨M₁, hM₁⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).exists_bound_of_continuousOn
        (continuous_signedDistPlateau (-1) OMinus).continuousOn
    refine ⟨max M₁ (max (2 * R₀ + 2) 2), fun y hy ↦
      ⟨(by simpa [Real.norm_eq_abs] using hM₁ y hy : |ψMinus y| ≤ M₁).trans (le_max_left _ _), by
        rw [hψp_eq y, abs_of_pos (by linarith [le_max_right (2 * R₀ + 2) (2 : ℝ)])]
        exact le_max_right _ _⟩⟩
  have hu_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      |u0 y| ≤ M := fun R ↦ by
    obtain ⟨M, hM⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).exists_bound_of_continuousOn
        (continuous_signedDistPlateau (-1) D0).continuousOn
    exact ⟨M, fun y hy ↦ by simpa [Real.norm_eq_abs] using hM y hy⟩
  let L := {z : EuclideanSpace ℝ (Fin 2) |
    ∃ p ∈ OMinus, ∃ q ∈ OMinus, segment ℝ p q ⊆ D0 ∧ z ∈ segment ℝ p q}
  obtain ⟨hOM_L, _, hL_conv, hL_open, hL_conn⟩ :=
    segment_sub_set_exists_L_props hOM_open hD0_open hOM_sub hG_conn
  have hco_eq : convexHull ℝ OMinus = convexHull ℝ L :=
    le_antisymm (convexHull_mono hOM_L) (convexHull_min hL_conv (convex_convexHull ℝ OMinus))
  rw [hco_eq, mem_convexHull_open_connected_fin2_iff hL_open hL_conn]
  rintro x ⟨a₀, ha₀_L, b₀, hb₀_L, hx_seg⟩
  have hmem_of_bounds : ∀ τ > 0, ∀ c > 0, ∀ ε₀ > 0,
      (∀ t > τ, ∀ ε ∈ Set.Ioo 0 ε₀, c ≤ gameValue 0 ψMinus ψPlus u0 0 x t ε) →
      x ∈ liminfSets D := fun τ hτ c hc ε₀ hε₀ hgame ↦ by
    rw [liminfSets_def, mem_iUnion₂]
    refine ⟨τ, hτ, mem_iInter₂.mpr fun t ht ↦ mem_openEvolution_of_eventually_gameValue_ge
      (by norm_num) 0 ⟨2, lipschitzWith_signedDistPlateau (-1) OMinus⟩
      ⟨2, lipschitzWith_canonicalUpperObs (-1) R₀ Set.univ⟩
      (continuous_signedDistPlateau (-1) D0) (initialPlateau_signedDistPlateau ha hD0_bdd)
      hcompat hobs_ext (setOf_pos_signedDistPlateau ha hD0_open).symm
      (setOf_pos_signedDistPlateau ha hOM_open).symm
      (setOf_pos_canonicalUpperObs ha isOpen_univ).symm
      hD (hτ.trans ht).le hc (Filter.eventually_of_mem (Ioo_mem_nhdsGT hε₀) (hgame t ht))⟩
  by_cases hx_L : x ∈ L
  · obtain ⟨p, hp, q, hq, hseg, hx_pq⟩ := hx_L
    obtain ⟨δ₁, hδ₁, hth⟩ := exists_thickening_subset_of_isCompact_isOpen
      (TauCeti.isCompact_segment ℝ p q) hD0_open hseg
    obtain ⟨δ₂, hδ₂, hbp⟩ := Metric.isOpen_iff.mp hOM_open p hp
    obtain ⟨δ₃, hδ₃, hbq⟩ := Metric.isOpen_iff.mp hOM_open q hq
    let δ := min 1 (min (δ₁ / 2) (min (δ₂ / 3) (δ₃ / 3)))
    have hδ : 0 < δ := lt_min zero_lt_one (lt_min (half_pos hδ₁)
      (lt_min (div_pos hδ₂ (by norm_num)) (div_pos hδ₃ (by norm_num))))
    have hp_ball : Metric.ball p (3 * δ) ⊆ OMinus := Metric.ball_subset_ball (by
      have := min_le_right (δ₁ / 2) (min (δ₂ / 3) (δ₃ / 3))
      have := (min_le_right (1 : ℝ) _).trans (this.trans (min_le_left (δ₂ / 3) (δ₃ / 3)))
      linarith) |>.trans hbp
    have hq_ball : Metric.ball q (3 * δ) ⊆ OMinus := Metric.ball_subset_ball (by
      have := min_le_right (δ₁ / 2) (min (δ₂ / 3) (δ₃ / 3))
      have := (min_le_right (1 : ℝ) _).trans (this.trans (min_le_right (δ₂ / 3) (δ₃ / 3)))
      linarith) |>.trans hbq
    have hseg_D0 : Metric.thickening (2 * δ) (segment ℝ p q) ⊆ D0 := fun y hy ↦ by
      obtain ⟨z₀, hz₀, hyz⟩ := Metric.mem_thickening_iff.mp hy
      have : 2 * δ ≤ δ₁ := by
        have := (min_le_right (1 : ℝ) _).trans (min_le_left (δ₁ / 2) (min (δ₂ / 3) (δ₃ / 3)))
        linarith
      exact hth (Metric.mem_thickening_iff.mpr ⟨z₀, hz₀, hyz.trans_le this⟩)
    have hψp_lb : ∀ y, δ / 2 ≤ ψPlus y := fun y ↦ by
      rw [hψp_eq y]; linarith [min_le_left 1 (min (δ₁ / 2) (min (δ₂ / 3) (δ₃ / 3))),
        le_max_right (2 * R₀ + 2) (2 : ℝ)]
    refine hmem_of_bounds 1 zero_lt_one (δ / 2) (half_pos hδ) (δ / Real.sqrt 2) (by positivity)
      fun t _ ε ⟨hε0, hε_lt⟩ ↦ ?_
    rw [gameValue_def]
    exact paul_segment_tube_gameValue hδ hD0_u hOM_u hOM_sub rfl rfl hp_ball hq_ball hseg_D0
      hψ_loc hu_loc hψp_lb hε0 hε_lt (Metric.self_subset_thickening hδ _ hx_pq)
      (numRounds t ε)
  · have ha₀x : a₀ ≠ x := fun heq ↦ hx_L (heq ▸ ha₀_L)
    have hb₀x : b₀ ≠ x := fun heq ↦ hx_L (heq ▸ hb₀_L)
    have ha₀b₀ : a₀ ≠ b₀ := fun heq ↦ by
      subst heq; rw [segment_same, mem_singleton_iff] at hx_seg; exact ha₀x hx_seg.symm
    have hx_open : x ∈ openSegment ℝ a₀ b₀ := by
      rw [segment_eq_image] at hx_seg; obtain ⟨t, ht, rfl⟩ := hx_seg
      rw [openSegment_eq_image]
      exact ⟨t, ⟨lt_of_le_of_ne ht.1 (by rintro rfl; apply ha₀x; simp),
        lt_of_le_of_ne ht.2 (by rintro rfl; apply hb₀x; simp)⟩, rfl⟩
    obtain ⟨p_a, hp_a, q_a, hq_a, hseg_a, ha₀_seg⟩ := ha₀_L
    obtain ⟨p_b, hp_b, q_b, hq_b, hseg_b, hb₀_seg⟩ := hb₀_L
    obtain ⟨w⟩ := hG_conn ⟨connectedComponentIn OMinus q_a, q_a, hq_a, rfl⟩
      ⟨connectedComponentIn OMinus p_b, p_b, hp_b, rfl⟩
    obtain ⟨k, h, hh0, hhlast, h_OM, hpoly⟩ := exists_obstacle_polygonal_chain_of_walk hOM_open
      hOM_sub w q_a (mem_connectedComponentIn hq_a) p_b (mem_connectedComponentIn hp_b)
    let m := k + 2
    let g : Fin (m + 1) → EuclideanSpace ℝ (Fin 2) :=
      fun j ↦ if hj0 : j.1 = 0 then p_a else if hj1 : j.1 ≤ k + 1 then h ⟨j.1 - 1, by omega⟩
        else q_b
    let y : Fin (m + 1) → EuclideanSpace ℝ (Fin 2) :=
      fun j ↦ if hj0 : j.1 = 0 then a₀ else if hj1 : j.1 ≤ k + 1 then h ⟨j.1 - 1, by omega⟩
        else b₀
    have hg0 : g 0 = p_a := by simp [g]
    have hy0 : y 0 = a₀ := by simp [y]
    have hylast : y (Fin.last m) = b₀ := by simp [y, m]
    have hglast : g (Fin.last m) = q_b := by simp [g, m]
    have hg_OM : ∀ j : Fin (m + 1), g j ∈ OMinus := fun j ↦ by
      dsimp only [g]; split_ifs <;> [exact hp_a; exact h_OM _; exact hq_b]
    have hmid : ∀ (F : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) (u₀ u₁ : EuclideanSpace ℝ (Fin 2)),
        (∀ j, F j = if hj0 : j.1 = 0 then u₀ else if hj1 : j.1 ≤ k + 1 then h ⟨j.1 - 1, by omega⟩
          else u₁) →
        ∀ j : Fin (k + 1), ∀ (hfin : j.1 + 1 < m + 1), F ⟨j.1 + 1, hfin⟩ = h j :=
      fun F u₀ u₁ hF j hfin ↦ by
        rw [hF]
        have h0 : (j.1 + 1 = 0) = False := eq_false (Nat.succ_ne_zero j.1)
        have h1 : (j.1 + 1 ≤ k + 1) = True := eq_true (Nat.succ_le_of_lt j.isLt)
        simp only [h0, ↓reduceDIte, h1]; exact congrArg h (Fin.ext (by simp))
    have hg_mid := hmid g p_a q_b fun _ ↦ rfl
    have hy_mid := hmid y a₀ b₀ fun _ ↦ rfl
    have hseg_endpts : ∀ (F : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
        (u₀ u₁ : EuclideanSpace ℝ (Fin 2)),
        F 0 = u₀ → F (Fin.last m) = u₁ →
        (∀ j : Fin (k + 1), ∀ (hfin : j.1 + 1 < m + 1), F ⟨j.1 + 1, hfin⟩ = h j) →
        ∀ i : Fin m,
          (i.1 = 0 → F i.castSucc = u₀ ∧ F i.succ = q_a) ∧
          (i.1 = k + 1 → F i.castSucc = p_b ∧ F i.succ = u₁) ∧
          (∀ (hi0 : i.1 ≠ 0) (hil : i.1 ≠ k + 1),
            F i.castSucc = h (⟨i.1 - 1, by omega⟩ : Fin k).castSucc ∧
            F i.succ = h (⟨i.1 - 1, by omega⟩ : Fin k).succ) := fun F u₀ u₁ hF0 hFlast hFmid i ↦
      ⟨fun hi0 ↦ ⟨(Fin.ext hi0 : i.castSucc = 0) ▸ hF0, by
        rw [show i.succ = ⟨(0 : Fin (k + 1)).1 + 1, by omega⟩ from Fin.ext (by simp [hi0]),
          hFmid 0 _, hh0]⟩,
      fun hil ↦ ⟨by
        rw [show i.castSucc = ⟨(Fin.last k).1 + 1, by omega⟩ from Fin.ext (by simp [hil]),
          hFmid (Fin.last k) _, hhlast],
        (Fin.ext (by simp [m, hil]) : i.succ = Fin.last m) ▸ hFlast⟩,
      fun hi0 hil ↦ ⟨by
        rw [show i.castSucc = ⟨(⟨i.1 - 1, by omega⟩ : Fin k).castSucc.1 + 1, by omega⟩ from
          Fin.ext (by simp; omega), hFmid _ _],
        by rw [show i.succ = ⟨(⟨i.1 - 1, by omega⟩ : Fin k).succ.1 + 1, by omega⟩ from
          Fin.ext (by simp; omega), hFmid _ _]⟩⟩
    have hg_ep := hseg_endpts g p_a q_b hg0 hglast hg_mid
    have hy_ep := hseg_endpts y a₀ b₀ hy0 hylast hy_mid
    have hg_segs : ∀ i : Fin m, segment ℝ (g i.castSucc) (g i.succ) ⊆ D0 := fun i ↦ by
      rcases eq_or_ne i.1 0 with hi0 | hi0
      · obtain ⟨h1, h2⟩ := (hg_ep i).1 hi0; rw [h1, h2]; exact hseg_a
      · rcases eq_or_ne i.1 (k + 1) with hil | hil
        · obtain ⟨h1, h2⟩ := (hg_ep i).2.1 hil; rw [h1, h2]; exact hseg_b
        · obtain ⟨h1, h2⟩ := (hg_ep i).2.2 hi0 hil
          rw [h1, h2]; exact (isPolygonalLine_iff D0 h).mp hpoly ⟨i.1 - 1, by omega⟩
    have hy_sub_g : ∀ i : Fin m,
        segment ℝ (y i.castSucc) (y i.succ) ⊆ segment ℝ (g i.castSucc) (g i.succ) := fun i ↦ by
      rcases eq_or_ne i.1 0 with hi0 | hi0
      · obtain ⟨h1, h2⟩ := (hy_ep i).1 hi0; obtain ⟨h3, h4⟩ := (hg_ep i).1 hi0
        rw [h1, h2, h3, h4]
        exact (convex_segment p_a q_a).segment_subset ha₀_seg (right_mem_segment ℝ p_a q_a)
      · rcases eq_or_ne i.1 (k + 1) with hil | hil
        · obtain ⟨h1, h2⟩ := (hy_ep i).2.1 hil; obtain ⟨h3, h4⟩ := (hg_ep i).2.1 hil
          rw [h1, h2, h3, h4]
          exact (convex_segment p_b q_b).segment_subset (left_mem_segment ℝ p_b q_b) hb₀_seg
        · obtain ⟨h1, h2⟩ := (hy_ep i).2.2 hi0 hil; obtain ⟨h3, h4⟩ := (hg_ep i).2.2 hi0 hil
          rw [h1, h2, h3, h4]
    have hx_not_Γ : x ∉ ⋃ i : Fin m, segment ℝ (g i.castSucc) (g i.succ) := fun hmem ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
      exact hx_L ⟨g i.castSucc, hg_OM i.castSucc, g i.succ, hg_OM i.succ, hg_segs i, hi⟩
    obtain ⟨τ, hτ, c, hc, ε₀, hε₀, hgame⟩ := paul_trap_case3_gameValue hD0_open hOM_open
      hD0_u hOM_u hOM_sub rfl rfl ⟨max (2 * R₀ + 2) 2, le_max_right _ _, hψp_eq⟩ hψ_loc hu_loc
      ha₀b₀ hx_open g y hy0 hylast hg_OM hg_segs hy_sub_g hx_not_Γ
    exact hmem_of_bounds τ hτ c hc ε₀ hε₀ hgame

/-- Planar asymptotic convex-hull convergence (`thm_conv_general`, `0_main.tex:537-606`):
for bounded open planar `OMinus ⊆ D0` whose component connectivity graph
`obstacleGraph OMinus D0` is connected, both `D` and `E` satisfy
`convexHull ℝ OMinus ⊆ liminfSets ⊆ limsupSets ⊆ closure (convexHull ℝ OMinus)`. -/
theorem thm_conv_general {D0 OMinus : Set (EuclideanSpace ℝ (Fin 2))}
    (hD0_open : IsOpen D0) (hD0_bdd : IsBounded D0)
    (hOM_open : IsOpen OMinus) (hOM_sub : OMinus ⊆ D0)
    (hG_conn : (obstacleGraph OMinus D0).Connected)
    {D E : ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsOpenEvolution 0 D0 OMinus Set.univ D)
    (hE : IsClosedEvolution 0 (closure D0) (closure OMinus) Set.univ E) :
    (convexHull ℝ OMinus ⊆ liminfSets D ∧ liminfSets D ⊆ limsupSets D ∧
        limsupSets D ⊆ closure (convexHull ℝ OMinus)) ∧
      (convexHull ℝ OMinus ⊆ liminfSets E ∧ liminfSets E ⊆ limsupSets E ∧
        limsupSets E ⊆ closure (convexHull ℝ OMinus)) := by
  have hE_upper : limsupSets E ⊆ closure (convexHull ℝ OMinus) :=
    (lem_elgeom (by norm_num) isClosed_closure hD0_bdd.closure isClosed_closure
      (closure_mono hOM_sub) hE).trans
      (convexHull_min (closure_mono (subset_convexHull ℝ OMinus))
        (convex_convexHull ℝ OMinus).closure)
  have hD_lower : convexHull ℝ OMinus ⊆ liminfSets D :=
    paul_conv_general_lower hD0_open hD0_bdd hOM_open hOM_sub hG_conn hD
  have hD_E_pos : ∀ t > 0, D t ⊆ E t := fun t ht ↦
    isOpenEvolution_subset_isClosedEvolution hD hE subset_closure subset_closure
      Subset.rfl t ht.le
  refine ⟨⟨hD_lower, liminfSets_subset_limsupSets D, (limsupSets_mono hD_E_pos).trans hE_upper⟩,
    ⟨hD_lower.trans (liminfSets_mono hD_E_pos), liminfSets_subset_limsupSets E, hE_upper⟩⟩

private lemma conv_empty_case {D0 OMinus : Set (EuclideanSpace ℝ (Fin 2))}
    (hD0_bdd : IsBounded D0) (hOM_empty : OMinus = ∅)
    {D E : ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsOpenEvolution 0 D0 OMinus Set.univ D)
    (hE : IsClosedEvolution 0 (closure D0) (closure OMinus) Set.univ E) :
    (convexHull ℝ OMinus ⊆ liminfSets D ∧ liminfSets D ⊆ limsupSets D ∧
        limsupSets D ⊆ closure (convexHull ℝ OMinus)) ∧
      (convexHull ℝ OMinus ⊆ liminfSets E ∧ liminfSets E ⊆ limsupSets E ∧
        limsupSets E ⊆ closure (convexHull ℝ OMinus)) := by
  subst hOM_empty
  have hE_upper : limsupSets E ⊆ ∅ := by
    simpa [closure_empty, convexHull_empty] using
      lem_elgeom (by norm_num) isClosed_closure hD0_bdd.closure isClosed_closure
        (closure_mono (empty_subset _)) hE
  have hD_E_pos : ∀ t > 0, D t ⊆ E t := fun t ht ↦
    isOpenEvolution_subset_isClosedEvolution hD hE subset_closure subset_closure
      Subset.rfl t ht.le
  refine ⟨⟨by simp, liminfSets_subset_limsupSets D,
      (limsupSets_mono hD_E_pos).trans (by simpa [convexHull_empty] using hE_upper)⟩,
    ⟨by simp, liminfSets_subset_limsupSets E, by simpa [convexHull_empty] using hE_upper⟩⟩

/-- If `convexHull ℝ OMinus ⊆ D0` (including the empty case `OMinus = ∅`), then the planar
convex-hull asymptotic sandwich holds (`\label{thm:conv}`, `0_main.tex:612-615`). -/
theorem thm_conv {D0 OMinus : Set (EuclideanSpace ℝ (Fin 2))}
    (hD0_open : IsOpen D0) (hD0_bdd : IsBounded D0)
    (hOM_open : IsOpen OMinus) (hOM_sub : OMinus ⊆ D0)
    (hCo_sub : convexHull ℝ OMinus ⊆ D0)
    {D E : ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsOpenEvolution 0 D0 OMinus Set.univ D)
    (hE : IsClosedEvolution 0 (closure D0) (closure OMinus) Set.univ E) :
    (convexHull ℝ OMinus ⊆ liminfSets D ∧ liminfSets D ⊆ limsupSets D ∧
        limsupSets D ⊆ closure (convexHull ℝ OMinus)) ∧
      (convexHull ℝ OMinus ⊆ liminfSets E ∧ liminfSets E ⊆ limsupSets E ∧
        limsupSets E ⊆ closure (convexHull ℝ OMinus)) := by
  rcases OMinus.eq_empty_or_nonempty with h_empty | ⟨x₀, hx₀⟩
  · exact conv_empty_case hD0_bdd h_empty hD hE
  · have hG_conn : (obstacleGraph OMinus D0).Connected := by
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨⟨connectedComponentIn OMinus x₀, x₀, hx₀, rfl⟩, fun P ↦ ?_⟩
      by_cases heq :
          (⟨connectedComponentIn OMinus x₀, x₀, hx₀, rfl⟩ : ObstacleComponent OMinus) = P
      · subst heq; exact SimpleGraph.Reachable.refl _
      · obtain ⟨y, hy, hy_eq⟩ := P.2
        exact SimpleGraph.Adj.reachable ⟨heq, x₀, mem_connectedComponentIn hx₀, y,
          hy_eq ▸ mem_connectedComponentIn hy, ((convex_convexHull ℝ OMinus).segment_subset
            (subset_convexHull ℝ OMinus hx₀) (subset_convexHull ℝ OMinus hy)).trans hCo_sub⟩
    exact thm_conv_general hD0_open hD0_bdd hOM_open hOM_sub hG_conn hD hE

/-- If bounded open `OMinus ⊆ D0` is preconnected (in particular connected, or empty), then the
planar convex-hull asymptotic sandwich holds (`0_main.tex:634-637`). -/
theorem cor_conv_connected {D0 OMinus : Set (EuclideanSpace ℝ (Fin 2))}
    (hD0_open : IsOpen D0) (hD0_bdd : IsBounded D0)
    (hOM_open : IsOpen OMinus) (hOM_sub : OMinus ⊆ D0)
    (hOM_conn : IsPreconnected OMinus)
    {D E : ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsOpenEvolution 0 D0 OMinus Set.univ D)
    (hE : IsClosedEvolution 0 (closure D0) (closure OMinus) Set.univ E) :
    (convexHull ℝ OMinus ⊆ liminfSets D ∧ liminfSets D ⊆ limsupSets D ∧
        limsupSets D ⊆ closure (convexHull ℝ OMinus)) ∧
      (convexHull ℝ OMinus ⊆ liminfSets E ∧ liminfSets E ⊆ limsupSets E ∧
        limsupSets E ⊆ closure (convexHull ℝ OMinus)) := by
  rcases OMinus.eq_empty_or_nonempty with h_empty | ⟨x₀, hx₀⟩
  · exact conv_empty_case hD0_bdd h_empty hD hE
  · have : Nonempty (ObstacleComponent OMinus) :=
      ⟨⟨connectedComponentIn OMinus x₀, x₀, hx₀, rfl⟩⟩
    have : Subsingleton (ObstacleComponent OMinus) := ⟨fun O P ↦ by
      obtain ⟨u, hu, hu_eq⟩ := O.2; obtain ⟨v, hv, hv_eq⟩ := P.2
      ext1; rw [hu_eq, hv_eq, hOM_conn.connectedComponentIn hu, hOM_conn.connectedComponentIn hv]⟩
    exact thm_conv_general hD0_open hD0_bdd hOM_open hOM_sub SimpleGraph.Connected.of_subsingleton
      hD hE

/-! ### Part 3: Finite-Time Sticking Under the Uniform Inball Condition (`thm:stick`) -/

private lemma exists_frontier_ray_inball {d : ℕ}
    {OMinus : Set (EuclideanSpace ℝ (Fin d))} (hOM_open : IsOpen OMinus)
    {p₀ x : EuclideanSpace ℝ (Fin d)} (hp₀ : p₀ ∈ OMinus) (hx : x ∉ closure OMinus) :
    ∃ (w : EuclideanSpace ℝ (Fin d)) (s : ℝ),
      0 < s ∧ s < 1 ∧ w = (1 - s) • p₀ + s • x ∧ w ∈ frontier OMinus := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • p₀ + t • x
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let T : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | γ t ∈ OMinus}
  have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, by simpa [γ] using hp₀⟩
  have hT_bdd : BddAbove T := ⟨1, fun _ ht ↦ ht.1.2⟩
  set s := sSup T
  have hs_nn : 0 ≤ s := le_csSup hT_bdd h0T
  have hs_le : s ≤ 1 := csSup_le ⟨0, h0T⟩ fun _ ht ↦ ht.1.2
  have hs_pos : 0 < s := by
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.isOpen_iff.mp (hOM_open.preimage hγ_cont) 0 (by simpa [γ] using hp₀)
    have ht1 : min (δ / 2) 1 ∈ T := ⟨⟨le_min (half_pos hδ).le zero_le_one, min_le_right _ _⟩,
      hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg
        (le_min (half_pos hδ).le zero_le_one)]; linarith [min_le_left (δ / 2) 1])⟩
    exact (lt_min (half_pos hδ) zero_lt_one).trans_le (le_csSup hT_bdd ht1)
  have hcl : γ s ∈ closure OMinus := by
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨δ, hδ, hγδ⟩ := Metric.continuousAt_iff.mp hγ_cont.continuousAt ε hε
    obtain ⟨t, htT, htt₀⟩ := exists_lt_of_lt_csSup ⟨0, h0T⟩ (sub_lt_self s hδ)
    refine ⟨γ t, htT.2, ?_⟩
    rw [dist_comm]
    exact hγδ (by rw [Real.dist_eq, abs_of_nonpos (by linarith [le_csSup hT_bdd htT])]; linarith)
  have hs_lt : s < 1 := hs_le.lt_of_ne fun h1 ↦ hx (by simpa [γ, h1] using hcl)
  have hnot_OM : γ s ∉ OMinus := fun hmem ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hOM_open.preimage hγ_cont) s hmem
    let t₁ : ℝ := min 1 (s + δ / 2)
    have ht₁_gt : s < t₁ := lt_min hs_lt (by linarith)
    have ht₁_T : t₁ ∈ T := ⟨⟨hs_nn.trans ht₁_gt.le, min_le_left _ _⟩, hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
      linarith [min_le_right 1 (s + δ / 2)])⟩
    exact (le_csSup hT_bdd ht₁_T).not_gt ht₁_gt
  exact ⟨γ s, s, hs_pos, hs_lt, rfl, hOM_open.frontier_eq.symm ▸ ⟨hcl, hnot_OM⟩⟩

private lemma liminf_limsup_eq_of_eventually_eq {d : ℕ}
    {S : ℝ → Set (EuclideanSpace ℝ (Fin d))} {T : Set (EuclideanSpace ℝ (Fin d))}
    {τ : ℝ} (hτ : 0 < τ) (hS : ∀ t ≥ τ, S t = T) :
    liminfSets S = T ∧ limsupSets S = T := by
  have hsup : limsupSets S ⊆ T := fun x hx ↦ by
    simp only [limsupSets_def, mem_iInter, mem_iUnion, exists_prop] at hx
    obtain ⟨t, ht, hxt⟩ := hx τ hτ; rwa [hS t ht.le] at hxt
  have hinf : T ⊆ liminfSets S := fun x hx ↦ by
    simp only [liminfSets_def, mem_iUnion, mem_iInter, exists_prop]
    exact ⟨τ, hτ, fun t ht ↦ (hS t ht.le).symm ▸ hx⟩
  exact ⟨Subset.antisymm ((liminfSets_subset_limsupSets S).trans hsup) hinf,
    Subset.antisymm hsup (hinf.trans (liminfSets_subset_limsupSets S))⟩

/-- Finite-time sticking under the uniform interior osculating-ball condition (`thm_stick`,
`0_main.tex:769-786`): for `2 ≤ d` and bounded open `OMinus ⊆ D0` satisfying
`SatisfiesInballCondition OMinus`, there exists `τ > 0` such that `D t = OMinus` and
`E t = closure OMinus` for all `t ≥ τ` (and hence `liminfSets = limsupSets`). -/
theorem thm_stick {d : ℕ} (hd : 2 ≤ d)
    {D0 OMinus : Set (EuclideanSpace ℝ (Fin d))}
    (hD0_open : IsOpen D0) (hD0_bdd : IsBounded D0)
    (hOM_open : IsOpen OMinus) (hOM_sub : OMinus ⊆ D0)
    (hInball : SatisfiesInballCondition OMinus)
    {D E : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpenEvolution 0 D0 OMinus Set.univ D)
    (hE : IsClosedEvolution 0 (closure D0) (closure OMinus) Set.univ E) :
    (liminfSets D = OMinus ∧ limsupSets D = OMinus) ∧
      (liminfSets E = closure OMinus ∧ limsupSets E = closure OMinus) ∧
      ∃ τ > 0, ∀ t ≥ τ, D t = OMinus ∧ E t = closure OMinus := by
  have hd1 : 1 ≤ d := by omega
  have ha : (-1 : ℝ) < 0 := by norm_num
  obtain ⟨⟨D_std, hD_std⟩, _⟩ := exists_open_and_closed_evolution hd1 0 hD0_open hD0_bdd hOM_open
    isOpen_univ hOM_sub (subset_univ _)
  have hD_std_eq : ∀ t ≥ 0, D t = D_std t := isOpenEvolution_unique hD hD_std
  obtain ⟨R_out, hR_pos, hE0_ball, _, hE0_u, hCM_u, hu0_ball, hu0_ub, hobs_ext⟩ :=
    plateau_exterior_setup hd1 hD0_bdd.closure (closure_mono hOM_sub)
  have hD_E : ∀ t ≥ 0, D t ⊆ E t := fun t ht ↦
    (hD_std_eq t ht).symm ▸ isOpenEvolution_subset_isClosedEvolution hD_std hE
      subset_closure subset_closure Subset.rfl t ht
  have hE_stick : ∃ τ > 0, ∀ t ≥ τ, E t ⊆ closure OMinus := by
    have hcarol : ∀ (x z : EuclideanSpace ℝ (Fin d)) {R_z δ t : ℝ}, 0 ≤ R_z → ‖z‖ ≤ R_z →
        0 < δ → δ ≤ 1 →
        (∀ y, ‖x - z‖ ≤ ‖y - z‖ → signedDistPlateau (-1) (closure OMinus) y ≤ -δ) →
        ((R_out + 2 + R_z) ^ 2 + 1) / 2 ≤ t → x ∈ E t → False :=
      fun x z _ _ _ hRz hz hδ hδ1 hψm ht hxEt ↦ carol_ball_exclusion_closed hd hR_pos hRz
        ⟨2, lipschitzWith_signedDistPlateau (-1) (closure OMinus)⟩
        (continuous_signedDistPlateau (-1) (closure D0))
        (initialPlateau_signedDistPlateau ha hD0_bdd.closure) hu0_ball
        (signedDistPlateau_mono ha (closure_mono hOM_sub) hE0_u) hu0_ub hobs_ext
        (setOf_nonneg_signedDistPlateau_of_isClosed ha isClosed_closure).symm
        (setOf_nonneg_signedDistPlateau_of_isClosed ha isClosed_closure).symm
        hE hz hδ hδ1 hψm ht hxEt
    rcases OMinus.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · refine ⟨((R_out + 2 + 0) ^ 2 + 1) / 2, by positivity, fun t ht x hx_Et ↦ ?_⟩
      exact (hcarol x 0 le_rfl (by simp) zero_lt_one le_rfl (fun y _ ↦ by simp) ht hx_Et).elim
    · obtain ⟨r_in, hr_in_pos, hr_in⟩ := (satisfiesInballCondition_iff OMinus).mp hInball
      let R_z := R_out + r_in
      refine ⟨((R_out + 2 + R_z) ^ 2 + 1) / 2, by positivity, fun t ht x ↦ ?_⟩
      by_contra! hx_mem; rcases hx_mem with ⟨hx_Et, hx_not_cl⟩
      obtain ⟨w, s, hs0, hs1, hw_eq, hw_fr⟩ := exists_frontier_ray_inball hOM_open hp₀ hx_not_cl
      obtain ⟨z, hzw_ball, hOM_ball⟩ := hr_in w hw_fr
      have hw_norm : ‖w‖ < R_out := by
        simpa [Metric.mem_ball, dist_zero_right] using hE0_ball (closure_mono hOM_sub hw_fr.1)
      have hz_norm : ‖z‖ ≤ R_z := by
        have hzw : ‖z - w‖ < r_in := by simpa [Metric.mem_ball, dist_eq_norm] using hzw_ball
        have htri : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by
          simpa [sub_add_cancel] using norm_add_le (z - w) w
        dsimp only [R_z]; linarith
      have hp_lt : ‖p₀ - z‖ < ‖w - z‖ := by
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hOM_ball hp₀
      have hwx_lt : ‖w - z‖ < ‖x - z‖ := by
        by_contra! hle
        have htri : ‖w - z‖ ≤ ‖(1 - s) • (p₀ - z)‖ + ‖s • (x - z)‖ := by
          rw [show w - z = (1 - s) • (p₀ - z) + s • (x - z) by rw [hw_eq]; module]
          exact norm_add_le _ _
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs1.le),
          Real.norm_of_nonneg hs0.le] at htri
        nlinarith [hp_lt, hle]
      let δ := min 1 ((‖x - z‖ - ‖w - z‖) / 2)
      have hδ_pos : 0 < δ := lt_min zero_lt_one (half_pos (sub_pos.mpr hwx_lt))
      have hψm_out : ∀ y, ‖x - z‖ ≤ ‖y - z‖ →
          signedDistPlateau (-1) (closure OMinus) y ≤ -δ := fun y hy_r ↦ by
        refine signedDistPlateau_le_neg_of_notMem_thickening hδ_pos (by
          have : δ ≤ 1 := min_le_left _ _; linarith) hCM_u ?_
        rw [Metric.mem_thickening_iff]; rintro ⟨q, hq_cl, hyq⟩
        have hqz : ‖q - z‖ ≤ ‖w - z‖ := by
          have := isClosed_closedBall.closure_subset_iff.mpr
            (hOM_ball.trans Metric.ball_subset_closedBall) hq_cl
          simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using this
        have htri : ‖y - z‖ ≤ dist y q + ‖q - z‖ := by
          rw [dist_eq_norm, show y - z = (y - q) + (q - z) by abel]; exact norm_add_le _ _
        have hδ_le : δ ≤ (‖x - z‖ - ‖w - z‖) / 2 := min_le_right _ _
        linarith
      exact hcarol x z (by dsimp only [R_z]; linarith) hz_norm hδ_pos (min_le_left _ _)
        hψm_out ht hx_Et
  obtain ⟨τ, hτ_pos, hE_sub⟩ := hE_stick
  have hStick : ∀ t ≥ τ, D t = OMinus ∧ E t = closure OMinus := fun t ht ↦ by
    have ht0 : 0 ≤ t := hτ_pos.le.trans ht
    have hE_eq : E t = closure OMinus := Subset.antisymm (hE_sub t ht) (hE.subset_obstacles ht0).1
    have hD_sub : D t ⊆ OMinus := by
      have h2 : D t ⊆ interior (closure OMinus) :=
        interior_maximal (hE_eq ▸ hD_E t ht0) (hD.isOpen ht0)
      rwa [interior_closure_eq_of_inball hInball] at h2
    exact ⟨Subset.antisymm hD_sub (hD.subset_obstacles ht0).1, hE_eq⟩
  exact ⟨liminf_limsup_eq_of_eventually_eq hτ_pos fun t ht ↦ (hStick t ht).1,
    liminf_limsup_eq_of_eventually_eq hτ_pos fun t ht ↦ (hStick t ht).2, τ, hτ_pos, hStick⟩

end Papers.arxiv_2403_00358
