module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. M. Aldaz, A. Caldera, "Boundedness
   properties of modified averaging operators and geometrically doubling metric spaces",
   arXiv:2403.10445, https://arxiv.org/abs/2403.10445. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10445.GeometricallyDoubling
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Connected.Clopen

/-!
# Concrete Doubling Constants and Joint Intended-Domain Non-Vacuity

This module formalizes the concrete geometrically doubling examples from Section 4 of J. M. Aldaz
and A. Caldera, "Boundedness properties of modified averaging operators and geometrically doubling
metric spaces" (`arXiv:2403.10445`), together with a joint intended-domain non-vacuity witness on
`EuclideanSpace ℝ (Fin 2)` under standard Lean axioms.

## Main declarations

1. **Open balls on $\mathbb{R}$ (`geomDoublingConst_real_openBall`,
   `real_openBall_geomDoublingConst_lt_maxRNetCard_two`)**: `geomDoublingConst .openBall ℝ = 3`,
   strictly less than `maxRNetCard .openBall ℝ 2` via the non-strict $1/2$-net
   `{-6/10, -1/10, 4/10, 9/10} ⊆ Metric.ball 0 1`.
2. **Nontrivial lower bound and closed balls on $\mathbb{R}$ (`two_le_geomDoublingConst`,
   `geomDoublingConst_real_closedBall`)**: every nontrivial geometrically doubling metric space has
   `2 ≤ geomDoublingConst k X`, and `geomDoublingConst .closedBall ℝ = 2`.
3. **Euclidean $\mathbb{R}^d$ (`euclideanSpace_geomDoubling_bounds`)**: for every `d ≥ 2` and ball
   kind `k`, `EuclideanSpace ℝ (Fin d)` is geometrically doubling with
   `2 ^ d < geomDoublingConst k (EuclideanSpace ℝ (Fin d)) < 5 ^ d`.
4. **Supremum norm $\ell^\infty$ on $\mathbb{R}^d$ (`pi_real_closedBall_geomDoublingConst`,
   `pi_real_openBall_geomDoublingConst`)**: for every `d : ℕ`, `Fin d → ℝ` is geometrically
   doubling with `geomDoublingConst .closedBall (Fin d → ℝ) = 2 ^ d` and
   `geomDoublingConst .openBall (Fin d → ℝ) = 3 ^ d`.
5. **Joint intended-domain non-vacuity witness (`intendedDomain_nonvacuous_euclidean_fin_two`)**:
   simultaneously inhabits `IsTauAdditive`, `IsFiniteMeasureOnBounded`, nonzeroness of `volume`,
   `IsGeometricallyDoubling`, nontrivial doubling-constant bounds, and the $L^1$ operator norm
   bound for `modifiedAverageCLM` on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- `main.tex` (Section 4, lines 343–382):
  - Unlabeled example on $\mathbb{R}$ (`D^{\mathrm{o}} = 3 < M_2^{\mathrm{o}}`):
    `geomDoublingConst_real_openBall`, `real_openBall_geomDoublingConst_lt_maxRNetCard_two`.
  - Example `\ref{geomdoub}`:
    - Nontrivial space lower bound (`D ≥ 2`): `two_le_geomDoublingConst`.
    - Closed balls on $\mathbb{R}$ (`D^{\mathrm{cl}} = 2`): `geomDoublingConst_real_closedBall`.
    - Euclidean $\mathbb{R}^d$ (`2^d < D < 5^d` for `d ≥ 2`): `euclideanSpace_geomDoubling_bounds`.
    - $\ell^\infty$ norm on $\mathbb{R}^d$ (`D^{\mathrm{cl}} = 2^d`, `D^{\mathrm{o}} = 3^d`):
      `pi_real_closedBall_geomDoublingConst`, `pi_real_openBall_geomDoublingConst`.
  - Joint intended-domain non-vacuity witness: `intendedDomain_nonvacuous_euclidean_fin_two`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2403_10445

/-! ### 1. Open Balls on `ℝ`: `D = 3 < M₂` -/

section RealOpenBall

/-- Every open interval `(x - r, x + r)` is covered by three open balls of radius `r / 2`, while
`(-1, 1)` cannot be covered by two open balls of radius `1 / 2`. Thus `ℝ` is geometrically
doubling for open balls with constant `3`. -/
theorem geomDoublingConst_real_openBall :
    IsGeometricallyDoubling .openBall ℝ ∧ geomDoublingConst .openBall ℝ = 3 := by
  have h3 : IsGeometricallyDoublingWith .openBall ℝ 3 := by
    refine ⟨by norm_num, fun x r hr ↦ ?_⟩
    refine ⟨{x - r / 2, x, x + r / 2}, ?_, fun z hz ↦ ?_⟩
    · calc ({x - r / 2, x, x + r / 2} : Finset ℝ).card
        _ ≤ ({x, x + r / 2} : Finset ℝ).card + 1 := Finset.card_insert_le _ _
        _ ≤ (({x + r / 2} : Finset ℝ).card + 1) + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by simp
    · simp only [ballOfKind_openBall, Metric.mem_ball, Real.dist_eq, abs_lt] at hz
      rcases lt_trichotomy z x with hzx | hzx | hxz
      · refine mem_iUnion₂.mpr ⟨x - r / 2, by simp, ?_⟩
        simp only [ballOfKind_openBall, Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      · refine mem_iUnion₂.mpr ⟨x, by simp, ?_⟩
        rw [hzx]
        simpa using half_pos hr
      · refine mem_iUnion₂.mpr ⟨x + r / 2, by simp, ?_⟩
        simp only [ballOfKind_openBall, Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
  have hdoub : IsGeometricallyDoubling .openBall ℝ := h3.isGeometricallyDoubling
  have hle : geomDoublingConst .openBall ℝ ≤ 3 :=
    geomDoublingConst_le_of_isGeometricallyDoublingWith h3
  have hnot : ¬ CanCoverBallWith .openBall ℝ 2 (0 : ℝ) 1 (1 / 2) := by
    rintro ⟨F, hF_card, hF_cov⟩
    have h0 : (0 : ℝ) ∈ ballOfKind .openBall (0 : ℝ) 1 := by simp
    rcases mem_iUnion₂.mp (hF_cov h0) with ⟨w₀, hw₀F, hw₀⟩
    simp only [ballOfKind_openBall, Metric.mem_ball, Real.dist_eq, zero_sub, abs_neg] at hw₀
    have hw₀_abs : -(1 / 2 : ℝ) < w₀ ∧ w₀ < 1 / 2 := abs_lt.mp hw₀
    let u : ℝ := w₀ / 2 - 3 / 4
    let v : ℝ := w₀ / 2 + 3 / 4
    have hu_mem : u ∈ ballOfKind .openBall (0 : ℝ) 1 := by
      simp only [ballOfKind_openBall, Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt, u]
      constructor <;> linarith
    have hv_mem : v ∈ ballOfKind .openBall (0 : ℝ) 1 := by
      simp only [ballOfKind_openBall, Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt, v]
      constructor <;> linarith
    rcases mem_iUnion₂.mp (hF_cov hu_mem) with ⟨w₁, hw₁F, hw₁⟩
    rcases mem_iUnion₂.mp (hF_cov hv_mem) with ⟨w₂, hw₂F, hw₂⟩
    simp only [ballOfKind_openBall, Metric.mem_ball, Real.dist_eq, abs_lt] at hw₁ hw₂
    have hw₁_ne : w₁ ≠ w₀ := by
      rintro rfl
      dsimp only [u] at hw₁
      linarith
    have hw₂_ne : w₂ ≠ w₀ := by
      rintro rfl
      dsimp only [v] at hw₂
      linarith
    have hw₁₂_ne : w₁ ≠ w₂ := by
      rintro rfl
      dsimp only [u, v] at hw₁ hw₂
      linarith
    have hsub : ({w₀, w₁, w₂} : Finset ℝ) ⊆ F := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hcard3 : ({w₀, w₁, w₂} : Finset ℝ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
      · simp
      · simpa only [Finset.mem_singleton] using hw₁₂_ne
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hw₁_ne.symm, hw₂_ne.symm⟩
    have hle3 := Finset.card_le_card hsub
    rw [hcard3] at hle3
    omega
  have hge : 3 ≤ geomDoublingConst .openBall ℝ :=
    le_geomDoublingConst_of_not_canCover hdoub zero_lt_one hnot
  exact ⟨hdoub, by omega⟩

/-- On `ℝ` with open balls, `geomDoublingConst .openBall ℝ < maxRNetCard .openBall ℝ 2`,
witnessed by the non-strict `1 / 2`-net `{-6/10, -1/10, 4/10, 9/10}` in `(-1, 1)`. -/
theorem real_openBall_geomDoublingConst_lt_maxRNetCard_two :
    (geomDoublingConst .openBall ℝ : ℕ∞) < maxRNetCard .openBall ℝ 2 := by
  let S : Finset ℝ := {-6 / 10, -1 / 10, 4 / 10, 9 / 10}
  have hS_sub : (S : Set ℝ) ⊆ ballOfKind .openBall (0 : ℝ) (2 * (1 / 2)) := by
    intro x hx
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    simp only [ballOfKind_openBall, Metric.mem_ball, Real.dist_eq, sub_zero]
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  have hS_net : IsRNetOfKind .openBall (1 / 2 : ℝ) (S : Set ℝ) := by
    intro x hx y hy hne
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rw [Real.dist_eq]
    rcases hx with rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | norm_num
  have hS_card : S.card = 4 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  have hle : ((4 : ℕ) : ℕ∞) ≤ maxRNetCard .openBall ℝ 2 := by
    have hcard := finset_card_le_maxRNetCard (k := .openBall) (t := 2) (x := (0 : ℝ))
      (by norm_num) hS_sub hS_net
    rwa [hS_card] at hcard
  rw [geomDoublingConst_real_openBall.2]
  exact lt_of_lt_of_le (by norm_num) hle

end RealOpenBall

/-! ### 2. Nontrivial Lower Bound `D ≥ 2` and Closed Balls on `ℝ` -/

section LowerBoundAndRealClosed

/-- Every nontrivial geometrically doubling metric space has geometrically doubling constant at
least `2`. -/
theorem two_le_geomDoublingConst {k : BallKind} {X : Type*} [MetricSpace X] [Nontrivial X]
    (h : IsGeometricallyDoubling k X) :
    2 ≤ geomDoublingConst k X := by
  have hpos : 0 < geomDoublingConst k X := geomDoublingConst_pos h
  by_contra hlt
  push Not at hlt
  have h1 : geomDoublingConst k X = 1 := by omega
  have hwith : IsGeometricallyDoublingWith k X 1 :=
    h1 ▸ isGeometricallyDoublingWith_geomDoublingConst h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let d : ℝ := dist x y
  have hd : 0 < d := dist_pos.mpr hxy
  have hcov2 : CanCoverBallWith k X 1 x (2 * d) (d / 2) := by
    have hstep := (hwith.2 x (2 * d) (by positivity)).trans fun z ↦ by
      rw [mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))]
      exact hwith.2 z d hd
    simpa only [mul_one, mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))] using hstep
  have hcov4 : CanCoverBallWith k X 1 x (2 * d) (d / 4) := by
    have hstep := hcov2.trans fun z ↦ hwith.2 z (d / 2) (half_pos hd)
    simpa only [mul_one, div_div, show (2 : ℝ) * 2 = 4 by norm_num] using hstep
  obtain ⟨F, hF_card, hF_cov⟩ := hcov4
  have hx_mem : x ∈ ballOfKind k x (2 * d) := mem_ballOfKind_self k x (by positivity)
  have hy_mem : y ∈ ballOfKind k x (2 * d) := by
    apply ball_subset_ballOfKind k x (2 * d)
    rw [Metric.mem_ball, dist_comm]
    change d < 2 * d
    linarith
  rcases mem_iUnion₂.mp (hF_cov hx_mem) with ⟨w₁, hw₁F, hxw₁⟩
  rcases mem_iUnion₂.mp (hF_cov hy_mem) with ⟨w₂, hw₂F, hyw₂⟩
  have hw_eq : w₁ = w₂ := Finset.card_le_one.mp hF_card w₁ hw₁F w₂ hw₂F
  subst hw_eq
  have hx_cl : dist x w₁ ≤ d / 4 :=
    Metric.mem_closedBall.mp (ballOfKind_subset_closedBall k w₁ (d / 4) hxw₁)
  have hy_cl : dist y w₁ ≤ d / 4 :=
    Metric.mem_closedBall.mp (ballOfKind_subset_closedBall k w₁ (d / 4) hyw₂)
  have htri : d ≤ dist x w₁ + dist y w₁ := by
    simpa only [dist_comm y w₁] using dist_triangle x w₁ y
  linarith

/-- Every closed interval `[x - r, x + r]` is covered by `[x - r, x] ∪ [x, x + r]`, so `ℝ` is
geometrically doubling for closed balls with constant `2`. -/
theorem geomDoublingConst_real_closedBall :
    IsGeometricallyDoubling .closedBall ℝ ∧ geomDoublingConst .closedBall ℝ = 2 := by
  have h2 : IsGeometricallyDoublingWith .closedBall ℝ 2 := by
    refine ⟨by norm_num, fun x r hr ↦ ?_⟩
    refine ⟨{x - r / 2, x + r / 2}, ?_, fun z hz ↦ ?_⟩
    · calc ({x - r / 2, x + r / 2} : Finset ℝ).card
        _ ≤ ({x + r / 2} : Finset ℝ).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    · simp only [ballOfKind_closedBall, Metric.mem_closedBall, Real.dist_eq, abs_le] at hz
      rcases le_total z x with hzx | hxz
      · refine mem_iUnion₂.mpr ⟨x - r / 2, by simp, ?_⟩
        simp only [ballOfKind_closedBall, Metric.mem_closedBall, Real.dist_eq, abs_le]
        constructor <;> linarith
      · refine mem_iUnion₂.mpr ⟨x + r / 2, by simp, ?_⟩
        simp only [ballOfKind_closedBall, Metric.mem_closedBall, Real.dist_eq, abs_le]
        constructor <;> linarith
  have hdoub : IsGeometricallyDoubling .closedBall ℝ := h2.isGeometricallyDoubling
  have hle : geomDoublingConst .closedBall ℝ ≤ 2 :=
    geomDoublingConst_le_of_isGeometricallyDoublingWith h2
  have hge : 2 ≤ geomDoublingConst .closedBall ℝ := two_le_geomDoublingConst hdoub
  exact ⟨hdoub, by omega⟩

end LowerBoundAndRealClosed

/-! ### 3. Euclidean Space `ℝ^d` (`d ≥ 2`): `2^d < D < 5^d` -/

section EuclideanSpaceBounds

private lemma finrank_euclideanSpace_fin_eq (d : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
  rw [finrank_euclideanSpace_fin]

private lemma volumeReal_ball_euclidean {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball x r) =
      r ^ d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [Measure.addHaar_real_ball_center, measureReal_def,
    Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (0 : EuclideanSpace ℝ (Fin d)) hr,
    finrank_euclideanSpace_fin_eq, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le d), measureReal_def]

private lemma volumeReal_closedBall_euclidean {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall x r) =
      r ^ d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [Measure.addHaar_real_closedBall (volume : Measure (EuclideanSpace ℝ (Fin d))) x hr,
    finrank_euclideanSpace_fin_eq]

private lemma volumeReal_unitBall_euclidean_pos {d : ℕ} :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  refine ENNReal.toReal_pos ?_ measure_ball_lt_top.ne
  exact (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'

private lemma euclideanSpace_rNet_card_lt_five_pow (k : BallKind) {d : ℕ} (hd : 2 ≤ d)
    (S : Finset (EuclideanSpace ℝ (Fin d)))
    (hsub : (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ ballOfKind k (0 : EuclideanSpace ℝ (Fin d)) 2)
    (hnet : IsRNetOfKind k 1 (S : Set (EuclideanSpace ℝ (Fin d)))) :
    S.card < 5 ^ d := by
  have hd1 : 1 ≤ d := by omega
  by_cases hS2 : S.card < 2
  · have h5 : 2 ≤ 5 ^ d := by
      calc 2 ≤ 5 ^ 2 := by norm_num
        _ ≤ 5 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    omega
  push Not at hS2
  have hnorm_le2 : ∀ v ∈ S, ‖v‖ ≤ 2 := fun v hv ↦ by
    have hv' := ballOfKind_subset_closedBall k (0 : EuclideanSpace ℝ (Fin d)) 2
      (hsub (Finset.mem_coe.mpr hv))
    simpa only [Metric.mem_closedBall, dist_zero_right] using hv'
  let U : Set (EuclideanSpace ℝ (Fin d)) := ⋃ v ∈ S, Metric.ball v (1 / 2)
  let K : Set (EuclideanSpace ℝ (Fin d)) := ⋃ v ∈ S, Metric.closedBall v (1 / 2)
  let W : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (5 / 2) \ K
  have hU_sub : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (5 / 2) := by
    intro z hz
    rcases mem_iUnion₂.mp hz with ⟨v, hvS, hzv⟩
    rw [Metric.mem_ball, dist_eq_norm] at hzv
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖z‖ = ‖(z - v) + v‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - v‖ + ‖v‖ := norm_add_le _ _
      _ < 1 / 2 + 2 := add_lt_add_of_lt_of_le hzv (hnorm_le2 v hvS)
      _ = 5 / 2 := by norm_num
  have hK_closed : IsClosed K :=
    isClosed_biUnion_finset fun _ _ ↦ Metric.isClosed_closedBall
  have hW_open : IsOpen W := Metric.isOpen_ball.sdiff hK_closed
  have hW_ne : W.Nonempty := by
    cases k
    · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      let r₀ : ℝ := S.sup' hSne fun v ↦ ‖v‖
      have hr₀_nn : 0 ≤ r₀ := by
        obtain ⟨v₀, hv₀⟩ := hSne
        exact (norm_nonneg v₀).trans (Finset.le_sup' (fun v ↦ ‖v‖) hv₀)
      have hr₀_lt : r₀ < 2 := by
        refine (Finset.sup'_lt_iff hSne).mpr fun v hvS ↦ ?_
        have hv' := hsub (Finset.mem_coe.mpr hvS)
        simpa only [ballOfKind_openBall, Metric.mem_ball, dist_zero_right] using hv'
      let i₀ : Fin d := ⟨0, by omega⟩
      let e₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ if i = i₀ then 1 else 0
      have he₀_norm : ‖e₀‖ = 1 := by
        have hsq : ‖e₀‖ ^ 2 = 1 ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          simp [e₀]
        exact (sq_eq_sq₀ (norm_nonneg e₀) zero_le_one).mp hsq
      let z : EuclideanSpace ℝ (Fin d) := ((r₀ + 3) / 2) • e₀
      have hz_norm : ‖z‖ = (r₀ + 3) / 2 := by
        rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by linarith)]
      refine ⟨z, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, hz_norm]
        linarith
      · intro hzK
        rcases mem_iUnion₂.mp hzK with ⟨v, hvS, hzv⟩
        rw [Metric.mem_closedBall, dist_eq_norm] at hzv
        have hv_le : ‖v‖ ≤ r₀ := Finset.le_sup' (fun w ↦ ‖w‖) hvS
        have htri : ‖z‖ ≤ ‖z - v‖ + ‖v‖ := by
          calc ‖z‖ = ‖(z - v) + v‖ := by rw [sub_add_cancel]
            _ ≤ ‖z - v‖ + ‖v‖ := norm_add_le _ _
        linarith
    · by_contra hW_empty
      rw [Set.not_nonempty_iff_eq_empty] at hW_empty
      have hcov : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (5 / 2) ⊆ K :=
        Set.sdiff_eq_empty.mp hW_empty
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v₀, hv₀S⟩ := hSne
      let S' : Finset (EuclideanSpace ℝ (Fin d)) := S.erase v₀
      have hS'_ne : S'.Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hv₀S]
        omega
      obtain ⟨v₁, hv₁S'⟩ := hS'_ne
      have hv₁S : v₁ ∈ S := (Finset.mem_erase.mp hv₁S').2
      have hv₁_ne : v₁ ≠ v₀ := (Finset.mem_erase.mp hv₁S').1
      let C₀ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall v₀ (1 / 2)
      let C₁ : Set (EuclideanSpace ℝ (Fin d)) := ⋃ v ∈ S', Metric.closedBall v (1 / 2)
      have hC₀_closed : IsClosed C₀ := Metric.isClosed_closedBall
      have hC₁_closed : IsClosed C₁ :=
        isClosed_biUnion_finset fun _ _ ↦ Metric.isClosed_closedBall
      have hcov' : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (5 / 2) ⊆ C₀ ∪ C₁ := by
        intro z hz
        rcases mem_iUnion₂.mp (hcov hz) with ⟨v, hvS, hzv⟩
        by_cases hvv₀ : v = v₀
        · subst hvv₀; exact Or.inl hzv
        · exact Or.inr (mem_iUnion₂.mpr ⟨v, Finset.mem_erase.mpr ⟨hvv₀, hvS⟩, hzv⟩)
      have hdisj : Disjoint C₀ C₁ := by
        rw [Set.disjoint_left]
        intro z hz0 hz1
        rcases mem_iUnion₂.mp hz1 with ⟨v, hvS', hzv⟩
        have hvS : v ∈ S := (Finset.mem_erase.mp hvS').2
        have hvv₀ : v ≠ v₀ := (Finset.mem_erase.mp hvS').1
        have hstrict : (1 : ℝ) < dist v₀ v := hnet v₀ hv₀S v hvS hvv₀.symm
        rw [Metric.mem_closedBall] at hz0 hzv
        have htri : dist v₀ v ≤ dist z v₀ + dist z v := by
          simpa only [dist_comm v₀ z] using dist_triangle v₀ z v
        linarith
      have hsplit := (isPreconnected_iff_subset_of_disjoint_closed.mp
        (isPreconnected_ball (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 5 / 2)))
        C₀ C₁ hC₀_closed hC₁_closed hcov' (by rw [hdisj.inter_eq, inter_empty])
      have hv₀_ball : v₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (5 / 2) := by
        rw [Metric.mem_ball, dist_zero_right]
        linarith [hnorm_le2 v₀ hv₀S]
      have hv₁_ball : v₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (5 / 2) := by
        rw [Metric.mem_ball, dist_zero_right]
        linarith [hnorm_le2 v₁ hv₁S]
      rcases hsplit with hsub0 | hsub1
      · have hv₁_C₀ : v₁ ∈ C₀ := hsub0 hv₁_ball
        have hv₁_C₁ : v₁ ∈ C₁ :=
          mem_iUnion₂.mpr ⟨v₁, hv₁S', Metric.mem_closedBall_self (by norm_num)⟩
        exact Set.disjoint_left.mp hdisj hv₁_C₀ hv₁_C₁
      · have hv₀_C₁ : v₀ ∈ C₁ := hsub1 hv₀_ball
        have hv₀_C₀ : v₀ ∈ C₀ := Metric.mem_closedBall_self (by norm_num)
        exact Set.disjoint_left.mp hdisj hv₀_C₀ hv₀_C₁
  have hW_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real W := by
    refine ENNReal.toReal_pos (hW_open.measure_pos volume hW_ne).ne' ?_
    exact ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne
  have hU_disj_W : Disjoint U W := by
    rw [Set.disjoint_left]
    intro z hzU hzW
    rcases mem_iUnion₂.mp hzU with ⟨v, hvS, hzv⟩
    exact hzW.2 (mem_iUnion₂.mpr ⟨v, hvS, Metric.ball_subset_closedBall hzv⟩)
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion S fun _ _ ↦ measurableSet_ball
  have hW_meas : MeasurableSet W := hW_open.measurableSet
  have hUW_sub : U ∪ W ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (5 / 2) :=
    Set.union_subset hU_sub Set.sdiff_subset
  have hU_lt : (volume : Measure (EuclideanSpace ℝ (Fin d))).real U <
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (5 / 2)) := by
    have hsum : (volume : Measure (EuclideanSpace ℝ (Fin d))).real U +
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real W =
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real (U ∪ W) := by
      rw [measureReal_union hU_disj_W hW_meas
        ((measure_mono hU_sub).trans_lt measure_ball_lt_top).ne
        ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne]
    have hle : (volume : Measure (EuclideanSpace ℝ (Fin d))).real (U ∪ W) ≤
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (5 / 2)) :=
      measureReal_mono hUW_sub measure_ball_lt_top.ne
    linarith
  have hballs_disj : (S : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint
      fun v ↦ Metric.ball v (1 / 2) := by
    intro v₁ hv₁ v₂ hv₂ hne
    change Disjoint (Metric.ball v₁ (1 / 2)) (Metric.ball v₂ (1 / 2))
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have hdist_le : (1 : ℝ) ≤ dist v₁ v₂ := by
      cases k
      · exact hnet v₁ hv₁ v₂ hv₂ hne
      · exact (hnet v₁ hv₁ v₂ hv₂ hne).le
    rw [Metric.mem_ball] at hz1 hz2
    have htri : dist v₁ v₂ ≤ dist z v₁ + dist z v₂ := by
      simpa only [dist_comm v₁ z] using dist_triangle v₁ z v₂
    linarith
  have hU_vol : (volume : Measure (EuclideanSpace ℝ (Fin d))).real U =
      (S.card : ℝ) * ((1 / 2 : ℝ) ^ d *
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
    have hvol_enn : volume U = ∑ v ∈ S, volume (Metric.ball v (1 / 2)) :=
      measure_biUnion_finset hballs_disj fun _ _ ↦ measurableSet_ball
    rw [measureReal_def, hvol_enn,
      ENNReal.toReal_sum fun _ _ ↦ measure_ball_lt_top.ne]
    have hconst : ∀ v ∈ S,
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball v (1 / 2)) =
        (1 / 2 : ℝ) ^ d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := fun v _ ↦
      volumeReal_ball_euclidean hd1 v (by norm_num)
    simp_rw [← measureReal_def]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have h52 := volumeReal_ball_euclidean hd1 (0 : EuclideanSpace ℝ (Fin d))
    (by norm_num : (0 : ℝ) < 5 / 2)
  rw [hU_vol, h52, ← mul_assoc] at hU_lt
  have hunit_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    volumeReal_unitBall_euclidean_pos
  have hhalf_lt : (S.card : ℝ) * (1 / 2 : ℝ) ^ d < (5 / 2 : ℝ) ^ d :=
    lt_of_mul_lt_mul_right hU_lt hunit_pos.le
  have hfive_eq : (5 / 2 : ℝ) ^ d = ((5 ^ d : ℕ) : ℝ) * (1 / 2 : ℝ) ^ d := by
    rw [Nat.cast_pow, ← mul_pow]
    ring
  rw [hfive_eq] at hhalf_lt
  have hcard_lt_real : (S.card : ℝ) < (5 ^ d : ℕ) :=
    lt_of_mul_lt_mul_right hhalf_lt (by positivity)
  exact_mod_cast hcard_lt_real

private lemma euclideanSpace_isGeometricallyDoubling_and_lt_five_pow (k : BallKind) {d : ℕ}
    (hd : 2 ≤ d) :
    IsGeometricallyDoubling k (EuclideanSpace ℝ (Fin d)) ∧
      geomDoublingConst k (EuclideanSpace ℝ (Fin d)) < 5 ^ d := by
  have h5_ge : 2 ≤ 5 ^ d := by
    calc 2 ≤ 5 ^ 2 := by norm_num
      _ ≤ 5 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  let M : ℕ := 5 ^ d - 1
  have hM_pos : 0 < M := by omega
  have hwith : IsGeometricallyDoublingWith k (EuclideanSpace ℝ (Fin d)) M := by
    refine ⟨hM_pos, fun x r hr ↦ ?_⟩
    obtain ⟨S, hSB, hSnet, hSmax⟩ :=
      exists_maximal_rNet_subset k (r / 2) (ballOfKind k x r)
    let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ (2 / r) • (y - x)
    have hφ_inj : Function.Injective φ := fun y₁ y₂ heq ↦ by
      have hsub : y₁ - x = y₂ - x := smul_right_injective (EuclideanSpace ℝ (Fin d))
        (div_ne_zero two_ne_zero hr.ne') heq
      exact sub_left_inj.mp hsub
    have hφ_dist : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin d),
        dist (φ y₁) (φ y₂) = (2 / r) * dist y₁ y₂ := fun y₁ y₂ ↦ by
      dsimp only [φ]
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
        Real.norm_of_nonneg (by positivity)]
    have hfin_bound : ∀ F : Finset (EuclideanSpace ℝ (Fin d)),
        (F : Set (EuclideanSpace ℝ (Fin d))) ⊆ S → F.card ≤ M := fun F hFS ↦ by
      let F' : Finset (EuclideanSpace ℝ (Fin d)) := F.image φ
      have hF'_sub : (F' : Set (EuclideanSpace ℝ (Fin d))) ⊆
          ballOfKind k (0 : EuclideanSpace ℝ (Fin d)) 2 := by
        intro u hu
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨y, hyF, rfl⟩
        have hyB := hSB (hFS (Finset.mem_coe.mpr hyF))
        have hdist : dist (φ y) 0 = (2 / r) * dist y x := by
          simpa only [φ, sub_self, smul_zero] using hφ_dist y x
        cases k <;> simp only [ballOfKind_openBall, ballOfKind_closedBall, Metric.mem_ball,
          Metric.mem_closedBall] at hyB ⊢
        · rw [hdist]
          calc (2 / r) * dist y x < (2 / r) * r := mul_lt_mul_of_pos_left hyB (by positivity)
            _ = 2 := by field_simp [hr.ne']
        · rw [hdist]
          calc (2 / r) * dist y x ≤ (2 / r) * r := mul_le_mul_of_nonneg_left hyB (by positivity)
            _ = 2 := by field_simp [hr.ne']
      have hF'_net : IsRNetOfKind k 1 (F' : Set (EuclideanSpace ℝ (Fin d))) := by
        have hFnet := hSnet.mono hFS
        cases k
        · intro u₁ hu₁ u₂ hu₂ hne
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hu₁) with ⟨y₁, hy₁F, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hu₂) with ⟨y₂, hy₂F, rfl⟩
          have hyne : y₁ ≠ y₂ := fun h ↦ hne (congrArg φ h)
          rw [hφ_dist]
          calc (1 : ℝ) = (2 / r) * (r / 2) := by field_simp [hr.ne']
            _ ≤ (2 / r) * dist y₁ y₂ :=
              mul_le_mul_of_nonneg_left (hFnet y₁ hy₁F y₂ hy₂F hyne) (by positivity)
        · intro u₁ hu₁ u₂ hu₂ hne
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hu₁) with ⟨y₁, hy₁F, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hu₂) with ⟨y₂, hy₂F, rfl⟩
          have hyne : y₁ ≠ y₂ := fun h ↦ hne (congrArg φ h)
          rw [hφ_dist]
          calc (1 : ℝ) = (2 / r) * (r / 2) := by field_simp [hr.ne']
            _ < (2 / r) * dist y₁ y₂ :=
              mul_lt_mul_of_pos_left (hFnet y₁ hy₁F y₂ hy₂F hyne) (by positivity)
      have hF'_lt := euclideanSpace_rNet_card_lt_five_pow k hd F' hF'_sub hF'_net
      rw [Finset.card_image_of_injective F hφ_inj] at hF'_lt
      omega
    have hS_fin : S.Finite := by
      by_contra hinf
      obtain ⟨F, hFS, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (M + 1)
      have hle := hfin_bound F hFS
      omega
    refine ⟨hS_fin.toFinset, hfin_bound hS_fin.toFinset (by simp), ?_⟩
    have hcov := subset_biUnion_ballOfKind_of_maximal_rNet (half_pos hr) hSB hSnet hSmax
    simpa only [Set.Finite.mem_toFinset] using hcov
  have hdoub : IsGeometricallyDoubling k (EuclideanSpace ℝ (Fin d)) := hwith.isGeometricallyDoubling
  have hle : geomDoublingConst k (EuclideanSpace ℝ (Fin d)) ≤ M :=
    geomDoublingConst_le_of_isGeometricallyDoublingWith hwith
  exact ⟨hdoub, by omega⟩

private lemma euclideanSpace_not_canCover_openBall {d : ℕ} (hd : 2 ≤ d) :
    ¬ CanCoverBallWith .openBall (EuclideanSpace ℝ (Fin d)) (2 ^ d)
        (0 : EuclideanSpace ℝ (Fin d)) 2 (2 / 2) := by
  classical
  have hd1 : 1 ≤ d := by omega
  rintro ⟨F, hF_card, hF_cov⟩
  rw [show (2 : ℝ) / 2 = 1 by norm_num] at hF_cov
  let F' : Finset (EuclideanSpace ℝ (Fin d)) :=
    F.filter fun w ↦ (Metric.ball w 1 ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2).Nonempty
  have hF'_card : F'.card ≤ 2 ^ d := (Finset.card_filter_le _ _).trans hF_card
  have hF'_cov : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 ⊆ ⋃ w ∈ F', Metric.ball w 1 := by
    intro z hz
    rcases mem_iUnion₂.mp (hF_cov hz) with ⟨w, hwF, hzw⟩
    exact mem_iUnion₂.mpr ⟨w, Finset.mem_filter.mpr ⟨hwF, ⟨z, hzw, hz⟩⟩, hzw⟩
  have hF'_ne : F'.Nonempty := by
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball 0 2 := by simp
    rcases mem_iUnion₂.mp (hF'_cov h0) with ⟨w, hwF', -⟩
    exact ⟨w, hwF'⟩
  have h2d_gt_one : 1 < 2 ^ d := by
    calc 1 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  by_cases hF'_one : F'.card = 1
  · obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.mp hF'_one
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 ⊆ Metric.ball w₀ 1 := by
      intro z hz
      have hmem := hF'_cov hz
      rw [hw₀] at hmem
      simpa only [Finset.mem_singleton, iUnion_iUnion_eq_left] using hmem
    have hle := measureReal_mono hsub
      (measure_ball_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (x := w₀) (r := 1)).ne
    rw [volumeReal_ball_euclidean hd1 0 (by norm_num),
      volumeReal_ball_euclidean hd1 w₀ zero_lt_one] at hle
    have hpow_le : (2 : ℝ) ^ d ≤ 1 ^ d :=
      le_of_mul_le_mul_right hle volumeReal_unitBall_euclidean_pos
    have hpow_lt : (1 : ℝ) < (2 : ℝ) ^ d := by exact_mod_cast h2d_gt_one
    linarith [(one_pow d : (1 : ℝ) ^ d = 1)]
  · have hF'_two : 2 ≤ F'.card := by
      have hpos := Finset.card_pos.mpr hF'_ne
      omega
    have hex_inter : ∃ w₁ ∈ F', ∃ w₂ ∈ F', w₁ ≠ w₂ ∧
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 ∩
          (Metric.ball w₁ 1 ∩ Metric.ball w₂ 1)).Nonempty := by
      by_contra hdisj
      push Not at hdisj
      obtain ⟨w₀, hw₀F'⟩ := hF'_ne
      let F'' : Finset (EuclideanSpace ℝ (Fin d)) := F'.erase w₀
      have hF''_ne : F''.Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hw₀F']
        omega
      obtain ⟨w₁, hw₁F''⟩ := hF''_ne
      have hw₁F' : w₁ ∈ F' := (Finset.mem_erase.mp hw₁F'').2
      have hw₁_ne : w₁ ≠ w₀ := (Finset.mem_erase.mp hw₁F'').1
      let U : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball w₀ 1
      let V : Set (EuclideanSpace ℝ (Fin d)) := ⋃ w ∈ F'', Metric.ball w 1
      have hU_open : IsOpen U := Metric.isOpen_ball
      have hV_open : IsOpen V := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
      have hcov' : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 ⊆ U ∪ V := by
        intro z hz
        rcases mem_iUnion₂.mp (hF'_cov hz) with ⟨w, hwF', hzw⟩
        by_cases hww₀ : w = w₀
        · subst hww₀; exact Or.inl hzw
        · exact Or.inr (mem_iUnion₂.mpr ⟨w, Finset.mem_erase.mpr ⟨hww₀, hwF'⟩, hzw⟩)
      have hUV_disj : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 ∩ (U ∩ V) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro z ⟨hz2, hzu, hzv⟩
        rcases mem_iUnion₂.mp hzv with ⟨w, hwF'', hzw⟩
        have hwF' : w ∈ F' := (Finset.mem_erase.mp hwF'').2
        have hww₀ : w ≠ w₀ := (Finset.mem_erase.mp hwF'').1
        have hne : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 ∩
            (Metric.ball w₀ 1 ∩ Metric.ball w 1)).Nonempty :=
          ⟨z, hz2, hzu, hzw⟩
        exact hne.ne_empty (hdisj w₀ hw₀F' w hwF' hww₀.symm)
      have hsplit := (isPreconnected_iff_subset_of_disjoint.mp
        (isPreconnected_ball (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 2)))
        U V hU_open hV_open hcov' hUV_disj
      rcases hsplit with hsubU | hsubV
      · obtain ⟨z, hzw₁, hz2⟩ := (Finset.mem_filter.mp hw₁F').2
        have hne : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 ∩
            (Metric.ball w₀ 1 ∩ Metric.ball w₁ 1)).Nonempty :=
          ⟨z, hz2, hsubU hz2, hzw₁⟩
        exact hne.ne_empty (hdisj w₀ hw₀F' w₁ hw₁F' hw₁_ne.symm)
      · obtain ⟨z, hzw₀, hz2⟩ := (Finset.mem_filter.mp hw₀F').2
        rcases mem_iUnion₂.mp (hsubV hz2) with ⟨w, hwF'', hzw⟩
        have hwF' : w ∈ F' := (Finset.mem_erase.mp hwF'').2
        have hww₀ : w ≠ w₀ := (Finset.mem_erase.mp hwF'').1
        have hne : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 ∩
            (Metric.ball w₀ 1 ∩ Metric.ball w 1)).Nonempty :=
          ⟨z, hz2, hzw₀, hzw⟩
        exact hne.ne_empty (hdisj w₀ hw₀F' w hwF' hww₀.symm)
    obtain ⟨w₁, hw₁F', w₂, hw₂F', hw₁₂, hW_ne⟩ := hex_inter
    let A : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball w₁ 1
    let B : Set (EuclideanSpace ℝ (Fin d)) := ⋃ w ∈ F'.erase w₁, Metric.ball w 1
    have hW_open : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 ∩
        (Metric.ball w₁ 1 ∩ Metric.ball w₂ 1)) :=
      Metric.isOpen_ball.inter (Metric.isOpen_ball.inter Metric.isOpen_ball)
    have hW_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 ∩
        (Metric.ball w₁ 1 ∩ Metric.ball w₂ 1)) :=
      hW_open.measure_pos volume hW_ne
    have hW_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 ∩
        (Metric.ball w₁ 1 ∩ Metric.ball w₂ 1) ⊆ A ∩ B := fun z ⟨_, hz1, hz2⟩ ↦
      ⟨hz1, mem_iUnion₂.mpr ⟨w₂, Finset.mem_erase.mpr ⟨hw₁₂.symm, hw₂F'⟩, hz2⟩⟩
    have hAB_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real (A ∩ B) := by
      refine ENNReal.toReal_pos (hW_pos.trans_le (measure_mono hW_sub)).ne' ?_
      exact ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne
    have hB_meas : MeasurableSet B :=
      Finset.measurableSet_biUnion (F'.erase w₁) fun _ _ ↦ measurableSet_ball
    have hA_top : volume A ≠ ⊤ := measure_ball_lt_top.ne
    have hB_top : volume B ≠ ⊤ :=
      (measure_biUnion_lt_top (F'.erase w₁).finite_toSet fun _ _ ↦ measure_ball_lt_top).ne
    have hAB_union_top : volume (A ∪ B) ≠ ⊤ :=
      (measure_union_lt_top hA_top.lt_top hB_top.lt_top).ne
    have h_union_inter : (volume : Measure (EuclideanSpace ℝ (Fin d))).real (A ∪ B) +
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real (A ∩ B) =
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real A +
          (volume : Measure (EuclideanSpace ℝ (Fin d))).real B :=
      measureReal_union_add_inter hB_meas hA_top hB_top
    have hB_le : (volume : Measure (EuclideanSpace ℝ (Fin d))).real B ≤
        ∑ w ∈ F'.erase w₁,
          (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball w 1) := by
      have h_enn : volume B ≤ ∑ w ∈ F'.erase w₁, volume (Metric.ball w 1) :=
        measure_biUnion_finset_le (F'.erase w₁) (fun w ↦ Metric.ball w 1)
      have h_toReal := ENNReal.toReal_mono
        (ENNReal.sum_lt_top.mpr (fun _ _ ↦ measure_ball_lt_top)).ne h_enn
      rwa [ENNReal.toReal_sum fun _ _ ↦ measure_ball_lt_top.ne] at h_toReal
    have hcov_AB : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 ⊆ A ∪ B := by
      intro z hz
      rcases mem_iUnion₂.mp (hF'_cov hz) with ⟨w, hwF', hzw⟩
      by_cases hww₁ : w = w₁
      · subst hww₁; exact Or.inl hzw
      · exact Or.inr (mem_iUnion₂.mpr ⟨w, Finset.mem_erase.mpr ⟨hww₁, hwF'⟩, hzw⟩)
    have hsum_F' : (volume : Measure (EuclideanSpace ℝ (Fin d))).real A +
        ∑ w ∈ F'.erase w₁,
          (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball w 1) =
        (F'.card : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [Finset.add_sum_erase (s := F')
        (fun w ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball w 1)) hw₁F']
      have hconst : ∀ w ∈ F',
          (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball w 1) =
          (volume : Measure (EuclideanSpace ℝ (Fin d))).real
            (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := fun w _ ↦ by
        simp [volumeReal_ball_euclidean hd1 w zero_lt_one]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hvol_ball2_lt : (volume : Measure (EuclideanSpace ℝ (Fin d))).real
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2) <
        (F'.card : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      have hle1 : (volume : Measure (EuclideanSpace ℝ (Fin d))).real
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2) ≤
          (volume : Measure (EuclideanSpace ℝ (Fin d))).real (A ∪ B) :=
        measureReal_mono hcov_AB hAB_union_top
      linarith
    rw [volumeReal_ball_euclidean hd1 0 (by norm_num)] at hvol_ball2_lt
    have hpow_lt : (2 : ℝ) ^ d < (F'.card : ℝ) :=
      lt_of_mul_lt_mul_right hvol_ball2_lt volumeReal_unitBall_euclidean_pos.le
    have hF'_le_real : (F'.card : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hF'_card
    linarith

private lemma euclideanSpace_sphere_infinite {d : ℕ} (hd : 2 ≤ d) :
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 2).Infinite := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, i₁] at this
  let p : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦
    WithLp.toLp 2 fun i ↦
      if i = i₀ then 2 * (1 - (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2)
      else if i = i₁ then 4 * (n : ℝ) / (1 + (n : ℝ) ^ 2)
      else 0
  have hp_mem : ∀ n : ℕ, p n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 2 := fun n ↦ by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖p n‖ ^ 2 = 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase i₀).erase i₁, (p n x) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj1 : j ≠ i₁ := (Finset.mem_erase.mp hj).1
        have hj0 : j ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [p, hj0, hj1]
      rw [hrest, add_zero]
      have hpos : 0 < 1 + (n : ℝ) ^ 2 := by positivity
      simp only [p, ↓reduceIte, hi₀₁.symm]
      field_simp
      ring
    exact (sq_eq_sq₀ (norm_nonneg (p n)) (by norm_num)).mp hsq
  have hp_inj : Function.Injective p := fun m n hmn ↦ by
    have hcoord : p m i₀ = p n i₀ := congrArg (fun x ↦ x i₀) hmn
    simp only [p, ↓reduceIte] at hcoord
    have hm_pos : 0 < 1 + (m : ℝ) ^ 2 := by positivity
    have hn_pos : 0 < 1 + (n : ℝ) ^ 2 := by positivity
    have hcross : 2 * (1 - (m : ℝ) ^ 2) * (1 + (n : ℝ) ^ 2) =
        2 * (1 - (n : ℝ) ^ 2) * (1 + (m : ℝ) ^ 2) := by
      field_simp at hcoord
      linarith
    have hsq_eq : (m : ℝ) ^ 2 = (n : ℝ) ^ 2 := by linarith
    have hcast_eq : (m : ℝ) = (n : ℝ) :=
      (sq_eq_sq₀ (Nat.cast_nonneg m) (Nat.cast_nonneg n)).mp hsq_eq
    exact Nat.cast_injective hcast_eq
  exact Set.infinite_of_injective_forall_mem hp_inj hp_mem

private lemma euclideanSpace_not_canCover_closedBall {d : ℕ} (hd : 2 ≤ d) :
    ¬ CanCoverBallWith .closedBall (EuclideanSpace ℝ (Fin d)) (2 ^ d)
        (0 : EuclideanSpace ℝ (Fin d)) 2 (2 / 2) := by
  have hd1 : 1 ≤ d := by omega
  rintro ⟨F, hF_card, hF_cov⟩
  rw [show (2 : ℝ) / 2 = 1 by norm_num] at hF_cov
  have hdisj_sum : ∀ w ∈ F,
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall w 1) =
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real
            (Metric.closedBall w 1 ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) +
          (volume : Measure (EuclideanSpace ℝ (Fin d))).real
            (Metric.closedBall w 1 \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) := by
    intro w _
    have h := measureReal_inter_add_sdiff (s := Metric.closedBall w 1)
      (t := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2)
      Metric.isClosed_closedBall.measurableSet
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (measure_closedBall_lt_top (x := w) (r := 1)).ne
    exact h.symm
  have hcov_inter : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2 ⊆
      ⋃ w ∈ F, (Metric.closedBall w 1 ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) := by
    intro z hz
    rcases mem_iUnion₂.mp (hF_cov hz) with ⟨w, hwF, hzw⟩
    exact mem_iUnion₂.mpr ⟨w, hwF, hzw, hz⟩
  have hvol_le : (volume : Measure (EuclideanSpace ℝ (Fin d))).real
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) ≤
      ∑ w ∈ F, (volume : Measure (EuclideanSpace ℝ (Fin d))).real
        (Metric.closedBall w 1 ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) := by
    have h_enn : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) ≤
        ∑ w ∈ F, volume
          (Metric.closedBall w 1 ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) :=
      (measure_mono hcov_inter).trans (measure_biUnion_finset_le F _)
    have hfin : ∀ w ∈ F,
        volume (Metric.closedBall w 1 ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) ≠ ⊤ :=
      fun w _ ↦ ((measure_mono Set.inter_subset_left).trans_lt measure_closedBall_lt_top).ne
    have htoReal := ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun w hw ↦ (hfin w hw).lt_top).ne
      h_enn
    rwa [ENNReal.toReal_sum hfin] at htoReal
  have hsum_eq :
      ∑ w ∈ F, (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall w 1) =
      (F.card : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    have hconst : ∀ w ∈ F,
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall w 1) =
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := fun w _ ↦ by
      simpa using volumeReal_closedBall_euclidean hd1 w zero_le_one
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hdiff_sum_le : ∑ w ∈ F, (volume : Measure (EuclideanSpace ℝ (Fin d))).real
      (Metric.closedBall w 1 \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) ≤ 0 := by
    have hsplit_sum :
        ∑ w ∈ F, (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall w 1) =
          (∑ w ∈ F, (volume : Measure (EuclideanSpace ℝ (Fin d))).real
            (Metric.closedBall w 1 ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2)) +
          ∑ w ∈ F, (volume : Measure (EuclideanSpace ℝ (Fin d))).real
            (Metric.closedBall w 1 \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hdisj_sum
    have hF_le : (F.card : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hF_card
    have hball2_eq : (volume : Measure (EuclideanSpace ℝ (Fin d))).real
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) =
        (2 : ℝ) ^ d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      volumeReal_closedBall_euclidean hd1 0 (by norm_num)
    have hle_prod : (F.card : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
        (2 : ℝ) ^ d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      mul_le_mul_of_nonneg_right hF_le volumeReal_unitBall_euclidean_pos.le
    linarith
  have hdiff_zero : ∀ w ∈ F,
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real
        (Metric.closedBall w 1 \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) = 0 := by
    have h_eq0 : ∑ w ∈ F, (volume : Measure (EuclideanSpace ℝ (Fin d))).real
        (Metric.closedBall w 1 \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) = 0 :=
      le_antisymm hdiff_sum_le (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ measureReal_nonneg).mp h_eq0
  have hw_norm_le : ∀ w ∈ F, ‖w‖ ≤ 1 := fun w hwF ↦ by
    have hopen_zero : volume
        (Metric.ball w 1 \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) = 0 := by
      have hfin_diff : volume
          (Metric.closedBall w 1 \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) ≠ ⊤ :=
        ((measure_mono Set.sdiff_subset).trans_lt
          (measure_closedBall_lt_top (x := w) (r := 1))).ne
      have h_enn_zero : volume
          (Metric.closedBall w 1 \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).mp (hdiff_zero w hwF)).resolve_right hfin_diff
      exact measure_mono_null (Set.sdiff_subset_sdiff_left Metric.ball_subset_closedBall) h_enn_zero
    have hopen_empty :
        Metric.ball w 1 \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2 = ∅ := by
      by_contra hne
      have hne' : (Metric.ball w 1 \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hne
      have hpos := (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).measure_pos volume hne'
      exact hpos.ne' hopen_zero
    have hsub : Metric.ball w 1 ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2 :=
      Set.sdiff_eq_empty.mp hopen_empty
    by_contra hgt
    push Not at hgt
    let δ : ℝ := 1 - min (1 / 2 : ℝ) ((‖w‖ - 1) / 2)
    have hδ_pos : 0 < δ := by
      have hmin_le : min (1 / 2 : ℝ) ((‖w‖ - 1) / 2) ≤ 1 / 2 := min_le_left _ _
      linarith
    have hδ_lt : δ < 1 := by
      have hmin_pos : 0 < min (1 / 2 : ℝ) ((‖w‖ - 1) / 2) := lt_min (by norm_num) (by linarith)
      linarith
    have hnorm_gt2 : 2 < ‖w‖ + δ := by
      have hmin_le : min (1 / 2 : ℝ) ((‖w‖ - 1) / 2) ≤ (‖w‖ - 1) / 2 := min_le_right _ _
      linarith
    let y : EuclideanSpace ℝ (Fin d) := (1 + δ / ‖w‖) • w
    have hy_ball : y ∈ Metric.ball w 1 := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hy_sub : y - w = (δ / ‖w‖) • w := by
        dsimp only [y]
        rw [add_smul, one_smul, add_sub_cancel_left]
      rw [hy_sub, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (by linarith)]
      exact hδ_lt
    have hy_cl := hsub hy_ball
    rw [Metric.mem_closedBall, dist_zero_right] at hy_cl
    have hy_norm : ‖y‖ = ‖w‖ + δ := by
      dsimp only [y]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
        div_mul_cancel₀ _ (by linarith)]
    linarith
  have hsphere_sub : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 2 ⊆
      ((fun w ↦ (2 : ℝ) • w) '' (F : Set (EuclideanSpace ℝ (Fin d)))) := by
    intro z hz
    have hz_cl : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2 :=
      Metric.sphere_subset_closedBall hz
    rcases mem_iUnion₂.mp (hF_cov hz_cl) with ⟨w, hwF, hzw⟩
    simp only [ballOfKind_closedBall, Metric.mem_closedBall, dist_eq_norm] at hzw
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hw_le := hw_norm_le w hwF
    have hsq : ‖z - (2 : ℝ) • w‖ ^ 2 = 2 * ‖z - w‖ ^ 2 + 2 * ‖w‖ ^ 2 - ‖z‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_ofNat]
      ring
    have hsq_le : ‖z - (2 : ℝ) • w‖ ^ 2 ≤ 0 := by
      rw [hsq, hz]
      nlinarith [norm_nonneg (z - w), norm_nonneg w]
    have hzero : ‖z - (2 : ℝ) • w‖ = 0 :=
      le_antisymm (by nlinarith [sq_nonneg ‖z - (2 : ℝ) • w‖]) (norm_nonneg _)
    have heq : (2 : ℝ) • w = z := (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm
    exact ⟨w, Finset.mem_coe.mpr hwF, heq⟩
  have hsphere_fin : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 2).Finite :=
    (F.finite_toSet.image _).subset hsphere_sub
  exact (euclideanSpace_sphere_infinite hd) hsphere_fin

/-- For every `d ≥ 2` and every ball kind `k`, `EuclideanSpace ℝ (Fin d)` is geometrically
doubling with `2 ^ d < geomDoublingConst k (EuclideanSpace ℝ (Fin d)) < 5 ^ d`. -/
theorem euclideanSpace_geomDoubling_bounds (k : BallKind) {d : ℕ} (hd : 2 ≤ d) :
    IsGeometricallyDoubling k (EuclideanSpace ℝ (Fin d)) ∧
      2 ^ d < geomDoublingConst k (EuclideanSpace ℝ (Fin d)) ∧
      geomDoublingConst k (EuclideanSpace ℝ (Fin d)) < 5 ^ d := by
  obtain ⟨hdoub, hlt5⟩ := euclideanSpace_isGeometricallyDoubling_and_lt_five_pow k hd
  have hgt2 : 2 ^ d < geomDoublingConst k (EuclideanSpace ℝ (Fin d)) := by
    refine lt_geomDoublingConst_of_not_canCover hdoub
      (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 2) (by norm_num) ?_
    cases k
    · exact euclideanSpace_not_canCover_openBall hd
    · exact euclideanSpace_not_canCover_closedBall hd
  exact ⟨hdoub, hgt2, hlt5⟩

end EuclideanSpaceBounds

/-! ### 4. The `ℓ^∞` Norm on `ℝ^d`: `D^{cl} = 2^d` and `D^{o} = 3^d` -/

section PiRealLInf

private lemma fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩
  by_cases h0 : v = 0
  · exact Or.inl (Fin.ext h0)
  · exact Or.inr (Fin.ext_iff.mpr (by change v = 1; omega))

private lemma fin_three_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  rcases x with ⟨v, hv⟩
  by_cases h0 : v = 0
  · exact Or.inl (Fin.ext h0)
  · by_cases h1 : v = 1
    · exact Or.inr (Or.inl (Fin.ext_iff.mpr (by change v = 1; exact h1)))
    · exact Or.inr (Or.inr (Fin.ext_iff.mpr (by change v = 2; omega)))

/-- For every `d : ℕ`, `(Fin d → ℝ)` with the `ℓ^∞` metric is geometrically doubling for closed
balls with exact constant `2 ^ d`. -/
theorem pi_real_closedBall_geomDoublingConst (d : ℕ) :
    IsGeometricallyDoubling .closedBall (Fin d → ℝ) ∧
      geomDoublingConst .closedBall (Fin d → ℝ) = 2 ^ d := by
  have hwith : IsGeometricallyDoublingWith .closedBall (Fin d → ℝ) (2 ^ d) := by
    refine ⟨pow_pos (by norm_num) d, fun x r hr ↦ ?_⟩
    let center : (Fin d → Fin 2) → (Fin d → ℝ) := fun σ i ↦
      if σ i = 0 then x i - r / 2 else x i + r / 2
    refine ⟨Finset.univ.image center, ?_, fun z hz ↦ ?_⟩
    · calc (Finset.univ.image center).card
        _ ≤ (Finset.univ : Finset (Fin d → Fin 2)).card := Finset.card_image_le
        _ = 2 ^ d := by simp
    · simp only [ballOfKind_closedBall, Metric.mem_closedBall, dist_pi_le_iff hr.le,
        Real.dist_eq, abs_le] at hz
      let σ : Fin d → Fin 2 := fun i ↦ if z i ≤ x i then 0 else 1
      refine mem_iUnion₂.mpr ⟨center σ, Finset.mem_image_of_mem _ (Finset.mem_univ σ), ?_⟩
      simp only [ballOfKind_closedBall, Metric.mem_closedBall,
        dist_pi_le_iff (half_pos hr).le, Real.dist_eq, abs_le]
      intro i
      by_cases hzx : z i ≤ x i
      · simp only [center, σ, hzx, ↓reduceIte]
        constructor <;> linarith [(hz i).1, (hz i).2]
      · simp only [center, σ, hzx, ↓reduceIte, one_ne_zero]
        constructor <;> linarith [(hz i).1, (hz i).2]
  have hdoub : IsGeometricallyDoubling .closedBall (Fin d → ℝ) := hwith.isGeometricallyDoubling
  have hle : geomDoublingConst .closedBall (Fin d → ℝ) ≤ 2 ^ d :=
    geomDoublingConst_le_of_isGeometricallyDoublingWith hwith
  let corner : (Fin d → Fin 2) → (Fin d → ℝ) := fun σ i ↦ if σ i = 0 then -1 else 1
  have hcorner_inj : Function.Injective corner := fun σ₁ σ₂ heq ↦ by
    ext i
    have hi := congrFun heq i
    dsimp only [corner] at hi
    rcases fin_two_cases (σ₁ i) with h1 | h1 <;>
      rcases fin_two_cases (σ₂ i) with h2 | h2
    · rw [h1, h2]
    · simp only [h1, h2, ↓reduceIte, one_ne_zero] at hi
      norm_num at hi
    · simp only [h1, h2, ↓reduceIte, one_ne_zero] at hi
      norm_num at hi
    · rw [h1, h2]
  let S : Finset (Fin d → ℝ) := Finset.univ.image corner
  have hS_sub : (S : Set (Fin d → ℝ)) ⊆ ballOfKind .closedBall (0 : Fin d → ℝ) 1 := by
    intro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨σ, -, rfl⟩
    simp only [ballOfKind_closedBall, Metric.mem_closedBall, dist_pi_le_iff zero_le_one,
      Pi.zero_apply, Real.dist_eq, sub_zero]
    intro i
    dsimp only [corner]
    split_ifs <;> norm_num
  have hS_net : IsRNetOfKind .closedBall (1 : ℝ) (S : Set (Fin d → ℝ)) := by
    intro y₁ hy₁ y₂ hy₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₁) with ⟨σ₁, -, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₂) with ⟨σ₂, -, rfl⟩
    have hσ : σ₁ ≠ σ₂ := fun h ↦ hne (congrArg corner h)
    obtain ⟨i, hi⟩ : ∃ i : Fin d, σ₁ i ≠ σ₂ i := by
      by_contra hnot
      push Not at hnot
      exact hσ (funext hnot)
    have h12 : (1 : ℝ) < dist (corner σ₁ i) (corner σ₂ i) := by
      dsimp only [corner]
      rw [Real.dist_eq]
      rcases fin_two_cases (σ₁ i) with h1 | h1 <;>
        rcases fin_two_cases (σ₂ i) with h2 | h2
      · exact False.elim (hi (h1.trans h2.symm))
      · simp only [h1, h2, ↓reduceIte, one_ne_zero]; norm_num
      · simp only [h1, h2, ↓reduceIte, one_ne_zero]; norm_num
      · exact False.elim (hi (h1.trans h2.symm))
    exact lt_of_lt_of_le h12 (dist_le_pi_dist (corner σ₁) (corner σ₂) i)
  have hS_card : S.card = 2 ^ d := by
    rw [Finset.card_image_of_injective Finset.univ hcorner_inj]
    simp
  have hcard_le : (2 ^ d : ℕ∞) ≤ geomDoublingConst .closedBall (Fin d → ℝ) := by
    have h1 := finset_card_le_maxRNetCard (k := .closedBall) (t := 1) (x := (0 : Fin d → ℝ))
      zero_lt_one (by simpa only [one_mul] using hS_sub) hS_net
    rw [hS_card] at h1
    exact h1.trans (maxRNetCard_one_le_geomDoublingConst .closedBall hdoub)
  have hge : 2 ^ d ≤ geomDoublingConst .closedBall (Fin d → ℝ) := Nat.cast_le.mp hcard_le
  exact ⟨hdoub, le_antisymm hle hge⟩

/-- For every `d : ℕ`, `(Fin d → ℝ)` with the `ℓ^∞` metric is geometrically doubling for open
balls with exact constant `3 ^ d`. -/
theorem pi_real_openBall_geomDoublingConst (d : ℕ) :
    IsGeometricallyDoubling .openBall (Fin d → ℝ) ∧
      geomDoublingConst .openBall (Fin d → ℝ) = 3 ^ d := by
  classical
  have hwith : IsGeometricallyDoublingWith .openBall (Fin d → ℝ) (3 ^ d) := by
    refine ⟨pow_pos (by norm_num) d, fun x r hr ↦ ?_⟩
    let center : (Fin d → Fin 3) → (Fin d → ℝ) := fun σ i ↦
      if σ i = 0 then x i - r / 2 else if σ i = 1 then x i else x i + r / 2
    refine ⟨Finset.univ.image center, ?_, fun z hz ↦ ?_⟩
    · calc (Finset.univ.image center).card
        _ ≤ (Finset.univ : Finset (Fin d → Fin 3)).card := Finset.card_image_le
        _ = 3 ^ d := by simp
    · simp only [ballOfKind_openBall, Metric.mem_ball, dist_pi_lt_iff hr,
        Real.dist_eq, abs_lt] at hz
      let σ : Fin d → Fin 3 := fun i ↦ if z i < x i then 0 else if z i = x i then 1 else 2
      refine mem_iUnion₂.mpr ⟨center σ, Finset.mem_image_of_mem _ (Finset.mem_univ σ), ?_⟩
      simp only [ballOfKind_openBall, Metric.mem_ball, dist_pi_lt_iff (half_pos hr),
        Real.dist_eq, abs_lt]
      intro i
      rcases lt_trichotomy (z i) (x i) with hlt | heq | hgt
      · simp only [center, σ, hlt, ↓reduceIte]
        constructor <;> linarith [(hz i).1, (hz i).2]
      · simp only [center, σ, heq, lt_irrefl, ↓reduceIte, one_ne_zero, sub_self, neg_lt_zero]
        exact ⟨half_pos hr, half_pos hr⟩
      · have hnlt : ¬ z i < x i := not_lt.mpr hgt.le
        have hne : z i ≠ x i := hgt.ne'
        simp only [center, σ, hnlt, hne, ↓reduceIte, show (2 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 1 by decide]
        constructor <;> linarith [(hz i).1, (hz i).2]
  have hdoub : IsGeometricallyDoubling .openBall (Fin d → ℝ) := hwith.isGeometricallyDoubling
  have hle : geomDoublingConst .openBall (Fin d → ℝ) ≤ 3 ^ d :=
    geomDoublingConst_le_of_isGeometricallyDoublingWith hwith
  have hnot : ¬ CanCoverBallWith .openBall (Fin d → ℝ) (3 ^ d - 1)
      (0 : Fin d → ℝ) 1 (1 / 2) := by
    rintro ⟨F, hF_card, hF_cov⟩
    let gapL : (Fin d → ℝ) → Fin d → ℝ := fun w i ↦
      if -1 < w i - 1 / 2 then (w i - 1 / 2) - (-1) else 1 / 2
    let gapR : (Fin d → ℝ) → Fin d → ℝ := fun w i ↦
      if w i + 1 / 2 < 1 then 1 - (w i + 1 / 2) else 1 / 2
    have hgapL_pos : ∀ w i, 0 < gapL w i := fun w i ↦ by
      dsimp only [gapL]
      split_ifs with h <;> linarith
    have hgapR_pos : ∀ w i, 0 < gapR w i := fun w i ↦ by
      dsimp only [gapR]
      split_ifs with h <;> linarith
    let gapMin : (Fin d → ℝ) × Fin d → ℝ := fun p ↦ min (gapL p.1 p.2) (gapR p.1 p.2)
    let gaps : Finset ℝ := insert (1 / 2 : ℝ) ((F ×ˢ (Finset.univ : Finset (Fin d))).image gapMin)
    have hgaps_ne : gaps.Nonempty := ⟨1 / 2, Finset.mem_insert_self _ _⟩
    let δ : ℝ := gaps.min' hgaps_ne
    have hδ_pos : 0 < δ := by
      refine (Finset.lt_min'_iff gaps hgaps_ne).mpr fun a ha ↦ ?_
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · norm_num
      · rcases Finset.mem_image.mp ha' with ⟨⟨w, i⟩, -, rfl⟩
        exact lt_min (hgapL_pos w i) (hgapR_pos w i)
    have hδ_le_half : δ ≤ 1 / 2 := Finset.min'_le gaps (1 / 2) (Finset.mem_insert_self _ _)
    have hδ_le_gapL : ∀ w ∈ F, ∀ i : Fin d, δ ≤ gapL w i := fun w hwF i ↦ by
      have hmem : gapMin (w, i) ∈ gaps := Finset.mem_insert_of_mem <|
        Finset.mem_image_of_mem gapMin (Finset.mem_product.mpr ⟨hwF, Finset.mem_univ i⟩)
      exact (Finset.min'_le gaps _ hmem).trans (min_le_left _ _)
    have hδ_le_gapR : ∀ w ∈ F, ∀ i : Fin d, δ ≤ gapR w i := fun w hwF i ↦ by
      have hmem : gapMin (w, i) ∈ gaps := Finset.mem_insert_of_mem <|
        Finset.mem_image_of_mem gapMin (Finset.mem_product.mpr ⟨hwF, Finset.mem_univ i⟩)
      exact (Finset.min'_le gaps _ hmem).trans (min_le_right _ _)
    let coord : Fin 3 → ℝ := fun j ↦
      if j = 0 then -1 + δ / 2 else if j = 1 then 0 else 1 - δ / 2
    have hcoord0 : coord 0 = -1 + δ / 2 := by simp [coord]
    have hcoord1 : coord 1 = 0 := by simp [coord]
    have hcoord2 : coord 2 = 1 - δ / 2 := by simp [coord]
    let p : (Fin d → Fin 3) → (Fin d → ℝ) := fun σ i ↦ coord (σ i)
    have hp_mem : ∀ σ : Fin d → Fin 3, p σ ∈ ballOfKind .openBall (0 : Fin d → ℝ) 1 := by
      intro σ
      simp only [ballOfKind_openBall, Metric.mem_ball, dist_pi_lt_iff zero_lt_one,
        Pi.zero_apply, Real.dist_eq, sub_zero, abs_lt]
      intro i
      dsimp only [p, coord]
      split_ifs <;> constructor <;> linarith
    have hchoose : ∀ σ : Fin d → Fin 3,
        ∃ w, w ∈ F ∧ p σ ∈ ballOfKind .openBall w (1 / 2) := fun σ ↦ by
      simpa only [mem_iUnion, exists_prop] using hF_cov (hp_mem σ)
    let f : (Fin d → Fin 3) → (Fin d → ℝ) := fun σ ↦ (hchoose σ).choose
    have hf_inj : Function.Injective f := fun σ₁ σ₂ heq ↦ by
      let w : Fin d → ℝ := f σ₁
      have hwF : w ∈ F := (hchoose σ₁).choose_spec.1
      have h1 : p σ₁ ∈ ballOfKind .openBall w (1 / 2) := (hchoose σ₁).choose_spec.2
      have h2 : p σ₂ ∈ ballOfKind .openBall w (1 / 2) := by
        dsimp only [w]
        rw [heq]
        exact (hchoose σ₂).choose_spec.2
      simp only [ballOfKind_openBall, Metric.mem_ball,
        dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2), Real.dist_eq, abs_lt] at h1 h2
      ext i
      have h1i := h1 i
      have h2i := h2 i
      have hL := hδ_le_gapL w hwF i
      have hR := hδ_le_gapR w hwF i
      have hno01 : ∀ a b : Fin 3,
          w i - 1 / 2 < coord a → coord a < w i + 1 / 2 →
          w i - 1 / 2 < coord b → coord b < w i + 1 / 2 →
          a = 0 → b = 1 → False := by
        rintro a b ha1 ha2 hb1 hb2 rfl rfl
        rw [hcoord0] at ha1 ha2
        rw [hcoord1] at hb1 hb2
        have hw_gt : -1 < w i - 1 / 2 := by linarith
        have hgapL_eq : gapL w i = (w i - 1 / 2) - (-1) := by
          dsimp only [gapL]
          split_ifs
          rfl
        rw [hgapL_eq] at hL
        linarith
      have hno21 : ∀ a b : Fin 3,
          w i - 1 / 2 < coord a → coord a < w i + 1 / 2 →
          w i - 1 / 2 < coord b → coord b < w i + 1 / 2 →
          a = 2 → b = 1 → False := by
        rintro a b ha1 ha2 hb1 hb2 rfl rfl
        rw [hcoord2] at ha1 ha2
        rw [hcoord1] at hb1 hb2
        have hw_lt : w i + 1 / 2 < 1 := by linarith
        have hgapR_eq : gapR w i = 1 - (w i + 1 / 2) := by
          dsimp only [gapR]
          split_ifs
          rfl
        rw [hgapR_eq] at hR
        linarith
      have hno02 : ∀ a b : Fin 3,
          w i - 1 / 2 < coord a → coord a < w i + 1 / 2 →
          w i - 1 / 2 < coord b → coord b < w i + 1 / 2 →
          a = 0 → b = 2 → False := by
        rintro a b ha1 ha2 hb1 hb2 rfl rfl
        rw [hcoord0] at ha1 ha2
        rw [hcoord2] at hb1 hb2
        linarith
      have h1_lt : w i - 1 / 2 < coord (σ₁ i) ∧ coord (σ₁ i) < w i + 1 / 2 :=
        ⟨by linarith [h1i.1], by linarith [h1i.2]⟩
      have h2_lt : w i - 1 / 2 < coord (σ₂ i) ∧ coord (σ₂ i) < w i + 1 / 2 :=
        ⟨by linarith [h2i.1], by linarith [h2i.2]⟩
      rcases fin_three_cases (σ₁ i) with ha | ha | ha <;>
        rcases fin_three_cases (σ₂ i) with hb | hb | hb
      · rw [ha, hb]
      · exact False.elim (hno01 (σ₁ i) (σ₂ i) h1_lt.1 h1_lt.2 h2_lt.1 h2_lt.2 ha hb)
      · exact False.elim (hno02 (σ₁ i) (σ₂ i) h1_lt.1 h1_lt.2 h2_lt.1 h2_lt.2 ha hb)
      · exact False.elim (hno01 (σ₂ i) (σ₁ i) h2_lt.1 h2_lt.2 h1_lt.1 h1_lt.2 hb ha)
      · rw [ha, hb]
      · exact False.elim (hno21 (σ₂ i) (σ₁ i) h2_lt.1 h2_lt.2 h1_lt.1 h1_lt.2 hb ha)
      · exact False.elim (hno02 (σ₂ i) (σ₁ i) h2_lt.1 h2_lt.2 h1_lt.1 h1_lt.2 hb ha)
      · exact False.elim (hno21 (σ₁ i) (σ₂ i) h1_lt.1 h1_lt.2 h2_lt.1 h2_lt.2 ha hb)
      · rw [ha, hb]
    have hcard_le : (Finset.univ : Finset (Fin d → Fin 3)).card ≤ F.card :=
      Finset.card_le_card_of_injOn f (fun σ _ ↦ (hchoose σ).choose_spec.1)
        (fun σ₁ _ σ₂ _ h ↦ hf_inj h)
    have huniv : (Finset.univ : Finset (Fin d → Fin 3)).card = 3 ^ d := by simp
    have h3_pos : 0 < 3 ^ d := pow_pos (by norm_num) d
    omega
  have hge : 3 ^ d ≤ geomDoublingConst .openBall (Fin d → ℝ) := by
    have hlt := lt_geomDoublingConst_of_not_canCover hdoub zero_lt_one hnot
    have h3_pos : 0 < 3 ^ d := pow_pos (by norm_num) d
    omega
  exact ⟨hdoub, le_antisymm hle hge⟩

end PiRealLInf

/-! ### 5. Joint Intended-Domain Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuity

/-- Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` equipped with Lebesgue
measure `volume`: `volume` is `τ`-additive, finite on bounded sets, and nonzero;
`EuclideanSpace ℝ (Fin 2)` is geometrically doubling with `4 < geomDoublingConst k < 25`; and for
all `t > 1` and `s > 0`, `conjugateFn k volume t s ∈ L^∞(volume)` and `modifiedAverageCLM` is
bounded on `L^1(volume)` with operator norm at most
`(geomDoublingConst k (EuclideanSpace ℝ (Fin 2))) ^ ⌈log_2 (2t)⌉`. -/
theorem intendedDomain_nonvacuous_euclidean_fin_two (k : BallKind) {t s : ℝ} (ht : 1 < t)
    (hs : 0 < s) :
    IsTauAdditive (volume : Measure (EuclideanSpace ℝ (Fin 2))) ∧
      IsFiniteMeasureOnBounded (volume : Measure (EuclideanSpace ℝ (Fin 2))) ∧
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) ≠ 0 ∧
      IsGeometricallyDoubling k (EuclideanSpace ℝ (Fin 2)) ∧
      4 < geomDoublingConst k (EuclideanSpace ℝ (Fin 2)) ∧
      geomDoublingConst k (EuclideanSpace ℝ (Fin 2)) < 25 ∧
      ∃ ha : eLpNormEssSup
          (conjugateFn k (volume : Measure (EuclideanSpace ℝ (Fin 2))) t s) volume < ⊤,
        ‖modifiedAverageCLM k (volume : Measure (EuclideanSpace ℝ (Fin 2))) t s
            hs ha‖ ≤
          (maxRNetCard k (EuclideanSpace ℝ (Fin 2)) t : ℝ≥0∞).toReal ∧
        (maxRNetCard k (EuclideanSpace ℝ (Fin 2)) t : ℝ≥0∞).toReal ≤
          (geomDoublingConst k (EuclideanSpace ℝ (Fin 2)) : ℝ) ^
            Nat.ceil (Real.logb 2 (2 * t)) := by
  have htau : IsTauAdditive (volume : Measure (EuclideanSpace ℝ (Fin 2))) := inferInstance
  have hfin : IsFiniteMeasureOnBounded (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    inferInstance
  have hvol_ne : (volume : Measure (EuclideanSpace ℝ (Fin 2))) ≠ 0 := by
    intro h0
    have hpos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
    rw [h0] at hpos
    exact (lt_irrefl (0 : ℝ≥0∞)) hpos
  obtain ⟨hdoub, hgt4, hlt25⟩ := euclideanSpace_geomDoubling_bounds k (by norm_num : 2 ≤ 2)
  norm_num at hgt4 hlt25
  obtain ⟨hmax_le, hrest⟩ := geomdoubling_one_imp_two k hdoub ht
  obtain ⟨hess_le, -, hop⟩ := hrest (volume : Measure (EuclideanSpace ℝ (Fin 2))) hs
  have hmax_lt : maxRNetCard k (EuclideanSpace ℝ (Fin 2)) t < ⊤ :=
    hmax_le.trans_lt (ENat.natCast_lt_top _)
  have ha : eLpNormEssSup
      (conjugateFn k (volume : Measure (EuclideanSpace ℝ (Fin 2))) t s) volume < ⊤ :=
    hess_le.trans_lt (by simpa only [ENat.toENNReal_lt_top] using hmax_lt)
  exact ⟨htau, hfin, hvol_ne, hdoub, hgt4, hlt25, ⟨ha, hop ha⟩⟩

end NonVacuity

end Papers.arxiv_2403_10445
