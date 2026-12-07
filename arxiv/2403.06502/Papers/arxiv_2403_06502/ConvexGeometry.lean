module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kananart Kuwaranancharoen, Lei Xin, Shreyas
   Sundaram, "Scalable Distributed Optimization of Multi-Dimensional Functions Despite Byzantine
   Adversaries", arXiv:2403.06502 (v2), https://arxiv.org/abs/2403.06502v2, DOI:
   https://doi.org/10.1109/TSIPN.2024.3379844. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2403_06502.Defs
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Convex Cone Angle Bounds, Coercive Sublevel Sets, and Subgradient Sensitivity

This module formalizes the Euclidean ball cone angle extremum, coercivity and boundedness of
convex sublevel sets under bounded minimizer sets, Lipschitz continuity under bounded
subgradients, and the subgradient angle bound outside sublevel sets for Kuwaranancharoen, Xin, and
Sundaram, *Scalable Distributed Optimization of Multi-Dimensional Functions Despite Byzantine
Adversaries* (`arXiv:2403.06502v2`).

## Main declarations

- `Papers.arxiv_2403_06502.angle_sub_le_arcsin_of_notMem_closedBall`,
  `Papers.arxiv_2403_06502.isGreatest_angle_sub_closedBall`,
  `Papers.arxiv_2403_06502.sSup_angle_sub_closedBall_eq_arcsin`: upper bound on
  `∠(x - y, x - x̂)` for `y ∈ B(x̂, R)` and `x ∉ B(x̂, R)` in any dimension `d`, together with
  attainment of `arcsin(R / ‖x - x̂‖)` for `d ≥ 2`.
- `Papers.arxiv_2403_06502.max_angle_dim_one_counterexample`: one-dimensional counterexample
  showing that for `d = 1`, `sup_{y ∈ B(x̂, R)} ∠(x - y, x - x̂) = 0 ≠ arcsin(R / ‖x - x̂‖)`
  whenever `R > 0`.
- `Papers.arxiv_2403_06502.sublevelSet`, `Papers.arxiv_2403_06502.IsSublevelRadius`,
  `Papers.arxiv_2403_06502.sublevelRadius`: `ε`-sublevel sets `𝒞_i(ε)` and enclosing ball
  radii `δ_i(ε) > 0`.
- `Papers.arxiv_2403_06502.IsSubgradAngleBound`,
  `Papers.arxiv_2403_06502.subgradAngleBound`,
  `Papers.arxiv_2403_06502.subgrad_angle_le_arccos`,
  `Papers.arxiv_2403_06502.exists_subgrad_angle_bound`,
  `Papers.arxiv_2403_06502.isSubgradAngleBound_subgradAngleBound`: upper bounds
  `θ_i(ε) ∈ [0, π / 2)` on the angle `∠(-g, x_i^* - x)` outside `𝒞_i(ε)`.

## Source correspondence

- `contents/sec-supp_lemma.tex`: `lem: max_angle`.
- `contents/sec-result.tex`: `\eqref{def: sublevel_set}`, `\eqref{def: delta_i}`, and
  `prop: grad angle` (`\eqref{def: theta_i}`).
- `contents/sec-supp_proof_grad.tex`: proof of `prop: grad angle`, including the secant slope
  lower bound `\eqref{eqn: lb slope}` and `arccos(ε / (L δ_i(ε)))` formula.

## Formalization Notes

- `lem: max_angle` (`contents/sec-supp_lemma.tex:5-22`) states equality
  `max_{y ∈ B(x̂, R)} ∠(x - y, x - x̂) = arcsin(R / ‖x - x̂‖)` without requiring `d ≥ 2` (its
  proof takes a 2D plane through `x̂` and `x`). The upper bound holds for all `d : ℕ`, while
  equality requires `d ≥ 2` (`max_angle_dim_one_counterexample`).
-/

public section

namespace Papers.arxiv_2403_06502

/-! ### Euclidean ball cone angle extremum -/

section BallConeAngle

private lemma exists_unit_orthogonal {d : ℕ} (hd : 2 ≤ d) (u : EuclideanSpace ℝ (Fin d)) :
    ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧ inner ℝ v u = 0 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₁ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 i₀
  have he₁_norm : ‖e₁‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 i₁
  have he₀₁ : inner ℝ e₀ e₁ = 0 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).2 hne
  by_cases hzero : u.ofLp i₀ = 0 ∧ u.ofLp i₁ = 0
  · refine ⟨e₀, he₀_norm, ?_⟩
    rw [EuclideanSpace.inner_single_left]
    simp [hzero.1]
  · have hpos_sq : 0 < (u.ofLp i₁) ^ 2 + (u.ofLp i₀) ^ 2 := by
      rcases not_and_or.mp hzero with h0 | h1
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h0)
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
    let w : EuclideanSpace ℝ (Fin d) := (-u.ofLp i₁) • e₀ + (u.ofLp i₀) • e₁
    have hw_orth : inner ℝ w u = 0 := by
      simp only [w, inner_add_left, real_inner_smul_left, e₀, e₁,
        EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul]
      ring
    have hw_sq : ‖w‖ ^ 2 = (u.ofLp i₁) ^ 2 + (u.ofLp i₀) ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, he₀_norm, he₁_norm, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right, he₀₁]
      ring
    have hw_pos : 0 < ‖w‖ := by nlinarith [norm_nonneg w]
    refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    · rw [real_inner_smul_left, hw_orth, mul_zero]

/-- For any point `x` strictly outside the closed ball `B(x̂, R)` (`R ≥ 0`) and any `y ∈ B(x̂, R)`,
the angle between `x - y` and `x - x̂` is bounded above by `arcsin(R / ‖x - x̂‖)`. -/
theorem angle_sub_le_arcsin_of_notMem_closedBall {d : ℕ}
    {xHat x y : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 ≤ R)
    (hx : x ∉ Metric.closedBall xHat R) (hy : y ∈ Metric.closedBall xHat R) :
    InnerProductGeometry.angle (x - y) (x - xHat) ≤ Real.arcsin (R / ‖x - xHat‖) := by
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  set u := x - xHat
  set w := y - xHat
  rw [show x - y = u - w by simp [u, w]]
  set a := ‖u‖
  set b := ‖w‖
  have ha_pos : 0 < a := lt_of_le_of_lt hR hx
  have huw_pos : 0 < ‖u - w‖ := by linarith [norm_sub_norm_le u w]
  set s := inner ℝ w u
  have hs_le : s ≤ a * b := by simpa [a, b, s, mul_comm] using real_inner_le_norm w u
  have has_pos : 0 < a ^ 2 - s := by nlinarith [norm_nonneg w]
  have hinner_uw : inner ℝ (u - w) u = a ^ 2 - s := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
  have hnorm_uw_sq : ‖u - w‖ ^ 2 = a ^ 2 - 2 * s + b ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hRa_nonneg : 0 ≤ R / a := div_nonneg hR ha_pos.le
  have haR_nonneg : 0 ≤ a ^ 2 - R ^ 2 := by nlinarith
  have hquad : ‖u - w‖ ^ 2 * (a ^ 2 - R ^ 2) ≤ (a ^ 2 - s) ^ 2 := by
    have hdiff : (a ^ 2 - s) ^ 2 - (a ^ 2 - 2 * s + b ^ 2) * (a ^ 2 - R ^ 2) =
        (s - R ^ 2) ^ 2 + (R ^ 2 - b ^ 2) * (a ^ 2 - R ^ 2) := by ring
    have hb0 : 0 ≤ b := norm_nonneg w
    have hRb : 0 ≤ R ^ 2 - b ^ 2 := by nlinarith
    rw [hnorm_uw_sq]
    nlinarith [sq_nonneg (s - R ^ 2), mul_nonneg hRb haR_nonneg]
  have hsqrt_rel : Real.sqrt (1 - (R / a) ^ 2) = Real.sqrt (a ^ 2 - R ^ 2) / a := by
    have h1 : 1 - (R / a) ^ 2 = (a ^ 2 - R ^ 2) / a ^ 2 := by field_simp [ha_pos.ne']
    rw [h1, Real.sqrt_div haR_nonneg, Real.sqrt_sq ha_pos.le]
  have hmul_le : ‖u - w‖ * Real.sqrt (a ^ 2 - R ^ 2) ≤ a ^ 2 - s := by
    have hsq : (‖u - w‖ * Real.sqrt (a ^ 2 - R ^ 2)) ^ 2 ≤ (a ^ 2 - s) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt haR_nonneg]
      exact hquad
    nlinarith [show 0 ≤ ‖u - w‖ * Real.sqrt (a ^ 2 - R ^ 2) by positivity]
  have hcos_le : Real.cos (Real.arcsin (R / a)) ≤
      Real.cos (InnerProductGeometry.angle (u - w) u) := by
    rw [Real.cos_arcsin, hsqrt_rel, InnerProductGeometry.cos_angle, hinner_uw]
    change Real.sqrt (a ^ 2 - R ^ 2) / a ≤ (a ^ 2 - s) / (‖u - w‖ * a)
    rw [div_le_div_iff₀ ha_pos (mul_pos huw_pos ha_pos)]
    nlinarith
  have harcsin_mem : Real.arcsin (R / a) ∈ Set.Icc 0 Real.pi :=
    ⟨Real.arcsin_nonneg.mpr hRa_nonneg,
      (Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos])⟩
  have hang_mem : InnerProductGeometry.angle (u - w) u ∈ Set.Icc 0 Real.pi :=
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  by_contra hlt
  exact not_lt_of_ge hcos_le (Real.strictAntiOn_cos harcsin_mem hang_mem (lt_of_not_ge hlt))

/-- In dimension `d ≥ 2`, for `R ≥ 0` and `x ∉ B(x̂, R)`, the maximum of `∠(x - y, x - x̂)` over
`y ∈ B(x̂, R)` is attained and equals `arcsin(R / ‖x - x̂‖)`. -/
theorem isGreatest_angle_sub_closedBall {d : ℕ} (hd : 2 ≤ d)
    {xHat x : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 ≤ R)
    (hx : x ∉ Metric.closedBall xHat R) :
    IsGreatest
      ((fun y ↦ InnerProductGeometry.angle (x - y) (x - xHat)) '' Metric.closedBall xHat R)
      (Real.arcsin (R / ‖x - xHat‖)) := by
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
    set u := x - xHat
    set a := ‖u‖
    have ha_pos : 0 < a := lt_of_le_of_lt hR hx
    obtain ⟨v, hv_norm, hv_orth⟩ := exists_unit_orthogonal hd u
    have huv_orth : inner ℝ u v = 0 := by rw [real_inner_comm, hv_orth]
    have hRa_lt_one : R / a < 1 := (div_lt_one ha_pos).mpr hx
    have hRa_nonneg : 0 ≤ R / a := div_nonneg hR ha_pos.le
    have h1_pos : 0 < 1 - (R / a) ^ 2 := by nlinarith
    set c₁ : ℝ := R ^ 2 / a ^ 2
    set sq : ℝ := Real.sqrt (1 - (R / a) ^ 2)
    set c₂ : ℝ := R * sq
    let yStar : EuclideanSpace ℝ (Fin d) := xHat + (c₁ • u + c₂ • v)
    refine ⟨yStar, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, show yStar - xHat = c₁ • u + c₂ • v from
        add_sub_cancel_left _ _]
      have hsq : ‖c₁ • u + c₂ • v‖ ^ 2 = R ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, hv_norm, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_one, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, huv_orth]
        simp only [c₁, c₂, sq, mul_pow, Real.sq_sqrt h1_pos.le]
        field_simp [ha_pos.ne']
        ring
      nlinarith [norm_nonneg (c₁ • u + c₂ • v)]
    · have hxy : x - yStar = (1 - c₁) • u - c₂ • v := by simp only [yStar, u]; module
      have h1_c1 : 1 - c₁ = 1 - (R / a) ^ 2 := by simp only [c₁, div_pow]
      have hsq_pow : sq ^ 2 = 1 - (R / a) ^ 2 := Real.sq_sqrt h1_pos.le
      have hxy_sq : ‖x - yStar‖ ^ 2 = (a * sq) ^ 2 := by
        rw [hxy, norm_sub_sq_real, norm_smul, norm_smul, hv_norm, Real.norm_eq_abs,
          Real.norm_eq_abs, mul_one, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
          huv_orth, mul_pow, hsq_pow, h1_c1]
        simp only [c₂, mul_pow, hsq_pow]
        field_simp [ha_pos.ne']
        ring
      have hsqrt_pos : 0 < sq := Real.sqrt_pos.mpr h1_pos
      have hxy_norm : ‖x - yStar‖ = a * sq := by
        nlinarith [norm_nonneg (x - yStar), mul_pos ha_pos hsqrt_pos]
      have hinner_xy : inner ℝ (x - yStar) u = a ^ 2 * sq ^ 2 := by
        rw [hxy, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hv_orth, h1_c1, hsq_pow]
        ring
      have hcos_eq : Real.cos (InnerProductGeometry.angle (x - yStar) u) =
          Real.cos (Real.arcsin (R / a)) := by
        rw [InnerProductGeometry.cos_angle, hinner_xy, hxy_norm, Real.cos_arcsin]
        change a ^ 2 * sq ^ 2 / (a * sq * a) = sq
        field_simp [ha_pos.ne', hsqrt_pos.ne']
      have hang_mem : InnerProductGeometry.angle (x - yStar) u ∈ Set.Icc 0 Real.pi :=
        ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      have harcsin_mem : Real.arcsin (R / a) ∈ Set.Icc 0 Real.pi :=
        ⟨Real.arcsin_nonneg.mpr hRa_nonneg,
          (Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos])⟩
      exact Real.injOn_cos hang_mem harcsin_mem hcos_eq
  · rintro _ ⟨y, hy, rfl⟩
    exact angle_sub_le_arcsin_of_notMem_closedBall hR hx hy

/-- In dimension `d ≥ 2`, the supremum of `∠(x - y, x - x̂)` over `y ∈ B(x̂, R)` equals
`arcsin(R / ‖x - x̂‖)` whenever `R ≥ 0` and `x ∉ B(x̂, R)`. -/
theorem sSup_angle_sub_closedBall_eq_arcsin {d : ℕ} (hd : 2 ≤ d)
    {xHat x : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 ≤ R)
    (hx : x ∉ Metric.closedBall xHat R) :
    sSup ((fun y ↦ InnerProductGeometry.angle (x - y) (x - xHat)) '' Metric.closedBall xHat R) =
      Real.arcsin (R / ‖x - xHat‖) :=
  (isGreatest_angle_sub_closedBall hd hR hx).csSup_eq

/-- Counterexample in dimension `d = 1`: for `x̂ = 0`, `R = 1`, and `x = 2`, `x ∉ B(x̂, 1)`, yet
every `y ∈ B(x̂, 1)` satisfies `∠(x - y, x - x̂) = 0`, so the supremum is `0` rather than
`arcsin(1 / ‖x - x̂‖) = π / 6`. -/
theorem max_angle_dim_one_counterexample :
    let xHat : EuclideanSpace ℝ (Fin 1) := 0
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))
    0 ≤ (1 : ℝ) ∧
      x ∉ Metric.closedBall xHat 1 ∧
      sSup ((fun y : EuclideanSpace ℝ (Fin 1) ↦
        InnerProductGeometry.angle (x - y) (x - xHat)) '' Metric.closedBall xHat 1) = 0 ∧
      sSup ((fun y : EuclideanSpace ℝ (Fin 1) ↦
        InnerProductGeometry.angle (x - y) (x - xHat)) '' Metric.closedBall xHat 1) ≠
        Real.arcsin (1 / ‖x - xHat‖) := by
  dsimp only
  set xHat : EuclideanSpace ℝ (Fin 1) := 0
  set x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))
  have hx_norm : ‖x - xHat‖ = 2 := by
    have hsq : ‖x - xHat‖ ^ 2 = 4 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [x, xHat]
      norm_num
    nlinarith [norm_nonneg (x - xHat)]
  have hx_notMem : x ∉ Metric.closedBall xHat 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm, hx_norm]
    norm_num
  have hx_ne : x - xHat ≠ 0 := fun h ↦ by norm_num [h] at hx_norm
  have himg : ((fun y : EuclideanSpace ℝ (Fin 1) ↦
      InnerProductGeometry.angle (x - y) (x - xHat)) '' Metric.closedBall xHat 1) = {0} := by
    ext θ
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      have hy_sq : ‖y - xHat‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (y - xHat)]
      rw [PiLp.norm_sq_eq_of_L2] at hy_sq
      simp only [Fin.sum_univ_one, xHat, sub_zero, Real.norm_eq_abs, sq_abs] at hy_sq
      have hc_pos : 0 < (2 - y.ofLp 0) / 2 := by nlinarith
      have hsmul : x - y = ((2 - y.ofLp 0) / 2) • (x - xHat) := by
        ext i
        fin_cases i
        simp [x, xHat]
      rw [hsmul, InnerProductGeometry.angle_smul_left_of_pos _ _ hc_pos,
        InnerProductGeometry.angle_self hx_ne]
    · rintro rfl
      exact ⟨xHat, Metric.mem_closedBall_self zero_le_one, InnerProductGeometry.angle_self hx_ne⟩
  have hsSup : sSup ((fun y : EuclideanSpace ℝ (Fin 1) ↦
      InnerProductGeometry.angle (x - y) (x - xHat)) '' Metric.closedBall xHat 1) = 0 := by
    rw [himg, csSup_singleton]
  refine ⟨zero_le_one, hx_notMem, hsSup, ?_⟩
  rw [hsSup, hx_norm]
  exact (Real.arcsin_pos.mpr (by norm_num)).ne

end BallConeAngle

/-! ### Sublevel sets, coercivity, and subgradient sensitivity -/

section SublevelAndSubgradAngle

/-- The `ε`-sublevel set `𝒞_i(ε) := {x ∈ ℝ^d | f_i(x) ≤ f_i(x_i^*) + ε}` relative to a reference
point `xiStar`. -/
def sublevelSet {d : ℕ} (fi : EuclideanSpace ℝ (Fin d) → ℝ)
    (xiStar : EuclideanSpace ℝ (Fin d)) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | fi x ≤ fi xiStar + ε}

lemma sublevelSet_def {d : ℕ} (fi : EuclideanSpace ℝ (Fin d) → ℝ)
    (xiStar : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    sublevelSet fi xiStar ε = {x | fi x ≤ fi xiStar + ε} := by rfl

@[simp]
theorem mem_sublevelSet_iff {d : ℕ} {fi : EuclideanSpace ℝ (Fin d) → ℝ}
    {xiStar x : EuclideanSpace ℝ (Fin d)} {ε : ℝ} :
    x ∈ sublevelSet fi xiStar ε ↔ fi x ≤ fi xiStar + ε := by rfl

/-- Every finite convex function on `EuclideanSpace ℝ (Fin d)` is continuous. -/
theorem continuous_of_convexOn_univ {d : ℕ} {fi : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ConvexOn ℝ Set.univ fi) : Continuous fi := by
  have h := hf.continuousOn_interior
  rwa [interior_univ, continuousOn_univ] at h

/-- Every finite convex function on `EuclideanSpace ℝ (Fin d)` has a nonempty subdifferential at
every point `x`. -/
theorem nonempty_euclideanSubdiff_of_convexOn {d : ℕ} {fi : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ConvexOn ℝ Set.univ fi) (x : EuclideanSpace ℝ (Fin d)) :
    (euclideanSubdiff fi x).Nonempty := by
  obtain ⟨g, hg⟩ := hf.exists_forall_add_inner_le isOpen_univ (Set.mem_univ x)
  exact ⟨g, mem_euclideanSubdiff_iff.mpr fun y ↦ hg y (Set.mem_univ y)⟩

/-- A convex function on `EuclideanSpace ℝ (Fin d)` whose subgradients are uniformly bounded in
norm by `L ≥ 0` is `L`-Lipschitz on all of `ℝ^d`. -/
theorem lipschitzWith_of_convexOn_bounded_subgrad {d : ℕ} {fi : EuclideanSpace ℝ (Fin d) → ℝ}
    {L : ℝ} (hf : ConvexOn ℝ Set.univ fi) (hL : 0 ≤ L)
    (hgrad : ∀ x g : EuclideanSpace ℝ (Fin d), g ∈ euclideanSubdiff fi x → ‖g‖ ≤ L) :
    LipschitzWith (Real.toNNReal L) fi := by
  have hbound : ∀ x y : EuclideanSpace ℝ (Fin d), fi x - fi y ≤ L * ‖x - y‖ := by
    intro x y
    obtain ⟨gx, hgx⟩ := nonempty_euclideanSubdiff_of_convexOn hf x
    have hsub := (mem_euclideanSubdiff_iff.mp hgx) y
    have hcs : inner ℝ (x - y) gx ≤ ‖x - y‖ * ‖gx‖ := real_inner_le_norm (x - y) gx
    have hinner : inner ℝ (y - x) gx = -inner ℝ (x - y) gx := by
      rw [← neg_sub x y, inner_neg_left]
    have hmul : ‖x - y‖ * ‖gx‖ ≤ L * ‖x - y‖ := by
      nlinarith [hgrad x gx hgx, norm_nonneg (x - y)]
    linarith
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal L hL, Real.dist_eq, dist_eq_norm, abs_le]
  refine ⟨?_, hbound x y⟩
  have hyx := hbound y x
  rw [norm_sub_rev] at hyx
  linarith

/-- Convexity on `ℝ^d` together with uniform subgradient norm bound `L ≥ 0` implies continuity. -/
theorem continuous_of_convexOn_bounded_subgrad {d : ℕ} {fi : EuclideanSpace ℝ (Fin d) → ℝ}
    {L : ℝ} (hf : ConvexOn ℝ Set.univ fi) (hL : 0 ≤ L)
    (hgrad : ∀ x g : EuclideanSpace ℝ (Fin d), g ∈ euclideanSubdiff fi x → ‖g‖ ≤ L) :
    Continuous fi :=
  (lipschitzWith_of_convexOn_bounded_subgrad hf hL hgrad).continuous

private lemma convexOn_ray_sub_ge {d : ℕ} {fi : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ConvexOn ℝ Set.univ fi) (x₀ v : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 1 ≤ t) :
    t * (fi (x₀ + v) - fi x₀) ≤ fi (x₀ + t • v) - fi x₀ := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have ha : 0 ≤ 1 - t⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ ht)
  have hb : 0 ≤ t⁻¹ := inv_nonneg.mpr ht_pos.le
  have hcomb : (1 - t⁻¹) • x₀ + t⁻¹ • (x₀ + t • v) = x₀ + v := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
    module
  have hconv := @hf.2 x₀ trivial (x₀ + t • v) trivial (1 - t⁻¹) t⁻¹ ha hb (sub_add_cancel 1 t⁻¹)
  rw [hcomb] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv ht_pos.le
  have hrhs : t * ((1 - t⁻¹) • fi x₀ + t⁻¹ • fi (x₀ + t • v)) =
      (t - 1) * fi x₀ + fi (x₀ + t • v) := by
    simp only [smul_eq_mul]
    field_simp [ht_pos.ne']
  linarith

private lemma exists_radial_growth_of_bounded_argmin {d : ℕ} (hd : 0 < d)
    {fi : EuclideanSpace ℝ (Fin d) → ℝ} {xiStar : EuclideanSpace ℝ (Fin d)}
    (hf : ConvexOn ℝ Set.univ fi) (hmin : IsMinOn fi Set.univ xiStar)
    (hbdd : Bornology.IsBounded {x : EuclideanSpace ℝ (Fin d) | IsMinOn fi Set.univ x}) :
    ∃ R > 0, ∃ η > 0, ∀ x : EuclideanSpace ℝ (Fin d), R ≤ ‖x - xiStar‖ →
      (‖x - xiStar‖ / R) * η ≤ fi x - fi xiStar := by
  obtain ⟨M, hM⟩ := hbdd.subset_closedBall xiStar
  let R : ℝ := max M 0 + 1
  have hR_pos : 0 < R := by positivity
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, hd⟩
  have hS_nonempty : (Metric.sphere xiStar R).Nonempty := ⟨xiStar + R • e₀, by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, he₀_norm,
      Real.norm_of_nonneg hR_pos.le, mul_one]⟩
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    (isCompact_sphere xiStar R).exists_isMinOn hS_nonempty
      (continuous_of_convexOn_univ hf).continuousOn
  have hu₀_not_argmin : ¬ IsMinOn fi Set.univ u₀ := by
    intro hu₀_arg
    have hu₀_ball := hM hu₀_arg
    rw [Metric.mem_closedBall, dist_eq_norm] at hu₀_ball
    rw [Metric.mem_sphere, dist_eq_norm] at hu₀_mem
    have : R ≤ max M 0 := le_trans (hu₀_mem.symm ▸ hu₀_ball) (le_max_left M 0)
    linarith [show R = max M 0 + 1 from rfl]
  have hη_pos : 0 < fi u₀ - fi xiStar := by
    by_contra hle
    apply hu₀_not_argmin
    rw [isMinOn_iff] at hmin ⊢
    exact fun z hz ↦ le_trans (by linarith) (hmin z hz)
  refine ⟨R, hR_pos, fi u₀ - fi xiStar, hη_pos, fun x hx ↦ ?_⟩
  set t : ℝ := ‖x - xiStar‖ / R
  have ht : 1 ≤ t := (one_le_div hR_pos).mpr hx
  have hx_pos : 0 < ‖x - xiStar‖ := lt_of_lt_of_le hR_pos hx
  let v : EuclideanSpace ℝ (Fin d) := (R / ‖x - xiStar‖) • (x - xiStar)
  have hu_mem : xiStar + v ∈ Metric.sphere xiStar R := by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (div_nonneg hR_pos.le hx_pos.le), div_mul_cancel₀ _ hx_pos.ne']
  have htv : xiStar + t • v = x := by
    simp only [t, v, smul_smul]
    rw [show (‖x - xiStar‖ / R) * (R / ‖x - xiStar‖) = 1 by field_simp [hR_pos.ne', hx_pos.ne'],
      one_smul, add_sub_cancel]
  have hray := convexOn_ray_sub_ge hf xiStar v ht
  rw [htv] at hray
  have hu_ge : fi u₀ ≤ fi (xiStar + v) := isMinOn_iff.mp hu₀_min (xiStar + v) hu_mem
  have hmul : t * (fi u₀ - fi xiStar) ≤ t * (fi (xiStar + v) - fi xiStar) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- If `fi` is convex on `ℝ^d`, `xiStar` minimizes `fi`, and `argmin fi` is bounded, then every
sublevel set `𝒞_i(ε)` is bounded. -/
theorem isBounded_sublevelSet {d : ℕ} {fi : EuclideanSpace ℝ (Fin d) → ℝ}
    {xiStar : EuclideanSpace ℝ (Fin d)} (ε : ℝ)
    (hf : ConvexOn ℝ Set.univ fi) (hmin : IsMinOn fi Set.univ xiStar)
    (hbdd : Bornology.IsBounded {x : EuclideanSpace ℝ (Fin d) | IsMinOn fi Set.univ x}) :
    Bornology.IsBounded (sublevelSet fi xiStar ε) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact (Metric.isBounded_closedBall (x := xiStar) (r := 0)).subset fun x _ ↦ by
      simp [Subsingleton.elim x xiStar]
  · obtain ⟨R, hR_pos, η, hη_pos, hgrowth⟩ :=
      exists_radial_growth_of_bounded_argmin hd hf hmin hbdd
    refine (Metric.isBounded_closedBall (x := xiStar) (r := max R ((ε / η + 1) * R))).subset ?_
    intro x hx
    rw [mem_sublevelSet_iff] at hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_cases hxR : ‖x - xiStar‖ < R
    · exact le_trans hxR.le (le_max_left _ _)
    · have hg := hgrowth x (le_of_not_gt hxR)
      have hdiv : ‖x - xiStar‖ / R ≤ ε / η := (le_div_iff₀ hη_pos).mpr (by linarith)
      have h1 : ‖x - xiStar‖ ≤ (ε / η) * R := (div_le_iff₀ hR_pos).mp hdiv
      exact le_trans (by linarith) (le_max_right _ _)

/-- In positive dimension `d > 0`, if `fi` is convex on `ℝ^d`, `xiStar` minimizes `fi`, and
`argmin fi` is bounded, then for every `ε` there exist points strictly outside `𝒞_i(ε)`. -/
theorem nonempty_compl_sublevelSet {d : ℕ} (hd : 0 < d) {fi : EuclideanSpace ℝ (Fin d) → ℝ}
    {xiStar : EuclideanSpace ℝ (Fin d)} (ε : ℝ)
    (hf : ConvexOn ℝ Set.univ fi) (hmin : IsMinOn fi Set.univ xiStar)
    (hbdd : Bornology.IsBounded {x : EuclideanSpace ℝ (Fin d) | IsMinOn fi Set.univ x}) :
    (sublevelSet fi xiStar ε)ᶜ.Nonempty := by
  obtain ⟨R, hR_pos, η, hη_pos, hgrowth⟩ :=
    exists_radial_growth_of_bounded_argmin hd hf hmin hbdd
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, hd⟩
  let S : ℝ := max 1 (ε / η + 1) * R
  have hS_ge_R : R ≤ S := by
    calc R = 1 * R := (one_mul R).symm
      _ ≤ max 1 (ε / η + 1) * R := mul_le_mul_of_nonneg_right (le_max_left _ _) hR_pos.le
  have hS_pos : 0 < S := lt_of_lt_of_le hR_pos hS_ge_R
  refine ⟨xiStar + S • e₀, ?_⟩
  rw [Set.mem_compl_iff, mem_sublevelSet_iff, not_le]
  have hnorm : ‖(xiStar + S • e₀) - xiStar‖ = S := by
    rw [add_sub_cancel_left, norm_smul, he₀_norm, Real.norm_of_nonneg hS_pos.le, mul_one]
  have hg := hgrowth (xiStar + S • e₀) (by rw [hnorm]; exact hS_ge_R)
  rw [hnorm, show S / R = max 1 (ε / η + 1) from mul_div_cancel_right₀ _ hR_pos.ne'] at hg
  have h2 : (ε / η + 1) * η ≤ max 1 (ε / η + 1) * η :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hη_pos.le
  have h3 : (ε / η + 1) * η = ε + η := by rw [add_mul, div_mul_cancel₀ _ hη_pos.ne', one_mul]
  linarith

/-- Predicate stating that `δ > 0` is a valid enclosing radius for `𝒞_i(ε)` around `xiStar`. -/
def IsSublevelRadius {d : ℕ} (fi : EuclideanSpace ℝ (Fin d) → ℝ)
    (xiStar : EuclideanSpace ℝ (Fin d)) (ε δ : ℝ) : Prop :=
  0 < δ ∧ sublevelSet fi xiStar ε ⊆ Metric.closedBall xiStar δ

lemma isSublevelRadius_def {d : ℕ} (fi : EuclideanSpace ℝ (Fin d) → ℝ)
    (xiStar : EuclideanSpace ℝ (Fin d)) (ε δ : ℝ) :
    IsSublevelRadius fi xiStar ε δ =
      (0 < δ ∧ sublevelSet fi xiStar ε ⊆ Metric.closedBall xiStar δ) := by rfl

@[simp]
theorem isSublevelRadius_iff {d : ℕ} {fi : EuclideanSpace ℝ (Fin d) → ℝ}
    {xiStar : EuclideanSpace ℝ (Fin d)} {ε δ : ℝ} :
    IsSublevelRadius fi xiStar ε δ ↔
      0 < δ ∧ sublevelSet fi xiStar ε ⊆ Metric.closedBall xiStar δ := by rfl

/-- Predicate stating that `θ ∈ [0, π / 2)` bounds `∠(-g, xiStar - x)` outside `𝒞_i(ε)`. -/
def IsSubgradAngleBound {d : ℕ} (fi : EuclideanSpace ℝ (Fin d) → ℝ)
    (xiStar : EuclideanSpace ℝ (Fin d)) (ε θ : ℝ) : Prop :=
  θ ∈ Set.Ico 0 (Real.pi / 2) ∧ ∀ x, x ∉ sublevelSet fi xiStar ε → ∀ g ∈ euclideanSubdiff fi x,
    InnerProductGeometry.angle (-g) (xiStar - x) ≤ θ

lemma isSubgradAngleBound_def {d : ℕ} (fi : EuclideanSpace ℝ (Fin d) → ℝ)
    (xiStar : EuclideanSpace ℝ (Fin d)) (ε θ : ℝ) :
    IsSubgradAngleBound fi xiStar ε θ =
      (θ ∈ Set.Ico 0 (Real.pi / 2) ∧ ∀ x, x ∉ sublevelSet fi xiStar ε →
        ∀ g ∈ euclideanSubdiff fi x, InnerProductGeometry.angle (-g) (xiStar - x) ≤ θ) := by rfl

@[simp]
theorem isSubgradAngleBound_iff {d : ℕ} {fi : EuclideanSpace ℝ (Fin d) → ℝ}
    {xiStar : EuclideanSpace ℝ (Fin d)} {ε θ : ℝ} :
    IsSubgradAngleBound fi xiStar ε θ ↔
      θ ∈ Set.Ico 0 (Real.pi / 2) ∧ ∀ x, x ∉ sublevelSet fi xiStar ε →
        ∀ g ∈ euclideanSubdiff fi x, InnerProductGeometry.angle (-g) (xiStar - x) ≤ θ := by rfl

/-- Canonical sharpest enclosing radius `δ_i(ε) := sup_{x ∈ 𝒞_i(ε)} ‖x - xiStar‖`. -/
noncomputable def sublevelRadius {d : ℕ} (fi : EuclideanSpace ℝ (Fin d) → ℝ)
    (xiStar : EuclideanSpace ℝ (Fin d)) (ε : ℝ) : ℝ :=
  sSup ((fun x ↦ ‖x - xiStar‖) '' sublevelSet fi xiStar ε)

lemma sublevelRadius_def {d : ℕ} (fi : EuclideanSpace ℝ (Fin d) → ℝ)
    (xiStar : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    sublevelRadius fi xiStar ε =
      sSup ((fun x ↦ ‖x - xiStar‖) '' sublevelSet fi xiStar ε) := by rfl

/-- `sublevelRadius` is always nonnegative. -/
theorem sublevelRadius_nonneg {d : ℕ} (fi : EuclideanSpace ℝ (Fin d) → ℝ)
    (xiStar : EuclideanSpace ℝ (Fin d)) (ε : ℝ) : 0 ≤ sublevelRadius fi xiStar ε := by
  rw [sublevelRadius_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _

/-- Canonical sharpest subgradient angle bound
`θ_i(ε) := sup_{x ∉ 𝒞_i(ε), g ∈ ∂fi(x)} ∠(-g, xiStar - x)`. -/
noncomputable def subgradAngleBound {d : ℕ} (fi : EuclideanSpace ℝ (Fin d) → ℝ)
    (xiStar : EuclideanSpace ℝ (Fin d)) (ε : ℝ) : ℝ :=
  sSup {θ : ℝ | ∃ x ∉ sublevelSet fi xiStar ε, ∃ g ∈ euclideanSubdiff fi x,
    θ = InnerProductGeometry.angle (-g) (xiStar - x)}

lemma subgradAngleBound_def {d : ℕ} (fi : EuclideanSpace ℝ (Fin d) → ℝ)
    (xiStar : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    subgradAngleBound fi xiStar ε =
      sSup {θ : ℝ | ∃ x ∉ sublevelSet fi xiStar ε, ∃ g ∈ euclideanSubdiff fi x,
        θ = InnerProductGeometry.angle (-g) (xiStar - x)} := by rfl

/-- In positive dimension `d > 0`, if `fi` is convex on `ℝ^d`, `xiStar` minimizes `fi`, and
`argmin fi` is bounded, then `sublevelRadius fi xiStar ε` satisfies `IsSublevelRadius` for all
`ε > 0`. -/
theorem isSublevelRadius_sublevelRadius {d : ℕ} (hd : 0 < d) {fi : EuclideanSpace ℝ (Fin d) → ℝ}
    {xiStar : EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hf : ConvexOn ℝ Set.univ fi) (hmin : IsMinOn fi Set.univ xiStar)
    (hbdd : Bornology.IsBounded {x : EuclideanSpace ℝ (Fin d) | IsMinOn fi Set.univ x})
    (hε : 0 < ε) : IsSublevelRadius fi xiStar ε (sublevelRadius fi xiStar ε) := by
  obtain ⟨M, hM⟩ := (isBounded_sublevelSet ε hf hmin hbdd).subset_closedBall xiStar
  have himg_bdd : BddAbove ((fun x ↦ ‖x - xiStar‖) '' sublevelSet fi xiStar ε) :=
    ⟨M, fun _ ⟨x, hx, h⟩ ↦ h ▸ by simpa [Metric.mem_closedBall, dist_eq_norm] using hM hx⟩
  rw [isSublevelRadius_iff]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · have hopen : IsOpen {x : EuclideanSpace ℝ (Fin d) | fi x < fi xiStar + ε} :=
      isOpen_lt (continuous_of_convexOn_univ hf) continuous_const
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen xiStar (by simp [hε])
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, hd⟩
    let x' : EuclideanSpace ℝ (Fin d) := xiStar + (r / 2) • e₀
    have hx'_norm : ‖x' - xiStar‖ = r / 2 := by
      rw [add_sub_cancel_left, norm_smul, he₀_norm, Real.norm_of_nonneg (by positivity), mul_one]
    have hx'_ball : x' ∈ Metric.ball xiStar r := by
      rw [Metric.mem_ball, dist_eq_norm, hx'_norm]; linarith
    have hx'_sub : x' ∈ sublevelSet fi xiStar ε :=
      mem_sublevelSet_iff.mpr (le_of_lt (hr_sub hx'_ball))
    exact lt_of_lt_of_le (lt_of_lt_of_eq (half_pos hr_pos) hx'_norm.symm)
      (le_csSup himg_bdd ⟨x', hx'_sub, rfl⟩)
  · rw [Metric.mem_closedBall, dist_eq_norm, sublevelRadius_def]
    exact le_csSup himg_bdd ⟨x, hx, rfl⟩

/-- Secant slope lower bound outside `𝒞_i(ε)`: for convex `fi`, `ε > 0`, enclosing radius `δ`, and
`x ∉ 𝒞_i(ε)`, we have `x ≠ xiStar` and `ε / δ ≤ (fi x - fi xiStar) / ‖x - xiStar‖`. -/
theorem div_norm_sub_ge_of_notMem_sublevelSet {d : ℕ} {fi : EuclideanSpace ℝ (Fin d) → ℝ}
    {xiStar x : EuclideanSpace ℝ (Fin d)} {ε δ : ℝ}
    (hf : ConvexOn ℝ Set.univ fi) (hε : 0 < ε) (hδ : IsSublevelRadius fi xiStar ε δ)
    (hx : x ∉ sublevelSet fi xiStar ε) :
    x ≠ xiStar ∧ ε / δ ≤ (fi x - fi xiStar) / ‖x - xiStar‖ := by
  rw [mem_sublevelSet_iff, not_le] at hx
  rcases isSublevelRadius_iff.mp hδ with ⟨hδ_pos, hδ_sub⟩
  have hne : x ≠ xiStar := by rintro rfl; linarith
  refine ⟨hne, ?_⟩
  have hx_norm_pos : 0 < ‖x - xiStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let φ : ℝ → ℝ := fun s ↦ fi (xiStar + s • (x - xiStar))
  have hcont_φ : Continuous φ := (continuous_of_convexOn_univ hf).comp
    (continuous_const.add (continuous_id.smul continuous_const))
  have hval_mem : fi xiStar + ε ∈ Set.Icc (φ 0) (φ 1) := by
    simp only [φ, zero_smul, add_zero, one_smul, add_sub_cancel]; exact ⟨by linarith, hx.le⟩
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc zero_le_one hcont_φ.continuousOn hval_mem
  have hs_pos : 0 < s := by
    rcases eq_or_lt_of_le hs_mem.1 with rfl | hpos
    · simp only [φ, zero_smul, add_zero] at hs_eq; linarith
    · exact hpos
  let xTilde : EuclideanSpace ℝ (Fin d) := xiStar + s • (x - xiStar)
  have hxTilde_ball := hδ_sub (mem_sublevelSet_iff.mpr hs_eq.le)
  rw [Metric.mem_closedBall, dist_eq_norm] at hxTilde_ball
  have hs_norm_le : s * ‖x - xiStar‖ ≤ δ := by
    simpa [xTilde, norm_smul, Real.norm_of_nonneg hs_pos.le] using hxTilde_ball
  have hxTilde_comb : (1 - s) • xiStar + s • x = xTilde := by dsimp only [xTilde]; module
  have hconv := @hf.2 xiStar trivial x trivial (1 - s) s
    (sub_nonneg.mpr hs_mem.2) hs_pos.le (sub_add_cancel 1 s)
  rw [hxTilde_comb] at hconv
  simp only [smul_eq_mul] at hconv
  have hε_le : ε ≤ s * (fi x - fi xiStar) := by linarith [show fi xTilde = fi xiStar + ε from hs_eq]
  have hsx_pos : 0 < s * ‖x - xiStar‖ := mul_pos hs_pos hx_norm_pos
  calc ε / δ ≤ ε / (s * ‖x - xiStar‖) := div_le_div_of_nonneg_left hε.le hsx_pos hs_norm_le
    _ ≤ (s * (fi x - fi xiStar)) / (s * ‖x - xiStar‖) :=
        div_le_div_of_nonneg_right hε_le hsx_pos.le
    _ = (fi x - fi xiStar) / ‖x - xiStar‖ := mul_div_mul_left _ _ hs_pos.ne'

/-- Subgradient norm lower bound outside `𝒞_i(ε)`: `ε / δ ≤ ‖g‖` and `g ≠ 0` for `g ∈ ∂fi(x)`. -/
theorem norm_subgrad_ge_of_notMem_sublevelSet {d : ℕ} {fi : EuclideanSpace ℝ (Fin d) → ℝ}
    {xiStar x g : EuclideanSpace ℝ (Fin d)} {ε δ : ℝ}
    (hf : ConvexOn ℝ Set.univ fi) (hε : 0 < ε) (hδ : IsSublevelRadius fi xiStar ε δ)
    (hx : x ∉ sublevelSet fi xiStar ε) (hg : g ∈ euclideanSubdiff fi x) :
    ε / δ ≤ ‖g‖ ∧ g ≠ 0 := by
  obtain ⟨hne, hslope⟩ := div_norm_sub_ge_of_notMem_sublevelSet hf hε hδ hx
  have hx_pos : 0 < ‖x - xiStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hsub := (mem_euclideanSubdiff_iff.mp hg) xiStar
  have hinner : fi x - fi xiStar ≤ inner ℝ (x - xiStar) g := by
    rw [← neg_sub x xiStar, inner_neg_left] at hsub; linarith
  have hcs : inner ℝ (x - xiStar) g ≤ ‖g‖ * ‖x - xiStar‖ := by
    simpa [mul_comm] using real_inner_le_norm (x - xiStar) g
  have hge : ε / δ ≤ ‖g‖ := le_trans hslope ((div_le_iff₀ hx_pos).mpr (le_trans hinner hcs))
  have hpos : 0 < ε / δ := div_pos hε (isSublevelRadius_iff.mp hδ).1
  exact ⟨hge, fun hg0 ↦ by rw [hg0, norm_zero] at hge; linarith⟩

/-- Explicit `arccos` subgradient sensitivity bound: in dimension `d > 0`, if `fi` is convex on
`ℝ^d` with subgradients bounded by `L > 0` and `IsSublevelRadius fi xiStar ε δ` holds for `ε > 0`,
then `ε ≤ L * δ` and `θ = arccos(ε / (L * δ)) ∈ [0, π / 2)` bounds `∠(-g, xiStar - x)` outside
`𝒞_i(ε)`. -/
theorem subgrad_angle_le_arccos {d : ℕ} (hd : 0 < d) {fi : EuclideanSpace ℝ (Fin d) → ℝ}
    {xiStar : EuclideanSpace ℝ (Fin d)} {L ε δ : ℝ}
    (hf : ConvexOn ℝ Set.univ fi) (hL : 0 < L)
    (hgrad : ∀ x g : EuclideanSpace ℝ (Fin d), g ∈ euclideanSubdiff fi x → ‖g‖ ≤ L)
    (hε : 0 < ε) (hδ : IsSublevelRadius fi xiStar ε δ) :
    ε ≤ L * δ ∧ IsSubgradAngleBound fi xiStar ε (Real.arccos (ε / (L * δ))) := by
  rcases isSublevelRadius_iff.mp hδ with ⟨hδ_pos, hδ_sub⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, hd⟩
  let x₀ : EuclideanSpace ℝ (Fin d) := xiStar + (δ + 1) • e₀
  have hx₀_notMem : x₀ ∉ sublevelSet fi xiStar ε := fun hx₀_in ↦ by
    have hx₀_ball := hδ_sub hx₀_in
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, he₀_norm,
      Real.norm_of_nonneg (by positivity), mul_one] at hx₀_ball
    linarith
  obtain ⟨g₀, hg₀⟩ := nonempty_euclideanSubdiff_of_convexOn hf x₀
  have hg₀_ge := (norm_subgrad_ge_of_notMem_sublevelSet hf hε hδ hx₀_notMem hg₀).1
  have hε_le : ε ≤ L * δ := (div_le_iff₀ hδ_pos).mp (le_trans hg₀_ge (hgrad x₀ g₀ hg₀))
  refine ⟨hε_le, isSubgradAngleBound_iff.mpr ⟨⟨Real.arccos_nonneg _,
    Real.arccos_lt_pi_div_two.mpr (div_pos hε (mul_pos hL hδ_pos))⟩, ?_⟩⟩
  intro x hx g hg
  obtain ⟨hne, hslope⟩ := div_norm_sub_ge_of_notMem_sublevelSet hf hε hδ hx
  obtain ⟨_, hg_ne⟩ := norm_subgrad_ge_of_notMem_sublevelSet hf hε hδ hx hg
  have hx_pos : 0 < ‖x - xiStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  have hsub := (mem_euclideanSubdiff_iff.mp hg) xiStar
  have hinner : fi x - fi xiStar ≤ inner ℝ (x - xiStar) g := by
    rw [← neg_sub x xiStar, inner_neg_left] at hsub; linarith
  have hfx_pos : 0 ≤ fi x - fi xiStar := by rw [mem_sublevelSet_iff, not_le] at hx; linarith
  rw [show xiStar - x = -(x - xiStar) from (neg_sub x xiStar).symm,
    InnerProductGeometry.angle_neg_neg]
  have hcos_ge : ε / (L * δ) ≤ Real.cos (InnerProductGeometry.angle g (x - xiStar)) := by
    rw [InnerProductGeometry.cos_angle]
    calc ε / (L * δ) = ε / (δ * L) := by rw [mul_comm]
      _ = (ε / δ) / L := (div_div ε δ L).symm
      _ ≤ ((fi x - fi xiStar) / ‖x - xiStar‖) / L := div_le_div_of_nonneg_right hslope hL.le
      _ = (fi x - fi xiStar) / (L * ‖x - xiStar‖) := by rw [div_div, mul_comm]
      _ ≤ (fi x - fi xiStar) / (‖g‖ * ‖x - xiStar‖) :=
          div_le_div_of_nonneg_left hfx_pos (mul_pos hg_pos hx_pos)
            (mul_le_mul_of_nonneg_right (hgrad x g hg) hx_pos.le)
      _ ≤ inner ℝ g (x - xiStar) / (‖g‖ * ‖x - xiStar‖) := by
          rw [real_inner_comm]
          exact div_le_div_of_nonneg_right hinner (mul_pos hg_pos hx_pos).le
  have hcalc := Real.arccos_le_arccos hcos_ge
  rwa [Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _)
    (InnerProductGeometry.angle_le_pi _ _)] at hcalc

/-- Under convexity with bounded minimizer set and uniform subgradient bound `L > 0`, the canonical
supremum `subgradAngleBound fi xiStar ε` satisfies `IsSubgradAngleBound` for every `ε > 0`. -/
theorem isSubgradAngleBound_subgradAngleBound {d : ℕ} {fi : EuclideanSpace ℝ (Fin d) → ℝ}
    {xiStar : EuclideanSpace ℝ (Fin d)} {L ε : ℝ}
    (hf : ConvexOn ℝ Set.univ fi) (hmin : IsMinOn fi Set.univ xiStar)
    (hbdd : Bornology.IsBounded {x : EuclideanSpace ℝ (Fin d) | IsMinOn fi Set.univ x})
    (hL : 0 < L)
    (hgrad : ∀ x g : EuclideanSpace ℝ (Fin d), g ∈ euclideanSubdiff fi x → ‖g‖ ≤ L)
    (hε : 0 < ε) : IsSubgradAngleBound fi xiStar ε (subgradAngleBound fi xiStar ε) := by
  let S : Set ℝ := {θ : ℝ | ∃ x ∉ sublevelSet fi xiStar ε, ∃ g ∈ euclideanSubdiff fi x,
    θ = InnerProductGeometry.angle (-g) (xiStar - x)}
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hempty : ∀ x : EuclideanSpace ℝ (Fin 0), x ∈ sublevelSet fi xiStar ε := fun x ↦ by
      rw [Subsingleton.elim x xiStar, mem_sublevelSet_iff]; linarith
    have hS : S = ∅ := by ext θ; simp [S, hempty]
    rw [isSubgradAngleBound_iff, subgradAngleBound_def]
    change sSup S ∈ Set.Ico 0 (Real.pi / 2) ∧ _
    rw [hS, Real.sSup_empty]
    exact ⟨⟨le_refl 0, by positivity⟩, fun x hx ↦ absurd (hempty x) hx⟩
  · have hδ := isSublevelRadius_sublevelRadius hd hf hmin hbdd hε
    rcases isSubgradAngleBound_iff.mp (subgrad_angle_le_arccos hd hf hL hgrad hε hδ).2 with
      ⟨hθ_mem, hθ_ub⟩
    have hS_ub : ∀ θ ∈ S, θ ≤ Real.arccos (ε / (L * sublevelRadius fi xiStar ε)) :=
      fun _ ⟨x, hx, g, hg, h⟩ ↦ h ▸ hθ_ub x hx g hg
    obtain ⟨x₀, hx₀⟩ := nonempty_compl_sublevelSet hd ε hf hmin hbdd
    obtain ⟨g₀, hg₀⟩ := nonempty_euclideanSubdiff_of_convexOn hf x₀
    rw [isSubgradAngleBound_iff]
    refine ⟨⟨?_, ?_⟩, fun x hx g hg ↦ ?_⟩
    · rw [subgradAngleBound_def]
      exact Real.sSup_nonneg fun _ ⟨x, _, g, _, h⟩ ↦
        h ▸ InnerProductGeometry.angle_nonneg (-g) (xiStar - x)
    · rw [subgradAngleBound_def]
      exact lt_of_le_of_lt (csSup_le ⟨_, x₀, hx₀, g₀, hg₀, rfl⟩ hS_ub) hθ_mem.2
    · rw [subgradAngleBound_def]
      exact le_csSup ⟨_, hS_ub⟩ ⟨x, hx, g, hg, rfl⟩

/-- Existence of a subgradient sensitivity angle `θ_i(ε) ∈ [0, π / 2)` for every agent `i` and
`ε > 0` under the standing convexity, bounded-minimizer, and bounded-subgradient assumptions. -/
theorem exists_subgrad_angle_bound {V : Type*} {d : ℕ}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hConv : HasConvexBoundedArgmin f) (hGrad : HasBoundedSubgradients f L)
    (i : V) {xiStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (f i) Set.univ xiStar)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ θ ∈ Set.Ico (0 : ℝ) (Real.pi / 2),
      ∀ x ∉ sublevelSet (f i) xiStar ε, ∀ g ∈ euclideanSubdiff (f i) x,
        InnerProductGeometry.angle (-g) (xiStar - x) ≤ θ := by
  rw [hasConvexBoundedArgmin_iff] at hConv
  rw [hasBoundedSubgradients_iff] at hGrad
  rcases isSubgradAngleBound_iff.mp (isSubgradAngleBound_subgradAngleBound (hConv i).1 hmin
    (hConv i).2.2 hGrad.1 (hGrad.2 i) hε) with ⟨hmem, hub⟩
  exact ⟨subgradAngleBound (f i) xiStar ε, hmem, hub⟩

end SublevelAndSubgradAngle

end Papers.arxiv_2403_06502
