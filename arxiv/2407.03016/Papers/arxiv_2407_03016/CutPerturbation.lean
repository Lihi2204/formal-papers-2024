module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Paszkiewicz, "The Convex Peano Curve
   Does Exist", arXiv:2407.03016, https://arxiv.org/abs/2407.03016v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2407_03016.BowsAndCuts

/-!
# Tangent-Disc Distance Bounds, Cut-Step Radius $\delta(\varrho, \bar{\varrho})$, and Perturbation

Comparison between point-to-set distances to $B(t, x)$ and $C(t, x)$ on the excised component
$E(t, x)$, definition and positivity of the admissible cut-step radius
$\delta(\varrho, \bar{\varrho})$, a formal counterexample and repair for the printed word
"smallest" in the definition of $\delta(\varrho, \bar{\varrho})$, and the single-cell intermediate
$\bar{\varrho}$-convex body construction inside $T \in \mathcal{T}$ ($d(T) \le 1$), formalized
under standard Lean axioms.

## Main declarations

* `exists_tangentDisc_coord_frame`: orthonormal affine coordinate frame placing $P_s x$ at the
  origin, $x$ on the positive vertical axis, $B_\varrho(s, x)$ onto
  $\overline{B}((0, -\varrho), \varrho)$, and shifted singleton tangent discs onto
  $\overline{B}((0, \delta - \varrho), \varrho)$.
* `infDist_tangentDisc_le_infDist_rhoCut`: for $t \in \mathcal{F}_\varrho$, $x \in T \setminus t$,
  and $z \in E(t, x)$, $\mathrm{infDist}(z, B(t, x)) \le \mathrm{infDist}(z, C(t, x))$.
* `IsAdmissibleCutStep`, `cutStepRadius`, `cutStepRadius_pos`,
  `isAdmissibleCutStep_cutStepRadius`: admissible cut-step predicate and supremal radius
  $\delta(\varrho, \bar{\varrho}) > 0$.
* `erratum_cutStepRadius_no_least_pos`, `erratum_cutStepRadius_concrete_no_least_pos`: downward
  closure on $(0, \infty)$, vanishing infimum, and nonexistence of a smallest positive admissible
  radius (including concrete parameters $\gamma' = 1/5$, $\varrho = 1$, $\bar{\varrho} = 2$).
* `exists_intermediate_rhoConvexFamily_of_hausdorffDist_le`: construction of an intermediate body
  $\bar{r} \in \mathcal{F}_{\bar{\varrho}}$ with $r \cup \Delta \subseteq \bar{r} \subseteq t$ and
  $d(\bar{r} \setminus r) \le \gamma'$ when $d_H(r, t) \le \delta(\varrho, \bar{\varrho})$ and
  $d(\Delta) \le \gamma' / 3$.

## Source correspondence

* `IsAdmissibleCutStep`, `cutStepRadius`: `main.tex` lines
  2129–2131 (`arXiv:2407.03016v1`).
* `infDist_tangentDisc_le_infDist_rhoCut`:  in
  `main.tex` lines 2161–2167 (`arXiv:2407.03016v1`).
* `exists_intermediate_rhoConvexFamily_of_hausdorffDist_le`:  in
  `main.tex` lines 2169–2202 (`arXiv:2407.03016v1`).

## Formalization Notes

* In `main.tex` line 2130 (`arXiv:2407.03016v1`),
  $\delta(\varrho, \bar{\varrho})$ is described in prose as "the smallest positive number" for
  which $\|z\| \ge \gamma' / 3 - \delta$ and $d(z, B((0, -\varrho), \varrho)) \le \delta$ imply
  $z \in B((0, -\bar{\varrho}), \bar{\varrho})$. Because both hypotheses weaken as $\delta$
  decreases, the set of positive admissible parameters is downward-closed on $(0, \infty)$ with
  infimum $0$ and has no least element (`erratum_cutStepRadius_no_least_pos`,
  `erratum_cutStepRadius_concrete_no_least_pos`). Defining `cutStepRadius` via `sSup` (the largest
  positive admissible number) makes $\delta(\varrho, \bar{\varrho}) > 0$ and matches its usage
  $\delta(\varrho, \bar{\varrho}) \ge \delta \ge d(t, r)$ in the proof of Theorem 22 (line 2213).
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2407_03016

/-! ### 1. Metric, Hausdorff-distance, and tangent-frame helpers -/

/-- Exact characterization $\mathrm{infDist}(z, \overline{B}(c, \varrho)) \le \delta \iff
\mathrm{dist}(z, c) \le \varrho + \delta$ for $\varrho > 0$ and $\delta \ge 0$. -/
theorem infDist_closedBall_le_iff {z c : Plane} {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 ≤ δ) :
    Metric.infDist z (Metric.closedBall c ρ) ≤ δ ↔ dist z c ≤ ρ + δ := by
  have hne : (Metric.closedBall c ρ).Nonempty := ⟨c, Metric.mem_closedBall_self hρ.le⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsub : dist z c - ρ ≤ Metric.infDist z (Metric.closedBall c ρ) :=
      (Metric.le_infDist hne).mpr fun w hw ↦ by
        linarith [dist_triangle z w c, Metric.mem_closedBall.mp hw]
    linarith
  · by_cases hmem : dist z c ≤ ρ
    · exact (Metric.infDist_zero_of_mem (Metric.mem_closedBall.mpr hmem)).trans_le hδ
    · push Not at hmem
      have hpos : 0 < ‖z - c‖ := hρ.trans (dist_eq_norm z c ▸ hmem)
      let w : Plane := c + (ρ / ‖z - c‖) • (z - c)
      have hw : w ∈ Metric.closedBall c ρ := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity), div_mul_cancel₀ ρ hpos.ne']
      have hzw : dist z w ≤ δ := by
        have hdiff : z - w = (1 - ρ / ‖z - c‖) • (z - c) := by
          dsimp only [w]; rw [sub_smul, one_smul]; abel
        have h1 : 0 ≤ 1 - ρ / ‖z - c‖ := sub_nonneg.mpr ((div_le_one hpos).mpr
          (dist_eq_norm z c ▸ hmem.le))
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg h1, sub_mul, one_mul,
          div_mul_cancel₀ ρ hpos.ne', ← dist_eq_norm]
        linarith
      exact (Metric.infDist_le_dist_of_mem hw).trans hzw

/-- If $A, B \subseteq \mathbb{R}^2$ are nonempty and bounded and $z \in B$, then
$\mathrm{infDist}(z, A) \le d_H(A, B)$. -/
theorem infDist_le_hausdorffDist_of_mem_right {A B : Set Plane} (hA_ne : A.Nonempty)
    (hB_ne : B.Nonempty) (hA_bdd : Bornology.IsBounded A) (hB_bdd : Bornology.IsBounded B)
    {z : Plane} (hz : z ∈ B) :
    Metric.infDist z A ≤ Metric.hausdorffDist A B := by
  rw [Metric.hausdorffDist_comm]
  exact Metric.infDist_le_hausdorffDist_of_mem hz
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hB_ne hA_ne hB_bdd hA_bdd)

/-- If $\Delta$ is nonempty and bounded with $d(\Delta) \le \sigma$ ($\sigma \ge 0$) and every
$x \in S$ satisfies $\mathrm{infDist}(x, \Delta) \le \sigma$, then $d(S) \le 3\sigma$. -/
theorem diam_le_three_mul_of_forall_infDist_le {S Δ : Set Plane} (hΔ_ne : Δ.Nonempty)
    (hΔ_bdd : Bornology.IsBounded Δ) {σ : ℝ} (hσ : 0 ≤ σ) (hdiam : Metric.diam Δ ≤ σ)
    (hinf : ∀ x ∈ S, Metric.infDist x Δ ≤ σ) :
    Metric.diam S ≤ 3 * σ := by
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨u, hu, hxu⟩ := (Metric.infDist_lt_iff hΔ_ne).mp
    ((hinf x hx).trans_lt (by linarith : σ < σ + ε / 2))
  obtain ⟨v, hv, hyv⟩ := (Metric.infDist_lt_iff hΔ_ne).mp
    ((hinf y hy).trans_lt (by linarith : σ < σ + ε / 2))
  have huv : dist u v ≤ σ := (Metric.dist_le_diam_of_mem hΔ_bdd hu hv).trans hdiam
  have htri1 := dist_triangle x u y
  have htri2 := dist_triangle u v y
  rw [dist_comm y v] at hyv
  linarith

/-- Orthonormal affine coordinate frame adapted to $s$ and $x \notin s$: places $y_0 = P_s x$ at
the origin, the unit vector $u_2 = \|x - y_0\|^{-1}(x - y_0)$ along $(0, 1)$, $B_\varrho(s, x)$
onto $\overline{B}((0, -\varrho), \varrho)$, and the shifted singleton tangent disc
$B_\varrho(\{y_0 + \delta u_2\}, x)$ onto $\overline{B}((0, \delta - \varrho), \varrho)$ for
$\delta < \|x - y_0\|$. -/
theorem exists_tangentDisc_coord_frame {s : Set Plane} (hs_ne : s.Nonempty) (hs_cl : IsClosed s)
    (hs_cv : Convex ℝ s) {x : Plane} (hx : x ∉ s) :
    ∃ e : Plane ≃ₗᵢ[ℝ] Plane,
      let y₀ := minDistProj s x
      let χ := ‖x - y₀‖
      let u₂ := χ⁻¹ • (x - y₀)
      let φ := affHomeo y₀ e
      φ 0 = y₀ ∧
      (∀ τ : ℝ, φ (pt 0 τ) = y₀ + τ • u₂) ∧
      φ (pt 0 χ) = x ∧
      (∀ ρ : ℝ, φ '' Metric.closedBall (pt 0 (-ρ)) ρ = tangentDisc ρ s x) ∧
      (∀ δ ρ : ℝ, δ < χ →
        φ '' Metric.closedBall (pt 0 (δ - ρ)) ρ = tangentDisc ρ {y₀ + δ • u₂} x) := by
  set y₀ : Plane := minDistProj s x
  have hxy_ne : y₀ ≠ x := minDistProj_ne_self_of_notMem hs_ne hs_cl hs_cv hx
  set χ : ℝ := ‖x - y₀‖
  have hχ_pos : 0 < χ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy_ne.symm)
  set u₂ : Plane := χ⁻¹ • (x - y₀)
  have hu₂_norm : ‖u₂‖ = 1 := by
    dsimp only [u₂]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hχ_pos.ne']
  have hu₂_sq : u₂ 0 ^ 2 + u₂ 1 ^ 2 = 1 := by
    have h1 : ‖u₂‖ ^ 2 = 1 := by rw [hu₂_norm, one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h1
  let u₁ : Plane := pt (-u₂ 1) (u₂ 0)
  have hu₁_norm : ‖u₁‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by dsimp only [u₁]; rw [norm_sq_pt]; linear_combination hu₂_sq)
  have hu₁₂ : ⟪u₁, u₂⟫ = 0 := by
    dsimp only [u₁]; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring
  let e : Plane ≃ₗᵢ[ℝ] Plane := orthoLIE u₁ u₂ hu₁_norm hu₂_norm hu₁₂
  have haxis : ∀ τ : ℝ, affHomeo y₀ e (pt 0 τ) = y₀ + τ • u₂ := fun τ ↦ by
    simp [affHomeo_apply, e, orthoLIE_apply]
  refine ⟨e, by simp [affHomeo_apply], haxis, ?_, fun ρ ↦ ?_, fun δ ρ hδ ↦ ?_⟩
  · rw [haxis χ]
    dsimp only [u₂]; rw [smul_smul, mul_inv_cancel₀ hχ_pos.ne', one_smul]; abel
  · rw [affHomeo_image_closedBall, haxis (-ρ), tangentDisc_def]; congr 1
    dsimp only [y₀, χ, u₂]
    rw [neg_smul, smul_smul, div_eq_mul_inv]; abel
  · rw [affHomeo_image_closedBall, haxis (δ - ρ), tangentDisc_def, minDistProj_singleton]; congr 1
    have hdiff : x - (y₀ + δ • u₂) = (χ - δ) • u₂ := by
      have hx_eq : x - y₀ = χ • u₂ := by
        dsimp only [u₂]; rw [smul_smul, mul_inv_cancel₀ hχ_pos.ne', one_smul]
      rw [show x - (y₀ + δ • u₂) = (x - y₀) - δ • u₂ by abel, hx_eq, ← sub_smul]
    have hpos : 0 < χ - δ := sub_pos.mpr hδ
    have hnorm : ‖x - (y₀ + δ • u₂)‖ = χ - δ := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg hpos.le, hu₂_norm, mul_one]
    have h1 : (ρ / (χ - δ)) • ((χ - δ) • u₂) = ρ • u₂ := by
      rw [smul_smul, div_mul_cancel₀ ρ hpos.ne']
    rw [hnorm, hdiff, h1, sub_smul]; abel

/-! ### 2. Distance comparison on $E(t, x)$ -/

/-- For $t \in \mathcal{F}_\varrho$ ($\varrho \ge 1$) inside $T \in \mathcal{T}$ ($d(T) \le 1$),
$x \in T \setminus t$, and $z \in E(t, x)$, we have
$\mathrm{infDist}(z, B(t, x)) \le \mathrm{infDist}(z, C(t, x))$. -/
theorem infDist_tangentDisc_le_infDist_rhoCut {T : Set Plane} (hT : T ∈ compactConvexBodies)
    (hdiam : Metric.diam T ≤ 1) {ρ : ℝ} (hρ : 1 ≤ ρ) {t : Set Plane}
    (ht : t ∈ rhoConvexFamily T ρ) {x : Plane} (hx : x ∈ T \ t) {z : Plane}
    (hz : z ∈ excisedComponent T ρ t x) :
    Metric.infDist z (tangentDisc ρ t x) ≤ Metric.infDist z (rhoCut T ρ t x) := by
  have ht_ne : t.Nonempty := nonempty_of_mem_compactConvexBodies (mem_rhoConvexFamily_iff.mp ht).1
  have hC_ne : (rhoCut T ρ t x).Nonempty :=
    ht_ne.mono (subset_rhoCut_of_mem_rhoConvexFamily hT hdiam hρ ht hx)
  refine (Metric.le_infDist hC_ne).mpr fun v hv ↦ ?_
  rcases mem_rhoCut_iff.mp hv with ⟨hvT, hv_notE⟩
  have hz_sdiff := excisedComponent_subset_sdiff T ρ t x hz
  by_cases hvB : v ∈ tangentDisc ρ t x
  · exact Metric.infDist_le_dist_of_mem hvB
  · have hmeet : (segment ℝ z v ∩ tangentDisc ρ t x).Nonempty := by
      by_contra hempty
      have hseg_sub : segment ℝ z v ⊆ T \ tangentDisc ρ t x := fun p hp ↦
        ⟨(convex_of_mem_compactConvexBodies hT).segment_subset hz_sdiff.1 hvT hp,
          fun hpB ↦ hempty ⟨p, hp, hpB⟩⟩
      rw [excisedComponent_def] at hz hv_notE
      have hz_eq : connectedComponentIn (T \ tangentDisc ρ t x) z =
          connectedComponentIn (T \ tangentDisc ρ t x) x := (connectedComponentIn_eq hz).symm
      exact hv_notE (hz_eq ▸ (convex_segment z v).isPreconnected.subset_connectedComponentIn
        (left_mem_segment ℝ z v) hseg_sub (right_mem_segment ℝ z v))
    obtain ⟨w, ⟨a, b, ha, hb, hab, rfl⟩, hwB⟩ := hmeet
    have hzw : dist z (a • z + b • v) ≤ dist z v := by
      have hdiff : z - (a • z + b • v) = b • (z - v) := by
        calc z - (a • z + b • v) = (a + b) • z - (a • z + b • v) := by rw [hab, one_smul]
          _ = b • (z - v) := by rw [add_smul, smul_sub]; abel
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hb, ← dist_eq_norm]
      exact mul_le_of_le_one_left dist_nonneg (by linarith)
    exact (Metric.infDist_le_dist_of_mem hwB).trans hzw

/-! ### 3. Cut-step radius $\delta(\varrho, \bar{\varrho})$ and Erratum 3 -/

/-- Admissible cut-step condition for radius $\delta$: every $z \in \mathbb{R}^2$ satisfying
$\|z\| \ge \gamma' / 3 - \delta$ and
$\mathrm{infDist}(z, \overline{B}((0, -\varrho), \varrho)) \le \delta$ belongs to
$\overline{B}((0, -\bar{\varrho}), \bar{\varrho})$. -/
def IsAdmissibleCutStep (γ' ρ ρ_bar δ : ℝ) : Prop :=
  ∀ z : Plane, γ' / 3 - δ ≤ ‖z‖ →
    Metric.infDist z (Metric.closedBall (pt 0 (-ρ)) ρ) ≤ δ →
    z ∈ Metric.closedBall (pt 0 (-ρ_bar)) ρ_bar

theorem isAdmissibleCutStep_def (γ' ρ ρ_bar δ : ℝ) :
    IsAdmissibleCutStep γ' ρ ρ_bar δ =
      (∀ z : Plane, γ' / 3 - δ ≤ ‖z‖ →
        Metric.infDist z (Metric.closedBall (pt 0 (-ρ)) ρ) ≤ δ →
        z ∈ Metric.closedBall (pt 0 (-ρ_bar)) ρ_bar) := by rfl

@[simp, grind =] theorem isAdmissibleCutStep_iff {γ' ρ ρ_bar δ : ℝ} :
    IsAdmissibleCutStep γ' ρ ρ_bar δ ↔
      ∀ z : Plane, γ' / 3 - δ ≤ ‖z‖ →
        Metric.infDist z (Metric.closedBall (pt 0 (-ρ)) ρ) ≤ δ →
        z ∈ Metric.closedBall (pt 0 (-ρ_bar)) ρ_bar := by rfl

/-- Downward monotonicity: if $\delta' \le \delta$ and $\delta$ is an admissible cut-step radius,
then $\delta'$ is also an admissible cut-step radius. -/
theorem IsAdmissibleCutStep.anti {γ' ρ ρ_bar δ' δ : ℝ} (hle : δ' ≤ δ)
    (h : IsAdmissibleCutStep γ' ρ ρ_bar δ) : IsAdmissibleCutStep γ' ρ ρ_bar δ' :=
  fun z hz_norm hz_inf ↦ h z (by linarith) (hz_inf.trans hle)

/-- Supremal positive admissible cut-step radius $\delta(\varrho, \bar{\varrho})$, repairing the
printed word "smallest" in line 2130 of `arXiv:2407.03016v1`. -/
noncomputable def cutStepRadius (γ' ρ ρ_bar : ℝ) : ℝ :=
  sSup { δ : ℝ | 0 < δ ∧ IsAdmissibleCutStep γ' ρ ρ_bar δ }

theorem cutStepRadius_def (γ' ρ ρ_bar : ℝ) :
    cutStepRadius γ' ρ ρ_bar = sSup { δ : ℝ | 0 < δ ∧ IsAdmissibleCutStep γ' ρ ρ_bar δ } := by rfl

private theorem exists_pos_isAdmissibleCutStep {γ' ρ ρ_bar : ℝ} (hγ' : 0 < γ') (hρ : 0 < ρ)
    (hρ_lt : ρ < ρ_bar) : ∃ δ₀ > 0, IsAdmissibleCutStep γ' ρ ρ_bar δ₀ := by
  have hρ_bar_pos : 0 < ρ_bar := hρ.trans hρ_lt
  have hdiff_pos : 0 < ρ_bar - ρ := sub_pos.mpr hρ_lt
  let σ : ℝ := γ' / 3
  have hσ : 0 < σ := by positivity
  let K : ℝ := ρ * (2 * ρ + σ) + 2 * (ρ_bar - ρ) * (ρ + σ)
  have hK : 0 < K := by positivity
  let δ₀ : ℝ := min (σ / 2) ((ρ_bar - ρ) * σ ^ 2 / (2 * K))
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hσ) (by positivity)
  have hδ₀_σ : δ₀ ≤ σ / 2 := min_le_left _ _
  have hδ₀_K : K * δ₀ ≤ (ρ_bar - ρ) * σ ^ 2 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right (σ / 2) ((ρ_bar - ρ) * σ ^ 2 / (2 * K)))
      hK.le
    have h2 : K * ((ρ_bar - ρ) * σ ^ 2 / (2 * K)) = (ρ_bar - ρ) * σ ^ 2 / 2 := by field_simp
    linarith
  refine ⟨δ₀, hδ₀_pos, fun z hz_norm hz_inf ↦ ?_⟩
  have hz_c1 : dist z (pt 0 (-ρ)) ≤ ρ + δ₀ :=
    (infDist_closedBall_le_iff hρ hδ₀_pos.le).mp hz_inf
  have hc1_sq : z 0 ^ 2 + (z 1 + ρ) ^ 2 ≤ (ρ + δ₀) ^ 2 := by
    have h1 := (sq_le_sq₀ dist_nonneg (by positivity)).mpr hz_c1
    rwa [← pt_eta z, dist_sq_pt, show z 0 - 0 = z 0 by ring, show z 1 - -ρ = z 1 + ρ by ring] at h1
  have hσ_sub : 0 ≤ σ - δ₀ := by dsimp only [σ] at hσ hδ₀_σ ⊢; linarith
  have hnorm_sq : (σ - δ₀) ^ 2 ≤ z 0 ^ 2 + z 1 ^ 2 := by
    have h1 := (sq_le_sq₀ hσ_sub (norm_nonneg z)).mpr hz_norm
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h1
  have hz1_bound : 2 * ρ * z 1 ≤ 2 * (ρ + σ) * δ₀ - σ ^ 2 := by linarith
  have hδ₀_sq : δ₀ ^ 2 ≤ σ * δ₀ := by
    have := mul_le_mul_of_nonneg_right (hδ₀_σ.trans (by linarith : σ / 2 ≤ σ)) hδ₀_pos.le
    linarith [show δ₀ * δ₀ = δ₀ ^ 2 by ring]
  have hquad1 : z 0 ^ 2 + z 1 ^ 2 + 2 * ρ * z 1 ≤ (2 * ρ + σ) * δ₀ := by linarith
  have htarget_ρ : ρ * (z 0 ^ 2 + (z 1 + ρ_bar) ^ 2 - ρ_bar ^ 2) ≤ 0 := by
    have hid : ρ * (z 0 ^ 2 + (z 1 + ρ_bar) ^ 2 - ρ_bar ^ 2) =
        ρ * (z 0 ^ 2 + z 1 ^ 2 + 2 * ρ * z 1) + (ρ_bar - ρ) * (2 * ρ * z 1) := by ring
    have hm1 := mul_le_mul_of_nonneg_left hquad1 hρ.le
    have hm2 := mul_le_mul_of_nonneg_left hz1_bound hdiff_pos.le
    have hK_eq : ρ * ((2 * ρ + σ) * δ₀) + (ρ_bar - ρ) * (2 * (ρ + σ) * δ₀ - σ ^ 2) =
        K * δ₀ - (ρ_bar - ρ) * σ ^ 2 := by dsimp only [K]; ring
    linarith [show 0 < (ρ_bar - ρ) * σ ^ 2 by positivity]
  have hc2_sq : dist z (pt 0 (-ρ_bar)) ^ 2 ≤ ρ_bar ^ 2 := by
    rw [← pt_eta z, dist_sq_pt, show z 0 - 0 = z 0 by ring, show z 1 - -ρ_bar = z 1 + ρ_bar by ring]
    by_contra hgt; push Not at hgt
    linarith [mul_pos hρ (sub_pos.mpr hgt)]
  exact Metric.mem_closedBall.mpr ((sq_le_sq₀ dist_nonneg hρ_bar_pos.le).mp hc2_sq)

private theorem lt_crit_of_isAdmissibleCutStep {γ' ρ ρ_bar δ : ℝ} (hγ' : 0 < γ') (hρ : 0 < ρ)
    (hρ_bar : 0 ≤ ρ_bar) (hadm : IsAdmissibleCutStep γ' ρ ρ_bar δ) :
    δ < (γ' / 3) ^ 2 / (2 * (ρ + γ' / 3)) := by
  set dc : ℝ := (γ' / 3) ^ 2 / (2 * (ρ + γ' / 3))
  have hdc_pos : 0 < dc := by dsimp only [dc]; positivity
  have hdc_lt_6 : dc < γ' / 6 := by
    dsimp only [dc]
    rw [div_lt_iff₀ (by positivity)]
    have : γ' / 6 * (2 * (ρ + γ' / 3)) = (γ' / 3) ^ 2 + γ' / 3 * ρ := by ring
    linarith [mul_pos (by positivity : 0 < γ' / 3) hρ]
  by_contra hge; push Not at hge
  have hadm_c : IsAdmissibleCutStep γ' ρ ρ_bar dc := hadm.anti hge
  let zc : Plane := pt (γ' / 3 - dc) 0
  have hpos_x : 0 < γ' / 3 - dc := by linarith
  have hzc_norm : γ' / 3 - dc ≤ ‖zc‖ := by
    have h1 : ‖zc‖ ^ 2 = (γ' / 3 - dc) ^ 2 := by dsimp only [zc]; rw [norm_sq_pt]; ring
    exact ((sq_eq_sq₀ (norm_nonneg zc) hpos_x.le).mp h1).ge
  have hzc_dist : dist zc (pt 0 (-ρ)) ≤ ρ + dc := by
    refine (sq_le_sq₀ dist_nonneg (by positivity)).mp ?_
    dsimp only [zc]; rw [dist_sq_pt]
    have hid : (γ' / 3 - dc - 0) ^ 2 + (0 - -ρ) ^ 2 = (ρ + dc) ^ 2 := by
      dsimp only [dc]; field_simp; ring
    linarith
  have hzc_B2 := Metric.mem_closedBall.mp
    (hadm_c zc hzc_norm ((infDist_closedBall_le_iff hρ hdc_pos.le).mpr hzc_dist))
  have hsq := (sq_le_sq₀ dist_nonneg hρ_bar).mpr hzc_B2
  dsimp only [zc] at hsq; rw [dist_sq_pt] at hsq
  linarith [sq_pos_of_pos hpos_x]

/-- For $\gamma' > 0$, $\varrho \ge 1$, and $\varrho < \bar{\varrho}$, the set of positive
admissible cut-step radii is nonempty, downward closed on $(0, \infty)$, has infimum $0$, and
admits no smallest element. -/
theorem erratum_cutStepRadius_no_least_pos {γ' ρ ρ_bar : ℝ} (hγ' : 0 < γ') (hρ : 1 ≤ ρ)
    (hρ_lt : ρ < ρ_bar) :
    let S := { δ : ℝ | 0 < δ ∧ IsAdmissibleCutStep γ' ρ ρ_bar δ }
    S.Nonempty ∧
    (∀ δ' δ, 0 < δ' → δ' ≤ δ → δ ∈ S → δ' ∈ S) ∧
    sInf S = 0 ∧
    ¬ ∃ δ, IsLeast S δ := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  set S := { δ : ℝ | 0 < δ ∧ IsAdmissibleCutStep γ' ρ ρ_bar δ }
  obtain ⟨δ₀, hδ₀_pos, hδ₀_adm⟩ := exists_pos_isAdmissibleCutStep hγ' hρ_pos hρ_lt
  have hS_ne : S.Nonempty := ⟨δ₀, hδ₀_pos, hδ₀_adm⟩
  have hdown : ∀ δ' δ, 0 < δ' → δ' ≤ δ → δ ∈ S → δ' ∈ S :=
    fun δ' _ hpos hle hd ↦ ⟨hpos, hd.2.anti hle⟩
  have hbdd_below : BddBelow S := ⟨0, fun _ hd ↦ hd.1.le⟩
  have hsInf : sInf S = 0 := by
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (le_csInf hS_ne fun _ hd ↦ hd.1.le)
    let d := min (δ₀ / 2) (ε / 2)
    have hd_pos : 0 < d := lt_min (half_pos hδ₀_pos) (half_pos hε)
    have hd_S : d ∈ S := hdown d δ₀ hd_pos ((min_le_left _ _).trans (half_le_self hδ₀_pos.le))
      ⟨hδ₀_pos, hδ₀_adm⟩
    exact (csInf_le hbdd_below hd_S).trans_lt
      (by dsimp only [d]; linarith [min_le_right (δ₀ / 2) (ε / 2)])
  refine ⟨hS_ne, hdown, hsInf, ?_⟩
  rintro ⟨δ, ⟨hδ_pos, hδ_adm⟩, hδ_min⟩
  have hhalf : δ / 2 ∈ S := ⟨half_pos hδ_pos, hδ_adm.anti (half_le_self hδ_pos.le)⟩
  linarith [hδ_min hhalf]

/-- For $\gamma' = 1 / 5$, $\varrho = 1$, and $\bar{\varrho} = 2$, there is no smallest positive
admissible cut-step radius. -/
theorem erratum_cutStepRadius_concrete_no_least_pos :
    ¬ ∃ δ, IsLeast { d : ℝ | 0 < d ∧ IsAdmissibleCutStep (1 / 5) 1 2 d } δ :=
  (erratum_cutStepRadius_no_least_pos (by norm_num) le_rfl (by norm_num)).2.2.2

/-- For $\gamma' > 0$, $\varrho \ge 1$, and $\varrho < \bar{\varrho}$, the supremal admissible
cut-step radius satisfies $0 < \delta(\varrho, \bar{\varrho}) < \gamma' / 6$. -/
theorem cutStepRadius_pos {γ' ρ ρ_bar : ℝ} (hγ' : 0 < γ') (hρ : 1 ≤ ρ) (hρ_lt : ρ < ρ_bar) :
    0 < cutStepRadius γ' ρ ρ_bar ∧ cutStepRadius γ' ρ ρ_bar < γ' / 6 := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hρ_bar_pos : 0 < ρ_bar := hρ_pos.trans hρ_lt
  set S := { δ : ℝ | 0 < δ ∧ IsAdmissibleCutStep γ' ρ ρ_bar δ }
  set dc : ℝ := (γ' / 3) ^ 2 / (2 * (ρ + γ' / 3))
  have hdc_lt_6 : dc < γ' / 6 := by
    dsimp only [dc]; rw [div_lt_iff₀ (by positivity)]
    have : γ' / 6 * (2 * (ρ + γ' / 3)) = (γ' / 3) ^ 2 + γ' / 3 * ρ := by ring
    linarith [mul_pos (by positivity : 0 < γ' / 3) hρ_pos]
  have hbdd : BddAbove S := ⟨dc, fun _ hd ↦
    (lt_crit_of_isAdmissibleCutStep hγ' hρ_pos hρ_bar_pos.le hd.2).le⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_adm⟩ := exists_pos_isAdmissibleCutStep hγ' hρ_pos hρ_lt
  have hpos : 0 < cutStepRadius γ' ρ ρ_bar :=
    hδ₀_pos.trans_le (le_csSup hbdd ⟨hδ₀_pos, hδ₀_adm⟩)
  have hle_dc : cutStepRadius γ' ρ ρ_bar ≤ dc :=
    csSup_le ⟨δ₀, hδ₀_pos, hδ₀_adm⟩ fun _ hd ↦
      (lt_crit_of_isAdmissibleCutStep hγ' hρ_pos hρ_bar_pos.le hd.2).le
  exact ⟨hpos, hle_dc.trans_lt hdc_lt_6⟩

/-- When $0 < \gamma' \le 6\varrho$, $1 \le \varrho$, and $\varrho < \bar{\varrho}$, the supremum
`cutStepRadius γ' ρ ρ_bar` is itself an admissible cut-step radius. -/
theorem isAdmissibleCutStep_cutStepRadius {γ' ρ ρ_bar : ℝ} (hγ' : 0 < γ')
    (hγ'_hi : γ' ≤ 6 * ρ) (hρ : 1 ≤ ρ) (hρ_lt : ρ < ρ_bar) :
    IsAdmissibleCutStep γ' ρ ρ_bar (cutStepRadius γ' ρ ρ_bar) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  rcases cutStepRadius_pos hγ' hρ hρ_lt with ⟨hδ_pos, hδ_lt6⟩
  set δm : ℝ := cutStepRadius γ' ρ ρ_bar
  set c₁ : Plane := pt 0 (-ρ)
  set c₂ : Plane := pt 0 (-ρ_bar)
  have hmem_of_strict : ∀ w : Plane, γ' / 3 - δm < ‖w‖ → dist w c₁ < ρ + δm →
      w ∈ Metric.closedBall c₂ ρ_bar := fun w hw_norm hw_dist ↦ by
    let δ' : ℝ := max (δm / 2) (max (γ' / 3 - ‖w‖) (dist w c₁ - ρ))
    have hδ'_lt : δ' < δm := max_lt (half_lt_self hδ_pos) (max_lt (by linarith) (by linarith))
    obtain ⟨δ, ⟨hδ_p, hδ_adm⟩, hδ'_lt_δ⟩ := exists_lt_of_lt_csSup
      (erratum_cutStepRadius_no_least_pos hγ' hρ hρ_lt).1 hδ'_lt
    have h1 : γ' / 3 - ‖w‖ ≤ δ :=
      ((le_max_left _ _).trans (le_max_right (δm / 2) _)).trans hδ'_lt_δ.le
    have h2 : dist w c₁ - ρ ≤ δ :=
      ((le_max_right _ _).trans (le_max_right (δm / 2) _)).trans hδ'_lt_δ.le
    exact hδ_adm w (by linarith) ((infDist_closedBall_le_iff hρ_pos hδ_p.le).mpr (by linarith))
  intro z hz_norm hz_inf
  have hz_dist : dist z c₁ ≤ ρ + δm := (infDist_closedBall_le_iff hρ_pos hδ_pos.le).mp hz_inf
  have hz_pos : 0 < ‖z‖ := by linarith
  by_cases hzc₁ : z = c₁
  · subst hzc₁
    rw [Metric.mem_closedBall]
    have hd : dist c₁ c₂ = ρ_bar - ρ := (sq_eq_sq₀ dist_nonneg (by linarith)).mp
      (by dsimp only [c₁, c₂]; rw [dist_sq_pt]; ring)
    linarith
  refine Metric.mem_closedBall.mpr (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  suffices hex : ∃ w : Plane, dist w z < ε ∧ w ∈ Metric.closedBall c₂ ρ_bar by
    obtain ⟨w, hwz, hwB⟩ := hex
    linarith [dist_triangle z w c₂, dist_comm w z, Metric.mem_closedBall.mp hwB]
  rcases lt_or_eq_of_le hz_norm with hnorm_lt | hnorm_eq
  · have hzc₁_pos : 0 < ‖c₁ - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hzc₁))
    set a₁ : ℝ := (‖z‖ - (γ' / 3 - δm)) / (2 * ‖c₁ - z‖)
    set a₂ : ℝ := ε / (2 * ‖c₁ - z‖)
    let τ : ℝ := min (1 / 2) (min a₁ a₂)
    have hτ_pos : 0 < τ := lt_min (by norm_num)
      (lt_min (div_pos (by linarith) (by positivity)) (div_pos hε (by positivity)))
    have hτ_lt1 : τ < 1 := (min_le_left (1 / 2) (min a₁ a₂)).trans_lt (by norm_num)
    have hτ_a₁ : τ ≤ a₁ := (min_le_right (1 / 2) (min a₁ a₂)).trans (min_le_left a₁ a₂)
    have hτ_a₂ : τ ≤ a₂ := (min_le_right (1 / 2) (min a₁ a₂)).trans (min_le_right a₁ a₂)
    let w : Plane := z + τ • (c₁ - z)
    have hwz : ‖w - z‖ = τ * ‖c₁ - z‖ := by
      dsimp only [w]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ_pos.le]
    have hwz_ε : dist w z < ε := by
      rw [dist_eq_norm, hwz]
      have hle := mul_le_mul_of_nonneg_right hτ_a₂ hzc₁_pos.le
      dsimp only [a₂] at hle
      have hsimp : ε / (2 * ‖c₁ - z‖) * ‖c₁ - z‖ = ε / 2 := by field_simp
      linarith
    have hw_norm : γ' / 3 - δm < ‖w‖ := by
      have htri : ‖z‖ - ‖w - z‖ ≤ ‖w‖ := by
        have := norm_add_le w (z - w); rw [add_sub_cancel, norm_sub_rev] at this; linarith
      have hle := mul_le_mul_of_nonneg_right hτ_a₁ hzc₁_pos.le
      dsimp only [a₁] at hle
      have hsimp : (‖z‖ - (γ' / 3 - δm)) / (2 * ‖c₁ - z‖) * ‖c₁ - z‖ =
          (‖z‖ - (γ' / 3 - δm)) / 2 := by field_simp
      linarith
    have hw_c₁ : dist w c₁ < ρ + δm := by
      have hdiff : w - c₁ = (1 - τ) • (z - c₁) := by
        ext i; dsimp only [w]
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm]
      have hlt : (1 - τ) * dist z c₁ < 1 * dist z c₁ :=
        mul_lt_mul_of_pos_right (by linarith) (dist_pos.mpr hzc₁)
      linarith
    exact ⟨w, hwz_ε, hmem_of_strict w hw_norm hw_c₁⟩
  · rcases lt_or_eq_of_le hz_dist with hdist_lt | hdist_eq
    · set b₁ : ℝ := (ρ + δm - dist z c₁) / (2 * ‖z‖)
      set b₂ : ℝ := ε / (2 * ‖z‖)
      let τ : ℝ := min b₁ b₂
      have hτ_pos : 0 < τ :=
        lt_min (div_pos (by linarith) (by positivity)) (div_pos hε (by positivity))
      let w : Plane := (1 + τ) • z
      have hwz : ‖w - z‖ = τ * ‖z‖ := by
        have h1 : w - z = τ • z := by dsimp only [w]; rw [add_smul, one_smul]; abel
        rw [h1, norm_smul, Real.norm_of_nonneg hτ_pos.le]
      have hwz_ε : dist w z < ε := by
        rw [dist_eq_norm, hwz]
        have hle : τ * ‖z‖ ≤ b₂ * ‖z‖ := mul_le_mul_of_nonneg_right (min_le_right b₁ b₂) hz_pos.le
        dsimp only [b₂] at hle
        have hsimp : ε / (2 * ‖z‖) * ‖z‖ = ε / 2 := by field_simp
        linarith
      have hw_norm : γ' / 3 - δm < ‖w‖ := by
        dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul]
        linarith [mul_pos hτ_pos hz_pos]
      have hw_c₁ : dist w c₁ < ρ + δm := by
        have htri := dist_triangle w z c₁
        rw [dist_eq_norm w z, hwz] at htri
        have hle : τ * ‖z‖ ≤ b₁ * ‖z‖ := mul_le_mul_of_nonneg_right (min_le_left b₁ b₂) hz_pos.le
        dsimp only [b₁] at hle
        have hsimp : (ρ + δm - dist z c₁) / (2 * ‖z‖) * ‖z‖ = (ρ + δm - dist z c₁) / 2 := by
          field_simp
        linarith
      exact ⟨w, hwz_ε, hmem_of_strict w hw_norm hw_c₁⟩
    · have hz0_ne : z 0 ≠ 0 := fun hz0 ↦ by
        have hz_norm_abs : |z 1| = γ' / 3 - δm := by
          have h1 : ‖z‖ ^ 2 = z 1 ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hz0]; ring
          exact (sq_eq_sq₀ (abs_nonneg _) (by linarith)).mp (by rw [sq_abs, ← h1, ← hnorm_eq])
        have hz_pt : z = pt 0 (z 1) := by conv_lhs => rw [← pt_eta z]; rw [hz0]
        have hz_c1_abs : |z 1 + ρ| = ρ + δm := by
          have h1 : dist z c₁ ^ 2 = (z 1 + ρ) ^ 2 := by
            conv_lhs => rw [hz_pt]
            dsimp only [c₁]; rw [dist_sq_pt]; ring
          exact (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp (by rw [sq_abs, ← h1, hdist_eq])
        rcases le_or_gt 0 (z 1) with hz1_nn | hz1_neg
        · rw [abs_of_nonneg hz1_nn] at hz_norm_abs
          rw [abs_of_nonneg (by linarith)] at hz_c1_abs
          linarith
        · rw [abs_of_neg hz1_neg] at hz_norm_abs
          have hlo : -(ρ + δm) < z 1 + ρ := by linarith
          have hhi : z 1 + ρ < ρ + δm := by linarith
          linarith [abs_lt.mpr ⟨hlo, hhi⟩]
      have hz0_sq : 0 < z 0 ^ 2 := sq_pos_of_ne_zero hz0_ne
      let v : Plane := pt (z 0 * (z 1 + ρ / 2)) (-(z 0 ^ 2))
      have hzv : ⟪z, v⟫ = ρ / 2 * z 0 ^ 2 := by
        conv_lhs => rw [← pt_eta z]
        dsimp only [v]; rw [inner_pt]; ring
      have hczv : ⟪c₁ - z, v⟫ = ρ / 2 * z 0 ^ 2 := by
        have hdiff : c₁ - z = pt (-z 0) (-ρ - z 1) := by
          ext i; fin_cases i <;> simp [c₁]
        rw [hdiff]; dsimp only [v]; rw [inner_pt]; ring
      let D : ℝ := ‖v‖ ^ 2 + 1
      have hD_pos : 0 < D := by positivity
      set c₁_step : ℝ := ρ * z 0 ^ 2 / (2 * D)
      set c₂_step : ℝ := ε / (2 * (‖v‖ + 1))
      let τ : ℝ := min c₁_step c₂_step
      have hτ_pos : 0 < τ :=
        lt_min (div_pos (by positivity) (by positivity)) (div_pos hε (by positivity))
      let w : Plane := z + τ • v
      have hwz_ε : dist w z < ε := by
        rw [dist_eq_norm]; dsimp only [w]; rw [add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hτ_pos.le]
        have hle : τ * (‖v‖ + 1) ≤ c₂_step * (‖v‖ + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right c₁_step c₂_step) (by positivity)
        dsimp only [c₂_step] at hle
        have hsimp : ε / (2 * (‖v‖ + 1)) * (‖v‖ + 1) = ε / 2 := by field_simp
        have hlt : τ * ‖v‖ ≤ τ * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hτ_pos.le
        linarith
      have hw_norm : γ' / 3 - δm < ‖w‖ := (sq_lt_sq₀ (by linarith) (norm_nonneg w)).mp <| by
        dsimp only [w]
        rw [norm_add_sq_real, ← hnorm_eq, real_inner_smul_right, hzv, norm_smul,
          Real.norm_of_nonneg hτ_pos.le, mul_pow]
        have : 0 < 2 * (τ * (ρ / 2 * z 0 ^ 2)) := by positivity
        linarith [sq_nonneg (τ * ‖v‖)]
      have hw_c₁ : dist w c₁ < ρ + δm := (sq_lt_sq₀ dist_nonneg (by positivity)).mp <| by
        rw [dist_eq_norm]
        have hdiff : w - c₁ = (z - c₁) + τ • v := by dsimp only [w]; abel
        have hinner : ⟪z - c₁, v⟫ = -(ρ / 2 * z 0 ^ 2) := by
          rw [show z - c₁ = -(c₁ - z) by abel, inner_neg_left, hczv]
        have hzc1_norm : ‖z - c₁‖ = ρ + δm := dist_eq_norm z c₁ ▸ hdist_eq
        rw [hdiff, norm_add_sq_real, hzc1_norm, real_inner_smul_right, hinner, norm_smul,
          Real.norm_of_nonneg hτ_pos.le, mul_pow]
        have hτD : τ * ‖v‖ ^ 2 < ρ * z 0 ^ 2 := by
          have h1 : τ * D ≤ c₁_step * D :=
            mul_le_mul_of_nonneg_right (min_le_left c₁_step c₂_step) hD_pos.le
          dsimp only [c₁_step] at h1
          have hsimp : ρ * z 0 ^ 2 / (2 * D) * D = ρ * z 0 ^ 2 / 2 := by field_simp
          have h2 : τ * ‖v‖ ^ 2 < τ * D :=
            mul_lt_mul_of_pos_left (by dsimp only [D]; linarith) hτ_pos
          linarith [mul_pos hρ_pos hz0_sq]
        have hneg : 2 * (τ * -(ρ / 2 * z 0 ^ 2)) + τ ^ 2 * ‖v‖ ^ 2 =
            τ * (τ * ‖v‖ ^ 2 - ρ * z 0 ^ 2) := by ring
        linarith [mul_neg_of_pos_of_neg hτ_pos (sub_neg.mpr hτD)]
      exact ⟨w, hwz_ε, hmem_of_strict w hw_norm hw_c₁⟩

/-! ### 4. Single-cell intermediate $\bar{\varrho}$-convex body -/

/-- For $T \in \mathcal{T}$ ($d(T) \le 1$), $\gamma' > 0$, $1 \le \varrho < \bar{\varrho}$,
$r, t \in \mathcal{F}_\varrho$ with $r \subseteq t$, $\Delta \subseteq t \setminus r$,
$d_H(r, t) \le \delta(\varrho, \bar{\varrho})$, and $d(\Delta) \le \gamma' / 3$, there exists
$\bar{r} \in \mathcal{F}_{\bar{\varrho}}$ satisfying $r \cup \Delta \subseteq \bar{r} \subseteq t$
and $d(\bar{r} \setminus r) \le \gamma'$. -/
theorem exists_intermediate_rhoConvexFamily_of_hausdorffDist_le {T : Set Plane}
    (hT : T ∈ compactConvexBodies) (hdiam : Metric.diam T ≤ 1) {γ' ρ ρ_bar : ℝ} (hγ' : 0 < γ')
    (hρ : 1 ≤ ρ) (hρ_lt : ρ < ρ_bar) {r t Δ : Set Plane} (hr : r ∈ rhoConvexFamily T ρ)
    (ht : t ∈ rhoConvexFamily T ρ) (hrt : r ⊆ t) (hΔ : Δ ⊆ t \ r)
    (hd_rt : Metric.hausdorffDist r t ≤ cutStepRadius γ' ρ ρ_bar)
    (hd_Δ : Metric.diam Δ ≤ γ' / 3) :
    ∃ r_bar ∈ rhoConvexFamily T ρ_bar,
      r ∪ Δ ⊆ r_bar ∧ r_bar ⊆ t ∧ Metric.diam (r_bar \ r) ≤ γ' := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hρ_bar_ge : 1 ≤ ρ_bar := hρ.trans hρ_lt.le
  have hρ_bar_pos : 0 < ρ_bar := zero_lt_one.trans_le hρ_bar_ge
  have hr_bar : r ∈ rhoConvexFamily T ρ_bar := rhoConvexFamily_mono hρ_pos hρ_lt.le hr
  have ht_bar : t ∈ rhoConvexFamily T ρ_bar := rhoConvexFamily_mono hρ_pos hρ_lt.le ht
  rcases mem_rhoConvexFamily_iff.mp hr with ⟨hr_body, _, _⟩
  rcases mem_rhoConvexFamily_iff.mp ht with ⟨ht_body, ht_sub, _⟩
  have hT_bdd := isBounded_of_mem_compactConvexBodies hT
  have hr_ne := nonempty_of_mem_compactConvexBodies hr_body
  have hr_cl := isClosed_of_mem_compactConvexBodies hr_body
  have hr_cv := convex_of_mem_compactConvexBodies hr_body
  have hr_bdd := isBounded_of_mem_compactConvexBodies hr_body
  have ht_ne := nonempty_of_mem_compactConvexBodies ht_body
  have ht_bdd := isBounded_of_mem_compactConvexBodies ht_body
  rcases le_or_gt 1 γ' with hγ'_ge1 | hγ'_lt1
  · refine ⟨t, ht_bar, Set.union_subset hrt (hΔ.trans Set.sdiff_subset), Set.Subset.rfl, ?_⟩
    exact (Metric.diam_mono (Set.sdiff_subset.trans ht_sub) hT_bdd).trans (hdiam.trans hγ'_ge1)
  rcases Δ.eq_empty_or_nonempty with rfl | hΔ_ne
  · refine ⟨r, hr_bar, by simp, hrt, ?_⟩
    rw [sdiff_self, Set.bot_eq_empty, Metric.diam_empty]; exact hγ'.le
  have hΔ_bdd : Bornology.IsBounded Δ := ht_bdd.subset (hΔ.trans Set.sdiff_subset)
  by_cases h_all_close : ∀ x ∈ t \ r, Metric.infDist x Δ ≤ γ' / 3
  · refine ⟨t, ht_bar, Set.union_subset hrt (hΔ.trans Set.sdiff_subset), Set.Subset.rfl, ?_⟩
    have hd3 := diam_le_three_mul_of_forall_infDist_le hΔ_ne hΔ_bdd (by positivity) hd_Δ h_all_close
    linarith
  let S_far : Set Plane := { x ∈ t \ r | γ' / 3 < Metric.infDist x Δ }
  let r_bar : Set Plane := t ∩ ⋂ x ∈ S_far, rhoCut T ρ_bar r x
  have hr_sub_rbar : r ⊆ r_bar := fun p hp ↦
    ⟨hrt hp, Set.mem_iInter₂.mpr fun x hx ↦
      rhoCut_subset_rhoCut hρ_lt.le hr_ne hr_cl hr_cv hx.1.2
        (subset_rhoCut_of_mem_rhoConvexFamily hT hdiam hρ hr ⟨ht_sub hx.1.1, hx.1.2⟩ hp)⟩
  have hr_bar_mem : r_bar ∈ rhoConvexFamily T ρ_bar := by
    obtain ⟨D_t, hDt_sub, ht_eq⟩ := (mem_rhoConvexFamily_iff_exists_biInter_rhoCutFamily hT hdiam
      hρ_bar_ge (rhoConvexFamily_subset_subBodies ht_bar)).mp ht_bar
    let D : Set (Set Plane) := D_t ∪ (fun x ↦ rhoCut T ρ_bar r x) '' S_far
    have hD_sub : D ⊆ rhoCutFamily T ρ_bar := by
      rintro C (hCD | ⟨x, hx, rfl⟩)
      · exact hDt_sub hCD
      · exact rhoCut_mem_rhoCutFamily hρ_bar_pos (rhoConvexFamily_subset_subBodies hr)
          ⟨ht_sub hx.1.1, hx.1.2⟩
    have hr_bar_eq : r_bar = ⋂ C ∈ D ∪ {T}, C := by
      ext p; simp only [r_bar, D, Set.mem_inter_iff, ht_eq, Set.mem_iInter₂, Set.mem_union,
        Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩ C ((hCD | ⟨x, hx, rfl⟩) | hCT)
        · exact h1 C (Or.inl hCD)
        · exact h2 x hx
        · exact hCT ▸ h1 T (Or.inr rfl)
      · intro h
        exact ⟨fun C hC ↦ h C (hC.elim (fun hCD ↦ Or.inl (Or.inl hCD)) Or.inr),
          fun x hx ↦ h _ (Or.inl (Or.inr ⟨x, hx, rfl⟩))⟩
    rw [hr_bar_eq]
    exact biInter_rhoCutFamily_mem_rhoConvexFamily hT hρ_bar_pos hD_sub
      (hr_bar_eq ▸ (interior_nonempty_of_mem_compactConvexBodies hr_body).mono
        (interior_mono hr_sub_rbar))
  have hΔ_sub_rbar : Δ ⊆ r_bar := fun z hzΔ ↦ by
    have hzt : z ∈ t := (hΔ hzΔ).1
    have hzT : z ∈ T := ht_sub hzt
    refine ⟨hzt, Set.mem_iInter₂.mpr fun x hx ↦ ?_⟩
    have hx_Tr : x ∈ T \ r := ⟨ht_sub hx.1.1, hx.1.2⟩
    by_cases hzE : z ∈ excisedComponent T ρ r x
    · set δm : ℝ := cutStepRadius γ' ρ ρ_bar
      have h_adm : IsAdmissibleCutStep γ' ρ ρ_bar δm :=
        isAdmissibleCutStep_cutStepRadius hγ' (by linarith) hρ hρ_lt
      have hz_inf_B : Metric.infDist z (tangentDisc ρ r x) ≤ δm := by
        have h1 := infDist_tangentDisc_le_infDist_rhoCut hT hdiam hρ hr hx_Tr hzE
        have h2 : Metric.infDist z (rhoCut T ρ r x) ≤ Metric.infDist z r :=
          Metric.infDist_le_infDist_of_subset
            (subset_rhoCut_of_mem_rhoConvexFamily hT hdiam hρ hr hx_Tr) hr_ne
        have h3 : Metric.infDist z r ≤ δm :=
          (infDist_le_hausdorffDist_of_mem_right hr_ne ht_ne hr_bdd ht_bdd hzt).trans hd_rt
        linarith
      set y₀ : Plane := minDistProj r x
      have hxy₀ : dist x y₀ ≤ δm := by
        rw [dist_minDistProj_eq_infDist hr_ne hr_cl hr_cv x]
        exact (infDist_le_hausdorffDist_of_mem_right hr_ne ht_ne hr_bdd ht_bdd hx.1.1).trans hd_rt
      have hzy₀_norm : γ' / 3 - δm ≤ dist z y₀ := by
        have htri := Metric.infDist_le_infDist_add_dist (x := x) (y := y₀) (s := Δ)
        have hyz := Metric.infDist_le_dist_of_mem (x := y₀) hzΔ
        rw [dist_comm y₀ z] at hyz
        have hx_far : γ' / 3 < Metric.infDist x Δ := hx.2
        linarith
      obtain ⟨e, hφ0, _, _, hφB, _⟩ := exists_tangentDisc_coord_frame hr_ne hr_cl hr_cv hx.1.2
      let φ : Plane ≃ₜ Plane := affHomeo y₀ e
      have hiso : Isometry φ := isometry_affHomeo y₀ e
      let z' : Plane := φ.symm z
      have hφz' : φ z' = z := φ.apply_symm_apply z
      have hz'_norm : γ' / 3 - δm ≤ ‖z'‖ := by
        have h1 : ‖z'‖ = dist (φ z') (φ 0) := by rw [← dist_zero_right, hiso.dist_eq]
        rw [h1, hφz', hφ0]; exact hzy₀_norm
      have hz'_inf : Metric.infDist z' (Metric.closedBall (pt 0 (-ρ)) ρ) ≤ δm := by
        have h1 := Metric.infDist_image hiso (x := z') (t := Metric.closedBall (pt 0 (-ρ)) ρ)
        rw [hφz', hφB ρ] at h1; linarith
      have hz_Bbar : z ∈ tangentDisc ρ_bar r x := by
        rw [← hφB ρ_bar]; exact ⟨z', h_adm z' hz'_norm hz'_inf, hφz'⟩
      exact inter_tangentDisc_subset_rhoCut T ρ_bar r x ⟨hzT, hz_Bbar⟩
    · exact rhoCut_subset_rhoCut hρ_lt.le hr_ne hr_cl hr_cv hx.1.2 (mem_rhoCut_iff.mpr ⟨hzT, hzE⟩)
  have hdiam_diff : Metric.diam (r_bar \ r) ≤ γ' := by
    have hclose : ∀ x ∈ r_bar \ r, Metric.infDist x Δ ≤ γ' / 3 := fun x hx ↦ by
      by_contra hgt; push Not at hgt
      have hx_far : x ∈ S_far := ⟨⟨hx.1.1, hx.2⟩, hgt⟩
      have hx_cut : x ∈ rhoCut T ρ_bar r x := Set.mem_iInter₂.mp hx.1.2 x hx_far
      exact (mem_rhoCut_iff.mp hx_cut).2 (self_mem_excisedComponent hρ_bar_pos hr_ne hr_cl hr_cv
        ⟨ht_sub hx.1.1, hx.2⟩)
    have hd3 := diam_le_three_mul_of_forall_infDist_le hΔ_ne hΔ_bdd (by positivity) hd_Δ hclose
    linarith
  exact ⟨r_bar, hr_bar_mem, Set.union_subset hr_sub_rbar hΔ_sub_rbar, Set.inter_subset_left,
    hdiam_diff⟩

end Papers.arxiv_2407_03016
