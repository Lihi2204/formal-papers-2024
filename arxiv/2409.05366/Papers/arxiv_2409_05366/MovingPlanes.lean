module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiyu Liu, Wenlong Yang, "Asymptotic
   symmetry of solutions for reaction-diffusion equations via elliptic geometry",
   arXiv:2409.05366 (v1), https://arxiv.org/abs/2409.05366. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05366.EllipticGeometry
public import Papers.arxiv_2409_05366.EllipticComparison
public import Papers.arxiv_2409_05366.MaximumPrinciples
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Topology.Order.Compact

/-!
# Method of moving planes in elliptic geometry

Elliptic-cap specializations of Lemmas 3.2 and 3.3, Step 1 (`λ → 1⁻`), the stopping position `λ₀`,
Step 2 (`conformal_nonlinearity_eq_of_comparedSol_eq_zero`, `not_psiLambda_eq_zero_on_ellipticCap`,
`exists_left_shift_of_psiLambda_pos`), the `λ → 0⁺` hyperplane reflection inequality, and `O(N)`
radial symmetry from Liu and Yang (`arXiv:2409.05366v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_05366.strong_parabolic_maximum_principle_ellipticCap_slab` and
  `Papers.arxiv_2409_05366.parabolic_hopf_lemma_geodesicPlane_slab`: elliptic-cap
  specializations of Lemmas 3.2 and 3.3.
* `Papers.arxiv_2409_05366.psiLambda_nonneg_near_one`: Step 1 moving-plane initialization.
* `Papers.arxiv_2409_05366.movingPlaneSet` and `Papers.arxiv_2409_05366.stoppingPosition`:
  admissible moving-plane parameters and stopping position `λ₀`.
* `Papers.arxiv_2409_05366.conformal_nonlinearity_eq_of_comparedSol_eq_zero`,
  `Papers.arxiv_2409_05366.not_psiLambda_eq_zero_on_ellipticCap`, and
  `Papers.arxiv_2409_05366.exists_left_shift_of_psiLambda_pos`: Step 2 core lemmas.
* `Papers.arxiv_2409_05366.reflection_le_of_stoppingPosition_eq_zero` and
  `Papers.arxiv_2409_05366.radial_of_reflection_le`: `λ → 0⁺` hyperplane reflection limit and
  `O(N)` radial symmetry.

## Source correspondence

* `strong_parabolic_maximum_principle_ellipticCap` and `parabolic_hopf_lemma_ellipticCap`:
  `\label{strong_parabolic_maximum_principle}` and `\label{parabolic_hopf_lemma}` in
  `arXiv:2409.05366v1`.
* `psiLambda_nonneg_near_one`: `\label{The_starting_position}` and `\label{result_step1}` in
  `arXiv:2409.05366v1`.
* `movingPlaneSet`, `stoppingPosition`: `\label{lambda0_definition}` in `arXiv:2409.05366v1`.
* `conformal_nonlinearity_eq_of_comparedSol_eq_zero`: `\label{fx_equals_fxlambda}` in
  `arXiv:2409.05366v1` (`main.tex` lines 540–558).
* `reflection_le_of_stoppingPosition_eq_zero`, `radial_of_reflection_le`:
  `\label{phi-x1_geq_phix1}` (`main.tex` lines 607–621) in `arXiv:2409.05366v1`.

## Formalization Notes

None (see `README.md#formalization-notes` Section 2 for the `main.tex` line 551 time-derivative
note).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_05366

open Filter InnerProductSpace Laplacian Metric Set Topology
open scoped Gradient RealInnerProductSpace

/-! ### Section 1: Specializations of Lemmas 3.2 and 3.3 to `Σ_λ` -/

private abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)

private lemma closure_ellipticCap_subset (N : ℕ) (lam : ℝ) :
    closure (ellipticCap N lam) ⊆
      closedBall 0 1 ∩ {x | ellipticRadius lam ≤ ‖x - ellipticCenter N lam‖} :=
  closure_minimal (fun _ hx ↦ ⟨ball_subset_closedBall hx.1, hx.2.le⟩) (isClosed_closedBall.inter
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))

/-- **Lemma 3.2 on a finite slab**: strong parabolic
maximum principle specialized to `ellipticCap N lam`. -/
theorem strong_parabolic_maximum_principle_ellipticCap_slab {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hlam : lam ∈ Ioo 0 1) {t₁ t₂ : ℝ} {z c : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hz_cont : ContinuousOn (Function.uncurry z) (closure (ellipticCap N lam) ×ˢ Icc t₁ t₂))
    (hz_x : ∀ x ∈ ellipticCap N lam, ∀ t ∈ Ioc t₁ t₂, ContDiffAt ℝ 2 (fun y ↦ z y t) x)
    (hz_t : ∀ x ∈ ellipticCap N lam, ∀ t ∈ Ioc t₁ t₂, DifferentiableAt ℝ (z x) t)
    (hz_nonneg : ∀ x ∈ ellipticCap N lam, ∀ t ∈ Ioc t₁ t₂, 0 ≤ z x t)
    (hc_bdd : ∃ M_c ≥ 0, ∀ x ∈ ellipticCap N lam, ∀ t ∈ Ioc t₁ t₂, |c x t| ≤ M_c)
    (hpde : ∀ x ∈ ellipticCap N lam, ∀ t ∈ Ioc t₁ t₂,
      deriv (z x) t - Δ (fun y ↦ z y t) x - c x t * z x t ≥ 0)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ ellipticCap N lam) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioc t₁ t₂) (hz₀ : z x₀ t₀ = 0) :
    ∀ x ∈ ellipticCap N lam, ∀ t ∈ Icc t₁ t₀, z x t = 0 :=
  eq_zero_on_of_parabolic_subsolution_min_slab (isOpen_ellipticCap N lam)
    (isConnected_ellipticCap hN hlam) hz_cont hz_x hz_t hz_nonneg hc_bdd hpde hx₀ ht₀ hz₀

/-- **Lemma 3.2**: strong parabolic maximum
principle on `ellipticCap N lam × [0, ∞)` for a bounded zeroth-order coefficient. -/
theorem strong_parabolic_maximum_principle_ellipticCap {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hlam : lam ∈ Ioo 0 1) {z c : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hz_cont : ContinuousOn (Function.uncurry z) (closure (ellipticCap N lam) ×ˢ Ici 0))
    (hz_x : ∀ x ∈ ellipticCap N lam, ∀ t > 0, ContDiffAt ℝ 2 (fun y ↦ z y t) x)
    (hz_t : ∀ x ∈ ellipticCap N lam, ∀ t > 0, DifferentiableAt ℝ (z x) t)
    (hz_nonneg : ∀ x ∈ ellipticCap N lam, ∀ t > 0, 0 ≤ z x t)
    (hc_bdd : ∃ M_c ≥ 0, ∀ x ∈ ellipticCap N lam, ∀ t > 0, |c x t| ≤ M_c)
    (hpde : ∀ x ∈ ellipticCap N lam, ∀ t > 0,
      deriv (z x) t - Δ (fun y ↦ z y t) x - c x t * z x t ≥ 0)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ ellipticCap N lam) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hz₀ : z x₀ t₀ = 0) :
    ∀ x ∈ ellipticCap N lam, ∀ t ∈ Ioc 0 t₀, z x t = 0 :=
  eq_zero_on_of_parabolic_subsolution_min_ray (isOpen_ellipticCap N lam)
    (isConnected_ellipticCap hN hlam) hz_cont hz_x hz_t hz_nonneg hc_bdd hpde hx₀ ht₀ hz₀

/-- Zero-or-strictly-positive dichotomy on `ellipticCap N lam` at any `t₀ ∈ Ioc t₁ t₂`
(`\label{zlambda0infty_eqiv_0}`–`\label{zlambda0infty_gg_0}`). -/
theorem eq_zero_or_pos_on_ellipticCap_slab {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hlam : lam ∈ Ioo 0 1) {t₁ t₂ : ℝ} {z c : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hz_cont : ContinuousOn (Function.uncurry z) (closure (ellipticCap N lam) ×ˢ Icc t₁ t₂))
    (hz_reg : IsParabolicC21On (ellipticCap N lam) (Icc t₁ t₂) z)
    (hz_nonneg : ∀ x ∈ ellipticCap N lam, ∀ t ∈ Icc t₁ t₂, 0 ≤ z x t)
    (hc_bdd : ∃ M_c ≥ 0, ∀ x ∈ ellipticCap N lam, ∀ t ∈ Icc t₁ t₂, |c x t| ≤ M_c)
    (hpde : ∀ x ∈ ellipticCap N lam, ∀ t ∈ Ioc t₁ t₂,
      deriv (z x) t - Δ (fun y ↦ z y t) x - c x t * z x t ≥ 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc t₁ t₂) :
    (∀ x ∈ ellipticCap N lam, ∀ t ∈ Icc t₁ t₀, z x t = 0) ∨
      (∀ x ∈ ellipticCap N lam, 0 < z x t₀) := by
  by_cases hex : ∃ x₀ ∈ ellipticCap N lam, z x₀ t₀ = 0
  · rcases hex with ⟨x₀, hx₀, hz₀⟩; rcases hc_bdd with ⟨M_c, hMc, hcb⟩
    exact Or.inl (strong_parabolic_maximum_principle_ellipticCap_slab hN hlam hz_cont
      (fun x hx t ht ↦ hz_reg.contDiffAt hx ⟨ht.1.le, ht.2⟩)
      (fun x hx t ht ↦ hz_reg.differentiableAt_time hx ⟨ht.1.le, ht.2⟩)
      (fun x hx t ht ↦ hz_nonneg x hx t ⟨ht.1.le, ht.2⟩)
      ⟨M_c, hMc, fun x hx t ht ↦ hcb x hx t ⟨ht.1.le, ht.2⟩⟩ hpde hx₀ ht₀ hz₀)
  · push Not at hex
    exact Or.inr fun x hx ↦ lt_of_le_of_ne (hz_nonneg x hx t₀ ⟨ht₀.1.le, ht₀.2⟩) (hex x hx).symm

/-- Endpoint specialization (`t₀ = t₂`) of `eq_zero_or_pos_on_ellipticCap_slab`. -/
theorem eq_zero_or_pos_on_ellipticCap_slab_right {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hlam : lam ∈ Ioo 0 1) {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    {z c : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hz_cont : ContinuousOn (Function.uncurry z) (closure (ellipticCap N lam) ×ˢ Icc t₁ t₂))
    (hz_reg : IsParabolicC21On (ellipticCap N lam) (Icc t₁ t₂) z)
    (hz_nonneg : ∀ x ∈ ellipticCap N lam, ∀ t ∈ Icc t₁ t₂, 0 ≤ z x t)
    (hc_bdd : ∃ M_c ≥ 0, ∀ x ∈ ellipticCap N lam, ∀ t ∈ Icc t₁ t₂, |c x t| ≤ M_c)
    (hpde : ∀ x ∈ ellipticCap N lam, ∀ t ∈ Ioc t₁ t₂,
      deriv (z x) t - Δ (fun y ↦ z y t) x - c x t * z x t ≥ 0) :
    (∀ x ∈ ellipticCap N lam, ∀ t ∈ Icc t₁ t₂, z x t = 0) ∨
      (∀ x ∈ ellipticCap N lam, 0 < z x t₂) :=
  eq_zero_or_pos_on_ellipticCap_slab hN hlam hz_cont hz_reg hz_nonneg hc_bdd hpde ⟨ht, le_rfl⟩

private lemma interior_ball_geodesicPlane_of_le {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {x₀ : E N} (hx₀ : x₀ ∈ geodesicPlane N lam) {r : ℝ} (hr_pos : 0 < r)
    (hr_le : r ≤ (1 - ‖x₀‖) / 2) :
    let x' := x₀ - r • unitOuterNormal lam x₀
    ‖x₀ - x'‖ = r ∧ ‖x₀ - x'‖⁻¹ • (x₀ - x') = unitOuterNormal lam x₀ ∧
      (∀ x, ‖x - x'‖ < r → x ∈ ellipticCap N lam) ∧
      closedBall x' r ⊆ closure (ellipticCap N lam) := by
  set R := ellipticRadius lam; set e := ellipticCenter N lam
  set n := unitOuterNormal lam x₀; set x' := x₀ - r • n
  have hR_pos : 0 < R := ellipticRadius_pos hlam
  have hn_norm : ‖n‖ = 1 := by
    simp only [n, unitOuterNormal_def, hx₀.2, R, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (inv_pos.2 hR_pos), inv_mul_cancel₀ hR_pos.ne']
  have hdiff : x₀ - x' = r • n := by simp [x']
  have hnorm_diff : ‖x₀ - x'‖ = r := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg hr_pos.le, hn_norm, mul_one]
  have hx₀_sub_e : x₀ - e = -R • n := by
    rw [show n = -R⁻¹ • (x₀ - e) by simp [n, unitOuterNormal_def, hx₀.2, R, e],
      smul_smul, neg_mul_neg, mul_inv_cancel₀ hR_pos.ne', one_smul]
  have hx'_sub_e : ‖x' - e‖ = R + r := by
    rw [show x' - e = -(R + r) • n by
      rw [show x' - e = (x₀ - e) - r • n by simp [x']; abel, hx₀_sub_e, neg_add_rev, add_smul,
        neg_smul, neg_smul]; abel, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by linarith), hn_norm, mul_one]
  have hcap : ∀ x, ‖x - x'‖ < r → x ∈ ellipticCap N lam := fun x hx ↦ by
    have h1 := (norm_add_le (x₀ + (x' - x₀)) (x - x')).trans
      (add_le_add (norm_add_le x₀ (x' - x₀)) le_rfl)
    have htri := norm_add_le (x - e) (x' - x)
    simp only [add_sub_cancel, sub_add_sub_cancel'] at h1 htri
    rw [norm_sub_rev x' x₀, hnorm_diff] at h1; rw [hx'_sub_e, norm_sub_rev x' x] at htri
    exact ⟨mem_ball_zero_iff.2 (by linarith), by linarith⟩
  refine ⟨hnorm_diff, by rw [hnorm_diff, hdiff, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul],
    hcap, ?_⟩
  rw [← closure_ball x' hr_pos.ne']
  exact closure_mono fun x hx ↦ hcap x (by simpa [mem_ball, dist_eq_norm] using hx)

/-- Every `x₀ ∈ geodesicPlane N lam` lies on `frontier (ellipticCap N lam)` and admits an explicit
interior tangent Euclidean ball inside `ellipticCap N lam` with outer normal
`unitOuterNormal lam x₀`. -/
theorem exists_interior_tangent_ball_geodesicPlane {N : ℕ} (_hN : 2 ≤ N) {lam : ℝ}
    (hlam : lam ∈ Ioo 0 1) {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ geodesicPlane N lam) :
    let ρ := (1 - ‖x₀‖) / 2
    let x' := x₀ - ρ • unitOuterNormal lam x₀
    0 < ρ ∧ x₀ ∈ frontier (ellipticCap N lam) ∧
      ‖x₀ - x'‖ = ρ ∧ ‖x₀ - x'‖⁻¹ • (x₀ - x') = unitOuterNormal lam x₀ ∧
      (∀ x, ‖x - x'‖ < ρ → x ∈ ellipticCap N lam) ∧
      closedBall x' ρ ⊆ closure (ellipticCap N lam) := by
  have hρ : 0 < (1 - ‖x₀‖) / 2 := by have := mem_ball_zero_iff.1 hx₀.1; linarith
  obtain ⟨hnorm, hdir, hcap, hcl⟩ := interior_ball_geodesicPlane_of_le hlam.1 hx₀ hρ le_rfl
  exact ⟨hρ, ⟨hcl (by rw [mem_closedBall, dist_eq_norm]; exact hnorm.le), by
    rw [(isOpen_ellipticCap N lam).interior_eq]; exact fun h ↦ h.2.ne hx₀.2.symm⟩,
    hnorm, hdir, hcap, hcl⟩

/-- Any space-time sphere contained in `closure (ellipticCap N lam) ×ˢ Icc t₁ t₂` and touching
`(x₀, t₀)` with `x₀ ∈ geodesicPlane N lam` has spatial outward unit normal
`unitOuterNormal lam x₀`. -/
theorem outer_sphere_normal_eq_unitOuterNormal {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hlam : lam ∈ Ioo 0 1) {t₁ t₂ t₀ t' R : ℝ} (hR : 0 < R)
    {x₀ x' : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ geodesicPlane N lam)
    (hpass : ‖x₀ - x'‖ ^ 2 + (t₀ - t') ^ 2 = R)
    (hS : ∀ x t, ‖x - x'‖ ^ 2 + (t - t') ^ 2 < R →
      x ∈ closure (ellipticCap N lam) ∧ t ∈ Icc t₁ t₂) :
    x₀ ≠ x' ∧ t₀ ∈ Ioo t₁ t₂ ∧ ‖x₀ - x'‖⁻¹ • (x₀ - x') = unitOuterNormal lam x₀ := by
  have hS_int : ∀ x t, ‖x - x'‖ ^ 2 + (t - t') ^ 2 < R →
      x ∈ ellipticCap N lam ∧ t ∈ Ioo t₁ t₂ := fun x t hxt ↦ by
    have hmem : (x, t) ∈ interior (closure (ellipticCap N lam) ×ˢ Icc t₁ t₂) :=
      interior_maximal (fun p hp ↦ hS p.1 p.2 hp)
        (isOpen_lt (((continuous_fst.sub continuous_const).norm.pow 2).add
          ((continuous_snd.sub continuous_const).pow 2)) continuous_const) hxt
    rwa [interior_prod_eq, interior_closure_ellipticCap_eq hN hlam, interior_Icc] at hmem
  have hx₀_ne : x₀ ≠ x' := fun h ↦ (hS_int x' t' (by simpa using hR)).1.2.ne (h ▸ hx₀.2).symm
  have hx₀_pos : 0 < ‖x₀ - x'‖ := norm_pos_iff.2 (sub_ne_zero.2 hx₀_ne)
  refine ⟨hx₀_ne, (hS_int x' t₀ (by simp; nlinarith [sq_pos_of_pos hx₀_pos])).2, ?_⟩
  set u := x₀ - ellipticCenter N lam; set a := x' - x₀
  have hu_pos : 0 < ‖u‖ := hx₀.2 ▸ ellipticRadius_pos hlam.1
  have ha_pass : ‖a‖ ^ 2 + (t₀ - t') ^ 2 = R := by rw [norm_sub_rev x' x₀]; exact hpass
  have hhalf : ∀ v : E N, 0 < ⟪v, a⟫_ℝ → 0 ≤ ⟪v, u⟫_ℝ := fun v hva ↦ by
    by_contra hvu; push Not at hvu
    have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 fun h0 ↦ by simp [h0] at hva)
    set m : ℝ := min (2 * ⟪v, a⟫_ℝ / ‖v‖ ^ 2) (-2 * ⟪v, u⟫_ℝ / ‖v‖ ^ 2)
    have hm : 0 < m := lt_min (div_pos (by linarith) hv2) (div_pos (by linarith) hv2)
    set s : ℝ := m / 2; have hs : 0 < s := half_pos hm
    have hlt_R : ‖(x₀ + s • v) - x'‖ ^ 2 + (t₀ - t') ^ 2 < R := by
      have h1 : s * ‖v‖ ^ 2 < 2 * ⟪v, a⟫_ℝ :=
        (lt_div_iff₀ hv2).1 ((half_lt_self hm).trans_le (min_le_left _ _))
      rw [show (x₀ + s • v) - x' = s • v - a by simp [a]; abel, norm_sub_sq_real, norm_smul,
        Real.norm_of_nonneg hs.le, real_inner_smul_left]
      nlinarith [ha_pass, mul_lt_mul_of_pos_left h1 hs]
    have hge_R := pow_le_pow_left₀ hu_pos.le (hx₀.2 ▸ (closure_ellipticCap_subset N lam
      (hS (x₀ + s • v) t₀ hlt_R).1).2) 2
    have h2 : s * ‖v‖ ^ 2 < -2 * ⟪v, u⟫_ℝ :=
      (lt_div_iff₀ hv2).1 ((half_lt_self hm).trans_le (min_le_right _ _))
    rw [show (x₀ + s • v) - ellipticCenter N lam = u + s • v by simp [u]; abel, norm_add_sq_real,
      norm_smul, Real.norm_of_nonneg hs.le, real_inner_smul_right, real_inner_comm v u] at hge_R
    nlinarith [mul_lt_mul_of_pos_left h2 hs]
  set α : ℝ := ⟪a, u⟫_ℝ / ‖u‖ ^ 2; set w : E N := a - α • u
  have hwu : ⟪w, u⟫_ℝ = 0 := by
    simp only [w, α, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hu_pos.ne'), sub_self]
  have hw_zero : w = 0 := by
    by_contra hw_ne
    have hw2 : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hw_ne)
    set ε : ℝ := ‖w‖ ^ 2 / (2 * (|α| + 1) * ‖u‖ ^ 2)
    have hε : 0 < ε := div_pos hw2 (by positivity)
    have hwa : ⟪w, a⟫_ℝ = ‖w‖ ^ 2 := by
      rw [show a = w + α • u by simp [w], inner_add_right, real_inner_smul_right, hwu, mul_zero,
        add_zero, real_inner_self_eq_norm_sq]
    have hua : ⟪u, a⟫_ℝ = α * ‖u‖ ^ 2 := by
      rw [real_inner_comm]; exact (div_mul_cancel₀ _ (pow_ne_zero 2 hu_pos.ne')).symm
    have h1 : ε * (α * ‖u‖ ^ 2) ≤ ε * ((|α| + 1) * ‖u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by linarith [le_abs_self α]) (sq_nonneg ‖u‖)) hε.le
    have h2 : ε * ((|α| + 1) * ‖u‖ ^ 2) = ‖w‖ ^ 2 / 2 := by
      dsimp [ε]; field_simp [mul_ne_zero (by positivity : |α| + 1 ≠ 0) (pow_ne_zero 2 hu_pos.ne')]
    have hva : 0 < ⟪w - ε • u, a⟫_ℝ := by
      simp only [inner_sub_left, real_inner_smul_left, hwa, hua]; linarith
    linarith [hhalf (w - ε • u) hva, show ⟪w - ε • u, u⟫_ℝ < 0 by
      simp only [inner_sub_left, real_inner_smul_left, hwu, zero_sub, real_inner_self_eq_norm_sq]
      nlinarith [sq_pos_of_pos hu_pos]]
  have ha_eq : a = α • u := sub_eq_zero.1 hw_zero
  have hα_pos : 0 < α := by
    by_contra hle; push Not at hle
    have hα_neg : α < 0 := lt_of_le_of_ne hle fun h0 ↦ sub_ne_zero.2 hx₀_ne.symm
      (by rw [← show a = x' - x₀ from rfl, ha_eq, h0, zero_smul])
    linarith [hhalf (-u) (by rw [ha_eq, inner_neg_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]; nlinarith [sq_pos_of_pos hu_pos]),
      show ⟪-u, u⟫_ℝ < 0 by rw [inner_neg_left, real_inner_self_eq_norm_sq]
                            nlinarith [sq_pos_of_pos hu_pos]]
  rw [show x₀ - x' = -α • u by rw [← neg_sub x' x₀, ← show a = x' - x₀ from rfl, ha_eq, neg_smul],
    norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hα_pos, unitOuterNormal_def]
  change (α * ‖u‖)⁻¹ • (-α • u) = -‖u‖⁻¹ • u
  rw [smul_smul]; congr 1; field_simp [hα_pos.ne', hu_pos.ne']

/-- **Lemma 3.3**: parabolic Hopf boundary-point lemma on
`ellipticCap N lam × [0, T]` at a boundary minimum `x₀ ∈ geodesicPlane N lam` admitting an
interior space-time sphere. -/
theorem parabolic_hopf_lemma_ellipticCap {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hlam : lam ∈ Ioo 0 1) {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin N)}
    (hx₀ : x₀ ∈ geodesicPlane N lam) {t₀ R₀ : ℝ} (hR₀ : 0 < R₀)
    {x' : EuclideanSpace ℝ (Fin N)} {t' R : ℝ} (hR : 0 < R)
    {z c : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hz_cont : ContinuousOn (Function.uncurry z) (closure (ellipticCap N lam) ×ˢ Icc 0 T))
    (hz_zero : z x₀ t₀ = 0)
    (hz_nonneg : ∀ x ∈ closure (ellipticCap N lam), ∀ t ∈ Icc 0 T, 0 ≤ z x t)
    (hz_pos : ∀ x ∈ ellipticCap N lam, ∀ t ∈ Ioo 0 T,
      ‖x - x₀‖ ^ 2 + (t - t₀) ^ 2 < R₀ ^ 2 → 0 < z x t)
    (hz_x : ∀ x ∈ ellipticCap N lam, ∀ t ∈ Ioo 0 T,
      ‖x - x₀‖ ^ 2 + (t - t₀) ^ 2 < R₀ ^ 2 → ContDiffAt ℝ 2 (fun y ↦ z y t) x)
    (hz_t : ∀ x ∈ ellipticCap N lam, ∀ t ∈ Ioo 0 T,
      ‖x - x₀‖ ^ 2 + (t - t₀) ^ 2 < R₀ ^ 2 → DifferentiableAt ℝ (z x) t)
    (hc_bdd : ∃ M_c ≥ 0, ∀ x ∈ ellipticCap N lam, ∀ t ∈ Ioo 0 T, |c x t| ≤ M_c)
    (hpde : ∀ x ∈ ellipticCap N lam, ∀ t ∈ Ioo 0 T,
      ‖x - x₀‖ ^ 2 + (t - t₀) ^ 2 < R₀ ^ 2 →
      deriv (z x) t - Δ (fun y ↦ z y t) x - c x t * z x t ≥ 0)
    (hpass : ‖x₀ - x'‖ ^ 2 + (t₀ - t') ^ 2 = R)
    (hS : ∀ x t, ‖x - x'‖ ^ 2 + (t - t') ^ 2 < R →
      x ∈ closure (ellipticCap N lam) ∧ t ∈ Icc 0 T)
    (hz_ndiff : DifferentiableWithinAt ℝ
      (fun s : ℝ ↦ z (x₀ + s • unitOuterNormal lam x₀) t₀) (Iic 0) 0) :
    t₀ ∈ Ioo 0 T ∧ normalDeriv (fun x ↦ z x t₀) (unitOuterNormal lam x₀) x₀ < 0 := by
  have hdir := (outer_sphere_normal_eq_unitOuterNormal hN hlam hR hx₀ hpass hS).2.2
  obtain ⟨_, ht₀, hneg⟩ := derivWithin_neg_of_parabolic_subsolution_boundary_min_Icc_zero
    (isOpen_ellipticCap N lam) (interior_closure_ellipticCap_eq hN hlam)
    (exists_interior_tangent_ball_geodesicPlane hN hlam hx₀).2.1 hR₀ hR hz_cont hz_zero
    hz_nonneg hz_pos hz_x hz_t hc_bdd hpde hpass hS (by rwa [hdir])
  exact ⟨ht₀, hdir ▸ hneg⟩

/-- Slab parabolic Hopf lemma along `geodesicPlane N lam`: constructs an interior touching
space-time sphere internally so callers need only supply positivity and PDE hypotheses on
`ellipticCap N lam ×ˢ Ioo t₁ t₂`. -/
theorem parabolic_hopf_lemma_geodesicPlane_slab {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hlam : lam ∈ Ioo 0 1) {t₁ t₂ t₀ : ℝ} (ht₀ : t₀ ∈ Ioo t₁ t₂)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ geodesicPlane N lam)
    {z c : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hz_cont : ContinuousOn (Function.uncurry z) (closure (ellipticCap N lam) ×ˢ Icc t₁ t₂))
    (hz_zero : z x₀ t₀ = 0)
    (hz_pos : ∀ x ∈ ellipticCap N lam, ∀ t ∈ Ioo t₁ t₂, 0 < z x t)
    (hz_x : ∀ x ∈ ellipticCap N lam, ∀ t ∈ Ioo t₁ t₂, ContDiffAt ℝ 2 (fun y ↦ z y t) x)
    (hz_t : ∀ x ∈ ellipticCap N lam, ∀ t ∈ Ioo t₁ t₂, DifferentiableAt ℝ (z x) t)
    (hc_bdd : ∃ M_c ≥ 0, ∀ x ∈ ellipticCap N lam, ∀ t ∈ Ioo t₁ t₂, |c x t| ≤ M_c)
    (hpde : ∀ x ∈ ellipticCap N lam, ∀ t ∈ Ioo t₁ t₂,
      deriv (z x) t - Δ (fun y ↦ z y t) x - c x t * z x t ≥ 0)
    (hz_diff : DifferentiableAt ℝ (fun x ↦ z x t₀) x₀) :
    normalDeriv (fun x ↦ z x t₀) (unitOuterNormal lam x₀) x₀ < 0 := by
  set r_s : ℝ := min ((1 - ‖x₀‖) / 2) (min (t₀ - t₁) (t₂ - t₀) / 2)
  have hrs : 0 < r_s := lt_min (by have := mem_ball_zero_iff.1 hx₀.1; linarith)
    (half_pos (lt_min (sub_pos.2 ht₀.1) (sub_pos.2 ht₀.2)))
  set x' := x₀ - r_s • unitOuterNormal lam x₀
  obtain ⟨hnorm, hdir, hcap, _⟩ :=
    interior_ball_geodesicPlane_of_le hlam.1 hx₀ hrs (min_le_left _ _)
  have hz_nn : ∀ x ∈ closure (ellipticCap N lam), ∀ t ∈ Icc t₁ t₂, 0 ≤ z x t := fun x hx t ht ↦ by
    have hne : (𝓝[ellipticCap N lam ×ˢ Ioo t₁ t₂] (x, t)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (by
        rw [closure_prod_eq, closure_Ioo (ht₀.1.trans ht₀.2).ne]; exact ⟨hx, ht⟩)
    exact ge_of_tendsto
      ((hz_cont (x, t) ⟨hx, ht⟩).mono (prod_mono subset_closure Ioo_subset_Icc_self))
      (eventually_mem_nhdsWithin.mono fun p hp ↦ (hz_pos p.1 hp.1 p.2 hp.2).le)
  have hS : ∀ x t, ‖x - x'‖ ^ 2 + (t - t₀) ^ 2 < r_s ^ 2 →
      x ∈ closure (ellipticCap N lam) ∧ t ∈ Icc t₁ t₂ := fun x t hlt ↦ by
    have ht_lt : |t - t₀| < r_s :=
      (sq_lt_sq₀ (abs_nonneg _) hrs.le).1 (by rw [sq_abs]; nlinarith [sq_nonneg ‖x - x'‖])
    have habs := abs_lt.1 (ht_lt.trans_le (min_le_right _ _))
    exact ⟨subset_closure (hcap x ((sq_lt_sq₀ (norm_nonneg _) hrs.le).1
      (by nlinarith [sq_nonneg (t - t₀)]))),
      by linarith [min_le_left (t₀ - t₁) (t₂ - t₀), habs.1, ht₀.1],
      by linarith [min_le_right (t₀ - t₁) (t₂ - t₀), habs.2, ht₀.2]⟩
  obtain ⟨_, _, hneg⟩ := derivWithin_neg_of_parabolic_subsolution_boundary_min
    (isOpen_ellipticCap N lam) (interior_closure_ellipticCap_eq hN hlam)
    (exists_interior_tangent_ball_geodesicPlane hN hlam hx₀).2.1 one_pos (sq_pos_of_pos hrs)
    hz_cont hz_zero hz_nn (fun x hx t ht _ ↦ hz_pos x hx t ht) (fun x hx t ht _ ↦ hz_x x hx t ht)
    (fun x hx t ht _ ↦ hz_t x hx t ht) hc_bdd (fun x hx t ht _ ↦ hpde x hx t ht)
    (by change ‖x₀ - (x₀ - r_s • unitOuterNormal lam x₀)‖ ^ 2 + _ = _; rw [hnorm]; ring) hS
    (((show DifferentiableAt ℝ (fun x ↦ z x t₀) _ by simpa using hz_diff).comp 0
      ((differentiableAt_const x₀).add (differentiableAt_id.smul_const _))).differentiableWithinAt)
  change derivWithin (fun s : ℝ ↦ z (x₀ + s • (‖x₀ - x'‖⁻¹ • (x₀ - x'))) t₀) (Iic 0) 0 < 0 at hneg
  rwa [hdir] at hneg

/-! ### Section 2: Step 1 (`λ → 1⁻`) and Stopping Position `λ₀` -/

private lemma continuousOn_comparedSol {N : ℕ} (hN : 2 ≤ N) {lam tBar : ℝ}
    (hlam : lam ∈ Ioo 0 1) (htBar : 0 ≤ tBar) {f : ℝ → ℝ → ℝ → ℝ} {u : E N → ℝ → ℝ}
    (hu_sol : IsReactionDiffusionSolution f u) {S : Set (E N)}
    (hS : S ⊆ closedBall 0 1 ∩ {x | ellipticRadius lam ≤ ‖x - ellipticCenter N lam‖}) :
    ContinuousOn (Function.uncurry (comparedSol N lam u)) (S ×ˢ Ici tBar) := by
  have href : ContinuousOn (ellipticReflect lam) S := continuousOn_const.add
    ((continuousOn_const.div ((continuousOn_id.sub continuousOn_const).norm.pow 2) fun x hx ↦
      pow_ne_zero 2 ((ellipticRadius_pos hlam.1).trans_le (hS hx).2).ne').smul
      (continuousOn_id.sub continuousOn_const))
  have hfst : ContinuousOn (fun p : E N × ℝ ↦ ellipticReflect lam p.1) (S ×ˢ Ici tBar) :=
    href.comp (continuousOn_fst : ContinuousOn Prod.fst (S ×ˢ Ici tBar)) fun _ hp ↦ hp.1
  have hcw : ContinuousOn (fun p : E N × ℝ ↦ conformalWeight N p.1) (S ×ˢ Ici tBar) :=
    ((contDiff_conformalWeight N 0).continuous.comp continuous_fst).continuousOn
  exact (hcw.inv₀ fun p _ ↦ conformalWeight_ne_zero N p.1).mul
    ((((contDiff_conformalWeight N 0).continuous.comp_continuousOn hfst).mul
      (hu_sol.continuousOn_closedBall.comp (hfst.prodMk continuousOn_snd) fun p hp ↦
        ⟨ellipticReflect_mem_closedBall_of_closedBall_of_ge hN hlam (hS hp.1).1 (hS hp.1).2,
          htBar.trans hp.2⟩)).sub
      (hcw.mul (hu_sol.continuousOn_closedBall.comp continuousOn_id fun p hp ↦
        ⟨(hS hp.1).1, htBar.trans hp.2⟩)))

private lemma comparedSol_nonneg_on_frontier_ellipticCap {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hlam : lam ∈ Ioo 0 1) {f : ℝ → ℝ → ℝ → ℝ} {u : E N → ℝ → ℝ}
    (hu_sol : IsReactionDiffusionSolution f u) (hu_pos : ∀ x ∈ ball (0 : E N) 1, ∀ t > 0, 0 < u x t)
    {x : E N} (hx : x ∈ frontier (ellipticCap N lam)) {t : ℝ} (ht : 0 < t) :
    0 ≤ comparedSol N lam u x t := by
  rcases frontier_ellipticCap_subset N lam hx with hT | ⟨hsph, hge⟩
  · rw [comparedSol_eq, ellipticReflect_eq_self_of_mem_geodesicPlane hlam.1 hT,
      div_self (by positivity : 1 + ‖x‖ ^ 2 ≠ 0), Real.one_rpow, one_mul, sub_self]
  · rw [comparedSol_eq, hu_sol.zero_on_sphere hsph ht, sub_zero]
    refine mul_nonneg (Real.rpow_nonneg (by positivity) _) ?_
    rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1
      (ellipticReflect_mem_closedBall_of_closedBall_of_ge hN hlam (sphere_subset_closedBall hsph)
        hge)) with hs | hb
    · rw [hu_sol.zero_on_sphere (mem_sphere_zero_iff_norm.2 hs) ht]
    · exact (hu_pos _ (mem_ball_zero_iff.2 hb) t ht).le

private lemma psiLambda_nonneg_of_narrow_subcap {N : ℕ} (hN : 2 ≤ N) {lam M L δ tBar : ℝ}
    (hlam : lam ∈ Ioo 0 1) (hL0 : 0 ≤ L) (hδ : δ ∈ Ioo 0 (narrowWidthThreshold L))
    (htBar : 1 ≤ tBar) {f : ℝ → ℝ → ℝ → ℝ} {u : E N → ℝ → ℝ}
    (hf1 : SatisfiesF1 f) (hf3 : SatisfiesF3 N f) (hu_sol : IsReactionDiffusionSolution f u)
    (hLip : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ u₁ ∈ Icc (-M) M, ∀ u₂ ∈ Icc (-M) M, ∀ t ≥ 0,
      |f r u₁ t - f r u₂ t| ≤ L * |u₁ - u₂|)
    (hu_pos : ∀ x ∈ ball (0 : E N) 1, ∀ t > 0, 0 < u x t)
    (hu_bdd : ∀ x ∈ closedBall (0 : E N) 1, ∀ t ≥ 0, |u x t| ≤ M)
    (hut_nonneg : ∀ x ∈ ball (0 : E N) 1, ∀ t > 0, 0 ≤ deriv (u x) t)
    {Ω : Set (E N)} (hΩ_open : IsOpen Ω) (hΩ_sub : Ω ⊆ ellipticCap N lam)
    (hΩ_ann : ∀ y ∈ Ω, ellipticRadius lam < ‖y - ellipticCenter N lam‖ ∧
      ‖y - ellipticCenter N lam‖ < ellipticRadius lam + δ)
    (hbdry : ∀ y ∈ frontier Ω, ∀ t ≥ tBar, 0 ≤ comparedSol N lam u y t)
    {φ : E N → ℝ} (hφ : φ ∈ omegaLimitSet u) {x : E N} (hx : x ∈ Ω) :
    0 ≤ psiLambda N lam φ x := by
  have ht0 : ∀ {t : ℝ}, tBar ≤ t → 0 ≤ t := fun ht ↦ (zero_le_one.trans htBar).trans ht
  have hz_bdd : ∃ B : ℝ, ∀ y ∈ Ω, ∀ t ≥ tBar, |comparedSol N lam u y t| ≤ B := ⟨2 * M,
    fun y hy t ht ↦ by
      have hyc := hΩ_sub hy; have hlt := norm_ellipticReflect_lt_norm hN hlam hyc
      set q := (1 + ‖ellipticReflect lam y‖ ^ 2) / (1 + ‖y‖ ^ 2); have hq : 0 < q := by positivity
      have hpow : q ^ (((N : ℝ) - 2) / 2) ≤ 1 := Real.rpow_le_one hq.le
        ((div_le_one (by positivity)).2 (by nlinarith [hlt.1, norm_nonneg (ellipticReflect lam y)]))
        (by have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.2 hN; linarith)
      rw [comparedSol_eq]
      have habs : |q ^ (((N : ℝ) - 2) / 2) * u (ellipticReflect lam y) t| ≤ 1 * M := by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hq.le _)]
        exact mul_le_mul hpow (hu_bdd _ (ball_subset_closedBall hlt.2) t (ht0 ht))
          (abs_nonneg _) zero_le_one
      linarith [abs_sub (q ^ (((N : ℝ) - 2) / 2) * u (ellipticReflect lam y) t) (u y t),
        hu_bdd y (ball_subset_closedBall hyc.1) t (ht0 ht)]⟩
  have hcont := continuousOn_comparedSol hN hlam (zero_le_one.trans htBar) hu_sol
    ((closure_mono hΩ_sub).trans (closure_ellipticCap_subset N lam))
  have hz_reg := hu_sol.parabolicC21On.comparedSol hN hlam
  have hnrp := liminf_nonneg_of_narrow_annulus hN L hδ (ellipticCenter N lam)
    (ellipticRadius_pos hlam.1) hΩ_open hΩ_ann tBar hz_bdd hcont.lowerSemicontinuousOn
    (fun y hy t ht ↦ hz_reg.contDiffAt (hΩ_sub hy) ((zero_lt_one.trans_le htBar).trans ht))
    (fun y hy t ht ↦ hz_reg.differentiableAt_time (hΩ_sub hy)
      ((zero_lt_one.trans_le htBar).trans ht))
    (fun y hy t ht ↦ (abs_le.1 (abs_secantCoeff_le hN hlam hL0 hLip (hΩ_sub hy) (ht0 ht.le)
      (hu_bdd y (ball_subset_closedBall (hΩ_sub hy).1) t (ht0 ht.le))
      (hu_bdd _ (ball_subset_closedBall (norm_ellipticReflect_lt_norm hN hlam (hΩ_sub hy)).2) t
        (ht0 ht.le)))).2)
    (fun y hy t ht ↦ parabolic_ineq_comparedSol hN hlam hu_sol hu_pos hut_nonneg hf1 hf3
      y (hΩ_sub hy) t ((zero_lt_one.trans_le htBar).trans ht)) hbdry
  rcases hφ with ⟨_, _, t_seq, ht_top, ht_unif⟩
  have h_comp : Tendsto (fun k ↦ comparedSol N lam u x (t_seq k)) atTop
      (𝓝 (psiLambda N lam φ x)) := by
    simp_rw [comparedSol_eq, psiLambda_def]
    exact (tendsto_const_nhds.mul (ht_unif.tendsto_at (ball_subset_closedBall
      (norm_ellipticReflect_lt_norm hN hlam (hΩ_sub hx)).2))).sub
      (ht_unif.tendsto_at (ball_subset_closedBall (hΩ_sub hx).1))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨T, _, hT⟩ := hnrp.1 ε hε
  linarith [ge_of_tendsto h_comp ((ht_top.eventually (Ici_mem_atTop T)).mono fun k hk ↦
    hT x hx (t_seq k) hk)]

/-- **Step 1**: for `λ < 1` sufficiently close to `1`, every `ω`-limit
profile satisfies `ψ_λ ≥ 0` on `Σ_λ`. -/
theorem psiLambda_nonneg_near_one {N : ℕ} (hN : 2 ≤ N) {f : ℝ → ℝ → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hf1 : SatisfiesF1 f) (hf3 : SatisfiesF3 N f) (hu_sol : IsReactionDiffusionSolution f u)
    (hu_pos : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, 0 < u x t)
    (hu_bdd : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t ≥ 0, |u x t| ≤ M)
    (hut_nonneg : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, 0 ≤ deriv (u x) t) :
    ∃ δ₁ ∈ Ioo (0 : ℝ) 1, ∀ lam ∈ Ioo (1 - δ₁) 1, ∀ φ ∈ omegaLimitSet u,
      ∀ x ∈ ellipticCap N lam, 0 ≤ psiLambda N lam φ x := by
  have hpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  obtain ⟨L, hL0, hLip⟩ := hf1 M hM; set δ : ℝ := narrowWidthThreshold L / 2
  have hδ : δ ∈ Ioo 0 (narrowWidthThreshold L) :=
    ⟨half_pos (narrowWidthThreshold_pos L), half_lt_self (narrowWidthThreshold_pos L)⟩
  set δ₁ : ℝ := min (1 / 2) δ
  have hδ₁ : δ₁ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) hδ.1, (min_le_left _ _).trans_lt (by norm_num)⟩
  refine ⟨δ₁, hδ₁, fun lam hlam_near φ hφ x hx ↦ ?_⟩
  have hlam : lam ∈ Ioo 0 1 := ⟨by linarith [hlam_near.1, hδ₁.2], hlam_near.2⟩
  have hann : ∀ y ∈ ellipticCap N lam, ellipticRadius lam < ‖y - ellipticCenter N lam‖ ∧
      ‖y - ellipticCenter N lam‖ < ellipticRadius lam + δ := fun y hy ↦ ⟨hy.2, by
    have hce : ‖ellipticCenter N lam‖ = (1 - lam ^ 2) / (2 * lam) := by
      rw [ellipticCenter_of_pos hpos, norm_smul, norm_firstBasis hpos, mul_one, Real.norm_eq_abs,
        neg_div, abs_neg, abs_of_pos
          (div_pos (by nlinarith [hlam.1, hlam.2]) (mul_pos two_pos hlam.1))]
    have hsum : 1 + (1 - lam ^ 2) / (2 * lam) = ellipticRadius lam + (1 - lam) := by
      rw [ellipticRadius_def]; field_simp [hlam.1.ne']; ring
    linarith [norm_sub_le y (ellipticCenter N lam), mem_ball_zero_iff.1 hy.1,
      hlam_near.1, min_le_right (1 / 2) δ]⟩
  exact psiLambda_nonneg_of_narrow_subcap hN hlam hL0 hδ le_rfl hf1 hf3 hu_sol hLip hu_pos
    hu_bdd hut_nonneg (isOpen_ellipticCap N lam) Subset.rfl hann
    (fun y hy t ht ↦ comparedSol_nonneg_on_frontier_ellipticCap hN hlam hu_sol hu_pos hy
      (zero_lt_one.trans_le ht)) hφ hx

/-- Admissible moving-plane parameter set. -/
def movingPlaneSet (N : ℕ) (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Set ℝ :=
  {lam ∈ Ico 0 1 | ∀ μ ∈ Ico lam 1, μ > 0 →
    ∀ φ ∈ omegaLimitSet u, ∀ x ∈ ellipticCap N μ, 0 ≤ psiLambda N μ φ x}

/-- Definitional characterization of `movingPlaneSet`. -/
theorem mem_movingPlaneSet_iff (N : ℕ) (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) (lam : ℝ) :
    lam ∈ movingPlaneSet N u ↔ lam ∈ Ico 0 1 ∧ ∀ μ ∈ Ico lam 1, μ > 0 →
      ∀ φ ∈ omegaLimitSet u, ∀ x ∈ ellipticCap N μ, 0 ≤ psiLambda N μ φ x := by rfl

/-- Stopping position `λ₀`. -/
def stoppingPosition (N : ℕ) (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : ℝ :=
  sInf (movingPlaneSet N u)

/-- Definitional unfolding lemma for `stoppingPosition`. -/
theorem stoppingPosition_def (N : ℕ) (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) :
    stoppingPosition N u = sInf (movingPlaneSet N u) := by rfl

/-- The stopping position is nonnegative whenever `movingPlaneSet N u` is nonempty. -/
theorem stoppingPosition_nonneg {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hne : (movingPlaneSet N u).Nonempty) : 0 ≤ stoppingPosition N u :=
  le_csInf hne fun _ h ↦ h.1.1

/-- Under the Step 1 hypotheses, `movingPlaneSet N u` is nonempty. -/
theorem movingPlaneSet_nonempty {N : ℕ} (hN : 2 ≤ N) {f : ℝ → ℝ → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hf1 : SatisfiesF1 f) (hf3 : SatisfiesF3 N f) (hu_sol : IsReactionDiffusionSolution f u)
    (hu_pos : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, 0 < u x t)
    (hu_bdd : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t ≥ 0, |u x t| ≤ M)
    (hut_nonneg : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, 0 ≤ deriv (u x) t) :
    (movingPlaneSet N u).Nonempty := by
  obtain ⟨δ₁, hδ₁, h1⟩ := psiLambda_nonneg_near_one hN hM hf1 hf3 hu_sol hu_pos hu_bdd hut_nonneg
  exact ⟨1 - δ₁ / 2, ⟨by linarith [hδ₁.2], by linarith [hδ₁.1]⟩,
    fun μ hμ _ φ hφ x hx ↦ h1 μ ⟨by linarith [hμ.1, hδ₁.1], hμ.2⟩ φ hφ x hx⟩

/-- Under the Step 1 hypotheses, `0 ≤ stoppingPosition N u ∧ stoppingPosition N u < 1`. -/
theorem stoppingPosition_lt_one {N : ℕ} (hN : 2 ≤ N) {f : ℝ → ℝ → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hf1 : SatisfiesF1 f) (hf3 : SatisfiesF3 N f) (hu_sol : IsReactionDiffusionSolution f u)
    (hu_pos : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, 0 < u x t)
    (hu_bdd : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t ≥ 0, |u x t| ≤ M)
    (hut_nonneg : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, 0 ≤ deriv (u x) t) :
    0 ≤ stoppingPosition N u ∧ stoppingPosition N u < 1 := by
  obtain ⟨lam, hlam⟩ := movingPlaneSet_nonempty hN hM hf1 hf3 hu_sol hu_pos hu_bdd hut_nonneg
  exact ⟨stoppingPosition_nonneg ⟨lam, hlam⟩,
    (csInf_le (⟨0, fun _ h ↦ h.1.1⟩ : BddBelow (movingPlaneSet N u)) hlam).trans_lt hlam.1.2⟩

/-- For every `μ ∈ (stoppingPosition N u, 1)`, `psiLambda N μ φ ≥ 0` on `ellipticCap N μ`. -/
theorem psiLambda_nonneg_of_gt_stoppingPosition {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hne : (movingPlaneSet N u).Nonempty) {μ : ℝ} (hμ : μ ∈ Ioo (stoppingPosition N u) 1)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : φ ∈ omegaLimitSet u)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ ellipticCap N μ) : 0 ≤ psiLambda N μ φ x := by
  obtain ⟨lam, hlam_mem, hlam_lt⟩ := exists_lt_of_csInf_lt hne hμ.1
  exact hlam_mem.2 μ ⟨hlam_lt.le, hμ.2⟩ ((stoppingPosition_nonneg hne).trans_lt hμ.1) φ hφ x hx

private lemma continuousAt_elliptic_geom {N : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam : 0 < lam) :
    ContinuousAt (ellipticCenter N) lam ∧ ContinuousAt ellipticRadius lam := by
  have hne : 2 * lam ≠ 0 := mul_ne_zero two_ne_zero hlam.ne'
  refine ⟨?_, (continuousAt_const.add (continuousAt_id.pow 2)).div
    (continuousAt_const.mul continuousAt_id) hne⟩
  rw [show ellipticCenter N = fun μ ↦ (-(1 - μ ^ 2) / (2 * μ)) • firstBasis N from
    funext fun μ ↦ ellipticCenter_of_pos (lt_of_lt_of_le (by norm_num) hN) μ]
  exact ((continuousAt_const.sub (continuousAt_id.pow 2)).neg.div
    (continuousAt_const.mul continuousAt_id) hne).smul continuousAt_const

private lemma tendsto_ellipticReflect {α : Type*} {l : Filter α} {N : ℕ} (hN : 2 ≤ N)
    {lam_f : α → ℝ} {lam₀ : ℝ} (hlam₀ : 0 < lam₀) {x_f : α → E N} {x₀ : E N}
    (hlam : Tendsto lam_f l (𝓝 lam₀)) (hx : Tendsto x_f l (𝓝 x₀))
    (hx₀ : x₀ ≠ ellipticCenter N lam₀) :
    Tendsto (fun t ↦ ellipticReflect (lam_f t) (x_f t)) l (𝓝 (ellipticReflect lam₀ x₀)) := by
  obtain ⟨hc0, hr0⟩ := continuousAt_elliptic_geom hN hlam₀
  have hc := hc0.tendsto.comp hlam; have hr := hr0.tendsto.comp hlam; have hd := hx.sub hc
  exact hc.add (((hr.pow 2).div (hd.norm.pow 2)
    (pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hx₀)))).smul hd)

private lemma tendsto_psiLambda_of_tendsto {α : Type*} {l : Filter α} {N : ℕ}
    {lam_f : α → ℝ} {lam₀ : ℝ} {φ_f : α → E N → ℝ} {φ₀ : E N → ℝ} {x_f : α → E N} {x₀ : E N}
    (hx : Tendsto x_f l (𝓝 x₀))
    (href : Tendsto (fun t ↦ ellipticReflect (lam_f t) (x_f t)) l (𝓝 (ellipticReflect lam₀ x₀)))
    (hφx : Tendsto (fun t ↦ φ_f t (x_f t)) l (𝓝 (φ₀ x₀)))
    (hφref : Tendsto (fun t ↦ φ_f t (ellipticReflect (lam_f t) (x_f t))) l
      (𝓝 (φ₀ (ellipticReflect lam₀ x₀)))) :
    Tendsto (fun t ↦ psiLambda N (lam_f t) (φ_f t) (x_f t)) l (𝓝 (psiLambda N lam₀ φ₀ x₀)) := by
  simp_rw [psiLambda_eq_conformalWeight]
  have hwx := ((contDiff_conformalWeight N 0).continuous.tendsto x₀).comp hx
  have hwr := ((contDiff_conformalWeight N 0).continuous.tendsto _).comp href
  exact (hwx.inv₀ (conformalWeight_ne_zero N x₀)).mul ((hwr.mul hφref).sub (hwx.mul hφx))

/-- Passing `μ → (stoppingPosition N u)⁺`: if `0 < stoppingPosition N u < 1`, then
`psiLambda N (stoppingPosition N u) φ ≥ 0` on `ellipticCap N (stoppingPosition N u)`. -/
theorem psiLambda_nonneg_at_stoppingPosition {N : ℕ} (hN : 2 ≤ N)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hne : (movingPlaneSet N u).Nonempty)
    (hpos : 0 < stoppingPosition N u) (hlt1 : stoppingPosition N u < 1)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : φ ∈ omegaLimitSet u)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ ellipticCap N (stoppingPosition N u)) :
    0 ≤ psiLambda N (stoppingPosition N u) φ x := by
  set lam₀ := stoppingPosition N u; obtain ⟨hc0, hr0⟩ := continuousAt_elliptic_geom hN hpos
  have hc : ContinuousAt (fun μ ↦ ‖x - ellipticCenter N μ‖ - ellipticRadius μ) lam₀ :=
    (continuousAt_const.sub hc0).norm.sub hr0
  have href : Tendsto (fun μ ↦ ellipticReflect μ x) (𝓝[>] lam₀) (𝓝 (ellipticReflect lam₀ x)) :=
    tendsto_ellipticReflect hN hpos (tendsto_id.mono_left nhdsWithin_le_nhds)
      tendsto_const_nhds (ne_ellipticCenter_of_mem_ellipticCap hpos hx)
  have hφc := hφ.1.continuousAt (Filter.mem_of_superset
    (isOpen_ball.mem_nhds (norm_ellipticReflect_lt_norm hN ⟨hpos, hlt1⟩ hx).2)
    ball_subset_closedBall)
  refine ge_of_tendsto (tendsto_psiLambda_of_tendsto (lam_f := id) (φ_f := fun _ ↦ φ)
    (x_f := fun _ ↦ x) tendsto_const_nhds href tendsto_const_nhds (hφc.tendsto.comp href)) ?_
  filter_upwards [(hc.tendsto.mono_left nhdsWithin_le_nhds).eventually
    (Ioi_mem_nhds (sub_pos.2 hx.2)), Ioo_mem_nhdsGT hlt1] with μ hμ hμ_Ioo
  exact psiLambda_nonneg_of_gt_stoppingPosition hne hμ_Ioo hφ ⟨hx.1, sub_pos.1 hμ⟩

/-! ### Section 3: Step 2 Core Lemmas, `λ → 0⁺`, and `O(N)` Radial Symmetry -/

/-- **Conformal nonlinearity identity**: if a limiting solution
`u_inf` has `comparedSol N lam u_inf ≡ 0` on `ellipticCap N lam ×ˢ Icc a b`, then under
`∂_t u_inf ≥ 0` and `(F3)` for `f_inf`, the conformal nonlinearity values at `x` and `x^λ` agree
identically on `ellipticCap N lam ×ˢ Ioo a b`. -/
theorem conformal_nonlinearity_eq_of_comparedSol_eq_zero {N : ℕ} (hN : 2 ≤ N) {lam a b : ℝ}
    (hlam : lam ∈ Ioo 0 1) {f_inf : ℝ → ℝ → ℝ → ℝ}
    {u_inf : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu_reg : IsParabolicC21On (ball 0 1) (Icc a b) u_inf)
    (hu_pos : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t ∈ Ioo a b, 0 < u_inf x t)
    (hut_nonneg : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t ∈ Ioo a b,
      0 ≤ deriv (u_inf x) t)
    (hpde : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1, x ≠ 0 → ∀ t ∈ Ioo a b,
      deriv (u_inf x) t - Δ (fun y ↦ u_inf y t) x = f_inf ‖x‖ (u_inf x t) t)
    (hf_mono : ∀ t ∈ Ioo a b, ∀ s > 0, ∀ r₁ ∈ Ioo (0 : ℝ) 1, ∀ r₂ ∈ Ioo (0 : ℝ) 1, r₁ ≤ r₂ →
      (1 + r₂ ^ 2) ^ (((N : ℝ) + 2) / 2) *
        f_inf r₂ ((1 + r₂ ^ 2) ^ (-(((N : ℝ) - 2) / 2)) * s) t ≤
      (1 + r₁ ^ 2) ^ (((N : ℝ) + 2) / 2) *
        f_inf r₁ ((1 + r₁ ^ 2) ^ (-(((N : ℝ) - 2) / 2)) * s) t)
    (hzero : ∀ x ∈ ellipticCap N lam, ∀ t ∈ Icc a b, comparedSol N lam u_inf x t = 0) :
    ∀ x ∈ ellipticCap N lam, ellipticReflect lam x ≠ 0 → ∀ t ∈ Ioo a b,
      (1 + ‖x‖ ^ 2) ^ (((N : ℝ) + 2) / 2) *
        f_inf ‖x‖ ((conformalWeight N x)⁻¹ * weightedSol N u_inf x t) t =
      (1 + ‖ellipticReflect lam x‖ ^ 2) ^ (((N : ℝ) + 2) / 2) *
        f_inf ‖ellipticReflect lam x‖
          ((conformalWeight N (ellipticReflect lam x))⁻¹ * weightedSol N u_inf x t) t := by
  intro x hx hy_ne t ht
  set y := ellipticReflect lam x; have ht_Icc : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
  have hx_ne : x ≠ 0 := ne_zero_of_mem_ellipticCap hN hlam hx
  have ⟨hy_lt, hy_ball⟩ := norm_ellipticReflect_lt_norm hN hlam hx
  have hv_eq : ∀ z ∈ ellipticCap N lam, ∀ s ∈ Icc a b,
      weightedSol N u_inf (ellipticReflect lam z) s = weightedSol N u_inf z s := fun z hz s hs ↦ by
    have h0 := hzero z hz s hs; rw [comparedSol_def, mul_eq_zero] at h0
    exact sub_eq_zero.1 (h0.resolve_left (inv_ne_zero (conformalWeight_ne_zero N z)))
  have h_lap : ellipticLaplaceBeltrami (fun z ↦ weightedSol N u_inf z t) y =
      ellipticLaplaceBeltrami (fun z ↦ weightedSol N u_inf z t) x := by
    have h_inv := ellipticLaplaceBeltrami_comp_ellipticReflect
      (v := fun z ↦ weightedSol N u_inf z t) hN hlam hx
      ((contDiff_conformalWeight N 2).contDiffAt.mul (hu_reg.contDiffAt hy_ball ht_Icc))
    have hev : (fun z ↦ weightedSol N u_inf (ellipticReflect lam z) t) =ᶠ[𝓝 x]
        fun z ↦ weightedSol N u_inf z t :=
      Filter.eventually_of_mem ((isOpen_ellipticCap N lam).mem_nhds hx) fun z hz ↦
        hv_eq z hz t ht_Icc
    have hgrad : ∇ (fun z ↦ weightedSol N u_inf (ellipticReflect lam z) t) x =
        ∇ (fun z ↦ weightedSol N u_inf z t) x :=
      (toDual ℝ (E N)).injective (by rw [toDual_gradient, toDual_gradient, hev.fderiv_eq])
    rw [← h_inv, ellipticLaplaceBeltrami_def, ellipticLaplaceBeltrami_def, hgrad,
      (laplacian_congr_nhds hev).eq_of_nhds]
  have h_dt : deriv (weightedSol N u_inf y) t = deriv (weightedSol N u_inf x) t :=
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦
      hv_eq x hx s ⟨hs.1.le, hs.2.le⟩)
  have h_eq_x := ellipticLaplaceBeltrami_weightedSol_eq (hu_reg.contDiffAt hx.1 ht_Icc)
    (hu_reg.differentiableAt_time hx.1 ht_Icc) (hpde x hx.1 hx_ne t ht)
  have h_eq_y := ellipticLaplaceBeltrami_weightedSol_eq (hu_reg.contDiffAt hy_ball ht_Icc)
    (hu_reg.differentiableAt_time hy_ball ht_Icc) (hpde y hy_ball hy_ne t ht)
  have hvt_nn : 0 ≤ deriv (weightedSol N u_inf y) t := by
    change 0 ≤ deriv (fun r ↦ conformalWeight N y * u_inf y r) t
    rw [deriv_const_mul _ (hu_reg.differentiableAt_time hy_ball ht_Icc)]
    exact mul_nonneg (conformalWeight_pos N y).le (hut_nonneg y hy_ball t ht)
  have hdiff_sq : 0 ≤ ((1 + ‖x‖ ^ 2) / 2) ^ 2 - ((1 + ‖y‖ ^ 2) / 2) ^ 2 := by
    nlinarith [show ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 by nlinarith [hy_lt, norm_nonneg y], sq_nonneg ‖y‖]
  have hF3 := hf_mono t ht (weightedSol N u_inf x t)
    (mul_pos (conformalWeight_pos N x) (hu_pos x hx.1 t ht))
    ‖y‖ ⟨norm_pos_iff.2 hy_ne, mem_ball_zero_iff.1 hy_ball⟩
    ‖x‖ ⟨norm_pos_iff.2 hx_ne, mem_ball_zero_iff.1 hx.1⟩ hy_lt.le
  rw [← show (conformalWeight N x)⁻¹ = (1 + ‖x‖ ^ 2) ^ (-(((N : ℝ) - 2) / 2)) from by
      rw [conformalWeight_def, Real.rpow_neg (by positivity)],
    ← show (conformalWeight N y)⁻¹ = (1 + ‖y‖ ^ 2) ^ (-(((N : ℝ) - 2) / 2)) from by
      rw [conformalWeight_def, Real.rpow_neg (by positivity)]] at hF3
  rw [h_eq_y, h_eq_x, h_dt, hv_eq x hx t ht_Icc] at h_lap
  nlinarith [mul_nonneg hdiff_sq (h_dt ▸ hvt_nn)]

private lemma tendsto_smul_nhdsLT_one {N : ℕ} {w : E N} (hw : w ∈ closedBall (0 : E N) 1) :
    Tendsto (fun r : ℝ ↦ r • w) (𝓝[<] 1) (𝓝 w) ∧
      Tendsto (fun r : ℝ ↦ r • w) (𝓝[<] 1) (𝓝[closedBall 0 1] w) := by
  have h1 : Tendsto (fun r : ℝ ↦ r • w) (𝓝 1) (𝓝 ((1 : ℝ) • w)) :=
    ((continuous_id : Continuous (fun r : ℝ ↦ r)).smul continuous_const).continuousAt.tendsto
  rw [one_smul] at h1
  have ht : Tendsto (fun r : ℝ ↦ r • w) (𝓝[<] 1) (𝓝 w) := h1.mono_left nhdsWithin_le_nhds
  refine ⟨ht, tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
    (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦ ?_)⟩
  change r • w ∈ closedBall (0 : E N) 1; rw [mem_closedBall_zero_iff, norm_smul,
    Real.norm_of_nonneg hr.1.le]
  nlinarith [mem_closedBall_zero_iff.1 hw, norm_nonneg w, hr.1, hr.2]

/-- Boundary non-vanishing: if `φ` is continuous on `closedBall 0 1`, vanishes on `sphere 0 1`,
and is strictly positive on `ball 0 1`, then `psiLambda N lam φ` cannot vanish identically on
`ellipticCap N lam`. -/
theorem not_psiLambda_eq_zero_on_ellipticCap {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hlam : lam ∈ Ioo 0 1) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ_cont : ContinuousOn φ (closedBall 0 1))
    (hφ_bdry : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin N)) 1, φ x = 0)
    (hφ_pos : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1, 0 < φ y) :
    ¬ (∀ x ∈ ellipticCap N lam, psiLambda N lam φ x = 0) := by
  intro hall; have hpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  set e₁ := firstBasis N; have he₁_norm : ‖e₁‖ = 1 := norm_firstBasis hpos
  have he₁_sph : e₁ ∈ sphere (0 : E N) 1 := mem_sphere_zero_iff_norm.2 he₁_norm
  have he₁_gt : ellipticRadius lam < ‖e₁ - ellipticCenter N lam‖ := by
    rw [show e₁ - ellipticCenter N lam = (ellipticRadius lam + (1 - lam)) • e₁ by
        rw [ellipticCenter_of_pos hpos, neg_div, neg_smul, sub_neg_eq_add, ← one_smul ℝ e₁,
          ← add_smul, one_smul]
        congr 1; rw [ellipticRadius_def]; field_simp [hlam.1.ne']; ring,
      norm_smul, he₁_norm, mul_one,
      Real.norm_of_nonneg (by linarith [ellipticRadius_pos hlam.1, hlam.2])]; linarith [hlam.2]
  have href_ball := ellipticReflect_mem_ball_of_closedBall_of_gt hN hlam
    (sphere_subset_closedBall he₁_sph) he₁_gt
  have hray_mem : ∀ r ∈ Ioo lam 1, r • e₁ ∈ ellipticCap N lam := fun r hr ↦ by
    have hr_pos : 0 < r := hlam.1.trans hr.1
    rw [mem_ellipticCap_iff hN hlam, norm_smul, he₁_norm, mul_one,
      Real.norm_of_nonneg hr_pos.le, coord0_smul, coord0_firstBasis hpos, mul_one]
    have hmul : 0 < (r ^ 2 + ((1 - lam ^ 2) / lam) * r - 1) * lam :=
      (show (r - lam) * (1 + r * lam) = (r ^ 2 + ((1 - lam ^ 2) / lam) * r - 1) * lam by
        field_simp [hlam.1.ne']; ring) ▸ mul_pos (sub_pos.2 hr.1) (by nlinarith [hr_pos, hlam.1])
    exact ⟨hr.2, by linarith [(mul_pos_iff_of_pos_right hlam.1).1 hmul]⟩
  obtain ⟨hray_tend, hray_cl⟩ := tendsto_smul_nhdsLT_one (sphere_subset_closedBall he₁_sph)
  have href_tend := tendsto_ellipticReflect hN hlam.1 tendsto_const_nhds hray_tend fun h ↦ by
    rw [h, sub_self, norm_zero] at he₁_gt; linarith [ellipticRadius_pos hlam.1]
  have hφ_ref := hφ_cont.continuousAt
    (Filter.mem_of_superset (isOpen_ball.mem_nhds href_ball) ball_subset_closedBall)
  have hpsi_zero : psiLambda N lam φ e₁ = 0 :=
    tendsto_nhds_unique (tendsto_psiLambda_of_tendsto (lam_f := fun _ ↦ lam) (φ_f := fun _ ↦ φ)
      hray_tend href_tend ((hφ_cont e₁ (sphere_subset_closedBall he₁_sph)).tendsto.comp hray_cl)
      (hφ_ref.tendsto.comp href_tend)) (tendsto_const_nhds.congr'
      (Filter.mem_of_superset (Ioo_mem_nhdsLT hlam.2) fun r hr ↦ (hall _ (hray_mem r hr)).symm))
  rw [psiLambda_eq_conformalWeight, hφ_bdry e₁ he₁_sph, mul_zero, sub_zero] at hpsi_zero
  linarith [mul_pos (inv_pos.2 (conformalWeight_pos N e₁))
    (mul_pos (conformalWeight_pos N (ellipticReflect lam e₁)) (hφ_pos _ href_ball))]

private lemma pos_on_ball_of_mem_omegaLimitSet {N : ℕ} {f : ℝ → ℝ → ℝ → ℝ} {u : E N → ℝ → ℝ}
    (hu_sol : IsReactionDiffusionSolution f u) (hu_pos : ∀ x ∈ ball (0 : E N) 1, ∀ t > 0, 0 < u x t)
    (hut_nonneg : ∀ x ∈ ball (0 : E N) 1, ∀ t > 0, 0 ≤ deriv (u x) t) {φ : E N → ℝ}
    (hφ : φ ∈ omegaLimitSet u) {y : E N} (hy : y ∈ ball (0 : E N) 1) : 0 < φ y := by
  have hmono : MonotoneOn (u y) (Ioi 0) := monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun t ht ↦ (hu_sol.parabolicC21On.differentiableAt_time hy ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hu_sol.parabolicC21On.differentiableAt_time hy
      (interior_subset ht)).differentiableWithinAt)
    (fun t ht ↦ hut_nonneg y hy t (interior_subset ht))
  rcases hφ with ⟨_, _, t_seq, ht_top, ht_unif⟩
  exact (hu_pos y hy 1 zero_lt_one).trans_le (ge_of_tendsto
    (ht_unif.tendsto_at (ball_subset_closedBall hy))
    ((ht_top.eventually (Ici_mem_atTop (1 : ℝ))).mono fun k hk ↦
      hmono zero_lt_one (zero_lt_one.trans_le hk) hk))

private lemma seq_compact_omegaLimitSet {N : ℕ} {u : E N → ℝ → ℝ}
    (horbit : ∀ t_seq : ℕ → ℝ, Tendsto t_seq atTop atTop → ∃ φ ∈ omegaLimitSet u, ∃ σ : ℕ → ℕ,
      StrictMono σ ∧ TendstoUniformlyOn (fun j x ↦ u x (t_seq (σ j))) φ atTop (closedBall 0 1))
    (φ_seq : ℕ → E N → ℝ) (hφ_mem : ∀ k, φ_seq k ∈ omegaLimitSet u) :
    ∃ φ₀ ∈ omegaLimitSet u, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      TendstoUniformlyOn (fun j x ↦ φ_seq (σ j) x) φ₀ atTop (closedBall 0 1) := by
  have hpick : ∀ k : ℕ, ∃ t : ℝ, (k : ℝ) ≤ t ∧
      ∀ x ∈ closedBall (0 : E N) 1, dist (u x t) (φ_seq k x) < 1 / (k + 1) := fun k ↦ by
    rcases hφ_mem k with ⟨_, _, s, hs_top, hs_unif⟩
    obtain ⟨m, hm1, hm2⟩ := ((hs_top.eventually (Ici_mem_atTop (k : ℝ))).and
      ((Metric.tendstoUniformlyOn_iff.1 hs_unif) (1 / (k + 1 : ℝ)) (by positivity))).exists
    exact ⟨s m, hm1, fun x hx ↦ by rw [dist_comm]; exact hm2 x hx⟩
  choose t_seq ht_ge ht_dist using hpick
  obtain ⟨φ₀, hφ₀, σ, hσ, hunif⟩ :=
    horbit t_seq (tendsto_atTop_mono ht_ge tendsto_natCast_atTop_atTop)
  refine ⟨φ₀, hφ₀, σ, hσ, Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_⟩
  filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hunif) (ε / 2) (half_pos hε),
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop).eventually
      (Iio_mem_nhds (half_pos hε))] with j hj1 hj2 x hx
  change (1 : ℝ) / ((σ j : ℝ) + 1) < ε / 2 at hj2
  linarith [dist_triangle (φ₀ x) (u x (t_seq (σ j))) (φ_seq (σ j) x), hj1 x hx, ht_dist (σ j) x hx]

private lemma tendsto_psiLambda_diag {N : ℕ} (hN : 2 ≤ N) {g : ℕ → E N → ℝ} {φ₀ : E N → ℝ}
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {lam_seq : ℕ → ℝ} {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    {x_seq : ℕ → E N} {x₀ : E N} (hφ₀_cont : ContinuousOn φ₀ (closedBall 0 1))
    (hunif : TendstoUniformlyOn g φ₀ atTop (closedBall 0 1))
    (hlam_tend : Tendsto lam_seq atTop (𝓝 lam₀)) (hx_tend : Tendsto x_seq atTop (𝓝 x₀))
    (hx_cl : ∀ j, x_seq j ∈ closedBall 0 1) (hx₀_cl : x₀ ∈ closedBall 0 1)
    (href_cl : ∀ j, ellipticReflect (lam_seq j) (x_seq j) ∈ closedBall 0 1)
    (href₀_cl : ellipticReflect lam₀ x₀ ∈ closedBall 0 1) (hx₀_ne : x₀ ≠ ellipticCenter N lam₀) :
    Tendsto (fun j ↦ psiLambda N (lam_seq j) (g (σ j)) (x_seq j)) atTop
      (𝓝 (psiLambda N lam₀ φ₀ x₀)) := by
  have hdiag : ∀ (y : ℕ → E N) (y₀ : E N), (∀ j, y j ∈ closedBall 0 1) → y₀ ∈ closedBall 0 1 →
      Tendsto y atTop (𝓝 y₀) → Tendsto (fun j ↦ g (σ j) (y j)) atTop (𝓝 (φ₀ y₀)) :=
    fun y y₀ hy hy₀ hyt ↦ Metric.tendsto_atTop.2 fun ε hε ↦ by
      have hφy := (hφ₀_cont y₀ hy₀).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hyt (Eventually.of_forall hy))
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hσ.tendsto_atTop.eventually
        ((Metric.tendstoUniformlyOn_iff.1 hunif) (ε / 2) (half_pos hε))).and
        (hφy.eventually (Metric.ball_mem_nhds (φ₀ y₀) (half_pos hε))))
      exact ⟨N₀, fun j hj ↦ by
        have hd1 : dist (g (σ j) (y j)) (φ₀ (y j)) < ε / 2 := by
          rw [dist_comm]; exact (hN₀ j hj).1 _ (hy j)
        have hd2 : dist (φ₀ (y j)) (φ₀ y₀) < ε / 2 := (hN₀ j hj).2
        linarith [dist_triangle (g (σ j) (y j)) (φ₀ (y j)) (φ₀ y₀)]⟩
  have href_tend := tendsto_ellipticReflect hN hlam₀ hlam_tend hx_tend hx₀_ne
  exact tendsto_psiLambda_of_tendsto hx_tend href_tend (hdiag _ _ hx_cl hx₀_cl hx_tend)
    (hdiag _ _ href_cl href₀_cl href_tend)

/-- **Step 2 left-shift continuation** (`main.tex` lines 563–605): if `0 < lam₀ < 1` and
`psiLambda N lam₀ φ > 0` on `ellipticCap N lam₀` for every `φ ∈ omegaLimitSet u`, then `lam₀` can
be shifted strictly to the left while preserving `psiLambda N lam φ ≥ 0` on `ellipticCap N lam`. -/
theorem exists_left_shift_of_psiLambda_pos {N : ℕ} (hN : 2 ≤ N) {lam₀ M : ℝ}
    (hlam₀ : lam₀ ∈ Ioo 0 1) (hM : 0 < M) {f : ℝ → ℝ → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hf1 : SatisfiesF1 f) (hf3 : SatisfiesF3 N f) (hu_sol : IsReactionDiffusionSolution f u)
    (hu_pos : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, 0 < u x t)
    (hu_bdd : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t ≥ 0, |u x t| ≤ M)
    (hut_nonneg : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, 0 ≤ deriv (u x) t)
    (horbit : ∀ t_seq : ℕ → ℝ, Tendsto t_seq atTop atTop →
      ∃ φ ∈ omegaLimitSet u, ∃ σ : ℕ → ℕ, StrictMono σ ∧
        TendstoUniformlyOn (fun j x ↦ u x (t_seq (σ j))) φ atTop (closedBall 0 1))
    (hpos_lam₀ : ∀ φ ∈ omegaLimitSet u, ∀ x ∈ ellipticCap N lam₀, 0 < psiLambda N lam₀ φ x) :
    ∃ ε ∈ Ioo 0 lam₀, ∀ lam ∈ Ioo (lam₀ - ε) lam₀, ∀ φ ∈ omegaLimitSet u,
      ∀ x ∈ ellipticCap N lam, 0 ≤ psiLambda N lam φ x := by
  obtain ⟨L, hL0, hLip⟩ := hf1 M hM; set δ : ℝ := narrowWidthThreshold L / 2
  have hδ : δ ∈ Ioo 0 (narrowWidthThreshold L) :=
    ⟨half_pos (narrowWidthThreshold_pos L), half_lt_self (narrowWidthThreshold_pos L)⟩
  set l : ℝ := δ / 2; have hl_pos : 0 < l := half_pos hδ.1
  set K : Set (E N) := {x ∈ closedBall 0 1 | ellipticRadius lam₀ + l ≤ ‖x - ellipticCenter N lam₀‖}
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : E N) 1).of_isClosed_subset
    (isClosed_closedBall.inter (isClosed_le continuous_const
      (continuous_id.sub continuous_const).norm)) fun _ hx ↦ hx.1
  have hpos_K : ∀ φ ∈ omegaLimitSet u, ∀ x ∈ K, 0 < psiLambda N lam₀ φ x := fun φ hφ x hx ↦ by
    have hgt : ellipticRadius lam₀ < ‖x - ellipticCenter N lam₀‖ := by linarith [hx.2]
    rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 hx.1) with hs | hb
    · rw [psiLambda_def, hφ.2.1 x (mem_sphere_zero_iff_norm.2 hs), sub_zero]
      exact mul_pos (by positivity) (pos_on_ball_of_mem_omegaLimitSet hu_sol hu_pos hut_nonneg hφ
        (ellipticReflect_mem_ball_of_closedBall_of_gt hN hlam₀ hx.1 hgt))
    · exact hpos_lam₀ φ hφ x ⟨mem_ball_zero_iff.2 hb, hgt⟩
  obtain ⟨hc0, hr0⟩ := continuousAt_elliptic_geom hN hlam₀.1
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.continuousAt_iff.1
    (((continuousAt_const.sub hr0).abs).add ((continuousAt_const.sub hc0).norm) :
      ContinuousAt (fun lam ↦ |ellipticRadius lam₀ - ellipticRadius lam| +
        ‖ellipticCenter N lam₀ - ellipticCenter N lam‖) lam₀) l hl_pos
  set η_g : ℝ := min (lam₀ / 2) η₀; have hηg : 0 < η_g := lt_min (half_pos hlam₀.1) hη₀_pos
  have hdrift : ∀ lam ∈ Ioo (lam₀ - η_g) lam₀, |ellipticRadius lam₀ - ellipticRadius lam| +
      ‖ellipticCenter N lam₀ - ellipticCenter N lam‖ < l := fun lam hlam ↦ by
    have hnn : 0 ≤ |ellipticRadius lam₀ - ellipticRadius lam| +
        ‖ellipticCenter N lam₀ - ellipticCenter N lam‖ := by positivity
    simpa [Real.dist_eq, abs_of_nonneg hnn] using @hη₀ lam (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hlam.1, min_le_right (lam₀ / 2) η₀], by linarith [hlam.2]⟩)
  have hK_ge_rad : ∀ lam ∈ Ioo (lam₀ - η_g) lam₀, ∀ y ∈ K,
      ellipticRadius lam ≤ ‖y - ellipticCenter N lam‖ := fun lam hlam y hy ↦ by
    have htri :=
      norm_sub_le (y - ellipticCenter N lam) (ellipticCenter N lam₀ - ellipticCenter N lam)
    rw [sub_sub_sub_cancel_right] at htri
    linarith [hy.2, htri, abs_sub_comm (ellipticRadius lam₀) (ellipticRadius lam) ▸
      le_abs_self (ellipticRadius lam - ellipticRadius lam₀), hdrift lam hlam]
  have hK_ref : ∀ {lam : ℝ}, lam ∈ Ioo 0 1 →
      (∀ y ∈ K, ellipticRadius lam ≤ ‖y - ellipticCenter N lam‖) →
      ∀ y ∈ K, ellipticReflect lam y ∈ closedBall 0 1 ∧ y ≠ ellipticCenter N lam :=
    fun hlam hge y hy ↦ ⟨ellipticReflect_mem_closedBall_of_closedBall_of_ge hN hlam hy.1 (hge y hy),
      fun h ↦ by have := hge y hy; rw [h, sub_self, norm_zero] at this
                 linarith [ellipticRadius_pos hlam.1]⟩
  have h01_of_g : ∀ {μ : ℝ}, μ ∈ Ioo (lam₀ - η_g) lam₀ → μ ∈ Ioo 0 1 := fun hμ ↦
    ⟨by linarith [hμ.1, min_le_left (lam₀ / 2) η₀, hlam₀.1], hμ.2.trans hlam₀.2⟩
  have hK0 := hK_ref hlam₀ fun _ hy ↦ by linarith [hy.2]
  have hε_ex : ∃ ε ∈ Ioo 0 η_g, ∃ c₀ > 0, ∀ lam ∈ Ioo (lam₀ - ε) lam₀,
      ∀ φ ∈ omegaLimitSet u, ∀ x ∈ K, c₀ ≤ psiLambda N lam φ x := by
    by_contra hno; push Not at hno
    choose lam_seq hlam_seq φ_seq hφ_seq x_seq hx_seq hlt_seq using fun k : ℕ ↦
      hno (η_g / ((k : ℝ) + 2)) ⟨div_pos hηg (by positivity), div_lt_self hηg (by linarith)⟩
        (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨φ₀, hφ₀, σ₁, hσ₁, hφ_unif⟩ := seq_compact_omegaLimitSet horbit φ_seq hφ_seq
    obtain ⟨x₀, hx₀_K, σ₂, hσ₂, hx_tend⟩ := hK_compact.tendsto_subseq fun j ↦ hx_seq (σ₁ j)
    set τ := σ₁ ∘ σ₂
    have hdiv0 : Tendsto (fun j : ℕ ↦ η_g / ((τ j : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp
        (hσ₁.comp hσ₂).tendsto_atTop
    have hlam_tend := tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub hdiv0) tendsto_const_nhds
      (fun j ↦ (hlam_seq (τ j)).1.le) (fun j ↦ (hlam_seq (τ j)).2.le)
    have hlg : ∀ j, lam_seq (τ j) ∈ Ioo (lam₀ - η_g) lam₀ := fun j ↦
      ⟨by linarith [(hlam_seq (τ j)).1, div_lt_self hηg (by linarith : 1 < (τ j : ℝ) + 2)],
        (hlam_seq (τ j)).2⟩
    have hpsi := tendsto_psiLambda_diag hN hσ₂ hlam₀.1 hφ₀.1 hφ_unif hlam_tend hx_tend
      (fun j ↦ (hx_seq (τ j)).1) hx₀_K.1
      (fun j ↦ (hK_ref (h01_of_g (hlg j)) (hK_ge_rad _ (hlg j)) _ (hx_seq (τ j))).1)
      (hK0 x₀ hx₀_K).1 (hK0 x₀ hx₀_K).2
    linarith [hpos_K φ₀ hφ₀ x₀ hx₀_K, le_of_tendsto_of_tendsto hpsi
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (hσ₁.comp hσ₂).tendsto_atTop)
      (Eventually.of_forall fun j ↦ (hlt_seq (τ j)).le)]
  obtain ⟨ε, hε_mem, c₀, _, hε_K⟩ := hε_ex
  refine ⟨ε, ⟨hε_mem.1, by linarith [hε_mem.2, min_le_left (lam₀ / 2) η₀, hlam₀.1]⟩,
    fun lam hlam_near φ hφ x hx ↦ ?_⟩
  by_cases hxK : x ∈ K
  · linarith [hε_K lam hlam_near φ hφ x hxK]
  have hlam_g : lam ∈ Ioo (lam₀ - η_g) lam₀ := ⟨by linarith [hlam_near.1, hε_mem.2], hlam_near.2⟩
  have hlam : lam ∈ Ioo 0 1 := h01_of_g hlam_g
  have hKl := hK_ref hlam (hK_ge_rad lam hlam_g)
  have htBar_ex : ∃ tBar ≥ (1 : ℝ), ∀ t ≥ tBar, ∀ y ∈ K, 0 ≤ comparedSol N lam u y t := by
    by_contra hno; push Not at hno
    choose t_seq ht_ge y_seq hy_seq hlt_seq using fun k : ℕ ↦ hno ((k : ℝ) + 1) (by linarith)
    obtain ⟨φ₀, hφ₀, σ₁, _, hunif⟩ := horbit t_seq
      (tendsto_atTop_mono ht_ge (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    obtain ⟨y₀, hy₀_K, σ₂, hσ₂, hy_tend⟩ := hK_compact.tendsto_subseq fun j ↦ hy_seq (σ₁ j)
    set τ := σ₁ ∘ σ₂
    have hpsi := tendsto_psiLambda_diag (lam_seq := fun _ ↦ lam) hN hσ₂ hlam.1 hφ₀.1 hunif
      tendsto_const_nhds hy_tend (fun j ↦ (hy_seq (τ j)).1) hy₀_K.1
      (fun j ↦ (hKl _ (hy_seq (τ j))).1) (hKl y₀ hy₀_K).1 (hKl y₀ hy₀_K).2
    linarith [hε_K lam hlam_near φ₀ hφ₀ y₀ hy₀_K, le_of_tendsto hpsi (Eventually.of_forall
      fun j ↦ by rw [← comparedSol_eq_psiLambda]; exact (hlt_seq (τ j)).le)]
  obtain ⟨tBar, htBar1, htBar_K⟩ := htBar_ex
  set Ω_lam := ellipticCap N lam ∩ {y | ‖y - ellipticCenter N lam₀‖ < ellipticRadius lam₀ + l}
  have hΩ_open : IsOpen Ω_lam := (isOpen_ellipticCap N lam).inter
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
  have hΩ_ann : ∀ y ∈ Ω_lam, ellipticRadius lam < ‖y - ellipticCenter N lam‖ ∧
      ‖y - ellipticCenter N lam‖ < ellipticRadius lam + δ := fun y hy ↦ ⟨hy.1.2, by
    have htri :=
      norm_add_le (y - ellipticCenter N lam₀) (ellipticCenter N lam₀ - ellipticCenter N lam)
    rw [sub_add_sub_cancel] at htri; have hy2 : ‖y - ellipticCenter N lam₀‖ < _ := hy.2
    linarith [hy2, htri, le_abs_self (ellipticRadius lam₀ - ellipticRadius lam),
      hdrift lam hlam_g, show 2 * l = δ by dsimp [l]; ring]⟩
  have hbdry : ∀ y ∈ frontier Ω_lam, ∀ t ≥ tBar, 0 ≤ comparedSol N lam u y t := fun y hy t ht ↦ by
    by_cases hy_cap : y ∈ ellipticCap N lam
    · exact htBar_K t ht y ⟨ball_subset_closedBall hy_cap.1,
        le_of_not_gt fun hlt ↦ hy.2 (hΩ_open.interior_eq.symm ▸ ⟨hy_cap, hlt⟩)⟩
    · exact comparedSol_nonneg_on_frontier_ellipticCap hN hlam hu_sol hu_pos
        ⟨closure_mono inter_subset_left hy.1, fun h ↦
          hy_cap ((isOpen_ellipticCap N lam).interior_eq ▸ h)⟩
        ((zero_lt_one.trans_le htBar1).trans_le ht)
  exact psiLambda_nonneg_of_narrow_subcap hN hlam hL0 hδ htBar1 hf1 hf3 hu_sol hLip hu_pos
    hu_bdd hut_nonneg hΩ_open inter_subset_left hΩ_ann hbdry hφ
    ⟨hx, lt_of_not_ge fun hge ↦ hxK ⟨ball_subset_closedBall hx.1, hge⟩⟩

/-- **Hyperplane reflection inequality at `λ → 0⁺`**: when
`stoppingPosition N u = 0`, every `φ ∈ omegaLimitSet u` satisfies `φ(x) ≤ φ(x - 2 x_1 e_1)` for
all `x ∈ B_1(0)` with `x_1 > 0`. -/
theorem reflection_le_of_stoppingPosition_eq_zero {N : ℕ} (hN : 2 ≤ N)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hne : (movingPlaneSet N u).Nonempty)
    (hstop : stoppingPosition N u = 0) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : φ ∈ omegaLimitSet u) {x : EuclideanSpace ℝ (Fin N)}
    (hx_ball : x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1) (hx0 : 0 < coord0 x) :
    φ x ≤ φ (x - (2 * coord0 x) • firstBasis N) := by
  obtain ⟨hev_cap, htend_ref⟩ := tendsto_ellipticReflect_nhdsGT_zero hN hx_ball hx0
  set y := x - (2 * coord0 x) • firstBasis N
  have hy_norm : ‖y‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by
    dsimp [y]; rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      norm_firstBasis (lt_of_lt_of_le (by norm_num) hN), mul_one,
      real_inner_smul_right, show ⟪x, firstBasis N⟫_ℝ = coord0 x from rfl, sq_abs]; ring)
  have hφ_cont_y := hφ.1.continuousAt (Filter.mem_of_superset
    (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff, hy_norm]; exact mem_ball_zero_iff.1 hx_ball))
    ball_subset_closedBall)
  have hpsi_tend : Tendsto (fun lam ↦ psiLambda N lam φ x) (𝓝[>] 0) (𝓝 (φ y - φ x)) := by
    simp_rw [psiLambda_eq_conformalWeight]
    have hwr := ((contDiff_conformalWeight N 0).continuous.tendsto y).comp htend_ref
    have h1 : Tendsto (fun lam ↦ (conformalWeight N x)⁻¹ *
        (conformalWeight N (ellipticReflect lam x) * φ (ellipticReflect lam x) -
          conformalWeight N x * φ x)) (𝓝[>] 0)
        (𝓝 ((conformalWeight N x)⁻¹ * (conformalWeight N y * φ y - conformalWeight N x * φ x))) :=
      tendsto_const_nhds.mul ((hwr.mul (hφ_cont_y.tendsto.comp htend_ref)).sub tendsto_const_nhds)
    rwa [show conformalWeight N y = conformalWeight N x by simp [conformalWeight_def, hy_norm],
      ← mul_sub, inv_mul_cancel_left₀ (conformalWeight_ne_zero N x)] at h1
  refine le_of_sub_nonneg (ge_of_tendsto hpsi_tend ?_)
  filter_upwards [hev_cap, Ioo_mem_nhdsGT zero_lt_one] with lam hcap hIoo
  exact psiLambda_nonneg_of_gt_stoppingPosition hne (hstop.symm ▸ hIoo) hφ hcap

/-- For every unit vector `e ∈ ℝ^N` (`N ≥ 2`), there exists a linear isometry equivalence `O`
mapping `firstBasis N` to `e`. -/
theorem exists_linearIsometryEquiv_firstBasis_eq {N : ℕ} (hN : 2 ≤ N)
    {e : EuclideanSpace ℝ (Fin N)} (he : ‖e‖ = 1) :
    ∃ O : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N), O (firstBasis N) = e := by
  set e₁ := firstBasis N; have he₁ : ‖e₁‖ = 1 := norm_firstBasis (lt_of_lt_of_le (by norm_num) hN)
  by_cases hEq : e = e₁
  · exact ⟨LinearIsometryEquiv.refl ℝ _, hEq.symm⟩
  · set v := e₁ - e
    have hv_sq : ‖v‖ ^ 2 = 2 * (1 - ⟪e₁, e⟫_ℝ) := by
      dsimp [v]; rw [norm_sub_sq_real, he₁, he]; ring
    have hv_in : ⟪v, e₁⟫_ℝ = 1 - ⟪e₁, e⟫_ℝ := by
      dsimp [v]; rw [inner_sub_left, real_inner_self_eq_norm_sq, he₁, real_inner_comm e e₁]; ring
    refine ⟨(ℝ ∙ v)ᗮ.reflection, ?_⟩
    rw [Submodule.reflection_orthogonal_apply (𝕜 := ℝ) (K := ℝ ∙ v),
      Submodule.reflection_singleton_apply]
    simp only [RCLike.ofReal_real_eq_id, id_eq, neg_sub]
    have hv_ne : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm hEq)))
    have hcoeff : (2 : ℝ) * (⟪v, e₁⟫_ℝ / ‖v‖ ^ 2) = 1 := by
      have h1 : 1 - ⟪e₁, e⟫_ℝ ≠ 0 := fun h0 ↦ hv_ne (by rw [hv_sq, h0, mul_zero])
      rw [hv_in, hv_sq]; field_simp [h1]
    rw [show (2 : ℕ) • (⟪v, e₁⟫_ℝ / ‖v‖ ^ 2) • v = ((2 : ℝ) * (⟪v, e₁⟫_ℝ / ‖v‖ ^ 2)) • v by
      rw [two_smul, ← add_smul]; congr 1; ring, hcoeff, one_smul]; simp [v]

/-- **Radial symmetry from directional hyperplane reflection inequalities** (`main.tex` line 621):
if `φ` is continuous on `closedBall 0 1` and satisfies `φ(O x) ≤ φ(O (x - 2 x_1 e_1))` for every
orthogonal transformation `O` and `x ∈ ball 0 1` with `x_1 > 0`, then `φ` is radially symmetric on
`closedBall 0 1`. -/
theorem radial_of_reflection_le {N : ℕ} (hN : 2 ≤ N) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ_cont : ContinuousOn φ (closedBall 0 1))
    (href : ∀ O : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N),
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1, 0 < coord0 x →
        φ (O x) ≤ φ (O (x - (2 * coord0 x) • firstBasis N))) :
    ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 1,
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, ‖x‖ = ‖y‖ → φ x = φ y := by
  have hle_ball : ∀ x ∈ ball (0 : E N) 1, ∀ y ∈ ball (0 : E N) 1, ‖x‖ = ‖y‖ → φ x ≤ φ y :=
    fun x hx y hy hnorm ↦ by
    by_cases hxy : x = y; · rw [hxy]
    set d := x - y; have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    obtain ⟨O, hO⟩ := exists_linearIsometryEquiv_firstBasis_eq hN (e := ‖d‖⁻¹ • d) (by
      simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd_pos.le), inv_mul_cancel₀ hd_pos.ne'])
    set z := O.symm x; have hOz : O z = x := O.apply_symm_apply x
    have hxd : ⟪x, d⟫_ℝ = ‖d‖ ^ 2 / 2 := by
      have h1 : ‖y‖ ^ 2 = ‖x - d‖ ^ 2 := by simp [d]
      rw [norm_sub_sq_real, hnorm] at h1; linarith
    have hcoord_z : coord0 z = ‖d‖ / 2 := by
      rw [coord0_def, ← O.inner_map_map, hOz, hO, real_inner_smul_right, hxd]
      field_simp [hd_pos.ne']
    have hOref : O (z - (2 * coord0 z) • firstBasis N) = y := by
      rw [map_sub, map_smul, hOz, hO, hcoord_z, show 2 * (‖d‖ / 2) = ‖d‖ by ring, smul_smul,
        mul_inv_cancel₀ hd_pos.ne', one_smul]; simp [d]
    simpa only [hOz, hOref] using href O z
      (by simpa [z, mem_ball_zero_iff, O.symm.norm_map] using hx)
      (by rw [hcoord_z]; exact half_pos hd_pos)
  have hle_cl : ∀ x ∈ closedBall (0 : E N) 1, ∀ y ∈ closedBall (0 : E N) 1, ‖x‖ = ‖y‖ → φ x ≤ φ y :=
    fun x hx y hy hnorm ↦ le_of_tendsto_of_tendsto
      ((hφ_cont x hx).tendsto.comp (tendsto_smul_nhdsLT_one hx).2)
      ((hφ_cont y hy).tendsto.comp (tendsto_smul_nhdsLT_one hy).2)
      (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦ by
        refine hle_ball (r • x) ?_ (r • y) ?_ (by simp [norm_smul, hnorm]) <;>
        · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.1.le]
          nlinarith [mem_closedBall_zero_iff.1 hx, mem_closedBall_zero_iff.1 hy,
            norm_nonneg x, norm_nonneg y, hr.1, hr.2])
  exact fun x hx y hy hnorm ↦ le_antisymm (hle_cl x hx y hy hnorm) (hle_cl y hy x hx hnorm.symm)

end Papers.arxiv_2409_05366
