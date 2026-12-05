module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanha Behera, Rahul Maurya, P. Muthukumar,
   "Automorphisms of subalgebras of bounded analytic functions", arXiv:2412.03245,
   https://arxiv.org/abs/2412.03245v2, DOI: https://doi.org/10.1016/j.jmaa.2025.129804. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: Automorphisms of subalgebras of bounded analytic functions
Authors: Kanha Behera, Rahul Maurya, P. Muthukumar
Source: arXiv:2412.03245 (v2), https://arxiv.org/abs/2412.03245v2
Journal / DOI: J. Math. Anal. Appl. (2025), https://doi.org/10.1016/j.jmaa.2025.129804
Copyright © 2024–2025 Kanha Behera, Rahul Maurya, P. Muthukumar (retained under CC BY 4.0).
Source paper license: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
Disclaimer of warranties: provided without warranties per Section 5 of CC BY 4.0.
Adaptation notice: this Lean 4 module is an AI-generated formalization adapted from the source
paper above; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2412_03245.JetCarriers

open scoped NonUnitalAlgEquiv

/-!
# Origin Jet and Higher-Derivative Subalgebra Automorphisms

This module formalizes the origin automorphism classifications ($\mathcal{A}_0$, $\mathcal{B}_0$,
$\mathcal{A}_0^n$, $\mathcal{B}_0^n$, $\tilde{\mathcal{A}}_0^n$, $\tilde{\mathcal{B}}_0^n$)
from Section 2 of Behera, Maurya, and Muthukumar (`arXiv:2412.03245v2`):

1. **Analytic root extraction and ambient extension**: extracting
   $\tau = T(z^{n+2}) / T(z^{n+1})$ from $T(z^{n+2})^{n+1} = T(z^{n+1})^{n+2}$ in
   $H^\infty(\mathbb{D})$ and $A(\mathbb{D})$ and extending every algebra automorphism of
   $\mathcal{B}_0^n$ or $\tilde{\mathcal{B}}_0^n$ across the Taylor direct sum to an ambient
   automorphism.
2. **Origin rotation classifications ($n \ge 1$)**: every algebra automorphism of $\mathcal{A}_0$,
   $\mathcal{B}_0$, $\mathcal{A}_0^n$, $\mathcal{B}_0^n$, $\tilde{\mathcal{A}}_0^n$, or
   $\tilde{\mathcal{B}}_0^n$ is a rotation composition operator $C_{e^{i\theta} z}$
   (`discRotation`).

## Main declarations

* `existsUnique_circle_of_hInftyEvalZero_zero_aut`,
  `exists_nonUnitalAlgEquiv_hInftyEvalZero_zero_iff`.
* `existsUnique_circle_of_hInftyDerivZero_zero_nonUnitalAut`,
  `exists_nonUnitalAlgEquiv_hInftyDerivZero_zero_iff`.
* `existsUnique_circle_of_hInftyJetVanishing_zero_aut`,
  `exists_nonUnitalAlgEquiv_hInftyJetVanishing_zero_iff`,
  `existsUnique_circle_of_hInftyHigherDerivZero_zero_nonUnitalAut`,
  `exists_nonUnitalAlgEquiv_hInftyHigherDerivZero_zero_iff`.
* `existsUnique_circle_of_diskAlgebraJetVanishing_zero_aut`,
  `existsUnique_circle_of_diskAlgebraHigherDerivZero_zero_nonUnitalAut`.

## Source correspondence

* `KRM_JMAA_Final.tex` (Section 2 `\label{sectionj}`,
  `arXiv:2412.03245v2`):
  - Theorem 2.2 (`\label{Thmjay1}`, lines 242–272):
    `bijOn_hInftyCompAut_evalZero_zero_iff`, `existsUnique_circle_of_hInftyEvalZero_zero_aut`,
    `exists_real_of_hInftyEvalZero_zero_aut`, `exists_nonUnitalAlgEquiv_hInftyEvalZero_zero_iff`.
  - Theorem 2.3 (`\label{Thmjay2}`, lines 277–306):
    `bijOn_hInftyCompAut_derivZero_zero_iff`,
    `existsUnique_circle_of_hInftyDerivZero_zero_nonUnitalAut`,
    `existsUnique_circle_of_hInftyDerivZero_zero_aut`,
    `exists_real_of_hInftyDerivZero_zero_nonUnitalAut`,
    `exists_nonUnitalAlgEquiv_hInftyDerivZero_zero_iff`.
  - Theorem 2.5 (`\label{Thmjaygen}`, lines 343–348):
    `bijOn_hInftyCompAut_jetVanishing_zero_iff`,
    `existsUnique_circle_of_hInftyJetVanishing_zero_aut`,
    `exists_real_of_hInftyJetVanishing_zero_aut`,
    `exists_nonUnitalAlgEquiv_hInftyJetVanishing_zero_iff`,
    `bijOn_hInftyCompAut_higherDerivZero_zero_iff`,
    `existsUnique_circle_of_hInftyHigherDerivZero_zero_nonUnitalAut`,
    `existsUnique_circle_of_hInftyHigherDerivZero_zero_aut`,
    `exists_real_of_hInftyHigherDerivZero_zero_nonUnitalAut`,
    `exists_nonUnitalAlgEquiv_hInftyHigherDerivZero_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_03245

open Complex Set Metric Filter
open scoped ComplexConjugate Topology

private lemma coe_unitDisc_mem_ball (a : Complex.UnitDisc) : (a : ℂ) ∈ ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.mpr a.norm_lt_one

private lemma analyticAt_bcfZeroExtend_of_mem (f : HInftyBanachAlg (ball (0 : ℂ) 1)) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) : AnalyticAt ℂ (bcfZeroExtend f.1) w :=
  (f.2.analyticOnNhd isOpen_ball) w hw

private lemma analyticAt_bcfZeroExtend_unitDisc (f : HInftyBanachAlg (ball (0 : ℂ) 1))
    (a : Complex.UnitDisc) : AnalyticAt ℂ (bcfZeroExtend f.1) (a : ℂ) :=
  analyticAt_bcfZeroExtend_of_mem f (coe_unitDisc_mem_ball a)

private lemma bcfZeroExtend_algebraMap_of_mem (c : ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bcfZeroExtend (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) c).1 z = c := by
  rw [bcfZeroExtend_of_mem _ hz]
  simp [Algebra.algebraMap_eq_smul_one]

private lemma bcfZeroExtend_sub_of_mem (f g : HInftyBanachAlg (ball (0 : ℂ) 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    bcfZeroExtend (f - g).1 z = bcfZeroExtend f.1 z - bcfZeroExtend g.1 z := by
  rw [bcfZeroExtend_of_mem _ hz, bcfZeroExtend_of_mem _ hz, bcfZeroExtend_of_mem _ hz]; rfl

private lemma bcfZeroExtend_pow_of_mem (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (m : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    bcfZeroExtend (f ^ m).1 z = bcfZeroExtend f.1 z ^ m := by
  rw [bcfZeroExtend_of_mem _ hz, bcfZeroExtend_of_mem _ hz]
  induction m with
  | zero => rfl
  | succ k ih => change (f ^ k * f).1 ⟨z, hz⟩ = _; rw [pow_succ]; exact congrArg (· * f.1 _) ih

/-! ### 3. Root extraction and unified extension of $\mathcal{B}_0^n$ / $\tilde{\mathcal{B}}_0^n$
automorphisms -/

section HigherDerivExtensionEngine

private lemma exists_hInfty_root_of_pow_eq_pow_succ {p : ℕ} (hp : 1 ≤ p)
    {u v : HInftyBanachAlg (ball (0 : ℂ) 1)} (hu : u ≠ 0) (hpv : v ^ p = u ^ (p + 1)) :
    ∃ τ : HInftyBanachAlg (ball (0 : ℂ) 1), u * τ = v ∧ τ ^ p = u := by
  have hv : v ≠ 0 := fun hv0 ↦ by
    rw [hv0, zero_pow (Nat.pos_iff_ne_zero.mp hp)] at hpv
    exact pow_ne_zero (p + 1) hu hpv.symm
  let U := bcfZeroExtend u.1
  let V := bcfZeroExtend v.1
  let τ₀ : ℂ → ℂ := fun w ↦ limUnder (𝓝[≠] w) (fun z ↦ V z / U z)
  have hlocal : ∀ w ∈ ball (0 : ℂ) 1, AnalyticAt ℂ τ₀ w ∧ U w * τ₀ w = V w := by
    intro w hw
    let k := hInftyZeroMult u w
    have hk_eq : analyticOrderNatAt U w = k := (hInftyZeroMult_def u w).symm
    have hmult_le : k ≤ hInftyZeroMult v w := by
      have hpow_eq : hInftyZeroMult (v ^ p) w = hInftyZeroMult (u ^ (p + 1)) w := by rw [hpv]
      rw [hInftyZeroMult_pow, hInftyZeroMult_pow] at hpow_eq
      exact Nat.le_of_mul_le_mul_left
        (hpow_eq ▸ Nat.mul_le_mul_right k (Nat.le_succ p)) hp
    have hU_ana : AnalyticAt ℂ U w := analyticAt_bcfZeroExtend_of_mem u hw
    have hV_ana : AnalyticAt ℂ V w := analyticAt_bcfZeroExtend_of_mem v hw
    obtain ⟨Uw, hUw_ana, hUw_ne, hUw_ev⟩ := (hU_ana.analyticOrderNatAt_eq_iff
      (analyticOrderAt_bcfZeroExtend_ne_top hu hw)).mp hk_eq
    have hk_le_V : (k : ℕ∞) ≤ analyticOrderAt V w := by
      rw [analyticOrderAt_bcfZeroExtend_eq_hInftyZeroMult hv hw]
      exact Nat.cast_le.mpr hmult_le
    obtain ⟨Vw, hVw_ana, hVw_ev⟩ := (natCast_le_analyticOrderAt hV_ana).mp hk_le_V
    let Q : ℂ → ℂ := fun z ↦ Vw z / Uw z
    have hQ_ana : AnalyticAt ℂ Q w := hVw_ana.div hUw_ana hUw_ne
    obtain ⟨W₀, hW₀_spec, hW₀_open, hwW₀⟩ := _root_.eventually_nhds_iff.mp
      (hUw_ev.and (hVw_ev.and ((hUw_ana.continuousAt.eventually_ne hUw_ne).and
        hQ_ana.eventually_analyticAt)))
    have hτ_eqOn : EqOn τ₀ Q W₀ := by
      intro z hzW₀
      obtain ⟨_, _, _, hQ_ana_z⟩ := hW₀_spec z hzW₀
      have hdiv_ev : (fun x ↦ V x / U x) =ᶠ[𝓝[≠] z] Q := by
        have hnotw : ∀ᶠ x in 𝓝[≠] z, x ≠ w := by
          by_cases hzw : z = w
          · subst hzw; exact self_mem_nhdsWithin
          · exact eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds hzw)
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hW₀_open.mem_nhds hzW₀),
          hnotw] with x hxW₀ hxw
        obtain ⟨hUx, hVx, _, _⟩ := hW₀_spec x hxW₀
        have hpow_ne : (x - w) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr hxw)
        dsimp only [Q]
        rw [hUx, hVx, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hpow_ne]
      exact (hQ_ana_z.continuousAt.continuousWithinAt.tendsto.congr' hdiv_ev.symm).limUnder_eq
    obtain ⟨hUw_eq, hVw_eq, hUw_nz, _⟩ := hW₀_spec w hwW₀
    refine ⟨hQ_ana.congr (eventually_of_mem (hW₀_open.mem_nhds hwW₀)
      fun z hz ↦ (hτ_eqOn hz).symm), ?_⟩
    rw [hτ_eqOn hwW₀, hUw_eq, hVw_eq]
    dsimp only [Q]
    rw [smul_eq_mul, smul_eq_mul, mul_assoc, mul_div_cancel₀ _ hUw_nz]
  have hτ_diff : DifferentiableOn ℂ τ₀ (ball (0 : ℂ) 1) :=
    fun w hw ↦ (hlocal w hw).1.differentiableAt.differentiableWithinAt
  have hu_ex : ∃ z₀ : ball (0 : ℂ) 1, u.1 z₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu (Subtype.ext <| BoundedContinuousFunction.ext hall)
  rcases hu_ex with ⟨z₀, hz₀⟩
  have hUz₀ : U z₀.1 ≠ 0 := by dsimp only [U]; rwa [bcfZeroExtend_of_mem u.1 z₀.2]
  have hpow_eqOn : EqOn (fun w ↦ τ₀ w ^ p - U w) 0 (ball (0 : ℂ) 1) := by
    have hana : AnalyticOnNhd ℂ (fun w ↦ τ₀ w ^ p - U w) (ball (0 : ℂ) 1) :=
      fun w hw ↦ ((hlocal w hw).1.pow p).sub (analyticAt_bcfZeroExtend_of_mem u hw)
    refine hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected z₀.2 ?_
    filter_upwards [isOpen_ball.mem_nhds z₀.2,
      (analyticAt_bcfZeroExtend_of_mem u z₀.2).continuousAt.eventually_ne hUz₀] with w hw hUw
    have hmul_p : (U w * τ₀ w) ^ p = V w ^ p := congrArg (· ^ p) (hlocal w hw).2
    have hvp_eq := congrArg (fun F : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ bcfZeroExtend F.1 w) hpv
    rw [bcfZeroExtend_pow_of_mem _ _ hw, bcfZeroExtend_pow_of_mem _ _ hw] at hvp_eq
    change V w ^ p = U w ^ (p + 1) at hvp_eq
    rw [mul_pow, hvp_eq, pow_succ] at hmul_p
    exact sub_eq_zero.mpr (mul_left_cancel₀ (pow_ne_zero p hUw) hmul_p)
  have hτ_hol : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) τ₀ := by
    refine ⟨hτ_diff, max 1 ‖u‖, le_max_of_le_left zero_le_one, fun w hw ↦ ?_⟩
    have hτp : τ₀ w ^ p = U w := sub_eq_zero.mp (hpow_eqOn hw)
    by_cases h1 : ‖τ₀ w‖ ≤ 1
    · exact h1.trans (le_max_left 1 ‖u‖)
    · push Not at h1
      have hp_le : ‖τ₀ w‖ ^ 1 ≤ ‖τ₀ w‖ ^ p := pow_le_pow_right₀ h1.le hp
      rw [pow_one, ← norm_pow, hτp] at hp_le
      exact (hp_le.trans (norm_bcfZeroExtend_le_norm u w)).trans (le_max_right 1 ‖u‖)
  refine ⟨toHInftyBanachAlg hτ_hol, Subtype.ext <| BoundedContinuousFunction.ext fun z ↦ ?_,
    Subtype.ext <| BoundedContinuousFunction.ext fun z ↦ ?_⟩
  · have hm := (hlocal z.1 z.2).2
    dsimp only [U, V] at hm
    rwa [bcfZeroExtend_of_mem _ z.2, bcfZeroExtend_of_mem _ z.2] at hm
  · have hpz : τ₀ z.1 ^ p = U z.1 := sub_eq_zero.mp (hpow_eqOn z.2)
    dsimp only [U] at hpz
    rw [bcfZeroExtend_of_mem _ z.2] at hpz
    have hlhs : (toHInftyBanachAlg hτ_hol ^ p).1 z = τ₀ z.1 ^ p := by
      rw [← bcfZeroExtend_of_mem _ z.2, bcfZeroExtend_pow_of_mem _ _ z.2,
        bcfZeroExtend_of_mem _ z.2, coe_toHInftyBanachAlg_apply]
    exact hlhs.trans hpz

private lemma exists_diskAlgebra_root_of_pow_eq_pow_succ {p : ℕ} (hp : 1 ≤ p)
    {u v : DiskAlgebra} (hu : u ≠ 0) (hpv : v ^ p = u ^ (p + 1)) :
    ∃ τ : DiskAlgebra, u * τ = v ∧ τ ^ p = u := by
  classical
  have huH : diskAlgebraToHInfty u ≠ 0 :=
    fun h ↦ hu (diskAlgebraToHInfty_injective (h.trans (map_zero _).symm))
  have hpvH : diskAlgebraToHInfty v ^ p = diskAlgebraToHInfty u ^ (p + 1) := by
    rw [← map_pow, ← map_pow, hpv]
  obtain ⟨τH, hmulH, hpowH⟩ := exists_hInfty_root_of_pow_eq_pow_succ hp huH hpvH
  let F : ℂ → ℂ := fun z ↦
    if z ∈ ball (0 : ℂ) 1 then bcfZeroExtend τH.1 z
    else diskZeroExtend v.1 z / diskZeroExtend u.1 z
  have hpow_eval : ∀ (G : DiskAlgebra) (m : ℕ) (z : closedBall (0 : ℂ) 1),
      (G ^ m).1 z = G.1 z ^ m := by
    intro G m z; induction m with
    | zero => rfl
    | succ k ih => change (G ^ k * G).1 z = _; rw [pow_succ, ← ih]; rfl
  have hFp : ∀ z ∈ closedBall (0 : ℂ) 1, F z ^ p = diskZeroExtend u.1 z := by
    intro z hz; dsimp only [F]; split_ifs with hzb
    · rw [← bcfZeroExtend_pow_of_mem _ _ hzb, hpowH, bcfZeroExtend_of_mem _ hzb,
        coe_diskAlgebraToHInfty_apply, diskZeroExtend_of_mem _ hz]
    · by_cases huz : diskZeroExtend u.1 z = 0
      · rw [huz, div_zero, zero_pow (Nat.pos_iff_ne_zero.mp hp)]
      · have hv_eq : diskZeroExtend v.1 z ^ p = diskZeroExtend u.1 z ^ (p + 1) := by
          rw [diskZeroExtend_of_mem _ hz, diskZeroExtend_of_mem _ hz]
          have heq_z := congrArg (fun G : DiskAlgebra ↦ G.1 ⟨z, hz⟩) hpv
          rwa [hpow_eval, hpow_eval] at heq_z
        rw [div_pow, hv_eq, pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero p huz)]
  have hF_mul : ∀ z ∈ closedBall (0 : ℂ) 1,
      diskZeroExtend u.1 z * F z = diskZeroExtend v.1 z := by
    intro z hz; dsimp only [F]; split_ifs with hzb
    · rw [diskZeroExtend_of_mem _ hz, diskZeroExtend_of_mem _ hz,
        ← coe_diskAlgebraToHInfty_apply u ⟨z, hzb⟩, ← coe_diskAlgebraToHInfty_apply v ⟨z, hzb⟩,
        ← bcfZeroExtend_of_mem (diskAlgebraToHInfty u).1 hzb,
        ← bcfZeroExtend_of_mem (diskAlgebraToHInfty v).1 hzb,
        ← bcfZeroExtend_mul_of_mem _ _ hzb, hmulH]
    · by_cases huz : diskZeroExtend u.1 z = 0
      · rw [huz, zero_mul]
        have hv_eq : diskZeroExtend v.1 z ^ p = diskZeroExtend u.1 z ^ (p + 1) := by
          rw [diskZeroExtend_of_mem _ hz, diskZeroExtend_of_mem _ hz]
          have heq_z := congrArg (fun G : DiskAlgebra ↦ G.1 ⟨z, hz⟩) hpv
          rwa [hpow_eval, hpow_eval] at heq_z
        rw [huz, zero_pow (Nat.succ_ne_zero p),
          pow_eq_zero_iff (Nat.pos_iff_ne_zero.mp hp)] at hv_eq
        exact hv_eq.symm
      · exact mul_div_cancel₀ _ huz
  have hF_cont : ContinuousOn F (closedBall (0 : ℂ) 1) := by
    intro z hz
    by_cases hzb : z ∈ ball (0 : ℂ) 1
    · refine (τH.2.continuousOn.continuousAt
        (isOpen_ball.mem_nhds hzb)).continuousWithinAt.congr_of_eventuallyEq ?_
        (ite_eq_left hzb)
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hzb)] with w hwb using
        ite_eq_left hwb
    · by_cases huz : diskZeroExtend u.1 z = 0
      · have hFz : F z = 0 :=
          (pow_eq_zero_iff (Nat.pos_iff_ne_zero.mp hp)).mp (by rw [hFp z hz, huz])
        rw [ContinuousWithinAt, hFz, Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        rcases Metric.continuousWithinAt_iff.mp (continuousOn_diskZeroExtend u.1 z hz)
          (ε ^ p) (pow_pos hε p) with ⟨δ, hδ_pos, hδ⟩
        refine ⟨δ, hδ_pos, fun w hwc hw_dist ↦ ?_⟩
        have hwu := hδ hwc hw_dist
        rw [huz, dist_zero_right] at hwu; rw [dist_zero_right]
        have hnorm_p : ‖F w‖ ^ p < ε ^ p := by rwa [← norm_pow, hFp w hwc]
        by_contra hlt
        push Not at hlt
        exact not_lt_of_ge (pow_le_pow_left₀ hε.le hlt p) hnorm_p
      · have hu_nhds : ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] z, diskZeroExtend u.1 w ≠ 0 :=
          (continuousOn_diskZeroExtend u.1 z hz).eventually_ne huz
        refine ((continuousOn_diskZeroExtend v.1 z hz).div
          (continuousOn_diskZeroExtend u.1 z hz) huz).congr_of_eventuallyEq ?_
          (ite_eq_right hzb)
        filter_upwards [self_mem_nhdsWithin, hu_nhds] with w hwc huw
        exact eq_div_of_mul_eq huw (by rw [mul_comm]; exact hF_mul w hwc)
  let g₀ : C(closedBall (0 : ℂ) 1, ℂ) :=
    ⟨(closedBall (0 : ℂ) 1).domRestrict F, continuousOn_iff_continuous_domRestrict.mp hF_cont⟩
  have hg₀_mem : g₀ ∈ DiskAlgebra := by
    rw [mem_diskAlgebra_iff]
    refine τH.2.congr fun z hz ↦ ?_
    rw [diskZeroExtend_of_mem g₀ (ball_subset_closedBall hz)]
    exact ite_eq_left hz
  let τ : DiskAlgebra := ⟨g₀, hg₀_mem⟩
  have hτ_toH : diskAlgebraToHInfty τ = τH := by
    apply Subtype.ext; ext z; rw [coe_diskAlgebraToHInfty_apply]
    change F z.1 = τH.1 z
    dsimp only [F]
    rw [ite_eq_left z.2, bcfZeroExtend_of_mem _ z.2]
  refine ⟨τ, diskAlgebraToHInfty_injective ?_, diskAlgebraToHInfty_injective ?_⟩
  · rw [map_mul, hτ_toH, hmulH]
  · rw [map_pow, hτ_toH, hpowH]

private lemma exists_algHom_extending_higherDerivAut
    {A : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (x : A) (hx_ne : x ≠ 0) {n : ℕ} (B : Subalgebra ℂ A) (ev0 : A →ₐ[ℂ] ℂ)
    (hpow_mem : ∀ k : ℕ, n < k → x ^ k ∈ B)
    (hsub_mul_mem : ∀ (g : B) (m : ℕ), 1 ≤ m → (g.1 - algebraMap ℂ A (ev0 g.1)) * x ^ m ∈ B)
    (hdecomp : ∀ f : A, ∃! p : (Fin n → ℂ) × B,
      f = ∑ k : Fin n, p.1 k • x ^ ((k : ℕ) + 1) + p.2.1)
    (hroot : ∀ u v : A, u ≠ 0 → v ^ (n + 1) = u ^ (n + 2) → ∃ τ : A, u * τ = v ∧ τ ^ (n + 1) = u)
    (T : B ≃ₐ[ℂ] B) :
    ∃ F : A →ₐ[ℂ] A, ∀ f : B, F f.1 = (T f).1 := by
  have hpow_ne : ∀ m : ℕ, x ^ m ≠ 0 := fun m ↦ pow_ne_zero m hx_ne
  let b₁ : B := ⟨x ^ (n + 1), hpow_mem (n + 1) (Nat.lt_succ_self n)⟩
  let b₂ : B := ⟨x ^ (n + 2), hpow_mem (n + 2) (by omega)⟩
  have hb₁_ne : b₁ ≠ 0 := fun h ↦ hpow_ne (n + 1) (congrArg Subtype.val h)
  have hu_ne : (T b₁).1 ≠ 0 := fun h ↦ hb₁_ne (T.injective (Subtype.ext (h.trans (by simp))))
  have hpv_eq : (T b₂).1 ^ (n + 1) = (T b₁).1 ^ (n + 2) := by
    have hrel : b₂ ^ (n + 1) = b₁ ^ (n + 2) := Subtype.ext <| by
      simp only [Subalgebra.coe_pow, b₁, b₂]
      rw [← pow_mul, ← pow_mul, mul_comm]
    simpa only [map_pow, Subalgebra.coe_pow] using congrArg (fun z : B ↦ (T z).1) hrel
  obtain ⟨τ, hmul_τ, hτ_pow⟩ := hroot (T b₁).1 (T b₂).1 hu_ne hpv_eq
  have hT_pow : ∀ (m : ℕ) (hm : n < m), (T ⟨x ^ m, hpow_mem m hm⟩).1 = τ ^ m := by
    intro m hm
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = n + 1 + d := ⟨m - (n + 1), by omega⟩
    induction d with
    | zero => simpa only [Nat.add_zero] using hτ_pow.symm
    | succ d ih =>
      have hmd : n < n + 1 + d := by omega
      have hmd1 : n < n + 1 + (d + 1) := by omega
      have hrel : b₁ * ⟨x ^ (n + 1 + (d + 1)), hpow_mem _ hmd1⟩ =
          b₂ * ⟨x ^ (n + 1 + d), hpow_mem _ hmd⟩ := Subtype.ext <| by
        change x ^ (n + 1) * x ^ (n + 1 + (d + 1)) = x ^ (n + 2) * x ^ (n + 1 + d)
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hmap := congrArg (fun z : B ↦ (T z).1) hrel
      simp only [map_mul, Subalgebra.coe_mul] at hmap
      rw [ih hmd, ← hmul_τ, mul_assoc] at hmap
      have hcancel := mul_left_cancel₀ hu_ne hmap
      rw [hcancel, ← pow_succ', add_assoc]
  let coords : A → (Fin n → ℂ) := fun f ↦ (Classical.choose (hdecomp f)).1
  let rem : A → B := fun f ↦ (Classical.choose (hdecomp f)).2
  have hspec : ∀ f : A, f = ∑ k : Fin n, coords f k • x ^ ((k : ℕ) + 1) + (rem f).1 :=
    fun f ↦ (Classical.choose_spec (hdecomp f)).1
  have huniq : ∀ (f : A) (c : Fin n → ℂ) (g : B),
      f = ∑ k : Fin n, c k • x ^ ((k : ℕ) + 1) + g.1 → coords f = c ∧ rem f = g := by
    intro f c g hfg
    have heq := (hdecomp f).unique (y₁ := (c, g)) (y₂ := (coords f, rem f)) hfg (hspec f)
    exact ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩
  let Φ : A → A := fun f ↦ ∑ k : Fin n, coords f k • τ ^ ((k : ℕ) + 1) + (T (rem f)).1
  have hΦ_eq : ∀ (f : A) (c : Fin n → ℂ) (g : B),
      f = ∑ k : Fin n, c k • x ^ ((k : ℕ) + 1) + g.1 →
      Φ f = ∑ k : Fin n, c k • τ ^ ((k : ℕ) + 1) + (T g).1 := by
    intro f c g hfg
    obtain ⟨hc, hg⟩ := huniq f c g hfg
    dsimp only [Φ]; rw [hc, hg]
  have hΦ_B : ∀ g : B, Φ g.1 = (T g).1 := fun g ↦ by
    rw [hΦ_eq g.1 0 g (by simp)]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
  have hΦ_add : ∀ f₁ f₂ : A, Φ (f₁ + f₂) = Φ f₁ + Φ f₂ := fun f₁ f₂ ↦ by
    have hsum : f₁ + f₂ =
        ∑ k : Fin n, (coords f₁ + coords f₂) k • x ^ ((k : ℕ) + 1) + (rem f₁ + rem f₂).1 := by
      conv_lhs => rw [hspec f₁, hspec f₂]
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Subalgebra.coe_add]; abel
    rw [hΦ_eq (f₁ + f₂) (coords f₁ + coords f₂) (rem f₁ + rem f₂) hsum]
    dsimp only [Φ]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add, Subalgebra.coe_add]; abel
  have hΦ_smul : ∀ (r : ℂ) (f : A), Φ (r • f) = r • Φ f := fun r f ↦ by
    have hsm : r • f =
        ∑ k : Fin n, (r • coords f) k • x ^ ((k : ℕ) + 1) + (r • rem f).1 := by
      conv_lhs => rw [hspec f]
      simp only [smul_add, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul,
        Subalgebra.coe_smul]
    rw [hΦ_eq (r • f) (r • coords f) (r • rem f) hsm]
    dsimp only [Φ]
    simp only [smul_add, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul, map_smul,
      Subalgebra.coe_smul]
  have hΦ_pow : ∀ m : ℕ, Φ (x ^ m) = τ ^ m := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm0
    · simpa only [pow_zero, Subalgebra.coe_one, map_one] using hΦ_B 1
    · rcases le_or_gt m n with hmn | hmn
      · classical
        let j : Fin n := ⟨m - 1, by omega⟩
        let e : Fin n → ℂ := fun k ↦ if k = j then 1 else 0
        have hexpr : x ^ m = ∑ k : Fin n, e k • x ^ ((k : ℕ) + 1) + (0 : B).1 := by
          simp only [e, ite_smul, one_smul, zero_smul, Subalgebra.coe_zero, add_zero]
          rw [Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ j)]
          dsimp only [j]; congr 1; omega
        rw [hΦ_eq (x ^ m) e 0 hexpr]
        simp only [e, ite_smul, one_smul, zero_smul, map_zero, Subalgebra.coe_zero, add_zero]
        rw [Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ j)]
        dsimp only [j]; congr 1; omega
      · rw [hΦ_B ⟨x ^ m, hpow_mem m hmn⟩, hT_pow m hmn]
  have hΦ_B_mul_pow : ∀ (g : B) (m : ℕ), Φ (g.1 * x ^ m) = (T g).1 * τ ^ m := by
    intro g m
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [hΦ_B g]
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      let c₀ : ℂ := ev0 g.1
      let g₀ : B := ⟨(g.1 - algebraMap ℂ A c₀) * x ^ m, hsub_mul_mem g m hm1⟩
      have hsplit : g.1 * x ^ m = c₀ • x ^ m + g₀.1 := by
        dsimp only [g₀]; rw [Algebra.smul_def]; ring
      have hrel :
          b₁ * g₀ = (g - algebraMap ℂ B c₀) * ⟨x ^ (n + 1 + m), hpow_mem _ (by omega)⟩ :=
        Subtype.ext <| by
          change x ^ (n + 1) * ((g.1 - algebraMap ℂ A c₀) * x ^ m) =
            (g.1 - algebraMap ℂ A c₀) * x ^ (n + 1 + m)
          rw [pow_add]; ring
      have hmap := congrArg (fun z : B ↦ (T z).1) hrel
      simp only [map_mul, map_sub, AlgEquiv.commutes, Subalgebra.coe_mul,
        Subalgebra.coe_sub, Subalgebra.coe_algebraMap] at hmap
      rw [hT_pow (n + 1 + m) (by omega), pow_add, hτ_pow] at hmap
      have hTg₀ : (T g₀).1 = ((T g).1 - algebraMap ℂ A c₀) * τ ^ m :=
        mul_left_cancel₀ hu_ne (by linear_combination hmap)
      rw [hsplit, hΦ_add, hΦ_smul, hΦ_pow m, hΦ_B g₀, hTg₀, Algebra.smul_def]
      ring
  have hΦ_mul : ∀ f₁ f₂ : A, Φ (f₁ * f₂) = Φ f₁ * Φ f₂ := by
    intro f₁ f₂
    let P₁ := ∑ k : Fin n, coords f₁ k • x ^ ((k : ℕ) + 1)
    let P₂ := ∑ k : Fin n, coords f₂ k • x ^ ((k : ℕ) + 1)
    have hexp : f₁ * f₂ =
        P₁ * P₂ + ∑ k : Fin n, coords f₂ k • ((rem f₁).1 * x ^ ((k : ℕ) + 1)) +
          ∑ k : Fin n, coords f₁ k • ((rem f₂).1 * x ^ ((k : ℕ) + 1)) +
          ((rem f₁ * rem f₂ : B) : A) := by
      conv_lhs => rw [hspec f₁, hspec f₂]
      have h1 : (rem f₁).1 * P₂ =
          ∑ k : Fin n, coords f₂ k • ((rem f₁).1 * x ^ ((k : ℕ) + 1)) := by
        dsimp only [P₂]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ Algebra.mul_smul_comm _ _ _
      have h2 : P₁ * (rem f₂).1 =
          ∑ k : Fin n, coords f₁ k • ((rem f₂).1 * x ^ ((k : ℕ) + 1)) := by
        dsimp only [P₁]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Algebra.smul_mul_assoc, mul_comm _ (rem f₂).1]
      rw [← h1, ← h2, Subalgebra.coe_mul]; ring
    have hP₁P₂ : P₁ * P₂ =
        ∑ i : Fin n, ∑ j : Fin n,
          (coords f₁ i * coords f₂ j) • x ^ (((i : ℕ) + 1) + ((j : ℕ) + 1)) := by
      dsimp only [P₁, P₂]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, pow_add]; ring
    let ΦL : A →ₗ[ℂ] A := { toFun := Φ, map_add' := hΦ_add, map_smul' := hΦ_smul }
    change ΦL (f₁ * f₂) = Φ f₁ * Φ f₂
    rw [hexp, map_add, map_add, map_add, hP₁P₂]
    simp only [map_sum, map_smul]
    have hterm1 : ∑ i : Fin n, ∑ j : Fin n,
        (coords f₁ i * coords f₂ j) • ΦL (x ^ (((i : ℕ) + 1) + ((j : ℕ) + 1))) =
        (∑ i : Fin n, coords f₁ i • τ ^ ((i : ℕ) + 1)) *
          (∑ j : Fin n, coords f₂ j • τ ^ ((j : ℕ) + 1)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (coords f₁ i * coords f₂ j) • Φ (x ^ (((i : ℕ) + 1) + ((j : ℕ) + 1))) = _
      rw [hΦ_pow, pow_add, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]; ring
    have hterm2 : ∑ k : Fin n, coords f₂ k • ΦL ((rem f₁).1 * x ^ ((k : ℕ) + 1)) =
        (T (rem f₁)).1 * ∑ k : Fin n, coords f₂ k • τ ^ ((k : ℕ) + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      change coords f₂ k • Φ ((rem f₁).1 * x ^ ((k : ℕ) + 1)) = _
      rw [hΦ_B_mul_pow, Algebra.mul_smul_comm]
    have hterm3 : ∑ k : Fin n, coords f₁ k • ΦL ((rem f₂).1 * x ^ ((k : ℕ) + 1)) =
        (∑ k : Fin n, coords f₁ k • τ ^ ((k : ℕ) + 1)) * (T (rem f₂)).1 := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      change coords f₁ k • Φ ((rem f₂).1 * x ^ ((k : ℕ) + 1)) = _
      rw [hΦ_B_mul_pow, mul_comm (T (rem f₂)).1, Algebra.smul_mul_assoc]
    have hterm4 : ΦL ((rem f₁ * rem f₂ : B) : A) = (T (rem f₁)).1 * (T (rem f₂)).1 := by
      change Φ ((rem f₁ * rem f₂ : B) : A) = _; rw [hΦ_B, map_mul, Subalgebra.coe_mul]
    rw [hterm1, hterm2, hterm3, hterm4]; dsimp only [Φ]; ring
  exact ⟨{ toFun := Φ
           map_one' := by simpa only [pow_zero] using hΦ_pow 0
           map_mul' := hΦ_mul
           map_zero' := by simpa only [Subalgebra.coe_zero, map_zero] using hΦ_B 0
           map_add' := hΦ_add
           commutes' := fun c ↦ by
             simpa only [Subalgebra.coe_algebraMap, AlgEquiv.commutes] using
               hΦ_B (algebraMap ℂ B c) }, hΦ_B⟩

private theorem exists_algEquiv_extending_higherDerivAut
    {A : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (x : A) (hx_ne : x ≠ 0) {n : ℕ} (B : Subalgebra ℂ A) (ev0 : A →ₐ[ℂ] ℂ)
    (hpow_mem : ∀ k : ℕ, n < k → x ^ k ∈ B)
    (hsub_mul_mem : ∀ (g : B) (m : ℕ), 1 ≤ m → (g.1 - algebraMap ℂ A (ev0 g.1)) * x ^ m ∈ B)
    (hdecomp : ∀ f : A, ∃! p : (Fin n → ℂ) × B,
      f = ∑ k : Fin n, p.1 k • x ^ ((k : ℕ) + 1) + p.2.1)
    (hroot : ∀ u v : A, u ≠ 0 → v ^ (n + 1) = u ^ (n + 2) → ∃ τ : A, u * τ = v ∧ τ ^ (n + 1) = u)
    (T₀ : B ≃ₙₐ[ℂ] B) :
    ∃ E : A ≃ₐ[ℂ] A, ∀ f : B, E f.1 = (T₀ f).1 := by
  have hideal_mem : ∀ f : A, f * x ^ (n + 1) ∈ B := fun f ↦ by
    obtain ⟨⟨c, g⟩, hfg, -⟩ := hdecomp f
    rw [hfg, add_mul, Finset.sum_mul]
    refine B.add_mem (B.sum_mem fun k _ ↦ ?_)
      (B.mul_mem g.2 (hpow_mem (n + 1) (Nat.lt_succ_self n)))
    rw [Algebra.smul_mul_assoc, ← pow_add]
    exact B.smul_mem (hpow_mem _ (by omega)) (c k)
  let T : B ≃ₐ[ℂ] B := (toAlgEquivOfUnital T₀)
  obtain ⟨F, hFB⟩ :=
    exists_algHom_extending_higherDerivAut x hx_ne B ev0 hpow_mem hsub_mul_mem hdecomp hroot T
  obtain ⟨G, hGB⟩ :=
    exists_algHom_extending_higherDerivAut x hx_ne B ev0 hpow_mem hsub_mul_mem hdecomp hroot T.symm
  have hpow_ne : x ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hx_ne
  have hGF : ∀ f : A, G (F f) = f := fun f ↦ by
    let b : B := ⟨f * x ^ (n + 1), hideal_mem f⟩
    have hB_eq : G (F b.1) = b.1 := by rw [hFB b, hGB (T b), AlgEquiv.symm_apply_apply]
    change G (F (f * x ^ (n + 1))) = f * x ^ (n + 1) at hB_eq
    have hb₁_eq : G (F (x ^ (n + 1))) = x ^ (n + 1) := by
      let b₁ : B := ⟨x ^ (n + 1), hpow_mem (n + 1) (Nat.lt_succ_self n)⟩
      simpa only [AlgEquiv.symm_apply_apply] using
        (hFB b₁ ▸ hGB (T b₁) : G (F b₁.1) = (T.symm (T b₁)).1)
    rw [map_mul, map_mul, hb₁_eq] at hB_eq
    exact mul_right_cancel₀ hpow_ne hB_eq
  have hFG : ∀ f : A, F (G f) = f := fun f ↦ by
    let b : B := ⟨f * x ^ (n + 1), hideal_mem f⟩
    have hB_eq : F (G b.1) = b.1 := by rw [hGB b, hFB (T.symm b), AlgEquiv.apply_symm_apply]
    change F (G (f * x ^ (n + 1))) = f * x ^ (n + 1) at hB_eq
    have hb₁_eq : F (G (x ^ (n + 1))) = x ^ (n + 1) := by
      let b₁ : B := ⟨x ^ (n + 1), hpow_mem (n + 1) (Nat.lt_succ_self n)⟩
      simpa only [AlgEquiv.apply_symm_apply] using
        (hGB b₁ ▸ hFB (T.symm b₁) : F (G b₁.1) = (T (T.symm b₁)).1)
    rw [map_mul, map_mul, hb₁_eq] at hB_eq
    exact mul_right_cancel₀ hpow_ne hB_eq
  exact ⟨AlgEquiv.ofAlgHom F G (AlgHom.ext hFG) (AlgHom.ext hGF), hFB⟩

end HigherDerivExtensionEngine

/-! ### 4. Origin automorphism classifications ($\mathcal{A}_0$, $\mathcal{B}_0$,
$\mathcal{A}_0^n$, $\mathcal{B}_0^n$) -/

section OriginClassifications

private lemma discAutMap_eq_zero_iff_discAut_eq_rotation (φ : TauCeti.unitDiscAut) :
    discAutMap φ 0 = 0 ↔ ∃ u : Circle, φ = discRotation u :=
  discAutMap_zero_eq_zero_iff

private noncomputable def nonUnitalAlgEquivOfEq {R A : Type*} [CommSemiring R]
    [NonUnitalSemiring A] [Module R A] (S₁ S₂ : NonUnitalSubalgebra R A)
    (h : (S₁ : Set A) = S₂) : S₁ ≃ₙₐ[R] S₂ where
  toFun x := ⟨x.1, Set.ext_iff.mp h x.1 |>.mp x.2⟩
  invFun y := ⟨y.1, Set.ext_iff.mp h y.1 |>.mpr y.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private noncomputable def subalgebraNonUnitalEquivOfEq {R A : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] (S₁ S₂ : Subalgebra R A) (h : S₁ = S₂) :
    S₁ ≃ₙₐ[R] S₂ where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun y := ⟨y.1, h.symm ▸ y.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private lemma hInftyCoord_ne_zero :
    (hInftyCoord : HInftyBanachAlg (ball (0 : ℂ) 1)) ≠ 0 := by
  intro h
  have h1 := congrArg (fun F : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ bcfZeroExtend F.1 (1 / 2)) h
  rw [bcfZeroExtend_hInftyCoord_of_mem (by norm_num : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1),
    bcfZeroExtend_of_mem _ (by norm_num : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1)] at h1
  change (1 / 2 : ℂ) = 0 at h1
  norm_num at h1

private lemma diskCoord_ne_zero : (diskCoord : DiskAlgebra) ≠ 0 := by
  intro h
  have h1 := congrArg (fun F : DiskAlgebra ↦ F.1 ⟨1 / 2, by norm_num⟩) h
  change (1 / 2 : ℂ) = 0 at h1
  norm_num at h1

private lemma bcfZeroExtend_hInftyCompAut_pow_coord {n : ℕ} (φ : TauCeti.unitDiscAut)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bcfZeroExtend (hInftyCompAut φ (hInftyCoord ^ n)).1 z = (discAutMap φ z) ^ n := by
  rw [map_pow, bcfZeroExtend_pow_of_mem _ _ hz, bcfZeroExtend_hInftyCompAut_of_mem _ _ hz,
    bcfZeroExtend_hInftyCoord_of_mem (mapsTo_discAutMap_ball φ hz)]

private lemma bijOn_hInftyCompAut_jetVanishing_of_eq_point (a : Complex.UnitDisc) (n : ℕ)
    (φ : TauCeti.unitDiscAut) (hφa : discAutMap φ (a : ℂ) = (a : ℂ)) :
    BijOn (hInftyCompAut φ) (hInftyJetVanishingSubalgebra a n)
      (hInftyJetVanishingSubalgebra a n) := by
  rw [hInftyJetVanishingSubalgebra_eq_principal, bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_iff]
  have hdiv_ball : ∀ z ∈ ball (0 : ℂ) 1,
      (discAutMap φ z - (a : ℂ)) / (z - (a : ℂ)) ≠ 0 ∨ z = (a : ℂ) := fun z hz ↦ by
    by_cases hza : z = (a : ℂ)
    · right; exact hza
    · left
      have hnum : discAutMap φ z - (a : ℂ) ≠ 0 := sub_ne_zero.mpr fun heq ↦ hza <| by
        have h1 := congrArg (discAutMap φ⁻¹) heq
        rwa [discAutMap_inv_apply_of_mem_ball φ hz,
          ← hφa, discAutMap_inv_apply_of_mem_ball φ (coe_unitDisc_mem_ball a)] at h1
      exact div_ne_zero hnum (sub_ne_zero.mpr hza)
  have hmaps_to : ∀ (ψ : TauCeti.unitDiscAut) (hψa : discAutMap ψ (a : ℂ) = (a : ℂ)),
      ∃ g : HInftyBanachAlg (ball (0 : ℂ) 1),
        hInftyCompAut ψ (hInftyCoord - algebraMap ℂ _ (a : ℂ)) =
          (hInftyCoord - algebraMap ℂ _ (a : ℂ)) * g := by
    intro ψ hψa
    have hha : (a : ℂ) ∈ ball (0 : ℂ) 1 := coe_unitDisc_mem_ball a
    obtain ⟨g, hg⟩ := exists_hInfty_sub_eq_coord_sub_mul
      (hInftyCompAut ψ (hInftyCoord - algebraMap ℂ _ (a : ℂ))) hha
    have hev_a : (hInftyCompAut ψ (hInftyCoord - algebraMap ℂ _ (a : ℂ))).1 ⟨(a : ℂ), hha⟩ = 0 := by
      simp [hψa, Algebra.algebraMap_eq_smul_one]
    rw [hev_a, map_zero, sub_zero] at hg
    exact ⟨g, hg⟩
  obtain ⟨g₁, hg₁⟩ := hmaps_to φ hφa
  have hφinv_a : discAutMap φ⁻¹ (a : ℂ) = (a : ℂ) := by
    have h1 := congrArg (discAutMap φ⁻¹) hφa
    rw [discAutMap_inv_apply_of_mem_ball φ (coe_unitDisc_mem_ball a)] at h1
    exact h1.symm
  obtain ⟨g₂, hg₂⟩ := hmaps_to φ⁻¹ hφinv_a
  have hunit_g₁ : IsUnit g₁ := by
    have hprod : (hInftyCoord - algebraMap ℂ _ (a : ℂ)) * (g₁ * hInftyCompAut φ g₂) =
        (hInftyCoord - algebraMap ℂ _ (a : ℂ)) * 1 := by
      calc (hInftyCoord - algebraMap ℂ _ (a : ℂ)) * (g₁ * hInftyCompAut φ g₂)
          = ((hInftyCoord - algebraMap ℂ _ (a : ℂ)) * g₁) * hInftyCompAut φ g₂ := by ring
        _ = hInftyCompAut φ (hInftyCoord - algebraMap ℂ _ (a : ℂ)) * hInftyCompAut φ g₂ := by
            rw [← hg₁]
        _ = hInftyCompAut φ ((hInftyCoord - algebraMap ℂ _ (a : ℂ)) * g₂) := by rw [map_mul]
        _ = hInftyCompAut φ (hInftyCompAut φ⁻¹ (hInftyCoord - algebraMap ℂ _ (a : ℂ))) := by
            rw [← hg₂]
        _ = (hInftyCoord - algebraMap ℂ _ (a : ℂ)) * 1 := by
            rw [← hInftyCompAut_mul_apply, inv_mul_cancel, hInftyCompAut_one]
            exact (mul_one _).symm
    have hcoord_ne : hInftyCoord - algebraMap ℂ _ (a : ℂ) ≠ 0 := fun h0 ↦ by
      have hw : ∃ w ∈ ball (0 : ℂ) 1, w ≠ (a : ℂ) := by
        by_cases ha0 : (a : ℂ) = 0
        · exact ⟨1 / 2, by norm_num, by rw [ha0]; norm_num⟩
        · exact ⟨0, mem_ball_self zero_lt_one, Ne.symm ha0⟩
      rcases hw with ⟨w, hwb, hwa⟩
      have hzw := congrArg (fun F : HInftyBanachAlg (ball (0 : ℂ) 1) ↦
        bcfZeroExtend F.1 w) h0
      rw [bcfZeroExtend_sub_of_mem _ _ hwb, bcfZeroExtend_hInftyCoord_of_mem hwb,
        bcfZeroExtend_algebraMap_of_mem _ hwb, bcfZeroExtend_of_mem _ hwb] at hzw
      change w - (a : ℂ) = 0 at hzw
      exact hwa (sub_eq_zero.mp hzw)
    exact IsUnit.of_mul_eq_one (hInftyCompAut φ g₂) (mul_left_cancel₀ hcoord_ne hprod)
  refine ⟨g₁ ^ n, hunit_g₁.pow n, ?_⟩
  rw [map_pow, hg₁, mul_pow]

/-- Composition with a disc automorphism $\varphi$ maps $\mathcal{A}_0^n$ ($n \ge 1$) bijectively
onto itself if and only if $\varphi$ is a rotation $z \mapsto u z$ ($u \in S^1$). -/
theorem bijOn_hInftyCompAut_jetVanishing_zero_iff {n : ℕ} (hn : 1 ≤ n)
    (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyJetVanishingSubalgebra 0 n)
        (hInftyJetVanishingSubalgebra 0 n) ↔
      ∃ u : Circle, φ = discRotation u := by
  refine ⟨fun hBij ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · have hmem : hInftyCompAut φ (hInftyCoord ^ n) ∈ hInftyJetVanishingSubalgebra 0 n :=
      hBij.mapsTo (by
        rw [hInftyJetVanishingSubalgebra_zero_eq_principal]
        exact self_mem_hInftyPrincipalSubalgebra _)
    rw [hInftyJetVanishingSubalgebra_zero_eq_principal, mem_hInftyPrincipalSubalgebra_iff] at hmem
    rcases hmem with ⟨g, hg⟩
    have h0 := congrArg (fun F : HInftyBanachAlg (ball (0 : ℂ) 1) ↦
      bcfZeroExtend F.1 0) hg
    rw [bcfZeroExtend_hInftyCompAut_pow_coord φ (mem_ball_self zero_lt_one),
      bcfZeroExtend_mul_of_mem _ _ (mem_ball_self zero_lt_one),
      bcfZeroExtend_pow_of_mem _ _ (mem_ball_self zero_lt_one),
      bcfZeroExtend_hInftyCoord_of_mem (mem_ball_self zero_lt_one),
      zero_pow (Nat.pos_iff_ne_zero.mp hn), zero_mul] at h0
    exact (discAutMap_eq_zero_iff_discAut_eq_rotation φ).mp (eq_zero_of_pow_eq_zero h0)
  · have hu0 : discAutMap φ 0 = 0 := (discAutMap_eq_zero_iff_discAut_eq_rotation φ).mpr ⟨u, hu⟩
    exact bijOn_hInftyCompAut_jetVanishing_of_eq_point 0 n φ (by simpa using hu0)

/-- **Origin jet-vanishing automorphism classification**: for $n \ge 1$, every algebra
automorphism $T$ of $\mathcal{A}_0^n$ is induced by a unique rotation $u \in S^1$, i.e.,
$T(f) = f(u z)$. -/
theorem existsUnique_circle_of_hInftyJetVanishing_zero_aut {n : ℕ} (hn : 1 ≤ n)
    (T : hInftyJetVanishingSubalgebra 0 n ≃ₙₐ[ℂ] hInftyJetVanishingSubalgebra 0 n) :
    ∃! u : Circle, ∀ f : hInftyJetVanishingSubalgebra 0 n,
      (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftyCompAut (discRotation u) f.1 := by
  let e : hInftyJetVanishingSubalgebra 0 n ≃ₙₐ[ℂ] hInftyPrincipalSubalgebra (hInftyCoord ^ n) :=
    nonUnitalAlgEquivOfEq (hInftyJetVanishingSubalgebra 0 n)
      (hInftyPrincipalSubalgebra (hInftyCoord ^ n))
      (congrArg SetLike.coe (hInftyJetVanishingSubalgebra_zero_eq_principal n))
  let T' : hInftyPrincipalSubalgebra (hInftyCoord ^ n) ≃ₙₐ[ℂ]
      hInftyPrincipalSubalgebra (hInftyCoord ^ n) :=
    (e.symm.trans T).trans e
  have hψ_ne : hInftyCoord ^ n ≠ 0 := pow_ne_zero n hInftyCoord_ne_zero
  obtain ⟨φ, hφ, hφ_uniq⟩ := existsUnique_discAut_of_hInftyPrincipalSubalgebra_aut hψ_ne T'
  have hT_eq : ∀ f : hInftyJetVanishingSubalgebra 0 n,
      (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftyCompAut φ f.1 := fun f ↦ by
    have h1 := hφ (e f)
    change ((e (T f) : hInftyPrincipalSubalgebra (hInftyCoord ^ n)) :
        HInftyBanachAlg (ball (0 : ℂ) 1)) =
      hInftyCompAut φ (e f).1 at h1
    exact h1
  have hBij : BijOn (hInftyCompAut φ) (hInftyJetVanishingSubalgebra 0 n)
      (hInftyJetVanishingSubalgebra 0 n) :=
    (exists_nonUnitalAlgEquiv_eq_iff _ _ (hInftyCompAut φ)).mp ⟨T, hT_eq⟩
  obtain ⟨u, rfl⟩ := (bijOn_hInftyCompAut_jetVanishing_zero_iff hn φ).mp hBij
  refine ⟨u, hT_eq, fun v hv ↦ ?_⟩
  have hrot : discRotation v = discRotation u :=
    hφ_uniq (discRotation v) fun g ↦ hv (e.symm g)
  exact discRotation_injective hrot

/-- Real-angle version of `existsUnique_circle_of_hInftyJetVanishing_zero_aut`. -/
theorem exists_real_of_hInftyJetVanishing_zero_aut {n : ℕ} (hn : 1 ≤ n)
    (T : hInftyJetVanishingSubalgebra 0 n ≃ₙₐ[ℂ] hInftyJetVanishingSubalgebra 0 n) :
    ∃ θ : ℝ, ∀ f : hInftyJetVanishingSubalgebra 0 n,
      (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        hInftyCompAut (discRotation (Circle.exp θ)) f.1 := by
  obtain ⟨u, hu, -⟩ := existsUnique_circle_of_hInftyJetVanishing_zero_aut hn T
  exact ⟨Complex.arg (u : ℂ), by simpa only [Circle.exp_arg] using hu⟩

/-- **Characterization of automorphisms of $\mathcal{A}_0^n$** ($n \ge 1$): a map
$T : \mathcal{A}_0^n \to \mathcal{A}_0^n$ is an algebra automorphism if and only if there exists
$u \in S^1$ such that $T(f)(z) = f(u z)$ for all $f \in \mathcal{A}_0^n$. -/
theorem exists_nonUnitalAlgEquiv_hInftyJetVanishing_zero_iff {n : ℕ} (hn : 1 ≤ n)
    (T : hInftyJetVanishingSubalgebra 0 n → hInftyJetVanishingSubalgebra 0 n) :
    (∃ e : hInftyJetVanishingSubalgebra 0 n ≃ₙₐ[ℂ] hInftyJetVanishingSubalgebra 0 n, ⇑e = T) ↔
      ∃ u : Circle, ∀ f : hInftyJetVanishingSubalgebra 0 n,
        (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftyCompAut (discRotation u) f.1 := by
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · obtain ⟨u, hu, -⟩ := existsUnique_circle_of_hInftyJetVanishing_zero_aut hn e
    exact ⟨u, fun f ↦ by rw [← he]; exact hu f⟩
  · have hBij := (bijOn_hInftyCompAut_jetVanishing_zero_iff hn (discRotation u)).mpr ⟨u, rfl⟩
    refine ⟨equivOfBijOn hBij, funext fun f ↦ Subtype.ext ?_⟩
    rw [coe_equivOfBijOn_apply, hu f]

/-- Composition with $\varphi \in \mathrm{Aut}(\mathbb{D})$ maps $\mathcal{A}_0$ bijectively onto
itself if and only if $\varphi$ is a rotation $z \mapsto u z$ ($u \in S^1$). -/
theorem bijOn_hInftyCompAut_evalZero_zero_iff (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyEvalZeroSubalgebra 0) (hInftyEvalZeroSubalgebra 0) ↔
      ∃ u : Circle, φ = discRotation u := by
  simpa only [hInftyJetVanishingSubalgebra_one_eq] using
    bijOn_hInftyCompAut_jetVanishing_zero_iff (n := 1) le_rfl φ

/-- Every algebra automorphism $T$ of $\mathcal{A}_0$ is induced by a unique rotation
$u \in S^1$. -/
theorem existsUnique_circle_of_hInftyEvalZero_zero_aut
    (T : hInftyEvalZeroSubalgebra 0 ≃ₙₐ[ℂ] hInftyEvalZeroSubalgebra 0) :
    ∃! u : Circle, ∀ f : hInftyEvalZeroSubalgebra 0,
      (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftyCompAut (discRotation u) f.1 := by
  let e : hInftyEvalZeroSubalgebra 0 ≃ₙₐ[ℂ] hInftyJetVanishingSubalgebra 0 1 :=
    nonUnitalAlgEquivOfEq _ _ (congrArg SetLike.coe (hInftyJetVanishingSubalgebra_one_eq 0).symm)
  obtain ⟨u, hu, huniq⟩ :=
    existsUnique_circle_of_hInftyJetVanishing_zero_aut (n := 1) le_rfl ((e.symm.trans T).trans e)
  refine ⟨u, fun f ↦ ?_, fun v hv ↦ huniq v fun g ↦ ?_⟩
  · have h1 := hu (e f)
    change ((e (T f) : hInftyJetVanishingSubalgebra 0 1) : HInftyBanachAlg (ball (0 : ℂ) 1)) =
      hInftyCompAut (discRotation u) (e f).1 at h1
    exact h1
  · exact hv (e.symm g)

/-- Real-angle version of `existsUnique_circle_of_hInftyEvalZero_zero_aut`. -/
theorem exists_real_of_hInftyEvalZero_zero_aut
    (T : hInftyEvalZeroSubalgebra 0 ≃ₙₐ[ℂ] hInftyEvalZeroSubalgebra 0) :
    ∃ θ : ℝ, ∀ f : hInftyEvalZeroSubalgebra 0,
      (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        hInftyCompAut (discRotation (Circle.exp θ)) f.1 := by
  obtain ⟨u, hu, -⟩ := existsUnique_circle_of_hInftyEvalZero_zero_aut T
  exact ⟨Complex.arg (u : ℂ), by simpa only [Circle.exp_arg] using hu⟩

/-- **Characterization of automorphisms of $\mathcal{A}_0$**: a self-map
$T : \mathcal{A}_0 \to \mathcal{A}_0$ is an algebra automorphism if and only if $T(f)(z) = f(u z)$
for some $u \in S^1$. -/
theorem exists_nonUnitalAlgEquiv_hInftyEvalZero_zero_iff
    (T : hInftyEvalZeroSubalgebra 0 → hInftyEvalZeroSubalgebra 0) :
    (∃ e : hInftyEvalZeroSubalgebra 0 ≃ₙₐ[ℂ] hInftyEvalZeroSubalgebra 0, ⇑e = T) ↔
      ∃ u : Circle, ∀ f : hInftyEvalZeroSubalgebra 0,
        (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftyCompAut (discRotation u) f.1 := by
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · obtain ⟨u, hu, -⟩ := existsUnique_circle_of_hInftyEvalZero_zero_aut e
    exact ⟨u, fun f ↦ by rw [← he]; exact hu f⟩
  · have hBij := (bijOn_hInftyCompAut_evalZero_zero_iff (discRotation u)).mpr ⟨u, rfl⟩
    refine ⟨equivOfBijOn hBij, funext fun f ↦ Subtype.ext ?_⟩
    rw [coe_equivOfBijOn_apply, hu f]

private lemma bijOn_hInftyCompAut_higherDerivZero_of_eq_point (a : Complex.UnitDisc) (n : ℕ)
    (φ : TauCeti.unitDiscAut) (hφa : discAutMap φ (a : ℂ) = (a : ℂ)) :
    BijOn (hInftyCompAut φ) (hInftyHigherDerivZeroSubalgebra a n)
      (hInftyHigherDerivZeroSubalgebra a n) := by
  have hmaps : ∀ (ψ : TauCeti.unitDiscAut), discAutMap ψ (a : ℂ) = (a : ℂ) →
      MapsTo (hInftyCompAut ψ) (hInftyHigherDerivZeroSubalgebra a n)
        (hInftyHigherDerivZeroSubalgebra a n) := by
    intro ψ hψa f hf
    rw [SetLike.mem_coe, mem_hInftyHigherDerivZeroSubalgebra_iff_sub_mem_jet] at hf ⊢
    have hval : bcfZeroExtend (hInftyCompAut ψ f).1 (a : ℂ) = bcfZeroExtend f.1 (a : ℂ) := by
      rw [bcfZeroExtend_hInftyCompAut_of_mem ψ f (coe_unitDisc_mem_ball a), hψa]
    rw [hval, ← AlgEquiv.commutes (hInftyCompAut ψ) (bcfZeroExtend f.1 (a : ℂ)), ← map_sub]
    have hJet := bijOn_hInftyCompAut_jetVanishing_of_eq_point a (n + 1) ψ hψa
    exact hJet.mapsTo hf
  have hφinv_a : discAutMap φ⁻¹ (a : ℂ) = (a : ℂ) := by
    have h1 := congrArg (discAutMap φ⁻¹) hφa
    rw [discAutMap_inv_apply_of_mem_ball φ (coe_unitDisc_mem_ball a)] at h1
    exact h1.symm
  have hBij_nu : BijOn (hInftyCompAut φ)
      (hInftyHigherDerivZeroSubalgebra a n).toNonUnitalSubalgebra
      (hInftyHigherDerivZeroSubalgebra a n).toNonUnitalSubalgebra :=
    (bijOn_algEquiv_iff _ _ (hInftyCompAut φ)).mpr
      ⟨hmaps φ hφa, hmaps φ⁻¹ hφinv_a⟩
  exact hBij_nu

/-- Composition with $\varphi \in \mathrm{Aut}(\mathbb{D})$ maps $\mathcal{B}_0^n$ ($n \ge 1$)
bijectively onto itself if and only if $\varphi$ is a rotation $z \mapsto u z$ ($u \in S^1$). -/
theorem bijOn_hInftyCompAut_higherDerivZero_zero_iff {n : ℕ} (hn : 1 ≤ n)
    (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyHigherDerivZeroSubalgebra 0 n)
        (hInftyHigherDerivZeroSubalgebra 0 n) ↔
      ∃ u : Circle, φ = discRotation u := by
  refine ⟨fun hBij ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · have hmem : hInftyCompAut φ (hInftyCoord ^ (n + 1)) ∈ hInftyHigherDerivZeroSubalgebra 0 n :=
      hBij.mapsTo (jetVanishing_succ_le_higherDerivZero 0 n (by
        rw [hInftyJetVanishingSubalgebra_zero_eq_principal]
        exact self_mem_hInftyPrincipalSubalgebra _))
    have hd1_bcf : deriv (bcfZeroExtend (hInftyCompAut φ (hInftyCoord ^ (n + 1))).1) 0 = 0 := by
      simpa only [iteratedDeriv_one, Complex.UnitDisc.coe_zero] using
        (mem_hInftyHigherDerivZeroSubalgebra_iff.mp hmem) 1 ⟨le_rfl, hn⟩
    have hev : bcfZeroExtend (hInftyCompAut φ (hInftyCoord ^ (n + 1))).1 =ᶠ[𝓝 (0 : ℂ)]
        fun z ↦ (discAutMap φ z) ^ (n + 1) :=
      eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) fun z hz ↦
        bcfZeroExtend_hInftyCompAut_pow_coord φ hz
    rw [hev.deriv_eq] at hd1_bcf
    have hφ_ana : AnalyticAt ℂ (discAutMap φ) 0 :=
      analyticOnNhd_discAutMap_closedBall φ 0 (mem_closedBall_self zero_le_one)
    have hderiv_pow : HasDerivAt (fun z ↦ (discAutMap φ z) ^ (n + 1))
        (((n + 1 : ℕ) : ℂ) * (discAutMap φ 0) ^ n * deriv (discAutMap φ) 0) 0 :=
      hφ_ana.differentiableAt.hasDerivAt.pow (n + 1)
    rw [hderiv_pow.deriv] at hd1_bcf
    have hn1_ne : (((n + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hdφ_ne : deriv (discAutMap φ) 0 ≠ 0 :=
      deriv_discAutMap_ne_zero_of_mem_closedBall φ (mem_closedBall_self zero_le_one)
    have hpow0 : (discAutMap φ 0) ^ n = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hd1_bcf).resolve_right hdφ_ne)).resolve_left hn1_ne
    exact (discAutMap_eq_zero_iff_discAut_eq_rotation φ).mp (eq_zero_of_pow_eq_zero hpow0)
  · have hu0 : discAutMap φ 0 = 0 := (discAutMap_eq_zero_iff_discAut_eq_rotation φ).mpr ⟨u, hu⟩
    exact bijOn_hInftyCompAut_higherDerivZero_of_eq_point 0 n φ (by simpa using hu0)

/-- **Origin higher-derivative automorphism classification**: for $n \ge 1$, every algebra
automorphism $T$ of $\mathcal{B}_0^n$ is induced by a unique rotation $u \in S^1$, i.e.,
$T(f) = f(u z)$. -/
theorem existsUnique_circle_of_hInftyHigherDerivZero_zero_nonUnitalAut {n : ℕ} (hn : 1 ≤ n)
    (T : hInftyHigherDerivZeroSubalgebra 0 n ≃ₙₐ[ℂ] hInftyHigherDerivZeroSubalgebra 0 n) :
    ∃! u : Circle, ∀ f : hInftyHigherDerivZeroSubalgebra 0 n,
      (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftyCompAut (discRotation u) f.1 := by
  let ev0 : HInftyBanachAlg (ball (0 : ℂ) 1) →ₐ[ℂ] ℂ :=
    { toFun := fun f ↦ bcfZeroExtend f.1 0
      map_one' := bcfZeroExtend_one_of_mem (mem_ball_self zero_lt_one)
      map_mul' := fun f g ↦ bcfZeroExtend_mul_of_mem f g (mem_ball_self zero_lt_one)
      map_zero' := by rw [bcfZeroExtend_of_mem _ (mem_ball_self zero_lt_one)]; rfl
      map_add' := fun f g ↦ bcfZeroExtend_add_of_mem f g (mem_ball_self zero_lt_one)
      commutes' := fun c ↦ bcfZeroExtend_algebraMap_of_mem c (mem_ball_self zero_lt_one) }
  have hpow_mem : ∀ k : ℕ, n < k → hInftyCoord ^ k ∈ hInftyHigherDerivZeroSubalgebra 0 n :=
    fun k hk ↦ jetVanishing_succ_le_higherDerivZero 0 n (by
      rw [hInftyJetVanishingSubalgebra_zero_eq_principal, mem_hInftyPrincipalSubalgebra_iff]
      obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = (n + 1) + d := ⟨k - (n + 1), by omega⟩
      exact ⟨hInftyCoord ^ d, pow_add hInftyCoord (n + 1) d⟩)
  have hsub_mul_mem : ∀ (g : hInftyHigherDerivZeroSubalgebra 0 n) (m : ℕ), 1 ≤ m →
      (g.1 - algebraMap ℂ _ (ev0 g.1)) * hInftyCoord ^ m ∈
        hInftyHigherDerivZeroSubalgebra 0 n := by
    intro g m hm1
    have hg_jet : g.1 - algebraMap ℂ _ (ev0 g.1) ∈ hInftyJetVanishingSubalgebra 0 (n + 1) :=
      mem_hInftyHigherDerivZeroSubalgebra_zero_iff.mp g.2
    rw [hInftyJetVanishingSubalgebra_zero_eq_principal, mem_hInftyPrincipalSubalgebra_iff] at hg_jet
    rcases hg_jet with ⟨q, hq⟩
    refine jetVanishing_succ_le_higherDerivZero 0 n ?_
    rw [hInftyJetVanishingSubalgebra_zero_eq_principal, mem_hInftyPrincipalSubalgebra_iff]
    exact ⟨q * hInftyCoord ^ m, by rw [hq]; ring⟩
  obtain ⟨E, hE⟩ := exists_algEquiv_extending_higherDerivAut hInftyCoord hInftyCoord_ne_zero
    (hInftyHigherDerivZeroSubalgebra 0 n) ev0 hpow_mem hsub_mul_mem
    (existsUnique_posTaylorSum_add_hInftyHigherDerivZeroSubalgebra n)
    (fun u v hu hpv ↦ exists_hInfty_root_of_pow_eq_pow_succ (Nat.succ_pos n) hu hpv) T
  obtain ⟨φ, hφ_eq, -⟩ := existsUnique_discAut_of_hInfty_aut E
  have hT_eq : ∀ f : hInftyHigherDerivZeroSubalgebra 0 n,
      (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftyCompAut φ f.1 := fun f ↦ by
    rw [← hE f, hφ_eq]
  have hBij : BijOn (hInftyCompAut φ) (hInftyHigherDerivZeroSubalgebra 0 n)
      (hInftyHigherDerivZeroSubalgebra 0 n) :=
    (exists_nonUnitalAlgEquiv_eq_iff
      (hInftyHigherDerivZeroSubalgebra 0 n).toNonUnitalSubalgebra
      (hInftyHigherDerivZeroSubalgebra 0 n).toNonUnitalSubalgebra
      (hInftyCompAut φ)).mp ⟨T, hT_eq⟩
  obtain ⟨u, rfl⟩ := (bijOn_hInftyCompAut_higherDerivZero_zero_iff hn φ).mp hBij
  refine ⟨u, hT_eq, fun v hv ↦ ?_⟩
  let b₁ : hInftyHigherDerivZeroSubalgebra 0 n :=
    ⟨hInftyCoord ^ (n + 1), hpow_mem (n + 1) (Nat.lt_succ_self n)⟩
  have heq_b₁ : hInftyCompAut (discRotation v) b₁.1 = hInftyCompAut (discRotation u) b₁.1 :=
    (hv b₁).symm.trans (hT_eq b₁)
  have hpow_eq : (v : ℂ) ^ (n + 1) = (u : ℂ) ^ (n + 1) := by
    have h1 := congrArg (fun F : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ bcfZeroExtend F.1 (1 / 2))
      heq_b₁
    rw [bcfZeroExtend_hInftyCompAut_pow_coord (discRotation v) (by norm_num),
      bcfZeroExtend_hInftyCompAut_pow_coord (discRotation u) (by norm_num),
      discAutMap_discRotation, discAutMap_discRotation, mul_pow, mul_pow] at h1
    exact mul_right_cancel₀ (pow_ne_zero (n + 1) (by norm_num : (1 / 2 : ℂ) ≠ 0)) h1
  -- Better: also check b₂ = z^(n+2) to get (v : ℂ)^(n+2) = (u : ℂ)^(n+2), hence v = u!
  let b₂ : hInftyHigherDerivZeroSubalgebra 0 n :=
    ⟨hInftyCoord ^ (n + 2), hpow_mem (n + 2) (by omega)⟩
  have heq_b₂ : hInftyCompAut (discRotation v) b₂.1 = hInftyCompAut (discRotation u) b₂.1 :=
    (hv b₂).symm.trans (hT_eq b₂)
  have hpow2_eq : (v : ℂ) ^ (n + 2) = (u : ℂ) ^ (n + 2) := by
    have h2 := congrArg (fun F : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ bcfZeroExtend F.1 (1 / 2))
      heq_b₂
    rw [bcfZeroExtend_hInftyCompAut_pow_coord (discRotation v) (by norm_num),
      bcfZeroExtend_hInftyCompAut_pow_coord (discRotation u) (by norm_num),
      discAutMap_discRotation, discAutMap_discRotation, mul_pow, mul_pow] at h2
    exact mul_right_cancel₀ (pow_ne_zero (n + 2) (by norm_num : (1 / 2 : ℂ) ≠ 0)) h2
  have hv_eq_u : (v : ℂ) = (u : ℂ) := by
    have hmul : (v : ℂ) ^ (n + 1) * (v : ℂ) = (v : ℂ) ^ (n + 1) * (u : ℂ) := by
      calc (v : ℂ) ^ (n + 1) * (v : ℂ) = (v : ℂ) ^ (n + 2) := (pow_succ (v : ℂ) (n + 1)).symm
        _ = (u : ℂ) ^ (n + 2) := hpow2_eq
        _ = (u : ℂ) ^ (n + 1) * (u : ℂ) := pow_succ (u : ℂ) (n + 1)
        _ = (v : ℂ) ^ (n + 1) * (u : ℂ) := by rw [hpow_eq]
    exact mul_left_cancel₀ (pow_ne_zero (n + 1) (Circle.coe_ne_zero v)) hmul
  exact Circle.ext hv_eq_u

/-- Unital `AlgEquiv` version of
`existsUnique_circle_of_hInftyHigherDerivZero_zero_nonUnitalAut`. -/
theorem existsUnique_circle_of_hInftyHigherDerivZero_zero_aut {n : ℕ} (hn : 1 ≤ n)
    (T : hInftyHigherDerivZeroSubalgebra 0 n ≃ₐ[ℂ] hInftyHigherDerivZeroSubalgebra 0 n) :
    ∃! u : Circle, ∀ f : hInftyHigherDerivZeroSubalgebra 0 n,
      (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftyCompAut (discRotation u) f.1 :=
  existsUnique_circle_of_hInftyHigherDerivZero_zero_nonUnitalAut hn (toNonUnitalAlgEquiv T)

/-- Real-angle version of `existsUnique_circle_of_hInftyHigherDerivZero_zero_nonUnitalAut`. -/
theorem exists_real_of_hInftyHigherDerivZero_zero_nonUnitalAut {n : ℕ} (hn : 1 ≤ n)
    (T : hInftyHigherDerivZeroSubalgebra 0 n ≃ₙₐ[ℂ] hInftyHigherDerivZeroSubalgebra 0 n) :
    ∃ θ : ℝ, ∀ f : hInftyHigherDerivZeroSubalgebra 0 n,
      (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        hInftyCompAut (discRotation (Circle.exp θ)) f.1 := by
  obtain ⟨u, hu, -⟩ := existsUnique_circle_of_hInftyHigherDerivZero_zero_nonUnitalAut hn T
  exact ⟨Complex.arg (u : ℂ), by simpa only [Circle.exp_arg] using hu⟩

/-- **Characterization of automorphisms of $\mathcal{B}_0^n$** ($n \ge 1$): a map
$T : \mathcal{B}_0^n \to \mathcal{B}_0^n$ is an algebra automorphism if and only if there exists
$u \in S^1$ such that $T(f)(z) = f(u z)$ for all $f \in \mathcal{B}_0^n$. -/
theorem exists_nonUnitalAlgEquiv_hInftyHigherDerivZero_zero_iff {n : ℕ} (hn : 1 ≤ n)
    (T : hInftyHigherDerivZeroSubalgebra 0 n → hInftyHigherDerivZeroSubalgebra 0 n) :
    (∃ e : hInftyHigherDerivZeroSubalgebra 0 n ≃ₙₐ[ℂ] hInftyHigherDerivZeroSubalgebra 0 n, ⇑e = T) ↔
      ∃ u : Circle, ∀ f : hInftyHigherDerivZeroSubalgebra 0 n,
        (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftyCompAut (discRotation u) f.1 := by
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · obtain ⟨u, hu, -⟩ := existsUnique_circle_of_hInftyHigherDerivZero_zero_nonUnitalAut hn e
    exact ⟨u, fun f ↦ by rw [← he]; exact hu f⟩
  · have hBij := (bijOn_hInftyCompAut_higherDerivZero_zero_iff hn (discRotation u)).mpr ⟨u, rfl⟩
    refine ⟨equivOfBijOn
      (S₁ := (hInftyHigherDerivZeroSubalgebra 0 n).toNonUnitalSubalgebra)
      (S₂ := (hInftyHigherDerivZeroSubalgebra 0 n).toNonUnitalSubalgebra) hBij,
      funext fun f ↦ Subtype.ext ?_⟩
    rw [coe_equivOfBijOn_apply, hu f]

/-- Composition with $\varphi \in \mathrm{Aut}(\mathbb{D})$ maps $\mathcal{B}_0$ bijectively onto
itself if and only if $\varphi$ is a rotation $z \mapsto u z$ ($u \in S^1$). -/
theorem bijOn_hInftyCompAut_derivZero_zero_iff (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyDerivZeroSubalgebra 0) (hInftyDerivZeroSubalgebra 0) ↔
      ∃ u : Circle, φ = discRotation u := by
  simpa only [hInftyHigherDerivZeroSubalgebra_one_eq] using
    bijOn_hInftyCompAut_higherDerivZero_zero_iff (n := 1) le_rfl φ

/-- Every algebra automorphism $T$ of $\mathcal{B}_0$ is induced by a unique rotation
$u \in S^1$. -/
theorem existsUnique_circle_of_hInftyDerivZero_zero_nonUnitalAut
    (T : hInftyDerivZeroSubalgebra 0 ≃ₙₐ[ℂ] hInftyDerivZeroSubalgebra 0) :
    ∃! u : Circle, ∀ f : hInftyDerivZeroSubalgebra 0,
      (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftyCompAut (discRotation u) f.1 := by
  let e : hInftyDerivZeroSubalgebra 0 ≃ₙₐ[ℂ] hInftyHigherDerivZeroSubalgebra 0 1 :=
    subalgebraNonUnitalEquivOfEq _ _ (hInftyHigherDerivZeroSubalgebra_one_eq 0).symm
  obtain ⟨u, hu, huniq⟩ := existsUnique_circle_of_hInftyHigherDerivZero_zero_nonUnitalAut
    (n := 1) le_rfl ((e.symm.trans T).trans e)
  refine ⟨u, fun f ↦ ?_, fun v hv ↦ huniq v fun g ↦ ?_⟩
  · have h1 := hu (e f)
    change ((e (T f) : hInftyHigherDerivZeroSubalgebra 0 1) :
        HInftyBanachAlg (ball (0 : ℂ) 1)) =
      hInftyCompAut (discRotation u) (e f).1 at h1
    exact h1
  · exact hv (e.symm g)

/-- Unital `AlgEquiv` version of `existsUnique_circle_of_hInftyDerivZero_zero_nonUnitalAut`. -/
theorem existsUnique_circle_of_hInftyDerivZero_zero_aut
    (T : hInftyDerivZeroSubalgebra 0 ≃ₐ[ℂ] hInftyDerivZeroSubalgebra 0) :
    ∃! u : Circle, ∀ f : hInftyDerivZeroSubalgebra 0,
      (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftyCompAut (discRotation u) f.1 :=
  existsUnique_circle_of_hInftyDerivZero_zero_nonUnitalAut (toNonUnitalAlgEquiv T)

/-- Real-angle version of `existsUnique_circle_of_hInftyDerivZero_zero_nonUnitalAut`. -/
theorem exists_real_of_hInftyDerivZero_zero_nonUnitalAut
    (T : hInftyDerivZeroSubalgebra 0 ≃ₙₐ[ℂ] hInftyDerivZeroSubalgebra 0) :
    ∃ θ : ℝ, ∀ f : hInftyDerivZeroSubalgebra 0,
      (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        hInftyCompAut (discRotation (Circle.exp θ)) f.1 := by
  obtain ⟨u, hu, -⟩ := existsUnique_circle_of_hInftyDerivZero_zero_nonUnitalAut T
  exact ⟨Complex.arg (u : ℂ), by simpa only [Circle.exp_arg] using hu⟩

/-- **Characterization of automorphisms of $\mathcal{B}_0$**: a self-map
$T : \mathcal{B}_0 \to \mathcal{B}_0$ is an algebra automorphism if and only if $T(f)(z) = f(u z)$
for some $u \in S^1$. -/
theorem exists_nonUnitalAlgEquiv_hInftyDerivZero_zero_iff
    (T : hInftyDerivZeroSubalgebra 0 → hInftyDerivZeroSubalgebra 0) :
    (∃ e : hInftyDerivZeroSubalgebra 0 ≃ₙₐ[ℂ] hInftyDerivZeroSubalgebra 0, ⇑e = T) ↔
      ∃ u : Circle, ∀ f : hInftyDerivZeroSubalgebra 0,
        (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftyCompAut (discRotation u) f.1 := by
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · obtain ⟨u, hu, -⟩ := existsUnique_circle_of_hInftyDerivZero_zero_nonUnitalAut e
    exact ⟨u, fun f ↦ by rw [← he]; exact hu f⟩
  · have hBij := (bijOn_hInftyCompAut_derivZero_zero_iff (discRotation u)).mpr ⟨u, rfl⟩
    refine ⟨equivOfBijOn
      (S₁ := (hInftyDerivZeroSubalgebra 0).toNonUnitalSubalgebra)
      (S₂ := (hInftyDerivZeroSubalgebra 0).toNonUnitalSubalgebra) hBij,
      funext fun f ↦ Subtype.ext ?_⟩
    rw [coe_equivOfBijOn_apply, hu f]



/-- Composition with $\varphi \in \mathrm{Aut}(\mathbb{D})$ maps $\tilde{\mathcal{A}}_0^n$
bijectively onto itself ($n \ge 1$) if and only if $\varphi$ is a rotation. -/
theorem bijOn_diskAlgebraCompAut_jetVanishing_zero_iff {n : ℕ} (hn : 1 ≤ n)
    (φ : TauCeti.unitDiscAut) :
    BijOn (diskAlgebraCompAut φ) (diskAlgebraJetVanishingSubalgebra 0 n)
        (diskAlgebraJetVanishingSubalgebra 0 n) ↔
      ∃ u : Circle, φ = discRotation u := by
  refine ⟨fun hBij ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · have hmem : diskAlgebraCompAut φ (diskCoord ^ n) ∈ diskAlgebraJetVanishingSubalgebra 0 n :=
      hBij.mapsTo (by
        rw [diskAlgebraJetVanishingSubalgebra_zero_eq_principal]
        exact self_mem_diskAlgebraPrincipalSubalgebra _)
    rw [diskAlgebraJetVanishingSubalgebra_zero_eq_principal, mem_diskAlgebraPrincipalSubalgebra_iff]
      at hmem
    rcases hmem with ⟨g, hg⟩
    have h0 := congrArg (fun F : DiskAlgebra ↦ F.1 ⟨0, mem_closedBall_self zero_le_one⟩) hg
    have hpow_eval : ∀ (G : DiskAlgebra) (m : ℕ) (z : closedBall (0 : ℂ) 1),
        (G ^ m).1 z = G.1 z ^ m := by
      intro G m z; induction m with
      | zero => rfl
      | succ k ih => change (G ^ k * G).1 z = _; rw [pow_succ, ← ih]; rfl
    rw [map_pow] at h0
    change ((diskAlgebraCompAut φ diskCoord) ^ n).1 ⟨0, mem_closedBall_self zero_le_one⟩ =
      (diskCoord ^ n).1 ⟨0, mem_closedBall_self zero_le_one⟩ *
        g.1 ⟨0, mem_closedBall_self zero_le_one⟩ at h0
    rw [hpow_eval, hpow_eval, coe_diskAlgebraCompAut_apply, coe_diskCoord_apply] at h0
    change (discAutMap φ 0) ^ n = ((0 : ℂ) ^ n) * g.1 ⟨0, mem_closedBall_self zero_le_one⟩ at h0
    rw [zero_pow (Nat.pos_iff_ne_zero.mp hn), zero_mul] at h0
    exact (discAutMap_eq_zero_iff_discAut_eq_rotation φ).mp (eq_zero_of_pow_eq_zero h0)
  · rw [hu]
    have hBijH := (bijOn_hInftyCompAut_jetVanishing_zero_iff hn (discRotation u)).mpr ⟨u, rfl⟩
    have hBijH_symm := (bijOn_algEquiv_iff _ _
      (hInftyCompAut (discRotation u))).mp hBijH
    refine (bijOn_algEquiv_iff _ _
      (diskAlgebraCompAut (discRotation u))).mpr ⟨fun f hf ↦ ?_, fun f hf ↦ ?_⟩
    · rw [SetLike.mem_coe, mem_diskAlgebraJetVanishingSubalgebra_iff_toHInfty,
        diskAlgebraToHInfty_diskAlgebraCompAut]
      exact hBijH.mapsTo (mem_diskAlgebraJetVanishingSubalgebra_iff_toHInfty.mp hf)
    · rw [SetLike.mem_coe, mem_diskAlgebraJetVanishingSubalgebra_iff_toHInfty,
        diskAlgebraCompAut_symm, diskAlgebraToHInfty_diskAlgebraCompAut]
      have hinv := hBijH_symm.2 (mem_diskAlgebraJetVanishingSubalgebra_iff_toHInfty.mp hf)
      simpa only [hInftyCompAut_symm, SetLike.mem_coe] using hinv

/-- Every algebra automorphism of $\tilde{\mathcal{A}}_0^n$ ($n \ge 1$) is induced by a unique
circle rotation. -/
theorem existsUnique_circle_of_diskAlgebraJetVanishing_zero_aut {n : ℕ} (hn : 1 ≤ n)
    (T : diskAlgebraJetVanishingSubalgebra 0 n ≃ₙₐ[ℂ] diskAlgebraJetVanishingSubalgebra 0 n) :
    ∃! u : Circle, ∀ f : diskAlgebraJetVanishingSubalgebra 0 n,
      (T f : DiskAlgebra) = diskAlgebraCompAut (discRotation u) f.1 := by
  let e : diskAlgebraJetVanishingSubalgebra 0 n ≃ₙₐ[ℂ]
      diskAlgebraPrincipalSubalgebra (diskCoord ^ n) :=
    nonUnitalAlgEquivOfEq (diskAlgebraJetVanishingSubalgebra 0 n)
      (diskAlgebraPrincipalSubalgebra (diskCoord ^ n))
      (congrArg SetLike.coe (diskAlgebraJetVanishingSubalgebra_zero_eq_principal n))
  let T' : diskAlgebraPrincipalSubalgebra (diskCoord ^ n) ≃ₙₐ[ℂ]
      diskAlgebraPrincipalSubalgebra (diskCoord ^ n) :=
    (e.symm.trans T).trans e
  have hψ_ne : diskCoord ^ n ≠ 0 := pow_ne_zero n diskCoord_ne_zero
  obtain ⟨φ, hφ, hφ_uniq⟩ := existsUnique_discAut_of_diskAlgebraPrincipalSubalgebra_aut hψ_ne T'
  have hT_eq : ∀ f : diskAlgebraJetVanishingSubalgebra 0 n,
      (T f : DiskAlgebra) = diskAlgebraCompAut φ f.1 := fun f ↦ by
    have h1 := hφ (e f)
    change ((e (T f) : diskAlgebraPrincipalSubalgebra (diskCoord ^ n)) : DiskAlgebra) =
      diskAlgebraCompAut φ (e f).1 at h1
    exact h1
  have hBij : BijOn (diskAlgebraCompAut φ) (diskAlgebraJetVanishingSubalgebra 0 n)
      (diskAlgebraJetVanishingSubalgebra 0 n) :=
    (exists_nonUnitalAlgEquiv_eq_iff _ _ (diskAlgebraCompAut φ)).mp ⟨T, hT_eq⟩
  obtain ⟨u, rfl⟩ := (bijOn_diskAlgebraCompAut_jetVanishing_zero_iff hn φ).mp hBij
  refine ⟨u, hT_eq, fun v hv ↦ ?_⟩
  have hrot : discRotation v = discRotation u :=
    hφ_uniq (discRotation v) fun g ↦ hv (e.symm g)
  exact discRotation_injective hrot

/-- Composition with $\varphi \in \mathrm{Aut}(\mathbb{D})$ maps $\tilde{\mathcal{B}}_0^n$
bijectively onto itself ($n \ge 1$) if and only if $\varphi$ is a rotation. -/
theorem bijOn_diskAlgebraCompAut_higherDerivZero_zero_iff {n : ℕ} (hn : 1 ≤ n)
    (φ : TauCeti.unitDiscAut) :
    BijOn (diskAlgebraCompAut φ) (diskAlgebraHigherDerivZeroSubalgebra 0 n)
        (diskAlgebraHigherDerivZeroSubalgebra 0 n) ↔
      ∃ u : Circle, φ = discRotation u := by
  refine ⟨fun hBij ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · have hmem : diskAlgebraCompAut φ (diskCoord ^ (n + 1)) ∈
        diskAlgebraHigherDerivZeroSubalgebra 0 n :=
      hBij.mapsTo (diskJetVanishing_succ_le_higherDerivZero 0 n (by
        rw [diskAlgebraJetVanishingSubalgebra_zero_eq_principal]
        exact self_mem_diskAlgebraPrincipalSubalgebra _))
    rw [mem_diskAlgebraHigherDerivZeroSubalgebra_iff_toHInfty,
      diskAlgebraToHInfty_diskAlgebraCompAut, map_pow, diskAlgebraToHInfty_diskCoord] at hmem
    have hd1_bcf : deriv (bcfZeroExtend (hInftyCompAut φ (hInftyCoord ^ (n + 1))).1) 0 = 0 := by
      simpa only [iteratedDeriv_one, Complex.UnitDisc.coe_zero] using
        (mem_hInftyHigherDerivZeroSubalgebra_iff.mp hmem) 1 ⟨le_rfl, hn⟩
    have hev : bcfZeroExtend (hInftyCompAut φ (hInftyCoord ^ (n + 1))).1 =ᶠ[𝓝 (0 : ℂ)]
        fun z ↦ (discAutMap φ z) ^ (n + 1) :=
      eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) fun z hz ↦
        bcfZeroExtend_hInftyCompAut_pow_coord φ hz
    rw [hev.deriv_eq] at hd1_bcf
    have hφ_ana : AnalyticAt ℂ (discAutMap φ) 0 :=
      analyticOnNhd_discAutMap_closedBall φ 0 (mem_closedBall_self zero_le_one)
    have hderiv_pow : HasDerivAt (fun z ↦ (discAutMap φ z) ^ (n + 1))
        (((n + 1 : ℕ) : ℂ) * (discAutMap φ 0) ^ n * deriv (discAutMap φ) 0) 0 :=
      hφ_ana.differentiableAt.hasDerivAt.pow (n + 1)
    rw [hderiv_pow.deriv] at hd1_bcf
    have hn1_ne : (((n + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hdφ_ne : deriv (discAutMap φ) 0 ≠ 0 :=
      deriv_discAutMap_ne_zero_of_mem_closedBall φ (mem_closedBall_self zero_le_one)
    have hpow0 : (discAutMap φ 0) ^ n = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hd1_bcf).resolve_right hdφ_ne)).resolve_left hn1_ne
    exact (discAutMap_eq_zero_iff_discAut_eq_rotation φ).mp (eq_zero_of_pow_eq_zero hpow0)
  · rw [hu]
    have hBijH := (bijOn_hInftyCompAut_higherDerivZero_zero_iff hn (discRotation u)).mpr ⟨u, rfl⟩
    have hBijH_symm := (bijOn_algEquiv_iff
      (hInftyHigherDerivZeroSubalgebra 0 n).toNonUnitalSubalgebra
      (hInftyHigherDerivZeroSubalgebra 0 n).toNonUnitalSubalgebra
      (hInftyCompAut (discRotation u))).mp hBijH
    refine (bijOn_algEquiv_iff
      (diskAlgebraHigherDerivZeroSubalgebra 0 n).toNonUnitalSubalgebra
      (diskAlgebraHigherDerivZeroSubalgebra 0 n).toNonUnitalSubalgebra
      (diskAlgebraCompAut (discRotation u))).mpr ⟨fun f hf ↦ ?_, fun f hf ↦ ?_⟩
    · change diskAlgebraToHInfty (diskAlgebraCompAut (discRotation u) f) ∈
        hInftyHigherDerivZeroSubalgebra 0 n
      rw [diskAlgebraToHInfty_diskAlgebraCompAut]
      exact hBijH.mapsTo (mem_diskAlgebraHigherDerivZeroSubalgebra_iff_toHInfty.mp hf)
    · change diskAlgebraToHInfty ((diskAlgebraCompAut (discRotation u)).symm f) ∈
        hInftyHigherDerivZeroSubalgebra 0 n
      rw [diskAlgebraCompAut_symm, diskAlgebraToHInfty_diskAlgebraCompAut]
      have hinv := hBijH_symm.2 (mem_diskAlgebraHigherDerivZeroSubalgebra_iff_toHInfty.mp hf)
      simpa only [hInftyCompAut_symm, SetLike.mem_coe, Subalgebra.mem_toNonUnitalSubalgebra]
        using hinv

/-- Every algebra automorphism of $\tilde{\mathcal{B}}_0^n$ ($n \ge 1$) is induced by a unique
circle rotation. -/
theorem existsUnique_circle_of_diskAlgebraHigherDerivZero_zero_nonUnitalAut {n : ℕ}
    (hn : 1 ≤ n)
    (T : diskAlgebraHigherDerivZeroSubalgebra 0 n ≃ₙₐ[ℂ]
      diskAlgebraHigherDerivZeroSubalgebra 0 n) :
    ∃! u : Circle, ∀ f : diskAlgebraHigherDerivZeroSubalgebra 0 n,
      (T f : DiskAlgebra) = diskAlgebraCompAut (discRotation u) f.1 := by
  let ev0 : DiskAlgebra →ₐ[ℂ] ℂ :=
    { toFun := fun f ↦ diskZeroExtend f.1 0
      map_one' := by rw [diskZeroExtend_of_mem _ (mem_closedBall_self zero_le_one)]; rfl
      map_mul' := fun f g ↦ by
        rw [diskZeroExtend_of_mem _ (mem_closedBall_self zero_le_one),
          diskZeroExtend_of_mem _ (mem_closedBall_self zero_le_one),
          diskZeroExtend_of_mem _ (mem_closedBall_self zero_le_one)]; rfl
      map_zero' := by rw [diskZeroExtend_of_mem _ (mem_closedBall_self zero_le_one)]; rfl
      map_add' := fun f g ↦ by
        rw [diskZeroExtend_of_mem _ (mem_closedBall_self zero_le_one),
          diskZeroExtend_of_mem _ (mem_closedBall_self zero_le_one),
          diskZeroExtend_of_mem _ (mem_closedBall_self zero_le_one)]; rfl
      commutes' := fun c ↦ by
        rw [diskZeroExtend_of_mem _ (mem_closedBall_self zero_le_one)]
        simp [Algebra.algebraMap_eq_smul_one] }
  have hpow_mem : ∀ k : ℕ, n < k → diskCoord ^ k ∈ diskAlgebraHigherDerivZeroSubalgebra 0 n :=
    fun k hk ↦ diskJetVanishing_succ_le_higherDerivZero 0 n (by
      rw [diskAlgebraJetVanishingSubalgebra_zero_eq_principal,
        mem_diskAlgebraPrincipalSubalgebra_iff]
      obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = (n + 1) + d := ⟨k - (n + 1), by omega⟩
      exact ⟨diskCoord ^ d, pow_add diskCoord (n + 1) d⟩)
  have hsub_mul_mem : ∀ (g : diskAlgebraHigherDerivZeroSubalgebra 0 n) (m : ℕ), 1 ≤ m →
      (g.1 - algebraMap ℂ _ (ev0 g.1)) * diskCoord ^ m ∈
        diskAlgebraHigherDerivZeroSubalgebra 0 n := by
    intro g m hm1
    have hg_jet : g.1 - algebraMap ℂ _ (ev0 g.1) ∈ diskAlgebraJetVanishingSubalgebra 0 (n + 1) :=
      mem_diskAlgebraHigherDerivZeroSubalgebra_iff_sub_mem_jet.mp g.2
    rw [diskAlgebraJetVanishingSubalgebra_zero_eq_principal, mem_diskAlgebraPrincipalSubalgebra_iff]
      at hg_jet
    rcases hg_jet with ⟨q, hq⟩
    refine diskJetVanishing_succ_le_higherDerivZero 0 n ?_
    rw [diskAlgebraJetVanishingSubalgebra_zero_eq_principal, mem_diskAlgebraPrincipalSubalgebra_iff]
    exact ⟨q * diskCoord ^ m, by rw [hq]; ring⟩
  obtain ⟨E, hE⟩ := exists_algEquiv_extending_higherDerivAut diskCoord diskCoord_ne_zero
    (diskAlgebraHigherDerivZeroSubalgebra 0 n) ev0 hpow_mem hsub_mul_mem
    (existsUnique_posTaylorSum_add_diskAlgebraHigherDerivZeroSubalgebra n)
    (fun u v hu hpv ↦ exists_diskAlgebra_root_of_pow_eq_pow_succ (Nat.succ_pos n) hu hpv) T
  obtain ⟨φ, hφ_eq, -⟩ := existsUnique_discAut_of_diskAlgebra_aut E
  have hT_eq : ∀ f : diskAlgebraHigherDerivZeroSubalgebra 0 n,
      (T f : DiskAlgebra) = diskAlgebraCompAut φ f.1 := fun f ↦ by
    rw [← hE f, hφ_eq]
  have hBij : BijOn (diskAlgebraCompAut φ) (diskAlgebraHigherDerivZeroSubalgebra 0 n)
      (diskAlgebraHigherDerivZeroSubalgebra 0 n) :=
    (exists_nonUnitalAlgEquiv_eq_iff
      (diskAlgebraHigherDerivZeroSubalgebra 0 n).toNonUnitalSubalgebra
      (diskAlgebraHigherDerivZeroSubalgebra 0 n).toNonUnitalSubalgebra
      (diskAlgebraCompAut φ)).mp ⟨T, hT_eq⟩
  obtain ⟨u, rfl⟩ := (bijOn_diskAlgebraCompAut_higherDerivZero_zero_iff hn φ).mp hBij
  refine ⟨u, hT_eq, fun v hv ↦ ?_⟩
  let b₁ : diskAlgebraHigherDerivZeroSubalgebra 0 n :=
    ⟨diskCoord ^ (n + 1), hpow_mem (n + 1) (Nat.lt_succ_self n)⟩
  let b₂ : diskAlgebraHigherDerivZeroSubalgebra 0 n :=
    ⟨diskCoord ^ (n + 2), hpow_mem (n + 2) (by omega)⟩
  have hpow_eval : ∀ (G : DiskAlgebra) (m : ℕ) (z : closedBall (0 : ℂ) 1),
      (G ^ m).1 z = G.1 z ^ m := by
    intro G m z; induction m with
    | zero => rfl
    | succ k ih => change (G ^ k * G).1 z = _; rw [pow_succ, ← ih]; rfl
  have hpow1_eq : (v : ℂ) ^ (n + 1) = (u : ℂ) ^ (n + 1) := by
    have heq := (hv b₁).symm.trans (hT_eq b₁)
    have h1 := congrArg (fun F : DiskAlgebra ↦ F.1 ⟨1 / 2, by norm_num⟩) heq
    rw [map_pow, map_pow, hpow_eval, hpow_eval, coe_diskAlgebraCompAut_apply,
      coe_diskAlgebraCompAut_apply, coe_diskCoord_apply, coe_diskCoord_apply] at h1
    dsimp only at h1
    rw [discAutMap_discRotation, discAutMap_discRotation, mul_pow, mul_pow] at h1
    exact mul_right_cancel₀ (pow_ne_zero (n + 1) (by norm_num : (1 / 2 : ℂ) ≠ 0)) h1
  have hpow2_eq : (v : ℂ) ^ (n + 2) = (u : ℂ) ^ (n + 2) := by
    have heq := (hv b₂).symm.trans (hT_eq b₂)
    have h2 := congrArg (fun F : DiskAlgebra ↦ F.1 ⟨1 / 2, by norm_num⟩) heq
    rw [map_pow, map_pow, hpow_eval, hpow_eval, coe_diskAlgebraCompAut_apply,
      coe_diskAlgebraCompAut_apply, coe_diskCoord_apply, coe_diskCoord_apply] at h2
    dsimp only at h2
    rw [discAutMap_discRotation, discAutMap_discRotation, mul_pow, mul_pow] at h2
    exact mul_right_cancel₀ (pow_ne_zero (n + 2) (by norm_num : (1 / 2 : ℂ) ≠ 0)) h2
  have hv_eq_u : (v : ℂ) = (u : ℂ) := by
    have hmul : (v : ℂ) ^ (n + 1) * (v : ℂ) = (v : ℂ) ^ (n + 1) * (u : ℂ) := by
      calc (v : ℂ) ^ (n + 1) * (v : ℂ) = (v : ℂ) ^ (n + 2) := (pow_succ (v : ℂ) (n + 1)).symm
        _ = (u : ℂ) ^ (n + 2) := hpow2_eq
        _ = (u : ℂ) ^ (n + 1) * (u : ℂ) := pow_succ (u : ℂ) (n + 1)
        _ = (v : ℂ) ^ (n + 1) * (u : ℂ) := by rw [hpow1_eq]
    exact mul_left_cancel₀ (pow_ne_zero (n + 1) (Circle.coe_ne_zero v)) hmul
  exact Circle.ext hv_eq_u


end OriginClassifications

end Papers.arxiv_2412_03245
