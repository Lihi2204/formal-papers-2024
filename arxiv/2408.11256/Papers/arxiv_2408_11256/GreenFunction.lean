module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Broderius, Alastair Fletcher, "An
   analogue of Green's Functions for Quasiregular Maps", arXiv:2408.11256v1,
   https://arxiv.org/abs/2408.11256v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11256.Bottcher

import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.UniformSpace.Compact

/-!
# Analogue of the Green's Function for Quasiregular Quadratic Maps

Formalization of Section 3 (`\label{sec:greens}`) and Theorem 1.1 (`\label{thm:green}`) of
Broderius and Fletcher, *An analogue of Green's functions for quasiregular maps*
(`arXiv:2408.11256`), under standard Lean axioms.

## Main declarations

- `ray`: radial ray $R_\phi = \{t e^{i\phi} : t \ge 0\}$ (`BF_greens.tex` line 331).
- `existsUnique_mem_frontier_escapingSet_zero_inter_ray`: Lemma 3.1 (`\label{lem:star}`), proving
  starlikeness of $BO(H_{K,\theta,0})$ about $0$.
- `rayBoundaryPt`: Definition 3.2 (`\label{def:bkt}`),
  $b_{K,\theta}(\phi) \in \partial I(H_{K,\theta,0}) \cap R_\phi$, plus continuity
  `continuous_rayBoundaryPt` and polar parameterization of $\partial I(H_{K,\theta,0})$.
- `radialScaleZero`: Definition 3.3 (`\label{def:tau0}`),
  $\tau_{K,\theta,0} : \mathbb{C} \to \mathbb{R}_{\ge 0}$, with scaling
  `radialScaleZero_smul_real` (`\label{lem:tau scale}`) and semiconjugacy
  `radialScaleZero_qrQuad_zero` (`\label{lem:tau squared}`).
- `radialScale`: Definition 3.6 (`\label{def:tauc}`),
  $\tau_{K,\theta,c} = \tau_{K,\theta,0} \circ \varphi_{K,\theta,c}$ on $W_{K,\theta,c}$,
  with semiconjugacy `radialScale_qrQuad` (`\label{lem:tau general squared}`).
- `qrGreen` & `qrGreenOnBottcher`: Definition 3.8 (`\label{def:gktc}`), global extension via
  `escapingSet_eq_backwardOrbit` (`\label{lem:Big Union}`), and Theorem 1.1 (`\label{thm:green}`,
  `exists_qrGreen` and individual properties `qrGreen_nonneg`, `continuous_qrGreen`,
  `qrGreen_eq_zero_iff`, `qrGreen_pos_iff`, `qrGreen_qrQuad`).
-/

public section

namespace Papers.arxiv_2408_11256

open Set Filter Topology Metric

/-! ### 1. Rays and Starlikeness of $BO(H_{K,\theta,0})$ (Lemma 3.1 & Definition 3.2) -/

/-- Radial ray $R_\phi = \{t e^{i\phi} : t \ge 0\}$ (`BF_greens.tex` line 331). -/
@[expose] noncomputable def ray (φ : ℝ) : Set ℂ :=
  {z : ℂ | ∃ t : ℝ, 0 ≤ t ∧ z = ((t : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))}

lemma ray_def (φ : ℝ) : ray φ =
    {z : ℂ | ∃ t : ℝ, 0 ≤ t ∧ z = ((t : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))} := rfl

@[simp] lemma mem_ray_iff {φ : ℝ} {z : ℂ} :
    z ∈ ray φ ↔ ∃ t : ℝ, 0 ≤ t ∧ z = ((t : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := Iff.rfl

lemma mem_ray_self {z : ℂ} (_hz : z ≠ 0) : z ∈ ray (Complex.arg z) := by
  refine ⟨‖z‖, norm_nonneg z, ?_⟩
  rw [mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]

private lemma norm_mul_exp_I (t φ : ℝ) (ht : 0 ≤ t) :
    ‖((t : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))‖ = t := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht,
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- **Lemma 3.1** (`\label{lem:star}`): For $K > 1$ and $\theta, \phi \in \mathbb{R}$,
$\partial I(H_{K,\theta,0}) \cap R_\phi$ contains a unique element. -/
theorem existsUnique_mem_frontier_escapingSet_zero_inter_ray {K : ℝ} (hK : 1 < K) (θ φ : ℝ) :
    ∃! z : ℂ, z ∈ frontier (escapingSet (qrQuad K θ 0)) ∩ ray φ := by
  let u : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ ((t : ℝ) : ℂ) * u ∈ boundedOrbitSet (qrQuad K θ 0)}
  have hS_nonempty : S.Nonempty := by
    refine ⟨0, le_rfl, ?_⟩
    rw [Complex.ofReal_zero, zero_mul]
    exact ball_subset_boundedOrbitSet_zero hK θ (Metric.mem_ball_self (by positivity))
  have hS_bdd : BddAbove S := by
    refine ⟨4, fun t ht ↦ ?_⟩
    by_contra hgt; push Not at hgt
    have hnorm : max (max ‖(0 : ℂ)‖ 2) 4 ≤ ‖((t : ℝ) : ℂ) * u‖ := by
      rw [norm_mul_exp_I t φ ht.1, norm_zero]
      exact max_le (max_le (by linarith) (by linarith)) hgt.le
    have hesc := exterior_subset_escapingSet_qrQuad hK θ 0 hnorm
    have ht_not : ((t : ℝ) : ℂ) * u ∉ boundedOrbitSet (qrQuad K θ 0) := by
      rw [boundedOrbitSet_qrQuad_eq_compl hK θ 0, mem_compl_iff, not_not]
      exact hesc
    exact ht_not ht.2
  let t₀ : ℝ := sSup S
  have ht₀_ge : (4 * K ^ 2)⁻¹ ≤ t₀ := by
    refine le_csSup hS_bdd ⟨by positivity, ?_⟩
    apply ball_subset_boundedOrbitSet_zero hK θ
    rw [Metric.mem_ball, dist_zero_right, norm_mul_exp_I _ φ (by positivity)]
    have hKsq : 0 < K ^ 2 := by positivity
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr (by linarith)
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le (by positivity) ht₀_ge
  let z₀ : ℂ := ((t₀ : ℝ) : ℂ) * u
  have hz₀_ray : z₀ ∈ ray φ := ⟨t₀, ht₀_pos.le, rfl⟩
  have hBO_closed : IsClosed (boundedOrbitSet (qrQuad K θ 0)) :=
    (isCompact_boundedOrbitSet_qrQuad hK θ 0).isClosed
  have hz₀_bo : z₀ ∈ boundedOrbitSet (qrQuad K θ 0) := by
    have hS_closed : IsClosed S :=
      isClosed_Ici.inter (hBO_closed.preimage ((Complex.continuous_ofReal).mul continuous_const))
    exact (hS_closed.csSup_mem hS_nonempty hS_bdd).2
  have hz₀_fr : z₀ ∈ frontier (escapingSet (qrQuad K θ 0)) := by
    rw [frontier, (isOpen_escapingSet_qrQuad hK θ 0).interior_eq, Set.mem_sdiff]
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun h_esc ↦ ?_⟩
    · refine ⟨(((t₀ + ε / 2 : ℝ) : ℂ) * u), ?_, ?_⟩
      · by_contra hnot
        rw [← mem_compl_iff, ← boundedOrbitSet_qrQuad_eq_compl hK θ 0] at hnot
        have hle : t₀ + ε / 2 ≤ t₀ := le_csSup hS_bdd ⟨by linarith, hnot⟩
        linarith
      · rw [dist_eq_norm]
        have hdiff : ((t₀ : ℝ) : ℂ) * u - ((t₀ + ε / 2 : ℝ) : ℂ) * u =
            ((-(ε / 2) : ℝ) : ℂ) * u := by push_cast; ring
        rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, hu_norm, mul_one,
          abs_of_neg (by linarith)]
        linarith
    · rw [boundedOrbitSet_qrQuad_eq_compl hK θ 0, mem_compl_iff] at hz₀_bo
      exact hz₀_bo h_esc
  refine ⟨z₀, ⟨hz₀_fr, hz₀_ray⟩, fun z ⟨hz_fr, hz_ray⟩ ↦ ?_⟩
  rcases hz_ray with ⟨t, ht0, rfl⟩
  have h_not_gt : ∀ (a b : ℝ), 0 ≤ a → a < b →
      ((a : ℝ) : ℂ) * u ∈ frontier (escapingSet (qrQuad K θ 0)) →
      ((b : ℝ) : ℂ) * u ∈ frontier (escapingSet (qrQuad K θ 0)) → False := by
    intro a b ha hab ha_fr hb_fr
    have hfr_not_ball : ∀ (r : ℝ) (n : ℕ),
        ((r : ℝ) : ℂ) * u ∈ frontier (escapingSet (qrQuad K θ 0)) →
        (2 * K ^ 2)⁻¹ ≤ ‖(qrQuad K θ 0)^[n] (((r : ℝ) : ℂ) * u)‖ := by
      intro r n hr_fr
      have hn_fr :
          (qrQuad K θ 0)^[n] (((r : ℝ) : ℂ) * u) ∈ frontier (escapingSet (qrQuad K θ 0)) := by
        induction n with
        | zero => exact hr_fr
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          exact (image_frontier_escapingSet_qrQuad hK θ 0) ▸ ⟨_, ih, rfl⟩
      by_contra hlt; push Not at hlt
      have hball : (qrQuad K θ 0)^[n] (((r : ℝ) : ℂ) * u) ∈
          Metric.ball (0 : ℂ) ((2 * K ^ 2)⁻¹) := by
        rw [Metric.mem_ball, dist_zero_right]; exact hlt
      have hint : (qrQuad K θ 0)^[n] (((r : ℝ) : ℂ) * u) ∈
          interior (boundedOrbitSet (qrQuad K θ 0)) :=
        interior_maximal (ball_subset_boundedOrbitSet_zero hK θ) Metric.isOpen_ball hball
      rw [boundedOrbitSet_qrQuad_eq_compl hK θ 0, interior_compl] at hint
      exact hint hn_fr.1
    have ha_pos : 0 < a := by
      by_contra ha0; push Not at ha0
      have ha_eq : a = 0 := le_antisymm ha0 ha
      have ha_lb := hfr_not_ball a 0 ha_fr
      rw [Function.iterate_zero_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        hu_norm, mul_one, ha_eq, abs_zero] at ha_lb
      have hpos_inv : (0 : ℝ) < (2 * K ^ 2)⁻¹ := by positivity
      linarith
    have hs_gt : 1 < b / a := (one_lt_div ha_pos).mpr hab
    have hscale : ((b : ℝ) : ℂ) * u = (b / a) • (((a : ℝ) : ℂ) * u) := by
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ ha_pos.ne']
    have hiter_norm : ∀ n : ℕ, (b / a) ^ (2 ^ n) * ‖(qrQuad K θ 0)^[n] (((a : ℝ) : ℂ) * u)‖ =
        ‖(qrQuad K θ 0)^[n] (((b : ℝ) : ℂ) * u)‖ := by
      intro n
      rw [hscale, qrQuad_zero_iterate_smul_real, norm_smul, Real.norm_eq_abs,
        abs_of_pos (pow_pos (by positivity) _)]
    have hesc_b : ((b : ℝ) : ℂ) * u ∈ escapingSet (qrQuad K θ 0) := by
      rw [mem_escapingSet_iff, ← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop]
      intro B
      have htend_two : Tendsto (fun n : ℕ ↦ (2 : ℕ) ^ n) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun m ↦
          ⟨m, fun n hn ↦ le_trans hn (le_of_lt Nat.lt_two_pow_self)⟩
      have htend : Tendsto (fun n : ℕ ↦ (b / a) ^ (2 ^ n)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hs_gt).comp htend_two
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (Filter.tendsto_atTop.mp htend (max B 0 * (2 * K ^ 2)))
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have h2 := hfr_not_ball a n ha_fr
      rw [← hiter_norm n]
      have h_step : max B 0 ≤
          (b / a) ^ (2 ^ n) * ‖(qrQuad K θ 0)^[n] (((a : ℝ) : ℂ) * u)‖ := by
        calc max B 0 = (max B 0 * (2 * K ^ 2)) * (2 * K ^ 2)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
          _ ≤ (b / a) ^ (2 ^ n) * ‖(qrQuad K θ 0)^[n] (((a : ℝ) : ℂ) * u)‖ :=
              mul_le_mul (hN n hn) h2 (by positivity) (by positivity)
      exact (le_max_left B 0).trans h_step
    have hb_not_esc := hb_fr
    rw [frontier, (isOpen_escapingSet_qrQuad hK θ 0).interior_eq, Set.mem_sdiff] at hb_not_esc
    exact hb_not_esc.2 hesc_b
  have ht_eq : t = t₀ := by
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · exact False.elim (h_not_gt t t₀ ht0 hlt hz_fr hz₀_fr)
    · rfl
    · exact False.elim (h_not_gt t₀ t ht₀_pos.le hgt hz₀_fr hz_fr)
  subst ht_eq; rfl

/-- **Definition 3.2** (`\label{def:bkt}`): For $K > 1$ and $\theta, \phi \in \mathbb{R}$,
$b_{K,\theta}(\phi) \in \mathbb{C}$ is the unique element of
$\partial I(H_{K,\theta,0}) \cap R_\phi$. -/
noncomputable def rayBoundaryPt (K θ φ : ℝ) : ℂ :=
  if hK : 1 < K then Classical.choose (existsUnique_mem_frontier_escapingSet_zero_inter_ray hK θ φ)
  else 0

theorem rayBoundaryPt_mem_frontier {K : ℝ} (hK : 1 < K) (θ φ : ℝ) :
    rayBoundaryPt K θ φ ∈ frontier (escapingSet (qrQuad K θ 0)) := by
  simp only [rayBoundaryPt, hK, ↓reduceDIte]
  exact (Classical.choose_spec
    (existsUnique_mem_frontier_escapingSet_zero_inter_ray hK θ φ)).1.1

theorem rayBoundaryPt_mem_ray {K : ℝ} (hK : 1 < K) (θ φ : ℝ) :
    rayBoundaryPt K θ φ ∈ ray φ := by
  simp only [rayBoundaryPt, hK, ↓reduceDIte]
  exact (Classical.choose_spec
    (existsUnique_mem_frontier_escapingSet_zero_inter_ray hK θ φ)).1.2

theorem eq_rayBoundaryPt_of_mem {K : ℝ} (hK : 1 < K) (θ φ : ℝ) {z : ℂ}
    (hz_fr : z ∈ frontier (escapingSet (qrQuad K θ 0))) (hz_ray : z ∈ ray φ) :
    z = rayBoundaryPt K θ φ := by
  simp only [rayBoundaryPt, hK, ↓reduceDIte]
  exact (Classical.choose_spec
    (existsUnique_mem_frontier_escapingSet_zero_inter_ray hK θ φ)).2 z ⟨hz_fr, hz_ray⟩

theorem inv_two_mul_sq_le_norm_rayBoundaryPt {K : ℝ} (hK : 1 < K) (θ φ : ℝ) :
    (2 * K ^ 2)⁻¹ ≤ ‖rayBoundaryPt K θ φ‖ := by
  by_contra hlt; push Not at hlt
  have hball : rayBoundaryPt K θ φ ∈ Metric.ball (0 : ℂ) ((2 * K ^ 2)⁻¹) := by
    rw [Metric.mem_ball, dist_zero_right]; exact hlt
  have hint : rayBoundaryPt K θ φ ∈ interior (boundedOrbitSet (qrQuad K θ 0)) :=
    interior_maximal (ball_subset_boundedOrbitSet_zero hK θ) Metric.isOpen_ball hball
  rw [boundedOrbitSet_qrQuad_eq_compl hK θ 0, interior_compl] at hint
  exact hint (rayBoundaryPt_mem_frontier hK θ φ).1

theorem rayBoundaryPt_ne_zero {K : ℝ} (hK : 1 < K) (θ φ : ℝ) :
    rayBoundaryPt K θ φ ≠ 0 := by
  intro h0
  have hle := inv_two_mul_sq_le_norm_rayBoundaryPt hK θ φ
  rw [h0, norm_zero] at hle
  have hpos : (0 : ℝ) < (2 * K ^ 2)⁻¹ := by positivity
  linarith

theorem rayBoundaryPt_eq_norm_mul_exp {K : ℝ} (hK : 1 < K) (θ φ : ℝ) :
    rayBoundaryPt K θ φ =
      ((‖rayBoundaryPt K θ φ‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
  obtain ⟨t, ht0, ht⟩ := rayBoundaryPt_mem_ray hK θ φ
  have hnorm : ‖rayBoundaryPt K θ φ‖ = t := by rw [ht, norm_mul_exp_I t φ ht0]
  rw [hnorm, ht]

theorem arg_rayBoundaryPt {K : ℝ} (hK : 1 < K) (θ : ℝ) {φ : ℝ}
    (hφ : φ ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.arg (rayBoundaryPt K θ φ) = φ := by
  have hpos : 0 < ‖rayBoundaryPt K θ φ‖ := norm_pos_iff.mpr (rayBoundaryPt_ne_zero hK θ φ)
  conv_lhs => rw [rayBoundaryPt_eq_norm_mul_exp hK θ φ, mul_comm Complex.I, Complex.exp_mul_I]
  exact Complex.arg_mul_cos_add_sin_mul_I hpos hφ

theorem rayBoundaryPt_arg_eq_self {K : ℝ} (hK : 1 < K) (θ : ℝ) {z : ℂ}
    (hz : z ∈ frontier (escapingSet (qrQuad K θ 0))) :
    rayBoundaryPt K θ (Complex.arg z) = z := by
  have hz0 : z ≠ 0 := by
    intro h0; subst h0
    have hint : (0 : ℂ) ∈ interior (boundedOrbitSet (qrQuad K θ 0)) :=
      interior_maximal (ball_subset_boundedOrbitSet_zero hK θ) Metric.isOpen_ball
        (Metric.mem_ball_self (by positivity))
    rw [boundedOrbitSet_qrQuad_eq_compl hK θ 0, interior_compl] at hint
    exact hint hz.1
  exact (eq_rayBoundaryPt_of_mem hK θ (Complex.arg z) hz (mem_ray_self hz0)).symm

theorem rayBoundaryPt_add_two_pi {K : ℝ} (hK : 1 < K) (θ φ : ℝ) :
    rayBoundaryPt K θ (φ + 2 * Real.pi) = rayBoundaryPt K θ φ := by
  refine eq_rayBoundaryPt_of_mem hK θ φ (rayBoundaryPt_mem_frontier hK θ (φ + 2 * Real.pi)) ?_
  obtain ⟨t, ht0, ht⟩ := rayBoundaryPt_mem_ray hK θ (φ + 2 * Real.pi)
  refine ⟨t, ht0, ?_⟩
  rw [ht]
  congr 1
  have harg : Complex.I * ((φ + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (φ : ℂ) + (2 * Real.pi : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Continuity of $\phi \mapsto b_{K,\theta}(\phi)$ (`BF_greens.tex` lines 356, 557). -/
theorem continuous_rayBoundaryPt {K : ℝ} (hK : 1 < K) (θ : ℝ) :
    Continuous (rayBoundaryPt K θ) := by
  rw [continuous_iff_continuousAt]
  intro φ
  change Tendsto (rayBoundaryPt K θ) (𝓝 φ) (𝓝 (rayBoundaryPt K θ φ))
  rw [tendsto_iff_seq_tendsto]
  intro u hu
  let Kset : Set ℂ := frontier (escapingSet (qrQuad K θ 0))
  have hK_comp : IsCompact Kset :=
    (isCompact_boundedOrbitSet_qrQuad hK θ 0).of_isClosed_subset isClosed_frontier fun z hz ↦ by
      rw [boundedOrbitSet_qrQuad_eq_compl hK θ 0, mem_compl_iff]
      intro hesc
      exact hz.2 ((isOpen_escapingSet_qrQuad hK θ 0).interior_eq.symm ▸ hesc)
  by_contra hnot
  rw [tendsto_def] at hnot
  push Not at hnot
  obtain ⟨V, hV_nhds, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ n in atTop, rayBoundaryPt K θ (u n) ∉ V := by
    rw [Filter.frequently_atTop]
    intro N
    by_contra hall
    push Not at hall
    exact hfreq (Filter.eventually_atTop.mpr ⟨N, hall⟩)
  obtain ⟨ψ, hψ_mono, hψ_nmem⟩ := Filter.extraction_of_frequently_atTop hfreq'
  obtain ⟨z, hz_mem, χ, hχ_mono, hχ_tend⟩ :=
    hK_comp.tendsto_subseq (fun k ↦ rayBoundaryPt_mem_frontier hK θ (u (ψ k)))
  have hsub_mono : StrictMono (ψ ∘ χ) := hψ_mono.comp hχ_mono
  have hray_tend : Tendsto (fun m ↦ ((‖rayBoundaryPt K θ (u (ψ (χ m)))‖ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((u (ψ (χ m)) : ℝ) : ℂ))) atTop
      (𝓝 (((‖z‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) := by
    refine ((Complex.continuous_ofReal.comp continuous_norm).tendsto z |>.comp hχ_tend).mul ?_
    exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).tendsto φ
      |>.comp (hu.comp hsub_mono.tendsto_atTop)
  have hseq_eq : (fun m ↦ ((‖rayBoundaryPt K θ (u (ψ (χ m)))‖ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((u (ψ (χ m)) : ℝ) : ℂ))) =
      fun m ↦ rayBoundaryPt K θ (u (ψ (χ m))) :=
    funext fun m ↦ (rayBoundaryPt_eq_norm_mul_exp hK θ (u (ψ (χ m)))).symm
  rw [hseq_eq] at hray_tend
  have hz_eq : z = ((‖z‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) :=
    tendsto_nhds_unique hχ_tend hray_tend
  have hz_pt : z = rayBoundaryPt K θ φ :=
    eq_rayBoundaryPt_of_mem hK θ φ hz_mem ⟨‖z‖, norm_nonneg z, hz_eq⟩
  rw [hz_pt] at hχ_tend
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (hχ_tend.eventually hV_nhds)
  exact hψ_nmem (χ m) (hm m le_rfl)

/-! ### 2. Radial Scaling Gauge $\tau_{K,\theta,0}$ and $\tau_{K,\theta,c}$ (Definitions 3.3, 3.6 &
Lemmas 3.4, 3.5, 3.7) -/

/-- **Definition 3.3** (`\label{def:tau0}`): Radial scaling function
$\tau_{K,\theta,0} : \mathbb{C} \to \mathbb{R}_{\ge 0}$ defined for $z \ne 0$ by
$\tau_{K,\theta,0}(z) = \|z\| / \|b_{K,\theta}(\arg z)\|$ (equivalently $z / b_{K,\theta}(\arg z)$
along $R_{\arg z}$) and $\tau_{K,\theta,0}(0) = 0$. -/
noncomputable def radialScaleZero (K θ : ℝ) (z : ℂ) : ℝ :=
  if z = 0 then 0 else ‖z‖ / ‖rayBoundaryPt K θ (Complex.arg z)‖

@[simp] theorem radialScaleZero_zero (K θ : ℝ) : radialScaleZero K θ 0 = 0 := by
  simp [radialScaleZero]

theorem radialScaleZero_of_ne_zero {K θ : ℝ} {z : ℂ} (hz : z ≠ 0) :
    radialScaleZero K θ z = ‖z‖ / ‖rayBoundaryPt K θ (Complex.arg z)‖ := by
  simp [radialScaleZero, hz]

theorem radialScaleZero_nonneg (K θ : ℝ) (z : ℂ) : 0 ≤ radialScaleZero K θ z := by
  unfold radialScaleZero
  split_ifs
  · exact le_rfl
  · exact div_nonneg (norm_nonneg _) (norm_nonneg _)

theorem radialScaleZero_pos_iff {K : ℝ} (hK : 1 < K) (θ : ℝ) (z : ℂ) :
    0 < radialScaleZero K θ z ↔ z ≠ 0 := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [radialScaleZero_of_ne_zero hz]
    exact ⟨fun _ ↦ hz, fun _ ↦ div_pos (norm_pos_iff.mpr hz)
      (norm_pos_iff.mpr (rayBoundaryPt_ne_zero hK θ _))⟩

theorem radialScaleZero_eq_zero_iff {K : ℝ} (hK : 1 < K) (θ : ℝ) (z : ℂ) :
    radialScaleZero K θ z = 0 ↔ z = 0 := by
  have hiff := (radialScaleZero_pos_iff hK θ z).not
  push Not at hiff
  exact ⟨fun h ↦ hiff.mp (by linarith), fun h ↦ h ▸ radialScaleZero_zero K θ⟩

theorem radialScaleZero_eq_one_iff {K : ℝ} (hK : 1 < K) (θ : ℝ) (z : ℂ) :
    radialScaleZero K θ z = 1 ↔ z ∈ frontier (escapingSet (qrQuad K θ 0)) := by
  by_cases hz : z = 0
  · subst hz; simp only [radialScaleZero_zero, zero_ne_one, false_iff]
    intro h0
    have hint : (0 : ℂ) ∈ interior (boundedOrbitSet (qrQuad K θ 0)) :=
      interior_maximal (ball_subset_boundedOrbitSet_zero hK θ) Metric.isOpen_ball
        (Metric.mem_ball_self (by positivity))
    rw [boundedOrbitSet_qrQuad_eq_compl hK θ 0, interior_compl] at hint
    exact hint h0.1
  · rw [radialScaleZero_of_ne_zero hz,
      div_eq_one_iff_eq (norm_ne_zero_iff.mpr (rayBoundaryPt_ne_zero hK θ _))]
    refine ⟨fun hnorm ↦ ?_, fun hfr ↦ ?_⟩
    · have hz_eq : z = rayBoundaryPt K θ (Complex.arg z) := by
        rw [rayBoundaryPt_eq_norm_mul_exp hK θ _, ← hnorm, mul_comm Complex.I,
          Complex.norm_mul_exp_arg_mul_I]
      rw [hz_eq]; exact rayBoundaryPt_mem_frontier hK θ _
    · rw [rayBoundaryPt_arg_eq_self hK θ hfr]

/-- **Lemma 3.4** (`\label{lem:tau scale}`): Positive homogeneity
$\tau_{K,\theta,0}(r z) = r \tau_{K,\theta,0}(z)$ for $r \ge 0$. -/
theorem radialScaleZero_smul_real (K θ : ℝ) {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    radialScaleZero K θ (r • z) = r * radialScaleZero K θ z := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · by_cases hz : z = 0
    · subst hz; simp
    · have hrz : r • z ≠ 0 := smul_ne_zero hr_pos.ne' hz
      rw [radialScaleZero_of_ne_zero hrz, radialScaleZero_of_ne_zero hz, Complex.real_smul,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
        mul_comm ((r : ℝ) : ℂ), Complex.arg_mul_real hr_pos, mul_div_assoc]

private lemma slitPlane_of_arg_ne_pi {w : ℂ} (hw0 : w ≠ 0) (hpi : w.arg ≠ Real.pi) :
    w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  push Not at hnot
  obtain ⟨hre, him⟩ := hnot
  have hw_eq : w = (w.re : ℂ) := Complex.ext rfl him
  have hre_neg : w.re < 0 :=
    lt_of_le_of_ne hre fun h0 ↦ hw0 (by rw [hw_eq, h0, Complex.ofReal_zero])
  apply hpi
  rw [hw_eq, Complex.arg_ofReal_of_neg hre_neg]

/-- Continuity of $\tau_{K,\theta,0}$ on $\mathbb{C}$ (`BF_greens.tex` line 540). -/
theorem continuous_radialScaleZero {K : ℝ} (hK : 1 < K) (θ : ℝ) :
    Continuous (radialScaleZero K θ) := by
  rw [continuous_iff_continuousAt]; intro z
  by_cases hz : z = 0
  · subst hz
    rw [ContinuousAt, radialScaleZero_zero, Metric.tendsto_nhds_nhds]
    intro ε hε
    refine ⟨ε * (2 * K ^ 2)⁻¹, by positivity, fun w hw ↦ ?_⟩
    rw [dist_zero_right] at hw ⊢
    rw [Real.norm_of_nonneg (radialScaleZero_nonneg K θ w)]
    by_cases hw0 : w = 0
    · subst hw0; simpa using hε
    · rw [radialScaleZero_of_ne_zero hw0]
      have hb_ge : (2 * K ^ 2)⁻¹ ≤ ‖rayBoundaryPt K θ (Complex.arg w)‖ :=
        inv_two_mul_sq_le_norm_rayBoundaryPt hK θ _
      have hb_pos : 0 < ‖rayBoundaryPt K θ (Complex.arg w)‖ :=
        norm_pos_iff.mpr (rayBoundaryPt_ne_zero hK θ _)
      calc ‖w‖ / ‖rayBoundaryPt K θ (Complex.arg w)‖
          ≤ ‖w‖ / (2 * K ^ 2)⁻¹ := div_le_div_of_nonneg_left (norm_nonneg w) (by positivity) hb_ge
        _ < (ε * (2 * K ^ 2)⁻¹) / (2 * K ^ 2)⁻¹ :=
          div_lt_div_of_pos_right hw (by positivity)
        _ = ε := mul_div_cancel_right₀ _ (by positivity)
  · have hpi : z.arg = Real.pi ∨ z.arg ≠ Real.pi := em _
    have hcont_at : ContinuousAt (fun w : ℂ ↦ ‖w‖ / ‖rayBoundaryPt K θ (Complex.arg w)‖) z := by
      rcases hpi with harg | harg
      · have hneg_arg : (-z).arg ≠ Real.pi := by
          intro hneg
          have h1 := Complex.norm_mul_exp_arg_mul_I z
          have h2 := Complex.norm_mul_exp_arg_mul_I (-z)
          rw [harg, Complex.exp_pi_mul_I, mul_neg_one] at h1
          rw [hneg, Complex.exp_pi_mul_I, mul_neg_one, norm_neg] at h2
          have hz0 : (‖z‖ : ℂ) = 0 := by linear_combination -(h1 + h2) / 2
          exact hz (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp hz0))
        have hev : (fun w : ℂ ↦ ‖w‖ / ‖rayBoundaryPt K θ (Complex.arg w)‖) =ᶠ[𝓝 z]
            (fun w : ℂ ↦ ‖w‖ / ‖rayBoundaryPt K θ (Complex.arg (-w) + Real.pi)‖) := by
          filter_upwards [(isOpen_ne.preimage continuous_neg).mem_nhds (neg_ne_zero.mpr hz)] with
              w hw0
          have hw_ne : w ≠ 0 := neg_ne_zero.mp hw0
          have hexp_eq : Complex.exp (Complex.I * ((Complex.arg w : ℝ) : ℂ)) =
              Complex.exp (Complex.I * (((Complex.arg (-w) + Real.pi : ℝ)) : ℂ)) := by
            have h1 := Complex.norm_mul_exp_arg_mul_I w
            have h2 := Complex.norm_mul_exp_arg_mul_I (-w)
            rw [norm_neg] at h2
            have harg2 : Complex.I * (((Complex.arg (-w) + Real.pi : ℝ)) : ℂ) =
                (Complex.arg (-w) : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I := by
              push_cast; ring
            rw [harg2, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, mul_comm Complex.I]
            have h1' : ((‖w‖ : ℝ) : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) = w := h1
            have h2' :
                ((‖w‖ : ℝ) : ℂ) * (-Complex.exp ((Complex.arg (-w) : ℂ) * Complex.I)) = w := by
              rw [mul_neg, h2, neg_neg]
            exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw_ne))
              (h1'.trans h2'.symm)
          have hb_eq : rayBoundaryPt K θ (Complex.arg w) =
              rayBoundaryPt K θ (Complex.arg (-w) + Real.pi) := by
            refine eq_rayBoundaryPt_of_mem hK θ _ (rayBoundaryPt_mem_frontier hK θ _) ?_
            obtain ⟨t, ht0, ht⟩ := rayBoundaryPt_mem_ray hK θ (Complex.arg w)
            exact ⟨t, ht0, ht.trans (congrArg _ hexp_eq)⟩
          rw [hb_eq]
        refine ContinuousAt.congr ?_ hev.symm
        have hneg_slit : -z ∈ Complex.slitPlane :=
          slitPlane_of_arg_ne_pi (neg_ne_zero.mpr hz) hneg_arg
        exact continuous_norm.continuousAt.div
          (continuous_norm.continuousAt.comp ((continuous_rayBoundaryPt hK θ).continuousAt.comp
            ((Complex.continuousAt_arg hneg_slit).comp continuous_neg.continuousAt |>.add
              continuousAt_const)))
          (norm_ne_zero_iff.mpr (rayBoundaryPt_ne_zero hK θ _))
      · have hz_slit : z ∈ Complex.slitPlane := slitPlane_of_arg_ne_pi hz harg
        exact continuous_norm.continuousAt.div
          (continuous_norm.continuousAt.comp ((continuous_rayBoundaryPt hK θ).continuousAt.comp
            (Complex.continuousAt_arg hz_slit)))
          (norm_ne_zero_iff.mpr (rayBoundaryPt_ne_zero hK θ _))
    exact hcont_at.congr (Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun w hw ↦
      (radialScaleZero_of_ne_zero hw).symm)

/-- **Lemma 3.5** (`\label{lem:tau squared}`): For any $K > 1$, $\theta \in \mathbb{R}$, and
$z \in \mathbb{C}$, $\tau_{K,\theta,0}(H_{K,\theta,0}(z)) = (\tau_{K,\theta,0}(z))^2$. -/
theorem radialScaleZero_qrQuad_zero {K : ℝ} (hK : 1 < K) (θ : ℝ) (z : ℂ) :
    radialScaleZero K θ (qrQuad K θ 0 z) = (radialScaleZero K θ z) ^ 2 := by
  by_cases hz : z = 0
  · subst hz; simp [qrQuad_apply, quadPoly_apply, stretchMap_apply]
  · set b := rayBoundaryPt K θ (Complex.arg z)
    have hb_ne : b ≠ 0 := rayBoundaryPt_ne_zero hK θ _
    have hb_norm_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb_ne
    have hz_eq : z = (‖z‖ / ‖b‖) • b := by
      have harg_b : Complex.exp (Complex.I * ((Complex.arg z : ℝ) : ℂ)) =
          b / ((‖b‖ : ℝ) : ℂ) := by
        have hb_polar :
            b = ((‖b‖ : ℝ) : ℂ) * Complex.exp (Complex.I * ((Complex.arg z : ℝ) : ℂ)) :=
          rayBoundaryPt_eq_norm_mul_exp hK θ (Complex.arg z)
        conv_rhs => lhs; rw [hb_polar]
        rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hb_norm_pos.ne')]
      rw [Complex.real_smul, Complex.ofReal_div, div_mul_eq_mul_div, mul_comm _ b,
        ← div_mul_eq_mul_div, ← harg_b, mul_comm Complex.I, mul_comm _ ((‖z‖ : ℝ) : ℂ),
        Complex.norm_mul_exp_arg_mul_I]
    have hHb_fr : qrQuad K θ 0 b ∈ frontier (escapingSet (qrQuad K θ 0)) :=
      (image_frontier_escapingSet_qrQuad hK θ 0) ▸ ⟨b, rayBoundaryPt_mem_frontier hK θ _, rfl⟩
    have hHb_one : radialScaleZero K θ (qrQuad K θ 0 b) = 1 :=
      (radialScaleZero_eq_one_iff hK θ _).mpr hHb_fr
    have hb_one : radialScaleZero K θ b = 1 :=
      (radialScaleZero_eq_one_iff hK θ b).mpr (rayBoundaryPt_mem_frontier hK θ _)
    calc radialScaleZero K θ (qrQuad K θ 0 z)
        = radialScaleZero K θ (qrQuad K θ 0 ((‖z‖ / ‖b‖) • b)) := by rw [← hz_eq]
      _ = radialScaleZero K θ (((‖z‖ / ‖b‖) ^ 2) • qrQuad K θ 0 b) := by
          rw [qrQuad_zero_smul_real]
      _ = (‖z‖ / ‖b‖) ^ 2 * radialScaleZero K θ (qrQuad K θ 0 b) :=
          radialScaleZero_smul_real K θ (sq_nonneg _) _
      _ = (‖z‖ / ‖b‖ * radialScaleZero K θ b) ^ 2 := by rw [hHb_one, hb_one]; ring
      _ = (radialScaleZero K θ ((‖z‖ / ‖b‖) • b)) ^ 2 := by
          rw [radialScaleZero_smul_real K θ (div_nonneg (norm_nonneg z) hb_norm_pos.le)]
      _ = (radialScaleZero K θ z) ^ 2 := by rw [← hz_eq]

theorem radialScaleZero_gt_one_iff {K : ℝ} (hK : 1 < K) (θ : ℝ) (z : ℂ) :
    1 < radialScaleZero K θ z ↔ z ∈ escapingSet (qrQuad K θ 0) := by
  by_cases hz : z = 0
  · subst hz; simp only [radialScaleZero_zero]
    refine ⟨fun h ↦ False.elim (by linarith), fun hesc ↦ ?_⟩
    have h0_bo := ball_subset_boundedOrbitSet_zero hK θ (Metric.mem_ball_self (by positivity))
    rw [boundedOrbitSet_qrQuad_eq_compl hK θ 0, mem_compl_iff] at h0_bo
    exact False.elim (h0_bo hesc)
  · rw [radialScaleZero_of_ne_zero hz]
    have hb_pos : 0 < ‖rayBoundaryPt K θ (Complex.arg z)‖ :=
      norm_pos_iff.mpr (rayBoundaryPt_ne_zero hK θ _)
    rw [one_lt_div hb_pos]
    set t := ‖rayBoundaryPt K θ (Complex.arg z)‖
    have hz_polar : z = ((‖z‖ : ℝ) : ℂ) * Complex.exp (Complex.I * ((Complex.arg z : ℝ) : ℂ)) := by
      rw [mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]
    have hb_polar : rayBoundaryPt K θ (Complex.arg z) =
        ((t : ℝ) : ℂ) * Complex.exp (Complex.I * ((Complex.arg z : ℝ) : ℂ)) :=
      rayBoundaryPt_eq_norm_mul_exp hK θ _
    constructor
    · intro hlt
      have hs_gt : 1 < ‖z‖ / t := (one_lt_div hb_pos).mpr hlt
      have hscale : z = (‖z‖ / t) • rayBoundaryPt K θ (Complex.arg z) := by
        conv_lhs => rw [hz_polar]
        conv_rhs => rw [hb_polar]
        rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hb_pos.ne']
      have hfr_not_ball : ∀ n : ℕ,
          (2 * K ^ 2)⁻¹ ≤ ‖(qrQuad K θ 0)^[n] (rayBoundaryPt K θ (Complex.arg z))‖ := by
        intro n
        have hn_fr : (qrQuad K θ 0)^[n] (rayBoundaryPt K θ (Complex.arg z)) ∈
            frontier (escapingSet (qrQuad K θ 0)) := by
          induction n with
          | zero => exact rayBoundaryPt_mem_frontier hK θ _
          | succ n ih =>
            rw [Function.iterate_succ_apply']
            exact (image_frontier_escapingSet_qrQuad hK θ 0) ▸ ⟨_, ih, rfl⟩
        by_contra hball_lt; push Not at hball_lt
        have hint : (qrQuad K θ 0)^[n] (rayBoundaryPt K θ (Complex.arg z)) ∈
            interior (boundedOrbitSet (qrQuad K θ 0)) :=
          interior_maximal (ball_subset_boundedOrbitSet_zero hK θ) Metric.isOpen_ball
            (by rw [Metric.mem_ball, dist_zero_right]; exact hball_lt)
        rw [boundedOrbitSet_qrQuad_eq_compl hK θ 0, interior_compl] at hint
        exact hint hn_fr.1
      rw [mem_escapingSet_iff, ← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop]
      intro B
      have htend_two : Tendsto (fun n : ℕ ↦ (2 : ℕ) ^ n) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦
          ⟨b, fun n hn ↦ le_trans hn (le_of_lt Nat.lt_two_pow_self)⟩
      have htend : Tendsto (fun n : ℕ ↦ (‖z‖ / t) ^ (2 ^ n)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hs_gt).comp htend_two
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (Filter.tendsto_atTop.mp htend (max B 0 * (2 * K ^ 2)))
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have h2 := hfr_not_ball n
      rw [hscale, qrQuad_zero_iterate_smul_real, norm_smul, Real.norm_eq_abs,
        abs_of_pos (pow_pos (by positivity) _)]
      have hba_pos : 0 < (‖z‖ / t) ^ (2 ^ n) := pow_pos (by positivity) _
      have h_step : max B 0 ≤
          (‖z‖ / t) ^ (2 ^ n) * ‖(qrQuad K θ 0)^[n] (rayBoundaryPt K θ (Complex.arg z))‖ := by
        calc max B 0 = (max B 0 * (2 * K ^ 2)) * (2 * K ^ 2)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
          _ ≤ (‖z‖ / t) ^ (2 ^ n) * ‖(qrQuad K θ 0)^[n] (rayBoundaryPt K θ (Complex.arg z))‖ :=
              mul_le_mul (hN n hn) h2 (by positivity) (by positivity)
      have h3 : (‖z‖ / t) ^ (2 ^ n) * max B 0 ≤
          (‖z‖ / t) ^ (2 ^ n) *
            ((‖z‖ / t) ^ (2 ^ n) * ‖(qrQuad K θ 0)^[n] (rayBoundaryPt K θ (Complex.arg z))‖) :=
        mul_le_mul_of_nonneg_left h_step hba_pos.le
      exact (le_max_left B 0).trans (le_of_mul_le_mul_left h3 hba_pos)
    · intro hesc
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · have hz_eq : z = rayBoundaryPt K θ (Complex.arg z) := by
          conv_lhs => rw [hz_polar]
          conv_rhs => rw [hb_polar]
          rw [heq]
        have hfr := rayBoundaryPt_mem_frontier hK θ (Complex.arg z)
        rw [← hz_eq, frontier, (isOpen_escapingSet_qrQuad hK θ 0).interior_eq, Set.mem_sdiff] at hfr
        exact hfr.2 hesc
      · let seg : Set ℂ :=
          (fun s : ℝ ↦ ((s : ℝ) : ℂ) * Complex.exp (Complex.I * ((Complex.arg z : ℝ) : ℂ))) ''
            Set.Ico 0 t
        have hseg_conn : IsConnected seg :=
          ⟨⟨0, 0, ⟨le_rfl, hb_pos⟩, by simp⟩, isPreconnected_Ico.image _ (by fun_prop)⟩
        have hseg_disj : Disjoint seg (frontier (escapingSet (qrQuad K θ 0))) := by
          refine disjoint_left.mpr ?_
          rintro _ ⟨s, hs, rfl⟩ hfr
          have hs_eq := eq_rayBoundaryPt_of_mem hK θ (Complex.arg z) hfr ⟨s, hs.1, rfl⟩
          have hnorm_eq : s = t := by
            have := congrArg norm hs_eq
            rwa [norm_mul_exp_I s _ hs.1] at this
          linarith [hs.2]
        have h0_mem : (0 : ℂ) ∈ seg := ⟨0, ⟨le_rfl, hb_pos⟩, by simp⟩
        have hz_mem : z ∈ seg := ⟨‖z‖, ⟨norm_nonneg z, hlt⟩, hz_polar.symm⟩
        let U₁ : Set ℂ := interior (boundedOrbitSet (qrQuad K θ 0))
        let U₂ : Set ℂ := escapingSet (qrQuad K θ 0)
        have h0_U₁ : (0 : ℂ) ∈ U₁ :=
          interior_maximal (ball_subset_boundedOrbitSet_zero hK θ) Metric.isOpen_ball
            (Metric.mem_ball_self (by positivity))
        have hcover : seg ⊆ U₁ ∪ U₂ := by
          intro w hw
          by_cases hw_esc : w ∈ U₂
          · exact Or.inr hw_esc
          · left
            have hw_bo : w ∈ boundedOrbitSet (qrQuad K θ 0) := by
              rwa [boundedOrbitSet_qrQuad_eq_compl hK θ 0, mem_compl_iff]
            have hw_nfr : w ∉ frontier (escapingSet (qrQuad K θ 0)) :=
              disjoint_left.mp hseg_disj hw
            have hfr_eq : frontier (escapingSet (qrQuad K θ 0)) =
                frontier (boundedOrbitSet (qrQuad K θ 0)) := by
              rw [boundedOrbitSet_qrQuad_eq_compl hK θ 0, frontier_compl]
            rw [hfr_eq, frontier, (isCompact_boundedOrbitSet_qrQuad hK θ 0).isClosed.closure_eq,
              Set.mem_sdiff, not_and] at hw_nfr
            exact by_contra fun hnot ↦ hw_nfr hw_bo hnot
        obtain ⟨w, hw_seg, hw_u1, hw_u2⟩ :=
          hseg_conn.isPreconnected U₁ U₂ isOpen_interior (isOpen_escapingSet_qrQuad hK θ 0)
            hcover ⟨0, h0_mem, h0_U₁⟩ ⟨z, hz_mem, hesc⟩
        have hw_bo : w ∈ boundedOrbitSet (qrQuad K θ 0) := interior_subset hw_u1
        rw [boundedOrbitSet_qrQuad_eq_compl hK θ 0, mem_compl_iff] at hw_bo
        exact hw_bo hw_u2

/-- **Definition 3.6** (`\label{def:tauc}`): For $z \in W_{K,\theta,c}$,
$\tau_{K,\theta,c}(z) = \tau_{K,\theta,0}(\varphi_{K,\theta,c}(z))$. -/
noncomputable def radialScale (K θ : ℝ) (c z : ℂ) : ℝ :=
  radialScaleZero K θ (bottcherCoord K θ c z)

theorem radialScale_def (K θ : ℝ) (c z : ℂ) :
    radialScale K θ c z = radialScaleZero K θ (bottcherCoord K θ c z) := by
  unfold radialScale; rfl

/-- **Lemma 3.7** (`\label{lem:tau general squared}`): For $z \in W_{K,\theta,c}$,
$\tau_{K,\theta,c}(H_{K,\theta,c}(z)) = (\tau_{K,\theta,c}(z))^2$. -/
theorem radialScale_qrQuad {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) {z : ℂ}
    (hz : z ∈ bottcherDomain K c) :
    radialScale K θ c (qrQuad K θ c z) = (radialScale K θ c z) ^ 2 := by
  rw [radialScale, bottcherCoord_semiconj hK θ c hz, radialScaleZero_qrQuad_zero hK θ, radialScale]

theorem one_lt_radialScale_of_mem_bottcherDomain {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) {z : ℂ}
    (hz : z ∈ bottcherDomain K c) : 1 < radialScale K θ c z := by
  rw [radialScale, radialScaleZero_gt_one_iff hK θ]
  exact bottcherImage_subset_escapingSet_zero hK θ c ⟨z, hz, rfl⟩

/-! ### 3. Analogue of Green's Function $G_{K,\theta,c}$ and Theorem 1.1 (`\label{thm:green}`) -/

/-- Backward orbit $O_f^-(X) = \bigcup_{n=0}^\infty f^{-n}(X)$ (`BF_greens.tex` line 459). -/
@[expose] def backwardOrbit (f : ℂ → ℂ) (X : Set ℂ) : Set ℂ :=
  ⋃ n : ℕ, (f^[n]) ⁻¹' X

lemma backwardOrbit_def (f : ℂ → ℂ) (X : Set ℂ) :
    backwardOrbit f X = ⋃ n : ℕ, (f^[n]) ⁻¹' X := rfl

@[simp] lemma mem_backwardOrbit_iff {f : ℂ → ℂ} {X : Set ℂ} {z : ℂ} :
    z ∈ backwardOrbit f X ↔ ∃ n : ℕ, f^[n] z ∈ X := mem_iUnion

/-- **Lemma 3.9** (`\label{lem:Big Union}`): For any neighborhood of infinity
$U \subseteq I(H_{K,\theta,c})$, $I(H_{K,\theta,c}) = O_{H_{K,\theta,c}}^-(U)$. -/
theorem escapingSet_eq_backwardOrbit {K : ℝ} (_hK : 1 < K) (θ : ℝ) (c : ℂ) {U : Set ℂ}
    (hU_cob : U ∈ Bornology.cobounded ℂ) (hU_sub : U ⊆ escapingSet (qrQuad K θ c)) :
    escapingSet (qrQuad K θ c) = backwardOrbit (qrQuad K θ c) U := by
  ext z
  rw [mem_backwardOrbit_iff, mem_escapingSet_iff]
  constructor
  · intro hesc
    rw [Filter.tendsto_def] at hesc
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hesc U hU_cob)
    exact ⟨N, hN N le_rfl⟩
  · rintro ⟨n, hn⟩
    have hw := hU_sub hn
    rw [mem_escapingSet_iff] at hw
    rw [← tendsto_add_atTop_iff_nat n]
    simpa only [Function.iterate_add_apply] using hw

/-- **Definition 3.8** (`\label{def:gktc}`): Local Green's function
$G_{K,\theta,c}(z) = \log(\tau_{K,\theta,c}(z))$ on $W_{K,\theta,c}$. -/
noncomputable def qrGreenOnBottcher (K θ : ℝ) (c z : ℂ) : ℝ :=
  Real.log (radialScale K θ c z)

theorem qrGreenOnBottcher_def (K θ : ℝ) (c z : ℂ) :
    qrGreenOnBottcher K θ c z = Real.log (radialScale K θ c z) := by
  unfold qrGreenOnBottcher; rfl

theorem qrGreenOnBottcher_pos {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) {z : ℂ}
    (hz : z ∈ bottcherDomain K c) : 0 < qrGreenOnBottcher K θ c z :=
  Real.log_pos (one_lt_radialScale_of_mem_bottcherDomain hK θ c hz)

theorem qrGreenOnBottcher_qrQuad {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) {z : ℂ}
    (hz : z ∈ bottcherDomain K c) :
    qrGreenOnBottcher K θ c (qrQuad K θ c z) = 2 * qrGreenOnBottcher K θ c z := by
  rw [qrGreenOnBottcher, radialScale_qrQuad hK θ c hz, Real.log_pow, qrGreenOnBottcher]
  norm_num

theorem continuousOn_qrGreenOnBottcher {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    ContinuousOn (qrGreenOnBottcher K θ c) (bottcherDomain K c) := by
  intro z hz
  have hpos : 0 < radialScale K θ c z :=
    zero_lt_one.trans (one_lt_radialScale_of_mem_bottcherDomain hK θ c hz)
  have hcont_tau : ContinuousAt (radialScale K θ c) z :=
    (continuous_radialScaleZero hK θ).continuousAt.comp
      ((contDiffOn_bottcherCoord hK θ c).continuousOn.continuousAt
        ((isOpen_bottcherDomain K c).mem_nhds hz))
  exact (Real.continuousAt_log hpos.ne').comp hcont_tau |>.continuousWithinAt

theorem mem_escapingSet_iff_exists_iterate_mem_bottcherDomain {K : ℝ} (hK : 1 < K) (θ : ℝ)
    (c z : ℂ) :
    z ∈ escapingSet (qrQuad K θ c) ↔ ∃ n : ℕ, (qrQuad K θ c)^[n] z ∈ bottcherDomain K c := by
  have hcob : bottcherDomain K c ∈ Bornology.cobounded ℂ := by
    have heq : (Metric.closedBall (0 : ℂ) (bottcherRadius K c))ᶜ = bottcherDomain K c := by
      ext w; simp [mem_bottcherDomain_iff]
    rw [← heq]; exact (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_of_mem trivial
  have hbig := escapingSet_eq_backwardOrbit hK θ c hcob (bottcherDomain_subset_escapingSet hK θ c)
  rw [Set.ext_iff] at hbig
  simpa [mem_backwardOrbit_iff] using hbig z

/-- Global analogue of the Green's function $G_{K,\theta,c} : \mathbb{C} \to \mathbb{R}$
(`BF_greens.tex` lines 483, 502): defined by $2^{-n} G_{K,\theta,c}(H_{K,\theta,c}^n(z))$ for
$z \in H_{K,\theta,c}^{-n}(W_{K,\theta,c}) \subseteq I(H_{K,\theta,c})$, and $0$ on
$BO(H_{K,\theta,c})$. -/
noncomputable def qrGreen (K θ : ℝ) (c z : ℂ) : ℝ := by
  classical
  exact if h : ∃ n : ℕ, (qrQuad K θ c)^[n] z ∈ bottcherDomain K c then
    qrGreenOnBottcher K θ c ((qrQuad K θ c)^[Nat.find h] z) / (2 : ℝ) ^ (Nat.find h)
  else 0

theorem qrGreen_eq_div_two_pow {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) {z : ℂ} {n : ℕ}
    (hn : (qrQuad K θ c)^[n] z ∈ bottcherDomain K c) :
    qrGreen K θ c z = qrGreenOnBottcher K θ c ((qrQuad K θ c)^[n] z) / (2 : ℝ) ^ n := by
  classical
  have hex : ∃ m : ℕ, (qrQuad K θ c)^[m] z ∈ bottcherDomain K c := ⟨n, hn⟩
  have hdef : qrGreen K θ c z =
      qrGreenOnBottcher K θ c ((qrQuad K θ c)^[Nat.find hex] z) / (2 : ℝ) ^ (Nat.find hex) := by
    simp only [qrGreen, hex, ↓reduceDIte]
  rw [hdef]
  set m := Nat.find hex
  have hm : (qrQuad K θ c)^[m] z ∈ bottcherDomain K c := Nat.find_spec hex
  have hrel : ∀ (a b : ℕ) (w : ℂ), w ∈ bottcherDomain K c →
      qrGreenOnBottcher K θ c ((qrQuad K θ c)^[b] w) / (2 : ℝ) ^ (a + b) =
        qrGreenOnBottcher K θ c w / (2 : ℝ) ^ a := by
    intro a b w hw
    induction b with
    | zero => simp
    | succ b ih =>
      have hb_mem : (qrQuad K θ c)^[b] w ∈ bottcherDomain K c :=
        (mapsTo_qrQuad_bottcherDomain hK θ c).iterate b hw
      rw [Function.iterate_succ_apply', qrGreenOnBottcher_qrQuad hK θ c hb_mem,
        show a + (b + 1) = (a + b) + 1 by omega, pow_succ',
        mul_div_mul_left _ _ (two_ne_zero (α := ℝ)), ih]
  rcases le_total m n with hmn | hnm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hiter : (qrQuad K θ c)^[m + k] z = (qrQuad K θ c)^[k] ((qrQuad K θ c)^[m] z) := by
      rw [add_comm, Function.iterate_add_apply]
    rw [hiter]
    exact (hrel m k _ hm).symm
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hnm
    rw [hk]
    have hiter : (qrQuad K θ c)^[n + k] z = (qrQuad K θ c)^[k] ((qrQuad K θ c)^[n] z) := by
      rw [add_comm, Function.iterate_add_apply]
    rw [hiter]
    exact hrel n k _ hn

theorem qrGreen_eq_on_bottcherDomain {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) {z : ℂ}
    (hz : z ∈ bottcherDomain K c) :
    qrGreen K θ c z = qrGreenOnBottcher K θ c z := by
  simpa using qrGreen_eq_div_two_pow hK θ c (n := 0) (by simpa using hz)

theorem qrGreen_eq_zero_of_mem_boundedOrbitSet {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) {z : ℂ}
    (hz : z ∈ boundedOrbitSet (qrQuad K θ c)) :
    qrGreen K θ c z = 0 := by
  classical
  have hnot : ¬ ∃ n : ℕ, (qrQuad K θ c)^[n] z ∈ bottcherDomain K c := by
    rw [← mem_escapingSet_iff_exists_iterate_mem_bottcherDomain hK θ c z,
      ← mem_compl_iff, ← boundedOrbitSet_qrQuad_eq_compl hK θ c]
    exact hz
  simp only [qrGreen, hnot, ↓reduceDIte]

theorem qrGreen_pos_of_mem_escapingSet {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) {z : ℂ}
    (hz : z ∈ escapingSet (qrQuad K θ c)) :
    0 < qrGreen K θ c z := by
  obtain ⟨n, hn⟩ := (mem_escapingSet_iff_exists_iterate_mem_bottcherDomain hK θ c z).mp hz
  rw [qrGreen_eq_div_two_pow hK θ c hn]
  exact div_pos (qrGreenOnBottcher_pos hK θ c hn) (by positivity)

/-- Non-negativity $G_{K,\theta,c}(z) \ge 0$ (`\label{thm:green}`). -/
theorem qrGreen_nonneg {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (z : ℂ) :
    0 ≤ qrGreen K θ c z := by
  by_cases hz : z ∈ escapingSet (qrQuad K θ c)
  · exact (qrGreen_pos_of_mem_escapingSet hK θ c hz).le
  · rw [← mem_compl_iff, ← boundedOrbitSet_qrQuad_eq_compl hK θ c] at hz
    rw [qrGreen_eq_zero_of_mem_boundedOrbitSet hK θ c hz]

/-- $G_{K,\theta,c}(z) = 0 \iff z \in BO(H_{K,\theta,c})$ (`\label{thm:green}`). -/
theorem qrGreen_eq_zero_iff {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (z : ℂ) :
    qrGreen K θ c z = 0 ↔ z ∈ boundedOrbitSet (qrQuad K θ c) := by
  refine ⟨fun h0 ↦ ?_, qrGreen_eq_zero_of_mem_boundedOrbitSet hK θ c⟩
  by_contra hnot
  rw [boundedOrbitSet_qrQuad_eq_compl hK θ c, mem_compl_iff, not_not] at hnot
  linarith [qrGreen_pos_of_mem_escapingSet hK θ c hnot]

/-- $G_{K,\theta,c}(z) > 0 \iff z \in I(H_{K,\theta,c})$ (`\label{thm:green}`). -/
theorem qrGreen_pos_iff {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (z : ℂ) :
    0 < qrGreen K θ c z ↔ z ∈ escapingSet (qrQuad K θ c) := by
  refine ⟨fun hpos ↦ ?_, qrGreen_pos_of_mem_escapingSet hK θ c⟩
  by_contra hnot
  rw [← mem_compl_iff, ← boundedOrbitSet_qrQuad_eq_compl hK θ c] at hnot
  linarith [qrGreen_eq_zero_of_mem_boundedOrbitSet hK θ c hnot]

/-- Global semiconjugacy $G_{K,\theta,c}(H_{K,\theta,c}(z)) = 2 G_{K,\theta,c}(z)$ for all
$z \in \mathbb{C}$ (`\label{thm:green}`). -/
theorem qrGreen_qrQuad {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (z : ℂ) :
    qrGreen K θ c (qrQuad K θ c z) = 2 * qrGreen K θ c z := by
  by_cases hz : z ∈ escapingSet (qrQuad K θ c)
  · obtain ⟨n, hn⟩ := (mem_escapingSet_iff_exists_iterate_mem_bottcherDomain hK θ c z).mp hz
    have hn1 : (qrQuad K θ c)^[n] (qrQuad K θ c z) ∈ bottcherDomain K c := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
      exact mapsTo_qrQuad_bottcherDomain hK θ c hn
    rw [qrGreen_eq_div_two_pow hK θ c hn1, qrGreen_eq_div_two_pow hK θ c hn,
      ← Function.iterate_succ_apply, Function.iterate_succ_apply',
      qrGreenOnBottcher_qrQuad hK θ c hn]
    ring
  · have hz_bo : z ∈ boundedOrbitSet (qrQuad K θ c) := by
      rwa [boundedOrbitSet_qrQuad_eq_compl hK θ c, mem_compl_iff]
    have hHz_bo : qrQuad K θ c z ∈ boundedOrbitSet (qrQuad K θ c) := by
      rwa [← preimage_boundedOrbitSet_qrQuad hK θ c] at hz_bo
    rw [qrGreen_eq_zero_of_mem_boundedOrbitSet hK θ c hHz_bo,
      qrGreen_eq_zero_of_mem_boundedOrbitSet hK θ c hz_bo, mul_zero]

/-- Continuity of $G_{K,\theta,c}$ on the escaping set $I(H_{K,\theta,c})$ (`BF_greens.tex`
line 492). -/
theorem continuousOn_qrGreen_escapingSet {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    ContinuousOn (qrGreen K θ c) (escapingSet (qrQuad K θ c)) := by
  intro z hz
  obtain ⟨n, hn⟩ := (mem_escapingSet_iff_exists_iterate_mem_bottcherDomain hK θ c z).mp hz
  let V : Set ℂ := ((qrQuad K θ c)^[n]) ⁻¹' bottcherDomain K c
  have hV_open : IsOpen V :=
    (isOpen_bottcherDomain K c).preimage ((continuous_qrQuad K θ c).iterate n)
  have hV_cont :
      ContinuousOn (fun w ↦ qrGreenOnBottcher K θ c ((qrQuad K θ c)^[n] w) / (2 : ℝ) ^ n) V :=
    ((continuousOn_qrGreenOnBottcher hK θ c).comp ((continuous_qrQuad K θ c).iterate n).continuousOn
      (mapsTo_preimage _ _)).div_const _
  have hV_eq : EqOn (qrGreen K θ c)
      (fun w ↦ qrGreenOnBottcher K θ c ((qrQuad K θ c)^[n] w) / (2 : ℝ) ^ n) V :=
    fun w hw ↦ qrGreen_eq_div_two_pow hK θ c hw
  exact ((hV_cont.congr hV_eq).continuousAt (hV_open.mem_nhds hn)).continuousWithinAt

/-- Global continuity of $G_{K,\theta,c} : \mathbb{C} \to \mathbb{R}$ (`\label{thm:green}`,
`BF_greens.tex` lines 494–502). -/
theorem continuous_qrGreen {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    Continuous (qrGreen K θ c) := by
  rw [continuous_iff_continuousAt]; intro z
  by_cases hz : z ∈ escapingSet (qrQuad K θ c)
  · exact (continuousOn_qrGreen_escapingSet hK θ c).continuousAt
      ((isOpen_escapingSet_qrQuad hK θ c).mem_nhds hz)
  · have hz_bo : z ∈ boundedOrbitSet (qrQuad K θ c) := by
      rwa [boundedOrbitSet_qrQuad_eq_compl hK θ c, mem_compl_iff]
    rw [ContinuousAt, qrGreen_eq_zero_of_mem_boundedOrbitSet hK θ c hz_bo, Metric.tendsto_nhds_nhds]
    intro ε hε
    let R₁ : ℝ := max (bottcherRadius K c + 1) (max (max ‖c‖ 2) 4 + 1)
    have hR₁_gt_R : bottcherRadius K c < R₁ :=
      lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hR₁_gt_esc : max (max ‖c‖ 2) 4 < R₁ :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hR₁_pos : 0 < R₁ := lt_trans (bottcherRadius_pos hK c) hR₁_gt_R
    let A : Set ℂ := Metric.closedBall (0 : ℂ) ((K ^ 2 + 1) * R₁ ^ 2) \ Metric.ball (0 : ℂ) R₁
    have hA_comp : IsCompact A :=
      (isCompact_closedBall (0 : ℂ) _).diff Metric.isOpen_ball
    have hA_sub_W : A ⊆ bottcherDomain K c := fun u hu ↦ by
      rw [mem_bottcherDomain_iff]
      have hnot : ¬ ‖u‖ < R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hu.2
      linarith
    obtain ⟨T₀, hT₀⟩ := hA_comp.exists_bound_of_continuousOn
      ((continuousOn_qrGreenOnBottcher hK θ c).mono hA_sub_W)
    let T : ℝ := max T₀ 1
    have hA_bound : ∀ u ∈ A, qrGreenOnBottcher K θ c u ≤ T := fun u hu ↦
      (le_abs_self _).trans ((hT₀ u hu).trans (le_max_left T₀ 1))
    obtain ⟨N, hN⟩ := exists_nat_gt (T / ε)
    have hN_pow : T / (2 : ℝ) ^ N < ε := by
      have hlt : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
      have h1 : T < ε * (2 : ℝ) ^ N := by
        have h2 : T < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        nlinarith
      exact (div_lt_iff₀ (by positivity)).mpr h1
    let B : Set ℂ := Metric.ball (0 : ℂ) R₁
    let U : Set ℂ := ⋂ k ∈ Finset.range (N + 1), ((qrQuad K θ c)^[k]) ⁻¹' B
    have hU_open : IsOpen U := isOpen_biInter_finset fun k _ ↦
      Metric.isOpen_ball.preimage ((continuous_qrQuad K θ c).iterate k)
    have hz_in_U : z ∈ U := by
      rw [mem_iInter₂]; intro k _
      change (qrQuad K θ c)^[k] z ∈ Metric.ball (0 : ℂ) R₁
      rw [Metric.mem_ball, dist_zero_right]
      by_contra hge; push Not at hge
      have hesc_k : (qrQuad K θ c)^[k] z ∈ escapingSet (qrQuad K θ c) :=
        exterior_subset_escapingSet_qrQuad hK θ c (hR₁_gt_esc.le.trans hge)
      have hesc_z : z ∈ escapingSet (qrQuad K θ c) := by
        rw [mem_escapingSet_iff] at hesc_k
        rw [mem_escapingSet_iff, ← tendsto_add_atTop_iff_nat k]
        simpa only [Function.iterate_add_apply] using hesc_k
      exact hz hesc_z
    obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU_open z hz_in_U
    refine ⟨δ, hδ_pos, fun w hw ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (qrGreen_nonneg hK θ c w)]
    by_cases hw_esc : w ∈ escapingSet (qrQuad K θ c)
    · have hw_U : w ∈ U := hball_sub hw
      have hex_ge : ∃ m : ℕ, R₁ ≤ ‖(qrQuad K θ c)^[m] w‖ := by
        rw [mem_escapingSet_iff, ← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop] at hw_esc
        obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (hw_esc R₁)
        exact ⟨m, hm m le_rfl⟩
      classical
      let m := Nat.find hex_ge
      have hm_ge : R₁ ≤ ‖(qrQuad K θ c)^[m] w‖ := Nat.find_spec hex_ge
      have hm_gt_N : N < m := by
        by_contra hle; push Not at hle
        have hm_B : (qrQuad K θ c)^[m] w ∈ B := by
          rw [mem_iInter₂] at hw_U
          exact hw_U m (Finset.mem_range.mpr (by omega))
        rw [Metric.mem_ball, dist_zero_right] at hm_B
        linarith
      obtain ⟨k, hm_eq⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hm_gt_N)
      rw [hm_eq] at hm_ge
      have hm_pos : 0 < N + 1 + k := by omega
      set p := N + k
      have hp_lt_find : p < Nat.find hex_ge := by change p < m; omega
      have hp_lt_R₁ : ‖(qrQuad K θ c)^[p] w‖ < R₁ := not_le.mp (Nat.find_min hex_ge hp_lt_find)
      have hm_ann : (qrQuad K θ c)^[N + 1 + k] w ∈ A := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right]
          have hiter_eq : (qrQuad K θ c)^[N + 1 + k] w =
              qrQuad K θ c ((qrQuad K θ c)^[p] w) := by
            rw [show N + 1 + k = p + 1 by omega, Function.iterate_succ_apply']
          rw [hiter_eq]
          set u := (qrQuad K θ c)^[p] w
          by_cases hu_ge : max ‖c‖ 2 ≤ ‖u‖
          · have hu_pos : 0 < ‖u‖ :=
              lt_of_lt_of_le (by positivity) ((le_max_right ‖c‖ 2).trans hu_ge)
            have hgr := (div_le_iff₀ (sq_pos_of_pos hu_pos)).mp
              (growth_near_infty hK θ c u hu_ge).2
            have hsq_le : ‖u‖ ^ 2 ≤ R₁ ^ 2 := by nlinarith [norm_nonneg u]
            exact hgr.trans (mul_le_mul_of_nonneg_left hsq_le (by positivity))
          · push Not at hu_ge
            have hu_le_R₁ : ‖u‖ ≤ R₁ := hp_lt_R₁.le
            have hc_le_R₁ : ‖c‖ ≤ R₁ :=
              (le_max_left ‖c‖ 2).trans ((le_max_left _ 4).trans hR₁_gt_esc.le)
            have htri : ‖qrQuad K θ c u‖ ≤ (K * ‖u‖) ^ 2 + ‖c‖ := by
              rw [qrQuad_apply, quadPoly_apply]
              refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
              rw [norm_pow]
              exact pow_le_pow_left₀ (norm_nonneg _) (norm_stretchMap_le hK.le θ u) 2
            have hKsq : 1 < K ^ 2 := one_lt_pow₀ hK (by norm_num)
            have hR₁_gt4 : 4 < R₁ := by
              have h4 : (4 : ℝ) ≤ max (max ‖c‖ 2) 4 := le_max_right _ _
              linarith [hR₁_gt_esc]
            have hu_sq : (K * ‖u‖) ^ 2 ≤ K ^ 2 * R₁ ^ 2 := by
              have hKu : K * ‖u‖ ≤ K * R₁ :=
                mul_le_mul_of_nonneg_left hu_le_R₁ (zero_lt_one.trans hK).le
              calc (K * ‖u‖) ^ 2 ≤ (K * R₁) ^ 2 := pow_le_pow_left₀ (by positivity) hKu 2
                _ = K ^ 2 * R₁ ^ 2 := by ring
            have hc_sq : ‖c‖ ≤ R₁ ^ 2 := by nlinarith [norm_nonneg c]
            nlinarith
        · simpa [Metric.mem_ball, dist_zero_right, not_lt] using hm_ge
      have hm_W : (qrQuad K θ c)^[N + 1 + k] w ∈ bottcherDomain K c := hA_sub_W hm_ann
      rw [qrGreen_eq_div_two_pow hK θ c hm_W]
      have hG_le : qrGreenOnBottcher K θ c ((qrQuad K θ c)^[N + 1 + k] w) ≤ T :=
        hA_bound _ hm_ann
      have hpow_le : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (N + 1 + k) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc qrGreenOnBottcher K θ c ((qrQuad K θ c)^[N + 1 + k] w) / (2 : ℝ) ^ (N + 1 + k)
          ≤ T / (2 : ℝ) ^ (N + 1 + k) :=
            div_le_div_of_nonneg_right hG_le (by positivity)
        _ ≤ T / (2 : ℝ) ^ N :=
            div_le_div_of_nonneg_left (le_trans zero_le_one (le_max_right T₀ 1))
              (by positivity) hpow_le
        _ < ε := hN_pow
    · rw [← mem_compl_iff, ← boundedOrbitSet_qrQuad_eq_compl hK θ c] at hw_esc
      rwa [qrGreen_eq_zero_of_mem_boundedOrbitSet hK θ c hw_esc]

/-- **Theorem 1.1** (`\label{thm:green}`): For $K > 1$, $\theta \in \mathbb{R}$, and
$c \in \mathbb{C}$, there exists a non-negative, continuous function
$G_{K,\theta,c} : \mathbb{C} \to \mathbb{R}$ that is identically zero on $BO(H_{K,\theta,c})$,
strictly positive on $I(H_{K,\theta,c})$, and satisfies
$G_{K,\theta,c}(H_{K,\theta,c}(z)) = 2 G_{K,\theta,c}(z)$ for all $z \in \mathbb{C}$. -/
theorem exists_qrGreen {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    ∃ G : ℂ → ℝ,
      (∀ z : ℂ, 0 ≤ G z) ∧
      Continuous G ∧
      (∀ z : ℂ, z ∈ boundedOrbitSet (qrQuad K θ c) → G z = 0) ∧
      (∀ z : ℂ, z ∈ escapingSet (qrQuad K θ c) → G z ≠ 0) ∧
      (∀ z : ℂ, G (qrQuad K θ c z) = 2 * G z) :=
  ⟨qrGreen K θ c, qrGreen_nonneg hK θ c, continuous_qrGreen hK θ c,
    fun _ hz ↦ qrGreen_eq_zero_of_mem_boundedOrbitSet hK θ c hz,
    fun _ hz ↦ (qrGreen_pos_of_mem_escapingSet hK θ c hz).ne',
    qrGreen_qrQuad hK θ c⟩

end Papers.arxiv_2408_11256
