module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09086.IsentropicWave

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Isentropic Gas Dynamics: Pairwise Wave Interactions

Exact arbitrary-amplitude pairwise crossing, same-family merging, and compression-collapse wave
interaction laws from Section 9.1 of Manas Bhatnagar and Robin Young, *Weak\* solutions III: A
convergent front tracking scheme* (`arXiv:2411.09086`), formalized on `EuclideanSpace ℝ (Fin 2)`
under standard Lean axioms.

## Main declarations

* Opposite-family crossing laws: `IsentropicPressureLaw.crossing_simpleWave_strength_eq_left`,
  `IsentropicPressureLaw.crossing_simpleWave_strength_eq_right`,
  `IsentropicPressureLaw.forwardSimpleWave_crossing_backwardShock_abs_strength_lt`,
  `IsentropicPressureLaw.backwardSimpleWave_crossing_forwardShock_abs_strength_lt`,
  `IsentropicPressureLaw.forwardSimpleWave_crossing_backwardShock_abs_strength_le`,
  `IsentropicPressureLaw.backwardSimpleWave_crossing_forwardShock_abs_strength_le`.
* Same-family merging and compression-collapse laws:
  `IsentropicPressureLaw.merge_waveStrength_eq_add`,
  `IsentropicPressureLaw.collapse_waveStrength_eq`,
  `IsentropicPressureLaw.collapse_reflected_waveStrength_pos`,
  `IsentropicPressureLaw.merge_compressive_reflected_waveStrength_pos`,
  `IsentropicPressureLaw.backward_merge_compressive_reflected_waveStrength_pos`,
  `IsentropicPressureLaw.merge_rarefaction_reflected_waveStrength_neg`,
  `IsentropicPressureLaw.backward_merge_rarefaction_reflected_waveStrength_neg`.
* Reflected-wave monotonicity laws:
  `IsentropicPressureLaw.collapse_reflected_waveStrength_strictAnti`,
  `IsentropicPressureLaw.backward_collapse_reflected_waveStrength_strictAnti`,
  `IsentropicPressureLaw.merge_simpleWave_reflected_strictAnti_on_subcancellation`,
  `IsentropicPressureLaw.backward_merge_simpleWave_reflected_strictAnti_on_subcancellation`,
  `IsentropicPressureLaw.merge_simpleWave_reflected_antitone`,
  `IsentropicPressureLaw.backward_merge_simpleWave_reflected_antitone`,
  `IsentropicPressureLaw.merge_shockWave_reflected_strictAnti`,
  `IsentropicPressureLaw.backward_merge_shockWave_reflected_strictAnti`.

## Source correspondence

* Pairwise crossing, merging, and compression-collapse interaction laws.

## Formalization Notes

In `\label{lem:gdints}`, three boundary and large-amplitude interaction regimes require refined
hypotheses or conclusions relative to the informal summary (with explicit compiling counterexamples
on genuine carriers in `IsentropicResidual`):
1. For the isothermal pressure law $\gamma = 1$ ($v(p) = 1/p$, $c(p) = p$, $c''(p) = 0$), a
   non-trivial simple wave crossing an opposite shock emerges with identical absolute strength
   $|\zeta_{\mathrm{out}}| = |\zeta_{\mathrm{in}}|$; strict strengthening of a crossing simple wave
   holds under $c''(p) < 0$ on $(0, \infty)$ (such as every polytropic law with $\gamma > 1$), with
   weak monotonicity under $c''(p) \le 0$.
2. Even for a monatomic ideal gas $\gamma = 5/3$ satisfying $c''(p) < 0$, when two unequal opposite
   shocks of sufficiently large amplitude cross, the stronger shock can emerge with strictly smaller
   absolute strength $|\zeta_-^{\mathrm{out}}| < |\zeta_-^{\mathrm{in}}|$.
3. When a fixed shock of strength $\zeta_s < 0$ merges with a same-family rarefaction of strength
   $\zeta > |\zeta_s|$, the transmitted wave is a rarefaction and the reflected opposite compression
   strength saturates at a constant value independent of $\zeta$; strict monotonicity in $\zeta$
   holds throughout the shock-transmission regime $\zeta_s + \zeta \le 0$, with global
   non-increasing monotonicity across all $\zeta$.
-/

public section

namespace Papers.arxiv_2411_09086

open Set Filter
open scoped Topology InnerProductSpace ContDiff

namespace IsentropicPressureLaw

variable (P : IsentropicPressureLaw)

/-! ### Opposite-Family Crossing Interactions -/

/-- Crossing an opposite simple wave (left-incident simple wave): if `(w_l, w_m)` and `(w_mn, w_r)`
are opposite simple waves of family `1 - k`, then the crossing `k`-wave keeps its exact strength. -/
theorem crossing_simpleWave_strength_eq_left {k : Fin 2}
    {w_l w_m w_r w_mn : EuclideanSpace ℝ (Fin 2)}
    (h1 : P.IsSimpleWave (1 - k) w_l w_m) (h2 : P.IsSimpleWave (1 - k) w_mn w_r) :
    P.waveStrength k w_l w_mn = P.waveStrength k w_m w_r := by
  have hr1 := ((P.isSimpleWave_iff_riemannInv_eq (1 - k) w_l w_m).mp h1).2.2
  have hr2 := ((P.isSimpleWave_iff_riemannInv_eq (1 - k) w_mn w_r).mp h2).2.2
  rw [P.waveStrength_eq_riemannInv_sub, P.waveStrength_eq_riemannInv_sub, hr1, hr2]

/-- Crossing an opposite simple wave (right-incident simple wave): if `(w_m, w_r)` and `(w_l, w_mn)`
are opposite simple waves of family `1 - k`, then the crossing `k`-wave keeps its exact strength. -/
theorem crossing_simpleWave_strength_eq_right {k : Fin 2}
    {w_l w_m w_r w_mn : EuclideanSpace ℝ (Fin 2)}
    (h1 : P.IsSimpleWave (1 - k) w_m w_r) (h2 : P.IsSimpleWave (1 - k) w_l w_mn) :
    P.waveStrength k w_mn w_r = P.waveStrength k w_l w_m := by
  have hr1 := ((P.isSimpleWave_iff_riemannInv_eq (1 - k) w_m w_r).mp h1).2.2
  have hr2 := ((P.isSimpleWave_iff_riemannInv_eq (1 - k) w_l w_mn).mp h2).2.2
  rw [P.waveStrength_eq_riemannInv_sub, P.waveStrength_eq_riemannInv_sub, hr1, hr2]

private lemma const_zdiff_H_mono {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (h₁ : a₁ < b₁) (ha₂ : 0 < a₂) (h₂ : a₂ < b₂) (ha : a₁ < a₂)
    (hz : P.riemannCoord b₁ - P.riemannCoord a₁ = P.riemannCoord b₂ - P.riemannCoord a₂) :
    ((∀ p > 0, deriv (deriv P.impedance) p ≤ 0) → P.shockVelJump a₂ b₂ ≤ P.shockVelJump a₁ b₁) ∧
    ((∀ p > 0, deriv (deriv P.impedance) p < 0) → P.shockVelJump a₂ b₂ < P.shockVelJump a₁ b₁) := by
  have hb₁ := ha₁.trans h₁; have hb₂ := ha₂.trans h₂
  have hb_lt : b₁ < b₂ := (P.strictMonoOn_riemannCoord.lt_iff_lt hb₁ hb₂).mp
    (by linarith [P.strictMonoOn_riemannCoord ha₁ ha₂ ha])
  let d := P.riemannCoord b₁ - P.riemannCoord a₁
  have hex : ∀ a ∈ Icc a₁ a₂, ∃ b ∈ Icc b₁ b₂, P.riemannCoord b = P.riemannCoord a + d := fun a hm ↦
    intermediate_value_Icc hb_lt.le (P.continuousOn_riemannCoord.mono fun _ hq ↦ hb₁.trans_le hq.1)
      ⟨by linarith [P.strictMonoOn_riemannCoord.monotoneOn ha₁ (ha₁.trans_le hm.1) hm.1],
       by linarith [P.strictMonoOn_riemannCoord.monotoneOn (ha₁.trans_le hm.1) ha₂ hm.2]⟩
  classical
  let g : ℝ → ℝ := fun a ↦ if h : a ∈ Icc a₁ a₂ then (hex a h).choose else b₁
  have hg_mem : ∀ a ∈ Icc a₁ a₂, g a ∈ Icc b₁ b₂ := fun a h ↦ by
    simp only [g, h, ↓reduceDIte]; exact (hex a h).choose_spec.1
  have hg_eq : ∀ a ∈ Icc a₁ a₂, P.riemannCoord (g a) = P.riemannCoord a + d := fun a h ↦ by
    simp only [g, h, ↓reduceDIte]; exact (hex a h).choose_spec.2
  have hga₁ : g a₁ = b₁ := P.strictMonoOn_riemannCoord.injOn
    (hb₁.trans_le (hg_mem a₁ (left_mem_Icc.mpr ha.le)).1) hb₁
    (by rw [hg_eq a₁ (left_mem_Icc.mpr ha.le)]; dsimp [d]; ring)
  have hga₂ : g a₂ = b₂ := P.strictMonoOn_riemannCoord.injOn
    (hb₁.trans_le (hg_mem a₂ (right_mem_Icc.mpr ha.le)).1) hb₂
    (by rw [hg_eq a₂ (right_mem_Icc.mpr ha.le)]; dsimp [d]; linarith)
  have hg_gt : ∀ a ∈ Icc a₁ a₂, a < g a := fun a h ↦ by
    have hd_pos : 0 < d := sub_pos.mpr (P.strictMonoOn_riemannCoord ha₁ hb₁ h₁)
    exact (P.strictMonoOn_riemannCoord.lt_iff_lt (ha₁.trans_le h.1)
      (hb₁.trans_le (hg_mem a h).1)).mp (by rw [hg_eq a h]; linarith)
  have hg_smono : StrictMonoOn g (Icc a₁ a₂) := fun x hx y hy hxy ↦ by
    have hzx := P.strictMonoOn_riemannCoord (ha₁.trans_le hx.1) (ha₁.trans_le hy.1) hxy
    exact (P.strictMonoOn_riemannCoord.lt_iff_lt
      (hb₁.trans_le (hg_mem x hx).1) (hb₁.trans_le (hg_mem y hy).1)).mp
      (by rw [hg_eq x hx, hg_eq y hy]; linarith)
  have hg_cont : ContinuousOn g (Icc a₁ a₂) := by
    have hsurj : SurjOn g (Icc a₁ a₂) (Icc b₁ b₂) := fun b hbm ↦ by
      have hzb1 := P.strictMonoOn_riemannCoord.monotoneOn hb₁ (hb₁.trans_le hbm.1) hbm.1
      have hzb2 := P.strictMonoOn_riemannCoord.monotoneOn (hb₁.trans_le hbm.1) hb₂ hbm.2
      have hmem_z : P.riemannCoord b - d ∈ Icc (P.riemannCoord a₁) (P.riemannCoord a₂) :=
        ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
      obtain ⟨x, hxm, hzx⟩ := intermediate_value_Icc ha.le
        (P.continuousOn_riemannCoord.mono fun _ hq ↦ ha₁.trans_le hq.1) hmem_z
      exact ⟨x, hxm, P.strictMonoOn_riemannCoord.injOn (hb₁.trans_le (hg_mem x hxm).1)
        (hb₁.trans_le hbm.1) (by rw [hg_eq x hxm]; linarith)⟩
    let e : Icc a₁ a₂ ≃o Icc b₁ b₂ := StrictMono.orderIsoOfSurjective
      (fun x : Icc a₁ a₂ ↦ (⟨g x, hg_mem x x.2⟩ : Icc b₁ b₂)) (fun x y hxy ↦ hg_smono x.2 y.2 hxy)
      (fun y ↦ let ⟨x, hx, hgx⟩ := hsurj y.2; ⟨⟨x, hx⟩, Subtype.ext hgx⟩)
    exact fun _ hm ↦ (continuousWithinAt_iff_continuousAt_domRestrict g hm).mpr
      (continuous_subtype_val.comp e.continuous).continuousAt
  let H : ℝ → ℝ := fun a ↦ (g a - a) * (P.specVol a - P.specVol (g a))
  have hsub_a : Icc a₁ a₂ ⊆ Ioi 0 := fun _ hq ↦ ha₁.trans_le hq.1
  have hH_cont : ContinuousOn H (Icc a₁ a₂) :=
    (hg_cont.sub continuousOn_id).mul
      ((P.contDiffOn_specVol.continuousOn.mono hsub_a).sub
        (P.contDiffOn_specVol.continuousOn.comp hg_cont fun q hq ↦
          (ha₁.trans_le hq.1).trans (hg_gt q hq)))
  have hH_deriv (a : ℝ) (ha_i : a ∈ Ioo a₁ a₂) :
      HasDerivAt H (((P.impedance (g a) - P.impedance a) / P.impedance a) *
        ((P.specVol a - P.specVol (g a)) -
          (g a - a) / (P.impedance a * P.impedance (g a)))) a := by
    have hmem := Ioo_subset_Icc_self ha_i; have hap := ha₁.trans ha_i.1
    have hgp := hap.trans (hg_gt a hmem); have hca := P.impedance_pos hap
    have hcg := P.impedance_pos hgp
    have hcomp : P.riemannCoord ∘ g =ᶠ[𝓝 a] fun x ↦ P.riemannCoord x + d := by
      filter_upwards [Ioo_mem_nhds ha_i.1 ha_i.2] with x hx; exact hg_eq x (Ioo_subset_Icc_self hx)
    have hdg : HasDerivAt g (P.impedance (g a) / P.impedance a) a := by
      have h0 := (P.hasDerivAt_riemannCoord_impedance hgp).of_comp_left
        (hg_cont.continuousAt (Icc_mem_nhds ha_i.1 ha_i.2))
        ((P.hasDerivAt_riemannCoord_impedance hap).add_const d)
        (one_div_pos.mpr hcg).ne' hcomp
      refine h0.congr_deriv ?_; have h1 := hca.ne'; have h2 := hcg.ne'; field_simp
    have hdH : HasDerivAt H _ a := ((hdg.sub (hasDerivAt_id a)).mul
      ((P.hasDerivAt_specVol hap).sub ((P.hasDerivAt_specVol hgp).comp a hdg)))
    refine hdH.congr_deriv ?_; have h1 := hca.ne'; have h2 := hcg.ne'
    change (P.impedance (g a) / P.impedance a - 1) * (P.specVol a - P.specVol (g a)) +
        (g a - a) * (-1 / P.impedance a ^ 2 -
          -1 / P.impedance (g a) ^ 2 * (P.impedance (g a) / P.impedance a)) = _
    field_simp; ring
  constructor
  · intro hconc
    have hanti : AntitoneOn H (Icc a₁ a₂) := antitoneOn_of_deriv_nonpos (convex_Icc a₁ a₂) hH_cont
      (fun a ha_i ↦
        (hH_deriv a (by rwa [interior_Icc] at ha_i)).differentiableAt.differentiableWithinAt)
      fun a ha_i ↦ by
        rw [interior_Icc] at ha_i; have hmem := Ioo_subset_Icc_self ha_i
        have hap := ha₁.trans ha_i.1; have hgp := hap.trans (hg_gt a hmem)
        rw [(hH_deriv a ha_i).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos
          (div_nonneg (sub_nonneg.mpr (P.strictMonoOn_impedance hap hgp (hg_gt a hmem)).le)
            (P.impedance_pos hap).le)
          (sub_nonpos.mpr ((P.specVol_sub_chord_bounds hap (hg_gt a hmem)).1 hconc))
    have hle := hanti (left_mem_Icc.mpr ha.le) (right_mem_Icc.mpr ha.le) ha.le
    dsimp [H] at hle; rw [hga₁, hga₂] at hle
    rw [shockVelJump_def, shockVelJump_def]; exact Real.sqrt_le_sqrt hle
  · intro hconc
    have hsanti : StrictAntiOn H (Icc a₁ a₂) := strictAntiOn_of_deriv_neg (convex_Icc a₁ a₂) hH_cont
      fun a ha_i ↦ by
        rw [interior_Icc] at ha_i; have hmem := Ioo_subset_Icc_self ha_i
        have hap := ha₁.trans ha_i.1; have hgp := hap.trans (hg_gt a hmem)
        rw [(hH_deriv a ha_i).deriv]
        exact mul_neg_of_pos_of_neg
          (div_pos (sub_pos.mpr (P.strictMonoOn_impedance hap hgp (hg_gt a hmem)))
            (P.impedance_pos hap))
          (sub_neg.mpr ((P.specVol_sub_chord_bounds hap (hg_gt a hmem)).2 hconc))
    have hlt := hsanti (left_mem_Icc.mpr ha.le) (right_mem_Icc.mpr ha.le) ha
    dsimp [H] at hlt; rw [hga₁, hga₂] at hlt; rw [shockVelJump_def, shockVelJump_def]
    exact Real.sqrt_lt_sqrt (mul_nonneg (sub_nonneg.mpr h₂.le)
      (sub_nonneg.mpr (P.strictAntiOn_specVol ha₂ hb₂ h₂).le)) hlt

private lemma shockExcess_mono_of_same_strength {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (h₁ : a₁ < b₁) (ha₂ : 0 < a₂) (h₂ : a₂ < b₂) (ha : a₁ < a₂)
    (hs : P.shockStrengthMag a₁ b₁ = P.shockStrengthMag a₂ b₂) :
    ((∀ p > 0, deriv (deriv P.impedance) p ≤ 0) → P.shockExcess a₂ b₂ ≤ P.shockExcess a₁ b₁) ∧
    ((∀ p > 0, deriv (deriv P.impedance) p < 0) → P.shockExcess a₂ b₂ < P.shockExcess a₁ b₁) := by
  have hle_imp (hconc : ∀ p > 0, deriv (deriv P.impedance) p ≤ 0) :
      P.shockExcess a₂ b₂ ≤ P.shockExcess a₁ b₁ := by
    by_contra hlt; push Not at hlt
    have hz_lt : P.riemannCoord b₂ - P.riemannCoord a₂ < P.riemannCoord b₁ - P.riemannCoord a₁ := by
      simp only [shockStrengthMag_def, shockExcess_def] at hs hlt; linarith
    have hphi_lt : P.shockVelJump a₁ b₁ < P.shockVelJump a₂ b₂ := by
      simp only [shockStrengthMag_def, shockExcess_def] at hs hlt; linarith
    have hb₁ := ha₁.trans h₁; have hb₂ := ha₂.trans h₂
    have hz2_pos := sub_pos.mpr (P.strictMonoOn_riemannCoord ha₂ hb₂ h₂)
    have hmem_z : P.riemannCoord a₁ + (P.riemannCoord b₂ - P.riemannCoord a₂) ∈
        Icc (P.riemannCoord a₁) (P.riemannCoord b₁) := ⟨by linarith, by linarith⟩
    obtain ⟨b₁', hb₁'_m, hzb₁'⟩ := intermediate_value_Icc h₁.le
      (P.continuousOn_riemannCoord.mono fun _ hq ↦ ha₁.trans_le hq.1) hmem_z
    have ha₁b₁' : a₁ < b₁' := (P.strictMonoOn_riemannCoord.lt_iff_lt ha₁ (ha₁.trans_le hb₁'_m.1)).mp
      (by linarith)
    have hb₁'b₁ : b₁' < b₁ := (P.strictMonoOn_riemannCoord.lt_iff_lt (ha₁.trans_le hb₁'_m.1) hb₁).mp
      (by linarith)
    have hdv1 := sub_pos.mpr (P.strictAntiOn_specVol ha₁ (ha₁.trans_le hb₁'_m.1) ha₁b₁')
    have hdv2 := P.strictAntiOn_specVol (ha₁.trans_le hb₁'_m.1) hb₁ hb₁'b₁
    have hphi_mon : P.shockVelJump a₁ b₁' < P.shockVelJump a₁ b₁ := by
      rw [shockVelJump_def, shockVelJump_def]
      exact Real.sqrt_lt_sqrt (mul_nonneg (sub_nonneg.mpr ha₁b₁'.le) hdv1.le)
        (mul_lt_mul'' (by linarith) (by linarith) (sub_nonneg.mpr ha₁b₁'.le) hdv1.le)
    have hphi_le := (P.const_zdiff_H_mono ha₁ ha₁b₁' ha₂ h₂ ha (by linarith)).1 hconc
    linarith
  refine ⟨hle_imp, fun hconc ↦ lt_of_le_of_ne (hle_imp fun p hp ↦ (hconc p hp).le) fun heq ↦ ?_⟩
  have hz_eq : P.riemannCoord b₁ - P.riemannCoord a₁ = P.riemannCoord b₂ - P.riemannCoord a₂ := by
    simp only [shockStrengthMag_def, shockExcess_def] at hs heq; linarith
  have hphi_eq : P.shockVelJump a₁ b₁ = P.shockVelJump a₂ b₂ := by
    simp only [shockStrengthMag_def, shockExcess_def] at hs heq; linarith
  linarith [(P.const_zdiff_H_mono ha₁ h₁ ha₂ h₂ ha hz_eq).2 hconc]

/-- Sharp crossing theorem (strict, forward simple wave crossing backward shock): under
$c''(p) < 0$ on $(0, \infty)$, a non-trivial forward simple wave crossing a backward shock
strictly increases in absolute strength. -/
theorem forwardSimpleWave_crossing_backwardShock_abs_strength_lt
    {w_l w_m w_r w_mn : EuclideanSpace ℝ (Fin 2)}
    (hconc : ∀ p > 0, deriv (deriv P.impedance) p < 0)
    (h_in_s : P.IsSimpleWave 1 w_l w_m) (h_in_sh : P.IsShockWave 0 w_m w_r)
    (h_out_sh : P.IsShockWave 0 w_l w_mn) (h_out_s : P.IsSimpleWave 1 w_mn w_r)
    (hne : P.waveStrength 1 w_l w_m ≠ 0) :
    |P.waveStrength 1 w_l w_m| < |P.waveStrength 1 w_mn w_r| := by
  have hsh := P.crossing_simpleWave_strength_eq_left (k := 0) h_in_s h_out_s
  rw [P.waveStrength_of_isShockWave h_out_sh, P.waveStrength_of_isShockWave h_in_sh, neg_inj] at hsh
  simp only [aheadPressure_zero, behindPressure_zero] at hsh
  have hdiff : 2 * (P.waveStrength 1 w_mn w_r - P.waveStrength 1 w_l w_m) =
      P.shockExcess (w_l 0) (w_mn 0) - P.shockExcess (w_m 0) (w_r 0) := by
    rw [P.waveStrength_eq_riemannInv_sub, P.waveStrength_eq_riemannInv_sub]
    have h1 := P.riemannInv_sub_of_isShockWave h_in_sh
    have h2 := P.riemannInv_sub_of_isShockWave h_out_sh
    simp only [sub_self, aheadPressure_zero, behindPressure_zero] at h1 h2 ⊢; linarith
  have hζ := P.waveStrength_of_isSimpleWave h_in_s
  simp only [aheadPressure_one, behindPressure_one] at hζ
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hpm := (P.strictMonoOn_riemannCoord.lt_iff_lt h_in_s.2.1 h_in_s.1).mp (by linarith)
    have he := (P.shockExcess_mono_of_same_strength h_in_sh.1 h_in_sh.2.2.1 h_out_sh.1
      h_out_sh.2.2.1 hpm hsh.symm).2 hconc
    simp only [behindPressure_zero] at he
    rw [abs_of_neg hneg, abs_of_neg (by linarith)]; linarith
  · have hpl := (P.strictMonoOn_riemannCoord.lt_iff_lt h_in_s.1 h_in_s.2.1).mp (by linarith)
    have he := (P.shockExcess_mono_of_same_strength h_out_sh.1 h_out_sh.2.2.1 h_in_sh.1
      h_in_sh.2.2.1 hpl hsh).2 hconc
    simp only [behindPressure_zero] at he
    rw [abs_of_pos hpos, abs_of_pos (by linarith)]; linarith

/-- Sharp crossing theorem (strict, backward simple wave crossing forward shock): under
$c''(p) < 0$ on $(0, \infty)$, a non-trivial backward simple wave crossing a forward shock
strictly increases in absolute strength. -/
theorem backwardSimpleWave_crossing_forwardShock_abs_strength_lt
    {w_l w_m w_r w_mn : EuclideanSpace ℝ (Fin 2)}
    (hconc : ∀ p > 0, deriv (deriv P.impedance) p < 0)
    (h_in_sh : P.IsShockWave 1 w_l w_m) (h_in_s : P.IsSimpleWave 0 w_m w_r)
    (h_out_s : P.IsSimpleWave 0 w_l w_mn) (h_out_sh : P.IsShockWave 1 w_mn w_r)
    (hne : P.waveStrength 0 w_m w_r ≠ 0) :
    |P.waveStrength 0 w_m w_r| < |P.waveStrength 0 w_l w_mn| := by
  simpa using P.forwardSimpleWave_crossing_backwardShock_abs_strength_lt hconc
    ((P.isSimpleWave_reflectVel 0 w_m w_r).mpr h_in_s)
    ((P.isShockWave_reflectVel 1 w_l w_m).mpr h_in_sh)
    ((P.isShockWave_reflectVel 1 w_mn w_r).mpr h_out_sh)
    ((P.isSimpleWave_reflectVel 0 w_l w_mn).mpr h_out_s)
    (by simpa using hne)

/-- Weak crossing theorem (forward simple wave crossing backward shock): under $c''(p) \le 0$ on
$(0, \infty)$ (including isothermal $\gamma = 1$), a forward simple wave crossing a backward shock
has non-decreasing absolute strength. -/
theorem forwardSimpleWave_crossing_backwardShock_abs_strength_le
    {w_l w_m w_r w_mn : EuclideanSpace ℝ (Fin 2)}
    (hconc : ∀ p > 0, deriv (deriv P.impedance) p ≤ 0)
    (h_in_s : P.IsSimpleWave 1 w_l w_m) (h_in_sh : P.IsShockWave 0 w_m w_r)
    (h_out_sh : P.IsShockWave 0 w_l w_mn) (h_out_s : P.IsSimpleWave 1 w_mn w_r) :
    |P.waveStrength 1 w_l w_m| ≤ |P.waveStrength 1 w_mn w_r| := by
  have hsh := P.crossing_simpleWave_strength_eq_left (k := 0) h_in_s h_out_s
  rw [P.waveStrength_of_isShockWave h_out_sh, P.waveStrength_of_isShockWave h_in_sh, neg_inj] at hsh
  simp only [aheadPressure_zero, behindPressure_zero] at hsh
  have hdiff : 2 * (P.waveStrength 1 w_mn w_r - P.waveStrength 1 w_l w_m) =
      P.shockExcess (w_l 0) (w_mn 0) - P.shockExcess (w_m 0) (w_r 0) := by
    rw [P.waveStrength_eq_riemannInv_sub, P.waveStrength_eq_riemannInv_sub]
    have h1 := P.riemannInv_sub_of_isShockWave h_in_sh
    have h2 := P.riemannInv_sub_of_isShockWave h_out_sh
    simp only [sub_self, aheadPressure_zero, behindPressure_zero] at h1 h2 ⊢; linarith
  have hζ := P.waveStrength_of_isSimpleWave h_in_s
  simp only [aheadPressure_one, behindPressure_one] at hζ
  rcases lt_trichotomy (P.waveStrength 1 w_l w_m) 0 with hneg | hzero | hpos
  · have hpm := (P.strictMonoOn_riemannCoord.lt_iff_lt h_in_s.2.1 h_in_s.1).mp (by linarith)
    have he := (P.shockExcess_mono_of_same_strength h_in_sh.1 h_in_sh.2.2.1 h_out_sh.1
      h_out_sh.2.2.1 hpm hsh.symm).1 hconc
    simp only [behindPressure_zero] at he
    rw [abs_of_neg hneg, abs_of_neg (by linarith)]; linarith
  · rw [hzero, abs_zero]; exact abs_nonneg _
  · have hpl := (P.strictMonoOn_riemannCoord.lt_iff_lt h_in_s.1 h_in_s.2.1).mp (by linarith)
    have he := (P.shockExcess_mono_of_same_strength h_out_sh.1 h_out_sh.2.2.1 h_in_sh.1
      h_in_sh.2.2.1 hpl hsh).1 hconc
    simp only [behindPressure_zero] at he
    rw [abs_of_pos hpos, abs_of_pos (by linarith)]; linarith

/-- Weak crossing theorem (backward simple wave crossing forward shock): under $c''(p) \le 0$ on
$(0, \infty)$, a backward simple wave crossing a forward shock has non-decreasing absolute
strength. -/
theorem backwardSimpleWave_crossing_forwardShock_abs_strength_le
    {w_l w_m w_r w_mn : EuclideanSpace ℝ (Fin 2)}
    (hconc : ∀ p > 0, deriv (deriv P.impedance) p ≤ 0)
    (h_in_sh : P.IsShockWave 1 w_l w_m) (h_in_s : P.IsSimpleWave 0 w_m w_r)
    (h_out_s : P.IsSimpleWave 0 w_l w_mn) (h_out_sh : P.IsShockWave 1 w_mn w_r) :
    |P.waveStrength 0 w_m w_r| ≤ |P.waveStrength 0 w_l w_mn| := by
  simpa using P.forwardSimpleWave_crossing_backwardShock_abs_strength_le hconc
    ((P.isSimpleWave_reflectVel 0 w_m w_r).mpr h_in_s)
    ((P.isShockWave_reflectVel 1 w_l w_m).mpr h_in_sh)
    ((P.isShockWave_reflectVel 1 w_mn w_r).mpr h_out_sh)
    ((P.isSimpleWave_reflectVel 0 w_l w_mn).mpr h_out_s)

/-! ### Same-Family Merging and Compression-Collapse Interactions -/

/-- Linear combination of wave strengths on same-family merge (forward merge `k = 1`, reflected
backward simple wave on left; and backward merge `k = 0`, reflected forward simple wave on
right). -/
theorem merge_waveStrength_eq_add {w₁ w₂ w₃ w_m : EuclideanSpace ℝ (Fin 2)} :
    (P.IsSimpleWave 0 w₁ w_m →
      P.waveStrength 1 w_m w₃ = P.waveStrength 1 w₁ w₂ + P.waveStrength 1 w₂ w₃) ∧
    (P.IsSimpleWave 1 w_m w₃ →
      P.waveStrength 0 w₁ w_m = P.waveStrength 0 w₁ w₂ + P.waveStrength 0 w₂ w₃) := by
  constructor <;> intro hs
  · have hr := ((P.isSimpleWave_iff_riemannInv_eq 0 w₁ w_m).mp hs).2.2
    simp only [waveStrength_eq_riemannInv_sub, sub_self]; linarith
  · have hr := ((P.isSimpleWave_iff_riemannInv_eq 1 w_m w₃).mp hs).2.2
    simp only [waveStrength_eq_riemannInv_sub, sub_zero]; linarith

/-- Preservation of signed wave strength when a compression collapses with an opposite simple
wave reflection. -/
theorem collapse_waveStrength_eq {w₁ w₂ w_m : EuclideanSpace ℝ (Fin 2)} :
    (P.IsSimpleWave 0 w₁ w_m → P.waveStrength 1 w_m w₂ = P.waveStrength 1 w₁ w₂) ∧
    (P.IsSimpleWave 1 w_m w₂ → P.waveStrength 0 w₁ w_m = P.waveStrength 0 w₁ w₂) := by
  constructor <;> intro hs
  · have hr := ((P.isSimpleWave_iff_riemannInv_eq 0 w₁ w_m).mp hs).2.2
    simp only [waveStrength_eq_riemannInv_sub, sub_self]; linarith
  · have hr := ((P.isSimpleWave_iff_riemannInv_eq 1 w_m w₂).mp hs).2.2
    simp only [waveStrength_eq_riemannInv_sub, sub_zero]; linarith

/-- Collapse of a compression reflects a strict opposite rarefaction ($\zeta_{\mathrm{refl}} > 0$)
for both forward and backward families. -/
theorem collapse_reflected_waveStrength_pos {w₁ w₂ w_m : EuclideanSpace ℝ (Fin 2)} :
    (P.IsSimpleWave 1 w₁ w₂ → P.IsSimpleWave 0 w₁ w_m → P.IsShockWave 1 w_m w₂ →
      0 < P.waveStrength 0 w₁ w_m) ∧
    (P.IsSimpleWave 0 w₁ w₂ → P.IsShockWave 0 w₁ w_m → P.IsSimpleWave 1 w_m w₂ →
      0 < P.waveStrength 1 w_m w₂) := by
  constructor
  · intro h12 _ hm2
    have hr1 := ((P.isSimpleWave_iff_riemannInv_eq 1 w₁ w₂).mp h12).2.2
    have hsh := P.riemannInv_sub_of_isShockWave hm2
    have hpos := P.shockExcess_pos hm2.2.1 hm2.2.2.1
    rw [P.waveStrength_eq_riemannInv_sub]
    simp only [sub_zero, aheadPressure_one, behindPressure_one] at hsh hpos ⊢; linarith
  · intro h12 h1m _
    have hr1 := ((P.isSimpleWave_iff_riemannInv_eq 0 w₁ w₂).mp h12).2.2
    have hsh := P.riemannInv_sub_of_isShockWave h1m
    have hpos := P.shockExcess_pos h1m.1 h1m.2.2.1
    rw [P.waveStrength_eq_riemannInv_sub]
    simp only [sub_self, aheadPressure_zero, behindPressure_zero] at hsh hpos ⊢; linarith

/-- Merging two compressive forward waves reflects a strict backward rarefaction
($\zeta_{\mathrm{refl}} > 0$). -/
theorem merge_compressive_reflected_waveStrength_pos {w₁ w₂ w₃ w_m : EuclideanSpace ℝ (Fin 2)}
    (hw12 : P.IsIsentropicWave 1 w₁ w₂) (hw23 : P.IsIsentropicWave 1 w₂ w₃)
    (hcomp1 : P.waveStrength 1 w₁ w₂ < 0) (hcomp2 : P.waveStrength 1 w₂ w₃ < 0)
    (h_refl : P.IsSimpleWave 0 w₁ w_m) (h_trans : P.IsShockWave 1 w_m w₃) :
    0 < P.waveStrength 0 w₁ w_m := by
  have hcomp_bd {a b : EuclideanSpace ℝ (Fin 2)} (hw : P.IsIsentropicWave 1 a b)
      (hc : P.waveStrength 1 a b < 0) : a 1 - b 1 ≤ P.shockVelJump (b 0) (a 0) ∧ b 0 < a 0 := by
    rcases hw with hs | hsh
    · have hlt := (P.strictMonoOn_riemannCoord.lt_iff_lt hs.2.1 hs.1).mp (by
        have := P.waveStrength_of_isSimpleWave hs
        simp only [aheadPressure_one, behindPressure_one] at this; linarith)
      have he := P.shockExcess_pos hs.2.1 hlt; have hu := hs.2.2
      simp only [aheadPressure_one, behindPressure_one, shockExcess_def] at hu he
      exact ⟨by linarith, hlt⟩
    · have hu := hsh.2.2.2; simp only [aheadPressure_one, behindPressure_one] at hu
      exact ⟨by linarith, hsh.2.2.1⟩
  have ⟨h1a, h1b⟩ := hcomp_bd hw12 hcomp1; have ⟨h2a, h2b⟩ := hcomp_bd hw23 hcomp2
  have h31 := h2b.trans h1b; have hadd := P.shockVelJump_add_lt h_trans.2.1 h2b h1b
  have hu_m := h_refl.2.2; have hu_t := h_trans.2.2.2
  simp only [aheadPressure_zero, behindPressure_zero] at hu_m
  simp only [aheadPressure_one, behindPressure_one] at hu_t
  have hS : P.shockStrengthMag (w₃ 0) (w_m 0) < P.shockStrengthMag (w₃ 0) (w₁ 0) := by
    simp only [shockStrengthMag_def]; linarith
  have hpm := ((P.strictMonoOn_shockStrengthMag_right h_trans.2.1).lt_iff_lt
    h_trans.2.2.1.le h31.le).mp hS
  rw [P.waveStrength_of_isSimpleWave h_refl]; simp only [aheadPressure_zero, behindPressure_zero]
  exact sub_pos.mpr (P.strictMonoOn_riemannCoord h_refl.2.1 h_refl.1 hpm)

/-- Merging two compressive backward waves reflects a strict forward rarefaction
($\zeta_{\mathrm{refl}} > 0$). -/
theorem backward_merge_compressive_reflected_waveStrength_pos
    {w₁ w₂ w₃ w_m : EuclideanSpace ℝ (Fin 2)}
    (hw12 : P.IsIsentropicWave 0 w₁ w₂) (hw23 : P.IsIsentropicWave 0 w₂ w₃)
    (hcomp1 : P.waveStrength 0 w₁ w₂ < 0) (hcomp2 : P.waveStrength 0 w₂ w₃ < 0)
    (h_trans : P.IsShockWave 0 w₁ w_m) (h_refl : P.IsSimpleWave 1 w_m w₃) :
    0 < P.waveStrength 1 w_m w₃ := by
  simpa using P.merge_compressive_reflected_waveStrength_pos
    ((P.isIsentropicWave_reflectVel 0 w₂ w₃).mpr hw23)
    ((P.isIsentropicWave_reflectVel 0 w₁ w₂).mpr hw12)
    (by simpa using hcomp2) (by simpa using hcomp1)
    ((P.isSimpleWave_reflectVel 1 w_m w₃).mpr h_refl)
    ((P.isShockWave_reflectVel 0 w₁ w_m).mpr h_trans)

/-- Merging a forward shock and a non-trivial forward rarefaction reflects a strict backward
compression ($\zeta_{\mathrm{refl}} < 0$), in either incident order and whether the transmitted
wave is a shock or a simple wave. -/
theorem merge_rarefaction_reflected_waveStrength_neg {w₁ w₂ w₃ w_m : EuclideanSpace ℝ (Fin 2)}
    (h_refl : P.IsSimpleWave 0 w₁ w_m) (h_trans : P.IsIsentropicWave 1 w_m w₃) :
    (P.IsShockWave 1 w₁ w₂ → P.IsSimpleWave 1 w₂ w₃ → 0 < P.waveStrength 1 w₂ w₃ →
      P.waveStrength 0 w₁ w_m < 0) ∧
    (P.IsSimpleWave 1 w₁ w₂ → 0 < P.waveStrength 1 w₁ w₂ → P.IsShockWave 1 w₂ w₃ →
      P.waveStrength 0 w₁ w_m < 0) := by
  have hu_r := h_refl.2.2; simp only [aheadPressure_zero, behindPressure_zero] at hu_r
  constructor
  · intro hsh hsr hr_pos
    have hu_s := hsh.2.2.2; have hu_sr := hsr.2.2
    simp only [aheadPressure_one, behindPressure_one] at hu_s hu_sr
    have hp23 := (P.strictMonoOn_riemannCoord.lt_iff_lt hsr.1 hsr.2.1).mp (by
      have := P.waveStrength_of_isSimpleWave hsr
      simp only [aheadPressure_one, behindPressure_one] at this; linarith)
    rw [P.waveStrength_of_isSimpleWave h_refl]; simp only [aheadPressure_zero, behindPressure_zero]
    rcases h_trans with hts | htsh
    · have hu_t := hts.2.2; simp only [aheadPressure_one, behindPressure_one] at hu_t
      have he := P.shockExcess_pos hsh.2.1 hsh.2.2.1
      simp only [shockExcess_def, behindPressure_one] at he; linarith
    · have hu_t := htsh.2.2.2; simp only [aheadPressure_one, behindPressure_one] at hu_t
      rcases le_or_gt (w₁ 0) (w₃ 0) with h13 | h31
      · exact sub_neg.mpr (P.strictMonoOn_riemannCoord h_refl.1 h_refl.2.1
          (h13.trans_lt htsh.2.2.1))
      · have hanti := P.strictAntiOn_shockVelJump_add_riemannCoord_left
          ⟨hsh.2.1, hsh.2.2.1.le⟩ ⟨hsr.2.1, h31.le⟩ hp23
        simp only [behindPressure_one] at hanti
        have hS : P.shockStrengthMag (w₃ 0) (w₁ 0) < P.shockStrengthMag (w₃ 0) (w_m 0) := by
          simp only [shockStrengthMag_def]; linarith
        exact sub_neg.mpr (P.strictMonoOn_riemannCoord h_refl.1 h_refl.2.1
          (((P.strictMonoOn_shockStrengthMag_right hsr.2.1).lt_iff_lt
            h31.le htsh.2.2.1.le).mp hS))
  · intro hsr hr_pos hsh
    have hu_s := hsh.2.2.2; have hu_sr := hsr.2.2
    simp only [aheadPressure_one, behindPressure_one] at hu_s hu_sr
    have hp12 := (P.strictMonoOn_riemannCoord.lt_iff_lt hsr.1 hsr.2.1).mp (by
      have := P.waveStrength_of_isSimpleWave hsr
      simp only [aheadPressure_one, behindPressure_one] at this; linarith)
    rw [P.waveStrength_of_isSimpleWave h_refl]; simp only [aheadPressure_zero, behindPressure_zero]
    rcases h_trans with hts | htsh
    · have hu_t := hts.2.2; simp only [aheadPressure_one, behindPressure_one] at hu_t
      have he := P.shockExcess_pos hsh.2.1 hsh.2.2.1
      simp only [shockExcess_def, behindPressure_one] at he; linarith
    · have hu_t := htsh.2.2.2; simp only [aheadPressure_one, behindPressure_one] at hu_t
      rcases le_or_gt (w₁ 0) (w₃ 0) with h13 | h31
      · exact sub_neg.mpr (P.strictMonoOn_riemannCoord h_refl.1 h_refl.2.1
          (h13.trans_lt htsh.2.2.1))
      · have hmono := P.strictMonoOn_shockExcess_right hsh.2.1 h31.le hsh.2.2.1.le hp12
        simp only [shockExcess_def, behindPressure_one] at hmono
        have hS : P.shockStrengthMag (w₃ 0) (w₁ 0) < P.shockStrengthMag (w₃ 0) (w_m 0) := by
          simp only [shockStrengthMag_def]; linarith
        exact sub_neg.mpr (P.strictMonoOn_riemannCoord h_refl.1 h_refl.2.1
          (((P.strictMonoOn_shockStrengthMag_right hsh.2.1).lt_iff_lt
            h31.le htsh.2.2.1.le).mp hS))

/-- Merging a backward shock and a non-trivial backward rarefaction reflects a strict forward
compression ($\zeta_{\mathrm{refl}} < 0$), in either incident order. -/
theorem backward_merge_rarefaction_reflected_waveStrength_neg
    {w₁ w₂ w₃ w_m : EuclideanSpace ℝ (Fin 2)}
    (h_trans : P.IsIsentropicWave 0 w₁ w_m) (h_refl : P.IsSimpleWave 1 w_m w₃) :
    (P.IsShockWave 0 w₁ w₂ → P.IsSimpleWave 0 w₂ w₃ → 0 < P.waveStrength 0 w₂ w₃ →
      P.waveStrength 1 w_m w₃ < 0) ∧
    (P.IsSimpleWave 0 w₁ w₂ → 0 < P.waveStrength 0 w₁ w₂ → P.IsShockWave 0 w₂ w₃ →
      P.waveStrength 1 w_m w₃ < 0) := by
  have h := P.merge_rarefaction_reflected_waveStrength_neg (w₂ := reflectVel w₂)
    ((P.isSimpleWave_reflectVel 1 w_m w₃).mpr h_refl)
    ((P.isIsentropicWave_reflectVel 0 w₁ w_m).mpr h_trans)
  exact ⟨fun hsh hsr hp ↦ by
      simpa using h.2 ((P.isSimpleWave_reflectVel 0 w₂ w₃).mpr hsr) (by simpa using hp)
        ((P.isShockWave_reflectVel 0 w₁ w₂).mpr hsh),
    fun hsr hp hsh ↦ by
      simpa using h.1 ((P.isShockWave_reflectVel 0 w₂ w₃).mpr hsh)
        ((P.isSimpleWave_reflectVel 0 w₁ w₂).mpr hsr) (by simpa using hp)⟩

/-! ### Monotonicity of Reflected Wave Strengths -/

/-- Strict monotonicity of the reflected rarefaction strength under compression collapse: for a
fixed ahead state `w₂`, a stronger (more negative) collapsed forward compression reflects a
strictly stronger backward rarefaction. -/
theorem collapse_reflected_waveStrength_strictAnti
    {w₁ w₁' w₂ w_m w_m' : EuclideanSpace ℝ (Fin 2)}
    (hs : P.IsSimpleWave 1 w₁ w₂) (hs' : P.IsSimpleWave 1 w₁' w₂)
    (hr : P.IsSimpleWave 0 w₁ w_m) (ht : P.IsShockWave 1 w_m w₂)
    (hr' : P.IsSimpleWave 0 w₁' w_m') (ht' : P.IsShockWave 1 w_m' w₂)
    (hstr : P.waveStrength 1 w₁ w₂ < P.waveStrength 1 w₁' w₂) :
    P.waveStrength 0 w₁' w_m' < P.waveStrength 0 w₁ w_m := by
  have heq := (P.collapse_waveStrength_eq (w₁ := w₁) (w₂ := w₂) (w_m := w_m)).1 hr
  have heq' := (P.collapse_waveStrength_eq (w₁ := w₁') (w₂ := w₂) (w_m := w_m')).1 hr'
  rw [P.waveStrength_of_isShockWave ht] at heq; rw [P.waveStrength_of_isShockWave ht'] at heq'
  have hS : P.shockStrengthMag (w₂ 0) (w_m' 0) < P.shockStrengthMag (w₂ 0) (w_m 0) := by
    simp only [aheadPressure_one, behindPressure_one] at heq heq'; linarith
  have hpm := ((P.strictMonoOn_shockStrengthMag_right ht.2.1).lt_iff_lt
    ht'.2.2.1.le ht.2.2.1.le).mp hS
  have he := P.strictMonoOn_shockExcess_right ht.2.1 ht'.2.2.1.le ht.2.2.1.le hpm
  have hrefl {a m : EuclideanSpace ℝ (Fin 2)} (hsa : P.IsSimpleWave 1 a w₂)
      (htm : P.IsShockWave 1 m w₂) :
      2 * P.waveStrength 0 a m = P.shockExcess (w₂ 0) (m 0) := by
    rw [P.waveStrength_eq_riemannInv_sub]; simp only [sub_zero]
    have h1 := ((P.isSimpleWave_iff_riemannInv_eq 1 a w₂).mp hsa).2.2
    have h2 := P.riemannInv_sub_of_isShockWave htm
    simp only [aheadPressure_one, behindPressure_one] at h2; linarith
  simp only [behindPressure_one] at he
  linarith [hrefl hs ht, hrefl hs' ht']

/-- Strict monotonicity of the reflected forward rarefaction strength under backward compression
collapse for a fixed ahead state `w₁`. -/
theorem backward_collapse_reflected_waveStrength_strictAnti
    {w₁ w₂ w₂' w_m w_m' : EuclideanSpace ℝ (Fin 2)}
    (hs : P.IsSimpleWave 0 w₁ w₂) (hs' : P.IsSimpleWave 0 w₁ w₂')
    (ht : P.IsShockWave 0 w₁ w_m) (hr : P.IsSimpleWave 1 w_m w₂)
    (ht' : P.IsShockWave 0 w₁ w_m') (hr' : P.IsSimpleWave 1 w_m' w₂')
    (hstr : P.waveStrength 0 w₁ w₂ < P.waveStrength 0 w₁ w₂') :
    P.waveStrength 1 w_m' w₂' < P.waveStrength 1 w_m w₂ := by
  simpa using P.collapse_reflected_waveStrength_strictAnti
    ((P.isSimpleWave_reflectVel 0 w₁ w₂).mpr hs)
    ((P.isSimpleWave_reflectVel 0 w₁ w₂').mpr hs')
    ((P.isSimpleWave_reflectVel 1 w_m w₂).mpr hr)
    ((P.isShockWave_reflectVel 0 w₁ w_m).mpr ht)
    ((P.isSimpleWave_reflectVel 1 w_m' w₂').mpr hr')
    ((P.isShockWave_reflectVel 0 w₁ w_m').mpr ht')
    (by simpa using hstr)

/-- Strict monotonicity of the reflected simple wave strength for a fixed forward shock `(w₁, w₂)`
merging with a forward simple wave `(w₂, w₃)` throughout the shock-transmission / exact-cancellation
regime $\zeta_s + \zeta \le 0$. -/
theorem merge_simpleWave_reflected_strictAnti_on_subcancellation
    {w₁ w₂ w₃ w₃' w_m w_m' : EuclideanSpace ℝ (Fin 2)}
    (hsh : P.IsShockWave 1 w₁ w₂)
    (hs : P.IsSimpleWave 1 w₂ w₃) (hs' : P.IsSimpleWave 1 w₂ w₃')
    (hr : P.IsSimpleWave 0 w₁ w_m) (ht : P.IsShockWave 1 w_m w₃)
    (hr' : P.IsSimpleWave 0 w₁ w_m') (ht' : P.IsIsentropicWave 1 w_m' w₃')
    (hstr : P.waveStrength 1 w₂ w₃ < P.waveStrength 1 w₂ w₃') :
    P.waveStrength 0 w₁ w_m' < P.waveStrength 0 w₁ w_m := by
  have hp3 := (P.strictMonoOn_riemannCoord.lt_iff_lt hs.2.1 hs'.2.1).mp (by
    have h1 := P.waveStrength_of_isSimpleWave hs; have h2 := P.waveStrength_of_isSimpleWave hs'
    simp only [aheadPressure_one, behindPressure_one] at h1 h2; linarith)
  rw [P.waveStrength_of_isSimpleWave hr, P.waveStrength_of_isSimpleWave hr']
  simp only [aheadPressure_zero, behindPressure_zero]
  have h1 := hsh.2.2.2; have h2 := hs.2.2; have h2' := hs'.2.2; have h4 := ht.2.2.2
  have h3 := hr.2.2; have h3' := hr'.2.2
  simp only [aheadPressure_one, behindPressure_one] at h1 h2 h2' h4
  simp only [aheadPressure_zero, behindPressure_zero] at h3 h3'
  rcases ht' with hts' | htsh'
  · have h4' := hts'.2.2; simp only [aheadPressure_one, behindPressure_one] at h4'
    have he := P.shockExcess_pos ht.2.1 ht.2.2.1
    simp only [shockExcess_def, behindPressure_one] at he; linarith
  · have h4' := htsh'.2.2.2; simp only [aheadPressure_one, behindPressure_one] at h4'
    rcases le_or_gt (w_m 0) (w₃' 0) with hm3' | h3'm
    · exact sub_lt_sub_left (P.strictMonoOn_riemannCoord hr.2.1 hr'.2.1
        (hm3'.trans_lt htsh'.2.2.1)) _
    · have hanti := P.strictAntiOn_shockVelJump_add_riemannCoord_left
        ⟨hs.2.1, ht.2.2.1.le⟩ ⟨hs'.2.1, h3'm.le⟩ hp3
      simp only [behindPressure_one] at hanti
      have hS : P.shockStrengthMag (w₃' 0) (w_m 0) < P.shockStrengthMag (w₃' 0) (w_m' 0) := by
        simp only [shockStrengthMag_def]; linarith
      exact sub_lt_sub_left (P.strictMonoOn_riemannCoord hr.2.1 hr'.2.1
        (((P.strictMonoOn_shockStrengthMag_right hs'.2.1).lt_iff_lt
          h3'm.le htsh'.2.2.1.le).mp hS)) _

/-- Strict monotonicity of the reflected forward simple wave strength for a fixed backward shock
`(w₂, w₃)` merging with a backward simple wave `(w₁, w₂)` in the shock-transmission regime. -/
theorem backward_merge_simpleWave_reflected_strictAnti_on_subcancellation
    {w₁ w₁' w₂ w₃ w_m w_m' : EuclideanSpace ℝ (Fin 2)}
    (hs : P.IsSimpleWave 0 w₁ w₂) (hs' : P.IsSimpleWave 0 w₁' w₂)
    (hsh : P.IsShockWave 0 w₂ w₃)
    (ht : P.IsShockWave 0 w₁ w_m) (hr : P.IsSimpleWave 1 w_m w₃)
    (ht' : P.IsIsentropicWave 0 w₁' w_m') (hr' : P.IsSimpleWave 1 w_m' w₃)
    (hstr : P.waveStrength 0 w₁ w₂ < P.waveStrength 0 w₁' w₂) :
    P.waveStrength 1 w_m' w₃ < P.waveStrength 1 w_m w₃ := by
  simpa using P.merge_simpleWave_reflected_strictAnti_on_subcancellation
    ((P.isShockWave_reflectVel 0 w₂ w₃).mpr hsh)
    ((P.isSimpleWave_reflectVel 0 w₁ w₂).mpr hs)
    ((P.isSimpleWave_reflectVel 0 w₁' w₂).mpr hs')
    ((P.isSimpleWave_reflectVel 1 w_m w₃).mpr hr)
    ((P.isShockWave_reflectVel 0 w₁ w_m).mpr ht)
    ((P.isSimpleWave_reflectVel 1 w_m' w₃).mpr hr')
    ((P.isIsentropicWave_reflectVel 0 w₁' w_m').mpr ht')
    (by simpa using hstr)

/-- Global non-increasing monotonicity of the reflected simple wave strength for a fixed forward
shock `(w₁, w₂)` merging with any forward simple wave `(w₂, w₃)` into physical elementary outgoing
waves (strictly decreasing for $\zeta_s + \zeta \le 0$ and constant for $\zeta_s + \zeta \ge 0$). -/
theorem merge_simpleWave_reflected_antitone
    {w₁ w₂ w₃ w₃' w_m w_m' : EuclideanSpace ℝ (Fin 2)}
    (hsh : P.IsShockWave 1 w₁ w₂)
    (hs : P.IsSimpleWave 1 w₂ w₃) (hs' : P.IsSimpleWave 1 w₂ w₃')
    (hr : P.IsSimpleWave 0 w₁ w_m) (ht : P.IsElementaryWave 1 w_m w₃)
    (hr' : P.IsSimpleWave 0 w₁ w_m') (ht' : P.IsElementaryWave 1 w_m' w₃')
    (hstr : P.waveStrength 1 w₂ w₃ ≤ P.waveStrength 1 w₂ w₃') :
    P.waveStrength 0 w₁ w_m' ≤ P.waveStrength 0 w₁ w_m := by
  have ht'_w : P.IsIsentropicWave 1 w_m' w₃' := ht'.elim Or.inr fun h ↦ Or.inl h.1
  rcases ht with htsh | ⟨hts, hts_nonneg⟩
  · rcases eq_or_lt_of_le hstr with heq | hlt
    · have hp3 : w₃' 0 = w₃ 0 := P.strictMonoOn_riemannCoord.injOn hs'.2.1 hs.2.1 (by
        have h1 := P.waveStrength_of_isSimpleWave hs; have h2 := P.waveStrength_of_isSimpleWave hs'
        simp only [aheadPressure_one, behindPressure_one] at h1 h2; linarith)
      have h1 := hsh.2.2.2; have h2 := hs.2.2; have h2' := hs'.2.2; have h4 := htsh.2.2.2
      have h3 := hr.2.2; have h3' := hr'.2.2
      simp only [aheadPressure_one, behindPressure_one] at h1 h2 h2' h4
      simp only [aheadPressure_zero, behindPressure_zero] at h3 h3'
      rcases ht'_w with hts' | htsh'
      · have h4' := hts'.2.2; simp only [aheadPressure_one, behindPressure_one] at h4'
        rw [P.waveStrength_of_isSimpleWave hr, P.waveStrength_of_isSimpleWave hr']
        simp only [aheadPressure_zero, behindPressure_zero]
        have he := P.shockExcess_pos htsh.2.1 htsh.2.2.1
        simp only [shockExcess_def, behindPressure_one] at he; linarith
      · have h4' := htsh'.2.2.2; simp only [aheadPressure_one, behindPressure_one] at h4'
        have hSeq : P.shockStrengthMag (w₃ 0) (w_m' 0) = P.shockStrengthMag (w₃ 0) (w_m 0) := by
          simp only [shockStrengthMag_def]; rw [hp3] at h2' h4'; linarith
        have hpm := (P.strictMonoOn_shockStrengthMag_right hs.2.1).injOn
          (hp3 ▸ htsh'.2.2.1.le) htsh.2.2.1.le hSeq
        rw [P.waveStrength_of_isSimpleWave hr, P.waveStrength_of_isSimpleWave hr']
        simp only [aheadPressure_zero, behindPressure_zero, hpm]; exact le_rfl
    · exact (P.merge_simpleWave_reflected_strictAnti_on_subcancellation
        hsh hs hs' hr htsh hr' ht'_w hlt).le
  · have hlin := (P.merge_waveStrength_eq_add (w₁ := w₁) (w₂ := w₂) (w₃ := w₃) (w_m := w_m)).1 hr
    have hlin' :=
      (P.merge_waveStrength_eq_add (w₁ := w₁) (w₂ := w₂) (w₃ := w₃') (w_m := w_m')).1 hr'
    rcases ht' with htsh' | ⟨hts', _⟩
    · exfalso; linarith [P.waveStrength_neg_of_isShockWave htsh']
    · have h1 := hsh.2.2.2; have h2 := hs.2.2; have h2' := hs'.2.2
      have h3 := hr.2.2; have h3' := hr'.2.2; have h4 := hts.2.2; have h4' := hts'.2.2
      simp only [aheadPressure_one, behindPressure_one] at h1 h2 h2' h4 h4'
      simp only [aheadPressure_zero, behindPressure_zero] at h3 h3'
      rw [P.waveStrength_of_isSimpleWave hr, P.waveStrength_of_isSimpleWave hr']
      simp only [aheadPressure_zero, behindPressure_zero]; linarith

/-- Global non-increasing monotonicity of the reflected forward simple wave strength for a fixed
backward shock `(w₂, w₃)` merging with any backward simple wave `(w₁, w₂)` into physical
elementary outgoing waves. -/
theorem backward_merge_simpleWave_reflected_antitone
    {w₁ w₁' w₂ w₃ w_m w_m' : EuclideanSpace ℝ (Fin 2)}
    (hs : P.IsSimpleWave 0 w₁ w₂) (hs' : P.IsSimpleWave 0 w₁' w₂)
    (hsh : P.IsShockWave 0 w₂ w₃)
    (ht : P.IsElementaryWave 0 w₁ w_m) (hr : P.IsSimpleWave 1 w_m w₃)
    (ht' : P.IsElementaryWave 0 w₁' w_m') (hr' : P.IsSimpleWave 1 w_m' w₃)
    (hstr : P.waveStrength 0 w₁ w₂ ≤ P.waveStrength 0 w₁' w₂) :
    P.waveStrength 1 w_m' w₃ ≤ P.waveStrength 1 w_m w₃ := by
  simpa using P.merge_simpleWave_reflected_antitone
    ((P.isShockWave_reflectVel 0 w₂ w₃).mpr hsh)
    ((P.isSimpleWave_reflectVel 0 w₁ w₂).mpr hs)
    ((P.isSimpleWave_reflectVel 0 w₁' w₂).mpr hs')
    ((P.isSimpleWave_reflectVel 1 w_m w₃).mpr hr)
    ((P.isElementaryWave_reflectVel 0 w₁ w_m).mpr ht)
    ((P.isSimpleWave_reflectVel 1 w_m' w₃).mpr hr')
    ((P.isElementaryWave_reflectVel 0 w₁' w_m').mpr ht')
    (by simpa using hstr)

/-- Strict monotonicity of the reflected rarefaction strength for a fixed forward shock `(w₁, w₂)`
merging with a second forward shock `(w₂, w₃)`: a stronger (more negative) merging shock reflects
a strictly stronger backward rarefaction. -/
theorem merge_shockWave_reflected_strictAnti
    {w₁ w₂ w₃ w₃' w_m w_m' : EuclideanSpace ℝ (Fin 2)}
    (hsh : P.IsShockWave 1 w₁ w₂)
    (hs : P.IsShockWave 1 w₂ w₃) (hs' : P.IsShockWave 1 w₂ w₃')
    (hr : P.IsSimpleWave 0 w₁ w_m) (ht : P.IsShockWave 1 w_m w₃)
    (hr' : P.IsSimpleWave 0 w₁ w_m') (ht' : P.IsShockWave 1 w_m' w₃')
    (hstr : P.waveStrength 1 w₂ w₃ < P.waveStrength 1 w₂ w₃') :
    P.waveStrength 0 w₁ w_m' < P.waveStrength 0 w₁ w_m := by
  have hS3 : P.shockStrengthMag (w₃' 0) (w₂ 0) < P.shockStrengthMag (w₃ 0) (w₂ 0) := by
    have h1 := P.waveStrength_of_isShockWave hs; have h2 := P.waveStrength_of_isShockWave hs'
    simp only [aheadPressure_one, behindPressure_one] at h1 h2; linarith
  have hp3 : w₃ 0 < w₃' 0 := (P.strictAntiOn_shockStrengthMag_left.lt_iff_gt
    ⟨hs'.2.1, hs'.2.2.1.le⟩ ⟨hs.2.1, hs.2.2.1.le⟩).mp hS3
  have h1 := hsh.2.2.2; have h2 := hs.2.2.2; have h2' := hs'.2.2.2
  have h3 := hr.2.2; have h3' := hr'.2.2; have h4 := ht.2.2.2; have h4' := ht'.2.2.2
  simp only [aheadPressure_one, behindPressure_one] at h1 h2 h2' h4 h4'
  simp only [aheadPressure_zero, behindPressure_zero] at h3 h3'
  have hpm_gt : w₂ 0 < w_m 0 := by
    have hS : P.shockStrengthMag (w₃ 0) (w₂ 0) < P.shockStrengthMag (w₃ 0) (w_m 0) := by
      have hlt1 := P.shockExcess_pos hsh.2.1 hsh.2.2.1
      have hlt2 := P.strictMonoOn_riemannCoord hsh.2.1 hsh.1 hsh.2.2.1
      simp only [shockStrengthMag_def, shockExcess_def, behindPressure_one] at *
      linarith
    exact ((P.strictMonoOn_shockStrengthMag_right hs.2.1).lt_iff_lt hs.2.2.1.le ht.2.2.1.le).mp hS
  have hsub := P.shockVelJump_submodular hs.2.1 hp3 hs'.2.2.1 hpm_gt
  simp only [behindPressure_one] at hsub
  have hS : P.shockStrengthMag (w₃' 0) (w_m 0) < P.shockStrengthMag (w₃' 0) (w_m' 0) := by
    simp only [shockStrengthMag_def]; linarith
  have hpm := ((P.strictMonoOn_shockStrengthMag_right hs'.2.1).lt_iff_lt
    (hs'.2.2.1.trans hpm_gt).le ht'.2.2.1.le).mp hS
  rw [P.waveStrength_of_isSimpleWave hr, P.waveStrength_of_isSimpleWave hr']
  simp only [aheadPressure_zero, behindPressure_zero]
  exact sub_lt_sub_left (P.strictMonoOn_riemannCoord hr.2.1 hr'.2.1 hpm) _

/-- Strict monotonicity of the reflected forward rarefaction strength for a fixed backward shock
`(w₂, w₃)` merging with a second backward shock `(w₁, w₂)`. -/
theorem backward_merge_shockWave_reflected_strictAnti
    {w₁ w₁' w₂ w₃ w_m w_m' : EuclideanSpace ℝ (Fin 2)}
    (hs : P.IsShockWave 0 w₁ w₂) (hs' : P.IsShockWave 0 w₁' w₂)
    (hsh : P.IsShockWave 0 w₂ w₃)
    (ht : P.IsShockWave 0 w₁ w_m) (hr : P.IsSimpleWave 1 w_m w₃)
    (ht' : P.IsShockWave 0 w₁' w_m') (hr' : P.IsSimpleWave 1 w_m' w₃)
    (hstr : P.waveStrength 0 w₁ w₂ < P.waveStrength 0 w₁' w₂) :
    P.waveStrength 1 w_m' w₃ < P.waveStrength 1 w_m w₃ := by
  simpa using P.merge_shockWave_reflected_strictAnti
    ((P.isShockWave_reflectVel 0 w₂ w₃).mpr hsh)
    ((P.isShockWave_reflectVel 0 w₁ w₂).mpr hs)
    ((P.isShockWave_reflectVel 0 w₁' w₂).mpr hs')
    ((P.isSimpleWave_reflectVel 1 w_m w₃).mpr hr)
    ((P.isShockWave_reflectVel 0 w₁ w_m).mpr ht)
    ((P.isSimpleWave_reflectVel 1 w_m' w₃).mpr hr')
    ((P.isShockWave_reflectVel 0 w₁' w_m').mpr ht')
    (by simpa using hstr)

end IsentropicPressureLaw

end Papers.arxiv_2411_09086
