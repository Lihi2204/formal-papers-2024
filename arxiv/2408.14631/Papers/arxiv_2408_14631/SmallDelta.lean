module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gnord Maypaokha, Nabil Bedjaoui, Joaquim M.
   C. Correia, Michael Grinfeld, "Travelling waves in a dispersion-saturating diffusion
   equation", arXiv:2408.14631, https://arxiv.org/abs/2408.14631. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14631.LinearDeterminacy

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Small-`\delta` Existence and Main-Direction Convergence (`\alpha \ge 0`)

Second half of the completion of Section `\ref{gen}` of `MBCG.tex` (`\label{Ldel0}` and
`\label{smdelta}`):

- Compactness/energy crossing lemma (`Ldel0_crossing`, Lemma `\ref{Ldel0}`);
- Small-`\delta` existence and main-direction convergence (`smdelta`, `smdelta_case1`,
  `smdelta_case2`, Theorem `\ref{smdelta}` and Remark `MBCG.tex:890`).

## Main declarations

- `Ldel0_crossing`, `smdelta`, `smdelta_case1`, `smdelta_case2`

## Source correspondence

- `MBCG.tex`, `\label{gen}` (`arXiv:2408.14631`):
  - Lemma `\ref{Ldel0}` and Theorem `\ref{smdelta}` (Cases 1 and 2 via Remark at
    `MBCG.tex:890`): `Ldel0_crossing`, `smdelta`, `smdelta_case1`, `smdelta_case2`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2408_14631

section SmallDeltaExistence

private lemma smdelta_setup {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α ε : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α)
    (hε_cond : (α < 1 / 2 ∧ 0 < ε) ∨ (α = 1 / 2 ∧ maxNegG f uPlus uMinus < ε) ∨
      (1 / 2 < α ∧ hadelerRotheH (maxNegG f uPlus uMinus) α ≤ ε)) :
    ∃ zStar > 0, ∃ B > 0, ∃ v₂ v₁ v₁_hi : ℝ, uPlus < v₂ ∧ v₂ < v₁ ∧ v₁ < v₁_hi ∧
      v₁_hi < uMinus ∧ ∃ C₁₂ > 0, ∃ δ₀ > 0,
      MonotoneOn (rosenauFlux α) (Icc 0 zStar) ∧
      B * (v₁ - uPlus) ≤ zStar / 2 ∧
      maxNegG f uPlus uMinus ≤ ε * rosenauFlux α zStar ∧
      0 < ε ∧
      (∀ δ ∈ Ioc 0 δ₀, linearThreshold f uPlus uMinus δ < ε ∧
        chiMinus f uPlus uMinus δ ε < -B ∧
        ∀ x ∈ Ioo uPlus v₁_hi, δ * B * (B * (x - uPlus)) - reactionG f uPlus uMinus x ≤
          ε * rosenauFlux α (B * (x - uPlus))) ∧
      (∀ p ∈ Icc v₂ v₁ ×ˢ Icc (-zStar) 0, p.2 ≤ -B * (p.1 - uPlus) →
        C₁₂ ≤ ε * rosenauFlux α (-p.2) + reactionG f uPlus uMinus p.1) ∧
      δ₀ ≤ C₁₂ * (v₁ - v₂) / zStar ^ 2 := by
  set S : ℝ := maxNegG f uPlus uMinus
  have hS_pos : 0 < S := maxNegG_pos hf hf_pos hu
  have hε_pos : 0 < ε := by
    rcases hε_cond with ⟨_, h⟩ | ⟨_, h⟩ | ⟨hα', h⟩
    · exact h
    · exact hS_pos.trans h
    · exact (hadelerRotheH_pos hS_pos hα').trans_le h
  have hz_ex : ∃ zStar > 0, MonotoneOn (rosenauFlux α) (Icc 0 zStar) ∧
      S ≤ ε * rosenauFlux α zStar := by
    rcases hε_cond with ⟨hα_lt, _⟩ | ⟨rfl, hS_lt⟩ | ⟨hα_gt, hH_le⟩
    · set M : ℝ := max 1 (2 ^ α * (S + 1) / ε)
      have hM1 : 1 ≤ M := le_max_left _ _
      have hexp : 0 < 1 - 2 * α := by linarith
      set zStar : ℝ := M ^ (1 / (1 - 2 * α))
      have hz_ge1 : 1 ≤ zStar := Real.one_le_rpow hM1 (by positivity)
      have hz_rpow : zStar ^ (1 - 2 * α) = M := by
        dsimp only [zStar]
        rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hexp.ne', Real.rpow_one]
      have hflux_ge : S / ε ≤ rosenauFlux α zStar := by
        rw [rosenauFlux_apply]
        have h1 : 1 + zStar ^ 2 ≤ 2 * zStar ^ 2 := by nlinarith [hz_ge1]
        have h2 : (1 + zStar ^ 2) ^ α ≤ (2 * zStar ^ 2) ^ α :=
          Real.rpow_le_rpow (by positivity) h1 hα
        have h2' : (2 * zStar ^ 2) ^ α = 2 ^ α * zStar ^ (2 * α) := by
          rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast zStar 2,
            ← Real.rpow_mul (by positivity)]
          ring_nf
        have hnum : zStar / (2 ^ α * zStar ^ (2 * α)) = zStar ^ (1 - 2 * α) / 2 ^ α := by
          have hz_pos : 0 < zStar := by linarith
          rw [Real.rpow_sub hz_pos, Real.rpow_one]; ring
        have h3 : zStar / (2 ^ α * zStar ^ (2 * α)) ≤ zStar / (1 + zStar ^ 2) ^ α :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by positivity) α)
            (h2'.symm ▸ h2)
        have h4 : S / ε ≤ M / 2 ^ α := by
          have h2a_pos : (0 : ℝ) < 2 ^ α := Real.rpow_pos_of_pos zero_lt_two α
          rw [div_le_div_iff₀ hε_pos h2a_pos]
          have hm : 2 ^ α * (S + 1) / ε ≤ M := le_max_right _ _
          have hm' := (div_le_iff₀ hε_pos).mp hm
          nlinarith
        rw [hnum, hz_rpow] at h3
        linarith
      refine ⟨zStar, by linarith, (strictMono_rosenauFlux hα_lt.le).monotone.monotoneOn _, ?_⟩
      exact (div_le_iff₀' hε_pos).mp hflux_ge
    · set θ : ℝ := (S + ε) / (2 * ε)
      have hθ_pos : 0 < θ := div_pos (by linarith) (by linarith)
      have hθ_lt1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hrad : 0 < 1 - θ ^ 2 := by nlinarith
      set zStar : ℝ := θ / Real.sqrt (1 - θ ^ 2)
      have hz_pos : 0 < zStar := div_pos hθ_pos (Real.sqrt_pos.mpr hrad)
      have hflux_eq : rosenauFlux (1 / 2) zStar = θ := by
        rw [rosenauFlux_apply, ← Real.sqrt_eq_rpow]
        have hsq : zStar ^ 2 = θ ^ 2 / (1 - θ ^ 2) := by
          dsimp only [zStar]; rw [div_pow, Real.sq_sqrt hrad.le]
        have hadd : 1 + zStar ^ 2 = 1 / (1 - θ ^ 2) := by
          rw [hsq]; field_simp [hrad.ne']; ring
        rw [hadd, Real.sqrt_div zero_le_one, Real.sqrt_one]
        dsimp only [zStar]
        field_simp [(Real.sqrt_pos.mpr hrad).ne']
      refine ⟨zStar, hz_pos, (strictMono_rosenauFlux le_rfl).monotone.monotoneOn _, ?_⟩
      rw [hflux_eq]
      have h1 : S ≤ (S + ε) / 2 := by linarith
      have h2 : ε * θ = (S + ε) / 2 := by dsimp only [θ]; field_simp [hε_pos.ne']
      linarith
    · set zStar : ℝ := 1 / Real.sqrt (2 * α - 1)
      have h2am1_pos : 0 < 2 * α - 1 := by linarith
      have hz_pos : 0 < zStar := div_pos one_pos (Real.sqrt_pos.mpr h2am1_pos)
      refine ⟨zStar, hz_pos, (strictMonoOn_rosenauFlux_of_half_lt hα_gt).monotoneOn, ?_⟩
      rw [rosenauFlux_at_peak hα_gt]
      calc S = ampMaxA α * hadelerRotheH S α := (ampMaxA_mul_hadelerRotheH hα_gt).symm
        _ = hadelerRotheH S α * ampMaxA α := mul_comm _ _
        _ ≤ ε * ampMaxA α := mul_le_mul_of_nonneg_right hH_le (ampMaxA_pos hα_gt).le
  obtain ⟨zStar, hzStar, hmono_flux, hflux_S⟩ := hz_ex
  set a : ℝ := -deriv (reactionG f uPlus uMinus) uPlus
  have ha : 0 < a := neg_pos.mpr (deriv_reactionG_uPlus_neg hf hf_pos hu)
  set B : ℝ := 2 * a / ε
  have hB : 0 < B := div_pos (by positivity) hε_pos
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg_up : HasDerivAt (reactionG f uPlus uMinus)
      (deriv (reactionG f uPlus uMinus) uPlus) uPlus := by
    rw [deriv_reactionG hf1]; exact hasDerivAt_reactionG hf1 uPlus uMinus uPlus
  have hslope_g_up : Tendsto (fun x ↦ -reactionG f uPlus uMinus x / (x - uPlus)) (𝓝[>] uPlus)
      (𝓝 a) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hg_up).mono_left
      (nhdsWithin_mono (s := Ioi uPlus) (t := {uPlus}ᶜ) uPlus
        fun _ hx ↦ mem_compl_singleton_iff.mpr (ne_of_gt (mem_Ioi.mp hx)))
    refine h1.neg.congr' (eventually_of_mem self_mem_nhdsWithin fun x _ ↦ ?_)
    dsimp only
    rw [slope_def_field, reactionG_uPlus hu.ne, sub_zero]
    ring
  have hpow_up : Tendsto (fun x ↦ (1 + (B * (x - uPlus)) ^ 2) ^ α) (𝓝[>] uPlus) (𝓝 (1 : ℝ)) := by
    have hsub : Tendsto (fun x : ℝ ↦ x - uPlus) (𝓝[>] uPlus) (𝓝 0) := by
      simpa using ((continuous_sub_right uPlus).tendsto uPlus).mono_left nhdsWithin_le_nhds
    have hbase : Tendsto (fun x : ℝ ↦ 1 + (B * (x - uPlus)) ^ 2) (𝓝[>] uPlus) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ((hsub.const_mul B).pow 2)
    simpa [Function.comp_def] using
      ((continuousAt_id (x := (1 : ℝ))).rpow_const (Or.inl one_ne_zero)).tendsto.comp hbase
  have hev_v1 : ∀ᶠ x in 𝓝[>] uPlus,
      -reactionG f uPlus uMinus x / (x - uPlus) ≤ (9 / 8) * a ∧
        (1 + (B * (x - uPlus)) ^ 2) ^ α ≤ 8 / 7 :=
    (hslope_g_up.eventually (Iic_mem_nhds (by linarith : a < (9 / 8) * a))).and
      (hpow_up.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 8 / 7)))
  obtain ⟨v1_raw, hv1_gt, hv1_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev_v1
  set v₁ : ℝ := uPlus + min ((uMinus - uPlus) / 2)
    (min ((v1_raw - uPlus) / 2) (zStar / (2 * B)))
  have hv₁_lo : uPlus < v₁ := by
    have hm : 0 < min ((uMinus - uPlus) / 2) (min ((v1_raw - uPlus) / 2) (zStar / (2 * B))) :=
      lt_min (half_pos (sub_pos.mpr hu)) (lt_min (half_pos (sub_pos.mpr (mem_Ioi.mp hv1_gt)))
        (div_pos hzStar (by positivity)))
    linarith
  have hv₁_hi : v₁ < uMinus := by
    have hm : v₁ - uPlus ≤ (uMinus - uPlus) / 2 := by
      dsimp only [v₁]; linarith [min_le_left
        ((uMinus - uPlus) / 2) (min ((v1_raw - uPlus) / 2) (zStar / (2 * B)))]
    linarith
  have hv₁_raw : v₁ < v1_raw := by
    have hm : v₁ - uPlus ≤ (v1_raw - uPlus) / 2 := by
      dsimp only [v₁]; linarith [(min_le_right
        ((uMinus - uPlus) / 2) (min ((v1_raw - uPlus) / 2) (zStar / (2 * B)))).trans
        (min_le_left _ _)]
    linarith [mem_Ioi.mp hv1_gt]
  have hv₁_z : B * (v₁ - uPlus) ≤ zStar / 2 := by
    have hm : v₁ - uPlus ≤ zStar / (2 * B) := by
      dsimp only [v₁]; linarith [(min_le_right
        ((uMinus - uPlus) / 2) (min ((v1_raw - uPlus) / 2) (zStar / (2 * B)))).trans
        (min_le_right _ _)]
    have hm2 := mul_le_mul_of_nonneg_left hm hB.le
    have heq : B * (zStar / (2 * B)) = zStar / 2 := by field_simp [hB.ne']
    linarith
  set v₁_hi : ℝ := min ((v₁ + uMinus) / 2) ((v₁ + v1_raw) / 2)
  have hv₁_lt_hi : v₁ < v₁_hi := lt_min (by linarith) (by linarith)
  have hv₁_hi_u : v₁_hi < uMinus := (min_le_left _ _).trans_lt (by linarith)
  have hv₁_hi_raw : v₁_hi < v1_raw := (min_le_right _ _).trans_lt (by linarith)
  set v₂ : ℝ := (uPlus + v₁) / 2
  have hv₂_lo : uPlus < v₂ := by dsimp only [v₂]; linarith
  have hv₂_lt : v₂ < v₁ := by dsimp only [v₂]; linarith
  set C₁₂ : ℝ := (5 / 8) * a * (v₂ - uPlus)
  have hC₁₂_pos : 0 < C₁₂ := by dsimp only [C₁₂]; positivity
  set δ_tilde : ℝ := ε ^ 2 / (8 * a)
  have hδ_tilde_pos : 0 < δ_tilde := by positivity
  set δ₀ : ℝ := min δ_tilde (C₁₂ * (v₁ - v₂) / zStar ^ 2)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ_tilde_pos (div_pos (mul_pos hC₁₂_pos (by linarith))
    (sq_pos_of_pos hzStar))
  refine ⟨zStar, hzStar, B, hB, v₂, v₁, v₁_hi, hv₂_lo, hv₂_lt, hv₁_lt_hi, hv₁_hi_u, C₁₂,
    hC₁₂_pos, δ₀, hδ₀_pos, hmono_flux, hv₁_z, hflux_S, hε_pos,
    fun δ hδ_mem ↦ ⟨?_, ?_, fun x hx ↦ ?_⟩, fun p hp hpw ↦ ?_, min_le_right _ _⟩
  · have hδ_le : δ ≤ δ_tilde := hδ_mem.2.trans (min_le_left _ _)
    have hsq : linearThreshold f uPlus uMinus δ ^ 2 < ε ^ 2 := by
      have h1 : linearThreshold f uPlus uMinus δ ^ 2 = 4 * δ * a := by
        rw [linearThreshold_def]
        calc (2 * Real.sqrt δ * Real.sqrt a) ^ 2
            = 4 * Real.sqrt δ ^ 2 * Real.sqrt a ^ 2 := by ring
          _ = 4 * δ * a := by rw [Real.sq_sqrt hδ_mem.1.le, Real.sq_sqrt ha.le]
      have h2 : 4 * δ * a ≤ ε ^ 2 / 2 := by
        have hle := mul_le_mul_of_nonneg_right hδ_le (by positivity : 0 ≤ 4 * a)
        have heq : δ_tilde * (4 * a) = ε ^ 2 / 2 := by
          dsimp only [δ_tilde]; field_simp [ha.ne']; ring
        linarith
      nlinarith [sq_pos_of_pos hε_pos]
    nlinarith [linearThreshold_pos hf hf_pos hu hδ_mem.1]
  · have hδ_le : δ ≤ δ_tilde := hδ_mem.2.trans (min_le_left _ _)
    have hε_gt : linearThreshold f uPlus uMinus δ < ε := by
      have h1 : linearThreshold f uPlus uMinus δ ^ 2 = 4 * δ * a := by
        rw [linearThreshold_def]
        calc (2 * Real.sqrt δ * Real.sqrt a) ^ 2
            = 4 * Real.sqrt δ ^ 2 * Real.sqrt a ^ 2 := by ring
          _ = 4 * δ * a := by rw [Real.sq_sqrt hδ_mem.1.le, Real.sq_sqrt ha.le]
      have h2 : 4 * δ * a ≤ ε ^ 2 / 2 := by
        have hle := mul_le_mul_of_nonneg_right hδ_le (by positivity : 0 ≤ 4 * a)
        have heq : δ_tilde * (4 * a) = ε ^ 2 / 2 := by
          dsimp only [δ_tilde]; field_simp [ha.ne']; ring
        linarith
      nlinarith [sq_pos_of_pos hε_pos, linearThreshold_pos hf hf_pos hu hδ_mem.1]
    have hdisc_nn :
        0 ≤ Real.sqrt ((ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uPlus / δ) :=
      Real.sqrt_nonneg _
    have hχ_le : chiMinus f uPlus uMinus δ ε ≤ -ε / (2 * δ) := by
      rw [chiMinus_def]
      have heq : (1 / 2 : ℝ) * (-ε / δ) = -ε / (2 * δ) := by ring
      linarith
    have hdiv_le : -ε / (2 * δ) ≤ -ε / (2 * δ_tilde) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hε_pos.le (mul_pos two_pos hδ_mem.1) (by linarith)
    have h2B : -ε / (2 * δ_tilde) = -2 * B := by
      dsimp only [δ_tilde, B]; field_simp [ha.ne', hε_pos.ne']; ring
    linarith
  · have hδ_le : δ ≤ δ_tilde := hδ_mem.2.trans (min_le_left _ _)
    have hx_raw : x ∈ Ioo uPlus v1_raw := ⟨hx.1, hx.2.trans hv₁_hi_raw⟩
    obtain ⟨hg_bd, hpow_bd⟩ := hv1_sub hx_raw
    have hdx : 0 < x - uPlus := sub_pos.mpr hx.1
    have hδB2 : δ * B ^ 2 ≤ a / 2 := by
      have hm := mul_le_mul_of_nonneg_right hδ_le (sq_nonneg B)
      have heq : δ_tilde * B ^ 2 = a / 2 := by
        dsimp only [δ_tilde, B]; field_simp [ha.ne', hε_pos.ne']; ring
      linarith
    have hflux_lb : (7 / 4) * a ≤ ε * B / (1 + (B * (x - uPlus)) ^ 2) ^ α := by
      have hεB : ε * B = 2 * a := by dsimp only [B]; field_simp [hε_pos.ne']
      rw [hεB]
      have hpos_d : 0 < (1 + (B * (x - uPlus)) ^ 2) ^ α := by positivity
      exact (le_div_iff₀ hpos_d).mpr (by nlinarith)
    have hdiv_ineq : δ * B ^ 2 - reactionG f uPlus uMinus x / (x - uPlus) ≤
        ε * B / (1 + (B * (x - uPlus)) ^ 2) ^ α := by
      have hneg_div : -reactionG f uPlus uMinus x / (x - uPlus) =
          -(reactionG f uPlus uMinus x / (x - uPlus)) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hdiv_ineq hdx.le
    rw [rosenauFlux_apply]
    have hlhs_eq : (δ * B ^ 2 - reactionG f uPlus uMinus x / (x - uPlus)) * (x - uPlus) =
        δ * B * (B * (x - uPlus)) - reactionG f uPlus uMinus x := by
      field_simp [hdx.ne']
    have hrhs_eq : (ε * B / (1 + (B * (x - uPlus)) ^ 2) ^ α) * (x - uPlus) =
        ε * (B * (x - uPlus) / (1 + (B * (x - uPlus)) ^ 2) ^ α) := by ring
    linarith
  · have hp1_raw : p.1 ∈ Ioo uPlus v1_raw := ⟨hv₂_lo.trans_le hp.1.1, hp.1.2.trans_lt hv₁_raw⟩
    obtain ⟨hg_bd, hpow_bd⟩ := hv1_sub hp1_raw
    have hdx : 0 < p.1 - uPlus := sub_pos.mpr hp1_raw.1
    have hz_lo : B * (p.1 - uPlus) ≤ -p.2 := by linarith
    have hz_hi : -p.2 ≤ zStar := by linarith [hp.2.1]
    have hz_pos : 0 ≤ B * (p.1 - uPlus) := mul_nonneg hB.le hdx.le
    have hflux_mono : rosenauFlux α (B * (p.1 - uPlus)) ≤ rosenauFlux α (-p.2) :=
      hmono_flux ⟨hz_pos, hz_lo.trans hz_hi⟩ ⟨hz_pos.trans hz_lo, hz_hi⟩ hz_lo
    have hflux_lb : (7 / 4) * a * (p.1 - uPlus) ≤ ε * rosenauFlux α (B * (p.1 - uPlus)) := by
      have hεB : ε * B = 2 * a := by dsimp only [B]; field_simp [hε_pos.ne']
      rw [rosenauFlux_apply]
      have hpos_d : 0 < (1 + (B * (p.1 - uPlus)) ^ 2) ^ α := by positivity
      have h1 : (7 / 4) * a ≤ ε * B / (1 + (B * (p.1 - uPlus)) ^ 2) ^ α := by
        rw [hεB]; exact (le_div_iff₀ hpos_d).mpr (by nlinarith)
      have hm := mul_le_mul_of_nonneg_right h1 hdx.le
      have heq : (ε * B / (1 + (B * (p.1 - uPlus)) ^ 2) ^ α) * (p.1 - uPlus) =
          ε * (B * (p.1 - uPlus) / (1 + (B * (p.1 - uPlus)) ^ 2) ^ α) := by ring
      linarith
    have hg_lb : -(9 / 8) * a * (p.1 - uPlus) ≤ reactionG f uPlus uMinus p.1 := by
      have h1 := (div_le_iff₀ hdx).mp hg_bd
      linarith
    have hε_mono : ε * rosenauFlux α (B * (p.1 - uPlus)) ≤ ε * rosenauFlux α (-p.2) :=
      mul_le_mul_of_nonneg_left hflux_mono hε_pos.le
    have hdx_ge : v₂ - uPlus ≤ p.1 - uPlus := sub_le_sub_right hp.1.1 uPlus
    have hfinal : C₁₂ ≤ (5 / 8) * a * (p.1 - uPlus) := by
      dsimp only [C₁₂]; exact mul_le_mul_of_nonneg_left hdx_ge (by positivity)
    linarith

private lemma smdelta_barrier_above_neg_zStar {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε zStar T : ℝ}
    (hu : uPlus < uMinus) (hα : 0 ≤ α) (hδ : 0 < δ) (hε : 0 ≤ ε) (hT : 0 < T)
    (hflux_S : maxNegG f uPlus uMinus ≤ ε * rosenauFlux α zStar) {γ : ℝ → ℝ × ℝ}
    (hγ_d : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt γ (twSysField f uPlus uMinus α δ ε (γ t)) (Ici 0) t)
    (hv_mem : ∀ t ∈ Ico 0 T, (γ t).1 ∈ Ioo uPlus uMinus) (hinit : -zStar ≤ (γ 0).2) :
    ∀ t ∈ Ico 0 T, -zStar ≤ (γ t).2 := by
  obtain ⟨uBar, ⟨-, -, -, -, hmin, hS_eq⟩, -⟩ :=
    exists_unique_minimizer_reactionG hf hf_pos hu
  refine trap_above_barrier hα hδ hε hT (h := fun _ ↦ zStar) (h' := fun _ ↦ 0) (M_h := 0)
    (fun x _ ↦ hasDerivAt_const x zStar) (fun _ _ ↦ by norm_num) (fun x hx ↦ ?_)
    hγ_d hv_mem hinit
  have hg_ge : -maxNegG f uPlus uMinus ≤ reactionG f uPlus uMinus x := by
    have hm := hmin x ⟨hx.1.le, hx.2.le⟩
    linarith [hS_eq]
  linarith

private lemma smdelta_energy_crossing {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {uPlus uMinus α δ ε zStar B v₂ v₁ C₁₂ : ℝ} (hδ : 0 < δ) (hzStar : 0 < zStar)
    (hδ_le : δ ≤ C₁₂ * (v₁ - v₂) / zStar ^ 2)
    (hK12 : ∀ p ∈ Icc v₂ v₁ ×ˢ Icc (-zStar) 0, p.2 ≤ -B * (p.1 - uPlus) →
      C₁₂ ≤ ε * rosenauFlux α (-p.2) + reactionG f uPlus uMinus p.1)
    {γ : ℝ → ℝ × ℝ} {t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂)
    (hγ_d : ∀ t ∈ Icc t₁ t₂, HasDerivAt γ (twSysField f uPlus uMinus α δ ε (γ t)) t)
    (hγ_mem : ∀ t ∈ Icc t₁ t₂, (γ t).1 ∈ Icc v₂ v₁ ∧ -zStar ≤ (γ t).2 ∧ (γ t).2 < 0)
    (hv_t₁ : (γ t₁).1 = v₁) (hv_t₂ : (γ t₂).1 = v₂) :
    ∃ t₃ ∈ Icc t₁ t₂, -B * ((γ t₃).1 - uPlus) < (γ t₃).2 := by
  by_contra hno
  push Not at hno
  have h1_deriv : ∀ t ∈ uIcc t₁ t₂, HasDerivAt (fun s ↦ (γ s).1) (γ t).2 t := fun t ht ↦ by
    rw [uIcc_of_le ht₁₂.le] at ht
    have hc :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t (hγ_d t ht)
    change HasDerivAt (fun s ↦ (γ s).1) (twSysField f uPlus uMinus α δ ε (γ t)).1 t at hc
    simpa only [twSysField_apply] using hc
  have h2_deriv : ∀ t ∈ uIcc t₁ t₂, HasDerivAt (fun s ↦ (γ s).2)
      ((-ε * rosenauFlux α (γ t).2 + reactionG f uPlus uMinus (γ t).1) / δ) t := fun t ht ↦ by
    rw [uIcc_of_le ht₁₂.le] at ht
    have hc :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t (hγ_d t ht)
    change HasDerivAt (fun s ↦ (γ s).2) (twSysField f uPlus uMinus α δ ε (γ t)).2 t at hc
    simpa only [twSysField_apply] using hc
  have hE_deriv : ∀ t ∈ uIcc t₁ t₂, HasDerivAt (fun s ↦ (δ / 2) * (γ s).2 ^ 2)
      ((γ t).2 * (-ε * rosenauFlux α (γ t).2 + reactionG f uPlus uMinus (γ t).1)) t :=
    fun t ht ↦ by
      refine (((h2_deriv t ht).pow 2).const_mul (δ / 2)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      field_simp [hδ.ne']
  have hγ_cont : ContinuousOn γ (Icc t₁ t₂) := fun t ht ↦
    (hγ_d t ht).continuousAt.continuousWithinAt
  have h1_cont : ContinuousOn (fun s ↦ (γ s).2) (Icc t₁ t₂) :=
    continuous_snd.comp_continuousOn hγ_cont
  have h2_cont : ContinuousOn (fun s ↦ (γ s).1) (Icc t₁ t₂) :=
    continuous_fst.comp_continuousOn hγ_cont
  have hrhs_cont : ContinuousOn
      (fun s ↦ (γ s).2 * (-ε * rosenauFlux α (γ s).2 + reactionG f uPlus uMinus (γ s).1))
      (Icc t₁ t₂) :=
    h1_cont.mul ((((differentiable_rosenauFlux α).continuous.continuousOn.comp h1_cont
      (mapsTo_univ _ _)).const_mul (-ε)).add
      ((contDiff_reactionG hf uPlus uMinus).continuous.continuousOn.comp h2_cont
        (mapsTo_univ _ _)))
  have hftc_E := intervalIntegral.integral_eq_sub_of_hasDerivAt hE_deriv
    (hrhs_cont.intervalIntegrable_of_Icc ht₁₂.le)
  have hftc_v := intervalIntegral.integral_eq_sub_of_hasDerivAt h1_deriv
    (h1_cont.intervalIntegrable_of_Icc ht₁₂.le)
  have h_pt_le : ∀ t ∈ Icc t₁ t₂,
      (γ t).2 * (-ε * rosenauFlux α (γ t).2 + reactionG f uPlus uMinus (γ t).1) ≤
        C₁₂ * (γ t).2 := fun t ht ↦ by
    obtain ⟨hv_mem, hw_lo, hw_hi⟩ := hγ_mem t ht
    have hk := hK12 (γ t) ⟨hv_mem, hw_lo, hw_hi.le⟩ (hno t ht)
    have heq : -ε * rosenauFlux α (γ t).2 + reactionG f uPlus uMinus (γ t).1 =
        ε * rosenauFlux α (-(γ t).2) + reactionG f uPlus uMinus (γ t).1 := by
      rw [rosenauFlux_neg_arg]; ring
    rw [heq, mul_comm C₁₂]
    exact mul_le_mul_of_nonpos_left hk hw_hi.le
  have hint_le : (∫ t in t₁..t₂,
      (γ t).2 * (-ε * rosenauFlux α (γ t).2 + reactionG f uPlus uMinus (γ t).1)) ≤
      ∫ t in t₁..t₂, C₁₂ * (γ t).2 :=
    intervalIntegral.integral_mono_on ht₁₂.le (hrhs_cont.intervalIntegrable_of_Icc ht₁₂.le)
      ((h1_cont.const_mul C₁₂).intervalIntegrable_of_Icc ht₁₂.le) h_pt_le
  rw [intervalIntegral.integral_const_mul, hftc_v, hv_t₁, hv_t₂, hftc_E] at hint_le
  have hw₁_bd : (γ t₁).2 ^ 2 ≤ zStar ^ 2 := by
    have hm := hγ_mem t₁ ⟨le_rfl, ht₁₂.le⟩
    have h1 : 0 ≤ -(γ t₁).2 := (neg_pos.mpr hm.2.2).le
    have h2 : -(γ t₁).2 ≤ zStar := by linarith [hm.2.1]
    calc (γ t₁).2 ^ 2 = (-(γ t₁).2) ^ 2 := by ring
      _ ≤ zStar ^ 2 := pow_le_pow_left₀ h1 h2 2
  have h_ub : C₁₂ * (v₁ - v₂) ≤ (δ / 2) * zStar ^ 2 := by
    have h2_nn : 0 ≤ (δ / 2) * (γ t₂).2 ^ 2 := by positivity
    nlinarith [show C₁₂ * (v₂ - v₁) = -(C₁₂ * (v₁ - v₂)) by ring]
  have h_lb : δ * zStar ^ 2 ≤ C₁₂ * (v₁ - v₂) := (le_div_iff₀ (sq_pos_of_pos hzStar)).mp hδ_le
  nlinarith [sq_pos_of_pos hzStar, hδ]

/-- Lemma `\ref{Ldel0}` (`MBCG.tex:842-848`): for `(\alpha, \epsilon)` satisfying the unified
threshold condition (`\epsilon > 0` for `\alpha < 1/2`, `\epsilon > S` for `\alpha = 1/2`,
`\epsilon \ge H(\alpha)` for `\alpha > 1/2`), there exist `B > 0`, `v_2 < v_1` in `(u_+, u_-)`,
and `\delta_0 > 0` such that for all `0 < \delta \le \delta_0`, every monotone travelling wave `v`
must cross above `-B (v - u_+)` at some `v_3 \in [v_2, v_1]`. -/
theorem Ldel0_crossing {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α ε : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α)
    (hε_cond : (α < 1 / 2 ∧ 0 < ε) ∨ (α = 1 / 2 ∧ maxNegG f uPlus uMinus < ε) ∨
      (1 / 2 < α ∧ hadelerRotheH (maxNegG f uPlus uMinus) α ≤ ε)) :
    ∃ B > 0, ∃ v₂ v₁ : ℝ, uPlus < v₂ ∧ v₂ < v₁ ∧ v₁ < uMinus ∧ ∃ δ₀ > 0,
      ∀ δ ∈ Ioc 0 δ₀, ∀ {v : ℝ → ℝ},
        IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v →
        ∃ v₃ ∈ Icc v₂ v₁, -B * (v₃ - uPlus) < wavePhaseProfile v v₃ := by
  obtain ⟨zStar, hzStar, B, hB, v₂, v₁, v₁_hi, hv₂, hv₂₁, hv₁_lt_hi, hv₁_hi_u, C₁₂, hC₁₂, δ₀, hδ₀,
    _, _, hflux_S, hε_pos, _, hK12, hδ₀_le⟩ := smdelta_setup hf hf_pos hu hα hε_cond
  have hv₁ : v₁ < uMinus := hv₁_lt_hi.trans hv₁_hi_u
  refine ⟨B, hB, v₂, v₁, hv₂, hv₂₁, hv₁, δ₀, hδ₀, fun δ hδ_mem v hv ↦ ?_⟩
  have hδ : 0 < δ := hδ_mem.1
  have hδ_le : δ ≤ C₁₂ * (v₁ - v₂) / zStar ^ 2 := hδ_mem.2.trans hδ₀_le
  have hlim_neg := tendsto_deriv_wave_atBot hf hf_pos hu hα hδ hε_pos.le hv
  obtain ⟨t₀, ht₀⟩ := eventually_atBot.mp
    (hlim_neg.eventually (Ioi_mem_nhds (by linarith : -zStar < 0)))
  have hw_ge_zStar : ∀ t : ℝ, -zStar ≤ deriv v t := fun t ↦ by
    set t_lo := min t₀ (t - 1)
    have h_init : -zStar ≤ deriv v t_lo := (ht₀ t_lo (min_le_left _ _)).le
    let γ : ℝ → ℝ × ℝ := fun s ↦ (v (t_lo + s), deriv v (t_lo + s))
    have hγ_d : ∀ s ∈ Ico 0 (t - t_lo + 1),
        HasDerivWithinAt γ (twSysField f uPlus uMinus α δ ε (γ s)) (Ici 0) s := fun s _ ↦ by
      have hg := (isGlobalODESol_of_waveSol hδ.ne' hv).hasDerivAt (t_lo + s)
      have hlin : HasDerivAt (fun r : ℝ ↦ t_lo + r) 1 s := by
        simpa using (hasDerivAt_id s).const_add t_lo
      simpa [γ, Function.comp_def, one_smul] using
        (HasDerivAt.scomp (h := fun r : ℝ ↦ t_lo + r) s hg hlin).hasDerivWithinAt
    have htrap := smdelta_barrier_above_neg_zStar hf hf_pos hu hα hδ hε_pos.le
      (by linarith [min_le_right t₀ (t - 1)] : 0 < t - t_lo + 1) hflux_S hγ_d
      (fun s _ ↦ wave_mem_Ioo hf hf_pos hu hδ hv (t_lo + s)) (by simpa [γ] using h_init)
    have hs_mem : t - t_lo ∈ Ico 0 (t - t_lo + 1) :=
      ⟨by linarith [min_le_right t₀ (t - 1)], by linarith⟩
    have hres := htrap (t - t_lo) hs_mem
    dsimp only [γ] at hres
    rwa [add_sub_cancel] at hres
  have hv₁_mem : v₁ ∈ Set.range v :=
    (wave_range_eq_Ioo hf hf_pos hu hδ hv).symm ▸ ⟨hv₂.trans hv₂₁, hv₁⟩
  have hv₂_mem : v₂ ∈ Set.range v :=
    (wave_range_eq_Ioo hf hf_pos hu hδ hv).symm ▸ ⟨hv₂, hv₂₁.trans hv₁⟩
  obtain ⟨t₁, ht₁⟩ := hv₁_mem
  obtain ⟨t₂, ht₂⟩ := hv₂_mem
  have hanti := wave_strictAnti hf hf_pos hu hδ hv
  have ht₁₂ : t₁ < t₂ := hanti.lt_iff_gt.mp (by rw [ht₁, ht₂]; exact hv₂₁)
  have hγ_d : ∀ t ∈ Icc t₁ t₂,
      HasDerivAt (fun s ↦ (v s, deriv v s))
        (twSysField f uPlus uMinus α δ ε (v t, deriv v t)) t := fun t _ ↦
    (isGlobalODESol_of_waveSol hδ.ne' hv).hasDerivAt t
  have hγ_mem : ∀ t ∈ Icc t₁ t₂, v t ∈ Icc v₂ v₁ ∧ -zStar ≤ deriv v t ∧ deriv v t < 0 :=
    fun t ht ↦ ⟨⟨ht₂ ▸ hanti.antitone ht.2, ht₁ ▸ hanti.antitone ht.1⟩,
      hw_ge_zStar t, deriv_wave_neg hf hf_pos hu hδ hv t⟩
  obtain ⟨t₃, ht₃, hcross⟩ := smdelta_energy_crossing hf hδ hzStar
    hδ_le hK12 ht₁₂ hγ_d hγ_mem ht₁ ht₂
  refine ⟨v t₃, ⟨ht₂ ▸ hanti.antitone ht₃.2, ht₁ ▸ hanti.antitone ht₃.1⟩, ?_⟩
  rwa [wavePhaseProfile_eq_deriv hf hf_pos hu hδ hv t₃]

/-- Theorem `\ref{smdelta}` (`MBCG.tex:722-891`, unified Cases 1 and 2): for all `0 \le \alpha`
and `\epsilon` satisfying the unified threshold (`\epsilon > 0` for `\alpha < 1/2`, `\epsilon > S`
for `\alpha = 1/2`, `\epsilon \ge H(\alpha)` for `\alpha > 1/2`), there exists `\delta_0 > 0`
such that for all `\delta \in (0, \delta_0]`:
(i) a monotone travelling wave exists, and
(ii) every monotone travelling wave approaches `(u_+, 0)` via the main direction (`\chi_+`). -/
theorem smdelta {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α ε : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α)
    (hε_cond : (α < 1 / 2 ∧ 0 < ε) ∨ (α = 1 / 2 ∧ maxNegG f uPlus uMinus < ε) ∨
      (1 / 2 < α ∧ hadelerRotheH (maxNegG f uPlus uMinus) α ≤ ε)) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioc 0 δ₀,
      IsMonotoneTravellingWave f uPlus uMinus α δ ε ∧
      (∀ v : ℝ → ℝ, IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v →
        ApproachesMainDirection f uPlus uMinus δ ε v) := by
  obtain ⟨zStar, hzStar, B, hB, v₂, v₁, v₁_hi, hv₂, hv₂₁, hv₁_lt_hi, hv₁_hi_u, C₁₂, hC₁₂, δ₀, hδ₀,
    _, _, hflux_S, hε_pos, hδ_props, hK12, hδ₀_le⟩ := smdelta_setup hf hf_pos hu hα hε_cond
  have hv₁ : v₁ < uMinus := hv₁_lt_hi.trans hv₁_hi_u
  refine ⟨δ₀, hδ₀, fun δ hδ_mem ↦ ?_⟩
  have hδ : 0 < δ := hδ_mem.1
  have hδ_le : δ ≤ C₁₂ * (v₁ - v₂) / zStar ^ 2 := hδ_mem.2.trans hδ₀_le
  obtain ⟨hε_lin, hχm_lt, hbar_lin⟩ := hδ_props δ hδ_mem
  have hex : IsMonotoneTravellingWave f uPlus uMinus α δ ε := by
    obtain ⟨γ₀, hγ₀_d, hγ₀_lim, hγ₀_mem, _⟩ :=
      exists_unstableTail_uMinus hf hf_pos hu hα hδ hε_pos.le
    have hγ₀_ev : ∀ᶠ t in atBot, v₁ < (γ₀ t).1 ∧ -zStar < (γ₀ t).2 :=
      ((continuous_fst.continuousAt.tendsto.comp hγ₀_lim).eventually
        (Ioi_mem_nhds hv₁)).and
      ((continuous_snd.continuousAt.tendsto.comp hγ₀_lim).eventually
        (Ioi_mem_nhds (by linarith : -zStar < 0)))
    obtain ⟨T, hT_prop⟩ := (hγ₀_ev.and (eventually_le_atBot 0)).exists
    obtain ⟨hγ₀_s_d, hγ₀_s_lim, hγ₀_s_mem⟩ :=
      unstableTail_shift hT_prop.2 hγ₀_d hγ₀_lim hγ₀_mem
    refine exists_monotoneTW_of_compact_trapping hf hf_pos hu hα hδ hε_pos.le
      hγ₀_s_d hγ₀_s_lim hγ₀_s_mem ?_
    intro T_end γ hT_end hγ_0 hγ_d hγ_mem hlim1
    have hlow_z := smdelta_barrier_above_neg_zStar hf hf_pos hu hα hδ hε_pos.le hT_end hflux_S
      hγ_d (fun t ht ↦ (hγ_mem t ht).1) (by simpa [hγ_0, zero_add] using hT_prop.1.2.le)
    have hγ_cont : ContinuousOn γ (Ico 0 T_end) := fun t ht ↦
      ((hγ_d t ht).continuousWithinAt).mono fun s hs ↦ hs.1
    have hanti_γ : StrictAntiOn (fun t ↦ (γ t).1) (Ico 0 T_end) := by
      refine strictAntiOn_of_deriv_neg (convex_Ico 0 T_end)
        (continuous_fst.comp_continuousOn hγ_cont) fun t ht ↦ ?_
      rw [interior_Ico] at ht
      have hd_at := (hγ_d t ⟨ht.1.le, ht.2⟩).hasDerivAt (Ici_mem_nhds ht.1)
      have hd1 : HasDerivAt (fun s ↦ (γ s).1) (γ t).2 t := by
        have hc :=
          (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t hd_at
        change HasDerivAt (fun s ↦ (γ s).1) (twSysField f uPlus uMinus α δ ε (γ t)).1 t at hc
        simpa only [twSysField_apply] using hc
      rw [hd1.deriv]
      exact (hγ_mem t ⟨ht.1.le, ht.2⟩).2
    have hγ_v0_gt : v₁ < (γ 0).1 := by simpa [hγ_0, zero_add] using hT_prop.1.1
    obtain ⟨t_near, ht_near, ht_near_lt⟩ := ((hlim1.eventually (Iio_mem_nhds hv₂)).and
      (Ioo_mem_nhdsLT hT_end)).exists
    obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Icc' ht_near_lt.1.le
      (continuous_fst.comp_continuousOn (hγ_cont.mono (Icc_subset_Ico_right ht_near_lt.2)))
      ⟨(ht_near.trans hv₂₁).le, show v₁ ≤ (Prod.fst ∘ γ) 0 from hγ_v0_gt.le⟩
    change (γ t₁).1 = v₁ at ht₁_eq
    obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ := intermediate_value_Icc' ht_near_lt.1.le
      (continuous_fst.comp_continuousOn (hγ_cont.mono (Icc_subset_Ico_right ht_near_lt.2)))
      ⟨ht_near.le, show v₂ ≤ (Prod.fst ∘ γ) 0 from (hv₂₁.trans hγ_v0_gt).le⟩
    change (γ t₂).1 = v₂ at ht₂_eq
    have hanti_le : ∀ {a b : ℝ}, a ∈ Ico 0 T_end → b ∈ Ico 0 T_end → a ≤ b →
        (γ b).1 ≤ (γ a).1 := fun {a b} ha hb hab ↦
      hab.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hanti_γ ha hb h).le
    have ht₁₂ : t₁ < t₂ := by
      by_contra hle
      have hge := hanti_le ⟨ht₂_mem.1, ht₂_mem.2.trans_lt ht_near_lt.2⟩
        ⟨ht₁_mem.1, ht₁_mem.2.trans_lt ht_near_lt.2⟩ (not_lt.mp hle)
      linarith
    have hγ_d_Icc : ∀ t ∈ Icc t₁ t₂,
        HasDerivAt γ (twSysField f uPlus uMinus α δ ε (γ t)) t := fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_le_of_ne (ht₁_mem.1.trans ht.1) fun heq ↦ by
        rw [← heq] at ht
        have heq_t : t₁ = 0 := le_antisymm ht.1 ht₁_mem.1
        rw [heq_t] at ht₁_eq
        linarith
      have ht_ico : t ∈ Ico 0 T_end :=
        ⟨ht₁_mem.1.trans ht.1, ht.2.trans_lt (ht₂_mem.2.trans_lt ht_near_lt.2)⟩
      exact (hγ_d t ht_ico).hasDerivAt (Ici_mem_nhds ht_pos)
    have hγ_mem_Icc : ∀ t ∈ Icc t₁ t₂,
        (γ t).1 ∈ Icc v₂ v₁ ∧ -zStar ≤ (γ t).2 ∧ (γ t).2 < 0 := fun t ht ↦ by
      have ht_ico : t ∈ Ico 0 T_end :=
        ⟨ht₁_mem.1.trans ht.1, ht.2.trans_lt (ht₂_mem.2.trans_lt ht_near_lt.2)⟩
      refine ⟨⟨?_, ?_⟩, hlow_z t ht_ico, (hγ_mem t ht_ico).2⟩
      · rw [← ht₂_eq]; exact hanti_le ⟨ht₁_mem.1.trans ht.1, ht.2.trans_lt
          (ht₂_mem.2.trans_lt ht_near_lt.2)⟩ ⟨ht₂_mem.1, ht₂_mem.2.trans_lt ht_near_lt.2⟩ ht.2
      · rw [← ht₁_eq]; exact hanti_le ⟨ht₁_mem.1, ht₁_mem.2.trans_lt ht_near_lt.2⟩
          ⟨ht₁_mem.1.trans ht.1, ht.2.trans_lt (ht₂_mem.2.trans_lt ht_near_lt.2)⟩ ht.1
    obtain ⟨t₃, ht₃_mem, ht₃_cross⟩ := smdelta_energy_crossing hf hδ hzStar
      hδ_le hK12 ht₁₂ hγ_d_Icc hγ_mem_Icc ht₁_eq ht₂_eq
    have ht₃_lt : t₃ < T_end := ht₃_mem.2.trans_lt (ht₂_mem.2.trans_lt ht_near_lt.2)
    have ht₃_nonneg : 0 ≤ t₃ := ht₁_mem.1.trans ht₃_mem.1
    set T_rem : ℝ := T_end - t₃
    have hT_rem : 0 < T_rem := sub_pos.mpr ht₃_lt
    let γ_rem : ℝ → ℝ × ℝ := fun s ↦ γ (t₃ + s)
    have hγ_rem_d : ∀ s ∈ Ico 0 T_rem,
        HasDerivWithinAt γ_rem (twSysField f uPlus uMinus α δ ε (γ_rem s)) (Ici 0) s :=
      fun s hs ↦ by
        have hsub : MapsTo (fun r : ℝ ↦ t₃ + r) (Ici 0) (Ici 0) := fun r hr ↦ by
          have : 0 ≤ r := hr; exact add_nonneg ht₃_nonneg this
        have hlin : HasDerivWithinAt (fun r : ℝ ↦ t₃ + r) 1 (Ici 0) s := by
          simpa using ((hasDerivAt_id s).const_add t₃).hasDerivWithinAt
        have hd := (hγ_d (t₃ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).scomp s hlin hsub
        simpa [γ_rem, Function.comp_def, one_smul] using hd
    have hv₃_le : (γ t₃).1 ≤ v₁ := (hγ_mem_Icc t₃ ht₃_mem).1.2
    have hγ_rem_mem : ∀ s ∈ Ico 0 T_rem, (γ_rem s).1 ∈ Ioo uPlus v₁_hi := fun s hs ↦ by
      have hlo := (hγ_mem (t₃ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).1.1
      have hhi : (γ (t₃ + s)).1 ≤ (γ t₃).1 := hanti_le ⟨ht₃_nonneg, ht₃_lt⟩
        ⟨by linarith [hs.1, ht₃_nonneg], by dsimp only [T_rem] at hs; linarith [hs.2]⟩
        (by linarith [hs.1])
      exact ⟨hlo, (hhi.trans hv₃_le).trans_lt hv₁_lt_hi⟩
    have htrap := trap_above_barrier hα hδ hε_pos.le hT_rem
      (h := fun x ↦ B * (x - uPlus)) (h' := fun _ ↦ B) (M_h := B)
      (fun x _ ↦ by simpa using ((hasDerivAt_id x).sub_const uPlus).const_mul B)
      (fun _ _ ↦ (abs_of_pos hB).le) hbar_lin hγ_rem_d hγ_rem_mem
      (by simpa [γ_rem] using ht₃_cross.le)
    have hlow_lim : Tendsto (fun t ↦ -(B * ((γ t).1 - uPlus))) (𝓝[<] T_end) (𝓝 0) := by
      simpa using ((hlim1.sub_const uPlus).const_mul B).neg
    have hev_sand : ∀ᶠ t in 𝓝[<] T_end, -(B * ((γ t).1 - uPlus)) ≤ (γ t).2 ∧ (γ t).2 ≤ 0 := by
      refine eventually_of_mem (Ioo_mem_nhdsLT ht₃_lt) fun t ht ↦ ?_
      have hs_mem : t - t₃ ∈ Ico 0 T_rem :=
        ⟨by linarith [ht.1], by dsimp only [T_rem]; linarith [ht.2]⟩
      have h2 := htrap (t - t₃) hs_mem
      have heq : t₃ + (t - t₃) = t := by ring
      dsimp only [γ_rem] at h2
      rw [heq] at h2
      exact ⟨h2, (hγ_mem t ⟨(ht₃_nonneg.trans_lt ht.1).le, ht.2⟩).2.le⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds
      (hev_sand.mono fun _ h ↦ h.1) (hev_sand.mono fun _ h ↦ h.2)
  refine ⟨hex, fun v hv ↦ ?_⟩
  have hlim_neg := tendsto_deriv_wave_atBot hf hf_pos hu hα hδ hε_pos.le hv
  obtain ⟨t₀, ht₀⟩ := eventually_atBot.mp
    (hlim_neg.eventually (Ioi_mem_nhds (by linarith : -zStar < 0)))
  have hw_ge_zStar : ∀ t : ℝ, -zStar ≤ deriv v t := fun t ↦ by
    set t_lo := min t₀ (t - 1)
    have h_init : -zStar ≤ deriv v t_lo := (ht₀ t_lo (min_le_left _ _)).le
    let γ : ℝ → ℝ × ℝ := fun s ↦ (v (t_lo + s), deriv v (t_lo + s))
    have hγ_d : ∀ s ∈ Ico 0 (t - t_lo + 1),
        HasDerivWithinAt γ (twSysField f uPlus uMinus α δ ε (γ s)) (Ici 0) s := fun s _ ↦ by
      have hg := (isGlobalODESol_of_waveSol hδ.ne' hv).hasDerivAt (t_lo + s)
      have hlin : HasDerivAt (fun r : ℝ ↦ t_lo + r) 1 s := by
        simpa using (hasDerivAt_id s).const_add t_lo
      simpa [γ, Function.comp_def, one_smul] using
        (HasDerivAt.scomp (h := fun r : ℝ ↦ t_lo + r) s hg hlin).hasDerivWithinAt
    have htrap := smdelta_barrier_above_neg_zStar hf hf_pos hu hα hδ hε_pos.le
      (by linarith [min_le_right t₀ (t - 1)] : 0 < t - t_lo + 1) hflux_S hγ_d
      (fun s _ ↦ wave_mem_Ioo hf hf_pos hu hδ hv (t_lo + s)) (by simpa [γ] using h_init)
    have hs_mem : t - t_lo ∈ Ico 0 (t - t_lo + 1) :=
      ⟨by linarith [min_le_right t₀ (t - 1)], by linarith⟩
    have hres := htrap (t - t_lo) hs_mem
    dsimp only [γ] at hres
    rwa [add_sub_cancel] at hres
  have hv₁_mem : v₁ ∈ Set.range v :=
    (wave_range_eq_Ioo hf hf_pos hu hδ hv).symm ▸ ⟨hv₂.trans hv₂₁, hv₁⟩
  have hv₂_mem : v₂ ∈ Set.range v :=
    (wave_range_eq_Ioo hf hf_pos hu hδ hv).symm ▸ ⟨hv₂, hv₂₁.trans hv₁⟩
  obtain ⟨t₁, ht₁⟩ := hv₁_mem
  obtain ⟨t₂, ht₂⟩ := hv₂_mem
  have hanti := wave_strictAnti hf hf_pos hu hδ hv
  have ht₁₂ : t₁ < t₂ := hanti.lt_iff_gt.mp (by rw [ht₁, ht₂]; exact hv₂₁)
  have hγ_d : ∀ t ∈ Icc t₁ t₂,
      HasDerivAt (fun s ↦ (v s, deriv v s))
        (twSysField f uPlus uMinus α δ ε (v t, deriv v t)) t := fun t _ ↦
    (isGlobalODESol_of_waveSol hδ.ne' hv).hasDerivAt t
  have hγ_mem : ∀ t ∈ Icc t₁ t₂, v t ∈ Icc v₂ v₁ ∧ -zStar ≤ deriv v t ∧ deriv v t < 0 :=
    fun t ht ↦ ⟨⟨ht₂ ▸ hanti.antitone ht.2, ht₁ ▸ hanti.antitone ht.1⟩,
      hw_ge_zStar t, deriv_wave_neg hf hf_pos hu hδ hv t⟩
  obtain ⟨t₃, ht₃, ht₃_cross⟩ := smdelta_energy_crossing hf hδ hzStar
    hδ_le hK12 ht₁₂ hγ_d hγ_mem ht₁ ht₂
  have hv₃_le : v t₃ ≤ v₁ := ht₁ ▸ hanti.antitone ht₃.1
  have hbound : ∀ t ≥ t₃, -B ≤ deriv v t / (v t - uPlus) := fun t ht ↦ by
    set T_rem : ℝ := t - t₃ + 1
    have hT_rem : 0 < T_rem := by linarith
    let γ_rem : ℝ → ℝ × ℝ := fun s ↦ (v (t₃ + s), deriv v (t₃ + s))
    have hγ_rem_d : ∀ s ∈ Ico 0 T_rem,
        HasDerivWithinAt γ_rem (twSysField f uPlus uMinus α δ ε (γ_rem s)) (Ici 0) s :=
      fun s _ ↦ by
        have hg := (isGlobalODESol_of_waveSol hδ.ne' hv).hasDerivAt (t₃ + s)
        have hlin : HasDerivAt (fun r : ℝ ↦ t₃ + r) 1 s := by
          simpa using (hasDerivAt_id s).const_add t₃
        simpa [γ_rem, Function.comp_def, one_smul] using
          (HasDerivAt.scomp (h := fun r : ℝ ↦ t₃ + r) s hg hlin).hasDerivWithinAt
    have hγ_rem_mem : ∀ s ∈ Ico 0 T_rem, (γ_rem s).1 ∈ Ioo uPlus v₁_hi := fun s hs ↦ by
      have hlo := (wave_mem_Ioo hf hf_pos hu hδ hv (t₃ + s)).1
      have hhi : v (t₃ + s) ≤ v t₃ := hanti.antitone (by linarith [hs.1])
      exact ⟨hlo, (hhi.trans hv₃_le).trans_lt hv₁_lt_hi⟩
    have htrap := trap_above_barrier hα hδ hε_pos.le hT_rem
      (h := fun x ↦ B * (x - uPlus)) (h' := fun _ ↦ B) (M_h := B)
      (fun x _ ↦ by simpa using ((hasDerivAt_id x).sub_const uPlus).const_mul B)
      (fun _ _ ↦ (abs_of_pos hB).le) hbar_lin hγ_rem_d hγ_rem_mem
      (by simpa [γ_rem] using ht₃_cross.le)
    have hres := htrap (t - t₃) ⟨by linarith, by dsimp only [T_rem]; linarith⟩
    dsimp only [γ_rem] at hres
    rw [add_sub_cancel] at hres
    have hdx : 0 < v t - uPlus := sub_pos.mpr (wave_mem_Ioo hf hf_pos hu hδ hv t).1
    exact (le_div_iff₀ hdx).mpr (by linarith)
  exact approachesMain_of_eventually_slope_gt_chiMinus hf hf_pos hu hα hδ hε_lin hv hχm_lt
    (eventually_atTop.mpr ⟨t₃, hbound⟩)

/-- Theorem `\ref{smdelta}` (Case 1, strict threshold). -/
theorem smdelta_case1 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α ε : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α)
    (hε_cond : (α < 1 / 2 ∧ 0 < ε) ∨ (α = 1 / 2 ∧ maxNegG f uPlus uMinus < ε) ∨
      (1 / 2 < α ∧ hadelerRotheH (maxNegG f uPlus uMinus) α < ε)) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
      IsMonotoneTravellingWave f uPlus uMinus α δ ε ∧
      (∀ v : ℝ → ℝ, IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v →
        ApproachesMainDirection f uPlus uMinus δ ε v) := by
  have hcond' : (α < 1 / 2 ∧ 0 < ε) ∨ (α = 1 / 2 ∧ maxNegG f uPlus uMinus < ε) ∨
      (1 / 2 < α ∧ hadelerRotheH (maxNegG f uPlus uMinus) α ≤ ε) := by
    rcases hε_cond with h | h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h1, h2.le⟩)
  obtain ⟨δ₀, hδ₀, h⟩ := smdelta hf hf_pos hu hα hcond'
  exact ⟨δ₀, hδ₀, fun δ hδ ↦ h δ ⟨hδ.1, hδ.2.le⟩⟩

/-- Theorem `\ref{smdelta}` (Case 2, critical `\alpha > 1/2`, `\epsilon = H(\alpha)`). -/
theorem smdelta_case2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α : ℝ} (hu : uPlus < uMinus)
    (hα : 1 / 2 < α) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
      IsMonotoneTravellingWave f uPlus uMinus α δ (hadelerRotheH (maxNegG f uPlus uMinus) α) ∧
      (∀ v : ℝ → ℝ,
        IsMonotoneTravellingWaveSol f uPlus uMinus α δ
          (hadelerRotheH (maxNegG f uPlus uMinus) α) v →
        ApproachesMainDirection f uPlus uMinus δ (hadelerRotheH (maxNegG f uPlus uMinus) α) v) := by
  obtain ⟨δ₀, hδ₀, h⟩ := smdelta hf hf_pos hu (by linarith)
    (Or.inr (Or.inr ⟨hα, le_rfl⟩))
  exact ⟨δ₀, hδ₀, fun δ hδ ↦ h δ ⟨hδ.1, hδ.2.le⟩⟩

end SmallDeltaExistence

end Papers.arxiv_2408_14631

end
