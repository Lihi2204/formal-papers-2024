module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Bielawski, Łukasz Cholewa, Fryderyk
   Falniowski, "The emergence of chaos in population game dynamics induced by comparisons",
   arXiv:2412.06037, https://arxiv.org/abs/2412.06037. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06037.InnovativeChaos
public import Papers.arxiv_2412_06037.PerturbedPPI

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Chaos for Imitative Game Dynamics and Main Theorem (`arXiv:2412.06037`)

Formalization of Section 4 (`\label{thm:anticoord-chaos}` and Remark 3) and Appendix B
(`\label{app:imitative}`) of Jakub Bielawski, Łukasz Cholewa, and Fryderyk Falniowski,
*The emergence of chaos in population game dynamics induced by comparisons* (`arXiv:2412.06037`,
`revchaos-rev2.tex`): the increasing-decreasing-increasing piecewise linear bimodal family, the
imitative chaotic protocol for $p \in (0, 1/2)$, its dual for $\widetilde{p} \in (1/2, 1)$,
imitative chaos across all $2 \times 2$ anti-coordination games, and the unified main theorem
exposing both innovative and imitative protocols.

## Main declarations

- **Piecewise linear bimodal maps (`Dynamics`)**:
  `Dynamics.plBimodalMap2`, `Dynamics.plBimodalMap2_def`,
  `Dynamics.plBimodalMap2_eq_one_sub_plBimodalMap1`, `Dynamics.continuous_plBimodalMap2`,
  `Dynamics.continuousOn_plBimodalMap2`, `Dynamics.lemma_plBimodalMap2`.
- **Imitative chaotic protocols (`GameTheory`)**:
  `GameTheory.imitChaoticRate`, `GameTheory.imitChaoticRate_def`,
  `GameTheory.prop_imitative_chaos_lt_half`, `GameTheory.imitDualChaoticRate`,
  `GameTheory.imitDualChaoticRate_def`, `GameTheory.prop_imitative_chaos_gt_half`.
- **Simplex lift and main theorems (`GameTheory`)**:
  `GameTheory.simplexUpdateMap_fixedPt_iff_of_isImitativeProtocol`,
  `GameTheory.theorem_anticoord_chaos_imitative`, `GameTheory.theorem_anticoord_chaos`,
  `GameTheory.remark_anticoord_chaos_both_protocols`.

## Source correspondence (`revchaos-rev2.tex`, `arXiv:2412.06037`)

- Appendix B, Step 1 (`\label{cor:lin_bimodal2}`, `\eqref{eq:g_form}`):
  `Dynamics.plBimodalMap2`, `Dynamics.plBimodalMap2_eq_one_sub_plBimodalMap1`,
  `Dynamics.lemma_plBimodalMap2`.
- Appendix B, Step 2 (`\label{prop:f_imit_chaotic}`, `\eqref{eq:map_g_form}`):
  `GameTheory.imitChaoticRate`, `GameTheory.prop_imitative_chaos_lt_half`.
- Appendix B, Step 3 (`\label{prop:chaos_imit_p>}`, `\eqref{def_tilda_switch_imit}`):
  `GameTheory.imitDualChaoticRate`, `GameTheory.prop_imitative_chaos_gt_half`.
- Section 4 (`\label{thm:anticoord-chaos}`, Remark 3):
  `GameTheory.theorem_anticoord_chaos_imitative`, `GameTheory.theorem_anticoord_chaos`,
  `GameTheory.remark_anticoord_chaos_both_protocols`.

-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2412_06037

section Helpers

private lemma exists_lipschitzOnWith_Icc_union {a b c : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (hf₁ : ∃ K₁ : NNReal, LipschitzOnWith K₁ f (Icc a b))
    (hf₂ : ∃ K₂ : NNReal, LipschitzOnWith K₂ f (Icc b c)) :
    ∃ K : NNReal, LipschitzOnWith K f (Icc a c) := by
  obtain ⟨K₁, hK₁_lip⟩ := hf₁; obtain ⟨K₂, hK₂_lip⟩ := hf₂
  let K : NNReal := max K₁ K₂
  refine ⟨K, fun x hx y hy ↦ ?_⟩
  have hK₁ : (K₁ : ENNReal) ≤ K := by exact_mod_cast le_max_left K₁ K₂
  have hK₂ : (K₂ : ENNReal) ≤ K := by exact_mod_cast le_max_right K₁ K₂
  have hcross : ∀ u v : ℝ, u ∈ Icc a b → v ∈ Icc b c →
      edist (f u) (f v) ≤ K * edist u v := fun u v hu hv ↦ by
    have h1 := (hK₁_lip hu ⟨hab, le_rfl⟩).trans (mul_le_mul_of_nonneg_right hK₁ zero_le)
    have h2 := (hK₂_lip ⟨le_rfl, hbc⟩ hv).trans (mul_le_mul_of_nonneg_right hK₂ zero_le)
    have hed : edist u b + edist b v = edist u v := by
      simp only [edist_dist, Real.dist_eq]
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), abs_of_nonpos (sub_nonpos.mpr hu.2),
        abs_of_nonpos (sub_nonpos.mpr hv.1), abs_of_nonpos (sub_nonpos.mpr (hu.2.trans hv.1))]
      ring_nf
    calc edist (f u) (f v) ≤ edist (f u) (f b) + edist (f b) (f v) := edist_triangle _ _ _
      _ ≤ K * edist u b + K * edist b v := add_le_add h1 h2
      _ = K * (edist u b + edist b v) := by rw [← mul_add]
      _ = K * edist u v := by rw [hed]
  rcases le_total x b with hxb | hbx <;> rcases le_total y b with hyb | hby
  · exact (hK₁_lip ⟨hx.1, hxb⟩ ⟨hy.1, hyb⟩).trans (mul_le_mul_of_nonneg_right hK₁ zero_le)
  · exact hcross x y ⟨hx.1, hxb⟩ ⟨hby, hy.2⟩
  · rw [edist_comm (f x) (f y), edist_comm x y]
    exact hcross y x ⟨hy.1, hyb⟩ ⟨hbx, hx.2⟩
  · exact (hK₂_lip ⟨hbx, hx.2⟩ ⟨hby, hy.2⟩).trans (mul_le_mul_of_nonneg_right hK₂ zero_le)

private lemma exists_lipschitzOnWith_inv_Ici {a : ℝ} (ha : 0 < a) :
    ∃ K : NNReal, LipschitzOnWith K (fun x : ℝ ↦ x⁻¹) (Ici a) := by
  let K : NNReal := ⟨1 / a ^ 2, by positivity⟩
  refine ⟨K, fun x hx y hy ↦ ?_⟩
  simp only [edist_dist, Real.dist_eq]
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hx0 : 0 < x := ha.trans_le hx
  have hy0 : 0 < y := ha.trans_le hy
  have hxy : x⁻¹ - y⁻¹ = (y - x) / (x * y) := by field_simp [hx0.ne', hy0.ne']
  rw [hxy, abs_div, abs_sub_comm y x, abs_of_pos (mul_pos hx0 hy0), div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (by
    change (x * y)⁻¹ ≤ 1 / a ^ 2; rw [one_div]
    exact inv_anti₀ (sq_pos_of_pos ha) (by nlinarith [mem_Ici.mp hx, mem_Ici.mp hy]))
    (abs_nonneg _)

private lemma exists_lipschitzOnWith_inv_one_sub_Iic {b : ℝ} (hb : b < 1) :
    ∃ K : NNReal, LipschitzOnWith K (fun x : ℝ ↦ (1 - x)⁻¹) (Iic b) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_inv_Ici (sub_pos.mpr hb)
  refine ⟨K, fun x hx y hy ↦ ?_⟩
  have hed : edist (1 - x) (1 - y) = edist x y := by
    simp only [edist_dist, Real.dist_eq, show (1 - x) - (1 - y) = -(x - y) by ring, abs_neg]
  simpa only [hed] using hK (sub_le_sub_left hx 1) (sub_le_sub_left hy 1)

private lemma exists_lipschitzOnWith_mul_of_bdd {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : ∃ Kf : NNReal, LipschitzOnWith Kf f s) (hg : ∃ Kg : NNReal, LipschitzOnWith Kg g s)
    (hfb : ∃ Mf : ℝ, 0 ≤ Mf ∧ ∀ x ∈ s, |f x| ≤ Mf)
    (hgb : ∃ Mg : ℝ, 0 ≤ Mg ∧ ∀ x ∈ s, |g x| ≤ Mg) :
    ∃ K : NNReal, LipschitzOnWith K (fun x ↦ f x * g x) s := by
  obtain ⟨Kf, hf_lip⟩ := hf; obtain ⟨Kg, hg_lip⟩ := hg
  obtain ⟨Mf, hMf, hfb⟩ := hfb; obtain ⟨Mg, hMg, hgb⟩ := hgb
  let Mf' : NNReal := ⟨Mf, hMf⟩
  let Mg' : NNReal := ⟨Mg, hMg⟩
  let K : NNReal := Kf * Mg' + Mf' * Kg
  refine ⟨K, fun x hx y hy ↦ ?_⟩
  have hfx : edist (f x) (f y) ≤ Kf * edist x y := hf_lip hx hy
  have hgx : edist (g x) (g y) ≤ Kg * edist x y := hg_lip hx hy
  simp only [edist_dist, Real.dist_eq] at hfx hgx ⊢
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hfx' : |f x - f y| ≤ Kf * |x - y| := by
    rwa [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg Kf),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfx
  have hgx' : |g x - g y| ≤ Kg * |x - y| := by
    rwa [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg Kg),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hgx
  have hid : f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) := by ring
  calc |f x * g x - f y * g y|
      ≤ |(f x - f y) * g x| + |f y * (g x - g y)| := by rw [hid]; exact abs_add_le _ _
    _ = |f x - f y| * |g x| + |f y| * |g x - g y| := by rw [abs_mul, abs_mul]
    _ ≤ (Kf * |x - y|) * Mg + Mf * (Kg * |x - y|) :=
        add_le_add (mul_le_mul hfx' (hgb x hx) (abs_nonneg _) (by positivity))
          (mul_le_mul (hfb y hy) hgx' (abs_nonneg _) (by positivity))
    _ = (K : ℝ) * |x - y| := by
        dsimp only [K]
        rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul,
          show (Mf' : ℝ) = Mf from rfl, show (Mg' : ℝ) = Mg from rfl]
        ring

private lemma exists_lipschitzOnWith_inv_mul_one_sub_inv {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∃ K : NNReal, LipschitzOnWith K (fun x : ℝ ↦ x⁻¹ * (1 - x)⁻¹) (Icc a b) := by
  obtain ⟨K₁, hK₁⟩ := exists_lipschitzOnWith_inv_Ici ha
  obtain ⟨K₂, hK₂⟩ := exists_lipschitzOnWith_inv_one_sub_Iic hb
  exact exists_lipschitzOnWith_mul_of_bdd ⟨K₁, hK₁.mono fun _ hx ↦ hx.1⟩
    ⟨K₂, hK₂.mono fun _ hx ↦ hx.2⟩
    ⟨1 / a, by positivity, fun x hx ↦ by
      rw [abs_of_nonneg (inv_nonneg.mpr (ha.le.trans hx.1)), one_div]; exact inv_anti₀ ha hx.1⟩
    ⟨1 / (1 - b), by positivity, fun x hx ↦ by
      rw [abs_of_nonneg (inv_nonneg.mpr (by linarith [hx.2])), one_div]
      exact inv_anti₀ (sub_pos.mpr hb) (by linarith [hx.2])⟩

private lemma exists_lipschitzOnWith_affine_mul_inv_one_sub_inv {c d a b : ℝ}
    (ha : 0 < a) (hb : b < 1) :
    ∃ K : NNReal, LipschitzOnWith K
      (fun x : ℝ ↦ (c * (x - d)) * (x⁻¹ * (1 - x)⁻¹)) (Icc a b) := by
  refine exists_lipschitzOnWith_mul_of_bdd
    ⟨‖c‖₊, fun x _ y _ ↦ ?_⟩ (exists_lipschitzOnWith_inv_mul_one_sub_inv ha hb)
    ⟨|c| * (max |a - d| |b - d|), by positivity, fun x hx ↦ ?_⟩
    ⟨1 / (a * (1 - b)), by positivity, fun x hx ↦ ?_⟩
  · simp only [edist_dist, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by
      rw [show c * (x - d) - c * (y - d) = c * (x - y) by ring, abs_mul]; rfl)
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    rw [abs_le]
    exact ⟨by linarith [hx.1, hx.2, neg_abs_le (a - d), le_max_left |a - d| |b - d|],
      by linarith [hx.1, hx.2, le_abs_self (b - d), le_max_right |a - d| |b - d|]⟩
  · have hx0 : 0 < x := ha.trans_le hx.1
    have h1x : 0 < 1 - x := by linarith [hx.2]
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hx0.le) (inv_nonneg.mpr h1x.le)),
      ← mul_inv, one_div]
    exact inv_anti₀ (mul_pos ha (sub_pos.mpr hb))
      (mul_le_mul hx.1 (by linarith [hx.2]) (sub_pos.mpr hb).le hx0.le)

private lemma exists_lipschitzOnWith_const_mul_inv_Icc {c a b : ℝ} (ha : 0 < a) :
    ∃ K : NNReal, LipschitzOnWith K (fun x : ℝ ↦ c * x⁻¹) (Icc a b) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_inv_Ici ha
  refine ⟨‖c‖₊ * K, fun x hx y hy ↦ ?_⟩
  have hsub := hK hx.1 hy.1
  simp only [edist_dist, Real.dist_eq] at hsub ⊢
  rw [show c * x⁻¹ - c * y⁻¹ = c * (x⁻¹ - y⁻¹) by ring, abs_mul, ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.coe_mul, ← Real.norm_eq_abs, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal, mul_assoc]
  exact mul_le_mul_of_nonneg_left hsub (by positivity)

private lemma exists_lipschitzOnWith_const_mul_inv_one_sub_Icc {c a b : ℝ} (hb : b < 1) :
    ∃ K : NNReal, LipschitzOnWith K (fun x : ℝ ↦ c * (1 - x)⁻¹) (Icc a b) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_inv_one_sub_Iic hb
  refine ⟨‖c‖₊ * K, fun x hx y hy ↦ ?_⟩
  have hsub := hK hx.2 hy.2
  simp only [edist_dist, Real.dist_eq] at hsub ⊢
  rw [show c * (1 - x)⁻¹ - c * (1 - y)⁻¹ = c * ((1 - x)⁻¹ - (1 - y)⁻¹) by ring, abs_mul,
    ENNReal.ofReal_mul (abs_nonneg _), ENNReal.coe_mul, ← Real.norm_eq_abs, ← coe_nnNorm,
    ENNReal.ofReal_coe_nnreal, mul_assoc]
  exact mul_le_mul_of_nonneg_left hsub (by positivity)

private lemma exists_lipschitzOnWith_zero_left {a b : ℝ} {f : ℝ → ℝ}
    (hf0 : ∀ x ∈ Icc a b, x < b → f x = 0) (hfb : f b = 0) :
    ∃ K : NNReal, LipschitzOnWith K f (Icc a b) :=
  ⟨0, fun x hx y hy ↦ by
    have hx0 : f x = 0 := (eq_or_lt_of_le hx.2).elim (fun h ↦ h ▸ hfb) (hf0 x hx)
    have hy0 : f y = 0 := (eq_or_lt_of_le hy.2).elim (fun h ↦ h ▸ hfb) (hf0 y hy)
    simp [hx0, hy0]⟩

private lemma isLocalMax_of_strictMonoOn_strictAntiOn {f : ℝ → ℝ} {u a v : ℝ}
    (hua : u < a) (hav : a < v)
    (hmono : StrictMonoOn f (Icc u a)) (hanti : StrictAntiOn f (Icc a v)) :
    IsLocalMax f a :=
  Filter.eventually_of_mem (Ioo_mem_nhds hua hav) fun _ hx ↦ (le_or_gt _ a).elim
    (fun h ↦ hmono.monotoneOn ⟨hx.1.le, h⟩ ⟨hua.le, le_rfl⟩ h)
    (fun h ↦ hanti.antitoneOn ⟨le_rfl, hav.le⟩ ⟨h.le, hx.2.le⟩ h.le)

private lemma isLocalMin_of_strictAntiOn_strictMonoOn {f : ℝ → ℝ} {u a v : ℝ}
    (hua : u < a) (hav : a < v)
    (hanti : StrictAntiOn f (Icc u a)) (hmono : StrictMonoOn f (Icc a v)) :
    IsLocalMin f a :=
  Filter.eventually_of_mem (Ioo_mem_nhds hua hav) fun _ hx ↦ (le_or_gt _ a).elim
    (fun h ↦ hanti.antitoneOn ⟨hx.1.le, h⟩ ⟨hua.le, le_rfl⟩ h)
    (fun h ↦ hmono.monotoneOn ⟨le_rfl, hav.le⟩ ⟨h.le, hx.2.le⟩ h.le)

private lemma strictAntiOn_reflect_Icc {a b : ℝ} {f g : ℝ → ℝ}
    (hconj : ∀ x ∈ Icc a b, g x = 1 - f (1 - x))
    (hanti : StrictAntiOn f (Icc (1 - b) (1 - a))) :
    StrictAntiOn g (Icc a b) := fun x hx y hy hxy ↦ by
  rw [hconj x hx, hconj y hy]
  linarith [hanti ⟨sub_le_sub_left hy.2 1, sub_le_sub_left hy.1 1⟩
    ⟨sub_le_sub_left hx.2 1, sub_le_sub_left hx.1 1⟩ (sub_lt_sub_left hxy 1)]

private lemma strictMonoOn_reflect_Icc {a b : ℝ} {f g : ℝ → ℝ}
    (hconj : ∀ x ∈ Icc a b, g x = 1 - f (1 - x))
    (hmono : StrictMonoOn f (Icc (1 - b) (1 - a))) :
    StrictMonoOn g (Icc a b) := fun x hx y hy hxy ↦ by
  rw [hconj x hx, hconj y hy]
  linarith [hmono ⟨sub_le_sub_left hy.2 1, sub_le_sub_left hy.1 1⟩
    ⟨sub_le_sub_left hx.2 1, sub_le_sub_left hx.1 1⟩ (sub_lt_sub_left hxy 1)]

private lemma isLocalMin_reflect_Icc {c : ℝ} {f g : ℝ → ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) (hconj : ∀ x ∈ Icc (0 : ℝ) 1, g x = 1 - f (1 - x))
    (hmax : IsLocalMax f (1 - c)) : IsLocalMin g c := by
  have hev : ∀ᶠ x in 𝓝 c, x ∈ Ioo (0 : ℝ) 1 ∧ f (1 - x) ≤ f (1 - c) :=
    Filter.Eventually.and (Ioo_mem_nhds hc.1 hc.2)
      ((continuous_const.sub continuous_id).continuousAt.tendsto.eventually hmax)
  exact hev.mono fun x ⟨hx, hfx⟩ ↦ by
    rw [hconj c (Ioo_subset_Icc_self hc), hconj x (Ioo_subset_Icc_self hx)]; linarith

private lemma isLocalMax_reflect_Icc {c : ℝ} {f g : ℝ → ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) (hconj : ∀ x ∈ Icc (0 : ℝ) 1, g x = 1 - f (1 - x))
    (hmin : IsLocalMin f (1 - c)) : IsLocalMax g c := by
  have hev : ∀ᶠ x in 𝓝 c, x ∈ Ioo (0 : ℝ) 1 ∧ f (1 - c) ≤ f (1 - x) :=
    Filter.Eventually.and (Ioo_mem_nhds hc.1 hc.2)
      ((continuous_const.sub continuous_id).continuousAt.tendsto.eventually hmin)
  exact hev.mono fun x ⟨hx, hfx⟩ ↦ by
    rw [hconj c (Ioo_subset_Icc_self hc), hconj x (Ioo_subset_Icc_self hx)]; linarith

end Helpers

namespace Dynamics

open _root_.Dynamics

section PiecewiseLinearBimodal2

/-- Increasing-decreasing-increasing piecewise linear bimodal map with critical points
$c_l < c_r$, fixed endpoints $f(0) = 0$ and $f(1) = 1$, peak $f(c_l) = 1$, and middle-lap
slope $-\beta_2$. -/
noncomputable def plBimodalMap2 (c_l c_r β₂ x : ℝ) : ℝ :=
  if x < c_l then x / c_l
  else if x < c_r then 1 - β₂ * (x - c_l)
  else 1 - β₂ * (c_r - c_l) * (1 - (x - c_r) / (1 - c_r))

/-- Definitional equality for `Dynamics.plBimodalMap2`. -/
theorem plBimodalMap2_def (c_l c_r β₂ x : ℝ) :
    plBimodalMap2 c_l c_r β₂ x =
      if x < c_l then x / c_l
      else if x < c_r then 1 - β₂ * (x - c_l)
      else 1 - β₂ * (c_r - c_l) * (1 - (x - c_r) / (1 - c_r)) := rfl

/-- Left-branch evaluation of `Dynamics.plBimodalMap2` for $x < c_l$. -/
theorem plBimodalMap2_of_lt {c_l c_r β₂ x : ℝ} (hx : x < c_l) :
    plBimodalMap2 c_l c_r β₂ x = x / c_l := by
  simp [plBimodalMap2_def, hx]

/-- Extended left-branch evaluation of `Dynamics.plBimodalMap2` for $x \le c_l$ when
$c_l \ne 0$ and $c_l \le c_r$. -/
theorem plBimodalMap2_of_le_left {c_l c_r β₂ x : ℝ} (hc0 : c_l ≠ 0) (hclr : c_l ≤ c_r)
    (hx : x ≤ c_l) : plBimodalMap2 c_l c_r β₂ x = x / c_l := by
  rcases lt_or_eq_of_le hx with hlt | rfl
  · exact plBimodalMap2_of_lt hlt
  · rcases lt_or_eq_of_le hclr with hlt | rfl
    · simp [plBimodalMap2_def, hlt, div_self hc0]
    · simp [plBimodalMap2_def, div_self hc0]

/-- Middle-branch evaluation of `Dynamics.plBimodalMap2` for $c_l \le x < c_r$. -/
theorem plBimodalMap2_of_mem_Ico {c_l c_r β₂ x : ℝ} (hx₁ : c_l ≤ x) (hx₂ : x < c_r) :
    plBimodalMap2 c_l c_r β₂ x = 1 - β₂ * (x - c_l) := by
  simp [plBimodalMap2_def, not_lt.mpr hx₁, hx₂]

/-- Extended middle-branch evaluation of `Dynamics.plBimodalMap2` on $[c_l, c_r]$. -/
theorem plBimodalMap2_of_mem_Icc {c_l c_r β₂ x : ℝ} (hx₁ : c_l ≤ x) (hx₂ : x ≤ c_r) :
    plBimodalMap2 c_l c_r β₂ x = 1 - β₂ * (x - c_l) := by
  rcases lt_or_eq_of_le hx₂ with hlt | rfl
  · exact plBimodalMap2_of_mem_Ico hx₁ hlt
  · simp [plBimodalMap2_def, not_lt.mpr hx₁]

/-- Right-branch evaluation of `Dynamics.plBimodalMap2` for $c_r \le x$ when $c_l \le c_r$. -/
theorem plBimodalMap2_of_le {c_l c_r β₂ x : ℝ} (hclr : c_l ≤ c_r) (hx : c_r ≤ x) :
    plBimodalMap2 c_l c_r β₂ x = 1 - β₂ * (c_r - c_l) * (1 - (x - c_r) / (1 - c_r)) := by
  simp [plBimodalMap2_def, not_lt.mpr (hclr.trans hx), not_lt.mpr hx]

/-- Value of `Dynamics.plBimodalMap2` at the left critical point $c_l$ when $c_l \le c_r$. -/
@[simp]
theorem plBimodalMap2_at_left {c_l c_r : ℝ} (hclr : c_l ≤ c_r) (β₂ : ℝ) :
    plBimodalMap2 c_l c_r β₂ c_l = 1 := by
  rw [plBimodalMap2_of_mem_Icc le_rfl hclr, sub_self, mul_zero, sub_zero]

/-- Value of `Dynamics.plBimodalMap2` at the right critical point $c_r$ when $c_l \le c_r$. -/
@[simp]
theorem plBimodalMap2_at_right {c_l c_r : ℝ} (hclr : c_l ≤ c_r) (β₂ : ℝ) :
    plBimodalMap2 c_l c_r β₂ c_r = 1 - β₂ * (c_r - c_l) := by
  rw [plBimodalMap2_of_mem_Icc hclr le_rfl]

/-- Relation between `Dynamics.plBimodalMap2` and `1 - Dynamics.plBimodalMap1` whenever
$0 < c_l < c_r < 1$. -/
theorem plBimodalMap2_eq_one_sub_plBimodalMap1 {c_l c_r : ℝ} (hc0 : 0 < c_l)
    (hclr : c_l < c_r) (hcr1 : c_r < 1) (β₂ x : ℝ) :
    plBimodalMap2 c_l c_r β₂ x =
      1 - plBimodalMap1 c_l c_r (-1 / c_l) β₂ (-β₂ * (c_r - c_l) / (1 - c_r)) x := by
  have h1cr : 1 - c_r ≠ 0 := by linarith
  rcases lt_or_ge x c_l with h1 | h1
  · rw [plBimodalMap2_of_lt h1, plBimodalMap1_of_lt h1]
    field_simp [hc0.ne']; ring
  · rcases lt_or_ge x c_r with h2 | h2
    · rw [plBimodalMap2_of_mem_Ico h1 h2, plBimodalMap1_of_mem_Ico h1 h2]
    · rw [plBimodalMap2_of_le hclr.le h2, plBimodalMap1_of_le hclr.le h2]
      field_simp [h1cr]; ring

/-- Global continuity of `Dynamics.plBimodalMap2` whenever $0 < c_l < c_r < 1$. -/
theorem continuous_plBimodalMap2 {c_l c_r : ℝ} (hc0 : 0 < c_l) (hclr : c_l < c_r)
    (hcr1 : c_r < 1) (β₂ : ℝ) : Continuous (plBimodalMap2 c_l c_r β₂) := by
  have heq : plBimodalMap2 c_l c_r β₂ = fun x ↦
      1 - plBimodalMap1 c_l c_r (-1 / c_l) β₂ (-β₂ * (c_r - c_l) / (1 - c_r)) x :=
    funext (plBimodalMap2_eq_one_sub_plBimodalMap1 hc0 hclr hcr1 β₂)
  rw [heq]
  exact continuous_const.sub (continuous_plBimodalMap1 hclr.le _ _ _)

/-- Continuity on `[0, 1]` of `Dynamics.plBimodalMap2` whenever $0 < c_l < c_r < 1$. -/
theorem continuousOn_plBimodalMap2 {c_l c_r : ℝ} (hc0 : 0 < c_l) (hclr : c_l < c_r)
    (hcr1 : c_r < 1) (β₂ : ℝ) : ContinuousOn (plBimodalMap2 c_l c_r β₂) (Icc 0 1) :=
  (continuous_plBimodalMap2 hc0 hclr hcr1 β₂).continuousOn

/-- Bimodal properties, local extrema, period-3 condition, all minimal periods $n \ge 1$,
Li–Yorke chaos, and topological entropy lower bound $(\log 2)/3$ for `Dynamics.plBimodalMap2`. -/
theorem lemma_plBimodalMap2 {c_l c_r β₂ : ℝ} (hc0 : 0 < c_l) (hclr : c_l < c_r)
    (hcr1 : c_r < 1) (hβ₂ : β₂ ∈ Ioc ((1 - c_l) / (c_r - c_l)) (1 / (c_r - c_l))) :
    ContinuousOn (plBimodalMap2 c_l c_r β₂) (Icc 0 1) ∧
    MapsTo (plBimodalMap2 c_l c_r β₂) (Icc 0 1) (Icc 0 1) ∧
    StrictMonoOn (plBimodalMap2 c_l c_r β₂) (Icc 0 c_l) ∧
    StrictAntiOn (plBimodalMap2 c_l c_r β₂) (Icc c_l c_r) ∧
    StrictMonoOn (plBimodalMap2 c_l c_r β₂) (Icc c_r 1) ∧
    IsLocalMax (plBimodalMap2 c_l c_r β₂) c_l ∧
    IsLocalMin (plBimodalMap2 c_l c_r β₂) c_r ∧
    plBimodalMap2 c_l c_r β₂ 0 = 0 ∧
    plBimodalMap2 c_l c_r β₂ 1 = 1 ∧
    plBimodalMap2 c_l c_r β₂ c_l = 1 ∧
    plBimodalMap2 c_l c_r β₂ c_r ∈ Ico 0 c_l ∧
    (∃ x ∈ Ioo c_l c_r,
      plBimodalMap2 c_l c_r β₂ x < x ∧
      x < (plBimodalMap2 c_l c_r β₂)^[3] x) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1,
      Function.minimalPeriod (plBimodalMap2 c_l c_r β₂) z = n) ∧
    IsLiYorkeChaoticOn (plBimodalMap2 c_l c_r β₂) (Icc 0 1) ∧
    ((Real.log 2 / 3 : ℝ) : EReal) ≤
      coverEntropy (plBimodalMap2 c_l c_r β₂) (Icc 0 1) := by
  have hdiff_pos : 0 < c_r - c_l := sub_pos.mpr hclr
  have h1cr_pos : 0 < 1 - c_r := sub_pos.mpr hcr1
  have h1cl_pos : 0 < 1 - c_l := by linarith
  have hβ₂_pos : 0 < β₂ := lt_trans (div_pos h1cl_pos hdiff_pos) hβ₂.1
  have hf_cont := continuousOn_plBimodalMap2 hc0 hclr hcr1 β₂
  have hf0 : plBimodalMap2 c_l c_r β₂ 0 = 0 := by
    rw [plBimodalMap2_of_lt hc0, zero_div]
  have hf1 : plBimodalMap2 c_l c_r β₂ 1 = 1 := by
    rw [plBimodalMap2_of_le hclr.le hcr1.le, div_self h1cr_pos.ne']; ring
  have hf_cl : plBimodalMap2 c_l c_r β₂ c_l = 1 := plBimodalMap2_at_left hclr.le β₂
  have hprod_gt : 1 - c_l < β₂ * (c_r - c_l) := by
    have hmul := mul_lt_mul_of_pos_right hβ₂.1 hdiff_pos
    rwa [div_mul_cancel₀ _ hdiff_pos.ne'] at hmul
  have hprod_le : β₂ * (c_r - c_l) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hβ₂.2 hdiff_pos.le
    rwa [div_mul_cancel₀ _ hdiff_pos.ne'] at hmul
  have hf_cr_mem : plBimodalMap2 c_l c_r β₂ c_r ∈ Ico 0 c_l := by
    rw [plBimodalMap2_at_right hclr.le]; exact ⟨by linarith, by linarith⟩
  have hmono1 : StrictMonoOn (plBimodalMap2 c_l c_r β₂) (Icc 0 c_l) :=
    fun x hx y hy hxy ↦ by
      rw [plBimodalMap2_of_le_left hc0.ne' hclr.le hx.2,
        plBimodalMap2_of_le_left hc0.ne' hclr.le hy.2]
      exact div_lt_div_of_pos_right hxy hc0
  have hanti2 : StrictAntiOn (plBimodalMap2 c_l c_r β₂) (Icc c_l c_r) :=
    fun x hx y hy hxy ↦ by
      rw [plBimodalMap2_of_mem_Icc hx.1 hx.2, plBimodalMap2_of_mem_Icc hy.1 hy.2]
      linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hxy c_l) hβ₂_pos]
  have hmono3 : StrictMonoOn (plBimodalMap2 c_l c_r β₂) (Icc c_r 1) :=
    fun x hx y hy hxy ↦ by
      rw [plBimodalMap2_of_le hclr.le hx.1, plBimodalMap2_of_le hclr.le hy.1]
      have hdiv : (x - c_r) / (1 - c_r) < (y - c_r) / (1 - c_r) :=
        div_lt_div_of_pos_right (sub_lt_sub_right hxy c_r) h1cr_pos
      nlinarith [mul_pos hβ₂_pos hdiff_pos]
  have hf_maps : MapsTo (plBimodalMap2 c_l c_r β₂) (Icc 0 1) (Icc 0 1) := fun x hx ↦ by
    rcases le_or_gt x c_l with h1 | h1
    · exact ⟨hf0 ▸ hmono1.monotoneOn ⟨le_rfl, hc0.le⟩ ⟨hx.1, h1⟩ hx.1,
        hf_cl ▸ hmono1.monotoneOn ⟨hx.1, h1⟩ ⟨hc0.le, le_rfl⟩ h1⟩
    · rcases le_or_gt x c_r with h2 | h2
      · exact ⟨hf_cr_mem.1.trans (hanti2.antitoneOn ⟨h1.le, h2⟩ ⟨hclr.le, le_rfl⟩ h2),
          (hanti2.antitoneOn ⟨le_rfl, hclr.le⟩ ⟨h1.le, h2⟩ h1.le).trans hf_cl.le⟩
      · exact ⟨hf_cr_mem.1.trans (hmono3.monotoneOn ⟨le_rfl, hcr1.le⟩ ⟨h2.le, hx.2⟩ h2.le),
          hf1 ▸ hmono3.monotoneOn ⟨h2.le, hx.2⟩ ⟨hcr1.le, le_rfl⟩ hx.2⟩
  have hlmax := isLocalMax_of_strictMonoOn_strictAntiOn hc0 hclr hmono1 hanti2
  have hlmin := isLocalMin_of_strictAntiOn_strictMonoOn hclr hcr1 hanti2 hmono3
  have hf2 : c_r < (plBimodalMap2 c_l c_r β₂)^[2] c_l := by
    change c_r < plBimodalMap2 c_l c_r β₂ (plBimodalMap2 c_l c_r β₂ c_l)
    rwa [hf_cl, hf1]
  have hcond : (plBimodalMap2 c_l c_r β₂ c_r < c_l ∧
        c_r < plBimodalMap2 c_l c_r β₂ c_l) ∨
      (c_l < plBimodalMap2 c_l c_r β₂ c_r ∧
        plBimodalMap2 c_l c_r β₂ c_l < c_l) :=
    Or.inl ⟨hf_cr_mem.2, hf_cl ▸ hcr1⟩
  have hex := exists_apply_lt_self_lt_iterate_three_of_chaos_cond
    hf_cont hc0.le hclr hcr1.le hf2 hcond
  obtain ⟨hper, hchaos, hent⟩ := chaos_and_all_periods_of_chaos_cond
    hf_cont hf_maps hc0.le hclr hcr1.le hf2 hcond
  exact ⟨hf_cont, hf_maps, hmono1, hanti2, hmono3, hlmax, hlmin, hf0, hf1, hf_cl, hf_cr_mem,
    hex, hper, hchaos, hent⟩

end PiecewiseLinearBimodal2

end Dynamics

namespace GameTheory

section ImitativeLtHalf

/-- Conditional imitation rates $r_{ij}(x)$ constructing chaotic imitative dynamics for
$2 \times 2$ anti-coordination games with interior Nash equilibrium $p \in (0, 1/2)$. -/
noncomputable def imitChaoticRate (p : ℝ) (i j : Fin 2) (x : ℝ) : ℝ :=
  if i = 0 ∧ j = 1 then
    if x < p then 0
    else if x < p + p ^ 2 / 2 then (x - p) * (2 - p) / (p * x * (1 - x))
    else p * (p - 2) / ((p ^ 2 + 2 * p - 2) * x)
  else if i = 1 ∧ j = 0 then
    if x < p / 2 then (2 - p) / (p * (1 - x))
    else if x < p then (x - p) * (p - 2) / (p * x * (1 - x))
    else 0
  else 0

/-- Definitional equality for `GameTheory.imitChaoticRate`. -/
theorem imitChaoticRate_def (p : ℝ) (i j : Fin 2) (x : ℝ) :
    imitChaoticRate p i j x =
      if i = 0 ∧ j = 1 then
        if x < p then 0
        else if x < p + p ^ 2 / 2 then (x - p) * (2 - p) / (p * x * (1 - x))
        else p * (p - 2) / ((p ^ 2 + 2 * p - 2) * x)
      else if i = 1 ∧ j = 0 then
        if x < p / 2 then (2 - p) / (p * (1 - x))
        else if x < p then (x - p) * (p - 2) / (p * x * (1 - x))
        else 0
      else 0 := rfl

/-- Diagonal evaluation of `GameTheory.imitChaoticRate` is identically zero. -/
@[simp]
theorem imitChaoticRate_diag (p : ℝ) (i : Fin 2) (x : ℝ) :
    imitChaoticRate p i i x = 0 := by
  fin_cases i <;> simp [imitChaoticRate_def]

/-- First-branch evaluation of `GameTheory.imitChaoticRate` for $(0, 1)$ when $x < p$. -/
theorem imitChaoticRate_zero_one_of_lt {p x : ℝ} (hx : x < p) :
    imitChaoticRate p 0 1 x = 0 := by
  simp [imitChaoticRate_def, hx]

/-- Second-branch evaluation of `GameTheory.imitChaoticRate` for $(0, 1)$ when
$p \le x < p + p^2 / 2$. -/
theorem imitChaoticRate_zero_one_of_mem_Ico {p x : ℝ} (hx₁ : p ≤ x) (hx₂ : x < p + p ^ 2 / 2) :
    imitChaoticRate p 0 1 x = (x - p) * (2 - p) / (p * x * (1 - x)) := by
  simp [imitChaoticRate_def, not_lt.mpr hx₁, hx₂]

/-- Third-branch evaluation of `GameTheory.imitChaoticRate` for $(0, 1)$ when
$p + p^2 / 2 \le x$ and $0 < p$. -/
theorem imitChaoticRate_zero_one_of_le {p x : ℝ} (hp0 : 0 < p) (hx : p + p ^ 2 / 2 ≤ x) :
    imitChaoticRate p 0 1 x = p * (p - 2) / ((p ^ 2 + 2 * p - 2) * x) := by
  have hp_lt : p < p + p ^ 2 / 2 := by nlinarith [sq_pos_of_pos hp0]
  simp [imitChaoticRate_def, not_lt.mpr (hp_lt.le.trans hx), not_lt.mpr hx]

/-- First-branch evaluation of `GameTheory.imitChaoticRate` for $(1, 0)$ when $x < p / 2$. -/
theorem imitChaoticRate_one_zero_of_lt {p x : ℝ} (hx : x < p / 2) :
    imitChaoticRate p 1 0 x = (2 - p) / (p * (1 - x)) := by
  simp [imitChaoticRate_def, hx]

/-- Second-branch evaluation of `GameTheory.imitChaoticRate` for $(1, 0)$ when
$p / 2 \le x < p$. -/
theorem imitChaoticRate_one_zero_of_mem_Ico {p x : ℝ} (hx₁ : p / 2 ≤ x) (hx₂ : x < p) :
    imitChaoticRate p 1 0 x = (x - p) * (p - 2) / (p * x * (1 - x)) := by
  simp [imitChaoticRate_def, not_lt.mpr hx₁, hx₂]

/-- Third-branch evaluation of `GameTheory.imitChaoticRate` for $(1, 0)$ when $p \le x$
and $0 < p$. -/
theorem imitChaoticRate_one_zero_of_le {p x : ℝ} (hp0 : 0 < p) (hx : p ≤ x) :
    imitChaoticRate p 1 0 x = 0 := by
  have hp_lt : p / 2 < p := by linarith
  simp [imitChaoticRate_def, not_lt.mpr (hp_lt.le.trans hx), not_lt.mpr hx]

private lemma imitChaoticRate_zero_one_mid_eq {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hx₁ : p ≤ x) (hx₂ : x ≤ p + p ^ 2 / 2) :
    imitChaoticRate p 0 1 x = ((2 - p) / p * (x - p)) * (x⁻¹ * (1 - x)⁻¹) := by
  have hx0 : x ≠ 0 := (hp0.trans_le hx₁).ne'
  have h1x : 1 - x ≠ 0 := by nlinarith [hx₂, hp1]
  have hden : p ^ 2 + 2 * p - 2 ≠ 0 := by nlinarith [hp0, hp1]
  rcases eq_or_lt_of_le hx₂ with rfl | hlt
  · have h1cr : 1 - (p + p ^ 2 / 2) = -(p ^ 2 + 2 * p - 2) / 2 := by ring
    rw [imitChaoticRate_zero_one_of_le hp0 le_rfl, h1cr]
    field_simp [hp0.ne', hx0, hden]; ring
  · rw [imitChaoticRate_zero_one_of_mem_Ico hx₁ hlt]
    field_simp [hp0.ne', hx0, h1x]

private lemma imitChaoticRate_one_zero_mid_eq {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hx₁ : p / 2 ≤ x) (hx₂ : x ≤ p) :
    imitChaoticRate p 1 0 x = ((p - 2) / p * (x - p)) * (x⁻¹ * (1 - x)⁻¹) := by
  have hx0 : x ≠ 0 := ((half_pos hp0).trans_le hx₁).ne'
  have h1x : 1 - x ≠ 0 := by linarith [hx₂, hp1]
  rcases eq_or_lt_of_le hx₂ with rfl | hlt
  · rw [imitChaoticRate_one_zero_of_le hp0 le_rfl]; ring
  · rw [imitChaoticRate_one_zero_of_mem_Ico hx₁ hlt]
    field_simp [hp0.ne', hx0, h1x]

private lemma isImitativeProtocol_imitChaoticRate {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) (hp : antiCoordEqProb M < 1 / 2) :
    IsImitativeProtocol M (imitChaoticRate (antiCoordEqProb M)) := by
  set p := antiCoordEqProb M
  have hp0 : 0 < p := (antiCoordEqProb_mem_Ioo hM).1
  have hcr1 : p + p ^ 2 / 2 < 1 := by nlinarith
  have hquad_neg : p ^ 2 + 2 * p - 2 < 0 := by nlinarith
  have hr_nn : ∀ i j : Fin 2, ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ imitChaoticRate p i j x := by
    intro i j x hx; revert i j; rw [Fin.forall_fin_two]; constructor <;> rw [Fin.forall_fin_two]
    · refine ⟨by simp, ?_⟩
      rcases lt_or_ge x p with h1 | h1
      · rw [imitChaoticRate_zero_one_of_lt h1]
      · rcases lt_or_ge x (p + p ^ 2 / 2) with h2 | h2
        · rw [imitChaoticRate_zero_one_of_mem_Ico h1 h2]
          exact div_nonneg (mul_nonneg (sub_nonneg.mpr h1) (by linarith))
            (mul_nonneg (mul_nonneg hp0.le (hp0.le.trans h1)) (sub_nonneg.mpr hx.2))
        · rw [imitChaoticRate_zero_one_of_le hp0 h2]
          exact div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hp0.le (by linarith))
            (mul_nonpos_of_nonpos_of_nonneg hquad_neg.le (by linarith [hx.1]))
    · refine ⟨?_, by simp⟩
      rcases lt_or_ge x (p / 2) with h1 | h1
      · rw [imitChaoticRate_one_zero_of_lt h1]
        exact div_nonneg (by linarith) (mul_nonneg hp0.le (sub_nonneg.mpr hx.2))
      · rcases lt_or_ge x p with h2 | h2
        · rw [imitChaoticRate_one_zero_of_mem_Ico h1 h2]
          exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h2.le) (by linarith))
            (mul_nonneg (mul_nonneg hp0.le hx.1) (sub_nonneg.mpr hx.2))
        · rw [imitChaoticRate_one_zero_of_le hp0 h2]
  have hr_lip : ∀ i j : Fin 2,
      ∃ K : NNReal, LipschitzOnWith K (imitChaoticRate p i j) (Icc (0 : ℝ) 1) := by
    intro i j; revert i j; rw [Fin.forall_fin_two]; constructor <;> rw [Fin.forall_fin_two]
    · refine ⟨⟨0, fun x _ y _ ↦ by simp⟩, ?_⟩
      have hL1 : ∃ K : NNReal, LipschitzOnWith K (imitChaoticRate p 0 1) (Icc 0 p) :=
        exists_lipschitzOnWith_zero_left (fun _ _ h ↦ imitChaoticRate_zero_one_of_lt h) (by
          rw [imitChaoticRate_zero_one_of_mem_Ico le_rfl (by nlinarith [sq_pos_of_pos hp0])]; ring)
      have hL2 : ∃ K : NNReal, LipschitzOnWith K (imitChaoticRate p 0 1)
          (Icc p (p + p ^ 2 / 2)) := by
        obtain ⟨K, hK⟩ := exists_lipschitzOnWith_affine_mul_inv_one_sub_inv
          (c := (2 - p) / p) (d := p) hp0 hcr1
        exact ⟨K, fun x hx y hy ↦ by
          rw [imitChaoticRate_zero_one_mid_eq hp0 hp hx.1 hx.2,
            imitChaoticRate_zero_one_mid_eq hp0 hp hy.1 hy.2]
          exact hK hx hy⟩
      have hL3 : ∃ K : NNReal, LipschitzOnWith K (imitChaoticRate p 0 1)
          (Icc (p + p ^ 2 / 2) 1) := by
        obtain ⟨K, hK⟩ := exists_lipschitzOnWith_const_mul_inv_Icc
          (c := p * (p - 2) / (p ^ 2 + 2 * p - 2)) (a := p + p ^ 2 / 2) (b := 1)
          (add_pos hp0 (by positivity))
        exact ⟨K, fun x hx y hy ↦ by
          rw [imitChaoticRate_zero_one_of_le hp0 hx.1, imitChaoticRate_zero_one_of_le hp0 hy.1]
          simpa [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using hK hx hy⟩
      exact exists_lipschitzOnWith_Icc_union hp0.le (by linarith) hL1
        (exists_lipschitzOnWith_Icc_union (by nlinarith) hcr1.le hL2 hL3)
    · refine ⟨?_, ⟨0, fun x _ y _ ↦ by simp⟩⟩
      have hL1 : ∃ K : NNReal, LipschitzOnWith K (imitChaoticRate p 1 0) (Icc 0 (p / 2)) := by
        obtain ⟨K, hK⟩ := exists_lipschitzOnWith_const_mul_inv_one_sub_Icc
          (c := (2 - p) / p) (a := 0) (by linarith : p / 2 < 1)
        exact ⟨K, fun x hx y hy ↦ by
          have hval : ∀ t ∈ Icc (0 : ℝ) (p / 2),
              imitChaoticRate p 1 0 t = ((2 - p) / p) * (1 - t)⁻¹ := fun t ht ↦
            (eq_or_lt_of_le ht.2).elim
              (fun heq ↦ by
                subst heq; rw [imitChaoticRate_one_zero_of_mem_Ico le_rfl (by linarith)]
                field_simp [hp0.ne', (by linarith : 1 - p / 2 ≠ 0)]; ring)
              (fun hlt ↦ by
                rw [imitChaoticRate_one_zero_of_lt hlt]
                field_simp [hp0.ne', (by linarith [ht.2] : 1 - t ≠ 0)])
          rw [hval x hx, hval y hy]; exact hK hx hy⟩
      have hL2 : ∃ K : NNReal, LipschitzOnWith K (imitChaoticRate p 1 0) (Icc (p / 2) p) := by
        obtain ⟨K, hK⟩ := exists_lipschitzOnWith_affine_mul_inv_one_sub_inv
          (c := (p - 2) / p) (d := p) (half_pos hp0) (by linarith)
        exact ⟨K, fun x hx y hy ↦ by
          rw [imitChaoticRate_one_zero_mid_eq hp0 hp hx.1 hx.2,
            imitChaoticRate_one_zero_mid_eq hp0 hp hy.1 hy.2]
          exact hK hx hy⟩
      have hL3 : ∃ K : NNReal, LipschitzOnWith K (imitChaoticRate p 1 0) (Icc p 1) :=
        ⟨0, fun x hx y hy ↦ by
          rw [imitChaoticRate_one_zero_of_le hp0 hx.1, imitChaoticRate_one_zero_of_le hp0 hy.1]
          simp⟩
      exact exists_lipschitzOnWith_Icc_union (by linarith) (by linarith) hL1
        (exists_lipschitzOnWith_Icc_union (by linarith) (by linarith) hL2 hL3)
  rw [isImitativeProtocol_iff_of_isAntiCoordMatrix hM]
  refine ⟨hr_nn, hr_lip, fun x hx ↦ ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩⟩
  · rw [imitChaoticRate_zero_one_of_lt hlt]
    rcases lt_or_ge x (p / 2) with h1 | h1
    · rw [imitChaoticRate_one_zero_of_lt h1]
      exact div_pos (by linarith) (mul_pos hp0 (by linarith [hx.2]))
    · rw [imitChaoticRate_one_zero_of_mem_Ico h1 hlt]
      exact div_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (by linarith))
        (mul_pos (mul_pos hp0 (by linarith)) (by linarith))
  · rw [heq, imitChaoticRate_one_zero_of_le hp0 le_rfl,
      imitChaoticRate_zero_one_of_mem_Ico le_rfl (by nlinarith [sq_pos_of_pos hp0]),
      sub_self, zero_mul, zero_div]
  · rw [imitChaoticRate_one_zero_of_le hp0 hgt.le]
    rcases lt_or_ge x (p + p ^ 2 / 2) with h2 | h2
    · rw [imitChaoticRate_zero_one_of_mem_Ico hgt.le h2]
      exact div_pos (mul_pos (sub_pos.mpr hgt) (by linarith))
        (mul_pos (mul_pos hp0 (hp0.trans hgt)) (by nlinarith))
    · rw [imitChaoticRate_zero_one_of_le hp0 h2]
      exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hp0 (by linarith))
        (mul_neg_of_neg_of_pos hquad_neg (by nlinarith))

private lemma lipschitzOnWith_imitativeSwitchRate {M : Matrix (Fin 2) (Fin 2) ℝ}
    {r : Fin 2 → Fin 2 → ℝ → ℝ} (hr : IsImitativeProtocol M r) (i j : Fin 2) :
    ∃ K : NNReal, LipschitzOnWith K (imitativeSwitchRate r i j) (Icc (0 : ℝ) 1) := by
  obtain ⟨Kr, hKr⟩ := hr.lipschitzOnWith i j
  have hbd : ∀ x ∈ Icc (0 : ℝ) 1, |r i j x| ≤ |r i j 0| + Kr := fun x hx ↦ by
    have hed : edist (r i j x) (r i j 0) ≤ Kr * edist x 0 :=
      hKr hx ⟨le_rfl, zero_le_one⟩
    have hx1 : edist x 0 ≤ 1 := by
      simp only [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
      exact ENNReal.ofReal_le_one.mpr hx.2
    have hed1 : edist (r i j x) (r i j 0) ≤ Kr :=
      hed.trans (by simpa using mul_le_mul_of_nonneg_left hx1 zero_le)
    simp only [edist_dist, Real.dist_eq] at hed1
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg Kr)] at hed1
    linarith [abs_sub_abs_le_abs_sub (r i j x) (r i j 0)]
  have hwt_lip : ∃ K : NNReal,
      LipschitzOnWith K (fun x : ℝ ↦ if j = 0 then x else 1 - x) (Icc (0 : ℝ) 1) := by
    refine ⟨1, fun x _ y _ ↦ ?_⟩
    split_ifs <;> simp only [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
    · exact le_rfl
    · rw [show (1 - x) - (1 - y) = -(x - y) by ring, abs_neg]
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_mul_of_bdd hwt_lip ⟨Kr, hKr⟩
    ⟨1, zero_le_one, fun x hx ↦ by
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hx.1, hx.2]⟩
    ⟨|r i j 0| + Kr, by positivity, hbd⟩
  exact ⟨K, fun x hx y hy ↦ by
    simpa only [imitativeSwitchRate_apply] using hK hx hy⟩

/-- Chaotic imitative dynamics for $2 \times 2$ anti-coordination games with $p \in (0, 1/2)$:
`GameTheory.imitChaoticRate` forms an imitative protocol with Lipschitz switch rates whose
$\delta = 1$ update map coincides with `Dynamics.plBimodalMap2` on $[0, 1]$, has fixed points
$\{0, p, 1\}$ with $p$ unique and repelling in $(0, 1)$, realizes all minimal periods $n \ge 1$,
is Li–Yorke chaotic, and has topological entropy at least $(\log 2) / 3$. -/
theorem prop_imitative_chaos_lt_half {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) (hp : antiCoordEqProb M < 1 / 2) :
    let p := antiCoordEqProb M
    let F := imitUpdateMap (imitChaoticRate p) 1
    IsImitativeProtocol M (imitChaoticRate p) ∧
    (∀ i j : Fin 2, ∃ K : NNReal,
      LipschitzOnWith K (imitativeSwitchRate (imitChaoticRate p) i j) (Icc (0 : ℝ) 1)) ∧
    (∀ x ∈ Icc (0 : ℝ) 1,
      F x = Dynamics.plBimodalMap2 (p / 2) (p + p ^ 2 / 2) (2 * (1 - p) / p) x) ∧
    (∀ x ∈ Ico (0 : ℝ) (p / 2), F x = (2 / p) * x) ∧
    (∀ x ∈ Ico (p / 2) (p + p ^ 2 / 2), F x = -(2 * (1 - p) / p) * x + (2 - p)) ∧
    (∀ x ∈ Icc (p + p ^ 2 / 2) 1,
      F x = (2 * (1 - p ^ 2) / (p ^ 2 + 2 * p - 2)) * (1 - x) + 1) ∧
    MapsTo F (Icc (0 : ℝ) 1) (Icc 0 1) ∧
    ContinuousOn F (Icc (0 : ℝ) 1) ∧
    StrictMonoOn F (Icc 0 (p / 2)) ∧
    StrictAntiOn F (Icc (p / 2) (p + p ^ 2 / 2)) ∧
    StrictMonoOn F (Icc (p + p ^ 2 / 2) 1) ∧
    IsLocalMax F (p / 2) ∧
    IsLocalMin F (p + p ^ 2 / 2) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, F x = x ↔ x = 0 ∨ x = p ∨ x = 1) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, F x = x ↔ x = p) ∧
    Dynamics.IsRepellingFixedPtOn F (Icc (0 : ℝ) 1) p ∧
    (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1, Function.minimalPeriod F z = n) ∧
    _root_.Dynamics.IsLiYorkeChaoticOn F (Icc (0 : ℝ) 1) ∧
    ((Real.log 2 / 3 : ℝ) : EReal) ≤ _root_.Dynamics.coverEntropy F (Icc (0 : ℝ) 1) := by
  intro p F
  have hp0 : 0 < p := (antiCoordEqProb_mem_Ioo hM).1
  have hcl0 : 0 < p / 2 := half_pos hp0
  have hclr : p / 2 < p + p ^ 2 / 2 := by nlinarith [sq_pos_of_pos hp0]
  have hcr1 : p + p ^ 2 / 2 < 1 := by nlinarith
  have hquad_ne : p ^ 2 + 2 * p - 2 ≠ 0 := by nlinarith
  have hdiff_eq : p + p ^ 2 / 2 - p / 2 = p * (1 + p) / 2 := by ring
  have h1cr : 1 - (p + p ^ 2 / 2) = -(p ^ 2 + 2 * p - 2) / 2 := by ring
  have hβ₂_mem : 2 * (1 - p) / p ∈
      Ioc ((1 - p / 2) / (p + p ^ 2 / 2 - p / 2)) (1 / (p + p ^ 2 / 2 - p / 2)) := by
    rw [hdiff_eq]; refine ⟨?_, ?_⟩
    · rw [div_lt_div_iff₀ (by positivity) hp0]
      nlinarith [mul_pos (sq_pos_of_pos hp0) (sub_pos.mpr hp)]
    · rw [div_le_div_iff₀ hp0 (by positivity)]; nlinarith [sq_pos_of_pos hp0]
  obtain ⟨hg_cont, hg_maps, hg_mono1, hg_anti2, hg_mono3, hg_max, hg_min, _, _, _, _, _,
    hg_per, hg_chaos, hg_ent⟩ := Dynamics.lemma_plBimodalMap2 hcl0 hclr hcr1 hβ₂_mem
  have hr_imit := isImitativeProtocol_imitChaoticRate hM hp
  have hF_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      F x = Dynamics.plBimodalMap2 (p / 2) (p + p ^ 2 / 2) (2 * (1 - p) / p) x := by
    intro x _
    dsimp only [F]; rw [imitUpdateMap_def]
    rcases lt_or_ge x (p / 2) with h1 | h1
    · rw [imitChaoticRate_zero_one_of_lt (h1.trans (by linarith)),
        imitChaoticRate_one_zero_of_lt h1, Dynamics.plBimodalMap2_of_lt h1]
      field_simp [hp0.ne', (by linarith : 1 - x ≠ 0)]; ring
    · rcases lt_or_ge x p with h2 | h2
      · rw [imitChaoticRate_zero_one_of_lt h2, imitChaoticRate_one_zero_of_mem_Ico h1 h2,
          Dynamics.plBimodalMap2_of_mem_Ico h1 (h2.trans (by nlinarith [sq_pos_of_pos hp0]))]
        field_simp [hp0.ne', (by linarith : x ≠ 0), (by linarith : 1 - x ≠ 0)]; ring
      · rcases lt_or_ge x (p + p ^ 2 / 2) with h3 | h3
        · rw [imitChaoticRate_one_zero_of_le hp0 h2, imitChaoticRate_zero_one_of_mem_Ico h2 h3,
            Dynamics.plBimodalMap2_of_mem_Ico (by linarith) h3]
          field_simp [hp0.ne', (hp0.trans_le h2).ne', (by nlinarith : 1 - x ≠ 0)]; ring
        · rw [imitChaoticRate_one_zero_of_le hp0 (by nlinarith),
            imitChaoticRate_zero_one_of_le hp0 h3, Dynamics.plBimodalMap2_of_le hclr.le h3,
            one_sub_div (by linarith : 1 - (p + p ^ 2 / 2) ≠ 0), h1cr]
          have h1id : 1 + p * (p - 2) / (p ^ 2 + 2 * p - 2) =
              -2 * (1 - p ^ 2) / (p ^ 2 + 2 * p - 2) := by
            rw [add_comm, div_add_one hquad_ne]; ring
          have hx0 : x ≠ 0 := by nlinarith
          calc x * (1 + 1 * (1 - x) * (0 - p * (p - 2) / ((p ^ 2 + 2 * p - 2) * x)))
              = 1 - (1 - x) * (1 + p * (p - 2) / (p ^ 2 + 2 * p - 2)) := by
                field_simp [hx0]; ring
            _ = 1 - (1 - x) * (-2 * (1 - p ^ 2) / (p ^ 2 + 2 * p - 2)) := by rw [h1id]
            _ = 1 - 2 * (1 - p) / p * (p + p ^ 2 / 2 - p / 2) *
                  ((-(p ^ 2 + 2 * p - 2) / 2 - (x - (p + p ^ 2 / 2))) /
                    (-(p ^ 2 + 2 * p - 2) / 2)) := by
                field_simp [hp0.ne']; ring
  have hb1 : ∀ x ∈ Ico (0 : ℝ) (p / 2), F x = (2 / p) * x := fun x hx ↦ by
    rw [hF_eq x ⟨hx.1, hx.2.le.trans (hclr.trans hcr1).le⟩, Dynamics.plBimodalMap2_of_lt hx.2]
    ring
  have hb2 : ∀ x ∈ Ico (p / 2) (p + p ^ 2 / 2),
      F x = -(2 * (1 - p) / p) * x + (2 - p) := fun x hx ↦ by
    rw [hF_eq x ⟨hcl0.le.trans hx.1, hx.2.le.trans hcr1.le⟩,
      Dynamics.plBimodalMap2_of_mem_Ico hx.1 hx.2]
    field_simp [hp0.ne']; ring
  have hb3 : ∀ x ∈ Icc (p + p ^ 2 / 2) 1,
      F x = (2 * (1 - p ^ 2) / (p ^ 2 + 2 * p - 2)) * (1 - x) + 1 := fun x hx ↦ by
    rw [hF_eq x ⟨(hcl0.trans hclr).le.trans hx.1, hx.2⟩,
      Dynamics.plBimodalMap2_of_le hclr.le hx.1,
      one_sub_div (by linarith : 1 - (p + p ^ 2 / 2) ≠ 0), h1cr]
    field_simp [hp0.ne']; ring
  have hF_maps : MapsTo F (Icc (0 : ℝ) 1) (Icc 0 1) :=
    fun x hx ↦ (hF_eq x hx).symm ▸ hg_maps hx
  have hF_cont : ContinuousOn F (Icc (0 : ℝ) 1) := hg_cont.congr hF_eq
  have hF_mono1 : StrictMonoOn F (Icc 0 (p / 2)) := fun x hx y hy hxy ↦ by
    rw [hF_eq x ⟨hx.1, hx.2.trans (hclr.trans hcr1).le⟩,
      hF_eq y ⟨hy.1, hy.2.trans (hclr.trans hcr1).le⟩]
    exact hg_mono1 hx hy hxy
  have hF_anti2 : StrictAntiOn F (Icc (p / 2) (p + p ^ 2 / 2)) := fun x hx y hy hxy ↦ by
    rw [hF_eq x ⟨hcl0.le.trans hx.1, hx.2.trans hcr1.le⟩,
      hF_eq y ⟨hcl0.le.trans hy.1, hy.2.trans hcr1.le⟩]
    exact hg_anti2 hx hy hxy
  have hF_mono3 : StrictMonoOn F (Icc (p + p ^ 2 / 2) 1) := fun x hx y hy hxy ↦ by
    rw [hF_eq x ⟨(hcl0.trans hclr).le.trans hx.1, hx.2⟩,
      hF_eq y ⟨(hcl0.trans hclr).le.trans hy.1, hy.2⟩]
    exact hg_mono3 hx hy hxy
  have hF_max : IsLocalMax F (p / 2) :=
    isLocalMax_of_strictMonoOn_strictAntiOn hcl0 hclr hF_mono1 hF_anti2
  have hF_min : IsLocalMin F (p + p ^ 2 / 2) :=
    isLocalMin_of_strictAntiOn_strictMonoOn hclr hcr1 hF_anti2 hF_mono3
  have hF_fix : ∀ x ∈ Icc (0 : ℝ) 1, F x = x ↔ x = 0 ∨ x = p ∨ x = 1 := fun x hx ↦
    fixedPt_imitUpdateMap_iff hM hr_imit one_pos hx
  have hF_fix_Ioo : ∀ x ∈ Ioo (0 : ℝ) 1, F x = x ↔ x = p := fun x hx ↦ by
    rw [hF_fix x (Ioo_subset_Icc_self hx)]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ absurd (h0 ▸ hx.1) (lt_irrefl _))
      (fun h1 ↦ h1.elim id (fun h2 ↦ absurd (h2 ▸ hx.2) (lt_irrefl _))),
      fun heq ↦ Or.inr (Or.inl heq)⟩
  have hF_der : HasDerivAt F (-2 * (1 - p) / p) p := by
    have haff : HasDerivAt (fun x : ℝ ↦ -(2 * (1 - p) / p) * x + (2 - p))
        (-2 * (1 - p) / p) p := by
      simpa [neg_div] using ((hasDerivAt_id p).const_mul (-(2 * (1 - p) / p))).add_const (2 - p)
    exact haff.congr_of_eventuallyEq (Filter.eventually_of_mem
      (Ioo_mem_nhds (by linarith : p / 2 < p) (by nlinarith [sq_pos_of_pos hp0]))
      fun x hx ↦ hb2 x ⟨hx.1.le, hx.2⟩)
  have hF_rep : Dynamics.IsRepellingFixedPtOn F (Icc (0 : ℝ) 1) p := by
    have habs : 1 < |-2 * (1 - p) / p| := by
      have hneg : -2 * (1 - p) / p < -1 := by rw [div_lt_iff₀ hp0]; linarith
      rw [abs_of_neg (by linarith)]; linarith
    exact Dynamics.isRepellingFixedPtOn_Icc_of_abs_deriv_gt_one
      (antiCoordEqProb_mem_Ioo hM)
      ((hF_fix p (antiCoordEqProb_mem_Icc hM)).mpr (Or.inr (Or.inl rfl))) hF_der habs
  have hF_per : ∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1, Function.minimalPeriod F z = n := by
    intro n hn; obtain ⟨z, hz, hmp⟩ := hg_per n hn
    refine ⟨z, hz, (Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun m ↦ ?_).trans hmp⟩
    have hiter : ∀ k : ℕ, F^[k] z =
        (Dynamics.plBimodalMap2 (p / 2) (p + p ^ 2 / 2) (2 * (1 - p) / p))^[k] z := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
          hF_eq _ ((hg_maps.iterate k) hz)]
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, hiter m]
  have hF_chaos : _root_.Dynamics.IsLiYorkeChaoticOn F (Icc (0 : ℝ) 1) := by
    obtain ⟨z3, hz3, hmp3⟩ := hF_per 3 (by decide)
    exact (_root_.Dynamics.le_coverEntropy_and_isLiYorkeChaoticOn_of_minimalPeriod_three_of_mapsTo
      hF_cont hF_maps hz3 hmp3).2.2
  have hF_ent :
      ((Real.log 2 / 3 : ℝ) : EReal) ≤ _root_.Dynamics.coverEntropy F (Icc (0 : ℝ) 1) := by
    obtain ⟨z3, hz3, hmp3⟩ := hF_per 3 (by decide)
    exact (_root_.Dynamics.le_coverEntropy_and_isLiYorkeChaoticOn_of_minimalPeriod_three_of_mapsTo
      hF_cont hF_maps hz3 hmp3).1
  exact ⟨hr_imit, fun i j ↦ lipschitzOnWith_imitativeSwitchRate hr_imit i j, hF_eq, hb1, hb2, hb3,
    hF_maps, hF_cont, hF_mono1, hF_anti2, hF_mono3, hF_max, hF_min, hF_fix, hF_fix_Ioo, hF_rep,
    hF_per, hF_chaos, hF_ent⟩

end ImitativeLtHalf

section ImitativeGtHalf

/-- Dual conditional imitation rates $\widetilde{r}_{ij}(x) = r_{1-i,1-j}(1 - x)$ for
anti-coordination games with interior Nash equilibrium $\widetilde{p} \in (1/2, 1)$. -/
noncomputable def imitDualChaoticRate (p_tilde : ℝ) (i j : Fin 2) (x : ℝ) : ℝ :=
  imitChaoticRate (1 - p_tilde) (1 - i) (1 - j) (1 - x)

/-- Definitional equality for `GameTheory.imitDualChaoticRate`. -/
theorem imitDualChaoticRate_def (p_tilde : ℝ) (i j : Fin 2) (x : ℝ) :
    imitDualChaoticRate p_tilde i j x =
      imitChaoticRate (1 - p_tilde) (1 - i) (1 - j) (1 - x) := rfl

/-- Pointwise evaluation of `GameTheory.imitDualChaoticRate`. -/
@[simp, grind =]
theorem imitDualChaoticRate_apply (p_tilde : ℝ) (i j : Fin 2) (x : ℝ) :
    imitDualChaoticRate p_tilde i j x =
      imitChaoticRate (1 - p_tilde) (1 - i) (1 - j) (1 - x) := rfl

/-- Dual chaotic imitative dynamics for $2 \times 2$ anti-coordination games with
$\widetilde{p} \in (1/2, 1)$ via strategy-swap reflection conjugacy:
`GameTheory.imitDualChaoticRate` forms an imitative protocol whose $\delta = 1$ update map has
local maximum at $\widetilde{c}_l = 1 - (p + p^2 / 2)$ and local minimum at
$\widetilde{c}_r = 1 - p / 2$, fixed points $\{0, \widetilde{p}, 1\}$ with $\widetilde{p}$
unique and repelling in $(0, 1)$, all minimal periods $n \ge 1$, Li–Yorke chaos, and topological
entropy at least $(\log 2) / 3$. -/
theorem prop_imitative_chaos_gt_half {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) (hp : 1 / 2 < antiCoordEqProb M) :
    let p_tilde := antiCoordEqProb M
    let p := 1 - p_tilde
    let c_l_tilde := 1 - (p + p ^ 2 / 2)
    let c_r_tilde := 1 - p / 2
    let F_tilde := imitUpdateMap (imitDualChaoticRate p_tilde) 1
    IsImitativeProtocol M (imitDualChaoticRate p_tilde) ∧
    MapsTo F_tilde (Icc (0 : ℝ) 1) (Icc 0 1) ∧
    ContinuousOn F_tilde (Icc (0 : ℝ) 1) ∧
    0 < c_l_tilde ∧ c_l_tilde < c_r_tilde ∧ c_r_tilde < 1 ∧
    StrictMonoOn F_tilde (Icc 0 c_l_tilde) ∧
    StrictAntiOn F_tilde (Icc c_l_tilde c_r_tilde) ∧
    StrictMonoOn F_tilde (Icc c_r_tilde 1) ∧
    IsLocalMax F_tilde c_l_tilde ∧
    IsLocalMin F_tilde c_r_tilde ∧
    (∀ x ∈ Icc (0 : ℝ) 1, F_tilde x = x ↔ x = 0 ∨ x = p_tilde ∨ x = 1) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, F_tilde x = x ↔ x = p_tilde) ∧
    Dynamics.IsRepellingFixedPtOn F_tilde (Icc (0 : ℝ) 1) p_tilde ∧
    (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1, Function.minimalPeriod F_tilde z = n) ∧
    _root_.Dynamics.IsLiYorkeChaoticOn F_tilde (Icc (0 : ℝ) 1) ∧
    ((Real.log 2 / 3 : ℝ) : EReal) ≤ _root_.Dynamics.coverEntropy F_tilde (Icc (0 : ℝ) 1) := by
  intro p_tilde p c_l_tilde c_r_tilde F_tilde
  have hM_dual : IsAntiCoordMatrix (dualMatrix M) := isAntiCoordMatrix_dualMatrix hM
  have hp_dual : antiCoordEqProb (dualMatrix M) = p := antiCoordEqProb_dualMatrix hM
  have hp_lt : antiCoordEqProb (dualMatrix M) < 1 / 2 := by rw [hp_dual]; linarith
  have hp_pos : 0 < p := hp_dual ▸ (antiCoordEqProb_mem_Ioo hM_dual).1
  obtain ⟨hr_dual, _, _, _, _, _, hF_maps, hF_cont, hF_mono1, hF_anti2, hF_mono3,
    hF_max, hF_min, _, _, hF_rep, hF_per, hF_chaos, _⟩ :=
    prop_imitative_chaos_lt_half hM_dual hp_lt
  rw [hp_dual] at hr_dual hF_maps hF_cont hF_mono1 hF_anti2 hF_mono3 hF_max hF_min
  rw [hp_dual] at hF_rep hF_per hF_chaos
  have hsym : ∀ i j : Fin 2, ∀ x ∈ Icc (0 : ℝ) 1,
      imitDualChaoticRate p_tilde i j x = imitChaoticRate p (1 - i) (1 - j) (1 - x) :=
    fun i j x _ ↦ imitDualChaoticRate_apply p_tilde i j x
  have hr_imit : IsImitativeProtocol M (imitDualChaoticRate p_tilde) := by
    have h := isImitativeProtocol_dualMatrix hr_dual hsym
    rwa [dualMatrix_dualMatrix] at h
  have hsym01 : ∀ x ∈ Icc (0 : ℝ) 1,
      imitDualChaoticRate p_tilde 1 0 x - imitDualChaoticRate p_tilde 0 1 x =
        imitChaoticRate p 0 1 (1 - x) - imitChaoticRate p 1 0 (1 - x) := fun x _ ↦ by
    simp only [imitDualChaoticRate_apply, show (1 - 1 : Fin 2) = 0 by decide,
      show (1 - 0 : Fin 2) = 1 by decide]
    rfl
  obtain ⟨hconj, hG_maps, hG_cont_imp, hG_chaos_imp, hG_per_imp, hG_rep_imp, _⟩ :=
    Dynamics.imit_symmetry_conjugacy hsym01 hF_maps
  have hG_cont := hG_cont_imp hF_cont
  have hG_chaos := hG_chaos_imp hF_chaos
  have hG_per := hG_per_imp hF_per
  have hG_rep : Dynamics.IsRepellingFixedPtOn F_tilde (Icc (0 : ℝ) 1) p_tilde := by
    have h := hG_rep_imp p hF_rep
    rwa [show 1 - p = p_tilde by dsimp only [p]; ring] at h
  have hG_fix : ∀ x ∈ Icc (0 : ℝ) 1, F_tilde x = x ↔ x = 0 ∨ x = p_tilde ∨ x = 1 :=
    fun x hx ↦ fixedPt_imitUpdateMap_iff hM hr_imit one_pos hx
  have hG_fix_Ioo : ∀ x ∈ Ioo (0 : ℝ) 1, F_tilde x = x ↔ x = p_tilde := fun x hx ↦ by
    rw [hG_fix x (Ioo_subset_Icc_self hx)]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ absurd (h0 ▸ hx.1) (lt_irrefl _))
      (fun h1 ↦ h1.elim id (fun h2 ↦ absurd (h2 ▸ hx.2) (lt_irrefl _))),
      fun heq ↦ Or.inr (Or.inl heq)⟩
  have hcl0 : 0 < c_l_tilde := by dsimp only [c_l_tilde]; nlinarith
  have hclr : c_l_tilde < c_r_tilde := by
    dsimp only [c_l_tilde, c_r_tilde]; nlinarith [sq_pos_of_pos hp_pos]
  have hcr1 : c_r_tilde < 1 := by dsimp only [c_r_tilde]; linarith
  have hmono1 : StrictMonoOn F_tilde (Icc 0 c_l_tilde) := by
    refine strictMonoOn_reflect_Icc (fun x hx ↦ hconj x ⟨hx.1, hx.2.trans (hclr.trans hcr1).le⟩) ?_
    rwa [sub_zero, show 1 - c_l_tilde = p + p ^ 2 / 2 by dsimp only [c_l_tilde]; ring]
  have hanti2 : StrictAntiOn F_tilde (Icc c_l_tilde c_r_tilde) := by
    refine strictAntiOn_reflect_Icc (fun x hx ↦ hconj x ⟨hcl0.le.trans hx.1, hx.2.trans hcr1.le⟩) ?_
    rwa [show 1 - c_r_tilde = p / 2 by dsimp only [c_r_tilde]; ring,
      show 1 - c_l_tilde = p + p ^ 2 / 2 by dsimp only [c_l_tilde]; ring]
  have hmono3 : StrictMonoOn F_tilde (Icc c_r_tilde 1) := by
    refine strictMonoOn_reflect_Icc (fun x hx ↦ hconj x ⟨(hcl0.trans hclr).le.trans hx.1, hx.2⟩) ?_
    rwa [sub_self, show 1 - c_r_tilde = p / 2 by dsimp only [c_r_tilde]; ring]
  have hlmax : IsLocalMax F_tilde c_l_tilde :=
    isLocalMax_reflect_Icc ⟨hcl0, hclr.trans hcr1⟩ hconj
      (by rwa [show 1 - c_l_tilde = p + p ^ 2 / 2 by dsimp only [c_l_tilde]; ring])
  have hlmin : IsLocalMin F_tilde c_r_tilde :=
    isLocalMin_reflect_Icc ⟨hcl0.trans hclr, hcr1⟩ hconj
      (by rwa [show 1 - c_r_tilde = p / 2 by dsimp only [c_r_tilde]; ring])
  have hG_ent :
      ((Real.log 2 / 3 : ℝ) : EReal) ≤ _root_.Dynamics.coverEntropy F_tilde (Icc (0 : ℝ) 1) := by
    obtain ⟨z3, hz3, hmp3⟩ := hG_per 3 (by decide)
    exact (_root_.Dynamics.le_coverEntropy_and_isLiYorkeChaoticOn_of_minimalPeriod_three_of_mapsTo
      hG_cont hG_maps hz3 hmp3).1
  exact ⟨hr_imit, hG_maps, hG_cont, hcl0, hclr, hcr1, hmono1, hanti2, hmono3, hlmax, hlmin,
    hG_fix, hG_fix_Ioo, hG_rep, hG_per, hG_chaos, hG_ent⟩

end ImitativeGtHalf

section SimplexLiftAndTheoremOne

/-- Fixed-point characterization on `Convexity.StdSimplex ℝ (Fin 2)` for an imitative protocol
at $\delta > 0$: $\sigma$ is fixed iff $\sigma \in \{e_B, \mathbf{p}, e_A\}$. -/
theorem simplexUpdateMap_fixedPt_iff_of_isImitativeProtocol {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) {r : Fin 2 → Fin 2 → ℝ → ℝ} (hr : IsImitativeProtocol M r)
    {δ : ℝ} (hδ : 0 < δ)
    (hmaps : MapsTo (updateMap (imitativeSwitchRate r) δ) (Icc (0 : ℝ) 1) (Icc 0 1))
    (σ : Convexity.StdSimplex ℝ (Fin 2)) :
    simplexUpdateMap (imitativeSwitchRate r) δ hmaps σ = σ ↔
      σ = .single 1 ∨ σ = antiCoordEqSimplex M hM ∨ σ = .single 0 := by
  have hx : σ.weights 0 ∈ Icc (0 : ℝ) 1 := ⟨σ.weights_nonneg 0, σ.weights_apply_le_one 0⟩
  rw [simplexUpdateMap_def, antiCoordEqSimplex_def]
  constructor
  · intro hfix
    have h0 := congrArg (fun τ : Convexity.StdSimplex ℝ (Fin 2) ↦ τ.weights 0) hfix
    rw [toSimplex_weights_zero, updateMap_imitativeSwitchRate] at h0
    rcases (fixedPt_imitUpdateMap_iff hM hr hδ hx).mp h0 with h | h | h
    · left; rw [← toSimplex_weights_zero_eq σ, ← toSimplex_zero]
      exact (toSimplex_eq_iff hx ⟨le_rfl, zero_le_one⟩).mpr h
    · right; left; rw [← toSimplex_weights_zero_eq σ]
      exact (toSimplex_eq_iff hx (antiCoordEqProb_mem_Icc hM)).mpr h
    · right; right; rw [← toSimplex_weights_zero_eq σ, ← toSimplex_one]
      exact (toSimplex_eq_iff hx ⟨zero_le_one, le_rfl⟩).mpr h
  · rintro (rfl | rfl | rfl)
    · have hfix : imitUpdateMap r δ 0 = 0 :=
        (fixedPt_imitUpdateMap_iff hM hr hδ ⟨le_rfl, zero_le_one⟩).mpr (Or.inl rfl)
      rw [← toSimplex_zero]
      exact (toSimplex_eq_iff _ ⟨le_rfl, zero_le_one⟩).mpr (by
        rw [updateMap_imitativeSwitchRate, toSimplex_weights_zero]; exact hfix)
    · have hfix : imitUpdateMap r δ (antiCoordEqProb M) = antiCoordEqProb M :=
        (fixedPt_imitUpdateMap_iff hM hr hδ (antiCoordEqProb_mem_Icc hM)).mpr
          (Or.inr (Or.inl rfl))
      exact (toSimplex_eq_iff _ (antiCoordEqProb_mem_Icc hM)).mpr (by
        rw [updateMap_imitativeSwitchRate, toSimplex_weights_zero]; exact hfix)
    · have hfix : imitUpdateMap r δ 1 = 1 :=
        (fixedPt_imitUpdateMap_iff hM hr hδ ⟨zero_le_one, le_rfl⟩).mpr (Or.inr (Or.inr rfl))
      rw [← toSimplex_one]
      exact (toSimplex_eq_iff _ ⟨zero_le_one, le_rfl⟩).mpr (by
        rw [updateMap_imitativeSwitchRate, toSimplex_weights_zero]; exact hfix)

private lemma imit_simplex_minimalPeriod {r : Fin 2 → Fin 2 → ℝ → ℝ} {δ : ℝ}
    (hmaps : MapsTo (imitUpdateMap r δ) (Icc (0 : ℝ) 1) (Icc 0 1))
    (hper : ∀ n : ℕ, 1 ≤ n →
      ∃ z ∈ Icc (0 : ℝ) 1, Function.minimalPeriod (imitUpdateMap r δ) z = n) :
    ∀ n : ℕ, 1 ≤ n → ∃ σ : Convexity.StdSimplex ℝ (Fin 2),
      Function.minimalPeriod (simplexUpdateMap (imitativeSwitchRate r) δ
        (fun x hx ↦ (updateMap_imitativeSwitchRate r δ x).symm ▸ hmaps hx)) σ = n := by
  intro n hn; obtain ⟨z, hz, hmp⟩ := hper n hn
  have hfun : updateMap (imitativeSwitchRate r) δ = imitUpdateMap r δ :=
    funext (updateMap_imitativeSwitchRate r δ)
  refine ⟨toSimplex z hz, (simplexUpdateMap_minimalPeriod_toSimplex _ δ _ hz).trans ?_⟩
  rwa [hfun]

/-- **Chaotic imitative revision protocols for every $2 \times 2$ anti-coordination game**:
for every anti-coordination matrix $M$, there exist an imitative protocol $r$ and step size
$\delta > 0$ whose interval and simplex update maps have fixed points $\{0, p, 1\}$ (resp.
$\{e_B, \mathbf{p}, e_A\}$) with $p$ repelling, realize all minimal periods $n \ge 1$, are
Li–Yorke chaotic, and have topological entropy at least $(\log 2) / 3$. -/
theorem theorem_anticoord_chaos_imitative {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) :
    ∃ r : Fin 2 → Fin 2 → ℝ → ℝ, ∃ δ > 0, IsImitativeProtocol M r ∧
      ∃ hmaps : MapsTo (imitUpdateMap r δ) (Icc (0 : ℝ) 1) (Icc 0 1),
        ContinuousOn (imitUpdateMap r δ) (Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, imitUpdateMap r δ x = x ↔
          x = 0 ∨ x = antiCoordEqProb M ∨ x = 1) ∧
        Dynamics.IsRepellingFixedPtOn (imitUpdateMap r δ) (Icc (0 : ℝ) 1)
          (antiCoordEqProb M) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1,
          Function.minimalPeriod (imitUpdateMap r δ) z = n) ∧
        _root_.Dynamics.IsLiYorkeChaoticOn (imitUpdateMap r δ) (Icc (0 : ℝ) 1) ∧
        ((Real.log 2 / 3 : ℝ) : EReal) ≤
          _root_.Dynamics.coverEntropy (imitUpdateMap r δ) (Icc (0 : ℝ) 1) ∧
        (∀ σ : Convexity.StdSimplex ℝ (Fin 2),
          simplexUpdateMap (imitativeSwitchRate r) δ
            (fun x hx ↦ (updateMap_imitativeSwitchRate r δ x).symm ▸ hmaps hx) σ = σ ↔
            σ = .single 1 ∨ σ = antiCoordEqSimplex M hM ∨ σ = .single 0) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ σ : Convexity.StdSimplex ℝ (Fin 2),
          Function.minimalPeriod
            (simplexUpdateMap (imitativeSwitchRate r) δ
              (fun x hx ↦ (updateMap_imitativeSwitchRate r δ x).symm ▸ hmaps hx)) σ = n) := by
  rcases lt_trichotomy (antiCoordEqProb M) (1 / 2) with hp | hp | hp
  · obtain ⟨hr, _, _, _, _, _, hmaps, hcont, _, _, _, _, _, hfix, _, hrep, hper, hchaos, hent⟩ :=
      prop_imitative_chaos_lt_half hM hp
    exact ⟨imitChaoticRate (antiCoordEqProb M), 1, one_pos, hr, hmaps, hcont, hfix, hrep, hper,
      hchaos, hent,
      fun σ ↦ simplexUpdateMap_fixedPt_iff_of_isImitativeProtocol hM hr one_pos _ σ,
      imit_simplex_minimalPeriod hmaps hper⟩
  · have hp_mem : antiCoordEqProb M ∈ Ioo (1 / 3 : ℝ) (2 / 3) := by
      rw [hp]; constructor <;> norm_num
    obtain ⟨η, _, ξ, _, δ₀, hδ₀, hres⟩ := cor_perturbed_PPI_repelling hM hp_mem
    obtain ⟨hr, hmaps, hcont, hper, hchaos, hent, hrep⟩ := hres 1 ⟨hδ₀.2, le_rfl⟩
    exact ⟨perturbedPpiRate M η ξ, 1, one_pos, hr, hmaps, hcont,
      fun x hx ↦ fixedPt_imitUpdateMap_iff hM hr one_pos hx, hrep, hper, hchaos, hent,
      fun σ ↦ simplexUpdateMap_fixedPt_iff_of_isImitativeProtocol hM hr one_pos _ σ,
      imit_simplex_minimalPeriod hmaps hper⟩
  · obtain ⟨hr, hmaps, hcont, _, _, _, _, _, _, _, _, hfix, _, hrep, hper, hchaos, hent⟩ :=
      prop_imitative_chaos_gt_half hM hp
    exact ⟨imitDualChaoticRate (antiCoordEqProb M), 1, one_pos, hr, hmaps, hcont, hfix, hrep,
      hper, hchaos, hent,
      fun σ ↦ simplexUpdateMap_fixedPt_iff_of_isImitativeProtocol hM hr one_pos _ σ,
      imit_simplex_minimalPeriod hmaps hper⟩

/-- **Existence of chaos in population game dynamics**: for every $2 \times 2$ anti-coordination
matrix $M$, there exist a Lipschitz nonnegative conditional switch protocol $\rho$ and step size
$\delta > 0$ such that the interior Nash equilibrium `antiCoordEqProb M` is repelling, the dynamics
are Li–Yorke chaotic on $[0, 1]$, have topological entropy at least $(\log 2) / 3$, and realize
periodic orbits of every minimal period $n \ge 1$ on both $[0, 1]$ and
`Convexity.StdSimplex ℝ (Fin 2)`. -/
theorem theorem_anticoord_chaos {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M) :
    ∃ ρ : Fin 2 → Fin 2 → ℝ → ℝ, ∃ δ > 0,
      (∀ i j : Fin 2, ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ ρ i j x) ∧
      (∀ i j : Fin 2, ∃ K : NNReal, LipschitzOnWith K (ρ i j) (Icc (0 : ℝ) 1)) ∧
      ∃ hmaps : MapsTo (updateMap ρ δ) (Icc (0 : ℝ) 1) (Icc 0 1),
        ContinuousOn (updateMap ρ δ) (Icc (0 : ℝ) 1) ∧
        Dynamics.IsRepellingFixedPtOn (updateMap ρ δ) (Icc (0 : ℝ) 1) (antiCoordEqProb M) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1,
          Function.minimalPeriod (updateMap ρ δ) z = n) ∧
        _root_.Dynamics.IsLiYorkeChaoticOn (updateMap ρ δ) (Icc (0 : ℝ) 1) ∧
        ((Real.log 2 / 3 : ℝ) : EReal) ≤
          _root_.Dynamics.coverEntropy (updateMap ρ δ) (Icc (0 : ℝ) 1) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ σ : Convexity.StdSimplex ℝ (Fin 2),
          Function.minimalPeriod (simplexUpdateMap ρ δ hmaps) σ = n) := by
  obtain ⟨ρ, δ, hδ, hmaps, hρ, hcont, _, hrep, hper, hchaos, hent, _, hsper⟩ :=
    theorem_anticoord_chaos_innovative hM
  exact ⟨ρ, δ, hδ, hρ.1, hρ.2.1, hmaps, hcont, hrep, hper, hchaos, hent, hsper⟩

/-- **Realizability by both protocol classes**: for every $2 \times 2$ anti-coordination matrix
$M$, chaotic repelling dynamics with all minimal periods $n \ge 1$ and entropy at least
$(\log 2) / 3$ can be realized both by an innovative revision protocol and by an imitative
revision protocol. -/
theorem remark_anticoord_chaos_both_protocols {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) :
    (∃ ρ : Fin 2 → Fin 2 → ℝ → ℝ, ∃ δ > 0,
      ∃ hmaps : MapsTo (updateMap ρ δ) (Icc (0 : ℝ) 1) (Icc 0 1),
        IsInnovativeProtocol M ρ ∧
        ContinuousOn (updateMap ρ δ) (Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, updateMap ρ δ x = x ↔ x = antiCoordEqProb M) ∧
        Dynamics.IsRepellingFixedPtOn (updateMap ρ δ) (Icc (0 : ℝ) 1) (antiCoordEqProb M) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1,
          Function.minimalPeriod (updateMap ρ δ) z = n) ∧
        _root_.Dynamics.IsLiYorkeChaoticOn (updateMap ρ δ) (Icc (0 : ℝ) 1) ∧
        ((Real.log 2 / 3 : ℝ) : EReal) ≤
          _root_.Dynamics.coverEntropy (updateMap ρ δ) (Icc (0 : ℝ) 1) ∧
        (∀ σ : Convexity.StdSimplex ℝ (Fin 2),
          simplexUpdateMap ρ δ hmaps σ = σ ↔ σ = antiCoordEqSimplex M hM) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ σ : Convexity.StdSimplex ℝ (Fin 2),
          Function.minimalPeriod (simplexUpdateMap ρ δ hmaps) σ = n)) ∧
    (∃ r : Fin 2 → Fin 2 → ℝ → ℝ, ∃ δ > 0, IsImitativeProtocol M r ∧
      ∃ hmaps : MapsTo (imitUpdateMap r δ) (Icc (0 : ℝ) 1) (Icc 0 1),
        ContinuousOn (imitUpdateMap r δ) (Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, imitUpdateMap r δ x = x ↔
          x = 0 ∨ x = antiCoordEqProb M ∨ x = 1) ∧
        Dynamics.IsRepellingFixedPtOn (imitUpdateMap r δ) (Icc (0 : ℝ) 1) (antiCoordEqProb M) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1,
          Function.minimalPeriod (imitUpdateMap r δ) z = n) ∧
        _root_.Dynamics.IsLiYorkeChaoticOn (imitUpdateMap r δ) (Icc (0 : ℝ) 1) ∧
        ((Real.log 2 / 3 : ℝ) : EReal) ≤
          _root_.Dynamics.coverEntropy (imitUpdateMap r δ) (Icc (0 : ℝ) 1) ∧
        (∀ σ : Convexity.StdSimplex ℝ (Fin 2),
          simplexUpdateMap (imitativeSwitchRate r) δ
            (fun x hx ↦ (updateMap_imitativeSwitchRate r δ x).symm ▸ hmaps hx) σ = σ ↔
            σ = .single 1 ∨ σ = antiCoordEqSimplex M hM ∨ σ = .single 0) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ σ : Convexity.StdSimplex ℝ (Fin 2),
          Function.minimalPeriod
            (simplexUpdateMap (imitativeSwitchRate r) δ
              (fun x hx ↦ (updateMap_imitativeSwitchRate r δ x).symm ▸ hmaps hx)) σ = n)) :=
  ⟨theorem_anticoord_chaos_innovative hM, theorem_anticoord_chaos_imitative hM⟩

end SimplexLiftAndTheoremOne

end GameTheory

end Papers.arxiv_2412_06037
