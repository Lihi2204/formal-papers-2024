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

public import Papers.arxiv_2412_06037.Settings

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Chaos for Innovative Game Dynamics (`arXiv:2412.06037`)

Formalization of Section 4 (`\label{sec:thm1}`), Appendix A (`\label{app:proof-thm1}`), the
$p = 1/2$ construction, and the simplex-level lifts for innovative revision protocols in
$2 \times 2$ anti-coordination population games from Jakub Bielawski, Łukasz Cholewa, and
Fryderyk Falniowski, *The emergence of chaos in population game dynamics induced by comparisons*
(`arXiv:2412.06037`, `revchaos-rev2.tex`).

## Main declarations

- **Piecewise linear bimodal maps (`Dynamics`)**:
  `Dynamics.plBimodalMap1`, `Dynamics.plBimodalMap1_def`, `Dynamics.lipschitzWith_plBimodalMap1`,
  `Dynamics.continuous_plBimodalMap1`, `Dynamics.lemma_plBimodalMap1`,
  `Dynamics.innovHalfMap`, `Dynamics.innovHalfMap_def`, `Dynamics.lipschitzWith_innovHalfMap`,
  `Dynamics.continuous_innovHalfMap`, `Dynamics.mapsTo_innovHalfMap`,
  `Dynamics.innovHalfMap_chaos_and_repelling`.
- **Innovative switch rates for $p < 1/2$, $p > 1/2$, and $p = 1/2$ (`GameTheory`)**:
  `GameTheory.innovSwitchRate`, `GameTheory.innovSwitchRate_params_nonempty`,
  `GameTheory.prop_innovative_chaos_lt_half`, `GameTheory.innovDualSwitchRate`,
  `GameTheory.prop_innovative_chaos_gt_half`, `GameTheory.innovHalfSwitchRate`,
  `GameTheory.prop_innovative_chaos_eq_half`.
- **Simplex-level lift and main innovative chaos theorem (`GameTheory`)**:
  `GameTheory.simplexUpdateMap_minimalPeriod_toSimplex`,
  `GameTheory.simplexUpdateMap_fixedPt_iff_of_isInnovativeProtocol`,
  `GameTheory.theorem_anticoord_chaos_innovative`.

## Source correspondence

- Section 4 / Appendix A (`\label{cor:lin_bimodal1}`, `\eqref{eq:f_form}`):
  `Dynamics.plBimodalMap1`, `Dynamics.lemma_plBimodalMap1`.
- Section 4 / Appendix A (`\label{prop:inn_switch_rates}`, `\eqref{rho12inn}`–`\eqref{rho21inn}`):
  `GameTheory.innovSwitchRate`, `GameTheory.prop_innovative_chaos_lt_half`.
- Section 4 / Appendix A (`\label{prop:chaos_inn_p>}`, `\eqref{def_tilda_switch}`):
  `GameTheory.innovDualSwitchRate`, `GameTheory.prop_innovative_chaos_gt_half`.
- Section 4 ($p = 1/2$ explicit innovative construction):
  `Dynamics.innovHalfMap`, `GameTheory.innovHalfSwitchRate`,
  `GameTheory.prop_innovative_chaos_eq_half`.
- Section 4 (`\label{thm:anticoord-chaos}`, innovative branch and simplex lift):
  `GameTheory.theorem_anticoord_chaos_innovative`.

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

private lemma lipschitzWith_const_mul (k : ℝ) : LipschitzWith ‖k‖₊ (fun x : ℝ ↦ k * x) :=
  fun x y ↦ by
    simp only [edist_dist, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by rw [← mul_sub, abs_mul]; rfl)

private lemma lipschitzWith_sub_const (c : ℝ) : LipschitzWith 1 (fun x : ℝ ↦ x - c) :=
  fun x y ↦ by
    simp only [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq,
      show (x - c) - (y - c) = x - y by ring, le_rfl]

private lemma lipschitzWith_mul_min_sub (k c : ℝ) :
    LipschitzWith ‖k‖₊ (fun x : ℝ ↦ k * min (x - c) 0) := fun x y ↦ by
  simpa only [Function.comp_apply, mul_one] using
    (lipschitzWith_const_mul k).comp ((lipschitzWith_sub_const c).min_const 0) x y

private lemma lipschitzWith_mul_max_sub (k c : ℝ) :
    LipschitzWith ‖k‖₊ (fun x : ℝ ↦ k * max (x - c) 0) := fun x y ↦ by
  simpa only [Function.comp_apply, mul_one] using
    (lipschitzWith_const_mul k).comp ((lipschitzWith_sub_const c).max_const 0) x y

private lemma lipschitzWith_mul_clamp_sub (k a b : ℝ) :
    LipschitzWith ‖k‖₊ (fun x : ℝ ↦ k * (min (max x a) b - a)) := fun x y ↦ by
  simpa only [Function.comp_apply, id_eq, mul_one] using
    (lipschitzWith_const_mul k).comp
      ((lipschitzWith_sub_const a).comp ((LipschitzWith.id.max_const a).min_const b)) x y

private lemma exists_lipschitzOnWith_zero_left {a b : ℝ} {f : ℝ → ℝ}
    (hf0 : ∀ x ∈ Icc a b, x < b → f x = 0) (hfb : f b = 0) :
    ∃ K : NNReal, LipschitzOnWith K f (Icc a b) :=
  ⟨0, fun x hx y hy ↦ by
    have hx0 : f x = 0 := (eq_or_lt_of_le hx.2).elim (fun h ↦ h ▸ hfb) (hf0 x hx)
    have hy0 : f y = 0 := (eq_or_lt_of_le hy.2).elim (fun h ↦ h ▸ hfb) (hf0 y hy)
    simp [hx0, hy0]⟩

private lemma exists_lipschitzOnWith_const_sub {s : Set ℝ} {f g : ℝ → ℝ}
    (hg : ∃ K : NNReal, LipschitzOnWith K g s) (hfg : ∀ x ∈ s, f x = 1 - g x) :
    ∃ K : NNReal, LipschitzOnWith K f s := by
  obtain ⟨K, hK⟩ := hg
  refine ⟨K, fun x hx y hy ↦ ?_⟩
  rw [hfg x hx, hfg y hy]
  have hed : edist (1 - g x) (1 - g y) = edist (g x) (g y) := by
    simp only [edist_dist, Real.dist_eq, show (1 - g x) - (1 - g y) = -(g x - g y) by ring,
      abs_neg]
  rw [hed]; exact hK hx hy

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

section PiecewiseLinearBimodal

/-- Piecewise linear bimodal map with critical points $c_l < c_r$, left zero $f(c_l) = 0$,
and lap slopes $\beta_1, \beta_2, \beta_3$. -/
noncomputable def plBimodalMap1 (c_l c_r β₁ β₂ β₃ x : ℝ) : ℝ :=
  if x < c_l then β₁ * (x - c_l)
  else if x < c_r then β₂ * (x - c_l)
  else β₃ * (x - c_r) + β₂ * (c_r - c_l)

/-- Definitional equality for `Dynamics.plBimodalMap1`. -/
theorem plBimodalMap1_def (c_l c_r β₁ β₂ β₃ x : ℝ) :
    plBimodalMap1 c_l c_r β₁ β₂ β₃ x =
      if x < c_l then β₁ * (x - c_l)
      else if x < c_r then β₂ * (x - c_l)
      else β₃ * (x - c_r) + β₂ * (c_r - c_l) := rfl

/-- Left-branch evaluation of `Dynamics.plBimodalMap1` for $x < c_l$. -/
theorem plBimodalMap1_of_lt {c_l c_r β₁ β₂ β₃ x : ℝ} (hx : x < c_l) :
    plBimodalMap1 c_l c_r β₁ β₂ β₃ x = β₁ * (x - c_l) := by
  simp [plBimodalMap1_def, hx]

/-- Extended left-branch evaluation of `Dynamics.plBimodalMap1` for $x \le c_l$ when
$c_l \le c_r$. -/
theorem plBimodalMap1_of_le_left {c_l c_r β₁ β₂ β₃ x : ℝ} (hclr : c_l ≤ c_r) (hx : x ≤ c_l) :
    plBimodalMap1 c_l c_r β₁ β₂ β₃ x = β₁ * (x - c_l) := by
  rcases lt_or_eq_of_le hx with hlt | rfl
  · exact plBimodalMap1_of_lt hlt
  · rcases lt_or_eq_of_le hclr with hlt | rfl
    · simp [plBimodalMap1_def, hlt]
    · simp [plBimodalMap1_def]

/-- Middle-branch evaluation of `Dynamics.plBimodalMap1` for $c_l \le x < c_r$. -/
theorem plBimodalMap1_of_mem_Ico {c_l c_r β₁ β₂ β₃ x : ℝ} (hx₁ : c_l ≤ x) (hx₂ : x < c_r) :
    plBimodalMap1 c_l c_r β₁ β₂ β₃ x = β₂ * (x - c_l) := by
  simp [plBimodalMap1_def, not_lt.mpr hx₁, hx₂]

/-- Extended middle-branch evaluation of `Dynamics.plBimodalMap1` on $[c_l, c_r]$. -/
theorem plBimodalMap1_of_mem_Icc {c_l c_r β₁ β₂ β₃ x : ℝ} (hx₁ : c_l ≤ x) (hx₂ : x ≤ c_r) :
    plBimodalMap1 c_l c_r β₁ β₂ β₃ x = β₂ * (x - c_l) := by
  rcases lt_or_eq_of_le hx₂ with hlt | rfl
  · exact plBimodalMap1_of_mem_Ico hx₁ hlt
  · simp [plBimodalMap1_def, not_lt.mpr hx₁]

/-- Right-branch evaluation of `Dynamics.plBimodalMap1` for $c_r \le x$ when $c_l \le c_r$. -/
theorem plBimodalMap1_of_le {c_l c_r β₁ β₂ β₃ x : ℝ} (hclr : c_l ≤ c_r) (hx : c_r ≤ x) :
    plBimodalMap1 c_l c_r β₁ β₂ β₃ x = β₃ * (x - c_r) + β₂ * (c_r - c_l) := by
  simp [plBimodalMap1_def, not_lt.mpr (hclr.trans hx), not_lt.mpr hx]

/-- Value of `Dynamics.plBimodalMap1` at the left critical point $c_l$ when $c_l \le c_r$. -/
@[simp]
theorem plBimodalMap1_at_left {c_l c_r : ℝ} (hclr : c_l ≤ c_r) (β₁ β₂ β₃ : ℝ) :
    plBimodalMap1 c_l c_r β₁ β₂ β₃ c_l = 0 := by
  rw [plBimodalMap1_of_le_left hclr le_rfl, sub_self, mul_zero]

/-- Value of `Dynamics.plBimodalMap1` at the right critical point $c_r$ when $c_l \le c_r$. -/
@[simp]
theorem plBimodalMap1_at_right {c_l c_r : ℝ} (hclr : c_l ≤ c_r) (β₁ β₂ β₃ : ℝ) :
    plBimodalMap1 c_l c_r β₁ β₂ β₃ c_r = β₂ * (c_r - c_l) := by
  rw [plBimodalMap1_of_le hclr le_rfl, sub_self, mul_zero, zero_add]

private lemma plBimodalMap1_eq_min_max {c_l c_r : ℝ} (hclr : c_l ≤ c_r) (β₁ β₂ β₃ x : ℝ) :
    plBimodalMap1 c_l c_r β₁ β₂ β₃ x =
      β₁ * min (x - c_l) 0 + β₂ * (min (max x c_l) c_r - c_l) + β₃ * max (x - c_r) 0 := by
  rcases lt_or_ge x c_l with hlt | hge
  · rw [plBimodalMap1_of_lt hlt, min_eq_left (sub_nonpos.mpr hlt.le),
      max_eq_right hlt.le, min_eq_left hclr, sub_self, mul_zero, add_zero,
      max_eq_right (sub_nonpos.mpr (hlt.le.trans hclr)), mul_zero, add_zero]
  · rcases lt_or_ge x c_r with hlt' | hge'
    · rw [plBimodalMap1_of_mem_Ico hge hlt', min_eq_right (sub_nonneg.mpr hge), mul_zero,
        zero_add, max_eq_left hge, min_eq_left hlt'.le,
        max_eq_right (sub_nonpos.mpr hlt'.le), mul_zero, add_zero]
    · rw [plBimodalMap1_of_le hclr hge', min_eq_right (sub_nonneg.mpr hge), mul_zero,
        zero_add, max_eq_left (hclr.trans hge'), min_eq_right hge',
        max_eq_left (sub_nonneg.mpr hge')]
      ring

/-- Global Lipschitz continuity of `Dynamics.plBimodalMap1` when $c_l \le c_r$. -/
theorem lipschitzWith_plBimodalMap1 {c_l c_r : ℝ} (hclr : c_l ≤ c_r) (β₁ β₂ β₃ : ℝ) :
    LipschitzWith (‖β₁‖₊ + ‖β₂‖₊ + ‖β₃‖₊) (plBimodalMap1 c_l c_r β₁ β₂ β₃) := by
  intro x y
  simpa only [plBimodalMap1_eq_min_max hclr] using
    (((lipschitzWith_mul_min_sub β₁ c_l).add (lipschitzWith_mul_clamp_sub β₂ c_l c_r)).add
      (lipschitzWith_mul_max_sub β₃ c_r)) x y

/-- Global continuity of `Dynamics.plBimodalMap1` when $c_l \le c_r$. -/
theorem continuous_plBimodalMap1 {c_l c_r : ℝ} (hclr : c_l ≤ c_r) (β₁ β₂ β₃ : ℝ) :
    Continuous (plBimodalMap1 c_l c_r β₁ β₂ β₃) :=
  (lipschitzWith_plBimodalMap1 hclr β₁ β₂ β₃).continuous

/-- Piecewise linear bimodal map properties, local extrema, period-3 condition, all minimal
periods, Li–Yorke chaos, and topological entropy lower bound for `Dynamics.plBimodalMap1`. -/
theorem lemma_plBimodalMap1 {c_l c_r β₁ β₂ β₃ : ℝ}
    (hc0 : 0 < c_l) (hclr : c_l < c_r) (hcr1 : c_r < 1)
    (hβ₁ : β₁ ∈ Ico (-1 / c_l) (-c_r / c_l))
    (hβ₂ : β₂ ∈ Ioc (c_l / (c_r - c_l)) (1 / (c_r - c_l)))
    (hβ₃ : β₃ ∈ Ico (-c_l / (1 - c_r)) 0) :
    ContinuousOn (plBimodalMap1 c_l c_r β₁ β₂ β₃) (Icc 0 1) ∧
    MapsTo (plBimodalMap1 c_l c_r β₁ β₂ β₃) (Icc 0 1) (Icc 0 1) ∧
    StrictAntiOn (plBimodalMap1 c_l c_r β₁ β₂ β₃) (Icc 0 c_l) ∧
    StrictMonoOn (plBimodalMap1 c_l c_r β₁ β₂ β₃) (Icc c_l c_r) ∧
    StrictAntiOn (plBimodalMap1 c_l c_r β₁ β₂ β₃) (Icc c_r 1) ∧
    IsLocalMin (plBimodalMap1 c_l c_r β₁ β₂ β₃) c_l ∧
    IsLocalMax (plBimodalMap1 c_l c_r β₁ β₂ β₃) c_r ∧
    (∃ x ∈ Ioo c_l c_r,
      plBimodalMap1 c_l c_r β₁ β₂ β₃ x < x ∧
      x < (plBimodalMap1 c_l c_r β₁ β₂ β₃)^[3] x) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1,
      Function.minimalPeriod (plBimodalMap1 c_l c_r β₁ β₂ β₃) z = n) ∧
    IsLiYorkeChaoticOn (plBimodalMap1 c_l c_r β₁ β₂ β₃) (Icc 0 1) ∧
    ((Real.log 2 / 3 : ℝ) : EReal) ≤
      coverEntropy (plBimodalMap1 c_l c_r β₁ β₂ β₃) (Icc 0 1) := by
  have hcr_pos : 0 < c_r := hc0.trans hclr
  have hdiff_pos : 0 < c_r - c_l := sub_pos.mpr hclr
  have h1cr_pos : 0 < 1 - c_r := sub_pos.mpr hcr1
  have hβ₁_neg : β₁ < 0 := hβ₁.2.trans (div_neg_of_neg_of_pos (neg_lt_zero.mpr hcr_pos) hc0)
  have hβ₂_pos : 0 < β₂ := lt_trans (div_pos hc0 hdiff_pos) hβ₂.1
  have hβ₃_neg : β₃ < 0 := hβ₃.2
  have hf_cont : ContinuousOn (plBimodalMap1 c_l c_r β₁ β₂ β₃) (Icc 0 1) :=
    (continuous_plBimodalMap1 hclr.le β₁ β₂ β₃).continuousOn
  have hf0_gt : c_r < plBimodalMap1 c_l c_r β₁ β₂ β₃ 0 := by
    rw [plBimodalMap1_of_lt hc0, mul_sub_left_distrib, mul_zero, zero_sub]
    have hmul : β₁ * c_l < (-c_r / c_l) * c_l := mul_lt_mul_of_pos_right hβ₁.2 hc0
    rw [div_mul_cancel₀ _ hc0.ne'] at hmul; linarith
  have hf0_le : plBimodalMap1 c_l c_r β₁ β₂ β₃ 0 ≤ 1 := by
    rw [plBimodalMap1_of_lt hc0]
    have hmul : (-1 / c_l) * c_l ≤ β₁ * c_l := mul_le_mul_of_nonneg_right hβ₁.1 hc0.le
    rw [div_mul_cancel₀ _ hc0.ne'] at hmul; linarith
  have hfcr_gt : c_l < plBimodalMap1 c_l c_r β₁ β₂ β₃ c_r := by
    rw [plBimodalMap1_at_right hclr.le]
    have hmul : (c_l / (c_r - c_l)) * (c_r - c_l) < β₂ * (c_r - c_l) :=
      mul_lt_mul_of_pos_right hβ₂.1 hdiff_pos
    rwa [div_mul_cancel₀ _ hdiff_pos.ne'] at hmul
  have hfcr_le : plBimodalMap1 c_l c_r β₁ β₂ β₃ c_r ≤ 1 := by
    rw [plBimodalMap1_at_right hclr.le]
    have hmul : β₂ * (c_r - c_l) ≤ (1 / (c_r - c_l)) * (c_r - c_l) :=
      mul_le_mul_of_nonneg_right hβ₂.2 hdiff_pos.le
    rwa [div_mul_cancel₀ _ hdiff_pos.ne'] at hmul
  have hf1_pos : 0 < plBimodalMap1 c_l c_r β₁ β₂ β₃ 1 := by
    rw [plBimodalMap1_of_le hclr.le hcr1.le]
    have hmul : (-c_l / (1 - c_r)) * (1 - c_r) ≤ β₃ * (1 - c_r) :=
      mul_le_mul_of_nonneg_right hβ₃.1 h1cr_pos.le
    rw [div_mul_cancel₀ _ h1cr_pos.ne'] at hmul
    rw [plBimodalMap1_at_right hclr.le] at hfcr_gt; linarith
  have hf_maps : MapsTo (plBimodalMap1 c_l c_r β₁ β₂ β₃) (Icc 0 1) (Icc 0 1) := fun x hx ↦ by
    rcases lt_or_ge x c_l with hlt | hge
    · rw [plBimodalMap1_of_lt hlt]
      have h0x : β₁ * (x - c_l) ≤ β₁ * (0 - c_l) :=
        mul_le_mul_of_nonpos_left (sub_le_sub_right hx.1 c_l) hβ₁_neg.le
      rw [plBimodalMap1_of_lt hc0] at hf0_le
      exact ⟨mul_nonneg_of_nonpos_of_nonpos hβ₁_neg.le (sub_nonpos.mpr hlt.le), h0x.trans hf0_le⟩
    · rcases lt_or_ge x c_r with hlt' | hge'
      · rw [plBimodalMap1_of_mem_Ico hge hlt']
        have hxr : β₂ * (x - c_l) ≤ β₂ * (c_r - c_l) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right hlt'.le c_l) hβ₂_pos.le
        rw [plBimodalMap1_at_right hclr.le] at hfcr_le
        exact ⟨mul_nonneg hβ₂_pos.le (sub_nonneg.mpr hge), hxr.trans hfcr_le⟩
      · rw [plBimodalMap1_of_le hclr.le hge']
        have hx1 : β₃ * (1 - c_r) ≤ β₃ * (x - c_r) :=
          mul_le_mul_of_nonpos_left (sub_le_sub_right hx.2 c_r) hβ₃_neg.le
        have hx0 : β₃ * (x - c_r) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hβ₃_neg.le (sub_nonneg.mpr hge')
        rw [plBimodalMap1_of_le hclr.le hcr1.le] at hf1_pos
        rw [plBimodalMap1_at_right hclr.le] at hfcr_le
        exact ⟨by linarith, by linarith⟩
  have hanti1 : StrictAntiOn (plBimodalMap1 c_l c_r β₁ β₂ β₃) (Icc 0 c_l) :=
    fun x hx y hy hxy ↦ by
      rw [plBimodalMap1_of_le_left hclr.le hx.2, plBimodalMap1_of_le_left hclr.le hy.2]
      exact mul_lt_mul_of_neg_left (sub_lt_sub_right hxy c_l) hβ₁_neg
  have hmono2 : StrictMonoOn (plBimodalMap1 c_l c_r β₁ β₂ β₃) (Icc c_l c_r) :=
    fun x hx y hy hxy ↦ by
      rw [plBimodalMap1_of_mem_Icc hx.1 hx.2, plBimodalMap1_of_mem_Icc hy.1 hy.2]
      exact mul_lt_mul_of_pos_left (sub_lt_sub_right hxy c_l) hβ₂_pos
  have hanti3 : StrictAntiOn (plBimodalMap1 c_l c_r β₁ β₂ β₃) (Icc c_r 1) :=
    fun x hx y hy hxy ↦ by
      rw [plBimodalMap1_of_le hclr.le hx.1, plBimodalMap1_of_le hclr.le hy.1]
      linarith [mul_lt_mul_of_neg_left (sub_lt_sub_right hxy c_r) hβ₃_neg]
  have hlmin : IsLocalMin (plBimodalMap1 c_l c_r β₁ β₂ β₃) c_l :=
    Filter.eventually_of_mem (Iio_mem_nhds hclr) fun x hx ↦ by
      rw [plBimodalMap1_at_left hclr.le]
      rcases lt_or_ge x c_l with hlt | hge
      · rw [plBimodalMap1_of_lt hlt]
        exact mul_nonneg_of_nonpos_of_nonpos hβ₁_neg.le (sub_nonpos.mpr hlt.le)
      · rw [plBimodalMap1_of_mem_Ico hge hx]
        exact mul_nonneg hβ₂_pos.le (sub_nonneg.mpr hge)
  have hlmax : IsLocalMax (plBimodalMap1 c_l c_r β₁ β₂ β₃) c_r :=
    Filter.eventually_of_mem (Ioi_mem_nhds hclr) fun x hx ↦ by
      rw [plBimodalMap1_at_right hclr.le]
      rcases lt_or_ge x c_r with hlt | hge
      · rw [plBimodalMap1_of_mem_Ico hx.le hlt]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right hlt.le c_l) hβ₂_pos.le
      · rw [plBimodalMap1_of_le hclr.le hge]
        linarith [mul_nonpos_of_nonpos_of_nonneg hβ₃_neg.le (sub_nonneg.mpr hge)]
  have hf2 : c_r < (plBimodalMap1 c_l c_r β₁ β₂ β₃)^[2] c_l := by
    change c_r < plBimodalMap1 c_l c_r β₁ β₂ β₃ (plBimodalMap1 c_l c_r β₁ β₂ β₃ c_l)
    rwa [plBimodalMap1_at_left hclr.le]
  have hcond : (plBimodalMap1 c_l c_r β₁ β₂ β₃ c_r < c_l ∧
        c_r < plBimodalMap1 c_l c_r β₁ β₂ β₃ c_l) ∨
      (c_l < plBimodalMap1 c_l c_r β₁ β₂ β₃ c_r ∧
        plBimodalMap1 c_l c_r β₁ β₂ β₃ c_l < c_l) :=
    Or.inr ⟨hfcr_gt, by rwa [plBimodalMap1_at_left hclr.le]⟩
  have hex := exists_apply_lt_self_lt_iterate_three_of_chaos_cond
    hf_cont hc0.le hclr hcr1.le hf2 hcond
  obtain ⟨hper, hchaos, hent⟩ := chaos_and_all_periods_of_chaos_cond
    hf_cont hf_maps hc0.le hclr hcr1.le hf2 hcond
  exact ⟨hf_cont, hf_maps, hanti1, hmono2, hanti3, hlmin, hlmax, hex, hper, hchaos, hent⟩

end PiecewiseLinearBimodal

section InnovativeHalfMap

/-- Explicit four-piece continuous piecewise-linear bimodal map on $[0, 1]$ for $p = 1/2$,
interpolating $(0, 1) \to (2/5, 9/10) \to (1/2, 1/2) \to (11/20, 3/10) \to (17/20, 7/10)
\to (1, 0)$. -/
noncomputable def innovHalfMap (x : ℝ) : ℝ :=
  if x < 2 / 5 then 1 - x / 4
  else if x < 11 / 20 then 5 / 2 - 4 * x
  else if x < 17 / 20 then 4 / 3 * x - 13 / 30
  else 14 / 3 * (1 - x)

/-- Definitional equality for `Dynamics.innovHalfMap`. -/
theorem innovHalfMap_def (x : ℝ) : innovHalfMap x =
    if x < 2 / 5 then 1 - x / 4
    else if x < 11 / 20 then 5 / 2 - 4 * x
    else if x < 17 / 20 then 4 / 3 * x - 13 / 30
    else 14 / 3 * (1 - x) := rfl

/-- First-branch evaluation of `Dynamics.innovHalfMap` for $x < 2/5$. -/
theorem innovHalfMap_of_lt_two_fifths {x : ℝ} (hx : x < 2 / 5) :
    innovHalfMap x = 1 - x / 4 := by
  simp [innovHalfMap_def, hx]

/-- Second-branch evaluation of `Dynamics.innovHalfMap` for $2/5 \le x < 11/20$. -/
theorem innovHalfMap_of_mem_Ico_mid {x : ℝ} (hx₁ : 2 / 5 ≤ x) (hx₂ : x < 11 / 20) :
    innovHalfMap x = 5 / 2 - 4 * x := by
  simp [innovHalfMap_def, not_lt.mpr hx₁, hx₂]

/-- Third-branch evaluation of `Dynamics.innovHalfMap` for $11/20 \le x < 17/20$. -/
theorem innovHalfMap_of_mem_Ico_up {x : ℝ} (hx₁ : 11 / 20 ≤ x) (hx₂ : x < 17 / 20) :
    innovHalfMap x = 4 / 3 * x - 13 / 30 := by
  simp [innovHalfMap_def, not_lt.mpr (by linarith : 2 / 5 ≤ x), not_lt.mpr hx₁, hx₂]

/-- Fourth-branch evaluation of `Dynamics.innovHalfMap` for $17/20 \le x$. -/
theorem innovHalfMap_of_le_seventeen_twentieths {x : ℝ} (hx : 17 / 20 ≤ x) :
    innovHalfMap x = 14 / 3 * (1 - x) := by
  simp [innovHalfMap_def, not_lt.mpr (by linarith : 2 / 5 ≤ x),
    not_lt.mpr (by linarith : 11 / 20 ≤ x), not_lt.mpr hx]

private lemma innovHalfMap_eq_min_max (x : ℝ) :
    innovHalfMap x =
      (-1 / 4) * min (x - 2 / 5) 0 + (-4) * (min (max x (2 / 5)) (11 / 20) - 2 / 5) +
        (4 / 3) * (min (max x (11 / 20)) (17 / 20) - 11 / 20) +
        (-14 / 3) * max (x - 17 / 20) 0 + 9 / 10 := by
  rcases lt_or_ge x (2 / 5) with h1 | h1
  · rw [innovHalfMap_of_lt_two_fifths h1, min_eq_left (by linarith), max_eq_right h1.le,
      min_eq_left (by norm_num), max_eq_right (by linarith : x ≤ 11 / 20),
      min_eq_left (by norm_num), max_eq_right (by linarith : x - 17 / 20 ≤ 0)]
    ring
  · rcases lt_or_ge x (11 / 20) with h2 | h2
    · rw [innovHalfMap_of_mem_Ico_mid h1 h2, min_eq_right (by linarith), max_eq_left h1,
        min_eq_left h2.le, max_eq_right h2.le, min_eq_left (by norm_num),
        max_eq_right (by linarith : x - 17 / 20 ≤ 0)]
      ring
    · rcases lt_or_ge x (17 / 20) with h3 | h3
      · rw [innovHalfMap_of_mem_Ico_up h2 h3, min_eq_right (by linarith),
          max_eq_left (by linarith : 2 / 5 ≤ x), min_eq_right h2, max_eq_left h2,
          min_eq_left h3.le, max_eq_right (by linarith : x - 17 / 20 ≤ 0)]
        ring
      · rw [innovHalfMap_of_le_seventeen_twentieths h3, min_eq_right (by linarith),
          max_eq_left (by linarith : 2 / 5 ≤ x), min_eq_right (by linarith : 11 / 20 ≤ x),
          max_eq_left (by linarith : 11 / 20 ≤ x), min_eq_right h3, max_eq_left (by linarith)]
        ring

/-- Global Lipschitz continuity of `Dynamics.innovHalfMap`. -/
theorem lipschitzWith_innovHalfMap : LipschitzWith 12 innovHalfMap := by
  have hsum := (((lipschitzWith_mul_min_sub (-1 / 4) (2 / 5)).add
    (lipschitzWith_mul_clamp_sub (-4) (2 / 5) (11 / 20))).add
    (lipschitzWith_mul_clamp_sub (4 / 3) (11 / 20) (17 / 20))).add
    (lipschitzWith_mul_max_sub (-14 / 3) (17 / 20))
  have hle : ‖(-1 / 4 : ℝ)‖₊ + ‖(-4 : ℝ)‖₊ + ‖(4 / 3 : ℝ)‖₊ + ‖(-14 / 3 : ℝ)‖₊ ≤ 12 := by
    change |(-1 / 4 : ℝ)| + |(-4 : ℝ)| + |(4 / 3 : ℝ)| + |(-14 / 3 : ℝ)| ≤ 12; norm_num
  intro x y
  rw [innovHalfMap_eq_min_max, innovHalfMap_eq_min_max, edist_add_right]
  exact (hsum.weaken hle) x y

/-- Global continuity of `Dynamics.innovHalfMap`. -/
theorem continuous_innovHalfMap : Continuous innovHalfMap :=
  lipschitzWith_innovHalfMap.continuous

/-- Self-mapping of `[0, 1]` under `Dynamics.innovHalfMap`. -/
theorem mapsTo_innovHalfMap : MapsTo innovHalfMap (Icc (0 : ℝ) 1) (Icc 0 1) := fun x hx ↦ by
  rcases lt_or_ge x (2 / 5) with h1 | h1
  · rw [innovHalfMap_of_lt_two_fifths h1]; exact ⟨by linarith [hx.1], by linarith [hx.1]⟩
  · rcases lt_or_ge x (11 / 20) with h2 | h2
    · rw [innovHalfMap_of_mem_Ico_mid h1 h2]; exact ⟨by linarith, by linarith⟩
    · rcases lt_or_ge x (17 / 20) with h3 | h3
      · rw [innovHalfMap_of_mem_Ico_up h2 h3]; exact ⟨by linarith, by linarith⟩
      · rw [innovHalfMap_of_le_seventeen_twentieths h3]; exact ⟨by linarith [hx.2], by linarith⟩

/-- Unique fixed point $1/2$, repelling derivative $-4$, all minimal periods $n \ge 1$, Li–Yorke
chaos, and topological entropy lower bound $(\log 2)/3$ for `Dynamics.innovHalfMap`. -/
theorem innovHalfMap_chaos_and_repelling :
    (∀ x ∈ Icc (0 : ℝ) 1, innovHalfMap x = x ↔ x = 1 / 2) ∧
    HasDerivAt innovHalfMap (-4) (1 / 2) ∧
    IsRepellingFixedPtOn innovHalfMap (Icc (0 : ℝ) 1) (1 / 2) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1, Function.minimalPeriod innovHalfMap z = n) ∧
    IsLiYorkeChaoticOn innovHalfMap (Icc (0 : ℝ) 1) ∧
    ((Real.log 2 / 3 : ℝ) : EReal) ≤ coverEntropy innovHalfMap (Icc (0 : ℝ) 1) := by
  have hfix : ∀ x ∈ Icc (0 : ℝ) 1, innovHalfMap x = x ↔ x = 1 / 2 := fun x hx ↦ by
    constructor
    · intro hfx
      rcases lt_or_ge x (2 / 5) with h1 | h1
      · rw [innovHalfMap_of_lt_two_fifths h1] at hfx; linarith
      · rcases lt_or_ge x (11 / 20) with h2 | h2
        · rw [innovHalfMap_of_mem_Ico_mid h1 h2] at hfx; linarith
        · rcases lt_or_ge x (17 / 20) with h3 | h3
          · rw [innovHalfMap_of_mem_Ico_up h2 h3] at hfx; linarith
          · rw [innovHalfMap_of_le_seventeen_twentieths h3] at hfx; linarith [hx.2]
    · rintro rfl
      rw [innovHalfMap_of_mem_Ico_mid (by norm_num) (by norm_num)]; norm_num
  have hder : HasDerivAt innovHalfMap (-4) (1 / 2) := by
    have haff : HasDerivAt (fun x : ℝ ↦ 5 / 2 - 4 * x) (-4) (1 / 2) := by
      simpa using (hasDerivAt_const_mul (4 : ℝ)).const_sub (5 / 2 : ℝ)
    refine haff.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds
      (by norm_num : (2 / 5 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 11 / 20)) fun x hx ↦ ?_)
    exact innovHalfMap_of_mem_Ico_mid hx.1.le hx.2
  have hrep : IsRepellingFixedPtOn innovHalfMap (Icc (0 : ℝ) 1) (1 / 2) :=
    isRepellingFixedPtOn_Icc_of_abs_deriv_gt_one (by norm_num)
      ((hfix (1 / 2) (by norm_num)).mpr rfl) hder (by norm_num)
  have hf_l : innovHalfMap (11 / 20) = 3 / 10 := by
    rw [innovHalfMap_of_mem_Ico_up le_rfl (by norm_num)]; norm_num
  have hf_r : innovHalfMap (17 / 20) = 7 / 10 := by
    rw [innovHalfMap_of_le_seventeen_twentieths le_rfl]; norm_num
  have hf2 : (17 / 20 : ℝ) < innovHalfMap^[2] (11 / 20) := by
    change (17 / 20 : ℝ) < innovHalfMap (innovHalfMap (11 / 20))
    rw [hf_l, innovHalfMap_of_lt_two_fifths (by norm_num)]; norm_num
  obtain ⟨hper, hchaos, hent⟩ := chaos_and_all_periods_of_chaos_cond
    continuous_innovHalfMap.continuousOn mapsTo_innovHalfMap
    (by norm_num) (by norm_num : (11 / 20 : ℝ) < 17 / 20) (by norm_num) hf2
    (Or.inr ⟨by rw [hf_r]; norm_num, by rw [hf_l]; norm_num⟩)
  exact ⟨hfix, hder, hrep, hper, hchaos, hent⟩

end InnovativeHalfMap

end Dynamics

namespace GameTheory

section InnovativeLtHalf

/-- Conditional switch rates $\rho_{ij}(x)$ constructing chaotic innovative dynamics for
$2 \times 2$ anti-coordination games with Nash equilibrium $p \in (0, 1/2)$. -/
noncomputable def innovSwitchRate (p β₂ β₃ : ℝ) (i j : Fin 2) (x : ℝ) : ℝ :=
  if i = 0 ∧ j = 1 then
    if x < p then 0
    else if x < p / (1 - p) then (x - p) / (p * x)
    else if x < 2 * p then 1 - β₂ * (1 - p / ((1 - p) * x))
    else 1 - β₃ * (1 - 2 * p / x) - β₂ * (p * (1 - 2 * p) / ((1 - p) * x))
  else if i = 1 ∧ j = 0 then
    if x < p then (p - x) / (p * (1 - x)) else 0
  else 0

/-- Definitional equality for `GameTheory.innovSwitchRate`. -/
theorem innovSwitchRate_def (p β₂ β₃ : ℝ) (i j : Fin 2) (x : ℝ) :
    innovSwitchRate p β₂ β₃ i j x =
      if i = 0 ∧ j = 1 then
        if x < p then 0
        else if x < p / (1 - p) then (x - p) / (p * x)
        else if x < 2 * p then 1 - β₂ * (1 - p / ((1 - p) * x))
        else 1 - β₃ * (1 - 2 * p / x) - β₂ * (p * (1 - 2 * p) / ((1 - p) * x))
      else if i = 1 ∧ j = 0 then
        if x < p then (p - x) / (p * (1 - x)) else 0
      else 0 := rfl

/-- Diagonal evaluation of `GameTheory.innovSwitchRate` is identically zero. -/
@[simp]
theorem innovSwitchRate_diag (p β₂ β₃ : ℝ) (i : Fin 2) (x : ℝ) :
    innovSwitchRate p β₂ β₃ i i x = 0 := by
  fin_cases i <;> simp [innovSwitchRate_def]

/-- First-branch evaluation of `GameTheory.innovSwitchRate` for $(0, 1)$ when $x < p$. -/
theorem innovSwitchRate_zero_one_of_lt {p β₂ β₃ x : ℝ} (hx : x < p) :
    innovSwitchRate p β₂ β₃ 0 1 x = 0 := by
  simp [innovSwitchRate_def, hx]

/-- Second-branch evaluation of `GameTheory.innovSwitchRate` for $(0, 1)$ when
$p \le x < p / (1 - p)$. -/
theorem innovSwitchRate_zero_one_of_mem_Ico_left {p β₂ β₃ x : ℝ}
    (hx₁ : p ≤ x) (hx₂ : x < p / (1 - p)) :
    innovSwitchRate p β₂ β₃ 0 1 x = (x - p) / (p * x) := by
  simp [innovSwitchRate_def, not_lt.mpr hx₁, hx₂]

/-- Third-branch evaluation of `GameTheory.innovSwitchRate` for $(0, 1)$ when
$p / (1 - p) \le x < 2p$. -/
theorem innovSwitchRate_zero_one_of_mem_Ico_mid {p β₂ β₃ x : ℝ}
    (hx₁ : p / (1 - p) ≤ x) (hx₂ : x < 2 * p) (hp : p < 1 / 2) (hp0 : 0 < p) :
    innovSwitchRate p β₂ β₃ 0 1 x = 1 - β₂ * (1 - p / ((1 - p) * x)) := by
  have hpx : p < p / (1 - p) := lt_div_iff₀ (by linarith) |>.mpr (by nlinarith)
  simp [innovSwitchRate_def, not_lt.mpr (hpx.le.trans hx₁), not_lt.mpr hx₁, hx₂]

/-- Fourth-branch evaluation of `GameTheory.innovSwitchRate` for $(0, 1)$ when $2p \le x$. -/
theorem innovSwitchRate_zero_one_of_le {p β₂ β₃ x : ℝ}
    (hx : 2 * p ≤ x) (hp : p < 1 / 2) (hp0 : 0 < p) :
    innovSwitchRate p β₂ β₃ 0 1 x =
      1 - β₃ * (1 - 2 * p / x) - β₂ * (p * (1 - 2 * p) / ((1 - p) * x)) := by
  have hpx : p < p / (1 - p) := lt_div_iff₀ (by linarith) |>.mpr (by nlinarith)
  have hclcr : p / (1 - p) < 2 * p := div_lt_iff₀ (by linarith) |>.mpr (by nlinarith)
  simp [innovSwitchRate_def, not_lt.mpr ((hpx.trans hclcr).le.trans hx),
    not_lt.mpr (hclcr.le.trans hx), not_lt.mpr hx]

/-- Evaluation of `GameTheory.innovSwitchRate` for $(1, 0)$ when $x < p$. -/
theorem innovSwitchRate_one_zero_of_lt {p β₂ β₃ x : ℝ} (hx : x < p) :
    innovSwitchRate p β₂ β₃ 1 0 x = (p - x) / (p * (1 - x)) := by
  simp [innovSwitchRate_def, hx]

/-- Evaluation of `GameTheory.innovSwitchRate` for $(1, 0)$ when $p \le x$. -/
theorem innovSwitchRate_one_zero_of_le {p β₂ β₃ x : ℝ} (hx : p ≤ x) :
    innovSwitchRate p β₂ β₃ 1 0 x = 0 := by
  simp [innovSwitchRate_def, not_lt.mpr hx]

/-- Nonemptiness of the admissible parameter intervals for `GameTheory.innovSwitchRate` whenever
$p \in (0, 1/2)$. -/
theorem innovSwitchRate_params_nonempty {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    (Ioo (1 / (1 - 2 * p)) (2 * (1 - p) / (1 - 2 * p))).Nonempty ∧
    (Ico (-p / ((1 - 2 * p) * (1 - p))) 0).Nonempty := by
  have h12p : 0 < 1 - 2 * p := by linarith
  have h1p : 0 < 1 - p := by linarith
  refine ⟨⟨(3 - 2 * p) / (2 * (1 - 2 * p)), ?_, ?_⟩,
    ⟨-p / ((1 - 2 * p) * (1 - p)), le_rfl, ?_⟩⟩
  · rw [div_lt_div_iff₀ h12p (by positivity)]; nlinarith
  · rw [div_lt_div_iff₀ (by positivity) h12p]; nlinarith
  · exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hp0) (mul_pos h12p h1p)

private lemma plBimodalMap1_params_of_lt_half {p β₂ β₃ : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hβ₂ : β₂ ∈ Ioo (1 / (1 - 2 * p)) (2 * (1 - p) / (1 - 2 * p)))
    (hβ₃ : β₃ ∈ Ico (-p / ((1 - 2 * p) * (1 - p))) 0) :
    0 < p / (1 - p) ∧ p / (1 - p) < 2 * p ∧ 2 * p < 1 ∧
    ((p - 1) / p) ∈ Ico (-1 / (p / (1 - p))) (-(2 * p) / (p / (1 - p))) ∧
    β₂ ∈ Ioc ((p / (1 - p)) / (2 * p - p / (1 - p))) (1 / (2 * p - p / (1 - p))) ∧
    β₃ ∈ Ico (-(p / (1 - p)) / (1 - 2 * p)) 0 := by
  have h1p : 0 < 1 - p := by linarith
  have h12p : 0 < 1 - 2 * p := by linarith
  have hpos : 0 < (1 - p) * (1 - 2 * p) := mul_pos h1p h12p
  have hcl_pos : 0 < p / (1 - p) := div_pos hp0 h1p
  have hclr : p / (1 - p) < 2 * p := div_lt_iff₀ h1p |>.mpr (by nlinarith)
  have hdiff : 2 * p - p / (1 - p) = p * (1 - 2 * p) / (1 - p) := by
    field_simp [h1p.ne']; ring
  refine ⟨hcl_pos, hclr, by linarith, ⟨le_of_eq (by field_simp [hp0.ne', h1p.ne']; ring), ?_⟩,
    ⟨?_, ?_⟩, ?_⟩
  · rw [show -(2 * p) / (p / (1 - p)) = 2 * p - 2 by field_simp [hp0.ne', h1p.ne']; ring,
      div_lt_iff₀ hp0]
    nlinarith [mul_pos_of_neg_of_neg (by linarith : 2 * p - 1 < 0) (by linarith : p - 1 < 0)]
  · rw [hdiff, show p / (1 - p) / (p * (1 - 2 * p) / (1 - p)) = 1 / (1 - 2 * p) by
      field_simp [hp0.ne', h1p.ne', h12p.ne']]
    exact hβ₂.1
  · refine hβ₂.2.le.trans ?_
    rw [hdiff, show 1 / (p * (1 - 2 * p) / (1 - p)) = (1 - p) / (p * (1 - 2 * p)) by
      field_simp [hp0.ne', h1p.ne', h12p.ne'], div_le_div_iff₀ h12p (mul_pos hp0 h12p)]
    nlinarith [neg_pos.mpr (mul_neg_of_pos_of_neg hpos (by linarith : 2 * p - 1 < 0))]
  · rwa [show -(p / (1 - p)) / (1 - 2 * p) = -p / ((1 - 2 * p) * (1 - p)) by
      field_simp [h1p.ne', h12p.ne']]

private lemma innovSwitchRate_zero_one_eq_one_sub_div {p β₂ β₃ x : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2) (hx : p ≤ x) :
    innovSwitchRate p β₂ β₃ 0 1 x =
      1 - Dynamics.plBimodalMap1 (p / (1 - p)) (2 * p) ((p - 1) / p) β₂ β₃ x / x := by
  have hx0 : x ≠ 0 := (hp0.trans_le hx).ne'
  have h1p : 1 - p ≠ 0 := by linarith
  have hpx : p < p / (1 - p) := lt_div_iff₀ (by linarith) |>.mpr (by nlinarith)
  have hclcr : p / (1 - p) < 2 * p := div_lt_iff₀ (by linarith) |>.mpr (by nlinarith)
  rcases lt_or_ge x (p / (1 - p)) with h1 | h1
  · rw [innovSwitchRate_zero_one_of_mem_Ico_left hx h1, Dynamics.plBimodalMap1_of_lt h1]
    field_simp [hp0.ne', hx0, h1p]; ring
  · rcases lt_or_ge x (2 * p) with h2 | h2
    · rw [innovSwitchRate_zero_one_of_mem_Ico_mid h1 h2 hp1 hp0,
        Dynamics.plBimodalMap1_of_mem_Ico h1 h2]
      field_simp [hx0, h1p]
    · rw [innovSwitchRate_zero_one_of_le h2 hp1 hp0, Dynamics.plBimodalMap1_of_le hclcr.le h2]
      field_simp [hx0, h1p]; ring

private lemma isInnovativeProtocol_innovSwitchRate {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) (hp : antiCoordEqProb M < 1 / 2) {β₂ β₃ : ℝ}
    (hβ₂ : β₂ ∈ Ioo (1 / (1 - 2 * antiCoordEqProb M))
      (2 * (1 - antiCoordEqProb M) / (1 - 2 * antiCoordEqProb M)))
    (hβ₃ : β₃ ∈ Ico
      (-antiCoordEqProb M / ((1 - 2 * antiCoordEqProb M) * (1 - antiCoordEqProb M))) 0) :
    IsInnovativeProtocol M (innovSwitchRate (antiCoordEqProb M) β₂ β₃) := by
  set p := antiCoordEqProb M
  set c_l := p / (1 - p); set c_r := 2 * p; set β₁ := (p - 1) / p
  have hp0 : 0 < p := (antiCoordEqProb_mem_Ioo hM).1
  have h1p : 0 < 1 - p := by linarith
  have hpc_l : p < c_l := lt_div_iff₀ h1p |>.mpr (by nlinarith)
  obtain ⟨hcl_pos, hclr, hcr1, hβ₁_mem, hβ₂_mem, hβ₃_mem⟩ :=
    plBimodalMap1_params_of_lt_half hp0 hp hβ₂ hβ₃
  obtain ⟨_, hf_maps, _, _, _, _, _, _, _, _, _⟩ :=
    Dynamics.lemma_plBimodalMap1 hcl_pos hclr hcr1 hβ₁_mem hβ₂_mem hβ₃_mem
  have hf_at_p : Dynamics.plBimodalMap1 c_l c_r β₁ β₂ β₃ p = p := by
    rw [Dynamics.plBimodalMap1_of_lt hpc_l]; dsimp only [β₁, c_l]
    field_simp [hp0.ne', h1p.ne']; ring
  have hf_lt_id : ∀ x ∈ Icc (0 : ℝ) 1, p < x →
      Dynamics.plBimodalMap1 c_l c_r β₁ β₂ β₃ x < x := fun x _ hpx ↦ by
    rcases lt_or_ge x c_l with h1 | h1
    · rw [Dynamics.plBimodalMap1_of_lt h1]
      have heq : β₁ * (x - c_l) = x - (x - p) / p := by
        dsimp only [β₁, c_l]; field_simp [hp0.ne', h1p.ne']; ring
      rw [heq]; linarith [div_pos (sub_pos.mpr hpx) hp0]
    · have hfcr_lt : Dynamics.plBimodalMap1 c_l c_r β₁ β₂ β₃ c_r < c_r := by
        rw [Dynamics.plBimodalMap1_at_right hclr.le]
        have hmul : β₂ * (c_r - c_l) < (2 * (1 - p) / (1 - 2 * p)) * (c_r - c_l) :=
          mul_lt_mul_of_pos_right hβ₂.2 (sub_pos.mpr hclr)
        have heq : (2 * (1 - p) / (1 - 2 * p)) * (c_r - c_l) = c_r := by
          dsimp only [c_l, c_r]; field_simp [h1p.ne', (by linarith : 1 - 2 * p ≠ 0)]; ring
        linarith
      rcases lt_or_ge x c_r with h2 | h2
      · rw [Dynamics.plBimodalMap1_of_mem_Ico h1 h2]
        rw [Dynamics.plBimodalMap1_at_right hclr.le] at hfcr_lt
        have hdiff_pos : 0 < c_r - c_l := sub_pos.mpr hclr
        have h1' : (x - c_l) * β₂ ≤ (x - c_l) * (c_r / (c_r - c_l)) :=
          mul_le_mul_of_nonneg_left ((le_div_iff₀ hdiff_pos).mpr hfcr_lt.le) (sub_nonneg.mpr h1)
        have h2' : (x - c_l) * (c_r / (c_r - c_l)) < x := by
          rw [← mul_div_assoc, div_lt_iff₀ hdiff_pos]; nlinarith [hcl_pos, h1, h2]
        linarith
      · rw [Dynamics.plBimodalMap1_of_le hclr.le h2]
        rw [Dynamics.plBimodalMap1_at_right hclr.le] at hfcr_lt
        linarith [mul_nonpos_of_nonpos_of_nonneg hβ₃.2.le (sub_nonneg.mpr h2)]
  have hρ_nn : ∀ i j : Fin 2, ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ innovSwitchRate p β₂ β₃ i j x := by
    intro i j x hx; revert i j; rw [Fin.forall_fin_two]; constructor <;> rw [Fin.forall_fin_two]
    · refine ⟨by simp, ?_⟩
      rcases lt_or_ge x p with hlt | hge
      · rw [innovSwitchRate_zero_one_of_lt hlt]
      · rw [innovSwitchRate_zero_one_eq_one_sub_div hp0 hp hge]
        rcases eq_or_lt_of_le hge with rfl | hgt
        · rw [hf_at_p, div_self hp0.ne', sub_self]
        · exact sub_nonneg.mpr ((div_le_one (hp0.trans hgt)).mpr (hf_lt_id x hx hgt).le)
    · refine ⟨?_, by simp⟩
      rcases lt_or_ge x p with hlt | hge
      · rw [innovSwitchRate_one_zero_of_lt hlt]
        exact div_nonneg (sub_nonneg.mpr hlt.le) (mul_nonneg hp0.le (by linarith [hx.2]))
      · rw [innovSwitchRate_one_zero_of_le hge]
  have hρ_lip : ∀ i j : Fin 2,
      ∃ K : NNReal, LipschitzOnWith K (innovSwitchRate p β₂ β₃ i j) (Icc (0 : ℝ) 1) := by
    intro i j; revert i j; rw [Fin.forall_fin_two]; constructor <;> rw [Fin.forall_fin_two]
    · refine ⟨⟨0, fun x _ y _ ↦ by simp⟩, ?_⟩
      have hleft : ∃ K : NNReal, LipschitzOnWith K (innovSwitchRate p β₂ β₃ 0 1) (Icc 0 p) :=
        exists_lipschitzOnWith_zero_left (fun _ _ hxp ↦ innovSwitchRate_zero_one_of_lt hxp)
          (by rw [innovSwitchRate_zero_one_eq_one_sub_div hp0 hp le_rfl, hf_at_p,
            div_self hp0.ne', sub_self])
      have hmul : ∃ K : NNReal, LipschitzOnWith K
          (fun x ↦ Dynamics.plBimodalMap1 c_l c_r β₁ β₂ β₃ x * x⁻¹) (Icc p 1) :=
        exists_lipschitzOnWith_mul_of_bdd
          ⟨‖β₁‖₊ + ‖β₂‖₊ + ‖β₃‖₊,
            (Dynamics.lipschitzWith_plBimodalMap1 hclr.le β₁ β₂ β₃).lipschitzOnWith⟩
          (let ⟨K, hK⟩ := exists_lipschitzOnWith_inv_Ici hp0; ⟨K, hK.mono fun _ hx ↦ hx.1⟩)
          ⟨1, zero_le_one, fun x hx ↦ by
            have hfx := hf_maps ⟨hp0.le.trans hx.1, hx.2⟩
            rw [abs_of_nonneg hfx.1]; exact hfx.2⟩
          ⟨1 / p, by positivity, fun x hx ↦ by
            rw [abs_of_nonneg (inv_nonneg.mpr (hp0.le.trans hx.1)), one_div]
            exact inv_anti₀ hp0 hx.1⟩
      have hright : ∃ K : NNReal, LipschitzOnWith K (innovSwitchRate p β₂ β₃ 0 1) (Icc p 1) :=
        exists_lipschitzOnWith_const_sub hmul fun x hx ↦ by
          rw [innovSwitchRate_zero_one_eq_one_sub_div hp0 hp hx.1, div_eq_mul_inv]
      exact exists_lipschitzOnWith_Icc_union hp0.le (by linarith) hleft hright
    · refine ⟨?_, ⟨0, fun x _ y _ ↦ by simp⟩⟩
      have hsub_lip : ∃ K : NNReal, LipschitzOnWith K (fun x : ℝ ↦ p - x) (Icc 0 p) :=
        ⟨1, fun x _ y _ ↦ by
          simp only [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
          rw [show (p - x) - (p - y) = -(x - y) by ring, abs_neg]⟩
      have hinv_lip : ∃ K : NNReal,
          LipschitzOnWith K (fun x : ℝ ↦ p⁻¹ * (1 - x)⁻¹) (Icc 0 p) :=
        let ⟨K, hK⟩ := exists_lipschitzOnWith_inv_one_sub_Iic (by linarith : p < 1)
        ⟨‖p⁻¹‖₊ * K, (lipschitzWith_const_mul p⁻¹).lipschitzOnWith.comp
          (hK.mono fun _ hx ↦ hx.2) (mapsTo_univ _ _)⟩
      obtain ⟨K, hK⟩ := exists_lipschitzOnWith_mul_of_bdd hsub_lip hinv_lip
        ⟨1, zero_le_one, fun x hx ↦ by rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]; linarith [hx.1]⟩
        ⟨1 / (p * (1 - p)), by positivity, fun x hx ↦ by
          have h1x : 0 < 1 - x := by linarith [hx.2]
          rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hp0.le) (inv_nonneg.mpr h1x.le)),
            ← mul_inv, one_div]
          exact inv_anti₀ (mul_pos hp0 h1p) (mul_le_mul_of_nonneg_left (by linarith [hx.2])
            hp0.le)⟩
      have hleft : ∃ K : NNReal, LipschitzOnWith K (innovSwitchRate p β₂ β₃ 1 0) (Icc 0 p) :=
        ⟨K, fun x hx y hy ↦ by
          have hval : ∀ t ∈ Icc 0 p,
              innovSwitchRate p β₂ β₃ 1 0 t = (p - t) * (p⁻¹ * (1 - t)⁻¹) := fun t ht ↦
            (eq_or_lt_of_le ht.2).elim
              (fun heq ↦ by subst heq; rw [innovSwitchRate_one_zero_of_le le_rfl]; simp)
              (fun hlt ↦ by rw [innovSwitchRate_one_zero_of_lt hlt]
                            field_simp [hp0.ne', (by linarith : 1 - t ≠ 0)])
          rw [hval x hx, hval y hy]; exact hK hx hy⟩
      have hright : ∃ K : NNReal, LipschitzOnWith K (innovSwitchRate p β₂ β₃ 1 0) (Icc p 1) :=
        ⟨0, fun x hx y hy ↦ by
          rw [innovSwitchRate_one_zero_of_le hx.1, innovSwitchRate_one_zero_of_le hy.1]; simp⟩
      exact exists_lipschitzOnWith_Icc_union hp0.le (by linarith) hleft hright
  rw [isInnovativeProtocol_iff_fin_two hM]
  refine ⟨hρ_nn, hρ_lip, fun x hx ↦ ⟨by simp, by simp, fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩⟩
  · exact ⟨innovSwitchRate_zero_one_of_lt hlt, by
      rw [innovSwitchRate_one_zero_of_lt hlt]
      exact div_pos (sub_pos.mpr hlt) (mul_pos hp0 (by linarith [hx.2]))⟩
  · subst heq
    exact ⟨by rw [innovSwitchRate_zero_one_eq_one_sub_div hp0 hp le_rfl, hf_at_p,
      div_self hp0.ne', sub_self], innovSwitchRate_one_zero_of_le le_rfl⟩
  · refine ⟨?_, innovSwitchRate_one_zero_of_le hgt.le⟩
    rw [innovSwitchRate_zero_one_eq_one_sub_div hp0 hp hgt.le]
    exact sub_pos.mpr ((div_lt_one (hp0.trans hgt)).mpr (hf_lt_id x hx hgt))

/-- Chaotic innovative dynamics for $2 \times 2$ anti-coordination games with $p \in (0, 1/2)$:
`GameTheory.innovSwitchRate` forms an innovative protocol whose $\delta = 1$ update map coincides
with `Dynamics.plBimodalMap1` on $[0, 1]$, has unique fixed point $p$ (which is repelling),
realizes all minimal periods $n \ge 1$, is Li–Yorke chaotic, and has topological entropy at least
$(\log 2) / 3$. -/
theorem prop_innovative_chaos_lt_half {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) (hp : antiCoordEqProb M < 1 / 2) {β₂ β₃ : ℝ}
    (hβ₂ : β₂ ∈ Ioo (1 / (1 - 2 * antiCoordEqProb M))
      (2 * (1 - antiCoordEqProb M) / (1 - 2 * antiCoordEqProb M)))
    (hβ₃ : β₃ ∈ Ico
      (-antiCoordEqProb M / ((1 - 2 * antiCoordEqProb M) * (1 - antiCoordEqProb M))) 0) :
    IsInnovativeProtocol M (innovSwitchRate (antiCoordEqProb M) β₂ β₃) ∧
    (∀ x ∈ Icc (0 : ℝ) 1,
      updateMap (innovSwitchRate (antiCoordEqProb M) β₂ β₃) 1 x =
        Dynamics.plBimodalMap1 (antiCoordEqProb M / (1 - antiCoordEqProb M))
          (2 * antiCoordEqProb M) ((antiCoordEqProb M - 1) / antiCoordEqProb M) β₂ β₃ x) ∧
    MapsTo (updateMap (innovSwitchRate (antiCoordEqProb M) β₂ β₃) 1) (Icc (0 : ℝ) 1) (Icc 0 1) ∧
    ContinuousOn (updateMap (innovSwitchRate (antiCoordEqProb M) β₂ β₃) 1) (Icc (0 : ℝ) 1) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1,
      Function.minimalPeriod (updateMap (innovSwitchRate (antiCoordEqProb M) β₂ β₃) 1) z = n) ∧
    _root_.Dynamics.IsLiYorkeChaoticOn
      (updateMap (innovSwitchRate (antiCoordEqProb M) β₂ β₃) 1) (Icc (0 : ℝ) 1) ∧
    ((Real.log 2 / 3 : ℝ) : EReal) ≤
      _root_.Dynamics.coverEntropy
        (updateMap (innovSwitchRate (antiCoordEqProb M) β₂ β₃) 1) (Icc (0 : ℝ) 1) ∧
    (∀ x ∈ Icc (0 : ℝ) 1,
      updateMap (innovSwitchRate (antiCoordEqProb M) β₂ β₃) 1 x = x ↔ x = antiCoordEqProb M) ∧
    Dynamics.IsRepellingFixedPtOn
      (updateMap (innovSwitchRate (antiCoordEqProb M) β₂ β₃) 1)
      (Icc (0 : ℝ) 1) (antiCoordEqProb M) := by
  set p := antiCoordEqProb M; set c_l := p / (1 - p); set c_r := 2 * p; set β₁ := (p - 1) / p
  have hp0 : 0 < p := (antiCoordEqProb_mem_Ioo hM).1
  have h1p : 0 < 1 - p := by linarith
  have hpc_l : p < c_l := lt_div_iff₀ h1p |>.mpr (by nlinarith)
  obtain ⟨hcl_pos, hclr, hcr1, hβ₁_mem, hβ₂_mem, hβ₃_mem⟩ :=
    plBimodalMap1_params_of_lt_half hp0 hp hβ₂ hβ₃
  obtain ⟨hf_cont, hf_maps, _, _, _, _, _, _, _, _, _⟩ :=
    Dynamics.lemma_plBimodalMap1 hcl_pos hclr hcr1 hβ₁_mem hβ₂_mem hβ₃_mem
  have hρ_innov := isInnovativeProtocol_innovSwitchRate hM hp hβ₂ hβ₃
  have hF_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      updateMap (innovSwitchRate p β₂ β₃) 1 x =
        Dynamics.plBimodalMap1 c_l c_r β₁ β₂ β₃ x := fun x _ ↦ by
    rw [updateMap_def]
    rcases lt_or_ge x p with hlt | hge
    · rw [innovSwitchRate_zero_one_of_lt hlt, innovSwitchRate_one_zero_of_lt hlt,
        Dynamics.plBimodalMap1_of_lt (hlt.trans hpc_l)]
      dsimp only [c_l, β₁]; field_simp [hp0.ne', h1p.ne', (by linarith : 1 - x ≠ 0)]; ring
    · rw [innovSwitchRate_one_zero_of_le hge, innovSwitchRate_zero_one_eq_one_sub_div hp0 hp hge]
      dsimp only [c_l, c_r, β₁]; field_simp [(hp0.trans_le hge).ne']; ring
  have hF_maps : MapsTo (updateMap (innovSwitchRate p β₂ β₃) 1) (Icc (0 : ℝ) 1) (Icc 0 1) :=
    fun x hx ↦ (hF_eq x hx).symm ▸ hf_maps hx
  have hF_cont : ContinuousOn (updateMap (innovSwitchRate p β₂ β₃) 1) (Icc (0 : ℝ) 1) :=
    hf_cont.congr hF_eq
  have hcl_mem : c_l ∈ Icc (0 : ℝ) 1 := ⟨hcl_pos.le, (hclr.trans hcr1).le⟩
  have hcr_mem : c_r ∈ Icc (0 : ℝ) 1 := ⟨(hcl_pos.trans hclr).le, hcr1.le⟩
  have hF_iter2 : c_r < (updateMap (innovSwitchRate p β₂ β₃) 1)^[2] c_l := by
    change c_r < updateMap (innovSwitchRate p β₂ β₃) 1
      (updateMap (innovSwitchRate p β₂ β₃) 1 c_l)
    rw [hF_eq c_l hcl_mem, hF_eq _ (hf_maps hcl_mem), Dynamics.plBimodalMap1_at_left hclr.le,
      Dynamics.plBimodalMap1_of_lt hcl_pos]
    have hmul : β₁ * c_l < (-c_r / c_l) * c_l := mul_lt_mul_of_pos_right hβ₁_mem.2 hcl_pos
    rw [div_mul_cancel₀ _ hcl_pos.ne'] at hmul; linarith
  have hF_cond :
      (updateMap (innovSwitchRate p β₂ β₃) 1 c_r < c_l ∧
        c_r < updateMap (innovSwitchRate p β₂ β₃) 1 c_l) ∨
      (c_l < updateMap (innovSwitchRate p β₂ β₃) 1 c_r ∧
        updateMap (innovSwitchRate p β₂ β₃) 1 c_l < c_l) := by
    rw [hF_eq c_l hcl_mem, hF_eq c_r hcr_mem,
      Dynamics.plBimodalMap1_at_left hclr.le, Dynamics.plBimodalMap1_at_right hclr.le]
    refine Or.inr ⟨?_, hcl_pos⟩
    have hmul : (c_l / (c_r - c_l)) * (c_r - c_l) < β₂ * (c_r - c_l) :=
      mul_lt_mul_of_pos_right hβ₂_mem.1 (sub_pos.mpr hclr)
    rwa [div_mul_cancel₀ _ (sub_pos.mpr hclr).ne'] at hmul
  obtain ⟨hF_per, hF_chaos, hF_ent⟩ := Dynamics.chaos_and_all_periods_of_chaos_cond
    hF_cont hF_maps hcl_pos.le hclr hcr1.le hF_iter2 hF_cond
  have hF_fix : ∀ x ∈ Icc (0 : ℝ) 1, updateMap (innovSwitchRate p β₂ β₃) 1 x = x ↔ x = p :=
    fun x hx ↦ fixedPt_innovUpdateMap_iff hM hρ_innov one_pos hx
  have hF_der : HasDerivAt (updateMap (innovSwitchRate p β₂ β₃) 1) β₁ p := by
    have haff : HasDerivAt (fun x : ℝ ↦ β₁ * (x - c_l)) β₁ p := by
      simpa using ((hasDerivAt_id p).sub (hasDerivAt_const p c_l)).const_mul β₁
    refine haff.congr_of_eventuallyEq (Filter.eventually_of_mem
      (Ioo_mem_nhds hp0 hpc_l) fun x hx ↦ ?_)
    rw [hF_eq x ⟨hx.1.le, (hx.2.trans (hclr.trans hcr1)).le⟩, Dynamics.plBimodalMap1_of_lt hx.2]
  have hF_rep : Dynamics.IsRepellingFixedPtOn (updateMap (innovSwitchRate p β₂ β₃) 1)
      (Icc (0 : ℝ) 1) p := by
    have habs : 1 < |β₁| := by
      have hneg : β₁ < -1 := by dsimp only [β₁]; rw [div_lt_iff₀ hp0]; linarith
      rw [abs_of_neg (by linarith)]; linarith
    exact Dynamics.isRepellingFixedPtOn_Icc_of_abs_deriv_gt_one
      (antiCoordEqProb_mem_Ioo hM) ((hF_fix p (antiCoordEqProb_mem_Icc hM)).mpr rfl)
      hF_der habs
  exact ⟨hρ_innov, hF_eq, hF_maps, hF_cont, hF_per, hF_chaos, hF_ent, hF_fix, hF_rep⟩

end InnovativeLtHalf

section InnovativeGtHalf

/-- Dual conditional switch rates $\widetilde{\rho}_{ij}(x) = \rho_{1-i,1-j}(1 - x)$ for
anti-coordination games with Nash equilibrium $\widetilde{p} \in (1/2, 1)$. -/
noncomputable def innovDualSwitchRate (p_tilde β₂ β₃ : ℝ) (i j : Fin 2) (x : ℝ) : ℝ :=
  innovSwitchRate (1 - p_tilde) β₂ β₃ (1 - i) (1 - j) (1 - x)

/-- Definitional equality for `GameTheory.innovDualSwitchRate`. -/
theorem innovDualSwitchRate_def (p_tilde β₂ β₃ : ℝ) (i j : Fin 2) (x : ℝ) :
    innovDualSwitchRate p_tilde β₂ β₃ i j x =
      innovSwitchRate (1 - p_tilde) β₂ β₃ (1 - i) (1 - j) (1 - x) := rfl

/-- Pointwise evaluation of `GameTheory.innovDualSwitchRate`. -/
@[simp, grind =]
theorem innovDualSwitchRate_apply (p_tilde β₂ β₃ : ℝ) (i j : Fin 2) (x : ℝ) :
    innovDualSwitchRate p_tilde β₂ β₃ i j x =
      innovSwitchRate (1 - p_tilde) β₂ β₃ (1 - i) (1 - j) (1 - x) := rfl

/-- Chaotic innovative dynamics for $2 \times 2$ anti-coordination games with
$\widetilde{p} \in (1/2, 1)$ via strategy-swap reflection conjugacy. -/
theorem prop_innovative_chaos_gt_half {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) (hp : 1 / 2 < antiCoordEqProb M) {β₂ β₃ : ℝ}
    (hβ₂ : β₂ ∈ Ioo (1 / (2 * antiCoordEqProb M - 1))
      (2 * antiCoordEqProb M / (2 * antiCoordEqProb M - 1)))
    (hβ₃ : β₃ ∈ Ico
      (-(1 - antiCoordEqProb M) / ((2 * antiCoordEqProb M - 1) * antiCoordEqProb M)) 0) :
    IsInnovativeProtocol M (innovDualSwitchRate (antiCoordEqProb M) β₂ β₃) ∧
    MapsTo (updateMap (innovDualSwitchRate (antiCoordEqProb M) β₂ β₃) 1) (Icc (0 : ℝ) 1) (Icc 0 1) ∧
    ContinuousOn (updateMap (innovDualSwitchRate (antiCoordEqProb M) β₂ β₃) 1) (Icc (0 : ℝ) 1) ∧
    0 < 2 * antiCoordEqProb M - 1 ∧
    2 * antiCoordEqProb M - 1 < (2 * antiCoordEqProb M - 1) / antiCoordEqProb M ∧
    (2 * antiCoordEqProb M - 1) / antiCoordEqProb M < 1 ∧
    StrictAntiOn (updateMap (innovDualSwitchRate (antiCoordEqProb M) β₂ β₃) 1)
      (Icc 0 (2 * antiCoordEqProb M - 1)) ∧
    StrictMonoOn (updateMap (innovDualSwitchRate (antiCoordEqProb M) β₂ β₃) 1)
      (Icc (2 * antiCoordEqProb M - 1) ((2 * antiCoordEqProb M - 1) / antiCoordEqProb M)) ∧
    StrictAntiOn (updateMap (innovDualSwitchRate (antiCoordEqProb M) β₂ β₃) 1)
      (Icc ((2 * antiCoordEqProb M - 1) / antiCoordEqProb M) 1) ∧
    IsLocalMin (updateMap (innovDualSwitchRate (antiCoordEqProb M) β₂ β₃) 1)
      (2 * antiCoordEqProb M - 1) ∧
    IsLocalMax (updateMap (innovDualSwitchRate (antiCoordEqProb M) β₂ β₃) 1)
      ((2 * antiCoordEqProb M - 1) / antiCoordEqProb M) ∧
    (∀ x ∈ Icc 0 (2 * antiCoordEqProb M - 1),
      updateMap (innovDualSwitchRate (antiCoordEqProb M) β₂ β₃) 1 x =
        β₃ * (x - (2 * antiCoordEqProb M - 1)) +
          (1 - β₂ * ((1 - antiCoordEqProb M) * (2 * antiCoordEqProb M - 1) /
            antiCoordEqProb M))) ∧
    (∀ x ∈ Icc (2 * antiCoordEqProb M - 1) ((2 * antiCoordEqProb M - 1) / antiCoordEqProb M),
      updateMap (innovDualSwitchRate (antiCoordEqProb M) β₂ β₃) 1 x =
        1 + β₂ * (x - (2 * antiCoordEqProb M - 1) / antiCoordEqProb M)) ∧
    (∀ x ∈ Icc ((2 * antiCoordEqProb M - 1) / antiCoordEqProb M) 1,
      updateMap (innovDualSwitchRate (antiCoordEqProb M) β₂ β₃) 1 x =
        (-antiCoordEqProb M / (1 - antiCoordEqProb M)) * (x - 1)) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1,
      Function.minimalPeriod (updateMap (innovDualSwitchRate (antiCoordEqProb M) β₂ β₃) 1) z = n) ∧
    _root_.Dynamics.IsLiYorkeChaoticOn
      (updateMap (innovDualSwitchRate (antiCoordEqProb M) β₂ β₃) 1) (Icc (0 : ℝ) 1) ∧
    ((Real.log 2 / 3 : ℝ) : EReal) ≤
      _root_.Dynamics.coverEntropy
        (updateMap (innovDualSwitchRate (antiCoordEqProb M) β₂ β₃) 1) (Icc (0 : ℝ) 1) ∧
    (∀ x ∈ Icc (0 : ℝ) 1,
      updateMap (innovDualSwitchRate (antiCoordEqProb M) β₂ β₃) 1 x = x ↔
        x = antiCoordEqProb M) ∧
    Dynamics.IsRepellingFixedPtOn
      (updateMap (innovDualSwitchRate (antiCoordEqProb M) β₂ β₃) 1)
      (Icc (0 : ℝ) 1) (antiCoordEqProb M) := by
  set p_tilde := antiCoordEqProb M; set p := 1 - p_tilde
  have hM_dual : IsAntiCoordMatrix (dualMatrix M) := isAntiCoordMatrix_dualMatrix hM
  have hp_dual : antiCoordEqProb (dualMatrix M) = p := antiCoordEqProb_dualMatrix hM
  have hp_lt : antiCoordEqProb (dualMatrix M) < 1 / 2 := by rw [hp_dual]; linarith
  have hp_pos : 0 < p := hp_dual ▸ (antiCoordEqProb_mem_Ioo hM_dual).1
  have hp_tilde_pos : 0 < p_tilde := (antiCoordEqProb_mem_Ioo hM).1
  have h12p : 1 - 2 * antiCoordEqProb (dualMatrix M) = 2 * p_tilde - 1 := by
    rw [hp_dual]; dsimp only [p]; ring
  have h1p : 1 - antiCoordEqProb (dualMatrix M) = p_tilde := by
    rw [hp_dual]; dsimp only [p]; ring
  have hβ₂_dual : β₂ ∈ Ioo (1 / (1 - 2 * antiCoordEqProb (dualMatrix M)))
      (2 * (1 - antiCoordEqProb (dualMatrix M)) / (1 - 2 * antiCoordEqProb (dualMatrix M))) := by
    rw [h12p, h1p]; exact hβ₂
  have hβ₃_dual : β₃ ∈ Ico
      (-antiCoordEqProb (dualMatrix M) /
        ((1 - 2 * antiCoordEqProb (dualMatrix M)) * (1 - antiCoordEqProb (dualMatrix M)))) 0 := by
    rw [h12p, h1p, hp_dual]; exact hβ₃
  obtain ⟨hρ_dual, hF_eq, hF_maps, hF_cont, hF_per, hF_chaos, _, hF_fix, hF_rep⟩ :=
    prop_innovative_chaos_lt_half hM_dual hp_lt hβ₂_dual hβ₃_dual
  have hsym : ∀ i j : Fin 2, ∀ x ∈ Icc (0 : ℝ) 1,
      innovDualSwitchRate p_tilde β₂ β₃ i j x =
        innovSwitchRate (antiCoordEqProb (dualMatrix M)) β₂ β₃ (1 - i) (1 - j) (1 - x) :=
    fun i j x _ ↦ by rw [innovDualSwitchRate_apply, hp_dual]
  have hρ_innov : IsInnovativeProtocol M (innovDualSwitchRate p_tilde β₂ β₃) := by
    have h := isInnovativeProtocol_dualMatrix hρ_dual hsym
    rwa [dualMatrix_dualMatrix] at h
  have hsym01 : ∀ x ∈ Icc (0 : ℝ) 1,
      innovDualSwitchRate p_tilde β₂ β₃ 0 1 x =
        innovSwitchRate (antiCoordEqProb (dualMatrix M)) β₂ β₃ 1 0 (1 - x) ∧
      innovDualSwitchRate p_tilde β₂ β₃ 1 0 x =
        innovSwitchRate (antiCoordEqProb (dualMatrix M)) β₂ β₃ 0 1 (1 - x) := fun x hx ↦
    ⟨by simpa using hsym 0 1 x hx, by simpa using hsym 1 0 x hx⟩
  obtain ⟨hconj, hG_maps, hG_cont_imp, hG_chaos_imp, hG_per_imp, hG_rep_imp, hG_fix_imp⟩ :=
    Dynamics.innov_symmetry_conjugacy hsym01 hF_maps
  have hG_cont := hG_cont_imp hF_cont
  have hG_chaos := hG_chaos_imp hF_chaos
  have hG_per := hG_per_imp hF_per
  have hG_rep : Dynamics.IsRepellingFixedPtOn
      (updateMap (innovDualSwitchRate p_tilde β₂ β₃) 1) (Icc (0 : ℝ) 1) p_tilde := by
    have h := hG_rep_imp (antiCoordEqProb (dualMatrix M)) hF_rep
    rwa [hp_dual, show 1 - p = p_tilde by dsimp only [p]; ring] at h
  have hG_fix : ∀ x ∈ Icc (0 : ℝ) 1,
      updateMap (innovDualSwitchRate p_tilde β₂ β₃) 1 x = x ↔ x = p_tilde := by
    have h := hG_fix_imp (antiCoordEqProb (dualMatrix M)) hF_fix
    rwa [hp_dual, show 1 - p = p_tilde by dsimp only [p]; ring] at h
  have hcl_lt : 0 < 2 * p_tilde - 1 := by linarith
  have hcr_lt1 : (2 * p_tilde - 1) / p_tilde < 1 := (div_lt_one hp_tilde_pos).mpr (by linarith)
  have hclr : 2 * p_tilde - 1 < (2 * p_tilde - 1) / p_tilde :=
    lt_div_iff₀ hp_tilde_pos |>.mpr (by nlinarith)
  have hG_ent : ((Real.log 2 / 3 : ℝ) : EReal) ≤
      _root_.Dynamics.coverEntropy
        (updateMap (innovDualSwitchRate p_tilde β₂ β₃) 1) (Icc (0 : ℝ) 1) := by
    obtain ⟨z3, hz3_mem, hz3_mp⟩ := hG_per 3 (by decide)
    exact (_root_.Dynamics.le_coverEntropy_and_isLiYorkeChaoticOn_of_minimalPeriod_three_of_mapsTo
      hG_cont hG_maps hz3_mem hz3_mp).1
  obtain ⟨hcl_pos_dual, hclr_dual, hcr1_dual, hβ₁_mem, hβ₂_mem, hβ₃_mem⟩ :=
    plBimodalMap1_params_of_lt_half (antiCoordEqProb_mem_Ioo hM_dual).1 hp_lt hβ₂_dual hβ₃_dual
  obtain ⟨_, _, hanti1_dual, hmono2_dual, hanti3_dual, hlmin_dual, hlmax_dual, _, _, _, _⟩ :=
    Dynamics.lemma_plBimodalMap1 hcl_pos_dual hclr_dual hcr1_dual hβ₁_mem hβ₂_mem hβ₃_mem
  set c_l := antiCoordEqProb (dualMatrix M) / (1 - antiCoordEqProb (dualMatrix M))
  set c_r := 2 * antiCoordEqProb (dualMatrix M)
  set β₁ := (antiCoordEqProb (dualMatrix M) - 1) / antiCoordEqProb (dualMatrix M)
  have hcl_eq : c_l = p / p_tilde := by
    dsimp only [c_l]; rw [hp_dual, show 1 - p = p_tilde by dsimp only [p]; ring]
  have hcr_eq : c_r = 2 * p := by dsimp only [c_r]; rw [hp_dual]
  have heq_l : 1 - ((2 * p_tilde - 1) / p_tilde) = c_l := by
    rw [hcl_eq]; field_simp [hp_tilde_pos.ne']; dsimp only [p]; ring
  have heq_r : 1 - (2 * p_tilde - 1) = c_r := by rw [hcr_eq]; dsimp only [p]; ring
  have hG_bimod : ∀ x ∈ Icc (0 : ℝ) 1,
      updateMap (innovDualSwitchRate p_tilde β₂ β₃) 1 x =
        1 - Dynamics.plBimodalMap1 c_l c_r β₁ β₂ β₃ (1 - x) := fun x hx ↦ by
    rw [hconj x hx, hF_eq (1 - x) ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩]
  have hanti1 : StrictAntiOn (updateMap (innovDualSwitchRate p_tilde β₂ β₃) 1)
      (Icc 0 (2 * p_tilde - 1)) := by
    refine strictAntiOn_reflect_Icc (fun x hx ↦ hG_bimod x ⟨hx.1, hx.2.trans (hclr.trans
      hcr_lt1).le⟩) ?_
    rwa [sub_zero, heq_r]
  have hmono2 : StrictMonoOn (updateMap (innovDualSwitchRate p_tilde β₂ β₃) 1)
      (Icc (2 * p_tilde - 1) ((2 * p_tilde - 1) / p_tilde)) := by
    refine strictMonoOn_reflect_Icc (fun x hx ↦ hG_bimod x ⟨hcl_lt.le.trans hx.1,
      hx.2.trans hcr_lt1.le⟩) ?_
    rwa [heq_l, heq_r]
  have hanti3 : StrictAntiOn (updateMap (innovDualSwitchRate p_tilde β₂ β₃) 1)
      (Icc ((2 * p_tilde - 1) / p_tilde) 1) := by
    refine strictAntiOn_reflect_Icc (fun x hx ↦ hG_bimod x ⟨(hcl_lt.trans hclr).le.trans hx.1,
      hx.2⟩) ?_
    rwa [sub_self, heq_l]
  have hlmin : IsLocalMin (updateMap (innovDualSwitchRate p_tilde β₂ β₃) 1) (2 * p_tilde - 1) :=
    isLocalMin_reflect_Icc ⟨hcl_lt, hclr.trans hcr_lt1⟩ hG_bimod (heq_r ▸ hlmax_dual)
  have hlmax : IsLocalMax (updateMap (innovDualSwitchRate p_tilde β₂ β₃) 1)
      ((2 * p_tilde - 1) / p_tilde) :=
    isLocalMax_reflect_Icc ⟨hcl_lt.trans hclr, hcr_lt1⟩ hG_bimod (heq_l ▸ hlmin_dual)
  have hpiece1 : ∀ x ∈ Icc 0 (2 * p_tilde - 1),
      updateMap (innovDualSwitchRate p_tilde β₂ β₃) 1 x =
        β₃ * (x - (2 * p_tilde - 1)) +
          (1 - β₂ * ((1 - p_tilde) * (2 * p_tilde - 1) / p_tilde)) := fun x hx ↦ by
    rw [hG_bimod x ⟨hx.1, hx.2.trans (hclr.trans hcr_lt1).le⟩,
      Dynamics.plBimodalMap1_of_le hclr_dual.le (by linarith [hx.2, heq_r]), hcl_eq, hcr_eq]
    have hdiff : 2 * p - p / p_tilde = (1 - p_tilde) * (2 * p_tilde - 1) / p_tilde := by
      dsimp only [p]; field_simp [hp_tilde_pos.ne']
    rw [hdiff, show 1 - x - 2 * p = -(x - (2 * p_tilde - 1)) by dsimp only [p]; ring]; ring
  have hpiece2 : ∀ x ∈ Icc (2 * p_tilde - 1) ((2 * p_tilde - 1) / p_tilde),
      updateMap (innovDualSwitchRate p_tilde β₂ β₃) 1 x =
        1 + β₂ * (x - (2 * p_tilde - 1) / p_tilde) := fun x hx ↦ by
    rw [hG_bimod x ⟨hcl_lt.le.trans hx.1, hx.2.trans hcr_lt1.le⟩,
      Dynamics.plBimodalMap1_of_mem_Icc (by linarith [hx.2, heq_l]) (by linarith [hx.1, heq_r]),
      hcl_eq]
    have hsub : 1 - x - p / p_tilde = -(x - (2 * p_tilde - 1) / p_tilde) := by
      dsimp only [p]; field_simp [hp_tilde_pos.ne']; ring
    rw [hsub]; ring
  have hpiece3 : ∀ x ∈ Icc ((2 * p_tilde - 1) / p_tilde) 1,
      updateMap (innovDualSwitchRate p_tilde β₂ β₃) 1 x =
        (-p_tilde / (1 - p_tilde)) * (x - 1) := fun x hx ↦ by
    rw [hG_bimod x ⟨(hcl_lt.trans hclr).le.trans hx.1, hx.2⟩,
      Dynamics.plBimodalMap1_of_le_left hclr_dual.le (by linarith [hx.1, heq_l])]
    have h1pt : 1 - p_tilde ≠ 0 := by dsimp only [p] at hp_pos; exact hp_pos.ne'
    have hβ₁_eq : β₁ = -p_tilde / (1 - p_tilde) := by
      dsimp only [β₁]; rw [hp_dual]; dsimp only [p]; field_simp [h1pt]; ring
    have hcanc : (-p_tilde / (1 - p_tilde)) * (p / p_tilde) = -1 := by
      dsimp only [p]; field_simp [hp_tilde_pos.ne', h1pt]
    rw [hβ₁_eq, hcl_eq, mul_sub, hcanc]; ring
  exact ⟨hρ_innov, hG_maps, hG_cont, hcl_lt, hclr, hcr_lt1, hanti1, hmono2, hanti3,
    hlmin, hlmax, hpiece1, hpiece2, hpiece3, hG_per, hG_chaos, hG_ent, hG_fix, hG_rep⟩

end InnovativeGtHalf

section InnovativeEqHalf

/-- Explicit innovative conditional switch rates constructing chaotic dynamics for $2 \times 2$
anti-coordination games with symmetric equilibrium $p = 1/2$. -/
noncomputable def innovHalfSwitchRate (i j : Fin 2) (x : ℝ) : ℝ :=
  if i = 0 ∧ j = 1 then
    if x ≤ 1 / 2 then 0 else (x - Dynamics.innovHalfMap x) / x
  else if i = 1 ∧ j = 0 then
    if x < 1 / 2 then (Dynamics.innovHalfMap x - x) / (1 - x) else 0
  else 0

/-- Definitional equality for `GameTheory.innovHalfSwitchRate`. -/
theorem innovHalfSwitchRate_def (i j : Fin 2) (x : ℝ) :
    innovHalfSwitchRate i j x =
      if i = 0 ∧ j = 1 then
        if x ≤ 1 / 2 then 0 else (x - Dynamics.innovHalfMap x) / x
      else if i = 1 ∧ j = 0 then
        if x < 1 / 2 then (Dynamics.innovHalfMap x - x) / (1 - x) else 0
      else 0 := rfl

/-- Diagonal evaluation of `GameTheory.innovHalfSwitchRate` is identically zero. -/
@[simp]
theorem innovHalfSwitchRate_diag (i : Fin 2) (x : ℝ) : innovHalfSwitchRate i i x = 0 := by
  fin_cases i <;> simp [innovHalfSwitchRate_def]

/-- Evaluation of `GameTheory.innovHalfSwitchRate` for $(0, 1)$. -/
theorem innovHalfSwitchRate_zero_one (x : ℝ) :
    innovHalfSwitchRate 0 1 x =
      if x ≤ 1 / 2 then 0 else (x - Dynamics.innovHalfMap x) / x := rfl

/-- Evaluation of `GameTheory.innovHalfSwitchRate` for $(1, 0)$. -/
theorem innovHalfSwitchRate_one_zero (x : ℝ) :
    innovHalfSwitchRate 1 0 x =
      if x < 1 / 2 then (Dynamics.innovHalfMap x - x) / (1 - x) else 0 := rfl

private lemma self_lt_innovHalfMap {x : ℝ} (hx : x < 1 / 2) : x < Dynamics.innovHalfMap x := by
  rcases lt_or_ge x (2 / 5) with h1 | h1
  · rw [Dynamics.innovHalfMap_of_lt_two_fifths h1]; linarith
  · rw [Dynamics.innovHalfMap_of_mem_Ico_mid h1 (by linarith)]; linarith

private lemma innovHalfMap_lt_self {x : ℝ} (hx : 1 / 2 < x) : Dynamics.innovHalfMap x < x := by
  rcases lt_or_ge x (11 / 20) with h2 | h2
  · rw [Dynamics.innovHalfMap_of_mem_Ico_mid (by linarith) h2]; linarith
  · rcases lt_or_ge x (17 / 20) with h3 | h3
    · rw [Dynamics.innovHalfMap_of_mem_Ico_up h2 h3]; linarith
    · rw [Dynamics.innovHalfMap_of_le_seventeen_twentieths h3]; linarith

private lemma isInnovativeProtocol_innovHalfSwitchRate {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) (hp : antiCoordEqProb M = 1 / 2) :
    IsInnovativeProtocol M innovHalfSwitchRate := by
  have hhalf : Dynamics.innovHalfMap (1 / 2) = 1 / 2 :=
    (Dynamics.innovHalfMap_chaos_and_repelling.1 (1 / 2) (by norm_num)).mpr rfl
  have hρ_nn : ∀ i j : Fin 2, ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ innovHalfSwitchRate i j x := by
    intro i j x hx; revert i j; rw [Fin.forall_fin_two]; constructor <;> rw [Fin.forall_fin_two]
    · refine ⟨by simp, ?_⟩
      rw [innovHalfSwitchRate_zero_one]
      split_ifs with hle
      · exact le_rfl
      · exact div_nonneg (sub_nonneg.mpr (innovHalfMap_lt_self (not_le.mp hle)).le)
          (by linarith [not_le.mp hle])
    · refine ⟨?_, by simp⟩
      rw [innovHalfSwitchRate_one_zero]
      split_ifs with hlt
      · exact div_nonneg (sub_nonneg.mpr (self_lt_innovHalfMap hlt).le) (by linarith [hx.2])
      · exact le_rfl
  have hρ_lip : ∀ i j : Fin 2,
      ∃ K : NNReal, LipschitzOnWith K (innovHalfSwitchRate i j) (Icc (0 : ℝ) 1) := by
    intro i j; revert i j; rw [Fin.forall_fin_two]; constructor <;> rw [Fin.forall_fin_two]
    · refine ⟨⟨0, fun x _ y _ ↦ by simp⟩, exists_lipschitzOnWith_Icc_union (by norm_num)
        (by norm_num)
        (exists_lipschitzOnWith_zero_left
          (fun _ _ hlt ↦ by rw [innovHalfSwitchRate_zero_one]; split_ifs with h
                            · rfl
                            · exact absurd hlt.le h)
          (by simp [innovHalfSwitchRate_zero_one]))
        (exists_lipschitzOnWith_const_sub
          (exists_lipschitzOnWith_mul_of_bdd
            ⟨12, Dynamics.lipschitzWith_innovHalfMap.lipschitzOnWith⟩
            (let ⟨K, hK⟩ := exists_lipschitzOnWith_inv_Ici (by norm_num : (0 : ℝ) < 1 / 2)
             ⟨K, hK.mono fun _ hx ↦ hx.1⟩)
            ⟨1, zero_le_one, fun x hx ↦ by
              have hm := Dynamics.mapsTo_innovHalfMap ⟨by linarith [hx.1], hx.2⟩
              rw [abs_of_nonneg hm.1]; exact hm.2⟩
            ⟨2, by norm_num, fun x hx ↦ by
              rw [abs_of_nonneg (inv_nonneg.mpr (by linarith [hx.1])),
                show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
              exact inv_anti₀ (by norm_num) hx.1⟩)
          fun x hx ↦ by
            rw [innovHalfSwitchRate_zero_one]
            split_ifs with hle
            · have heq : x = 1 / 2 := le_antisymm hle hx.1
              subst heq; rw [hhalf]; norm_num
            · field_simp [(by linarith [hx.1] : x ≠ 0)])⟩
    · have hsub_lip : ∃ K : NNReal,
          LipschitzOnWith K (fun x : ℝ ↦ Dynamics.innovHalfMap x - x) (Icc 0 (1 / 2)) :=
        ⟨12 + 1, by simpa only [id_eq] using
          (Dynamics.lipschitzWith_innovHalfMap.sub LipschitzWith.id).lipschitzOnWith⟩
      have hinv_lip : ∃ K : NNReal,
          LipschitzOnWith K (fun x : ℝ ↦ (1 - x)⁻¹) (Icc 0 (1 / 2)) :=
        let ⟨K, hK⟩ := exists_lipschitzOnWith_inv_one_sub_Iic (by norm_num : (1 / 2 : ℝ) < 1)
        ⟨K, hK.mono fun _ hx ↦ hx.2⟩
      obtain ⟨K, hK⟩ := exists_lipschitzOnWith_mul_of_bdd hsub_lip hinv_lip
        ⟨1, zero_le_one, fun x hx ↦ by
          have hm := Dynamics.mapsTo_innovHalfMap ⟨hx.1, by linarith [hx.2]⟩
          rw [abs_le]; constructor <;> linarith [hm.1, hm.2, hx.1, hx.2]⟩
        ⟨2, by norm_num, fun x hx ↦ by
          rw [abs_of_nonneg (inv_nonneg.mpr (by linarith [hx.2])),
            show (2 : ℝ) = (1 - (1 / 2 : ℝ))⁻¹ by norm_num]
          exact inv_anti₀ (by norm_num) (by linarith [hx.2])⟩
      have hleft : ∃ K : NNReal, LipschitzOnWith K (innovHalfSwitchRate 1 0) (Icc 0 (1 / 2)) :=
        ⟨K, fun x hx y hy ↦ by
          have hval : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
              innovHalfSwitchRate 1 0 t = (Dynamics.innovHalfMap t - t) * (1 - t)⁻¹ := fun t ht ↦ by
            rw [innovHalfSwitchRate_one_zero]
            split_ifs with hlt
            · exact div_eq_mul_inv _ _
            · have heq : t = 1 / 2 := le_antisymm ht.2 (not_lt.mp hlt)
              subst heq; rw [hhalf, sub_self, zero_mul]
          rw [hval x hx, hval y hy]; exact hK hx hy⟩
      have hright : ∃ K : NNReal, LipschitzOnWith K (innovHalfSwitchRate 1 0) (Icc (1 / 2) 1) :=
        ⟨0, fun x hx y hy ↦ by
          have h0 : ∀ t ∈ Icc (1 / 2 : ℝ) 1, innovHalfSwitchRate 1 0 t = 0 := fun t ht ↦ by
            rw [innovHalfSwitchRate_one_zero]
            split_ifs with hlt
            · exact absurd hlt (not_lt.mpr ht.1)
            · rfl
          rw [h0 x hx, h0 y hy]; simp⟩
      exact ⟨exists_lipschitzOnWith_Icc_union (by norm_num) (by norm_num) hleft hright,
        ⟨0, fun x _ y _ ↦ by simp⟩⟩
  rw [isInnovativeProtocol_iff_fin_two hM]
  refine ⟨hρ_nn, hρ_lip, fun x hx ↦ ?_⟩
  rw [hp]
  refine ⟨by simp, by simp, fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · rw [innovHalfSwitchRate_zero_one, innovHalfSwitchRate_one_zero]
    split_ifs
    all_goals first
      | linarith
      | exact ⟨rfl, div_pos (sub_pos.mpr (self_lt_innovHalfMap hlt)) (by linarith [hx.2])⟩
  · subst heq; simp [innovHalfSwitchRate_zero_one, innovHalfSwitchRate_one_zero]
  · rw [innovHalfSwitchRate_zero_one, innovHalfSwitchRate_one_zero]
    split_ifs
    all_goals first
      | linarith
      | exact ⟨div_pos (sub_pos.mpr (innovHalfMap_lt_self hgt)) (by linarith), rfl⟩

/-- Chaotic innovative dynamics for $2 \times 2$ anti-coordination games with $p = 1/2$:
`GameTheory.innovHalfSwitchRate` forms an innovative protocol whose $\delta = 1$ update map
agrees with `Dynamics.innovHalfMap` on $[0, 1]$, has unique fixed point $1/2$ (which is
repelling), realizes all minimal periods $n \ge 1$, is Li–Yorke chaotic, and has topological
entropy at least $(\log 2) / 3$. -/
theorem prop_innovative_chaos_eq_half {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) (hp : antiCoordEqProb M = 1 / 2) :
    IsInnovativeProtocol M innovHalfSwitchRate ∧
    (∀ x ∈ Icc (0 : ℝ) 1, updateMap innovHalfSwitchRate 1 x = Dynamics.innovHalfMap x) ∧
    MapsTo (updateMap innovHalfSwitchRate 1) (Icc (0 : ℝ) 1) (Icc 0 1) ∧
    ContinuousOn (updateMap innovHalfSwitchRate 1) (Icc (0 : ℝ) 1) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1,
      Function.minimalPeriod (updateMap innovHalfSwitchRate 1) z = n) ∧
    _root_.Dynamics.IsLiYorkeChaoticOn (updateMap innovHalfSwitchRate 1) (Icc (0 : ℝ) 1) ∧
    ((Real.log 2 / 3 : ℝ) : EReal) ≤
      _root_.Dynamics.coverEntropy (updateMap innovHalfSwitchRate 1) (Icc (0 : ℝ) 1) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, updateMap innovHalfSwitchRate 1 x = x ↔ x = 1 / 2) ∧
    Dynamics.IsRepellingFixedPtOn (updateMap innovHalfSwitchRate 1) (Icc (0 : ℝ) 1) (1 / 2) := by
  have hhalf : Dynamics.innovHalfMap (1 / 2) = 1 / 2 :=
    (Dynamics.innovHalfMap_chaos_and_repelling.1 (1 / 2) (by norm_num)).mpr rfl
  have hρ_innov := isInnovativeProtocol_innovHalfSwitchRate hM hp
  have hF_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      updateMap innovHalfSwitchRate 1 x = Dynamics.innovHalfMap x := fun x _ ↦ by
    rw [updateMap_def, innovHalfSwitchRate_zero_one, innovHalfSwitchRate_one_zero]
    rcases lt_trichotomy x (1 / 2) with hlt | rfl | hgt
    · split_ifs
      all_goals first | linarith | (field_simp [(by linarith : 1 - x ≠ 0)]; ring)
    · simp only [le_refl, ↓reduceIte, lt_self_iff_false, sub_zero, mul_zero, add_zero]
      exact hhalf.symm
    · split_ifs
      all_goals first | linarith | (field_simp [(by linarith : x ≠ 0)]; ring)
  have hF_maps : MapsTo (updateMap innovHalfSwitchRate 1) (Icc (0 : ℝ) 1) (Icc 0 1) :=
    fun x hx ↦ (hF_eq x hx).symm ▸ Dynamics.mapsTo_innovHalfMap hx
  have hF_cont : ContinuousOn (updateMap innovHalfSwitchRate 1) (Icc (0 : ℝ) 1) :=
    Dynamics.continuous_innovHalfMap.continuousOn.congr hF_eq
  have hf_l : updateMap innovHalfSwitchRate 1 (11 / 20) = 3 / 10 := by
    rw [hF_eq (11 / 20) (by norm_num),
      Dynamics.innovHalfMap_of_mem_Ico_up le_rfl (by norm_num)]; norm_num
  have hf_r : updateMap innovHalfSwitchRate 1 (17 / 20) = 7 / 10 := by
    rw [hF_eq (17 / 20) (by norm_num),
      Dynamics.innovHalfMap_of_le_seventeen_twentieths le_rfl]; norm_num
  have hf2 : (17 / 20 : ℝ) < (updateMap innovHalfSwitchRate 1)^[2] (11 / 20) := by
    change (17 / 20 : ℝ) <
      updateMap innovHalfSwitchRate 1 (updateMap innovHalfSwitchRate 1 (11 / 20))
    rw [hf_l, hF_eq (3 / 10) (by norm_num),
      Dynamics.innovHalfMap_of_lt_two_fifths (by norm_num)]; norm_num
  obtain ⟨hF_per, hF_chaos, hF_ent⟩ := Dynamics.chaos_and_all_periods_of_chaos_cond
    hF_cont hF_maps (by norm_num) (by norm_num : (11 / 20 : ℝ) < 17 / 20) (by norm_num) hf2
    (Or.inr ⟨by rw [hf_r]; norm_num, by rw [hf_l]; norm_num⟩)
  have hF_fix : ∀ x ∈ Icc (0 : ℝ) 1, updateMap innovHalfSwitchRate 1 x = x ↔ x = 1 / 2 :=
    fun x hx ↦ by simpa only [hp] using fixedPt_innovUpdateMap_iff hM hρ_innov one_pos hx
  have hF_der : HasDerivAt (updateMap innovHalfSwitchRate 1) (-4) (1 / 2) :=
    Dynamics.innovHalfMap_chaos_and_repelling.2.1.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)) fun x hx ↦ hF_eq x (Ioo_subset_Icc_self hx))
  have hF_rep : Dynamics.IsRepellingFixedPtOn (updateMap innovHalfSwitchRate 1)
      (Icc (0 : ℝ) 1) (1 / 2) :=
    Dynamics.isRepellingFixedPtOn_Icc_of_abs_deriv_gt_one (by norm_num)
      ((hF_fix (1 / 2) (by norm_num)).mpr rfl) hF_der (by norm_num)
  exact ⟨hρ_innov, hF_eq, hF_maps, hF_cont, hF_per, hF_chaos, hF_ent, hF_fix, hF_rep⟩

end InnovativeEqHalf

section SimplexLiftAndTheoremOne

/-- Minimal period preservation between `GameTheory.updateMap` and `GameTheory.simplexUpdateMap`
via `GameTheory.toSimplex`. -/
theorem simplexUpdateMap_minimalPeriod_toSimplex (ρ : Fin 2 → Fin 2 → ℝ → ℝ) (δ : ℝ)
    (hmaps : MapsTo (updateMap ρ δ) (Icc (0 : ℝ) 1) (Icc 0 1))
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    Function.minimalPeriod (simplexUpdateMap ρ δ hmaps) (toSimplex z hz) =
      Function.minimalPeriod (updateMap ρ δ) z := by
  have hiter : ∀ m : ℕ,
      (simplexHomeomorphIcc ((simplexUpdateMap ρ δ hmaps)^[m] (toSimplex z hz)) : ℝ) =
        (updateMap ρ δ)^[m] z := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        simplexHomeomorphIcc_simplexUpdateMap, ih]
  refine Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun m ↦ ?_
  simp only [Function.IsPeriodicPt, Function.IsFixedPt]
  constructor
  · intro hm
    have := congrArg (fun σ ↦ (simplexHomeomorphIcc σ : ℝ)) hm
    simpa [hiter m] using this
  · intro hm
    apply simplexHomeomorphIcc.injective
    ext
    simpa [hiter m] using hm

/-- Fixed-point characterization on `Convexity.StdSimplex ℝ (Fin 2)` for an innovative protocol
at $\delta > 0$: $\sigma$ is fixed iff $\sigma = \mathbf{p}$ (`GameTheory.antiCoordEqSimplex`). -/
theorem simplexUpdateMap_fixedPt_iff_of_isInnovativeProtocol {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) {ρ : Fin 2 → Fin 2 → ℝ → ℝ} (hρ : IsInnovativeProtocol M ρ)
    {δ : ℝ} (hδ : 0 < δ) (hmaps : MapsTo (updateMap ρ δ) (Icc (0 : ℝ) 1) (Icc 0 1))
    (σ : Convexity.StdSimplex ℝ (Fin 2)) :
    simplexUpdateMap ρ δ hmaps σ = σ ↔ σ = antiCoordEqSimplex M hM := by
  have hx : σ.weights 0 ∈ Icc (0 : ℝ) 1 := ⟨σ.weights_nonneg 0, σ.weights_apply_le_one 0⟩
  rw [simplexUpdateMap_def, antiCoordEqSimplex_def]
  constructor
  · intro hfix
    have h0 := congrArg (fun τ : Convexity.StdSimplex ℝ (Fin 2) ↦ τ.weights 0) hfix
    rw [toSimplex_weights_zero] at h0
    have heq := (fixedPt_innovUpdateMap_iff hM hρ hδ hx).mp h0
    rw [← toSimplex_weights_zero_eq σ]
    exact (toSimplex_eq_iff hx (antiCoordEqProb_mem_Icc hM)).mpr heq
  · rintro rfl
    have hfix : updateMap ρ δ (antiCoordEqProb M) = antiCoordEqProb M :=
      (fixedPt_innovUpdateMap_iff hM hρ hδ (antiCoordEqProb_mem_Icc hM)).mpr rfl
    exact (toSimplex_eq_iff _ (antiCoordEqProb_mem_Icc hM)).mpr (by simpa using hfix)

/-- **Chaotic innovative revision protocols for every $2 \times 2$ anti-coordination game**:
for every anti-coordination matrix $M$, there exist an innovative protocol $\rho$ and step size
$\delta > 0$ whose interval and simplex update maps have $\mathbf{p}$ as unique repelling fixed
point, realize all minimal periods $n \ge 1$, are Li–Yorke chaotic, and have topological entropy
at least $(\log 2) / 3$. -/
theorem theorem_anticoord_chaos_innovative {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) :
    ∃ ρ : Fin 2 → Fin 2 → ℝ → ℝ, ∃ δ > 0,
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
          Function.minimalPeriod (simplexUpdateMap ρ δ hmaps) σ = n) := by
  have hp_mem := antiCoordEqProb_mem_Ioo hM
  rcases lt_trichotomy (antiCoordEqProb M) (1 / 2) with hp | hp | hp
  · obtain ⟨⟨β₂, hβ₂⟩, ⟨β₃, hβ₃⟩⟩ := innovSwitchRate_params_nonempty hp_mem.1 hp
    obtain ⟨hρ, _, hmaps, hcont, hper, hchaos, hent, hfix, hrep⟩ :=
      prop_innovative_chaos_lt_half hM hp hβ₂ hβ₃
    exact ⟨innovSwitchRate (antiCoordEqProb M) β₂ β₃, 1, one_pos, hmaps, hρ, hcont, hfix, hrep,
      hper, hchaos, hent,
      fun σ ↦ simplexUpdateMap_fixedPt_iff_of_isInnovativeProtocol hM hρ one_pos hmaps σ,
      fun n hn ↦ let ⟨z, hz, hmp⟩ := hper n hn
        ⟨toSimplex z hz, (simplexUpdateMap_minimalPeriod_toSimplex _ 1 hmaps hz).trans hmp⟩⟩
  · obtain ⟨hρ, _, hmaps, hcont, hper, hchaos, hent, hfix, hrep⟩ :=
      prop_innovative_chaos_eq_half hM hp
    exact ⟨innovHalfSwitchRate, 1, one_pos, hmaps, hρ, hcont,
      fun x hx ↦ by simpa only [hp] using hfix x hx, hp ▸ hrep, hper, hchaos, hent,
      fun σ ↦ simplexUpdateMap_fixedPt_iff_of_isInnovativeProtocol hM hρ one_pos hmaps σ,
      fun n hn ↦ let ⟨z, hz, hmp⟩ := hper n hn
        ⟨toSimplex z hz, (simplexUpdateMap_minimalPeriod_toSimplex _ 1 hmaps hz).trans hmp⟩⟩
  · obtain ⟨⟨β₂, hβ₂⟩, ⟨β₃, hβ₃⟩⟩ :=
      innovSwitchRate_params_nonempty (sub_pos.mpr hp_mem.2) (by linarith)
    have h12p : 1 - 2 * (1 - antiCoordEqProb M) = 2 * antiCoordEqProb M - 1 := by ring
    have h1p : 1 - (1 - antiCoordEqProb M) = antiCoordEqProb M := by ring
    rw [h12p, h1p] at hβ₂ hβ₃
    obtain ⟨hρ, hmaps, hcont, _, _, _, _, _, _, _, _, _, _, _, hper, hchaos, hent, hfix, hrep⟩ :=
      prop_innovative_chaos_gt_half hM hp hβ₂ hβ₃
    exact ⟨innovDualSwitchRate (antiCoordEqProb M) β₂ β₃, 1, one_pos, hmaps, hρ, hcont, hfix,
      hrep, hper, hchaos, hent,
      fun σ ↦ simplexUpdateMap_fixedPt_iff_of_isInnovativeProtocol hM hρ one_pos hmaps σ,
      fun n hn ↦ let ⟨z, hz, hmp⟩ := hper n hn
        ⟨toSimplex z hz, (simplexUpdateMap_minimalPeriod_toSimplex _ 1 hmaps hz).trans hmp⟩⟩

end SimplexLiftAndTheoremOne

end GameTheory

end Papers.arxiv_2412_06037
