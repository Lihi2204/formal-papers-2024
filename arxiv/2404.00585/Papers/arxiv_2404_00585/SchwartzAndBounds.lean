module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Kulikov, "Openness of the frame set
   on the hyperbolas", arXiv:2404.00585v1, https://arxiv.org/abs/2404.00585v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00585.HyperbolaOpenness
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# One-Sided Gabor Frame Bounds and Schwartz Test Functions (`Remark 1.2`)

Formalization of Remark 1.2 (`main.tex:218-220`) from Aleksei Kulikov,
*Openness of the frame set on the hyperbolas* (`arXiv:2404.00585v1`):
1. When `g(x) = A(x) |x|^γ + h(x) ∈ L²(ℝ)`, the openness on hyperbolas `{α > 0 | (α, c / α) ∈ ...}`
   holds separately if only the upper frame bound or only the lower frame bound is assumed.
2. Even when `γ ≥ -1/2` (so `g` may not belong to `L²(ℝ)`), the openness on hyperbolas holds for
   the Gabor pairing tested on Schwartz functions `f : 𝓢(ℝ, ℂ)`.

## Main declarations

- `Papers.arxiv_2404_00585.remark_upper_bound_open`: openness of the upper-bound set in `L²(ℝ)`.
- `Papers.arxiv_2404_00585.remark_lower_bound_open`: openness of the lower-bound set in `L²(ℝ)`.
- `Papers.arxiv_2404_00585.schwartzGaborInner`: Gabor inner product pairing `g` against `𝓢(ℝ, ℂ)`.
- `Papers.arxiv_2404_00585.remark_schwartz_test_bounds_open`: openness of the upper-bound set on
  Schwartz test functions `𝓢(ℝ, ℂ)` for arbitrary `γ : ℝ` (including `γ ≥ -1/2`).
- `Papers.arxiv_2404_00585.remark_schwartz_lower_bound_open`: openness of the lower-bound set on
  Schwartz test functions `𝓢(ℝ, ℂ)` for arbitrary `γ : ℝ` (including `γ ≥ -1/2`).

## Source correspondence

From `main.tex`:
- Remark 1.2 (`main.tex:218-220`): `remark_upper_bound_open`, `remark_lower_bound_open`,
  `schwartzGaborInner`, `remark_schwartz_test_bounds_open`, `remark_schwartz_lower_bound_open`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace Papers.arxiv_2404_00585

private lemma lp2_norm_sq' {ι : Type*} (x : lp (fun _ : ι ↦ ℂ) 2) :
    ‖x‖ ^ 2 = ∑' i : ι, ‖x i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
  simpa using h

private lemma norm_exp_two_pi_mul_I' (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

private lemma memLp_two_of_memWienerAlgebra' {G : ℝ → ℂ} (hG : MemWienerAlgebra G) :
    MemLp G 2 volume := by
  obtain ⟨G', hae, hG', _⟩ := hG.exists_ae_eq_memWienerShiftSpace
  exact hG'.memLp_two.ae_eq hae

private lemma memLp_comp_mul_of_pos' {g : ℝ → ℂ} (hg : MemLp g 2 volume) {s : ℝ} (hs : 0 < s) :
    MemLp (fun x ↦ g (s * x)) 2 volume := by
  let D := Lp.dilateLinearIsometryEquiv ℝ ℂ s hs.ne'
  let sc : ℂ := ((|s| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  have hae : (⇑(sc • D (hg.toLp g)) : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ g (s * x) := by
    filter_upwards [Lp.coeFn_smul sc (D (hg.toLp g)),
      Lp.coeFn_dilateLinearIsometryEquiv s hs.ne' (hg.toLp g),
      (Measure.quasiMeasurePreserving_smul volume hs.ne').ae_eq_comp hg.coeFn_toLp] with
      x h1 h2 h3
    simp only [sc, D, Pi.smul_apply, smul_eq_mul, Complex.real_smul, hfin,
      Function.comp_apply] at h1 h2 h3 ⊢
    rw [h1, h2, h3]
    have hcancel : (|s| ^ (-(1 / 2 : ℝ)) : ℝ) * (|s| ^ ((1 / 2 : ℝ)) : ℝ) = 1 := by
      rw [← Real.rpow_add (abs_pos.mpr hs.ne'), neg_add_cancel, Real.rpow_zero]
    calc ((|s| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((|s| ^ ((1 / 2 : ℝ)) : ℝ) : ℂ) * g (s * x))
        = ((((|s| ^ (-(1 / 2 : ℝ)) : ℝ) * (|s| ^ ((1 / 2 : ℝ)) : ℝ) : ℝ) : ℂ)) * g (s * x) := by
          push_cast; ring
      _ = g (s * x) := by rw [hcancel, Complex.ofReal_one, one_mul]
  exact (Lp.memLp (sc • D (hg.toLp g))).ae_eq hae

private lemma gaborSystemLp_sub' {g₁ g₂ : ℝ → ℂ} (hg₁ : MemLp g₁ 2 volume) (hg₂ : MemLp g₂ 2 volume)
    (α β : ℝ) (nm : ℤ × ℤ) :
    Gabor.gaborSystemLp (hg₁.toLp g₁) α β nm - Gabor.gaborSystemLp (hg₂.toLp g₂) α β nm =
      Gabor.gaborSystemLp ((hg₁.sub hg₂).toLp (fun x ↦ g₁ x - g₂ x)) α β nm := by
  have hsub : MemLp (fun x ↦ g₁ x - g₂ x) 2 volume := hg₁.sub hg₂
  have hlp : hg₁.toLp g₁ - hg₂.toLp g₂ = hsub.toLp (fun x ↦ g₁ x - g₂ x) := Lp.ext (by
    filter_upwards [Lp.coeFn_sub (hg₁.toLp g₁) (hg₂.toLp g₂),
      hg₁.coeFn_toLp, hg₂.coeFn_toLp, hsub.coeFn_toLp] with x h1 h2 h3 h4
    simp only [Pi.sub_apply] at h1 ⊢
    rw [h1, h2, h3, h4])
  rw [Gabor.gaborSystemLp_apply, Gabor.gaborSystemLp_apply, Gabor.gaborSystemLp_apply,
    ← map_sub, hlp]

/-! ### One-Sided Frame Bounds in `L²(ℝ)` (`Remark 1.2`, `main.tex:218-219`) -/

/-- Remark 1.2 (`main.tex:218-219`), upper-bound part: when `g(x) = A(x) |x|^γ + h(x) ∈ L²(ℝ)`,
the set of `α > 0` for which the upper Gabor frame bound holds at `(α, c / α)` is open. -/
theorem remark_upper_bound_open {A h : ℝ → ℂ} (hA : IsClassC A) (γ : ℝ)
    (hh : MemContinuousWienerAlgebra h) {c : ℝ} (hc : 0 < c) :
    IsOpen {α : ℝ | 0 < α ∧ ∃ B : ℝ, HasGaborBesselBound
      (fun x : ℝ ↦ A x * ((|x| ^ γ : ℝ) : ℂ) + h x) α (c / α) B} := by
  let g : ℝ → ℂ := fun x ↦ A x * ((|x| ^ γ : ℝ) : ℂ) + h x
  rw [isOpen_iff_mem_nhds]
  intro α₀ ⟨hα₀, B₀, hB₀_mem⟩
  obtain ⟨hg_lp, hB₀⟩ := hasGaborBesselBound_iff.mp hB₀_mem
  let β₀ : ℝ := c / α₀
  have hβ₀ : 0 < β₀ := div_pos hc hα₀
  obtain ⟨cW, hcW0, hcW⟩ := wiener_bessel_bound hα₀ hβ₀
  obtain ⟨_, hmem_diff, _⟩ := singular_plus_wienerZero_diff_tendsto_zero hA γ hh
  have hIoo : ∀ᶠ s : ℝ in 𝓝 1, 1 / 2 < s ∧ s < 2 := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hs_nhds : ∀ᶠ s : ℝ in 𝓝 1,
      ∃ B : ℝ, HasGaborBesselBound g (s * α₀) (c / (s * α₀)) B := by
    filter_upwards [hIoo] with s ⟨hs1, hs2⟩
    have hs0 : 0 < s := by linarith
    let g_s : ℝ → ℂ := fun x ↦ ((s ^ (-γ) : ℝ) : ℂ) * g (s * x)
    let gDiff : ℝ → ℂ := fun x ↦ g x - g_s x
    have hg_s_lp : MemLp g_s 2 volume := (memLp_comp_mul_of_pos' hg_lp hs0).const_mul _
    have hgDiff_W : MemWienerAlgebra gDiff :=
      (memContinuousWienerAlgebra_iff.mp (hmem_diff s hs1 hs2)).1
    have hgDiff_lp : MemLp gDiff 2 volume := memLp_two_of_memWienerAlgebra' hgDiff_W
    let C : ℝ := cW * wienerNorm gDiff ^ 2
    have hB_gs : InnerProductSpace.IsBesselFamily ℂ
        (Gabor.gaborSystemLp (hg_s_lp.toLp g_s) α₀ β₀) (2 * B₀ + 2 * C) := by
      refine InnerProductSpace.isBesselFamily_iff.mpr
        ⟨by linarith [hB₀.nonneg, mul_nonneg hcW0.le (sq_nonneg (wienerNorm gDiff))], fun f ↦ ?_⟩
      have hterm : ∀ nm : ℤ × ℤ,
          ‖⟪Gabor.gaborSystemLp (hg_s_lp.toLp g_s) α₀ β₀ nm, f⟫_ℂ‖ ^ 2 ≤
            2 * ‖⟪Gabor.gaborSystemLp (hg_lp.toLp g) α₀ β₀ nm, f⟫_ℂ‖ ^ 2 +
              2 * ‖⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm, f⟫_ℂ‖ ^ 2 := by
        intro nm
        have heq : Gabor.gaborSystemLp (hg_s_lp.toLp g_s) α₀ β₀ nm =
            Gabor.gaborSystemLp (hg_lp.toLp g) α₀ β₀ nm -
              Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm := by
          rw [gaborSystemLp_sub' hg_lp hgDiff_lp α₀ β₀ nm]; congr 1
          have hsub : MemLp (fun x ↦ g x - gDiff x) 2 volume := hg_lp.sub hgDiff_lp
          exact Lp.ext (by
            filter_upwards [hg_s_lp.coeFn_toLp, hsub.coeFn_toLp] with x h1 h2
            rw [h1, h2]; dsimp only [gDiff, g_s]; ring)
        rw [heq, inner_sub_left]
        nlinarith [norm_sub_le (⟪Gabor.gaborSystemLp (hg_lp.toLp g) α₀ β₀ nm, f⟫_ℂ)
            (⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm, f⟫_ℂ),
          sq_nonneg (‖⟪Gabor.gaborSystemLp (hg_lp.toLp g) α₀ β₀ nm, f⟫_ℂ‖ -
            ‖⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm, f⟫_ℂ‖),
          norm_nonneg (⟪Gabor.gaborSystemLp (hg_lp.toLp g) α₀ β₀ nm, f⟫_ℂ -
            ⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm, f⟫_ℂ)]
      obtain ⟨hsum_d, hbound_d⟩ := hcW gDiff hgDiff_W hgDiff_lp f
      have hrhs := ((hB₀.summable f).mul_left 2).add (hsum_d.mul_left 2)
      refine ⟨Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm hrhs, ?_⟩
      calc ∑' nm, ‖⟪Gabor.gaborSystemLp (hg_s_lp.toLp g_s) α₀ β₀ nm, f⟫_ℂ‖ ^ 2
          ≤ ∑' nm, (2 * ‖⟪Gabor.gaborSystemLp (hg_lp.toLp g) α₀ β₀ nm, f⟫_ℂ‖ ^ 2 +
              2 * ‖⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm, f⟫_ℂ‖ ^ 2) :=
            (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm hrhs).tsum_le_tsum hterm hrhs
        _ = 2 * ∑' nm, ‖⟪Gabor.gaborSystemLp (hg_lp.toLp g) α₀ β₀ nm, f⟫_ℂ‖ ^ 2 +
              2 * ∑' nm, ‖⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm, f⟫_ℂ‖ ^ 2 := by
            rw [Summable.tsum_add ((hB₀.summable f).mul_left 2) (hsum_d.mul_left 2),
              tsum_mul_left, tsum_mul_left]
        _ ≤ 2 * (B₀ * ‖f‖ ^ 2) + 2 * (C * ‖f‖ ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left (hB₀.tsum_le f) zero_le_two)
              (mul_le_mul_of_nonneg_left (hbound_d.trans_eq (by ring)) zero_le_two)
        _ = (2 * B₀ + 2 * C) * ‖f‖ ^ 2 := by ring
    let D := Lp.dilateLinearIsometryEquiv ℝ ℂ s hs0.ne'
    have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
    let sc : ℂ := ((s ^ (-γ) : ℝ) : ℂ) * ((|s| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    have hsc_ne : sc ≠ 0 := mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hs0 (-γ)).ne')
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hs0.ne') _).ne')
    have hdil : sc • D (hg_lp.toLp g) = hg_s_lp.toLp g_s := Lp.ext (by
      filter_upwards [Lp.coeFn_smul sc (D (hg_lp.toLp g)),
        Lp.coeFn_dilateLinearIsometryEquiv s hs0.ne' (hg_lp.toLp g),
        (Measure.quasiMeasurePreserving_smul volume hs0.ne').ae_eq_comp hg_lp.coeFn_toLp,
        hg_s_lp.coeFn_toLp] with x h1 h2 h3 h4
      simp only [sc, D, g_s, Pi.smul_apply, smul_eq_mul, Complex.real_smul, hfin,
        Function.comp_apply] at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      have hcancel : (|s| ^ (-(1 / 2 : ℝ)) : ℝ) * (|s| ^ ((1 / 2 : ℝ)) : ℝ) = 1 := by
        rw [← Real.rpow_add (abs_pos.mpr hs0.ne'), neg_add_cancel, Real.rpow_zero]
      calc (((s ^ (-γ) : ℝ) : ℂ) * ((|s| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
            (((|s| ^ ((1 / 2 : ℝ)) : ℝ) : ℂ) * g (s * x))
          = ((s ^ (-γ) : ℝ) : ℂ) *
              ((((|s| ^ (-(1 / 2 : ℝ)) : ℝ) * (|s| ^ ((1 / 2 : ℝ)) : ℝ) : ℝ) : ℂ) * g (s * x)) := by
            push_cast; ring
        _ = ((s ^ (-γ) : ℝ) : ℂ) * g (s * x) := by rw [hcancel, Complex.ofReal_one, one_mul])
    have hB_dil : InnerProductSpace.IsBesselFamily ℂ
        (Gabor.gaborSystemLp (D (hg_lp.toLp g)) α₀ β₀) ((2 * B₀ + 2 * C) / ‖sc‖ ^ 2) := by
      refine InnerProductSpace.isBesselFamily_iff.mpr
        ⟨div_nonneg (by linarith [hB₀.nonneg, mul_nonneg hcW0.le (sq_nonneg (wienerNorm gDiff))])
          (sq_nonneg _), fun f ↦ ?_⟩
      have h1 := (InnerProductSpace.isBesselFamily_iff.mp hB_gs).2 f
      have hterm : ∀ nm : ℤ × ℤ,
          ‖⟪Gabor.gaborSystemLp (hg_s_lp.toLp g_s) α₀ β₀ nm, f⟫_ℂ‖ ^ 2 =
            ‖sc‖ ^ 2 * ‖⟪Gabor.gaborSystemLp (D (hg_lp.toLp g)) α₀ β₀ nm, f⟫_ℂ‖ ^ 2 := by
        intro nm
        rw [← hdil, Gabor.gaborSystemLp_apply, map_smul, inner_smul_left,
          norm_mul, RCLike.norm_conj, mul_pow, ← Gabor.gaborSystemLp_apply]
      simp_rw [hterm] at h1
      have hsc_sq : 0 < ‖sc‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsc_ne)
      refine ⟨(h1.1.mul_left (‖sc‖ ^ 2)⁻¹).congr fun nm ↦ by field_simp [hsc_sq.ne'], ?_⟩
      have hts : ∑' nm, ‖⟪Gabor.gaborSystemLp (D (hg_lp.toLp g)) α₀ β₀ nm, f⟫_ℂ‖ ^ 2 =
          (‖sc‖ ^ 2)⁻¹ * ∑' nm, ‖sc‖ ^ 2 *
            ‖⟪Gabor.gaborSystemLp (D (hg_lp.toLp g)) α₀ β₀ nm, f⟫_ℂ‖ ^ 2 := by
        rw [tsum_mul_left]; field_simp [hsc_sq.ne']
      rw [hts, div_eq_inv_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left h1.2 (inv_nonneg.mpr (sq_nonneg _))
    have hβ_eq : c / (s * α₀) = β₀ / s := by
      dsimp only [β₀]; rw [div_div, mul_comm s α₀]
    refine ⟨(2 * B₀ + 2 * C) / ‖sc‖ ^ 2, hasGaborBesselBound_iff.mpr ⟨hg_lp,
      InnerProductSpace.isBesselFamily_iff.mpr ⟨hB_dil.nonneg, fun f ↦ ?_⟩⟩⟩
    have hmap : ∀ nm : ℤ × ℤ,
        Gabor.gaborSystemLp (D (hg_lp.toLp g)) α₀ β₀ nm =
          D (Gabor.gaborSystemLp (hg_lp.toLp g) (s * α₀) (β₀ / s) nm) := by
      intro ⟨k, m⟩
      simp only [Gabor.gaborSystemLp_apply, D,
        Gabor.dilateLinearIsometryEquiv_timeFreqShiftLp hs0.ne']
      rw [show (s * α₀) * (k : ℝ) / s = α₀ * (k : ℝ) by field_simp [hs0.ne'],
        show s * ((β₀ / s) * (m : ℝ)) = β₀ * (m : ℝ) by field_simp [hs0.ne']]
    have h1 := (InnerProductSpace.isBesselFamily_iff.mp hB_dil).2 (D f)
    have hinner : ∀ nm : ℤ × ℤ,
        ‖⟪Gabor.gaborSystemLp (D (hg_lp.toLp g)) α₀ β₀ nm, D f⟫_ℂ‖ ^ 2 =
          ‖⟪Gabor.gaborSystemLp (hg_lp.toLp g) (s * α₀) (c / (s * α₀)) nm, f⟫_ℂ‖ ^ 2 := by
      intro nm
      rw [hmap nm, D.inner_map_map, hβ_eq]
    simp_rw [hinner, D.norm_map] at h1
    exact h1
  let e : ℝ ≃ₜ ℝ := Homeomorph.mulRight₀ α₀ hα₀.ne'
  have hnhds : Filter.map e (𝓝 1) = 𝓝 α₀ := by
    rw [e.map_nhds_eq 1]; simp [e]
  rw [← hnhds, Filter.mem_map]
  filter_upwards [hIoo, hs_nhds] with s ⟨hs1, _⟩ ⟨B, hB⟩
  exact ⟨mul_pos (by linarith) hα₀, B, hB⟩

/-- Remark 1.2 (`main.tex:218-219`), lower-bound part: when `g(x) = A(x) |x|^γ + h(x) ∈ L²(ℝ)`,
the set of `α > 0` for which the lower Gabor frame bound holds at `(α, c / α)` is open. -/
theorem remark_lower_bound_open {A h : ℝ → ℂ} (hA : IsClassC A) (γ : ℝ)
    (hh : MemContinuousWienerAlgebra h) {c : ℝ} (hc : 0 < c) :
    IsOpen {α : ℝ | 0 < α ∧ ∃ A_lo : ℝ, HasGaborLowerBound
      (fun x : ℝ ↦ A x * ((|x| ^ γ : ℝ) : ℂ) + h x) α (c / α) A_lo} := by
  let g : ℝ → ℂ := fun x ↦ A x * ((|x| ^ γ : ℝ) : ℂ) + h x
  rw [isOpen_iff_mem_nhds]
  intro α₀ ⟨hα₀, A₀, hA₀_mem⟩
  obtain ⟨hA₀0, hg_lp, hA₀⟩ := hasGaborLowerBound_iff.mp hA₀_mem
  let β₀ : ℝ := c / α₀
  have hβ₀ : 0 < β₀ := div_pos hc hα₀
  obtain ⟨cW, hcW0, hcW⟩ := wiener_bessel_bound hα₀ hβ₀
  obtain ⟨_, hmem_diff, htend_diff⟩ := singular_plus_wienerZero_diff_tendsto_zero hA γ hh
  have hC_tend : Tendsto (fun s : ℝ ↦ cW * wienerNorm (fun x ↦ g x -
      ((s ^ (-γ) : ℝ) : ℂ) * g (s * x)) ^ 2) (𝓝 1) (𝓝 0) := by
    simpa [g] using (tendsto_const_nhds.mul (htend_diff.pow 2))
  have hIoo : ∀ᶠ s : ℝ in 𝓝 1, 1 / 2 < s ∧ s < 2 := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hs_nhds : ∀ᶠ s : ℝ in 𝓝 1,
      ∃ A_lo : ℝ, HasGaborLowerBound g (s * α₀) (c / (s * α₀)) A_lo := by
    filter_upwards [hIoo, hC_tend.eventually (gt_mem_nhds (by positivity : 0 < A₀ / 4))] with
      s ⟨hs1, hs2⟩ hC_lt
    have hs0 : 0 < s := by linarith
    let g_s : ℝ → ℂ := fun x ↦ ((s ^ (-γ) : ℝ) : ℂ) * g (s * x)
    let gDiff : ℝ → ℂ := fun x ↦ g x - g_s x
    have hg_s_lp : MemLp g_s 2 volume := (memLp_comp_mul_of_pos' hg_lp hs0).const_mul _
    have hgDiff_W : MemWienerAlgebra gDiff :=
      (memContinuousWienerAlgebra_iff.mp (hmem_diff s hs1 hs2)).1
    have hgDiff_lp : MemLp gDiff 2 volume := memLp_two_of_memWienerAlgebra' hgDiff_W
    let C : ℝ := cW * wienerNorm gDiff ^ 2
    have hC0 : 0 ≤ C := mul_nonneg hcW0.le (sq_nonneg _)
    have hCA : C < A₀ := by dsimp only [C, gDiff, g_s]; linarith
    have hlow_pos : 0 < Real.sqrt A₀ - Real.sqrt C :=
      sub_pos.mpr (Real.sqrt_lt_sqrt hC0 hCA)
    have hlo_gs : ∀ f : Lp ℂ 2 (volume : Measure ℝ),
        (Real.sqrt A₀ - Real.sqrt C) ^ 2 * ‖f‖ ^ 2 ≤
          ∑' nm : ℤ × ℤ, ‖⟪Gabor.gaborSystemLp (hg_s_lp.toLp g_s) α₀ β₀ nm, f⟫_ℂ‖ ^ 2 := by
      intro f
      by_cases hsum_g : Summable (fun nm : ℤ × ℤ ↦
          ‖⟪Gabor.gaborSystemLp (hg_lp.toLp g) α₀ β₀ nm, f⟫_ℂ‖ ^ 2)
      · obtain ⟨hsum_d, hbound_d⟩ := hcW gDiff hgDiff_W hgDiff_lp f
        have heq_sys : ∀ nm : ℤ × ℤ,
            Gabor.gaborSystemLp (hg_s_lp.toLp g_s) α₀ β₀ nm =
              Gabor.gaborSystemLp (hg_lp.toLp g) α₀ β₀ nm -
                Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm := by
          intro nm
          rw [gaborSystemLp_sub' hg_lp hgDiff_lp α₀ β₀ nm]; congr 1
          have hsub : MemLp (fun x ↦ g x - gDiff x) 2 volume := hg_lp.sub hgDiff_lp
          exact Lp.ext (by
            filter_upwards [hg_s_lp.coeFn_toLp, hsub.coeFn_toLp] with x h1 h2
            rw [h1, h2]; dsimp only [gDiff, g_s]; ring)
        have hsum_gs : Summable (fun nm : ℤ × ℤ ↦
            ‖⟪Gabor.gaborSystemLp (hg_s_lp.toLp g_s) α₀ β₀ nm, f⟫_ℂ‖ ^ 2) := by
          have hle : ∀ nm : ℤ × ℤ,
              ‖⟪Gabor.gaborSystemLp (hg_s_lp.toLp g_s) α₀ β₀ nm, f⟫_ℂ‖ ^ 2 ≤
                2 * ‖⟪Gabor.gaborSystemLp (hg_lp.toLp g) α₀ β₀ nm, f⟫_ℂ‖ ^ 2 +
                  2 * ‖⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm, f⟫_ℂ‖ ^ 2 := by
            intro nm
            rw [heq_sys nm, inner_sub_left]
            nlinarith [norm_sub_le (⟪Gabor.gaborSystemLp (hg_lp.toLp g) α₀ β₀ nm, f⟫_ℂ)
                (⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm, f⟫_ℂ),
              sq_nonneg (‖⟪Gabor.gaborSystemLp (hg_lp.toLp g) α₀ β₀ nm, f⟫_ℂ‖ -
                ‖⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm, f⟫_ℂ‖),
              norm_nonneg (⟪Gabor.gaborSystemLp (hg_lp.toLp g) α₀ β₀ nm, f⟫_ℂ -
                ⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm, f⟫_ℂ)]
          exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle
            ((hsum_g.mul_left 2).add (hsum_d.mul_left 2))
        let sg : lp (fun _ : ℤ × ℤ ↦ ℂ) 2 := ⟨fun nm ↦
          ⟪Gabor.gaborSystemLp (hg_lp.toLp g) α₀ β₀ nm, f⟫_ℂ, by
          change Memℓp _ 2; rw [memℓp_gen_iff (by norm_num)]; simpa using hsum_g⟩
        let sd : lp (fun _ : ℤ × ℤ ↦ ℂ) 2 := ⟨fun nm ↦
          ⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm, f⟫_ℂ, by
          change Memℓp _ 2; rw [memℓp_gen_iff (by norm_num)]; simpa using hsum_d⟩
        let sgs : lp (fun _ : ℤ × ℤ ↦ ℂ) 2 := ⟨fun nm ↦
          ⟪Gabor.gaborSystemLp (hg_s_lp.toLp g_s) α₀ β₀ nm, f⟫_ℂ, by
          change Memℓp _ 2; rw [memℓp_gen_iff (by norm_num)]; simpa using hsum_gs⟩
        have hs_eq : sgs = sg - sd := Subtype.ext (funext fun nm ↦ by
          change ⟪Gabor.gaborSystemLp (hg_s_lp.toLp g_s) α₀ β₀ nm, f⟫_ℂ =
            ⟪Gabor.gaborSystemLp (hg_lp.toLp g) α₀ β₀ nm, f⟫_ℂ -
              ⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm, f⟫_ℂ
          rw [heq_sys nm, inner_sub_left])
        have hsg_lo : Real.sqrt A₀ * ‖f‖ ≤ ‖sg‖ := by
          rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, Real.sq_sqrt hA₀0.le,
            lp2_norm_sq']
          simpa [sg] using hA₀ f
        have hsd_hi : ‖sd‖ ≤ Real.sqrt C * ‖f‖ := by
          rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt hC0,
            lp2_norm_sq']
          simpa [sd, C] using hbound_d.trans_eq (by ring)
        have htri : (Real.sqrt A₀ - Real.sqrt C) * ‖f‖ ≤ ‖sgs‖ := by
          rw [hs_eq]
          have h1 : ‖sg‖ - ‖sd‖ ≤ ‖sg - sd‖ := norm_sub_norm_le sg sd
          nlinarith [norm_nonneg f]
        calc (Real.sqrt A₀ - Real.sqrt C) ^ 2 * ‖f‖ ^ 2
            = ((Real.sqrt A₀ - Real.sqrt C) * ‖f‖) ^ 2 := by ring
          _ ≤ ‖sgs‖ ^ 2 := pow_le_pow_left₀ (mul_nonneg hlow_pos.le (norm_nonneg f)) htri 2
          _ = ∑' nm, ‖⟪Gabor.gaborSystemLp (hg_s_lp.toLp g_s) α₀ β₀ nm, f⟫_ℂ‖ ^ 2 := by
              rw [lp2_norm_sq']
      · have hzero : A₀ * ‖f‖ ^ 2 ≤ 0 := by
          have h1 := hA₀ f
          rw [tsum_eq_zero_of_not_summable hsum_g] at h1
          exact h1
        have hfn : ‖f‖ ^ 2 = 0 := le_antisymm
          (nonpos_of_mul_nonpos_right hzero hA₀0) (sq_nonneg _)
        rw [hfn, mul_zero]
        exact tsum_nonneg fun _ ↦ sq_nonneg _
    let D := Lp.dilateLinearIsometryEquiv ℝ ℂ s hs0.ne'
    have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
    let sc : ℂ := ((s ^ (-γ) : ℝ) : ℂ) * ((|s| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    have hsc_ne : sc ≠ 0 := mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hs0 (-γ)).ne')
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hs0.ne') _).ne')
    have hdil : sc • D (hg_lp.toLp g) = hg_s_lp.toLp g_s := Lp.ext (by
      filter_upwards [Lp.coeFn_smul sc (D (hg_lp.toLp g)),
        Lp.coeFn_dilateLinearIsometryEquiv s hs0.ne' (hg_lp.toLp g),
        (Measure.quasiMeasurePreserving_smul volume hs0.ne').ae_eq_comp hg_lp.coeFn_toLp,
        hg_s_lp.coeFn_toLp] with x h1 h2 h3 h4
      simp only [sc, D, g_s, Pi.smul_apply, smul_eq_mul, Complex.real_smul, hfin,
        Function.comp_apply] at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      have hcancel : (|s| ^ (-(1 / 2 : ℝ)) : ℝ) * (|s| ^ ((1 / 2 : ℝ)) : ℝ) = 1 := by
        rw [← Real.rpow_add (abs_pos.mpr hs0.ne'), neg_add_cancel, Real.rpow_zero]
      calc (((s ^ (-γ) : ℝ) : ℂ) * ((|s| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
            (((|s| ^ ((1 / 2 : ℝ)) : ℝ) : ℂ) * g (s * x))
          = ((s ^ (-γ) : ℝ) : ℂ) *
              ((((|s| ^ (-(1 / 2 : ℝ)) : ℝ) * (|s| ^ ((1 / 2 : ℝ)) : ℝ) : ℝ) : ℂ) * g (s * x)) := by
            push_cast; ring
        _ = ((s ^ (-γ) : ℝ) : ℂ) * g (s * x) := by rw [hcancel, Complex.ofReal_one, one_mul])
    have hsc_sq : 0 < ‖sc‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsc_ne)
    refine ⟨(Real.sqrt A₀ - Real.sqrt C) ^ 2 / ‖sc‖ ^ 2, hasGaborLowerBound_iff.mpr
      ⟨div_pos (sq_pos_of_pos hlow_pos) hsc_sq, hg_lp, fun f ↦ ?_⟩⟩
    have h1 := hlo_gs (D f)
    have hterm : ∀ nm : ℤ × ℤ,
        ‖⟪Gabor.gaborSystemLp (hg_s_lp.toLp g_s) α₀ β₀ nm, D f⟫_ℂ‖ ^ 2 =
          ‖sc‖ ^ 2 *
            ‖⟪Gabor.gaborSystemLp (hg_lp.toLp g) (s * α₀) (c / (s * α₀)) nm, f⟫_ℂ‖ ^ 2 := by
      intro ⟨k, m⟩
      rw [← hdil, Gabor.gaborSystemLp_apply, map_smul, inner_smul_left,
        norm_mul, RCLike.norm_conj, mul_pow]
      congr 1
      have hmap : Gabor.gaborSystemLp (D (hg_lp.toLp g)) α₀ β₀ (k, m) =
          D (Gabor.gaborSystemLp (hg_lp.toLp g) (s * α₀) (c / (s * α₀)) (k, m)) := by
        simp only [Gabor.gaborSystemLp_apply, D,
          Gabor.dilateLinearIsometryEquiv_timeFreqShiftLp hs0.ne', β₀]
        rw [show (s * α₀) * (k : ℝ) / s = α₀ * (k : ℝ) by field_simp [hs0.ne'],
          show s * (c / (s * α₀) * (m : ℝ)) = c / α₀ * (m : ℝ) by field_simp [hs0.ne', hα₀.ne']]
      rw [← Gabor.gaborSystemLp_apply, hmap, D.inner_map_map]
    simp_rw [hterm, D.norm_map, tsum_mul_left] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hsc_sq]; linarith
  let e : ℝ ≃ₜ ℝ := Homeomorph.mulRight₀ α₀ hα₀.ne'
  have hnhds : Filter.map e (𝓝 1) = 𝓝 α₀ := by
    rw [e.map_nhds_eq 1]; simp [e]
  rw [← hnhds, Filter.mem_map]
  filter_upwards [hIoo, hs_nhds] with s ⟨hs1, _⟩ ⟨A_lo, hA_lo⟩
  exact ⟨mul_pos (by linarith) hα₀, A_lo, hA_lo⟩

/-! ### Schwartz Test Functions When `g ∉ L²(ℝ)` (`Remark 1.2`, `main.tex:219-220`) -/

/-- Gabor inner product `∫ x, star (g(x - α n) * exp(2π i β m x)) * f(x) dx` pairing a window
`g` (which need not belong to `L²(ℝ)`, e.g. `A(x) |x|^γ + h(x)` for `γ ≥ -1/2`) against a
Schwartz test function `f : 𝓢(ℝ, ℂ)` (`Remark 1.2`, `main.tex:219-220`). -/
def schwartzGaborInner (g : ℝ → ℂ) (α β : ℝ) (nm : ℤ × ℤ) (f : 𝓢(ℝ, ℂ)) : ℂ :=
  ∫ x : ℝ, star (g (x - α * (nm.1 : ℝ)) *
    Complex.exp (2 * Real.pi * Complex.I * (β * (nm.2 : ℝ)) * (x : ℂ))) * f x

private lemma integrable_classC_rpow_mul_schwartz {A h : ℝ → ℂ} (hA : IsClassC A) (γ : ℝ)
    (hh : MemContinuousWienerAlgebra h) (a b : ℝ) (f : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦
      star ((A (x - a) * ((|x - a| ^ γ : ℝ) : ℂ) + h (x - a)) *
        Complex.exp (2 * Real.pi * Complex.I * b * (x : ℂ))) * f x) volume := by
  obtain ⟨hcontA, δ, Δ, hδ, hδΔ, A₁, A₂, hA0, hA1, hA2⟩ := (isClassC_def A).mp hA
  obtain ⟨BA, hBA⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontA.continuousOn
  let CA : ℝ := max (max BA 0) (max ‖A₁‖ ‖A₂‖)
  have hCA_nonneg : 0 ≤ CA := le_trans (le_max_right BA 0) (le_max_left _ _)
  have hCA_bound : ∀ y : ℝ, ‖A y‖ ≤ CA := fun y ↦ by
    by_cases hy1 : y < -Δ
    · rw [hA1 y hy1]; exact (le_max_left _ _).trans (le_max_right _ _)
    · by_cases hy2 : Δ < y
      · rw [hA2 y hy2]; exact (le_max_right _ _).trans (le_max_right _ _)
      · push Not at hy1 hy2
        exact (hBA y ⟨hy1, hy2⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hh_bound : ∀ y : ℝ, ‖h y‖ ≤ wienerNorm h := fun y ↦
    (hh.norm_le_wienerBlock_toReal ⟨Int.floor_le y, (Int.lt_floor_add_one y).le⟩).trans
      (((memContinuousWienerAlgebra_iff.mp hh).1.summable_wienerBlock_toReal.le_tsum
        ⌊y⌋ fun _ _ ↦ ENNReal.toReal_nonneg).trans
        (memContinuousWienerAlgebra_iff.mp hh).1.wienerNorm_eq_tsum.symm.le)
  let Cγ : ℝ := max (δ ^ γ) 1
  have hCγ_nonneg : 0 ≤ Cγ := le_trans zero_le_one (le_max_right _ _)
  have hrpow_le : ∀ y : ℝ, δ ≤ |y| → |y| ^ γ ≤ Cγ * (1 + |y| ^ 2) ^ (|γ| / 2) := fun y hy ↦ by
    have hbase : 1 ≤ 1 + |y| ^ 2 := by nlinarith [sq_nonneg |y|]
    have hpow1 : 1 ≤ (1 + |y| ^ 2) ^ (|γ| / 2) := Real.one_le_rpow hbase (by positivity)
    rcases le_total 0 γ with hγ | hγ
    · have h1 : |y| ≤ (1 + |y| ^ 2) ^ (1 / 2 : ℝ) := by
        have hsq : |y| ^ 2 ≤ 1 + |y| ^ 2 := by linarith
        have hy_eq : |y| = (|y| ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg y)]
          norm_num
        conv_lhs => rw [hy_eq]
        exact Real.rpow_le_rpow (sq_nonneg _) hsq (by norm_num)
      have h2 : |y| ^ γ ≤ (1 + |y| ^ 2) ^ (|γ| / 2) := by
        calc |y| ^ γ ≤ ((1 + |y| ^ 2) ^ (1 / 2 : ℝ)) ^ γ :=
              Real.rpow_le_rpow (abs_nonneg y) h1 hγ
          _ = (1 + |y| ^ 2) ^ (|γ| / 2) := by
              rw [← Real.rpow_mul (by positivity), abs_of_nonneg hγ]; ring_nf
      calc |y| ^ γ ≤ 1 * (1 + |y| ^ 2) ^ (|γ| / 2) := by linarith
        _ ≤ Cγ * (1 + |y| ^ 2) ^ (|γ| / 2) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · have h2 : |y| ^ γ ≤ δ ^ γ := Real.rpow_le_rpow_of_nonpos hδ hy hγ
      calc |y| ^ γ ≤ Cγ * 1 := by
            rw [mul_one]; exact h2.trans (le_max_left _ _)
        _ ≤ Cγ * (1 + |y| ^ 2) ^ (|γ| / 2) :=
            mul_le_mul_of_nonneg_left hpow1 hCγ_nonneg
  let Ka : ℝ := (2 + 2 * a ^ 2) ^ (|γ| / 2)
  let Ctot : ℝ := CA * Cγ * Ka + wienerNorm h
  have hdom_int : Integrable (fun x : ℝ ↦ Ctot * ((1 + ‖x‖ ^ 2) ^ (|γ| / 2) * ‖f x‖)) volume :=
    (f.integrable_one_add_norm_sq_rpow_mul_norm (|γ| / 2)).const_mul Ctot
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦
      star ((A (x - a) * ((|x - a| ^ γ : ℝ) : ℂ) + h (x - a)) *
        Complex.exp (2 * Real.pi * Complex.I * b * (x : ℂ))) * f x) volume := by
    have hm1 : Measurable (fun x : ℝ ↦ A (x - a)) :=
      hcontA.measurable.comp (measurable_id.sub measurable_const)
    have hm2 : Measurable (fun x : ℝ ↦ ((|x - a| ^ γ : ℝ) : ℂ)) :=
      Complex.measurable_ofReal.comp
        ((measurable_id.sub measurable_const).norm.pow_const γ)
    have hm3 : Measurable (fun x : ℝ ↦ h (x - a)) :=
      (memContinuousWienerAlgebra_iff.mp hh).2.measurable.comp (measurable_id.sub measurable_const)
    have hm4 : Measurable (fun x : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * b * (x : ℂ))) := by fun_prop
    exact ((continuous_star.measurable.comp (((hm1.mul hm2).add hm3).mul hm4)).mul
      f.continuous.measurable).aestronglyMeasurable
  refine hdom_int.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * b * (x : ℂ))‖ = 1 := by
    simpa [Complex.ofReal_mul, mul_assoc] using norm_exp_two_pi_mul_I' (b * x)
  rw [norm_mul, norm_star, norm_mul, hexp, mul_one]
  have hbase_x : 1 ≤ (1 + ‖x‖ ^ 2) ^ (|γ| / 2) :=
    Real.one_le_rpow (by nlinarith [sq_nonneg ‖x‖]) (by positivity)
  have hshift_sq : 1 + |x - a| ^ 2 ≤ (2 + 2 * a ^ 2) * (1 + ‖x‖ ^ 2) := by
    rw [Real.norm_eq_abs]
    have htri : |x - a| ≤ |x| + |a| := abs_sub x a
    nlinarith [sq_nonneg (|x| - |a|), sq_nonneg (|x| + |a| - |x - a|), sq_abs x, sq_abs a,
      abs_nonneg x, abs_nonneg a, abs_nonneg (x - a)]
  have hshift_pow : (1 + |x - a| ^ 2) ^ (|γ| / 2) ≤ Ka * (1 + ‖x‖ ^ 2) ^ (|γ| / 2) := by
    calc (1 + |x - a| ^ 2) ^ (|γ| / 2)
        ≤ ((2 + 2 * a ^ 2) * (1 + ‖x‖ ^ 2)) ^ (|γ| / 2) :=
          Real.rpow_le_rpow (by positivity) hshift_sq (by positivity)
      _ = Ka * (1 + ‖x‖ ^ 2) ^ (|γ| / 2) :=
          Real.mul_rpow (by positivity) (by positivity)
  have hA_term : ‖A (x - a) * ((|x - a| ^ γ : ℝ) : ℂ)‖ ≤
      CA * Cγ * Ka * (1 + ‖x‖ ^ 2) ^ (|γ| / 2) := by
    by_cases hsmall : |x - a| < δ
    · rw [hA0 (x - a) hsmall, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hCA_nonneg hCγ_nonneg) (by positivity))
        (by positivity)
    · push Not at hsmall
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) γ)]
      calc ‖A (x - a)‖ * |x - a| ^ γ
          ≤ CA * (Cγ * (1 + |x - a| ^ 2) ^ (|γ| / 2)) :=
            mul_le_mul (hCA_bound _) (hrpow_le _ hsmall) (Real.rpow_nonneg (abs_nonneg _) γ)
              hCA_nonneg
        _ ≤ CA * (Cγ * (Ka * (1 + ‖x‖ ^ 2) ^ (|γ| / 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hshift_pow hCγ_nonneg) hCA_nonneg
        _ = CA * Cγ * Ka * (1 + ‖x‖ ^ 2) ^ (|γ| / 2) := by ring
  have hg_le : ‖A (x - a) * ((|x - a| ^ γ : ℝ) : ℂ) + h (x - a)‖ ≤
      Ctot * (1 + ‖x‖ ^ 2) ^ (|γ| / 2) := by
    calc ‖A (x - a) * ((|x - a| ^ γ : ℝ) : ℂ) + h (x - a)‖
        ≤ ‖A (x - a) * ((|x - a| ^ γ : ℝ) : ℂ)‖ + ‖h (x - a)‖ := norm_add_le _ _
      _ ≤ CA * Cγ * Ka * (1 + ‖x‖ ^ 2) ^ (|γ| / 2) + wienerNorm h * 1 := by
          rw [mul_one]; exact add_le_add hA_term (hh_bound _)
      _ ≤ CA * Cγ * Ka * (1 + ‖x‖ ^ 2) ^ (|γ| / 2) +
            wienerNorm h * (1 + ‖x‖ ^ 2) ^ (|γ| / 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hbase_x (wienerNorm_nonneg h))
      _ = Ctot * (1 + ‖x‖ ^ 2) ^ (|γ| / 2) := by dsimp only [Ctot]; ring
  calc ‖A (x - a) * ((|x - a| ^ γ : ℝ) : ℂ) + h (x - a)‖ * ‖f x‖
      ≤ (Ctot * (1 + ‖x‖ ^ 2) ^ (|γ| / 2)) * ‖f x‖ :=
        mul_le_mul_of_nonneg_right hg_le (norm_nonneg _)
    _ = Ctot * ((1 + ‖x‖ ^ 2) ^ (|γ| / 2) * ‖f x‖) := by ring

private def dilateEquiv {s : ℝ} (hs0 : 0 < s) : ℝ ≃L[ℝ] ℝ where
  toFun x := s * x
  invFun x := x / s
  map_add' x y := mul_add s x y
  map_smul' r x := by simp [smul_eq_mul]; ring
  left_inv x := mul_div_cancel_left₀ x hs0.ne'
  right_inv x := mul_div_cancel₀ x hs0.ne'
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma schwartzGaborInner_scale_identity {A h : ℝ → ℂ} (hA : IsClassC A) (γ : ℝ)
    (hh : MemContinuousWienerAlgebra h) {α₀ β₀ s : ℝ} (hs0 : 0 < s)
    (hgDiff_lp : MemLp (fun x ↦ (A x * ((|x| ^ γ : ℝ) : ℂ) + h x) -
      ((s ^ (-γ) : ℝ) : ℂ) * (A (s * x) * ((|s * x| ^ γ : ℝ) : ℂ) + h (s * x))) 2 volume)
    (f : 𝓢(ℝ, ℂ)) :
    let g : ℝ → ℂ := fun x ↦ A x * ((|x| ^ γ : ℝ) : ℂ) + h x
    let g_s : ℝ → ℂ := fun x ↦ ((s ^ (-γ) : ℝ) : ℂ) * g (s * x)
    let gDiff : ℝ → ℂ := fun x ↦ g x - g_s x
    let fs : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (dilateEquiv hs0) f
    ‖fs.toLp 2 volume‖ ^ 2 = s⁻¹ * ‖f.toLp 2 volume‖ ^ 2 ∧
    ∀ nm : ℤ × ℤ,
      schwartzGaborInner g (s * α₀) (β₀ / s) nm f =
        ((s ^ (γ + 1) : ℝ) : ℂ) *
          (schwartzGaborInner g α₀ β₀ nm fs -
            ⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm, fs.toLp 2 volume⟫_ℂ) := by
  intro g g_s gDiff fs
  have hfs_apply : ∀ x : ℝ, fs x = f (s * x) := fun _ ↦ rfl
  have hfs_norm : ‖fs.toLp 2 volume‖ ^ 2 = s⁻¹ * ‖f.toLp 2 volume‖ ^ 2 := by
    have h1 : fs.toLp 2 volume =
        ((|s| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
          Lp.dilateLinearIsometryEquiv ℝ ℂ s hs0.ne' (f.toLp 2 volume) := Lp.ext (by
      have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
      filter_upwards [SchwartzMap.coeFn_toLp fs 2 volume,
        Lp.coeFn_smul ((|s| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
          (Lp.dilateLinearIsometryEquiv ℝ ℂ s hs0.ne' (f.toLp 2 volume)),
        Lp.coeFn_dilateLinearIsometryEquiv s hs0.ne' (f.toLp 2 volume),
        (Measure.quasiMeasurePreserving_smul volume hs0.ne').ae_eq_comp
          (SchwartzMap.coeFn_toLp f 2 volume)] with
        x ha hb hc_ae hd
      simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul, hfin,
        Function.comp_apply] at ha hb hc_ae hd ⊢
      rw [ha, hb, hc_ae, hd, hfs_apply]
      have hcancel : (|s| ^ (-(1 / 2 : ℝ)) : ℝ) * (|s| ^ ((1 / 2 : ℝ)) : ℝ) = 1 := by
        rw [← Real.rpow_add (abs_pos.mpr hs0.ne'), neg_add_cancel, Real.rpow_zero]
      calc f (s * x)
        _ = (((|s| ^ (-(1 / 2 : ℝ)) : ℝ) * (|s| ^ ((1 / 2 : ℝ)) : ℝ) : ℝ) : ℂ) * f (s * x) := by
            rw [hcancel, Complex.ofReal_one, one_mul]
        _ = ((|s| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              (((|s| ^ ((1 / 2 : ℝ)) : ℝ) : ℂ) * f (s * x)) := by push_cast; ring)
    rw [h1, norm_smul,
      (Lp.dilateLinearIsometryEquiv ℝ ℂ s hs0.ne').norm_map, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _),
      ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg s), abs_of_pos hs0]
    norm_num
    exact Or.inl (Real.rpow_neg_one s)
  refine ⟨hfs_norm, fun ⟨n, m⟩ ↦ ?_⟩
  have hcov : schwartzGaborInner g (s * α₀) (β₀ / s) (n, m) f =
      ((s ^ (γ + 1) : ℝ) : ℂ) * schwartzGaborInner g_s α₀ β₀ (n, m) fs := by
    dsimp only [schwartzGaborInner, g_s]
    simp only [Complex.ofReal_div]
    have hcomp := Measure.integral_comp_mul_left
      (fun y : ℝ ↦ star (g (y - s * α₀ * (n : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((β₀ : ℂ) / (s : ℂ) * ((m : ℝ) : ℂ)) * (y : ℂ))) *
          f y) s
    simp only [abs_inv, abs_of_pos hs0, Complex.real_smul, Complex.ofReal_inv] at hcomp
    have h1 : ∫ y : ℝ, star (g (y - s * α₀ * (n : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((β₀ : ℂ) / (s : ℂ) * ((m : ℝ) : ℂ)) * (y : ℂ))) *
          f y =
        (s : ℂ) * ∫ x : ℝ, star (g (s * x - s * α₀ * (n : ℝ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((β₀ : ℂ) / (s : ℂ) * ((m : ℝ) : ℂ)) *
            ((s * x : ℝ) : ℂ))) * f (s * x) := by
      rw [hcomp, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hs0.ne')]
    have hmul_lhs := integral_const_mul (μ := volume) (r := (s : ℂ))
      (fun x : ℝ ↦ star (g (s * x - s * α₀ * (n : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((β₀ : ℂ) / (s : ℂ) * ((m : ℝ) : ℂ)) *
          ((s * x : ℝ) : ℂ))) * f (s * x))
    have hmul_rhs := integral_const_mul (μ := volume) (r := ((s ^ (γ + 1) : ℝ) : ℂ))
      (fun x : ℝ ↦ star (((s ^ (-γ) : ℝ) : ℂ) * g (s * (x - α₀ * (n : ℝ))) *
        Complex.exp (2 * Real.pi * Complex.I * ((β₀ : ℂ) * ((m : ℝ) : ℂ)) * (x : ℂ))) * fs x)
    rw [h1, ← hmul_lhs, ← hmul_rhs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hfs_apply, star_mul, star_mul]
    have harg : s * x - s * α₀ * (n : ℝ) = s * (x - α₀ * (n : ℝ)) := by ring
    have hexp : 2 * Real.pi * Complex.I * ((β₀ : ℂ) / (s : ℂ) * ((m : ℝ) : ℂ)) *
        ((s * x : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * ((β₀ : ℂ) * ((m : ℝ) : ℂ)) * (x : ℂ) := by
      push_cast; field_simp [hs0.ne']
    have hcancel : ((s ^ (γ + 1) : ℝ) : ℂ) * star ((s ^ (-γ) : ℝ) : ℂ) = (s : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        ← Real.rpow_add hs0, show γ + 1 + -γ = 1 by ring, Real.rpow_one]
    rw [harg, hexp, star_mul, ← hcancel]
    ring
  have hdiff_inner :
      schwartzGaborInner g α₀ β₀ (n, m) fs - schwartzGaborInner g_s α₀ β₀ (n, m) fs =
        ⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ (n, m), fs.toLp 2 volume⟫_ℂ := by
    have hint1 := integrable_classC_rpow_mul_schwartz hA γ hh (α₀ * (n : ℝ)) (β₀ * (m : ℝ)) fs
    have hint2 : Integrable (fun x : ℝ ↦
        star (g_s (x - α₀ * (n : ℝ)) *
          Complex.exp (2 * Real.pi * Complex.I * (β₀ * (m : ℝ)) * (x : ℂ))) * fs x) volume := by
      have hbase := integrable_classC_rpow_mul_schwartz hA γ hh
        (s * (α₀ * (n : ℝ))) (β₀ / s * (m : ℝ)) f
      have hcomp := hbase.comp_mul_left' hs0.ne'
      have hmul := hcomp.const_mul (star ((s ^ (-γ) : ℝ) : ℂ))
      refine hmul.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [g_s, g, Function.comp_apply]
      rw [hfs_apply,
        show s * x - s * (α₀ * (n : ℝ)) = s * (x - α₀ * (n : ℝ)) by ring,
        star_mul, star_mul]
      have hexp2 : Complex.exp (2 * Real.pi * Complex.I * ((β₀ / s * (m : ℝ) : ℝ) : ℂ) *
          ((s * x : ℝ) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((β₀ : ℂ) * (m : ℂ)) * (x : ℂ)) := by
        congr 1; push_cast; field_simp [hs0.ne']
      rw [hexp2]
      simp only [star_add, star_mul]; push_cast; ring
    dsimp only [schwartzGaborInner]
    simp only [Complex.ofReal_mul] at hint1
    rw [← integral_sub hint1 hint2, Gabor.gaborSystemLp_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Gabor.coeFn_timeFreqShiftLp_toLp (α₀ * (n : ℝ)) (β₀ * (m : ℝ)) hgDiff_lp,
      SchwartzMap.coeFn_toLp fs 2 volume] with x h1 h3
    rw [h1, h3]
    simp only [Gabor.timeFreqShiftFun_apply, g_s, g, RCLike.inner_apply,
      Complex.star_def, Complex.ofReal_mul, map_add, map_sub, map_mul]
    ring
  rw [hcov]; congr 1; rw [← hdiff_inner]; ring

/-- Remark 1.2 (`main.tex:219-220`), Schwartz-space upper-bound part: even when `γ ≥ -1/2` so that
`g(x) = A(x) |x|^γ + h(x)` may not belong to `L²(ℝ)`, the set of `α > 0` for which the upper
Gabor frame inequality holds on Schwartz test functions `f : 𝓢(ℝ, ℂ)` at `(α, c / α)` is open. -/
theorem remark_schwartz_test_bounds_open {A h : ℝ → ℂ} (hA : IsClassC A) (γ : ℝ)
    (hh : MemContinuousWienerAlgebra h) {c : ℝ} (hc : 0 < c) :
    IsOpen {α : ℝ | 0 < α ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ f : 𝓢(ℝ, ℂ),
      Summable (fun nm : ℤ × ℤ ↦ ‖schwartzGaborInner
        (fun x : ℝ ↦ A x * ((|x| ^ γ : ℝ) : ℂ) + h x) α (c / α) nm f‖ ^ 2) ∧
      (∑' nm : ℤ × ℤ, ‖schwartzGaborInner
        (fun x : ℝ ↦ A x * ((|x| ^ γ : ℝ) : ℂ) + h x) α (c / α) nm f‖ ^ 2) ≤
        B * ‖f.toLp 2 volume‖ ^ 2} := by
  let g : ℝ → ℂ := fun x ↦ A x * ((|x| ^ γ : ℝ) : ℂ) + h x
  rw [isOpen_iff_mem_nhds]
  intro α₀ ⟨hα₀, B₀, hB₀0, hB₀⟩
  let β₀ : ℝ := c / α₀
  have hβ₀ : 0 < β₀ := div_pos hc hα₀
  obtain ⟨cW, hcW0, hcW⟩ := wiener_bessel_bound hα₀ hβ₀
  obtain ⟨_, hmem_diff, _⟩ := singular_plus_wienerZero_diff_tendsto_zero hA γ hh
  have hIoo : ∀ᶠ s : ℝ in 𝓝 1, 1 / 2 < s ∧ s < 2 := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hs_nhds : ∀ᶠ s : ℝ in 𝓝 1,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ f : 𝓢(ℝ, ℂ),
        Summable (fun nm : ℤ × ℤ ↦ ‖schwartzGaborInner g (s * α₀) (c / (s * α₀)) nm f‖ ^ 2) ∧
        (∑' nm : ℤ × ℤ, ‖schwartzGaborInner g (s * α₀) (c / (s * α₀)) nm f‖ ^ 2) ≤
          B * ‖f.toLp 2 volume‖ ^ 2 := by
    filter_upwards [hIoo] with s ⟨hs1, hs2⟩
    have hs0 : 0 < s := by linarith
    let g_s : ℝ → ℂ := fun x ↦ ((s ^ (-γ) : ℝ) : ℂ) * g (s * x)
    let gDiff : ℝ → ℂ := fun x ↦ g x - g_s x
    have hgDiff_W : MemWienerAlgebra gDiff :=
      (memContinuousWienerAlgebra_iff.mp (hmem_diff s hs1 hs2)).1
    have hgDiff_lp : MemLp gDiff 2 volume := memLp_two_of_memWienerAlgebra' hgDiff_W
    let C : ℝ := cW * wienerNorm gDiff ^ 2
    let Bs : ℝ := 2 * (s ^ (2 * γ + 1)) * (B₀ + C)
    have hβ_eq : c / (s * α₀) = β₀ / s := by
      dsimp only [β₀]; rw [div_div, mul_comm s α₀]
    refine ⟨Bs, by positivity, fun f ↦ ?_⟩
    obtain ⟨hfs_norm, hid⟩ := schwartzGaborInner_scale_identity hA γ hh hs0 hgDiff_lp f
    let fs : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (dilateEquiv hs0) f
    obtain ⟨hsum_B0, hbound_B0⟩ := hB₀ fs
    obtain ⟨hsum_d, hbound_d⟩ := hcW gDiff hgDiff_W hgDiff_lp (fs.toLp 2 volume)
    have hterm_le : ∀ nm : ℤ × ℤ,
        ‖schwartzGaborInner g (s * α₀) (c / (s * α₀)) nm f‖ ^ 2 ≤
          (s ^ (2 * γ + 2)) * (2 * ‖schwartzGaborInner g α₀ β₀ nm fs‖ ^ 2 +
            2 * ‖⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm,
              fs.toLp 2 volume⟫_ℂ‖ ^ 2) := by
      intro nm
      rw [hβ_eq, hid nm, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _), mul_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul hs0.le]
      have hexp : (γ + 1) * (2 : ℕ) = 2 * γ + 2 := by push_cast; ring
      rw [hexp]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hs0.le _)
      nlinarith [norm_sub_le (schwartzGaborInner g α₀ β₀ nm fs)
          ⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm, fs.toLp 2 volume⟫_ℂ,
        sq_nonneg (‖schwartzGaborInner g α₀ β₀ nm fs‖ -
          ‖⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm, fs.toLp 2 volume⟫_ℂ‖),
        norm_nonneg (schwartzGaborInner g α₀ β₀ nm fs -
          ⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm, fs.toLp 2 volume⟫_ℂ)]
    have hrhs_sum := ((hsum_B0.mul_left 2).add (hsum_d.mul_left 2)).mul_left (s ^ (2 * γ + 2))
    refine ⟨Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm_le hrhs_sum, ?_⟩
    calc ∑' nm, ‖schwartzGaborInner g (s * α₀) (c / (s * α₀)) nm f‖ ^ 2
        ≤ ∑' nm, (s ^ (2 * γ + 2)) * (2 * ‖schwartzGaborInner g α₀ β₀ nm fs‖ ^ 2 +
            2 * ‖⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm, fs.toLp 2 volume⟫_ℂ‖ ^ 2) :=
          (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm_le hrhs_sum).tsum_le_tsum
            hterm_le hrhs_sum
      _ = (s ^ (2 * γ + 2)) * (2 * ∑' nm, ‖schwartzGaborInner g α₀ β₀ nm fs‖ ^ 2 +
            2 * ∑' nm, ‖⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm,
              fs.toLp 2 volume⟫_ℂ‖ ^ 2) := by
          rw [tsum_mul_left, Summable.tsum_add (hsum_B0.mul_left 2) (hsum_d.mul_left 2),
            tsum_mul_left, tsum_mul_left]
      _ ≤ (s ^ (2 * γ + 2)) * (2 * (B₀ * ‖fs.toLp 2 volume‖ ^ 2) +
            2 * (C * ‖fs.toLp 2 volume‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hbound_B0 zero_le_two)
            (mul_le_mul_of_nonneg_left (hbound_d.trans_eq (by ring)) zero_le_two))
            (Real.rpow_nonneg hs0.le _)
      _ = Bs * ‖f.toLp 2 volume‖ ^ 2 := by
          rw [hfs_norm]
          dsimp only [Bs]
          have hp : s ^ (2 * γ + 2) * s⁻¹ = s ^ (2 * γ + 1) := by
            calc s ^ (2 * γ + 2) * s⁻¹ = s ^ (2 * γ + 2) * s ^ (-1 : ℝ) := by
                  rw [Real.rpow_neg_one]
              _ = s ^ (2 * γ + 1) := by rw [← Real.rpow_add hs0]; ring_nf
          calc s ^ (2 * γ + 2) * (2 * (B₀ * (s⁻¹ * ‖f.toLp 2 volume‖ ^ 2)) +
                2 * (C * (s⁻¹ * ‖f.toLp 2 volume‖ ^ 2)))
              = 2 * (s ^ (2 * γ + 2) * s⁻¹) * (B₀ + C) * ‖f.toLp 2 volume‖ ^ 2 := by ring
            _ = 2 * s ^ (2 * γ + 1) * (B₀ + C) * ‖f.toLp 2 volume‖ ^ 2 := by rw [hp]
  let e : ℝ ≃ₜ ℝ := Homeomorph.mulRight₀ α₀ hα₀.ne'
  have hnhds : Filter.map e (𝓝 1) = 𝓝 α₀ := by
    rw [e.map_nhds_eq 1]; simp [e]
  rw [← hnhds, Filter.mem_map]
  filter_upwards [hIoo, hs_nhds] with s ⟨hs1, _⟩ ⟨B, hB0, hB⟩
  exact ⟨mul_pos (by linarith) hα₀, B, hB0, hB⟩

/-- Remark 1.2 (`main.tex:219-220`), Schwartz-space lower-bound part: even when `γ ≥ -1/2` so that
`g(x) = A(x) |x|^γ + h(x)` may not belong to `L²(ℝ)`, the set of `α > 0` for which the lower
Gabor frame inequality holds on Schwartz test functions `f : 𝓢(ℝ, ℂ)` at `(α, c / α)` is open. -/
theorem remark_schwartz_lower_bound_open {A h : ℝ → ℂ} (hA : IsClassC A) (γ : ℝ)
    (hh : MemContinuousWienerAlgebra h) {c : ℝ} (hc : 0 < c) :
    IsOpen {α : ℝ | 0 < α ∧ ∃ A_lo : ℝ, 0 < A_lo ∧ ∀ f : 𝓢(ℝ, ℂ),
      A_lo * ‖f.toLp 2 volume‖ ^ 2 ≤ ∑' nm : ℤ × ℤ, ‖schwartzGaborInner
        (fun x : ℝ ↦ A x * ((|x| ^ γ : ℝ) : ℂ) + h x) α (c / α) nm f‖ ^ 2} := by
  let g : ℝ → ℂ := fun x ↦ A x * ((|x| ^ γ : ℝ) : ℂ) + h x
  rw [isOpen_iff_mem_nhds]
  intro α₀ ⟨hα₀, A₀, hA₀0, hA₀⟩
  let β₀ : ℝ := c / α₀
  have hβ₀ : 0 < β₀ := div_pos hc hα₀
  obtain ⟨cW, hcW0, hcW⟩ := wiener_bessel_bound hα₀ hβ₀
  obtain ⟨_, hmem_diff, htend_diff⟩ := singular_plus_wienerZero_diff_tendsto_zero hA γ hh
  have hC_tend : Tendsto (fun s : ℝ ↦ cW * wienerNorm (fun x ↦ g x -
      ((s ^ (-γ) : ℝ) : ℂ) * g (s * x)) ^ 2) (𝓝 1) (𝓝 0) := by
    simpa [g] using (tendsto_const_nhds.mul (htend_diff.pow 2))
  have hIoo : ∀ᶠ s : ℝ in 𝓝 1, 1 / 2 < s ∧ s < 2 := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hs_nhds : ∀ᶠ s : ℝ in 𝓝 1,
      ∃ A_lo : ℝ, 0 < A_lo ∧ ∀ f : 𝓢(ℝ, ℂ),
        A_lo * ‖f.toLp 2 volume‖ ^ 2 ≤
          ∑' nm : ℤ × ℤ, ‖schwartzGaborInner g (s * α₀) (c / (s * α₀)) nm f‖ ^ 2 := by
    filter_upwards [hIoo, hC_tend.eventually (gt_mem_nhds (by positivity : 0 < A₀ / 4))] with
      s ⟨hs1, hs2⟩ hC_lt
    have hs0 : 0 < s := by linarith
    let g_s : ℝ → ℂ := fun x ↦ ((s ^ (-γ) : ℝ) : ℂ) * g (s * x)
    let gDiff : ℝ → ℂ := fun x ↦ g x - g_s x
    have hgDiff_W : MemWienerAlgebra gDiff :=
      (memContinuousWienerAlgebra_iff.mp (hmem_diff s hs1 hs2)).1
    have hgDiff_lp : MemLp gDiff 2 volume := memLp_two_of_memWienerAlgebra' hgDiff_W
    let C : ℝ := cW * wienerNorm gDiff ^ 2
    have hC0 : 0 ≤ C := mul_nonneg hcW0.le (sq_nonneg _)
    have hCA : C < A₀ := by dsimp only [C, gDiff, g_s]; linarith
    have hlow_pos : 0 < Real.sqrt A₀ - Real.sqrt C :=
      sub_pos.mpr (Real.sqrt_lt_sqrt hC0 hCA)
    have hβ_eq : c / (s * α₀) = β₀ / s := by
      dsimp only [β₀]; rw [div_div, mul_comm s α₀]
    let As : ℝ := (s ^ (2 * γ + 1)) * (Real.sqrt A₀ - Real.sqrt C) ^ 2
    refine ⟨As, mul_pos (Real.rpow_pos_of_pos hs0 _) (sq_pos_of_pos hlow_pos), fun f ↦ ?_⟩
    obtain ⟨hfs_norm, hid⟩ := schwartzGaborInner_scale_identity hA γ hh hs0 hgDiff_lp f
    let fs : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (dilateEquiv hs0) f
    have hterm_eq : ∀ nm : ℤ × ℤ,
        ‖schwartzGaborInner g (s * α₀) (c / (s * α₀)) nm f‖ ^ 2 =
          (s ^ (2 * γ + 2)) *
            ‖schwartzGaborInner g α₀ β₀ nm fs -
              ⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm, fs.toLp 2 volume⟫_ℂ‖ ^ 2 := by
      intro nm
      rw [hβ_eq, hid nm, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _), mul_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul hs0.le]
      have hexp : (γ + 1) * (2 : ℕ) = 2 * γ + 2 := by push_cast; ring
      rw [hexp]
    simp_rw [hterm_eq, tsum_mul_left]
    have hlo_diff : (Real.sqrt A₀ - Real.sqrt C) ^ 2 * ‖fs.toLp 2 volume‖ ^ 2 ≤
        ∑' nm : ℤ × ℤ,
          ‖schwartzGaborInner g α₀ β₀ nm fs -
            ⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm, fs.toLp 2 volume⟫_ℂ‖ ^ 2 := by
      by_cases hsum_g : Summable (fun nm : ℤ × ℤ ↦ ‖schwartzGaborInner g α₀ β₀ nm fs‖ ^ 2)
      · obtain ⟨hsum_d, hbound_d⟩ := hcW gDiff hgDiff_W hgDiff_lp (fs.toLp 2 volume)
        have hsum_gs : Summable (fun nm : ℤ × ℤ ↦
            ‖schwartzGaborInner g α₀ β₀ nm fs -
              ⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm, fs.toLp 2 volume⟫_ℂ‖ ^ 2) := by
          have hle : ∀ nm : ℤ × ℤ,
              ‖schwartzGaborInner g α₀ β₀ nm fs -
                ⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm, fs.toLp 2 volume⟫_ℂ‖ ^ 2 ≤
                2 * ‖schwartzGaborInner g α₀ β₀ nm fs‖ ^ 2 +
                  2 * ‖⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm,
                    fs.toLp 2 volume⟫_ℂ‖ ^ 2 := by
            intro nm
            nlinarith [norm_sub_le (schwartzGaborInner g α₀ β₀ nm fs)
                ⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm, fs.toLp 2 volume⟫_ℂ,
              sq_nonneg (‖schwartzGaborInner g α₀ β₀ nm fs‖ -
                ‖⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm, fs.toLp 2 volume⟫_ℂ‖),
              norm_nonneg (schwartzGaborInner g α₀ β₀ nm fs -
                ⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm, fs.toLp 2 volume⟫_ℂ)]
          exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle
            ((hsum_g.mul_left 2).add (hsum_d.mul_left 2))
        let sg : lp (fun _ : ℤ × ℤ ↦ ℂ) 2 := ⟨fun nm ↦ schwartzGaborInner g α₀ β₀ nm fs, by
          change Memℓp _ 2; rw [memℓp_gen_iff (by norm_num)]; simpa using hsum_g⟩
        let sd : lp (fun _ : ℤ × ℤ ↦ ℂ) 2 := ⟨fun nm ↦
          ⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm, fs.toLp 2 volume⟫_ℂ, by
          change Memℓp _ 2; rw [memℓp_gen_iff (by norm_num)]; simpa using hsum_d⟩
        let sgs : lp (fun _ : ℤ × ℤ ↦ ℂ) 2 := ⟨fun nm ↦
          schwartzGaborInner g α₀ β₀ nm fs -
            ⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm, fs.toLp 2 volume⟫_ℂ, by
          change Memℓp _ 2; rw [memℓp_gen_iff (by norm_num)]; simpa using hsum_gs⟩
        have hs_eq : sgs = sg - sd := Subtype.ext (funext fun _ ↦ rfl)
        have hsg_lo : Real.sqrt A₀ * ‖fs.toLp 2 volume‖ ≤ ‖sg‖ := by
          rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, Real.sq_sqrt hA₀0.le,
            lp2_norm_sq']
          simpa [sg] using hA₀ fs
        have hsd_hi : ‖sd‖ ≤ Real.sqrt C * ‖fs.toLp 2 volume‖ := by
          rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt hC0,
            lp2_norm_sq']
          simpa [sd, C] using hbound_d.trans_eq (by ring)
        have htri : (Real.sqrt A₀ - Real.sqrt C) * ‖fs.toLp 2 volume‖ ≤ ‖sgs‖ := by
          rw [hs_eq]
          have h1 : ‖sg‖ - ‖sd‖ ≤ ‖sg - sd‖ := norm_sub_norm_le sg sd
          nlinarith [norm_nonneg (fs.toLp 2 volume)]
        calc (Real.sqrt A₀ - Real.sqrt C) ^ 2 * ‖fs.toLp 2 volume‖ ^ 2
            = ((Real.sqrt A₀ - Real.sqrt C) * ‖fs.toLp 2 volume‖) ^ 2 := by ring
          _ ≤ ‖sgs‖ ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg hlow_pos.le (norm_nonneg (fs.toLp 2 volume))) htri 2
          _ = ∑' nm, ‖schwartzGaborInner g α₀ β₀ nm fs -
                ⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm, fs.toLp 2 volume⟫_ℂ‖ ^ 2 := by
              rw [lp2_norm_sq']
      · have hzero : A₀ * ‖fs.toLp 2 volume‖ ^ 2 ≤ 0 := by
          have h1 := hA₀ fs
          rw [tsum_eq_zero_of_not_summable hsum_g] at h1
          exact h1
        have hfn : ‖fs.toLp 2 volume‖ ^ 2 = 0 := le_antisymm
          (nonpos_of_mul_nonpos_right hzero hA₀0) (sq_nonneg _)
        rw [hfn, mul_zero]
        exact tsum_nonneg fun _ ↦ sq_nonneg _
    have hp : s ^ (2 * γ + 2) * s⁻¹ = s ^ (2 * γ + 1) := by
      calc s ^ (2 * γ + 2) * s⁻¹ = s ^ (2 * γ + 2) * s ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
        _ = s ^ (2 * γ + 1) := by rw [← Real.rpow_add hs0]; ring_nf
    calc As * ‖f.toLp 2 volume‖ ^ 2
        = (s ^ (2 * γ + 2)) * ((Real.sqrt A₀ - Real.sqrt C) ^ 2 * ‖fs.toLp 2 volume‖ ^ 2) := by
          rw [hfs_norm]; dsimp only [As]; rw [← hp]; ring
      _ ≤ (s ^ (2 * γ + 2)) * ∑' nm : ℤ × ℤ,
            ‖schwartzGaborInner g α₀ β₀ nm fs -
              ⟪Gabor.gaborSystemLp (hgDiff_lp.toLp gDiff) α₀ β₀ nm, fs.toLp 2 volume⟫_ℂ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hlo_diff (Real.rpow_nonneg hs0.le _)
  let e : ℝ ≃ₜ ℝ := Homeomorph.mulRight₀ α₀ hα₀.ne'
  have hnhds : Filter.map e (𝓝 1) = 𝓝 α₀ := by
    rw [e.map_nhds_eq 1]; simp [e]
  rw [← hnhds, Filter.mem_map]
  filter_upwards [hIoo, hs_nhds] with s ⟨hs1, _⟩ ⟨A_lo, hA_lo0, hA_lo⟩
  exact ⟨mul_pos (by linarith) hα₀, A_lo, hA_lo0, hA_lo⟩

end Papers.arxiv_2404_00585
