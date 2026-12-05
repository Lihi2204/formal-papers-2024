module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najib Khachiaa, "Discrete Zak Transform and
   Multi-window Gabor Systems on Discrete Periodic Sets", arXiv:2409.03423,
   https://arxiv.org/abs/2409.03423. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03423.ZakTransform
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Gabor–Zak Inner Product Formula, Lemma 11, and Lemma 12

Connects the multi-window discrete Gabor system `𝒢(g, L, M, N)` on `ℓ²(𝕊)` to the matrix-valued
Zak transform `Z_{g_l}(j, θ)` via:

- Fourier-coefficient uniqueness on `UnitCircle`
  (`integrable_ae_eq_zero_of_forall_fourierCoeff_eq_zero`),
- The Zak transform of modulated and translated windows (`zakFun_modulateOp_translateOp_ae`),
- **Lemma 11** (`\label{lem2.4}`, `orthogonal_gaborSystemAmbient_iff`): orthogonality to
  `𝒢(g, L, M, N)` is equivalent to `Z_g(j, θ) F(j, θ) = 0` for all `j ∈ Fin M` and a.e.
  `θ ∈ [0, 1)`,
- **Lemma 12** (`\label{lem3.7}`, `isHilbertFrame_gaborSystem_iff_integral_boundedZak`):
  Plancherel / frame-energy identity on the dense subspace `Δ` of elements with bounded Zak slices.
-/

public noncomputable section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate Matrix lp

namespace Papers.arxiv_2409_03423

/-! ### Auxiliary `unitExp` power and periodicity identities -/

private theorem unitExp_nsmul (x : ℝ) (n : ℕ) :
    unitExp x ^ n = unitExp ((n : ℝ) * x) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, unitExp_add, mul_comm]

private theorem unitExp_eq_one_iff_exists_int (x : ℝ) :
    unitExp x = 1 ↔ ∃ k : ℤ, x = k := by
  rw [unitExp_def, Complex.exp_eq_one_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hmul : (2 * (Real.pi : ℂ) * Complex.I) * (x : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by
      calc (2 * (Real.pi : ℂ) * Complex.I) * (x : ℂ) =
            2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) := rfl
        _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
        _ = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by ring
    have hcx : (x : ℂ) = (k : ℂ) :=
      mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2 hpi) hI) hmul
    exact Complex.ofReal_injective hcx
  · rw [hk, Complex.ofReal_intCast]
    ring

/-! ### Uniqueness of integrable functions on `UnitCircle` with zero Fourier coefficients -/

/-- Radial projection onto the closed unit disk in `ℂ`, used to clamp continuous `L¹`
approximants of indicator functions without increasing distance to `{0, 1}`-valued targets. -/
private def clampUnitDisk (z : ℂ) : ℂ :=
  if ‖z‖ ≤ 1 then z else ((‖z‖⁻¹ : ℝ) : ℂ) * z

private theorem norm_clampUnitDisk_le_one (z : ℂ) : ‖clampUnitDisk z‖ ≤ 1 := by
  unfold clampUnitDisk
  split_ifs with h
  · exact h
  · push Not at h
    have hpos : 0 < ‖z‖ := zero_lt_one.trans h
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']

private theorem continuous_clampUnitDisk : Continuous clampUnitDisk := by
  have h1 : Continuous fun z : ℂ ↦ (max (1 : ℝ) ‖z‖)⁻¹ :=
    (continuous_const.max continuous_norm).inv₀ fun z ↦
      (zero_lt_one.trans_le (le_max_left 1 ‖z‖)).ne'
  have heq : clampUnitDisk = fun z : ℂ ↦ (((max (1 : ℝ) ‖z‖)⁻¹ : ℝ) : ℂ) * z := by
    funext z
    unfold clampUnitDisk
    split_ifs with h
    · rw [max_eq_left h, inv_one, Complex.ofReal_one, one_mul]
    · push Not at h
      rw [max_eq_right h.le]
  rw [heq]
  exact (Complex.continuous_ofReal.comp h1).mul continuous_id

private theorem norm_clampUnitDisk_sub_le {z w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖clampUnitDisk z - w‖ ≤ ‖z - w‖ := by
  unfold clampUnitDisk
  split_ifs with hz
  · exact le_rfl
  · push Not at hz
    have hpos : 0 < ‖z‖ := zero_lt_one.trans hz
    set r : ℝ := ‖z‖
    have hr1 : 1 < r := hz
    have hre_le : (z * star w).re ≤ r := by
      calc (z * star w).re ≤ ‖z * star w‖ := Complex.re_le_norm _
        _ = ‖z‖ * ‖w‖ := by rw [norm_mul, norm_star]
        _ ≤ r * 1 := mul_le_mul_of_nonneg_left hw hpos.le
        _ = r := mul_one r
    have hdiff : ‖z - w‖ ^ 2 - ‖((r⁻¹ : ℝ) : ℂ) * z - w‖ ^ 2 =
        (1 - r⁻¹) * ((1 + r⁻¹) * r ^ 2 - 2 * (z * star w).re) := by
      have hsq1 : ‖z - w‖ ^ 2 = r ^ 2 + ‖w‖ ^ 2 - 2 * (z * star w).re := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_norm_sq]
        simp only [r, Complex.star_def]
      have hsq2 : ‖((r⁻¹ : ℝ) : ℂ) * z - w‖ ^ 2 =
          (r⁻¹ * r) ^ 2 + ‖w‖ ^ 2 - 2 * r⁻¹ * (z * star w).re := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), mul_pow]
        have hre : (((r⁻¹ : ℝ) : ℂ) * z * (starRingEnd ℂ) w).re = r⁻¹ * (z * star w).re := by
          have : ((r⁻¹ : ℝ) : ℂ) * z * (starRingEnd ℂ) w = ((r⁻¹ : ℝ) : ℂ) * (z * star w) := by
            simp only [Complex.star_def]
            ring
          rw [this, Complex.re_ofReal_mul]
        rw [hre]
        simp only [r]
        ring
      rw [hsq1, hsq2]
      ring
    have hnonneg : 0 ≤ (1 - r⁻¹) * ((1 + r⁻¹) * r ^ 2 - 2 * (z * star w).re) := by
      have h1 : 0 ≤ 1 - r⁻¹ := sub_nonneg.mpr ((inv_le_one₀ hpos).mpr hr1.le)
      have h2 : 2 * (z * star w).re ≤ (1 + r⁻¹) * r ^ 2 := by
        have hinv : r⁻¹ * r = 1 := inv_mul_cancel₀ hpos.ne'
        have hr_ge : r ≤ r ^ 2 := by nlinarith
        have hexpand : (1 + r⁻¹) * r ^ 2 = r ^ 2 + r := by
          calc (1 + r⁻¹) * r ^ 2 = r ^ 2 + (r⁻¹ * r) * r := by ring
            _ = r ^ 2 + r := by rw [hinv, one_mul]
        linarith
      exact mul_nonneg h1 (sub_nonneg.mpr h2)
    have hsq_le : ‖((r⁻¹ : ℝ) : ℂ) * z - w‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (((r⁻¹ : ℝ) : ℂ) * z - w), norm_nonneg (z - w)]

private theorem ae_eq_zero_of_forall_continuous_integral_eq_zero
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X] [NormalSpace X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.WeaklyRegular]
    {φ : X → ℂ} (hφ : Integrable φ μ)
    (hcont : ∀ g : C(X, ℂ), ∫ t : X, g t * φ t ∂μ = 0) :
    φ =ᵐ[μ] 0 := by
  refine hφ.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ ?_
  have hind_int : Integrable (s.indicator (1 : X → ℂ)) μ :=
    (integrable_const (1 : ℂ)).indicator hs
  have hnorm_lt : ∀ ε : ℝ, 0 < ε → ‖∫ t in s, φ t ∂μ‖ < ε := by
    intro ε hε
    obtain ⟨φb, hφb_int, _⟩ := hφ.exists_boundedContinuous_integral_sub_le
      (ε := ε / 4) (by linarith)
    let Mφ : ℝ := max (1 : ℝ) ‖φb‖
    have hMφ_pos : 0 < Mφ := zero_lt_one.trans_le (le_max_left 1 ‖φb‖)
    obtain ⟨g, hg_int, _⟩ := hind_int.exists_boundedContinuous_integral_sub_le
      (ε := ε / (4 * Mφ)) (by positivity)
    obtain ⟨gc, hgc_eq⟩ : ∃ gc : C(X, ℂ), ∀ t, gc t = clampUnitDisk (g t) :=
      ⟨⟨fun t ↦ clampUnitDisk (g t), continuous_clampUnitDisk.comp g.continuous⟩, fun _ ↦ rfl⟩
    have hgc_bound : ∀ t, ‖gc t‖ ≤ 1 := fun t ↦ by
      rw [hgc_eq]; exact norm_clampUnitDisk_le_one (g t)
    have hgc_cont : Integrable (gc : X → ℂ) μ :=
      gc.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hφb_cont : Integrable (φb : X → ℂ) μ :=
      φb.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hgc_L1 : ∫ t : X, ‖gc t - s.indicator (1 : X → ℂ) t‖ ∂μ ≤ ε / (4 * Mφ) := by
      have hpt : ∀ t : X,
          ‖gc t - s.indicator (1 : X → ℂ) t‖ ≤ ‖s.indicator (1 : X → ℂ) t - g t‖ := by
        intro t
        rw [hgc_eq, norm_sub_rev (s.indicator (1 : X → ℂ) t) (g t)]
        refine norm_clampUnitDisk_sub_le ?_
        by_cases ht : t ∈ s <;> simp [ht]
      have h2 : Integrable (fun t : X ↦ ‖s.indicator (1 : X → ℂ) t - g t‖) μ :=
        (hind_int.sub (g.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))).norm
      exact (integral_mono (hgc_cont.sub hind_int).norm h2 hpt).trans hg_int
    have hI1 : ‖∫ t : X, s.indicator (1 : X → ℂ) t * (φ t - φb t) ∂μ‖ ≤ ε / 4 := by
      calc ‖∫ t : X, s.indicator (1 : X → ℂ) t * (φ t - φb t) ∂μ‖
          ≤ ∫ t : X, ‖s.indicator (1 : X → ℂ) t * (φ t - φb t)‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t : X, ‖φ t - φb t‖ ∂μ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (hφ.sub hφb_cont).norm (ae_of_all _ fun t ↦ ?_)
            dsimp only
            rw [norm_mul]
            have h1 : ‖s.indicator (1 : X → ℂ) t‖ ≤ 1 := by
              by_cases ht : t ∈ s <;> simp [ht]
            exact mul_le_of_le_one_left (norm_nonneg _) h1
        _ ≤ ε / 4 := hφb_int
    have hI2 : ‖∫ t : X, (s.indicator (1 : X → ℂ) t - gc t) * φb t ∂μ‖ ≤ ε / 4 := by
      have hint_prod : Integrable (fun t : X ↦ ‖s.indicator (1 : X → ℂ) t - gc t‖ * Mφ) μ :=
        ((hind_int.sub hgc_cont).norm).mul_const Mφ
      calc ‖∫ t : X, (s.indicator (1 : X → ℂ) t - gc t) * φb t ∂μ‖
          ≤ ∫ t : X, ‖(s.indicator (1 : X → ℂ) t - gc t) * φb t‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t : X, ‖s.indicator (1 : X → ℂ) t - gc t‖ * Mφ ∂μ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint_prod
              (ae_of_all _ fun t ↦ ?_)
            dsimp only
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left
              ((φb.norm_coe_le_norm t).trans (le_max_right 1 ‖φb‖)) (norm_nonneg _)
        _ = (∫ t : X, ‖gc t - s.indicator (1 : X → ℂ) t‖ ∂μ) * Mφ := by
            rw [integral_mul_const]
            congr 1
            refine integral_congr_ae (ae_of_all _ fun t ↦ norm_sub_rev _ _)
        _ ≤ (ε / (4 * Mφ)) * Mφ := mul_le_mul_of_nonneg_right hgc_L1 hMφ_pos.le
        _ = ε / 4 := by field_simp [hMφ_pos.ne']
    have hI3 : ‖∫ t : X, gc t * (φb t - φ t) ∂μ‖ ≤ ε / 4 := by
      calc ‖∫ t : X, gc t * (φb t - φ t) ∂μ‖
          ≤ ∫ t : X, ‖gc t * (φb t - φ t)‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ t : X, ‖φ t - φb t‖ ∂μ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (hφ.sub hφb_cont).norm (ae_of_all _ fun t ↦ ?_)
            dsimp only
            rw [norm_mul, norm_sub_rev]
            exact mul_le_of_le_one_left (norm_nonneg _) (hgc_bound t)
        _ ≤ ε / 4 := hφb_int
    have ha1 : Integrable (fun t : X ↦ s.indicator (1 : X → ℂ) t * (φ t - φb t)) μ :=
      (hφ.sub hφb_cont).bdd_mul (aestronglyMeasurable_const.indicator hs) (c := 1)
        (ae_of_all _ fun t ↦ by
          by_cases ht : t ∈ s
          · simp [ht]
          · simp [ht])
    have ha2 : Integrable (fun t : X ↦ (s.indicator (1 : X → ℂ) t - gc t) * φb t) μ :=
      ((hind_int.sub hgc_cont).bdd_mul φb.continuous.aestronglyMeasurable (c := ‖φb‖)
        (ae_of_all _ fun t ↦ φb.norm_coe_le_norm t)).congr (ae_of_all _ fun t ↦ mul_comm _ _)
    have ha3 : Integrable (fun t : X ↦ gc t * (φb t - φ t)) μ :=
      (hφb_cont.sub hφ).bdd_mul gc.continuous.aestronglyMeasurable (c := 1)
        (ae_of_all _ hgc_bound)
    have h1_int : Integrable (fun t : X ↦ s.indicator (1 : X → ℂ) t * φ t) μ :=
      hφ.bdd_mul (aestronglyMeasurable_const.indicator hs) (c := 1)
        (ae_of_all _ fun t ↦ by
          by_cases ht : t ∈ s
          · simp [ht]
          · simp [ht])
    have h2_int : Integrable (fun t : X ↦ gc t * φ t) μ :=
      hφ.bdd_mul gc.continuous.aestronglyMeasurable (c := 1) (ae_of_all _ hgc_bound)
    have hdecomp : ∫ t in s, φ t ∂μ =
        ((∫ t : X, s.indicator (1 : X → ℂ) t * (φ t - φb t) ∂μ) +
          (∫ t : X, (s.indicator (1 : X → ℂ) t - gc t) * φb t ∂μ)) +
        (∫ t : X, gc t * (φb t - φ t) ∂μ) := by
      have h12 : (∫ t : X, s.indicator (1 : X → ℂ) t * (φ t - φb t) ∂μ) +
          (∫ t : X, (s.indicator (1 : X → ℂ) t - gc t) * φb t ∂μ) =
          ∫ t : X, (s.indicator (1 : X → ℂ) t * (φ t - φb t) +
            (s.indicator (1 : X → ℂ) t - gc t) * φb t) ∂μ :=
        (integral_add ha1 ha2).symm
      have h123 : (∫ t : X, (s.indicator (1 : X → ℂ) t * (φ t - φb t) +
            (s.indicator (1 : X → ℂ) t - gc t) * φb t) ∂μ) +
          (∫ t : X, gc t * (φb t - φ t) ∂μ) =
          ∫ t : X, (s.indicator (1 : X → ℂ) t * (φ t - φb t) +
            (s.indicator (1 : X → ℂ) t - gc t) * φb t +
            gc t * (φb t - φ t)) ∂μ :=
        (integral_add (ha1.add ha2) ha3).symm
      rw [h12, h123]
      have hsub0 : ∫ t : X,
          (s.indicator (1 : X → ℂ) t * (φ t - φb t) +
            (s.indicator (1 : X → ℂ) t - gc t) * φb t +
            gc t * (φb t - φ t)) ∂μ =
          ∫ t : X, (s.indicator (1 : X → ℂ) t * φ t - gc t * φ t) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        ring
      rw [hsub0, integral_sub h1_int h2_int, hcont gc, sub_zero, ← integral_indicator hs]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      by_cases ht : t ∈ s <;> simp [ht]
    rw [hdecomp]
    calc ‖((∫ t : X, s.indicator (1 : X → ℂ) t * (φ t - φb t) ∂μ) +
            (∫ t : X, (s.indicator (1 : X → ℂ) t - gc t) * φb t ∂μ)) +
          (∫ t : X, gc t * (φb t - φ t) ∂μ)‖
        ≤ ‖(∫ t : X, s.indicator (1 : X → ℂ) t * (φ t - φb t) ∂μ) +
            (∫ t : X, (s.indicator (1 : X → ℂ) t - gc t) * φb t ∂μ)‖ +
          ‖∫ t : X, gc t * (φb t - φ t) ∂μ‖ := norm_add_le _ _
      _ ≤ (‖∫ t : X, s.indicator (1 : X → ℂ) t * (φ t - φb t) ∂μ‖ +
            ‖∫ t : X, (s.indicator (1 : X → ℂ) t - gc t) * φb t ∂μ‖) +
          ‖∫ t : X, gc t * (φb t - φ t) ∂μ‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (ε / 4 + ε / 4) + ε / 4 := by linarith
      _ < ε := by linarith
  by_contra hne
  have hpos : 0 < ‖∫ t in s, φ t ∂μ‖ := norm_pos_iff.mpr hne
  exact lt_irrefl _ (hnorm_lt _ hpos)

/-- If `φ : UnitCircle → ℂ` is integrable with respect to `unitCircleHaar` and all its Fourier
coefficients vanish, then `φ =ᵐ[unitCircleHaar] 0`. -/
theorem integrable_ae_eq_zero_of_forall_fourierCoeff_eq_zero {φ : UnitCircle → ℂ}
    (hφ : Integrable φ unitCircleHaar)
    (hcoeff : ∀ n : ℤ, @fourierCoeff 1 ⟨zero_lt_one⟩ ℂ _ _ φ n = 0) :
    φ =ᵐ[unitCircleHaar] 0 := by
  have hfourier_int : ∀ n : ℤ,
      ∫ t : UnitCircle, (_root_.fourier (T := 1) n t : ℂ) * φ t ∂unitCircleHaar = 0 := by
    intro n
    have h := hcoeff (-n)
    simpa [fourierCoeff, smul_eq_mul] using h
  have hspan : ∀ g ∈ Submodule.span ℂ (Set.range (@fourier 1)),
      ∫ t : UnitCircle, g t * φ t ∂unitCircleHaar = 0 := by
    intro g hg
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by
        simp only [ContinuousMap.coe_add, Pi.add_apply, add_mul]
        have ha_int : Integrable (fun t : UnitCircle ↦ a t * φ t) unitCircleHaar := by
          simpa [smul_eq_mul] using hφ.bdd_mul a.continuous.aestronglyMeasurable
            (c := ‖a‖) (ae_of_all _ fun t ↦ a.norm_coe_le_norm t)
        have hb_int : Integrable (fun t : UnitCircle ↦ b t * φ t) unitCircleHaar := by
          simpa [smul_eq_mul] using hφ.bdd_mul b.continuous.aestronglyMeasurable
            (c := ‖b‖) (ae_of_all _ fun t ↦ b.norm_coe_le_norm t)
        rw [integral_add ha_int hb_int, ha, hb, add_zero])
      (fun c a _ ha ↦ by
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [integral_const_mul, ha, mul_zero]) hg
    rintro _ ⟨n, rfl⟩
    exact hfourier_int n
  refine ae_eq_zero_of_forall_continuous_integral_eq_zero hφ fun g ↦ ?_
  let L : C(UnitCircle, ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ∫ t : UnitCircle, g t * φ t ∂unitCircleHaar
        map_add' := fun a b ↦ by
          simp only [ContinuousMap.coe_add, Pi.add_apply, add_mul]
          have ha_int : Integrable (fun t : UnitCircle ↦ a t * φ t) unitCircleHaar := by
            simpa [smul_eq_mul] using hφ.bdd_mul a.continuous.aestronglyMeasurable
              (c := ‖a‖) (ae_of_all _ fun t ↦ a.norm_coe_le_norm t)
          have hb_int : Integrable (fun t : UnitCircle ↦ b t * φ t) unitCircleHaar := by
            simpa [smul_eq_mul] using hφ.bdd_mul b.continuous.aestronglyMeasurable
              (c := ‖b‖) (ae_of_all _ fun t ↦ b.norm_coe_le_norm t)
          exact integral_add ha_int hb_int
        map_smul' := fun c a ↦ by
          simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
            RingHom.id_apply]
          exact integral_const_mul c _ }
      (∫ t : UnitCircle, ‖φ t‖ ∂unitCircleHaar) fun g ↦ by
        calc ‖∫ t : UnitCircle, g t * φ t ∂unitCircleHaar‖
            ≤ ∫ t : UnitCircle, ‖g t * φ t‖ ∂unitCircleHaar := norm_integral_le_integral_norm _
          _ ≤ ∫ t : UnitCircle, ‖g‖ * ‖φ t‖ ∂unitCircleHaar := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                (hφ.norm.const_mul ‖g‖) (ae_of_all _ fun t ↦ ?_)
              dsimp only
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm t) (norm_nonneg _)
          _ = (∫ t : UnitCircle, ‖φ t‖ ∂unitCircleHaar) * ‖g‖ := by
              rw [integral_const_mul, mul_comm]
  have hdense : Dense (Submodule.span ℂ (Set.range (@fourier 1)) : Set C(UnitCircle, ℂ)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (@span_fourier_closure_eq_top 1 ⟨zero_lt_one⟩)
  have hcl : (LinearMap.ker L.toLinearMap).topologicalClosure = ⊤ := by
    rw [eq_top_iff, ← Submodule.dense_iff_topologicalClosure_eq_top.mp hdense]
    exact Submodule.topologicalClosure_mono fun x hx ↦ hspan x hx
  have hmem : g ∈ (LinearMap.ker L.toLinearMap).topologicalClosure := hcl ▸ Submodule.mem_top
  rw [L.isClosed_ker.submodule_topologicalClosure_eq] at hmem
  exact hmem

/-! ### Zak transform of modulated and translated windows (`khachiaa.tex` line 413) -/

/-- For `N * q = p * M`,
`z_{pM}(E_{m/M} T_{(r + nq)N} g)(j, θ) = z_{pM} g(j - rN, θ) * e^{2πinθ} * e^{2πimj/M}`
for a.e. `θ ∈ [0, 1)`. -/
theorem zakFun_modulateOp_translateOp_ae {M N p q : ℕ} (hM : 0 < M) (hp : 0 < p)
    (hratio : N * q = p * M) (g : lp (fun _ : ℤ ↦ ℂ) 2) (m : ℤ) (r : Fin q) (n : ℤ) (j : ℤ) :
    ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
      zakFun (p * M) (mul_pos hp hM)
        (modulateOp M m (translateOp N ((r : ℤ) + n * (q : ℤ)) g)) j θ =
      zakFun (p * M) (mul_pos hp hM) g (j - (r : ℤ) * (N : ℤ)) θ *
        unitExp ((n : ℝ) * θ) * unitExp ((m : ℝ) * (j : ℝ) / (M : ℝ)) := by
  have hpM_pos : 0 < p * M := mul_pos hp hM
  let c : ℂ := unitExp ((m : ℝ) * (j : ℝ) / (M : ℝ))
  let h : lp (fun _ : ℤ ↦ ℂ) 2 := translateOp N ((r : ℤ) + n * (q : ℤ)) g
  have hzak_eq : zakSlice (p * M) hpM_pos (modulateOp M m h) j =
      c • zakSlice (p * M) hpM_pos h j := by
    apply circleFourierBasis.repr.injective
    ext k
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, circleFourierBasis_repr_zakSlice,
      circleFourierBasis_repr_zakSlice, modulateOp_apply, smul_eq_mul]
    have hexp : unitExp ((m : ℝ) * ((j + k * ((p * M : ℕ) : ℤ) : ℤ) : ℝ) / (M : ℝ)) = c := by
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
      have hsplit : (m : ℝ) * ((j + k * ((p * M : ℕ) : ℤ) : ℤ) : ℝ) / (M : ℝ) =
          (m : ℝ) * (j : ℝ) / (M : ℝ) + ((m * k * (p : ℤ) : ℤ) : ℝ) := by
        push_cast
        field_simp [hM0]
      rw [hsplit, unitExp_add_int]
    rw [hexp]
  have htrans : h = translateOp (p * M) n (translateOp N (r : ℤ) g) := by
    ext s
    simp only [h, translateOp_apply]
    have hqN : (N : ℤ) * (q : ℤ) = (p : ℤ) * (M : ℤ) := by exact_mod_cast hratio
    refine congrArg g ?_
    calc s - ((r : ℤ) + n * (q : ℤ)) * (N : ℤ)
        = s - (r : ℤ) * (N : ℤ) - n * ((N : ℤ) * (q : ℤ)) := by ring
      _ = s - (r : ℤ) * (N : ℤ) - n * ((p : ℤ) * (M : ℤ)) := by rw [hqN]
      _ = (s - n * ((p * M : ℕ) : ℤ)) - (r : ℤ) * (N : ℤ) := by push_cast; ring
  have hshift : zakSlice (p * M) hpM_pos h j =
      zakSlice (p * M) hpM_pos g ((j - (r : ℤ) * (N : ℤ)) + (-n) * ((p * M : ℕ) : ℤ)) := by
    apply circleFourierBasis.repr.injective
    ext k
    rw [circleFourierBasis_repr_zakSlice, circleFourierBasis_repr_zakSlice, htrans,
      translateOp_apply, translateOp_apply]
    exact congrArg g (by ring)
  have hqp := zakSlice_quasiPeriodic (p * M) hpM_pos g (j - (r : ℤ) * (N : ℤ)) (-n)
  have hae_circle :
      (zakSlice (p * M) hpM_pos (modulateOp M m h) j : UnitCircle → ℂ) =ᵐ[unitCircleHaar]
        fun t ↦ c * ((_root_.fourier (T := 1) (-(-n)) t : ℂ) *
          (zakSlice (p * M) hpM_pos g (j - (r : ℤ) * (N : ℤ)) : UnitCircle → ℂ) t) := by
    rw [hzak_eq, hshift]
    filter_upwards [Lp.coeFn_smul c (zakSlice (p * M) hpM_pos g
      ((j - (r : ℤ) * (N : ℤ)) + (-n) * ((p * M : ℕ) : ℤ))), hqp] with t h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  have hPm : MeasurableSet {t : UnitCircle |
      (zakSlice (p * M) hpM_pos (modulateOp M m h) j : UnitCircle → ℂ) t =
        c * ((_root_.fourier (T := 1) (-(-n)) t : ℂ) *
          (zakSlice (p * M) hpM_pos g (j - (r : ℤ) * (N : ℤ)) : UnitCircle → ℂ) t)} := by
    refine measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable ?_
    exact Measurable.const_mul
      ((by fun_prop : Continuous fun t : UnitCircle ↦
        (_root_.fourier (T := 1) (-(-n)) t : ℂ)).measurable.mul
        (Lp.stronglyMeasurable _).measurable) c
  filter_upwards [zakFun_ae_eq_zakSlice (p * M) hpM_pos (modulateOp M m h) j,
    zakFun_ae_eq_zakSlice (p * M) hpM_pos g (j - (r : ℤ) * (N : ℤ)),
    ae_restrict_Ico_of_ae_unitCircleHaar hPm hae_circle] with θ hf1 hf2 h3
  rw [hf1, h3, hf2, neg_neg, fourier_one_coe_eq_unitExp]
  dsimp only [c]
  ring

/-! ### Column vector `zakColVec`, Gabor inner product identity, and Lemma 11 -/

/-- The column vector `F(j, θ) = (conj(z_{pM} f(j + kM, θ)))_{k ∈ Fin p}` (`khachiaa.tex`
Lemma 11 / `\label{lem2.4}`). -/
@[expose] def zakColVec (M p : ℕ) (hM : 0 < M) (hp : 0 < p) (f : lp (fun _ : ℤ ↦ ℂ) 2)
    (j : ℤ) (θ : ℝ) : Fin p → ℂ :=
  fun k ↦ star (zakFun (p * M) (mul_pos hp hM) f (j + (k : ℤ) * (M : ℤ)) θ)

@[simp] theorem zakColVec_apply (M p : ℕ) (hM : 0 < M) (hp : 0 < p)
    (f : lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) (θ : ℝ) (k : Fin p) :
    zakColVec M p hM hp f j θ k =
      star (zakFun (p * M) (mul_pos hp hM) f (j + (k : ℤ) * (M : ℤ)) θ) := rfl

/-- If `f ∈ ℓ²(𝕊)` and `k ∉ 𝒦_j`, then `F(j, θ)_k = 0`. -/
theorem zakColVec_eq_zero_of_not_mem_indexSetK {M N p q : ℕ} (hM : 0 < M) (hp : 0 < p)
    (hratio : N * q = p * M) {S : Set ℤ} (hS : IsPeriodicSet N S)
    (f : l2Subspace S) (j : ℤ) (θ : ℝ) {k : Fin p} (hk : k ∉ indexSetK S M p j) :
    zakColVec M p hM hp f.1 j θ k = 0 := by
  rw [zakColVec_apply, star_eq_zero]
  refine zakFun_eq_zero_of_forall_zero (p * M) (mul_pos hp hM) f.1 _ (fun m ↦ ?_) θ
  apply f.2
  intro hmem
  rw [mem_indexSetK_iff] at hk
  apply hk
  have h1 := hS.add_int_mul hmem (-m * (q : ℤ))
  have hid : (j + (k : ℤ) * (M : ℤ) + m * ((p * M : ℕ) : ℤ)) + (-m * (q : ℤ)) * (N : ℤ) =
      j + (k : ℤ) * (M : ℤ) := by
    have hqN : (N : ℤ) * (q : ℤ) = (p : ℤ) * (M : ℤ) := by exact_mod_cast hratio
    calc (j + (k : ℤ) * (M : ℤ) + m * ((p * M : ℕ) : ℤ)) + (-m * (q : ℤ)) * (N : ℤ)
        = (j + (k : ℤ) * (M : ℤ)) + m * ((p : ℤ) * (M : ℤ)) - m * ((N : ℤ) * (q : ℤ)) := by
          push_cast; ring
      _ = j + (k : ℤ) * (M : ℤ) := by rw [hqN]; ring
  rwa [hid] at h1

/-- Consequently `projMatrixK S M p j *ᵥ zakColVec f j θ = zakColVec f j θ` for `f ∈ ℓ²(𝕊)`. -/
theorem projMatrixK_mulVec_zakColVec {M N p q : ℕ} (hM : 0 < M) (hp : 0 < p)
    (hratio : N * q = p * M) {S : Set ℤ} (hS : IsPeriodicSet N S)
    (f : l2Subspace S) (j : ℤ) (θ : ℝ) :
    (projMatrixK S M p j).mulVec (zakColVec M p hM hp f.1 j θ) =
      zakColVec M p hM hp f.1 j θ := by
  ext k
  simp only [Matrix.mulVec, dotProduct, projMatrixK_apply]
  by_cases hk : k ∈ indexSetK S M p j
  · rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro k' _ hne
      simp [Ne.symm hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ k))
  · rw [Finset.sum_eq_zero]
    · exact (zakColVec_eq_zero_of_not_mem_indexSetK hM hp hratio hS f j θ hk).symm
    · intro k' _
      by_cases hkk' : k' = k
      · subst hkk'; simp [hk]
      · simp [Ne.symm hkk']

/-- `‖f‖^2 = ∑_{j ∈ Fin M} ∫_0^1 ‖F(j, θ)‖^2 dθ` (`khachiaa.tex` equation (6)). -/
theorem norm_sq_eq_sum_integral_zakColVec (M p : ℕ) (hM : 0 < M) (hp : 0 < p)
    (f : lp (fun _ : ℤ ↦ ℂ) 2) :
    ‖f‖ ^ 2 = ∑ j : Fin M,
      ∫ θ in Set.Ico (0 : ℝ) 1, ∑ k : Fin p, ‖zakColVec M p hM hp f j θ k‖ ^ 2 := by
  have hpM_pos : 0 < p * M := mul_pos hp hM
  rw [← zak_norm_sq_eq (p * M) hpM_pos f]
  let e : Fin M × Fin p ≃ Fin (p * M) :=
    { toFun := fun ⟨j, k⟩ ↦
        ⟨(j : ℕ) + (k : ℕ) * M, by
          have hj := j.isLt
          have hk : (k : ℕ) + 1 ≤ p := k.isLt
          have hmul : ((k : ℕ) + 1) * M ≤ p * M := Nat.mul_le_mul_right M hk
          linarith⟩
      invFun := fun s ↦
        ⟨⟨(s : ℕ) % M, Nat.mod_lt _ hM⟩,
          ⟨(s : ℕ) / M, (Nat.div_lt_iff_lt_mul hM).mpr (by simpa [Nat.mul_comm] using s.isLt)⟩⟩
      left_inv := fun ⟨j, k⟩ ↦ by
        ext
        · dsimp only
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
        · dsimp only
          rw [Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt j.isLt, zero_add]
      right_inv := fun s ↦ by
        ext
        dsimp only
        rw [Nat.mul_comm ((s : ℕ) / M) M]
        exact Nat.mod_add_div (s : ℕ) M }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hint : ∀ k : Fin p,
      IntegrableOn (fun θ : ℝ ↦ ‖zakColVec M p hM hp f (j : ℤ) θ k‖ ^ 2)
        (Set.Ico (0 : ℝ) 1) volume := by
    intro k
    have hmem := memLp_lift_circleLp (zakSlice (p * M) hpM_pos f ((j : ℤ) + (k : ℤ) * (M : ℤ)))
    have hint' := (hmem.integrable_norm_rpow (by norm_num) (by norm_num))
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    rw [h2] at hint'
    refine hint'.congr ?_
    filter_upwards [zakFun_ae_eq_zakSlice (p * M) hpM_pos f ((j : ℤ) + (k : ℤ) * (M : ℤ))] with θ hθ
    simp only [zakColVec_apply, hθ, norm_star, Real.rpow_two]
  have he_val : ∀ k : Fin p, ((e (j, k) : ℕ) : ℤ) = (j : ℤ) + (k : ℤ) * (M : ℤ) :=
    fun k ↦ by simp [e]
  have hlhs : ∑ y : Fin p, ∫ θ in Set.Ico (0 : ℝ) 1,
      ‖zakFun (p * M) hpM_pos f ((e (j, y) : ℕ) : ℤ) θ‖ ^ 2 =
      ∑ k : Fin p, ∫ θ in Set.Ico (0 : ℝ) 1, ‖zakColVec M p hM hp f (j : ℤ) θ k‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [he_val k, zakColVec_apply]
  rw [hlhs, ← integral_finsetSum _ fun k _ ↦ hint k]

/-- Gabor–Zak inner product formula (`khachiaa.tex` equation (4)):
`⟪f, E_{m/M} T_{(r + nq)N} g⟫ =
  ∑_{j ∈ Fin M} (∫_0^1 (Z_g(j, θ) F(j, θ))_r e^{2πinθ} dθ) e^{2πimj/M}`. -/
theorem inner_gabor_eq_zakMatrixF {M N p q : ℕ} (hM : 0 < M) (hp : 0 < p)
    (hratio : N * q = p * M) (g f : lp (fun _ : ℤ ↦ ℂ) 2) (m : Fin M) (r : Fin q) (n : ℤ) :
    ⟪f, modulateOp M (m : ℤ) (translateOp N ((r : ℤ) + n * (q : ℤ)) g)⟫_ℂ =
      ∑ j : Fin M,
        (∫ θ in Set.Ico (0 : ℝ) 1,
          ((zakMatrixF M N p q hM hp g (j : ℤ) θ).mulVec
            (zakColVec M p hM hp f (j : ℤ) θ) r) * unitExp ((n : ℝ) * θ)) *
        unitExp (((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ)) := by
  have hpM_pos : 0 < p * M := mul_pos hp hM
  rw [zak_inner_eq (p * M) hpM_pos]
  let e : Fin M × Fin p ≃ Fin (p * M) :=
    { toFun := fun ⟨j, k⟩ ↦
        ⟨(j : ℕ) + (k : ℕ) * M, by
          have hj := j.isLt
          have hk : (k : ℕ) + 1 ≤ p := k.isLt
          have hmul : ((k : ℕ) + 1) * M ≤ p * M := Nat.mul_le_mul_right M hk
          linarith⟩
      invFun := fun s ↦
        ⟨⟨(s : ℕ) % M, Nat.mod_lt _ hM⟩,
          ⟨(s : ℕ) / M, (Nat.div_lt_iff_lt_mul hM).mpr (by simpa [Nat.mul_comm] using s.isLt)⟩⟩
      left_inv := fun ⟨j, k⟩ ↦ by
        ext
        · dsimp only
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
        · dsimp only
          rw [Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt j.isLt, zero_add]
      right_inv := fun s ↦ by
        ext
        dsimp only
        rw [Nat.mul_comm ((s : ℕ) / M) M]
        exact Nat.mod_add_div (s : ℕ) M }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hint_prod : ∀ k : Fin p,
      IntegrableOn (fun θ : ℝ ↦
        zakMatrixF M N p q hM hp g (j : ℤ) θ r k *
          zakColVec M p hM hp f (j : ℤ) θ k * unitExp ((n : ℝ) * θ))
        (Set.Ico (0 : ℝ) 1) volume := by
    intro k
    have h1 := memLp_lift_circleLp
      (zakSlice (p * M) hpM_pos g ((j : ℤ) + (k : ℤ) * (M : ℤ) - (r : ℤ) * (N : ℤ)))
    have h2 := memLp_lift_circleLp
      (zakSlice (p * M) hpM_pos f ((j : ℤ) + (k : ℤ) * (M : ℤ)))
    have h12 : IntegrableOn (fun θ : ℝ ↦
        zakMatrixF M N p q hM hp g (j : ℤ) θ r k * zakColVec M p hM hp f (j : ℤ) θ k)
        (Set.Ico (0 : ℝ) 1) volume := by
      refine (h1.integrable_mul h2.star).congr ?_
      filter_upwards [zakFun_ae_eq_zakSlice (p * M) hpM_pos g
        ((j : ℤ) + (k : ℤ) * (M : ℤ) - (r : ℤ) * (N : ℤ)),
        zakFun_ae_eq_zakSlice (p * M) hpM_pos f ((j : ℤ) + (k : ℤ) * (M : ℤ))] with θ hga hfa
      dsimp only [Pi.mul_apply, Pi.star_apply]
      simp only [zakMatrixF_apply, zakColVec_apply, hga, hfa]
    have hmeas : AEStronglyMeasurable (fun θ : ℝ ↦ unitExp ((n : ℝ) * θ))
        ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
      simp only [unitExp_def]; fun_prop
    have hbdd := h12.bdd_mul hmeas (c := 1) (ae_of_all _ fun θ ↦ (norm_unitExp _).le)
    refine hbdd.congr (ae_of_all _ fun θ ↦ ?_)
    dsimp only
    ring
  have hsum_int :
      ∑ k : Fin p, ∫ θ in Set.Ico (0 : ℝ) 1,
        zakFun (p * M) hpM_pos
          (modulateOp M (m : ℤ) (translateOp N ((r : ℤ) + n * (q : ℤ)) g))
          ((e (j, k) : ℕ) : ℤ) θ *
        star (zakFun (p * M) hpM_pos f ((e (j, k) : ℕ) : ℤ) θ) =
      ∑ k : Fin p, ∫ θ in Set.Ico (0 : ℝ) 1,
        (zakMatrixF M N p q hM hp g (j : ℤ) θ r k *
          zakColVec M p hM hp f (j : ℤ) θ k * unitExp ((n : ℝ) * θ)) *
        unitExp (((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine integral_congr_ae ?_
    have he_val : ((e (j, k) : ℕ) : ℤ) = (j : ℤ) + (k : ℤ) * (M : ℤ) := by
      simp [e]
    rw [he_val]
    filter_upwards [zakFun_modulateOp_translateOp_ae hM hp hratio g (m : ℤ) r n
      ((j : ℤ) + (k : ℤ) * (M : ℤ))] with θ hθ
    rw [hθ]
    have hexp_k : unitExp (((m : ℤ) : ℝ) * (((j : ℤ) + (k : ℤ) * (M : ℤ) : ℤ) : ℝ) / (M : ℝ)) =
        unitExp (((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ)) := by
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
      have hsplit : ((m : ℤ) : ℝ) * (((j : ℤ) + (k : ℤ) * (M : ℤ) : ℤ) : ℝ) / (M : ℝ) =
          ((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ) + (((m : ℤ) * (k : ℤ) : ℤ) : ℝ) := by
        push_cast
        field_simp [hM0]
      rw [hsplit, unitExp_add_int]
    rw [hexp_k]
    simp only [zakMatrixF_apply, zakColVec_apply]
    ring
  rw [hsum_int]
  simp_rw [integral_mul_const, ← Finset.sum_mul]
  congr 1
  rw [← integral_finsetSum _ fun k _ ↦ hint_prod k]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]

/-- Finite discrete Fourier transform Parseval identity on `Fin M`:
`∑_{m : Fin M} ‖∑_{j : Fin M} T j * e^{2πimj/M}‖^2 = M * ∑_{j : Fin M} ‖T j‖^2`. -/
theorem sum_fin_unitExp_inner_sq_eq {M : ℕ} (hM : 0 < M) (T : Fin M → ℂ) :
    ∑ m : Fin M, ‖∑ j : Fin M, T j * unitExp (((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ))‖ ^ 2 =
      (M : ℝ) * ∑ j : Fin M, ‖T j‖ ^ 2 := by
  have horth : ∀ j₁ j₂ : Fin M,
      ∑ m : Fin M,
        unitExp (((m : ℤ) : ℝ) * ((j₁ : ℤ) : ℝ) / (M : ℝ)) *
          star (unitExp (((m : ℤ) : ℝ) * ((j₂ : ℤ) : ℝ) / (M : ℝ))) =
        if j₁ = j₂ then (M : ℂ) else 0 := by
    intro j₁ j₂
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
    by_cases h12 : j₁ = j₂
    · subst h12
      simp only [↓reduceIte]
      have hterm : ∀ m : Fin M,
          unitExp (((m : ℤ) : ℝ) * ((j₁ : ℤ) : ℝ) / (M : ℝ)) *
            star (unitExp (((m : ℤ) : ℝ) * ((j₁ : ℤ) : ℝ) / (M : ℝ))) = 1 := by
        intro m
        rw [← unitExp_sub, sub_self, unitExp_zero]
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
    · simp only [h12, ↓reduceIte]
      let d : ℤ := (j₁ : ℤ) - (j₂ : ℤ)
      let ω : ℂ := unitExp ((d : ℝ) / (M : ℝ))
      have hω_ne : ω ≠ 1 := by
        intro hω1
        rw [unitExp_eq_one_iff_exists_int] at hω1
        obtain ⟨k, hk⟩ := hω1
        have hdk : (d : ℤ) = k * (M : ℤ) := by
          have : (d : ℝ) = (k : ℝ) * (M : ℝ) := (div_eq_iff hM0).mp hk
          exact_mod_cast this
        have hj₁_lt : (j₁ : ℤ) < (M : ℤ) := Nat.cast_lt.mpr j₁.isLt
        have hj₂_lt : (j₂ : ℤ) < (M : ℤ) := Nat.cast_lt.mpr j₂.isLt
        have hk0 : k = 0 := by nlinarith [Nat.cast_nonneg (α := ℤ) j₁, Nat.cast_nonneg (α := ℤ) j₂]
        have hd0 : d = 0 := by rw [hdk, hk0, zero_mul]
        exact h12 (Fin.ext (by omega))
      have hpow : ω ^ M = 1 := by
        dsimp only [ω]
        rw [unitExp_nsmul, mul_div_cancel₀ _ hM0, unitExp_int]
      have hgeom : ∑ m ∈ Finset.range M, ω ^ m = 0 := by
        have h := mul_geom_sum ω M
        rw [hpow, sub_self] at h
        exact mul_eq_zero.mp h |>.resolve_left (sub_ne_zero.mpr hω_ne)
      rw [← Fin.sum_univ_eq_sum_range] at hgeom
      refine Eq.trans ?_ hgeom
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← unitExp_sub]
      dsimp only [ω, d]
      rw [unitExp_nsmul]
      congr 1
      push_cast
      ring
  have hnorm_sq : ∀ m : Fin M,
      (‖∑ j : Fin M, T j * unitExp (((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ))‖ ^ 2 : ℂ) =
        ∑ j₁ : Fin M, ∑ j₂ : Fin M,
          (T j₁ * star (T j₂)) *
            (unitExp (((m : ℤ) : ℝ) * ((j₁ : ℤ) : ℝ) / (M : ℝ)) *
              star (unitExp (((m : ℤ) : ℝ) * ((j₂ : ℤ) : ℝ) / (M : ℝ)))) := by
    intro m
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    simp only [map_mul, Complex.star_def]
    ring
  have hcomplex : ((∑ m : Fin M,
      ‖∑ j : Fin M, T j * unitExp (((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ))‖ ^ 2 : ℝ) : ℂ) =
      (((M : ℝ) * ∑ j : Fin M, ‖T j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
    simp only [Complex.ofReal_pow]
    have h1 : (∑ m : Fin M,
        (‖∑ j : Fin M, T j * unitExp (((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ))‖ : ℂ) ^ 2) =
        ∑ m : Fin M, ∑ j₁ : Fin M, ∑ j₂ : Fin M,
          (T j₁ * star (T j₂)) *
            (unitExp (((m : ℤ) : ℝ) * ((j₁ : ℤ) : ℝ) / (M : ℝ)) *
              star (unitExp (((m : ℤ) : ℝ) * ((j₂ : ℤ) : ℝ) / (M : ℝ)))) :=
      Finset.sum_congr rfl fun m _ ↦ by simpa only [Complex.ofReal_pow] using hnorm_sq m
    rw [h1, Finset.sum_comm]
    have h2 : (∑ j₁ : Fin M, ∑ m : Fin M, ∑ j₂ : Fin M,
        (T j₁ * star (T j₂)) *
          (unitExp (((m : ℤ) : ℝ) * ((j₁ : ℤ) : ℝ) / (M : ℝ)) *
            star (unitExp (((m : ℤ) : ℝ) * ((j₂ : ℤ) : ℝ) / (M : ℝ))))) =
        ∑ j₁ : Fin M, ∑ j₂ : Fin M, (T j₁ * star (T j₂)) *
          ∑ m : Fin M,
            unitExp (((m : ℤ) : ℝ) * ((j₁ : ℤ) : ℝ) / (M : ℝ)) *
              star (unitExp (((m : ℤ) : ℝ) * ((j₂ : ℤ) : ℝ) / (M : ℝ))) := by
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [← Finset.mul_sum]
    rw [h2]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_eq_single j₁]
    · rw [horth j₁ j₁]
      simp only [↓reduceIte, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
      exact mul_comm _ _
    · intro j₂ _ hne
      rw [horth j₁ j₂]
      simp [Ne.symm hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ j₁))
  exact Complex.ofReal_injective hcomplex

/-- **Lemma 11** (`khachiaa.tex` Lemma 11 / `\label{lem2.4}`): For `g : Fin L → ℓ²(ℤ)` and
`f ∈ ℓ²(ℤ)`, `f` is orthogonal to the multi-window Gabor system `𝒢(g, L, M, N)` if and only if
for all `j ∈ Fin M` and a.e. `θ ∈ [0, 1)`, `Z_g(j, θ) F(j, θ) = 0`. -/
theorem orthogonal_gaborSystemAmbient_iff {L M N p q : ℕ} (hM : 0 < M) (hp : 0 < p) (hq : 0 < q)
    (hratio : N * q = p * M) (g : Fin L → lp (fun _ : ℤ ↦ ℂ) 2) (f : lp (fun _ : ℤ ↦ ℂ) 2) :
    (∀ (m : Fin M) (n : ℤ) (l : Fin L), ⟪gaborSystemAmbient g M N (m, n, l), f⟫_ℂ = 0) ↔
      ∀ j : Fin M, ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
        (zakMatrixG M N p q hM hp g (j : ℤ) θ).mulVec
          (zakColVec M p hM hp f (j : ℤ) θ) = 0 := by
  have hinner_iff :
      (∀ (m : Fin M) (n : ℤ) (l : Fin L), ⟪gaborSystemAmbient g M N (m, n, l), f⟫_ℂ = 0) ↔
      ∀ (l : Fin L) (r : Fin q) (n : ℤ) (m : Fin M),
        ⟪f, modulateOp M (m : ℤ) (translateOp N ((r : ℤ) + n * (q : ℤ)) (g l))⟫_ℂ = 0 := by
    refine ⟨fun h l r n m ↦ ?_, fun h m n l ↦ ?_⟩
    · have h0 := h m ((r : ℤ) + n * (q : ℤ)) l
      rw [gaborSystemAmbient_apply] at h0
      rw [← inner_conj_symm, h0, map_zero]
    · have hq0 : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
      have hqpos : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq
      let r : Fin q := ⟨(n % (q : ℤ)).toNat, by
        have h1 := Int.emod_lt_of_pos n hqpos
        have h2 := Int.emod_nonneg n hq0
        omega⟩
      let n₀ : ℤ := n / (q : ℤ)
      have hn : n = (r : ℤ) + n₀ * (q : ℤ) := by
        have hrem : ((n % (q : ℤ)).toNat : ℤ) = n % (q : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg n hq0)
        dsimp only [r, n₀]
        rw [hrem, mul_comm (n / (q : ℤ)) (q : ℤ)]
        exact (Int.emod_add_mul_ediv n (q : ℤ)).symm
      rw [hn, gaborSystemAmbient_apply, ← inner_conj_symm, h l r n₀ m, map_zero]
  rw [hinner_iff]
  simp_rw [inner_gabor_eq_zakMatrixF hM hp hratio]
  have hdft_iff :
      (∀ (l : Fin L) (r : Fin q) (n : ℤ) (m : Fin M),
        ∑ j : Fin M,
          (∫ θ in Set.Ico (0 : ℝ) 1,
            ((zakMatrixF M N p q hM hp (g l) (j : ℤ) θ).mulVec
              (zakColVec M p hM hp f (j : ℤ) θ) r) * unitExp ((n : ℝ) * θ)) *
          unitExp (((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ)) = 0) ↔
      ∀ (l : Fin L) (r : Fin q) (j : Fin M) (n : ℤ),
        ∫ θ in Set.Ico (0 : ℝ) 1,
          ((zakMatrixF M N p q hM hp (g l) (j : ℤ) θ).mulVec
            (zakColVec M p hM hp f (j : ℤ) θ) r) * unitExp ((n : ℝ) * θ) = 0 := by
    refine ⟨fun h l r j n ↦ ?_,
      fun h l r n m ↦ Finset.sum_eq_zero fun j _ ↦ by rw [h l r j n, zero_mul]⟩
    have hsum_sq := sum_fin_unitExp_inner_sq_eq hM (fun j' : Fin M ↦
      ∫ θ in Set.Ico (0 : ℝ) 1,
        ((zakMatrixF M N p q hM hp (g l) (j' : ℤ) θ).mulVec
          (zakColVec M p hM hp f (j' : ℤ) θ) r) * unitExp ((n : ℝ) * θ))
    have h0 := h l r n
    simp_rw [h0] at hsum_sq
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at hsum_sq
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hzero_sum : ∑ j' : Fin M,
        ‖∫ θ in Set.Ico (0 : ℝ) 1,
          ((zakMatrixF M N p q hM hp (g l) (j' : ℤ) θ).mulVec
            (zakColVec M p hM hp f (j' : ℤ) θ) r) * unitExp ((n : ℝ) * θ)‖ ^ 2 = 0 := by
      nlinarith
    have hj := Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _) |>.mp hzero_sum
      j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
  rw [hdft_iff]
  refine ⟨fun h j ↦ ?_, fun h l r j n ↦ ?_⟩
  · have hcomp : ∀ (l : Fin L) (r : Fin q),
        ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
          (zakMatrixF M N p q hM hp (g l) (j : ℤ) θ).mulVec
            (zakColVec M p hM hp f (j : ℤ) θ) r = 0 := by
      intro l r
      let ψ : ℝ → ℂ := fun θ ↦
        (zakMatrixF M N p q hM hp (g l) (j : ℤ) θ).mulVec
          (zakColVec M p hM hp f (j : ℤ) θ) r
      have hpM_pos : 0 < p * M := mul_pos hp hM
      have hψ_int : IntegrableOn ψ (Set.Ico (0 : ℝ) 1) volume := by
        change Integrable (fun θ : ℝ ↦ ∑ k : Fin p,
          zakMatrixF M N p q hM hp (g l) (j : ℤ) θ r k *
            zakColVec M p hM hp f (j : ℤ) θ k)
          ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))
        refine integrable_finsetSum _ fun k _ ↦ ?_
        have h1 := memLp_lift_circleLp
          (zakSlice (p * M) hpM_pos (g l) ((j : ℤ) + (k : ℤ) * (M : ℤ) - (r : ℤ) * (N : ℤ)))
        have h2 := memLp_lift_circleLp
          (zakSlice (p * M) hpM_pos f ((j : ℤ) + (k : ℤ) * (M : ℤ)))
        refine (h1.integrable_mul h2.star).congr ?_
        filter_upwards [zakFun_ae_eq_zakSlice (p * M) hpM_pos (g l)
          ((j : ℤ) + (k : ℤ) * (M : ℤ) - (r : ℤ) * (N : ℤ)),
          zakFun_ae_eq_zakSlice (p * M) hpM_pos f ((j : ℤ) + (k : ℤ) * (M : ℤ))] with θ hga hfa
        dsimp only [Pi.mul_apply, Pi.star_apply]
        simp only [zakMatrixF_apply, zakColVec_apply, hga, hfa]
      have hψ_meas : Measurable ψ := by
        change Measurable fun θ : ℝ ↦ ∑ k : Fin p,
          zakMatrixF M N p q hM hp (g l) (j : ℤ) θ r k * zakColVec M p hM hp f (j : ℤ) θ k
        refine Finset.measurable_sum _ fun k _ ↦ ?_
        exact (measurable_zakFun (p * M) hpM_pos (g l) _).mul
          (continuous_star.measurable.comp (measurable_zakFun (p * M) hpM_pos f _))
      have hlift_int : Integrable (liftIcoToCircle ψ) unitCircleHaar := by
        rw [Integrable]
        refine ⟨(measurable_liftIcoToCircle hψ_meas).aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral, lintegral_unitCircleHaar_eq_lintegral_Ico]
        have hcongr : (fun θ : ℝ ↦ ‖liftIcoToCircle ψ (θ : UnitCircle)‖ₑ) =ᵐ[
            (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)] fun θ : ℝ ↦ ‖ψ θ‖ₑ := by
          filter_upwards [ae_restrict_mem measurableSet_Ico] with θ hθ
          rw [liftIcoToCircle_coe hθ]
        rw [lintegral_congr_ae hcongr]
        exact hψ_int.2
      have hlift_coeff :
          ∀ n : ℤ, @fourierCoeff 1 ⟨zero_lt_one⟩ ℂ _ _ (liftIcoToCircle ψ) n = 0 := by
        intro n
        rw [fourierCoeff, integral_unitCircleHaar_eq_integral_Ico]
        have hcongr : (fun θ : ℝ ↦ (_root_.fourier (T := 1) (-n) (θ : UnitCircle) : ℂ) •
            liftIcoToCircle ψ (θ : UnitCircle)) =ᵐ[
            (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)]
            fun θ : ℝ ↦ ψ θ * unitExp (((-n : ℤ) : ℝ) * θ) := by
          filter_upwards [ae_restrict_mem measurableSet_Ico] with θ hθ
          rw [liftIcoToCircle_coe hθ, fourier_one_coe_eq_unitExp, smul_eq_mul, mul_comm]
        rw [integral_congr_ae hcongr]
        exact h l r j (-n)
      have hae0 := integrable_ae_eq_zero_of_forall_fourierCoeff_eq_zero hlift_int hlift_coeff
      have hPm : MeasurableSet {t : UnitCircle | liftIcoToCircle ψ t = 0} :=
        measurableSet_eq_fun (measurable_liftIcoToCircle hψ_meas) measurable_const
      filter_upwards [ae_restrict_Ico_of_ae_unitCircleHaar hPm hae0,
        ae_restrict_mem measurableSet_Ico] with θ h1 h2
      simpa [liftIcoToCircle_coe h2] using h1
    have hcomp_l : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
        ∀ (l : Fin L) (r : Fin q),
          (zakMatrixF M N p q hM hp (g l) (j : ℤ) θ).mulVec
            (zakColVec M p hM hp f (j : ℤ) θ) r = 0 :=
      ae_all_iff.mpr fun l ↦ ae_all_iff.mpr (hcomp l)
    filter_upwards [hcomp_l] with θ hθ
    ext ⟨l, r⟩
    exact hθ l r
  · refine integral_eq_zero_of_ae ?_
    filter_upwards [h j] with θ hθ
    have hlr := congrFun hθ (l, r)
    simp only [zakMatrixG_apply, zakMatrixF_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
      at hlr ⊢
    rw [hlr, zero_mul]

/-! ### Bounded-Zak dense subspace `Δ` and Lemma 12 (`khachiaa.tex` Lemma 12 / `\label{lem3.7}`) -/

/-- `isBoundedZak f` expresses that `z_{pM} f (s, ·)` belongs to `L^∞([0, 1))` for all
`s ∈ Fin (p * M)` (representing the dense subspace `Δ` in `khachiaa.tex` Lemma 12 /
`\label{lem3.7}`). -/
@[expose] def isBoundedZak (M p : ℕ) (hM : 0 < M) (hp : 0 < p) (f : lp (fun _ : ℤ ↦ ℂ) 2) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Fin (p * M)),
    ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
      ‖zakFun (p * M) (mul_pos hp hM) f (s : ℤ) θ‖ ≤ C

/-- Every finitely supported sequence `finsetToLp s c` has bounded Zak slices. -/
theorem isBoundedZak_finsetToLp (M p : ℕ) (hM : 0 < M) (hp : 0 < p)
    (s : Finset ℤ) (c : ℤ → ℂ) :
    isBoundedZak M p hM hp (finsetToLp s c) := by
  have hpM_pos : 0 < p * M := mul_pos hp hM
  let K : ℤ := ((p * M : ℕ) : ℤ)
  have hK0 : K ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpM_pos)
  refine ⟨∑ m ∈ s, ‖c m‖, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
    fun r₀ ↦ ae_of_all _ fun θ ↦ ?_⟩
  let s₀ : Finset ℤ := s.image (fun m ↦ (m - (r₀ : ℤ)) / K)
  have hvanish : ∀ k : ℤ, k ∉ s₀ → finsetToLp s c ((r₀ : ℤ) + k * K) = 0 := by
    intro k hk
    rw [finsetToLp_apply]
    split_ifs with hmem
    · exfalso
      apply hk
      rw [Finset.mem_image]
      refine ⟨(r₀ : ℤ) + k * K, hmem, ?_⟩
      have hid : ((r₀ : ℤ) + k * K - (r₀ : ℤ)) = k * K := by ring
      rw [hid, Int.mul_ediv_cancel _ hK0]
    · rfl
  have hsum : Summable (fun k : ℤ ↦ finsetToLp s c ((r₀ : ℤ) + k * K)) :=
    summable_of_ne_finset_zero (s := s₀) fun k hk ↦ hvanish k hk
  rw [zakFun_eq_tsum_of_summable (p * M) hpM_pos _ _ hsum θ,
    tsum_eq_sum (s := s₀) fun k hk ↦ by rw [hvanish k hk, zero_mul]]
  calc ‖∑ k ∈ s₀, finsetToLp s c ((r₀ : ℤ) + k * K) * unitExp ((k : ℝ) * θ)‖
      ≤ ∑ k ∈ s₀, ‖finsetToLp s c ((r₀ : ℤ) + k * K) * unitExp ((k : ℝ) * θ)‖ := norm_sum_le _ _
    _ = ∑ k ∈ s₀, ‖finsetToLp s c ((r₀ : ℤ) + k * K)‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_mul, norm_unitExp, mul_one]
    _ = ∑ k ∈ s₀.filter (fun k : ℤ ↦ (r₀ : ℤ) + k * K ∈ s), ‖c ((r₀ : ℤ) + k * K)‖ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [finsetToLp_apply]
        split_ifs <;> simp
    _ = ∑ m ∈ (s₀.filter (fun k : ℤ ↦ (r₀ : ℤ) + k * K ∈ s)).image
          (fun k : ℤ ↦ (r₀ : ℤ) + k * K), ‖c m‖ := by
        symm
        refine Finset.sum_image fun k₁ _ k₂ _ heq ↦ ?_
        exact mul_right_cancel₀ hK0 (add_left_cancel heq)
    _ ≤ ∑ m ∈ s, ‖c m‖ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ norm_nonneg _)
        intro m hm
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        exact (Finset.mem_filter.mp hk).2

/-- The subspace `{f : ℓ²(𝕊) | isBoundedZak f}` is norm-dense in `ℓ²(𝕊)`. -/
theorem dense_isBoundedZak_l2Subspace (M p : ℕ) (hM : 0 < M) (hp : 0 < p) (S : Set ℤ) :
    Dense {f : l2Subspace S | isBoundedZak M p hM hp f.1} := by
  classical
  rw [Metric.dense_iff]
  intro f ε hε
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hsum : Summable (fun n : ℤ ↦ ‖f.1 n‖ ^ 2) := by
    have hs := (lp.memℓp f.1).summable (by rw [h2]; positivity)
    rw [h2] at hs
    simpa [Real.rpow_two] using hs
  have hlt0 : (∑' n : ℤ, ‖f.1 n‖ ^ 2) - ε ^ 2 / 2 < ∑' n : ℤ, ‖f.1 n‖ ^ 2 :=
    sub_lt_self _ (by positivity)
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hsum.hasSum).1 _ hlt0)
  have hs₀_self : (∑' n : ℤ, ‖f.1 n‖ ^ 2) - ∑ n ∈ s₀, ‖f.1 n‖ ^ 2 ≤ ε ^ 2 / 2 := by
    linarith [hs₀ s₀ le_rfl]
  let s : Finset ℤ := s₀.filter (fun n ↦ n ∈ S)
  let g₀ : lp (fun _ : ℤ ↦ ℂ) 2 := finsetToLp s (fun n ↦ f.1 n)
  have hg₀_mem : g₀ ∈ l2Subspace S :=
    finsetToLp_mem_l2Subspace (fun n hn ↦ (Finset.mem_filter.mp hn).2) _
  let g : l2Subspace S := ⟨g₀, hg₀_mem⟩
  refine ⟨g, ?_, isBoundedZak_finsetToLp M p hM hp s _⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hnorm_sq : ‖g - f‖ ^ 2 ≤ ε ^ 2 / 2 := by
    change ‖g₀ - f.1‖ ^ 2 ≤ ε ^ 2 / 2
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (g₀ - f.1)
    rw [h2] at hn
    simp only [Real.rpow_two] at hn
    rw [hn]
    have hdiff_sum : Summable (fun n : ℤ ↦ ‖(g₀ - f.1) n‖ ^ 2) := by
      have hs := (lp.memℓp (g₀ - f.1)).summable (by rw [h2]; positivity)
      rw [h2] at hs
      simpa [Real.rpow_two] using hs
    have hvan : ∀ n ∈ s₀, ‖(g₀ - f.1) n‖ ^ 2 = 0 := by
      intro n hn
      simp only [lp.coeFn_sub, Pi.sub_apply, g₀, finsetToLp_apply]
      by_cases hnS : n ∈ S
      · have hns : n ∈ s := Finset.mem_filter.mpr ⟨hn, hnS⟩
        simp [hns]
      · have hns : n ∉ s := fun h ↦ hnS (Finset.mem_filter.mp h).2
        have hfn : f.1 n = 0 := f.2 n hnS
        simp [hns, hfn]
    have hle : ∀ n : ℤ, ‖(g₀ - f.1) n‖ ^ 2 ≤ if n ∈ s₀ then 0 else ‖f.1 n‖ ^ 2 := by
      intro n
      by_cases hn : n ∈ s₀
      · simp only [hn, ↓reduceIte]
        exact (hvan n hn).le
      · simp only [hn, ↓reduceIte, lp.coeFn_sub, Pi.sub_apply, g₀, finsetToLp_apply]
        have hns : n ∉ s := fun h ↦ hn (Finset.mem_filter.mp h).1
        simp [hns]
    have hfin_sum : (∑' n : ℤ, if n ∈ s₀ then (0 : ℝ) else ‖f.1 n‖ ^ 2) =
        ∑' n : ℤ, ‖f.1 n‖ ^ 2 - ∑ n ∈ s₀, ‖f.1 n‖ ^ 2 := by
      have hsplit := hsum.sum_add_tsum_compl (s := s₀)
      have hcompl : (∑' x : ↑(s₀ : Set ℤ)ᶜ, ‖f.1 x.1‖ ^ 2) =
          ∑' n : ℤ, if n ∈ s₀ then (0 : ℝ) else ‖f.1 n‖ ^ 2 := by
        rw [← tsum_subtype_eq_of_support_subset (s := (s₀ : Set ℤ)ᶜ)]
        · refine tsum_congr fun x ↦ ?_
          have hx : x.1 ∉ s₀ := x.2
          simp [hx]
        · intro n hn
          simp only [Function.mem_support, ne_eq, ite_eq_left_iff, not_forall] at hn
          exact hn.1
      linarith [hsplit, hcompl]
    calc ∑' n : ℤ, ‖(g₀ - f.1) n‖ ^ 2
        ≤ ∑' n : ℤ, if n ∈ s₀ then (0 : ℝ) else ‖f.1 n‖ ^ 2 :=
          hdiff_sum.tsum_le_tsum hle (hsum.indicator (s₀ : Set ℤ)ᶜ |>.congr fun n ↦ by
            by_cases hn : n ∈ s₀ <;> simp [hn])
      _ = ∑' n : ℤ, ‖f.1 n‖ ^ 2 - ∑ n ∈ s₀, ‖f.1 n‖ ^ 2 := hfin_sum
      _ ≤ ε ^ 2 / 2 := hs₀_self
  have hlt : ‖g - f‖ ^ 2 < ε ^ 2 := by nlinarith
  nlinarith [norm_nonneg (g - f)]

/-- Plancherel identity for Gabor coefficients on `Δ` (`khachiaa.tex` equation (5)):
For `g : Fin L → ℓ²(ℤ)` and `f ∈ ℓ²(ℤ)` with `isBoundedZak f`,
`∑_{i : Fin M × ℤ × Fin L} ‖⟪g_i, f⟫‖^2 =
  M * ∑_{l : Fin L} ∑_{j : Fin M} ∫_0^1 ‖Z_{g_l}(j, θ) F(j, θ)‖^2 dθ`. -/
theorem tsum_gabor_norm_sq_eq_zak {L M N p q : ℕ} (hM : 0 < M) (hp : 0 < p) (hq : 0 < q)
    (hratio : N * q = p * M) (g : Fin L → lp (fun _ : ℤ ↦ ℂ) 2) (f : lp (fun _ : ℤ ↦ ℂ) 2)
    (hf : isBoundedZak M p hM hp f) :
    Summable (fun i : Fin M × ℤ × Fin L ↦ ‖⟪gaborSystemAmbient g M N i, f⟫_ℂ‖ ^ 2) ∧
      (∑' i : Fin M × ℤ × Fin L, ‖⟪gaborSystemAmbient g M N i, f⟫_ℂ‖ ^ 2) =
        (M : ℝ) * ∑ l : Fin L, ∑ j : Fin M,
          ∫ θ in Set.Ico (0 : ℝ) 1,
            ∑ r : Fin q, ‖(zakMatrixF M N p q hM hp (g l) (j : ℤ) θ).mulVec
              (zakColVec M p hM hp f (j : ℤ) θ) r‖ ^ 2 := by
  have hpM_pos : 0 < p * M := mul_pos hp hM
  obtain ⟨Cf, hCf_nn, hCf⟩ := hf
  have hL2_entry : ∀ (l : Fin L) (r : Fin q) (j : Fin M),
      MemLp (fun θ : ℝ ↦ (zakMatrixF M N p q hM hp (g l) (j : ℤ) θ).mulVec
        (zakColVec M p hM hp f (j : ℤ) θ) r) 2
        ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
    intro l r j
    change MemLp (fun θ : ℝ ↦ ∑ k : Fin p,
      zakMatrixF M N p q hM hp (g l) (j : ℤ) θ r k *
        zakColVec M p hM hp f (j : ℤ) θ k) 2
      ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))
    refine Finset.induction_on Finset.univ (by simp) fun k s _ ih ↦ ?_
    simp_rw [Finset.sum_insert ‹k ∉ s›]
    refine MemLp.add ?_ ih
    have hg_mem := memLp_lift_circleLp
      (zakSlice (p * M) hpM_pos (g l) ((j : ℤ) + (k : ℤ) * (M : ℤ) - (r : ℤ) * (N : ℤ)))
    have hg_fun : MemLp (fun θ : ℝ ↦ zakMatrixF M N p q hM hp (g l) (j : ℤ) θ r k) 2
        ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
      refine hg_mem.ae_eq ?_
      filter_upwards [zakFun_ae_eq_zakSlice (p * M) hpM_pos (g l)
        ((j : ℤ) + (k : ℤ) * (M : ℤ) - (r : ℤ) * (N : ℤ))] with θ hθ
      simp only [zakMatrixF_apply, hθ]
    let sIdx : Fin (p * M) :=
      ⟨(j : ℕ) + (k : ℕ) * M, by
        have hj := j.isLt
        have hk : (k : ℕ) + 1 ≤ p := k.isLt
        have hmul : ((k : ℕ) + 1) * M ≤ p * M := Nat.mul_le_mul_right M hk
        linarith⟩
    have hprod_meas : AEStronglyMeasurable (fun θ : ℝ ↦
        zakMatrixF M N p q hM hp (g l) (j : ℤ) θ r k *
          zakColVec M p hM hp f (j : ℤ) θ k)
        ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) :=
      ((measurable_zakFun (p * M) hpM_pos (g l) _).mul
        (continuous_star.measurable.comp
          (measurable_zakFun (p * M) hpM_pos f _))).aestronglyMeasurable
    have hprod_bdd : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
        ‖zakMatrixF M N p q hM hp (g l) (j : ℤ) θ r k *
          zakColVec M p hM hp f (j : ℤ) θ k‖ ≤
        ‖(Cf : ℂ) * zakMatrixF M N p q hM hp (g l) (j : ℤ) θ r k‖ := by
      filter_upwards [hCf sIdx] with θ hθ
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hCf_nn, mul_comm Cf]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [zakColVec_apply, norm_star]
      exact hθ
    exact (hg_fun.const_mul (Cf : ℂ)).mono hprod_meas hprod_bdd
  have hparseval_n : ∀ (l : Fin L) (r : Fin q) (j : Fin M),
      Summable (fun n : ℤ ↦
        ‖∫ θ in Set.Ico (0 : ℝ) 1,
          ((zakMatrixF M N p q hM hp (g l) (j : ℤ) θ).mulVec
            (zakColVec M p hM hp f (j : ℤ) θ) r) * unitExp ((n : ℝ) * θ)‖ ^ 2) ∧
      (∑' n : ℤ,
        ‖∫ θ in Set.Ico (0 : ℝ) 1,
          ((zakMatrixF M N p q hM hp (g l) (j : ℤ) θ).mulVec
            (zakColVec M p hM hp f (j : ℤ) θ) r) * unitExp ((n : ℝ) * θ)‖ ^ 2) =
      ∫ θ in Set.Ico (0 : ℝ) 1,
        ‖(zakMatrixF M N p q hM hp (g l) (j : ℤ) θ).mulVec
          (zakColVec M p hM hp f (j : ℤ) θ) r‖ ^ 2 := by
    intro l r j
    let φ : ℝ → ℂ := fun θ ↦
      (zakMatrixF M N p q hM hp (g l) (j : ℤ) θ).mulVec
        (zakColVec M p hM hp f (j : ℤ) θ) r
    have hφ_meas : Measurable φ := by
      change Measurable fun θ : ℝ ↦ ∑ k : Fin p,
        zakMatrixF M N p q hM hp (g l) (j : ℤ) θ r k * zakColVec M p hM hp f (j : ℤ) θ k
      refine Finset.measurable_sum _ fun k _ ↦ ?_
      exact (measurable_zakFun (p * M) hpM_pos (g l) _).mul
        (continuous_star.measurable.comp (measurable_zakFun (p * M) hpM_pos f _))
    have hlift_mem := memLp_liftIcoToCircle_of_memLp hφ_meas (hL2_entry l r j)
    let Φ : Lp ℂ 2 unitCircleHaar := hlift_mem.toLp (liftIcoToCircle φ)
    have hΦ_ae : (Φ : UnitCircle → ℂ) =ᵐ[unitCircleHaar] liftIcoToCircle φ :=
      MemLp.coeFn_toLp hlift_mem
    have hcoeff_eq : ∀ n : ℤ,
        ‖∫ θ in Set.Ico (0 : ℝ) 1, φ θ * unitExp ((n : ℝ) * θ)‖ ^ 2 =
          ‖circleFourierBasis.repr Φ (-n)‖ ^ 2 := by
      intro n
      congr 2
      rw [circleFourierBasis_repr,
        @fourierCoeff_congr_ae 1 ⟨zero_lt_one⟩ ℂ _ _ _ _ hΦ_ae,
        fourierCoeff, integral_unitCircleHaar_eq_integral_Ico]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with θ hθ
      rw [liftIcoToCircle_coe hθ, neg_neg, fourier_one_coe_eq_unitExp, smul_eq_mul, mul_comm]
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hsum_repr : Summable (fun n : ℤ ↦ ‖circleFourierBasis.repr Φ n‖ ^ 2) := by
      have hs := (lp.memℓp (circleFourierBasis.repr Φ)).summable (by rw [h2]; positivity)
      rw [h2] at hs
      simpa [Real.rpow_two] using hs
    have hfn_eq : (fun n : ℤ ↦ ‖∫ θ in Set.Ico (0 : ℝ) 1, φ θ * unitExp ((n : ℝ) * θ)‖ ^ 2) =
        fun n : ℤ ↦ ‖circleFourierBasis.repr Φ (-n)‖ ^ 2 := funext hcoeff_eq
    have hsum_neg : Summable (fun n : ℤ ↦
        ‖∫ θ in Set.Ico (0 : ℝ) 1, φ θ * unitExp ((n : ℝ) * θ)‖ ^ 2) := by
      rw [hfn_eq]
      exact hsum_repr.comp_injective neg_injective
    refine ⟨hsum_neg, ?_⟩
    rw [hfn_eq]
    have hneg_tsum : (∑' n : ℤ, ‖circleFourierBasis.repr Φ (-n)‖ ^ 2) =
        ∑' k : ℤ, ‖circleFourierBasis.repr Φ k‖ ^ 2 :=
      (Equiv.neg ℤ).tsum_eq (fun k : ℤ ↦ ‖circleFourierBasis.repr Φ k‖ ^ 2)
    rw [hneg_tsum]
    have hnorm_repr : (∑' k : ℤ, ‖circleFourierBasis.repr Φ k‖ ^ 2) = ‖Φ‖ ^ 2 := by
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (circleFourierBasis.repr Φ)
      rw [h2] at hn
      simp only [LinearIsometryEquiv.norm_map, Real.rpow_two] at hn
      exact hn.symm
    rw [hnorm_repr, ← integral_norm_sq_lift_circleLp Φ]
    refine integral_congr_ae ?_
    have hPm : MeasurableSet {t : UnitCircle | (Φ : UnitCircle → ℂ) t = liftIcoToCircle φ t} :=
      measurableSet_eq_fun (Lp.stronglyMeasurable Φ).measurable
        (measurable_liftIcoToCircle hφ_meas)
    filter_upwards [ae_restrict_Ico_of_ae_unitCircleHaar hPm hΦ_ae,
      ae_restrict_mem measurableSet_Ico] with θ h1 h2'
    rw [h1, liftIcoToCircle_coe h2']
  have hq0 : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hqpos : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq
  let eIdx : Fin M × ℤ × Fin L ≃ (Fin L × Fin q) × ℤ × Fin M :=
    { toFun := fun ⟨m, n', l⟩ ↦
        ⟨⟨l, ⟨(n' % (q : ℤ)).toNat, by
            have h1 := Int.emod_lt_of_pos n' hqpos
            have h2 := Int.emod_nonneg n' hq0
            omega⟩⟩,
          n' / (q : ℤ), m⟩
      invFun := fun ⟨⟨l, r⟩, n, m⟩ ↦ ⟨m, (r : ℤ) + n * (q : ℤ), l⟩
      left_inv := fun ⟨m, n', l⟩ ↦ by
        ext
        · rfl
        · dsimp only
          have hrem : ((n' % (q : ℤ)).toNat : ℤ) = n' % (q : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg n' hq0)
          rw [hrem, mul_comm (n' / (q : ℤ)) (q : ℤ)]
          exact Int.emod_add_mul_ediv n' (q : ℤ)
        · rfl
      right_inv := fun ⟨⟨l, r⟩, n, m⟩ ↦ by
        ext
        · rfl
        · dsimp only
          have hr_lt : (r : ℤ) < (q : ℤ) := Nat.cast_lt.mpr r.isLt
          have hr_nn : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg _
          rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt hr_nn hr_lt, Int.toNat_natCast]
        · dsimp only
          have hr_lt : (r : ℤ) < (q : ℤ) := Nat.cast_lt.mpr r.isLt
          have hr_nn : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg _
          rw [Int.add_mul_ediv_right _ _ hq0, Int.ediv_eq_zero_of_lt hr_nn hr_lt, zero_add]
        · rfl }
  have hterm_eq : ∀ (l : Fin L) (r : Fin q) (n : ℤ) (m : Fin M),
      ‖⟪gaborSystemAmbient g M N (eIdx.symm ((l, r), n, m)), f⟫_ℂ‖ ^ 2 =
        ‖∑ j : Fin M,
          (∫ θ in Set.Ico (0 : ℝ) 1,
            ((zakMatrixF M N p q hM hp (g l) (j : ℤ) θ).mulVec
              (zakColVec M p hM hp f (j : ℤ) θ) r) * unitExp ((n : ℝ) * θ)) *
          unitExp (((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ))‖ ^ 2 := by
    intro l r n m
    dsimp only [eIdx, Equiv.coe_fn_symm_mk]
    rw [gaborSystemAmbient_apply, ← inner_conj_symm, RCLike.norm_conj,
      inner_gabor_eq_zakMatrixF hM hp hratio]
  have hsum_inner : ∀ (l : Fin L) (r : Fin q),
      Summable (fun p' : ℤ × Fin M ↦
        ‖⟪gaborSystemAmbient g M N (eIdx.symm ((l, r), p')), f⟫_ℂ‖ ^ 2) := by
    intro l r
    rw [summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)]
    refine ⟨fun n ↦ (hasSum_fintype _).summable, ?_⟩
    have hsum_m : ∀ n : ℤ,
        (∑ m : Fin M, ‖⟪gaborSystemAmbient g M N (eIdx.symm ((l, r), n, m)), f⟫_ℂ‖ ^ 2) =
          (M : ℝ) * ∑ j : Fin M,
            ‖∫ θ in Set.Ico (0 : ℝ) 1,
              ((zakMatrixF M N p q hM hp (g l) (j : ℤ) θ).mulVec
                (zakColVec M p hM hp f (j : ℤ) θ) r) * unitExp ((n : ℝ) * θ)‖ ^ 2 := by
      intro n
      have h1 : (∑ m : Fin M, ‖⟪gaborSystemAmbient g M N (eIdx.symm ((l, r), n, m)), f⟫_ℂ‖ ^ 2) =
          ∑ m : Fin M, ‖∑ j : Fin M,
            (∫ θ in Set.Ico (0 : ℝ) 1,
              ((zakMatrixF M N p q hM hp (g l) (j : ℤ) θ).mulVec
                (zakColVec M p hM hp f (j : ℤ) θ) r) * unitExp ((n : ℝ) * θ)) *
            unitExp (((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ))‖ ^ 2 :=
        Finset.sum_congr rfl fun m _ ↦ hterm_eq l r n m
      rw [h1]
      exact sum_fin_unitExp_inner_sq_eq hM _
    have hsum_fn : (fun n : ℤ ↦
        ∑ m : Fin M, ‖⟪gaborSystemAmbient g M N (eIdx.symm ((l, r), n, m)), f⟫_ℂ‖ ^ 2) =
        fun n : ℤ ↦ (M : ℝ) * ∑ j : Fin M,
          ‖∫ θ in Set.Ico (0 : ℝ) 1,
            ((zakMatrixF M N p q hM hp (g l) (j : ℤ) θ).mulVec
              (zakColVec M p hM hp f (j : ℤ) θ) r) * unitExp ((n : ℝ) * θ)‖ ^ 2 :=
      funext hsum_m
    simp_rw [tsum_fintype]
    rw [hsum_fn]
    exact (summable_sum fun j _ ↦ (hparseval_n l r j).1).mul_left (M : ℝ)
  have hsum_all_prod : Summable (fun q' : (Fin L × Fin q) × ℤ × Fin M ↦
      ‖⟪gaborSystemAmbient g M N (eIdx.symm q'), f⟫_ℂ‖ ^ 2) :=
    summable_prod_of_nonneg (fun _ ↦ sq_nonneg _) |>.mpr
      ⟨fun ⟨l, r⟩ ↦ hsum_inner l r, (hasSum_fintype _).summable⟩
  have hsum_orig : Summable (fun i : Fin M × ℤ × Fin L ↦
      ‖⟪gaborSystemAmbient g M N i, f⟫_ℂ‖ ^ 2) :=
    (eIdx.symm.summable_iff
      (f := fun i : Fin M × ℤ × Fin L ↦ ‖⟪gaborSystemAmbient g M N i, f⟫_ℂ‖ ^ 2)).mp hsum_all_prod
  refine ⟨hsum_orig, ?_⟩
  rw [← eIdx.symm.tsum_eq, hsum_all_prod.tsum_prod, tsum_fintype]
  have hlr_eval : ∀ lr : Fin L × Fin q,
      (∑' p' : ℤ × Fin M, ‖⟪gaborSystemAmbient g M N (eIdx.symm (lr, p')), f⟫_ℂ‖ ^ 2) =
        (M : ℝ) * ∑ j : Fin M,
          ∫ θ in Set.Ico (0 : ℝ) 1,
            ‖(zakMatrixF M N p q hM hp (g lr.1) (j : ℤ) θ).mulVec
              (zakColVec M p hM hp f (j : ℤ) θ) lr.2‖ ^ 2 := by
    intro ⟨l, r⟩
    rw [(hsum_inner l r).tsum_prod]
    have hsum_m : ∀ n : ℤ,
        (∑' m : Fin M, ‖⟪gaborSystemAmbient g M N (eIdx.symm ((l, r), n, m)), f⟫_ℂ‖ ^ 2) =
          (M : ℝ) * ∑ j : Fin M,
            ‖∫ θ in Set.Ico (0 : ℝ) 1,
              ((zakMatrixF M N p q hM hp (g l) (j : ℤ) θ).mulVec
                (zakColVec M p hM hp f (j : ℤ) θ) r) * unitExp ((n : ℝ) * θ)‖ ^ 2 := by
      intro n
      rw [tsum_fintype]
      have h1 : (∑ m : Fin M, ‖⟪gaborSystemAmbient g M N (eIdx.symm ((l, r), n, m)), f⟫_ℂ‖ ^ 2) =
          ∑ m : Fin M, ‖∑ j : Fin M,
            (∫ θ in Set.Ico (0 : ℝ) 1,
              ((zakMatrixF M N p q hM hp (g l) (j : ℤ) θ).mulVec
                (zakColVec M p hM hp f (j : ℤ) θ) r) * unitExp ((n : ℝ) * θ)) *
            unitExp (((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ))‖ ^ 2 :=
        Finset.sum_congr rfl fun m _ ↦ hterm_eq l r n m
      rw [h1]
      exact sum_fin_unitExp_inner_sq_eq hM _
    have hsum_fn : (fun n : ℤ ↦
        ∑' m : Fin M, ‖⟪gaborSystemAmbient g M N (eIdx.symm ((l, r), n, m)), f⟫_ℂ‖ ^ 2) =
        fun n : ℤ ↦ (M : ℝ) * ∑ j : Fin M,
          ‖∫ θ in Set.Ico (0 : ℝ) 1,
            ((zakMatrixF M N p q hM hp (g l) (j : ℤ) θ).mulVec
              (zakColVec M p hM hp f (j : ℤ) θ) r) * unitExp ((n : ℝ) * θ)‖ ^ 2 :=
      funext hsum_m
    rw [hsum_fn, tsum_mul_left]
    congr 1
    rw [Summable.tsum_finsetSum fun j _ ↦ (hparseval_n l r j).1]
    exact Finset.sum_congr rfl fun j _ ↦ (hparseval_n l r j).2
  simp_rw [hlr_eval, Fintype.sum_prod_type, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hint_r : ∀ r : Fin q,
      IntegrableOn (fun θ : ℝ ↦
        ‖(zakMatrixF M N p q hM hp (g l) (j : ℤ) θ).mulVec
          (zakColVec M p hM hp f (j : ℤ) θ) r‖ ^ 2)
        (Set.Ico (0 : ℝ) 1) volume := by
    intro r
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hi := (hL2_entry l r j).integrable_norm_rpow (by norm_num) (by norm_num)
    rw [h2] at hi
    exact hi.congr (ae_of_all _ fun θ ↦ Real.rpow_two _)
  exact (integral_finsetSum _ fun r _ ↦ hint_r r).symm

/-- **Lemma 12** (`khachiaa.tex` Lemma 12 / `\label{lem3.7}`): `𝒢(g, L, M, N)` is a frame for
`ℓ²(𝕊)` with frame bounds `0 < A ≤ B` if and only if for all `f ∈ Δ` (`isBoundedZak f`),
`(A / M) ∑_{j ∈ Fin M} ∫_0^1 ‖F(j, θ)‖^2 dθ ≤ ∑_l ∑_j ∫_0^1 ‖Z_{g_l}(j, θ) F(j, θ)‖^2 dθ ≤
  (B / M) ∑_j ∫_0^1 ‖F(j, θ)‖^2 dθ`. -/
theorem isHilbertFrame_gaborSystem_iff_integral_boundedZak {L M N p q : ℕ}
    (hM : 0 < M) (hp : 0 < p) (hq : 0 < q) (hratio : N * q = p * M)
    {S : Set ℤ} (hS : IsPeriodicSet N S) (g : Fin L → l2Subspace S) (A B : ℝ) :
    InnerProductSpace.IsHilbertFrame ℂ (gaborSystem g M N hS) A B ↔
      0 < A ∧ A ≤ B ∧
      ∀ (f : l2Subspace S), isBoundedZak M p hM hp f.1 →
        (A / (M : ℝ)) * (∑ j : Fin M,
          ∫ θ in Set.Ico (0 : ℝ) 1, ∑ k : Fin p, ‖zakColVec M p hM hp f.1 j θ k‖ ^ 2) ≤
          (∑ l : Fin L, ∑ j : Fin M,
            ∫ θ in Set.Ico (0 : ℝ) 1,
              ∑ r : Fin q, ‖(zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec
                (zakColVec M p hM hp f.1 (j : ℤ) θ) r‖ ^ 2) ∧
        (∑ l : Fin L, ∑ j : Fin M,
          ∫ θ in Set.Ico (0 : ℝ) 1,
            ∑ r : Fin q, ‖(zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ).mulVec
              (zakColVec M p hM hp f.1 (j : ℤ) θ) r‖ ^ 2) ≤
          (B / (M : ℝ)) * (∑ j : Fin M,
            ∫ θ in Set.Ico (0 : ℝ) 1, ∑ k : Fin p, ‖zakColVec M p hM hp f.1 j θ k‖ ^ 2) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hframe_dense :
      InnerProductSpace.IsHilbertFrame ℂ (gaborSystem g M N hS) A B ↔
        0 < A ∧ A ≤ B ∧
        ∀ (f : l2Subspace S), isBoundedZak M p hM hp f.1 →
          Summable (fun i : Fin M × ℤ × Fin L ↦ ‖⟪gaborSystem g M N hS i, f⟫_ℂ‖ ^ 2) ∧
          A * ‖f‖ ^ 2 ≤ (∑' i : Fin M × ℤ × Fin L, ‖⟪gaborSystem g M N hS i, f⟫_ℂ‖ ^ 2) ∧
          (∑' i : Fin M × ℤ × Fin L, ‖⟪gaborSystem g M N hS i, f⟫_ℂ‖ ^ 2) ≤ B * ‖f‖ ^ 2 := by
    rw [InnerProductSpace.isHilbertFrame_iff]
    refine ⟨fun ⟨hA, hAB, hf⟩ ↦ ⟨hA, hAB, fun f _ ↦ hf f⟩,
      fun ⟨hA, hAB, hΔ⟩ ↦ ⟨hA, hAB, fun f ↦ ?_⟩⟩
    have hBpos : 0 < B := hA.trans_le hAB
    have hdense := dense_isBoundedZak_l2Subspace M p hM hp S
    have hbessel_fin : ∀ (s : Finset (Fin M × ℤ × Fin L)) (x : l2Subspace S),
        ∑ i ∈ s, ‖⟪gaborSystem g M N hS i, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2 := by
      intro s x
      let lhs : l2Subspace S → ℝ := fun y ↦ ∑ i ∈ s, ‖⟪gaborSystem g M N hS i, y⟫_ℂ‖ ^ 2
      let rhs : l2Subspace S → ℝ := fun y ↦ B * ‖y‖ ^ 2
      have hlhs_cont : Continuous lhs := by
        dsimp only [lhs]
        refine Finset.induction_on s continuous_const fun i t _ ih ↦ ?_
        simp_rw [Finset.sum_insert ‹i ∉ t›]
        exact ((continuous_const.inner continuous_id).norm.pow 2).add ih
      have hrhs_cont : Continuous rhs := continuous_const.mul (continuous_norm.pow 2)
      have hle_dense : ∀ y ∈ {y : l2Subspace S | isBoundedZak M p hM hp y.1},
          lhs y ≤ rhs y := by
        rintro y hy
        obtain ⟨hsum_y, _, hup_y⟩ := hΔ y hy
        exact (hsum_y.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)).trans hup_y
      exact isClosed_le hlhs_cont hrhs_cont |>.closure_subset_iff.mpr hle_dense
        (hdense x)
    have hsum_x : Summable (fun i : Fin M × ℤ × Fin L ↦ ‖⟪gaborSystem g M N hS i, f⟫_ℂ‖ ^ 2) :=
      summable_of_sum_le (fun _ ↦ sq_nonneg _) (fun s ↦ hbessel_fin s f)
    refine ⟨hsum_x, ?_, hsum_x.tsum_le_of_sum_le (fun s ↦ hbessel_fin s f)⟩
    have hbessel : InnerProductSpace.IsBesselFamily ℂ (gaborSystem g M N hS) B :=
      InnerProductSpace.isBesselFamily_iff.mpr ⟨hBpos.le, fun x ↦
        ⟨summable_of_sum_le (fun _ ↦ sq_nonneg _) (fun s ↦ hbessel_fin s x),
          (summable_of_sum_le (fun _ ↦ sq_nonneg _) (fun s ↦ hbessel_fin s x)).tsum_le_of_sum_le
            (fun s ↦ hbessel_fin s x)⟩⟩
    let T := hbessel.analysisCLM
    have hT_norm : ∀ x : l2Subspace S,
        ‖T x‖ ^ 2 = ∑' i : Fin M × ℤ × Fin L, ‖⟪gaborSystem g M N hS i, x⟫_ℂ‖ ^ 2 := by
      intro x
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (T x)
      rw [h2] at hn
      simpa [T, InnerProductSpace.IsBesselFamily.analysisCLM_apply, Real.rpow_two] using hn
    let lhsL : l2Subspace S → ℝ := fun y ↦ A * ‖y‖ ^ 2
    let rhsL : l2Subspace S → ℝ := fun y ↦ ‖T y‖ ^ 2
    have hle_L : ∀ y ∈ {y : l2Subspace S | isBoundedZak M p hM hp y.1},
        lhsL y ≤ rhsL y := by
      rintro y hy
      dsimp only [lhsL, rhsL]
      rw [hT_norm y]
      exact (hΔ y hy).2.1
    have hclosed_L := isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      (T.continuous.norm.pow 2) |>.closure_subset_iff.mpr hle_L (hdense f)
    change A * ‖f‖ ^ 2 ≤ ‖T f‖ ^ 2 at hclosed_L
    rwa [hT_norm f] at hclosed_L
  rw [hframe_dense]
  refine and_congr_right fun hA ↦ and_congr_right fun hAB ↦ forall₂_congr fun f hf ↦ ?_
  have hinner_eq : ∀ i : Fin M × ℤ × Fin L,
      ‖⟪gaborSystem g M N hS i, f⟫_ℂ‖ ^ 2 =
        ‖⟪gaborSystemAmbient (fun l ↦ (g l).1) M N i, f.1⟫_ℂ‖ ^ 2 := fun _ ↦ rfl
  simp_rw [hinner_eq]
  obtain ⟨hsum, htsum⟩ := tsum_gabor_norm_sq_eq_zak hM hp hq hratio (fun l ↦ (g l).1) f.1 hf
  have hnorm_f : ‖f‖ ^ 2 = ∑ j : Fin M,
      ∫ θ in Set.Ico (0 : ℝ) 1, ∑ k : Fin p, ‖zakColVec M p hM hp f.1 j θ k‖ ^ 2 :=
    norm_sq_eq_sum_integral_zakColVec M p hM hp f.1
  rw [htsum, hnorm_f]
  refine ⟨fun ⟨_, hlow, hup⟩ ↦ ⟨?_, ?_⟩, fun ⟨hlow, hup⟩ ↦ ⟨hsum, ?_, ?_⟩⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀' hMpos]
    linarith
  · rw [div_mul_eq_mul_div, le_div_iff₀' hMpos]
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀' hMpos] at hlow
    linarith
  · rw [div_mul_eq_mul_div, le_div_iff₀' hMpos] at hup
    linarith

end Papers.arxiv_2409_03423
