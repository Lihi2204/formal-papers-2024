module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kiwerski, Paweł Kolwicz, "Direct
   sums and abstract Kadets--Klee properties", arXiv:2411.09430,
   https://arxiv.org/abs/2411.09430, DOI: https://doi.org/10.1016/j.bulsci.2025.103587. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.OrliczSpace
public import Papers.arxiv_2411_09430.Defs
public import Papers.arxiv_2411_09430.Duality
public import Papers.arxiv_2411_09430.KotheDual

import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Orlicz Sequence Spaces (`ℓ_F`)

Orlicz sequence spaces `OrliczSeqSpace F hF` for arbitrary (possibly degenerate) Young functions
`F : ℝ≥0 → ℝ≥0∞` (`arXiv:2411.09430v1`, Example 2.d.4 and Appendix A preliminaries): the
thresholds `a_F` (`youngZeroThreshold`), `b_F` (`youngFiniteThreshold`), `F(b_F)`
(`youngAtFiniteThreshold`), the small-argument `δ₂`-condition `SatisfiesDelta2AtZero`, the Banach
sequence space and Fatou property structures on `OrliczSeqSpace F hF`, isometric equivalences with
`ℓ^p` (`orliczSeqSpacePowerEquivLp`) and `ℓ^∞` (`orliczSeqSpaceBarrierEquivLp`), modular-norm
convergence, and characterizations of sequential order continuity
(`isSeqOrderContinuous_orliczSeqSpace_iff`), separability (`separableSpace_orliczSeqSpace_iff`),
unit-sphere modular attainment (`norm_eq_one_iff_modular_eq_one`), strict monotonicity
(`isStrictlyMonotone_orliczSeqSpace`), and pointwise Kadets--Klee
(`tendsto_of_tendsto_pointwise_orliczSeqSpace`).
-/

public section

namespace Papers.arxiv_2411_09430

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal

/-! ### 1. Young-function thresholds and the small-argument `δ₂` condition -/

/-- Degeneracy zero-threshold `a_F = sup {t ≥ 0 : F(t) = 0}` in `ℝ≥0∞`. -/
noncomputable def youngZeroThreshold (F : ℝ≥0 → ℝ≥0∞) : ℝ≥0∞ := ⨆ (t : ℝ≥0) (_ : F t = 0), ↑t
theorem youngZeroThreshold_def (F : ℝ≥0 → ℝ≥0∞) :
    youngZeroThreshold F = ⨆ (t : ℝ≥0) (_ : F t = 0), (t : ℝ≥0∞) := by rfl

/-- Finiteness threshold `b_F = sup {t ≥ 0 : F(t) < ∞}` in `ℝ≥0∞`. -/
noncomputable def youngFiniteThreshold (F : ℝ≥0 → ℝ≥0∞) : ℝ≥0∞ := ⨆ (t : ℝ≥0) (_ : F t < ∞), ↑t
theorem youngFiniteThreshold_def (F : ℝ≥0 → ℝ≥0∞) :
    youngFiniteThreshold F = ⨆ (t : ℝ≥0) (_ : F t < ∞), (t : ℝ≥0∞) := by rfl

/-- Extended left-limit value `F(b_F) = sup {F(t) : F(t) < ∞}` at the finiteness threshold. -/
noncomputable def youngAtFiniteThreshold (F : ℝ≥0 → ℝ≥0∞) : ℝ≥0∞ := ⨆ (t : ℝ≥0) (_ : F t < ∞), F t
theorem youngAtFiniteThreshold_def (F : ℝ≥0 → ℝ≥0∞) :
    youngAtFiniteThreshold F = ⨆ (t : ℝ≥0) (_ : F t < ∞), F t := by rfl

theorem youngFiniteThreshold_pos {F : ℝ≥0 → ℝ≥0∞} (hF : IsYoungFunction F) :
    0 < youngFiniteThreshold F :=
  let ⟨x₁, hx₁, hlt⟩ := hF.exists_lt_top
  (ENNReal.coe_pos.mpr hx₁).trans_le (le_iSup₂_of_le x₁ hlt le_rfl)

theorem youngZeroThreshold_lt_top {F : ℝ≥0 → ℝ≥0∞} (hF : IsYoungFunction F) :
    youngZeroThreshold F < ∞ := by
  obtain ⟨x₂, hx₂⟩ := hF.exists_pos; rw [youngZeroThreshold_def]
  refine (iSup₂_le fun t ht ↦ ENNReal.coe_le_coe.mpr ?_).trans_lt (ENNReal.coe_lt_top (r := x₂))
  by_contra! hlt; exact hx₂.ne' (le_antisymm ((hF.monotone hlt.le).trans_eq ht) zero_le)

theorem youngZeroThreshold_eq_zero_iff {F : ℝ≥0 → ℝ≥0∞} :
    youngZeroThreshold F = 0 ↔ ∀ t : ℝ≥0, 0 < t → 0 < F t := by
  rw [youngZeroThreshold_def, ← nonpos_iff_eq_zero, iSup₂_le_iff]
  simp only [nonpos_iff_eq_zero, ENNReal.coe_eq_zero]
  exact ⟨fun h t ht ↦ pos_iff_ne_zero.mpr fun h0 ↦ ht.ne' (h t h0),
    fun h t h0 ↦ by_contra fun ht ↦ (h t (pos_iff_ne_zero.mpr ht)).ne' h0⟩

theorem lt_top_of_lt_youngFiniteThreshold {F : ℝ≥0 → ℝ≥0∞} (hF : IsYoungFunction F) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < youngFiniteThreshold F) : F t < ∞ := by
  simp only [youngFiniteThreshold_def, lt_iSup_iff, ENNReal.coe_lt_coe] at ht
  obtain ⟨s, hs, hts⟩ := ht; exact (hF.monotone hts.le).trans_lt hs

theorem eq_top_of_youngFiniteThreshold_lt {F : ℝ≥0 → ℝ≥0∞} {t : ℝ≥0}
    (ht : youngFiniteThreshold F < (t : ℝ≥0∞)) : F t = ∞ :=
  by_contra fun hne ↦ ht.not_ge (le_iSup₂_of_le t (lt_top_iff_ne_top.mpr hne) le_rfl)

/-- When `b_F = (b : ℝ≥0)` is finite and `F b < ∞`, `youngAtFiniteThreshold F = F b`. -/
theorem youngAtFiniteThreshold_eq_apply_of_lt_top {F : ℝ≥0 → ℝ≥0∞} (hF : IsYoungFunction F)
    {b : ℝ≥0} (hb : youngFiniteThreshold F = (b : ℝ≥0∞)) (hFb : F b < ∞) :
    youngAtFiniteThreshold F = F b :=
  le_antisymm (iSup₂_le fun t ht ↦ hF.monotone <|
    ENNReal.coe_le_coe.mp ((le_iSup₂_of_le t ht le_rfl).trans_eq hb)) (le_iSup₂_of_le b hFb le_rfl)

/-- When `b_F = ∞`, coercivity `F(t) → ∞` yields `youngAtFiniteThreshold F = ∞`. -/
theorem youngAtFiniteThreshold_eq_top_of_eq_top {F : ℝ≥0 → ℝ≥0∞} (hF : IsYoungFunction F)
    (hb : youngFiniteThreshold F = ∞) : youngAtFiniteThreshold F = ∞ :=
  ENNReal.eq_top_of_forall_nnreal_le fun M ↦
    let ⟨t, ht⟩ := (ENNReal.tendsto_nhds_top_iff_nnreal.mp hF.tendsto_atTop M).exists
    ht.le.trans (le_iSup₂_of_le t
      (lt_top_of_lt_youngFiniteThreshold hF (hb ▸ ENNReal.coe_lt_top)) le_rfl)

/-- Left-continuity of `F` yields `youngAtFiniteThreshold F = F b` whenever `b_F = (b : ℝ≥0∞)`. -/
theorem youngAtFiniteThreshold_eq_apply {F : ℝ≥0 → ℝ≥0∞} (hF : IsYoungFunction F) {b : ℝ≥0}
    (hb : youngFiniteThreshold F = (b : ℝ≥0∞)) : youngAtFiniteThreshold F = F b := by
  rcases lt_or_eq_of_le (le_top : F b ≤ ∞) with hFb | hFb
  · exact youngAtFiniteThreshold_eq_apply_of_lt_top hF hb hFb
  · have hb0 : 0 < b := ENNReal.coe_pos.mp (hb ▸ youngFiniteThreshold_pos hF)
    let t (n : ℕ) : ℝ≥0 := b - b * (1 / 2) ^ (n + 1)
    have ht_lt : ∀ n, t n < b := fun n ↦ tsub_lt_self hb0 (mul_pos hb0 (pow_pos (by norm_num) _))
    have ht_b : Tendsto t atTop (𝓝 b) := by
      have ht_sub : Tendsto (fun n : ℕ ↦ b - b * ((1 / 2 : ℝ≥0) ^ (n + 1))) atTop (𝓝 (b - b * 0)) :=
        tendsto_const_nhds.sub (((tendsto_pow_atTop_nhds_zero_of_lt_one
          (zero_le : (0 : ℝ≥0) ≤ 1 / 2) (by norm_num)).comp (tendsto_add_atTop_nat 1)).const_mul b)
      simpa [t] using ht_sub
    have ht_w : Tendsto t atTop (𝓝[≤] b) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ ht_b (Eventually.of_forall fun n ↦ (ht_lt n).le)
    have hlim : Tendsto (F ∘ t) atTop (𝓝 ∞) :=
      hFb ▸ (hF.continuousWithinAt_Iic b).tendsto.comp ht_w
    have htop : youngAtFiniteThreshold F = ∞ := by
      have hle_top : ∞ ≤ youngAtFiniteThreshold F := by
        refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
        exact le_iSup₂_of_le (t n)
          (lt_top_of_lt_youngFiniteThreshold hF (hb ▸ ENNReal.coe_lt_coe.mpr (ht_lt n)))
          (le_rfl : F (t n) ≤ F (t n))
      exact top_unique hle_top
    exact htop.trans hFb.symm

/-- Every Young function is continuous on `[0, b_F)`, in particular at `0`. -/
theorem continuousAt_of_lt_youngFiniteThreshold {F : ℝ≥0 → ℝ≥0∞} (hF : IsYoungFunction F)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < youngFiniteThreshold F) : ContinuousAt F t := by
  simp only [youngFiniteThreshold_def, lt_iSup_iff, ENNReal.coe_lt_coe] at ht
  obtain ⟨s, hFs, hts⟩ := ht; rw [continuousAt_iff_continuous_left_right]
  refine ⟨hF.continuousWithinAt_Iic t, tendsto_order.mpr ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with u hu; exact hr.trans_le (hF.monotone hu)
  · lift F t to ℝ≥0 using ((hF.monotone hts.le).trans_lt hFs).ne with ft hft
    lift F s to ℝ≥0 using hFs.ne with fs hfs
    let θ (n : ℕ) : ℝ≥0 := (1 / 2) ^ (n + 1)
    have hθ0 : Tendsto θ atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (zero_le : (0 : ℝ≥0) ≤ 1 / 2) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    have hc : Continuous fun x : ℝ≥0 ↦ (((1 - x) * ft + x * fs : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.continuous_coe.comp (by fun_prop)
    have hct : Tendsto (fun n ↦ (((1 - θ n) * ft + θ n * fs : ℝ≥0) : ℝ≥0∞)) atTop
        (𝓝 (F t)) := by
      have hc0 := (hc.tendsto 0).comp hθ0
      have hev : (((1 - (0 : ℝ≥0)) * ft + 0 * fs : ℝ≥0) : ℝ≥0∞) = F t := by
        simp [← hft]
      rw [hev] at hc0
      exact hc0
    have hFtr : F t < r := hft ▸ hr
    obtain ⟨n, hn⟩ := (hct.eventually (Iio_mem_nhds hFtr)).exists
    have hθ_pos : 0 < θ n := pow_pos (by norm_num) _
    have hθ_le : θ n ≤ 1 := pow_le_one₀ zero_le (by norm_num)
    let u₀ : ℝ≥0 := (1 - θ n) * t + θ n * s
    have htu₀ : t < u₀ := by
      calc t = (1 - θ n) * t + θ n * t := by
            rw [← add_mul, tsub_add_cancel_of_le hθ_le, one_mul]
        _ < (1 - θ n) * t + θ n * s := add_lt_add_right (mul_lt_mul_of_pos_left hts hθ_pos) _
    have hFu₀ : F u₀ < r := (hF.convex_le (tsub_add_cancel_of_le hθ_le)).trans_lt
      (by simpa [ENNReal.coe_add, ENNReal.coe_mul, ← hft, ← hfs] using hn)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htu₀)] with u hu
    exact (hF.monotone hu.le).trans_lt hFu₀

theorem exists_pos_apply_lt_young {F : ℝ≥0 → ℝ≥0∞} (hF : IsYoungFunction F) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ δ : ℝ≥0, 0 < δ ∧ F δ < ε := by
  have hc := (continuousAt_of_lt_youngFiniteThreshold hF
    (ENNReal.coe_zero.symm ▸ youngFiniteThreshold_pos hF)).tendsto.comp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (zero_le : (0 : ℝ≥0) ≤ 1 / 2) (by norm_num))
  obtain ⟨k, hk⟩ := (hc.eventually (Iio_mem_nhds (by simpa [hF.map_zero] using hε))).exists
  exact ⟨(1 / 2) ^ k, pow_pos (by norm_num) _, hk⟩

/-- The *`δ₂`-condition at zero*: `a_F = 0` and `F(2t) ≤ K F(t)` on `[0, t₀]` (`t₀ > 0`). -/
def SatisfiesDelta2AtZero (F : ℝ≥0 → ℝ≥0∞) : Prop :=
  youngZeroThreshold F = 0 ∧
    ∃ K t₀ : ℝ≥0, 0 < t₀ ∧ F t₀ < ∞ ∧ ∀ t ≤ t₀, F (2 * t) ≤ (K : ℝ≥0∞) * F t
@[simp, grind =] theorem satisfiesDelta2AtZero_iff {F : ℝ≥0 → ℝ≥0∞} :
    SatisfiesDelta2AtZero F ↔ youngZeroThreshold F = 0 ∧
      ∃ K t₀ : ℝ≥0, 0 < t₀ ∧ F t₀ < ∞ ∧ ∀ t ≤ t₀, F (2 * t) ≤ (K : ℝ≥0∞) * F t := by rfl

/-- `SatisfiesDelta2AtZero F` holds iff `F > 0` near `0` and `limsup_{t → 0⁺} F(2t)/F(t) < ∞`. -/
theorem satisfiesDelta2AtZero_iff_limsup {F : ℝ≥0 → ℝ≥0∞} (hF : IsYoungFunction F) :
    SatisfiesDelta2AtZero F ↔ (∀ᶠ t in 𝓝[>] (0 : ℝ≥0), 0 < F t) ∧
      Filter.limsup (fun t : ℝ≥0 ↦ F (2 * t) / F t) (𝓝[>] (0 : ℝ≥0)) < ∞ := by
  refine ⟨fun ⟨ha, K, t₀, ht₀, _, hK⟩ ↦
    ⟨eventually_nhdsWithin_of_forall (youngZeroThreshold_eq_zero_iff.mp ha),
      (limsup_le_of_le (by isBoundedDefault) ?_).trans_lt (ENNReal.coe_lt_top (r := K))⟩, ?_⟩
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds ht₀)] with t _ htle
    exact ENNReal.div_le_of_le_mul' (mul_comm (K : ℝ≥0∞) (F t) ▸ hK t htle)
  · rintro ⟨hpos, hlim⟩; obtain ⟨x₁, hx₁, hFx₁⟩ := hF.exists_lt_top
    lift Filter.limsup (fun t : ℝ≥0 ↦ F (2 * t) / F t) (𝓝[>] (0 : ℝ≥0)) to ℝ≥0
      using hlim.ne with L hL
    have hb := hpos.and (eventually_lt_of_limsup_lt
      (hL ▸ ENNReal.coe_lt_coe.mpr (lt_add_one L)) (by isBoundedDefault))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hb; obtain ⟨δ, hδ, hball⟩ := hb
    let δ2 : ℝ≥0 := ⟨δ / 2, (half_pos hδ).le⟩; have hδ2 : 0 < δ2 := NNReal.coe_pos.mp (half_pos hδ)
    have hd : ∀ s ≤ δ2, dist s 0 < δ := fun s hs ↦ by
      simpa [NNReal.dist_eq, abs_of_nonneg s.coe_nonneg] using
        (NNReal.coe_le_coe.mpr hs).trans_lt (half_lt_self hδ)
    refine ⟨youngZeroThreshold_eq_zero_iff.mpr fun t ht ↦ (hball (hd _ (min_le_right t δ2))
      (lt_min ht hδ2)).1.trans_le (hF.monotone (min_le_left t δ2)), L + 1, min x₁ δ2,
      lt_min hx₁ hδ2, (hF.monotone (min_le_left _ _)).trans_lt hFx₁, fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos; · simp [hF.map_zero]
    obtain ⟨hFt0, hdiv⟩ := hball (hd t (ht.trans (min_le_right _ _))) ht_pos
    exact (ENNReal.div_le_iff_le_mul (.inl hFt0.ne')
      (.inl ((hF.monotone (ht.trans (min_le_left _ _))).trans_lt hFx₁).ne)).mp hdiv.le

/-! ### 2. The Orlicz sequence space `OrliczSeqSpace F hF` -/

/-- The *Orlicz sequence space* `ℓ_F` on `(ℕ, Measure.count)` equipped with the Luxemburg norm. -/
@[ext] structure OrliczSeqSpace (F : ℝ≥0 → ℝ≥0∞) (hF : IsYoungFunction F) where
  /-- Underlying scalar sequence `ℕ → ℝ`. -/
  toFun : ℕ → ℝ
  /-- Membership in the counting-measure Orlicz space `MemOrlicz F · Measure.count`. -/
  memOrlicz' : MemOrlicz F toFun Measure.count

section OrliczSeqSpaceBasic
variable {F : ℝ≥0 → ℝ≥0∞} {hF : IsYoungFunction F}

theorem aesm_count (f : ℕ → ℝ) : AEStronglyMeasurable f Measure.count :=
  (measurable_of_countable f).aestronglyMeasurable

/-- Coercion from `OrliczSeqSpace F hF` to scalar sequences `ℕ → ℝ`. -/
instance OrliczSeqSpace.instCoeFun : CoeFun (OrliczSeqSpace F hF) (fun _ ↦ ℕ → ℝ) := ⟨toFun⟩
@[simp] theorem OrliczSeqSpace.mk_apply (f : ℕ → ℝ) (hf : MemOrlicz F f Measure.count) (n : ℕ) :
    (⟨f, hf⟩ : OrliczSeqSpace F hF) n = f n := by rfl
theorem OrliczSeqSpace.memOrlicz (x : OrliczSeqSpace F hF) : MemOrlicz F x Measure.count := x.2
theorem OrliczSeqSpace.eLuxemburgNorm_lt_top (x : OrliczSeqSpace F hF) :
    eLuxemburgNorm F x Measure.count < ∞ := x.memOrlicz.eLuxemburgNorm_lt_top

/-- Membership in `MemOrlicz F · Measure.count` holds iff `∑' n, F (λ * ‖f n‖₊) < ∞` (`λ > 0`). -/
theorem memOrlicz_count_iff_exists_tsum_lt_top (hF : IsYoungFunction F) (f : ℕ → ℝ) :
    MemOrlicz F f Measure.count ↔ ∃ lam : ℝ≥0, 0 < lam ∧ (∑' n : ℕ, F (lam * ‖f n‖₊)) < ∞ := by
  rw [memOrlicz_iff, and_iff_right (aesm_count f)]; refine ⟨fun hlt ↦ ?_, fun ⟨lam, hlam, hts⟩ ↦ ?_⟩
  · simp only [eLuxemburgNorm_def, iInf_lt_iff, exists_prop] at hlt; obtain ⟨c, hc, hint, _⟩ := hlt
    exact ⟨c⁻¹, inv_pos.mpr hc,
      by simpa [lintegral_count, div_eq_inv_mul] using hint.trans_lt ENNReal.one_lt_top⟩
  · have hlt := eLuxemburgNorm_lt_top_of_orliczModular_lt_top hF (f := (lam : ℝ) • f)
      (μ := Measure.count) (by rw [orliczModular_def, lintegral_count]; simpa [nnNorm_smul])
    rw [eLuxemburgNorm_const_smul hF (lam : ℝ) f Measure.count] at hlt
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (by simp [hlam.ne'])] at hlt; exact lt_irrefl ∞ hlt

/-- Luxemburg--Nakano norm `‖x‖ = (eLuxemburgNorm F x Measure.count).toReal` on `OrliczSeqSpace`. -/
noncomputable instance OrliczSeqSpace.instNorm : Norm (OrliczSeqSpace F hF) :=
  ⟨fun x ↦ (eLuxemburgNorm F x Measure.count).toReal⟩
theorem OrliczSeqSpace.norm_def (x : OrliczSeqSpace F hF) :
    ‖x‖ = (eLuxemburgNorm F x Measure.count).toReal := by rfl
theorem OrliczSeqSpace.ofReal_norm (x : OrliczSeqSpace F hF) :
    ENNReal.ofReal ‖x‖ = eLuxemburgNorm F x Measure.count :=
  ENNReal.ofReal_toReal x.eLuxemburgNorm_lt_top.ne

/-- Additive commutative group structure on `OrliczSeqSpace F hF`. -/
instance OrliczSeqSpace.instAddCommGroup : AddCommGroup (OrliczSeqSpace F hF) where
  zero := ⟨0, MemOrlicz.zero hF Measure.count⟩; neg x := ⟨-x.toFun, x.memOrlicz.neg⟩
  add x y := ⟨x.toFun + y.toFun, x.memOrlicz.add hF y.memOrlicz⟩
  sub x y := ⟨x.toFun - y.toFun, x.memOrlicz.sub hF y.memOrlicz⟩
  nsmul n x := ⟨n • x.toFun, (funext fun _ ↦ by simp [nsmul_eq_mul] :
    (n • x.toFun) = (n : ℝ) • x.toFun) ▸ x.memOrlicz.const_smul hF (n : ℝ)⟩
  zsmul n x := ⟨n • x.toFun, (funext fun _ ↦ by simp [zsmul_eq_mul] :
    (n • x.toFun) = (n : ℝ) • x.toFun) ▸ x.memOrlicz.const_smul hF (n : ℝ)⟩
  add_assoc _ _ _ := OrliczSeqSpace.ext (add_assoc _ _ _)
  add_comm _ _ := OrliczSeqSpace.ext (add_comm _ _)
  zero_add _ := OrliczSeqSpace.ext (zero_add _)
  add_zero _ := OrliczSeqSpace.ext (add_zero _)
  neg_add_cancel _ := OrliczSeqSpace.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := OrliczSeqSpace.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := OrliczSeqSpace.ext (zero_nsmul _)
  nsmul_succ _ _ := OrliczSeqSpace.ext (succ_nsmul _ _)
  zsmul_zero' _ := OrliczSeqSpace.ext (zero_zsmul _)
  zsmul_succ' _ _ := OrliczSeqSpace.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := OrliczSeqSpace.ext (SubNegMonoid.zsmul_neg' _ _)

/-- Real vector space structure on `OrliczSeqSpace F hF`. -/
instance OrliczSeqSpace.instModule : Module ℝ (OrliczSeqSpace F hF) where
  smul c x := ⟨c • x.toFun, x.memOrlicz.const_smul hF c⟩
  one_smul x := OrliczSeqSpace.ext (one_smul ℝ x.toFun)
  mul_smul a b x := OrliczSeqSpace.ext (mul_smul a b x.toFun)
  smul_zero a := OrliczSeqSpace.ext (smul_zero a)
  zero_smul x := OrliczSeqSpace.ext (zero_smul ℝ x.toFun)
  smul_add a x y := OrliczSeqSpace.ext (smul_add a x.toFun y.toFun)
  add_smul a b x := OrliczSeqSpace.ext (add_smul a b x.toFun)

@[simp] theorem OrliczSeqSpace.zero_toFun : (0 : OrliczSeqSpace F hF).toFun = 0 := by rfl
@[simp] theorem OrliczSeqSpace.add_toFun (x y : OrliczSeqSpace F hF) :
    (x + y).toFun = x.toFun + y.toFun := by rfl
@[simp] theorem OrliczSeqSpace.neg_toFun (x : OrliczSeqSpace F hF) : (-x).toFun = -x.toFun := by rfl
@[simp] theorem OrliczSeqSpace.sub_toFun (x y : OrliczSeqSpace F hF) :
    (x - y).toFun = x.toFun - y.toFun := by rfl
@[simp] theorem OrliczSeqSpace.smul_toFun (c : ℝ) (x : OrliczSeqSpace F hF) :
    (c • x).toFun = c • x.toFun := by rfl
@[simp] private lemma add_toFun_apply (x y : OrliczSeqSpace F hF) (k : ℕ) :
    (x + y).toFun k = x.toFun k + y.toFun k := rfl
@[simp] private lemma sub_toFun_apply (x y : OrliczSeqSpace F hF) (k : ℕ) :
    (x - y).toFun k = x.toFun k - y.toFun k := rfl
@[simp] private lemma smul_toFun_apply (c : ℝ) (x : OrliczSeqSpace F hF) (k : ℕ) :
    (c • x).toFun k = c * x.toFun k := rfl

theorem OrliczSeqSpace.normedSpaceCore : NormedSpace.Core ℝ (OrliczSeqSpace F hF) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_smul c x := by
    simp [norm_def, eLuxemburgNorm_const_smul hF c x.toFun Measure.count, toReal_eNorm]
  norm_triangle x y := by
    rw [norm_def, norm_def, norm_def]
    exact (ENNReal.toReal_mono
      (ENNReal.add_lt_top.mpr ⟨x.eLuxemburgNorm_lt_top, y.eLuxemburgNorm_lt_top⟩).ne
      (eLuxemburgNorm_add_le hF (aesm_count x) (aesm_count y))).trans_eq
      (ENNReal.toReal_add x.eLuxemburgNorm_lt_top.ne y.eLuxemburgNorm_lt_top.ne)
  norm_eq_zero_iff x := by
    rw [norm_def, ENNReal.toReal_eq_zero_iff, or_iff_left x.eLuxemburgNorm_lt_top.ne,
      eLuxemburgNorm_eq_zero_iff_ae_eq_zero hF (aesm_count x), Filter.EventuallyEq, ae_iff]
    simp only [Pi.zero_apply, Measure.count_eq_zero_iff, Set.eq_empty_iff_forall_notMem,
      Set.mem_ofPred_eq, not_not]
    exact ⟨fun h ↦ OrliczSeqSpace.ext (funext h), fun h n ↦ by
      have h0 : x = 0 := h
      rw [h0, zero_toFun, Pi.zero_apply]⟩

/-- Normed group structure on `OrliczSeqSpace F hF`. -/
noncomputable instance OrliczSeqSpace.instNormedAddCommGroup :
    NormedAddCommGroup (OrliczSeqSpace F hF) := .ofCore normedSpaceCore
/-- Normed `ℝ`-space structure on `OrliczSeqSpace F hF`. -/
noncomputable instance OrliczSeqSpace.instNormedSpace : NormedSpace ℝ (OrliczSeqSpace F hF) :=
  .ofCore normedSpaceCore

theorem orliczSeqSpace_norm_le_iff_tsum_le_one {x : OrliczSeqSpace F hF} {c : ℝ≥0} (hc : 0 < c) :
    ‖x‖ ≤ c ↔ (∑' k, F (‖x k‖₊ / c)) ≤ 1 := by
  rw [← lintegral_count, ← eLuxemburgNorm_le_coe_iff hF (aesm_count x) hc,
    ← x.ofReal_norm, ENNReal.ofReal_le_coe]

private lemma eLuxemburgNorm_le_of_tendsto_coord (hF : IsYoungFunction F) {u : ℕ → ℕ → ℝ}
    {x : ℕ → ℝ} {C : ℝ≥0} (hpt : ∀ k, Tendsto (fun n ↦ u n k) atTop (𝓝 (x k)))
    (hle : ∀ n, eLuxemburgNorm F (u n) Measure.count ≤ (C : ℝ≥0∞)) :
    eLuxemburgNorm F x Measure.count ≤ (C : ℝ≥0∞) := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ C) with rfl | hC
  · have hu0 : ∀ n k, u n k = 0 := fun n k ↦ by
      have h0 := (eLuxemburgNorm_eq_zero_iff_ae_eq_zero hF (aesm_count _)).mp
        (nonpos_iff_eq_zero.mp (hle n))
      rw [Filter.EventuallyEq, ae_iff] at h0
      simp only [Pi.zero_apply, Measure.count_eq_zero_iff, Set.eq_empty_iff_forall_notMem,
        Set.mem_ofPred_eq, not_not] at h0
      exact h0 k
    have hx0 : x = 0 := funext fun k ↦ tendsto_nhds_unique (hpt k) (by simp [hu0])
    simp [hx0, eLuxemburgNorm_zero_of_map_zero hF.map_zero]
  · rw [eLuxemburgNorm_le_coe_iff hF (aesm_count x) hC]
    have hlim : ∀ k, F (‖x k‖₊ / C) ≤ Filter.liminf (fun n ↦ F (‖u n k‖₊ / C)) atTop := fun k ↦ by
      refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ le_liminf_of_le (by isBoundedDefault) ?_
      obtain ⟨U, hUo, htU, hUs⟩ := mem_nhdsWithin.mp (hF.continuousWithinAt_Iic _ (Ioi_mem_nhds hr))
      filter_upwards [(((continuous_nnNorm.tendsto (x k)).comp (hpt k)).div_const C)
        (hUo.mem_nhds htU)] with n hn
      rcases le_total (‖u n k‖₊ / C) (‖x k‖₊ / C) with hle' | hge'
      exacts [(hUs ⟨hn, hle'⟩).le, hr.le.trans (hF.monotone hge')]
    exact (lintegral_mono hlim).trans ((lintegral_liminf_le fun _ ↦ measurable_of_countable _).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦
        (eLuxemburgNorm_le_coe_iff hF (aesm_count _) hC).mp (hle n)).frequently))

/-- Completeness of `OrliczSeqSpace F hF` for every Young function `F`. -/
instance OrliczSeqSpace.instCompleteSpace : CompleteSpace (OrliczSeqSpace F hF) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨M, hM1⟩ := (ENNReal.tendsto_nhds_top_iff_nnreal.mp hF.tendsto_atTop 1).exists
  have hM0 : 0 < M := by_contra fun h0 ↦
    not_lt_zero (by rwa [nonpos_iff_eq_zero.mp (not_lt.mp h0), hF.map_zero] at hM1)
  have hcauchy : ∀ k, CauchySeq (fun n ↦ u n k) := fun k ↦ Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    let δ : ℝ≥0 := ⟨ε, hε.le⟩ / M; have hδ : 0 < δ := div_pos (NNReal.coe_pos.mp hε) hM0
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu δ (NNReal.coe_pos.mpr hδ)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hint := (orliczSeqSpace_norm_le_iff_tsum_le_one (x := u m - u n) hδ).mp
      (by simpa [dist_eq_norm] using (hN m hm n hn).le)
    have hltM : ‖(u m - u n) k‖₊ / δ < M := by_contra fun hge ↦
      (ENNReal.coe_one ▸ hM1).not_ge
        ((hF.monotone (not_lt.mp hge)).trans
          ((le_tsum (fun j ↦ F (‖(u m - u n) j‖₊ / δ)) k).trans hint))
    have hlt_ε : ‖(u m - u n) k‖₊ < ⟨ε, hε.le⟩ :=
      ((div_lt_iff₀ hδ).mp hltM).trans_eq (mul_div_cancel₀ _ hM0.ne')
    have hlt_coe : (‖(u m - u n) k‖₊ : ℝ) < ε := NNReal.coe_lt_coe.mpr hlt_ε
    simpa [Real.dist_eq, coe_nnNorm] using hlt_coe
  choose xlim hxlim using fun k ↦ cauchySeq_tendsto_of_complete (hcauchy k)
  have htail : ∀ {ε : ℝ≥0}, 0 < ε → ∃ N, ∀ n ≥ N,
      eLuxemburgNorm F (xlim - (u n).toFun) Measure.count ≤ (ε : ℝ≥0∞) := fun {ε} hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε (NNReal.coe_pos.mpr hε)
    refine ⟨N, fun n hn ↦ eLuxemburgNorm_le_of_tendsto_coord hF
      (u := fun m ↦ (u (m + N)).toFun - (u n).toFun)
      (fun k ↦ ((hxlim k).comp (tendsto_add_atTop_nat N)).sub_const (u n k)) fun m ↦ ?_⟩
    rw [← sub_toFun]
    rw [← (u (m + N) - u n).ofReal_norm, ENNReal.ofReal_le_coe, ← dist_eq_norm]
    exact (hN (m + N) (Nat.le_add_left N m) n hn).le
  obtain ⟨N₁, hN₁⟩ := htail (ε := 1) zero_lt_one
  refine ⟨⟨xlim, by simpa [sub_add_cancel] using (memOrlicz_iff.mpr ⟨aesm_count _,
    (hN₁ N₁ le_rfl).trans_lt ENNReal.coe_lt_top⟩).add hF (u N₁).memOrlicz⟩,
    Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := htail (ε := ⟨ε / 2, (half_pos hε).le⟩) (NNReal.coe_pos.mp (half_pos hε))
  exact ⟨N, fun n hn ↦ by
    rw [dist_comm, dist_eq_norm, norm_def]
    change (eLuxemburgNorm F (({ toFun := xlim, memOrlicz' := _ } - u n).toFun)
      Measure.count).toReal < ε
    rw [sub_toFun]
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top (hN n hn)).trans_lt (half_lt_self hε)⟩

/-- `OrliczSeqSpace F hF` is a Banach sequence space over `ℕ`. -/
instance OrliczSeqSpace.instIsBanachSequenceSpace :
    IsBanachSequenceSpace ℕ (OrliczSeqSpace F hF) where
  ext _ _ h := OrliczSeqSpace.ext (funext h)
  coe_add _ _ _ := rfl
  coe_smul _ _ _ := rfl
  mem_finsetIndicator S := by
    obtain ⟨x₁, hx₁, hFx₁⟩ := hF.exists_lt_top
    refine ⟨⟨(S : Set ℕ).indicator 1,
      (memOrlicz_count_iff_exists_tsum_lt_top hF _).mpr ⟨x₁, hx₁, ?_⟩⟩, fun _ ↦ rfl⟩
    rw [tsum_eq_sum (s := S) fun k hk ↦ by
      simp [Set.indicator_of_notMem (Finset.mem_coe.not.mpr hk), hF.map_zero]]
    exact ENNReal.sum_lt_top.mpr fun k hk ↦ by
      simpa [Set.indicator_of_mem (Finset.mem_coe.mpr hk)] using hFx₁
  solid x y hy := by
    have hle := eLuxemburgNorm_mono_ae (μ := Measure.count) hF.monotone
      (Eventually.of_forall fun k ↦ show ‖y k‖₊ ≤ ‖x.toFun k‖₊ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs]
        exact hy k)
    exact ⟨⟨y, memOrlicz_iff.mpr ⟨aesm_count y, hle.trans_lt x.eLuxemburgNorm_lt_top⟩⟩, fun _ ↦ rfl,
      ENNReal.toReal_mono x.eLuxemburgNorm_lt_top.ne hle⟩

/-- Pointwise sequential closedness of `closedBall (0 : OrliczSeqSpace F hF) 1`. -/
theorem isUnitBallPointwiseSeqClosed_orliczSeqSpace (hF : IsYoungFunction F) :
    IsUnitBallPointwiseSeqClosed ℕ (OrliczSeqSpace F hF) :=
  isUnitBallPointwiseSeqClosed_iff_def.mpr fun u x hle hpt ↦ by
    have h1 : eLuxemburgNorm F x Measure.count ≤ (1 : ℝ≥0∞) :=
      eLuxemburgNorm_le_of_tendsto_coord hF (u := fun n k ↦ u n k) (C := 1) hpt fun n ↦ by
        change eLuxemburgNorm F (u n : ℕ → ℝ) Measure.count ≤ 1
        rw [← (u n).ofReal_norm]; exact ENNReal.ofReal_le_one.mpr (hle n)
    exact ⟨⟨x, memOrlicz_iff.mpr ⟨aesm_count x, h1.trans_lt ENNReal.one_lt_top⟩⟩, fun _ ↦ rfl,
      by simpa [OrliczSeqSpace.norm_def] using ENNReal.toReal_mono ENNReal.one_ne_top h1⟩

/-- Every Orlicz sequence space `OrliczSeqSpace F hF` has the Fatou property. -/
theorem hasFatouProperty_orliczSeqSpace (hF : IsYoungFunction F) :
    HasFatouProperty ℕ (OrliczSeqSpace F hF) :=
  (isUnitBallPointwiseSeqClosed_iff_hasFatouProperty (Γ := ℕ)).mp
    (isUnitBallPointwiseSeqClosed_orliczSeqSpace hF)

/-- Every Orlicz sequence space `OrliczSeqSpace F hF` is sequentially monotonically complete. -/
theorem isSeqMonotoneComplete_orliczSeqSpace (hF : IsYoungFunction F) :
    IsSeqMonotoneComplete ℕ (OrliczSeqSpace F hF) :=
  ((isUnitBallPointwiseSeqClosed_iff (Γ := ℕ)).mp
    (isUnitBallPointwiseSeqClosed_orliczSeqSpace hF)).2

/-- Isometric linear equivalence between `OrliczSeqSpace (powerYoung p)` (`1 ≤ p < ∞`) and `ℓ^p`. -/
noncomputable def orliczSeqSpacePowerEquivLp {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    OrliczSeqSpace (powerYoung p.toReal)
      (isYoungFunction_powerYoung (by simpa using ENNReal.toReal_mono hp_top hp.elim)) ≃ₗᵢ[ℝ]
      lp (fun _ : ℕ ↦ ℝ) p := by
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp.elim
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp.elim).ne'; have hof := ENNReal.ofReal_toReal hp_top
  let e : OrliczSeqSpace (powerYoung p.toReal) (isYoungFunction_powerYoung hp1) ≃ₗ[ℝ]
      lp (fun _ : ℕ ↦ ℝ) p :=
    { toFun := fun x ↦ ⟨x.toFun, (memℓp_iff_eLpNorm_count_lt_top hp0).mpr <| by
        have hm := ((memOrlicz_powerYoung_iff hp1).mp x.memOrlicz).eLpNorm_lt_top; rwa [hof] at hm⟩
      invFun := fun y ↦ ⟨y, memOrlicz_iff.mpr ⟨aesm_count y, by
        rw [eLuxemburgNorm_powerYoung hp1 (aesm_count y), hof]
        exact (memℓp_iff_eLpNorm_count_lt_top hp0).mp (lp.memℓp y)⟩⟩
      left_inv := fun _ ↦ OrliczSeqSpace.ext rfl, right_inv := fun _ ↦ lp.ext rfl
      map_add' := fun _ _ ↦ lp.ext rfl, map_smul' := fun _ _ ↦ lp.ext (funext fun _ ↦ rfl) }
  refine { e with norm_map' := fun x ↦ ?_ }
  rw [OrliczSeqSpace.norm_def]
  change ‖e x‖ = (eLuxemburgNorm (powerYoung p.toReal) ⇑x Measure.count).toReal
  rw [eLuxemburgNorm_powerYoung hp1 (aesm_count x), hof]
  change ‖e x‖ = (eLpNorm (⇑(e x)) p Measure.count).toReal
  rw [lp.eLpNorm_count (e x), toReal_eNorm]

@[simp] theorem orliczSeqSpacePowerEquivLp_apply {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (x : OrliczSeqSpace (powerYoung p.toReal)
      (isYoungFunction_powerYoung (by simpa using ENNReal.toReal_mono hp_top hp.elim))) (n : ℕ) :
    orliczSeqSpacePowerEquivLp hp_top x n = x n := by
  unfold orliczSeqSpacePowerEquivLp; rfl
@[simp] theorem orliczSeqSpacePowerEquivLp_symm_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (y : lp (fun _ : ℕ ↦ ℝ) p) (n : ℕ) :
    (orliczSeqSpacePowerEquivLp hp_top).symm y n = y n := by
  unfold orliczSeqSpacePowerEquivLp; rfl

/-- Isometric linear equivalence between `OrliczSeqSpace barrierYoung` and `ℓ^∞`. -/
noncomputable def orliczSeqSpaceBarrierEquivLp :
    OrliczSeqSpace barrierYoung isYoungFunction_barrierYoung ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) ∞ := by
  let e : OrliczSeqSpace barrierYoung isYoungFunction_barrierYoung ≃ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) ∞ :=
    { toFun := fun x ↦ ⟨x.toFun, (memℓp_iff_eLpNorm_count_lt_top ENNReal.top_ne_zero).mpr
        (memOrlicz_barrierYoung_iff.mp x.memOrlicz).eLpNorm_lt_top⟩
      invFun := fun y ↦ ⟨y, memOrlicz_iff.mpr ⟨aesm_count y,
        (eLuxemburgNorm_barrierYoung_eq_eLpNorm_top (aesm_count y)).trans_lt
          ((memℓp_iff_eLpNorm_count_lt_top ENNReal.top_ne_zero).mp (lp.memℓp y))⟩⟩
      left_inv := fun _ ↦ OrliczSeqSpace.ext rfl, right_inv := fun _ ↦ lp.ext rfl
      map_add' := fun _ _ ↦ lp.ext rfl, map_smul' := fun _ _ ↦ lp.ext (funext fun _ ↦ rfl) }
  refine { e with norm_map' := fun x ↦ ?_ }
  rw [OrliczSeqSpace.norm_def]
  change ‖e x‖ = (eLuxemburgNorm barrierYoung ⇑x Measure.count).toReal
  rw [eLuxemburgNorm_barrierYoung_eq_eLpNorm_top (aesm_count x)]
  change ‖e x‖ = (eLpNorm (⇑(e x)) ∞ Measure.count).toReal
  rw [lp.eLpNorm_count (e x), toReal_eNorm]

@[simp] theorem orliczSeqSpaceBarrierEquivLp_apply
    (x : OrliczSeqSpace barrierYoung isYoungFunction_barrierYoung) (n : ℕ) :
    orliczSeqSpaceBarrierEquivLp x n = x n := by
  unfold orliczSeqSpaceBarrierEquivLp; rfl
@[simp] theorem orliczSeqSpaceBarrierEquivLp_symm_apply (y : lp (fun _ : ℕ ↦ ℝ) ∞) (n : ℕ) :
    orliczSeqSpaceBarrierEquivLp.symm y n = y n := by
  unfold orliczSeqSpaceBarrierEquivLp; rfl

end OrliczSeqSpaceBasic

/-! ### 3. Order continuity, separability, strict monotonicity, and pointwise Kadets--Klee -/

section OrderContinuityAndPointwiseKK
variable {F : ℝ≥0 → ℝ≥0∞}

private lemma iterate_delta2_at_zero {K t₀ : ℝ≥0}
    (hK : ∀ t ≤ t₀, F (2 * t) ≤ (K : ℝ≥0∞) * F t) (m : ℕ) {t : ℝ≥0} (ht : 2 ^ m * t ≤ t₀) :
    F (2 ^ m * t) ≤ ((K ^ m : ℝ≥0) : ℝ≥0∞) * F t := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    have hpow : (1 : ℝ≥0) ≤ 2 ^ m := mod_cast Nat.one_le_pow m 2 two_pos
    have h2t : 2 * t ≤ t₀ := (le_mul_of_one_le_left zero_le hpow).trans
      (by rw [pow_succ, mul_assoc] at ht; exact ht)
    rw [pow_succ, mul_assoc, pow_succ, ENNReal.coe_mul, mul_assoc]
    exact (ih (by rwa [← mul_assoc, ← pow_succ])).trans (mul_le_mul_of_nonneg_left
      (hK t ((le_mul_of_one_le_left zero_le one_le_two).trans h2t)) zero_le)

private lemma tsum_eq_sum_range_add_tail (g : ℕ → ℝ≥0∞) (N : ℕ) :
    (∑' k, g k) = (∑ k ∈ Finset.range N, g k) + ∑' k, if N ≤ k then g k else 0 := by
  have hh : (∑ k ∈ Finset.range N, g k) = ∑' k, if k < N then g k else 0 := by
    rw [tsum_eq_sum (s := Finset.range N) fun k hk ↦ by simp [Finset.mem_range.not.mp hk]]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
  rw [hh, ← tsum_add]
  exact tsum_congr fun k ↦ by by_cases hk : N ≤ k <;> simp [hk, not_lt.mpr, not_le.mp]

@[simp] theorem OrliczSeqSpace.seqSingle_toFun (hF : IsYoungFunction F) (n k : ℕ)
    [Decidable (k = n)] :
    (seqSingle ℕ (OrliczSeqSpace F hF) n).toFun k = if k = n then 1 else 0 :=
  seqSingle_apply (Γ := ℕ) (E := OrliczSeqSpace F hF) n k

@[simp] private lemma seqRestrictCLM_toFun (hF : IsYoungFunction F) (S : Set ℕ)
    (x : OrliczSeqSpace F hF) (k : ℕ) [Decidable (k ∈ S)] :
    (seqRestrictCLM ℕ (OrliczSeqSpace F hF) S x).toFun k = if k ∈ S then x.toFun k else 0 :=
  seqRestrictCLM_apply (Γ := ℕ) (E := OrliczSeqSpace F hF) S x k

private lemma tendsto_tail_tsum_ennreal {g : ℕ → ℝ≥0∞} (hg : (∑' k, g k) < ∞) :
    Tendsto (fun N : ℕ ↦ ∑' k, if N ≤ k then g k else 0) atTop (𝓝 0) := by
  have hsp : ∀ N, (∑' k, if N ≤ k then g k else 0) = (∑' k, g k) - ∑ k ∈ Finset.range N, g k :=
    fun N ↦ ENNReal.eq_sub_of_add_eq' hg.ne (by rw [add_comm, ← tsum_eq_sum_range_add_tail])
  simp_rw [hsp, ← tsub_self (∑' k, g k)]
  exact ENNReal.Tendsto.sub tendsto_const_nhds (ENNReal.tendsto_nat_tsum g) (.inl hg.ne)

theorem norm_seqSingle_orliczSeqSpace_eq (hF : IsYoungFunction F) (n : ℕ) :
    ‖seqSingle ℕ (OrliczSeqSpace F hF) n‖ = ‖seqSingle ℕ (OrliczSeqSpace F hF) 0‖ := by
  have heq : ∀ c : ℝ≥0, (∑' k, F (‖(seqSingle ℕ (OrliczSeqSpace F hF) n).toFun k‖₊ / c)) =
      ∑' k, F (‖(seqSingle ℕ (OrliczSeqSpace F hF) 0).toFun k‖₊ / c) := fun c ↦ by
    rw [← (Equiv.swap 0 n).tsum_eq]
    refine tsum_congr fun k ↦ congrArg (fun r : ℝ ↦ F (‖r‖₊ / c)) ?_
    classical
    rw [OrliczSeqSpace.seqSingle_toFun, OrliczSeqSpace.seqSingle_toFun, Equiv.swap_apply_def]
    by_cases h0 : k = 0
    · subst h0; simp
    · by_cases hn : k = n; exacts [by subst hn; simp [h0, Ne.symm h0], by simp [h0, hn]]
  simp only [OrliczSeqSpace.norm_def, eLuxemburgNorm_def, lintegral_count]
  exact congrArg ENNReal.toReal (by simp_rw [heq])

private lemma tendsto_coord_zero_of_youngZeroThreshold_eq_zero (hF : IsYoungFunction F)
    (ha : youngZeroThreshold F = 0) (x : OrliczSeqSpace F hF) :
    Tendsto (fun k ↦ ‖x k‖₊) atTop (𝓝 0) := by
  let c : ℝ≥0 := ‖x‖₊ + 1; have hc : 0 < c := add_pos_of_nonneg_of_pos zero_le one_pos
  have hts : (∑' k, F (‖x k‖₊ / c)) < ∞ :=
    ((orliczSeqSpace_norm_le_iff_tsum_le_one hc).mp (by simp [c])).trans_lt ENNReal.one_lt_top
  have hF_t : Tendsto (fun N ↦ F (‖x N‖₊ / c)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_tail_tsum_ennreal hts)
      (fun _ ↦ zero_le) fun N ↦ by
        simpa using le_tsum (fun k ↦ if N ≤ k then F (‖x k‖₊ / c) else 0) N
  rw [tendsto_order]; refine ⟨fun _ hlt ↦ (not_lt_zero hlt).elim, fun ε hε ↦ ?_⟩
  filter_upwards [hF_t.eventually
    (Iio_mem_nhds (youngZeroThreshold_eq_zero_iff.mp ha _ (div_pos hε hc)))] with k hk
  by_contra! hge; exact hk.not_ge (hF.monotone (div_le_div_of_nonneg_right hge zero_le))

private lemma orliczModular_le_ofReal_norm_of_le_one (hF : IsYoungFunction F)
    {x : OrliczSeqSpace F hF} (hx : ‖x‖ ≤ 1) :
    orliczModular F x Measure.count ≤ ENNReal.ofReal ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [OrliczSeqSpace.zero_toFun, orliczModular_zero_of_map_zero hF.map_zero]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let c : ℝ≥0 := ⟨‖x‖, hx_pos.le⟩; have hc_pos : 0 < c := NNReal.coe_pos.mp hx_pos
  have hint : ∫⁻ k, F (‖x k‖₊ / c) ∂Measure.count ≤ 1 := by
    rw [lintegral_count]; exact (orliczSeqSpace_norm_le_iff_tsum_le_one hc_pos).mp le_rfl
  calc orliczModular F x Measure.count = ∫⁻ k, F (c * (‖x k‖₊ / c)) ∂Measure.count := by
        rw [orliczModular_def]; congr 1; ext k; rw [mul_div_cancel₀ _ hc_pos.ne']
    _ ≤ ∫⁻ k, (c : ℝ≥0∞) * F (‖x k‖₊ / c) ∂Measure.count :=
        lintegral_mono fun _ ↦ hF.map_mul_le (NNReal.coe_le_coe.mp hx) _
    _ ≤ ENNReal.ofReal ‖x‖ := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ENNReal.ofReal_coe_nnreal.symm]
        exact (mul_le_mul_of_nonneg_left hint zero_le).trans_eq (mul_one _)

/-- Modular-norm convergence in `OrliczSeqSpace F hF` under `SatisfiesDelta2AtZero F`. -/
theorem tendsto_zero_iff_tendsto_orliczModular (hF : IsYoungFunction F)
    (hΔ2 : SatisfiesDelta2AtZero F) {u : ℕ → OrliczSeqSpace F hF} :
    Tendsto u atTop (𝓝 0) ↔ Tendsto (fun n ↦ orliczModular F (u n) Measure.count) atTop (𝓝 0) := by
  refine ⟨fun hu ↦ ?_, fun hmod ↦ ?_⟩
  · have hnorm := tendsto_zero_iff_norm_tendsto_zero.mp hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hnorm)
      (Eventually.of_forall fun _ ↦ zero_le)
      ((hnorm.eventually (Iic_mem_nhds zero_lt_one)).mono fun _ ↦
        orliczModular_le_ofReal_norm_of_le_one hF)
  · obtain ⟨ha, K, t₀, ht₀, _, hK⟩ := hΔ2; rw [Metric.tendsto_atTop]; intro ε hε
    let c : ℝ≥0 := ⟨ε / 2, (half_pos hε).le⟩; have hc : 0 < c := NNReal.coe_pos.mp (half_pos hε)
    obtain ⟨m, hm⟩ := exists_nat_ge (1 / c)
    have h1c : 1 ≤ 2 ^ m * c :=
      (div_le_iff₀ hc).mp (hm.trans (mod_cast (Nat.lt_two_pow_self (n := m)).le))
    have hsm : (0 : ℝ≥0∞) < min (F (t₀ / 2 ^ m)) (((K ^ m + 1 : ℝ≥0) : ℝ≥0∞)⁻¹) :=
      lt_min (youngZeroThreshold_eq_zero_iff.mp ha _ (div_pos ht₀ (pow_pos two_pos m)))
        (ENNReal.inv_pos.mpr ENNReal.coe_ne_top)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hmod.eventually (Iio_mem_nhds hsm))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_zero_right]
    have hn1 : orliczModular F (u n).toFun Measure.count < F (t₀ / 2 ^ m) :=
      (mem_Iio.mp (hN n hn)).trans_le (min_le_left _ _)
    have hn2 : orliczModular F (u n).toFun Measure.count ≤ (((K ^ m + 1 : ℝ≥0) : ℝ≥0∞)⁻¹) :=
      (mem_Iio.mp (hN n hn)).le.trans (min_le_right _ _)
    have hcoord : ∀ k, 2 ^ m * ‖u n k‖₊ ≤ t₀ := fun k ↦
      ((lt_div_iff₀' (pow_pos two_pos m)).mp <| by_contra fun hge ↦ by
        rw [orliczModular_def, lintegral_count] at hn1
        exact ((le_tsum (fun j ↦ F ‖(u n).toFun j‖₊) k).trans_lt hn1).not_ge
          (hF.monotone (not_lt.mp hge))).le
    have hts : (∑' k, F (‖u n k‖₊ / c)) ≤ 1 := by
      rw [← lintegral_count]
      refine (lintegral_mono fun k ↦ (hF.monotone ((div_le_iff₀ hc).mpr <| by
        calc ‖u n k‖₊ = ‖u n k‖₊ * 1 := (mul_one _).symm
          _ ≤ ‖u n k‖₊ * (2 ^ m * c) := mul_le_mul_of_nonneg_left h1c zero_le
          _ = 2 ^ m * ‖u n k‖₊ * c := by ring)).trans
        (iterate_delta2_at_zero hK m (hcoord k))).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← orliczModular_def]
      exact ((mul_le_mul_of_nonneg_left hn2 zero_le).trans
        (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr le_self_add) zero_le)).trans_eq
        (ENNReal.mul_inv_cancel (by positivity) ENNReal.coe_ne_top)
    exact ((orliczSeqSpace_norm_le_iff_tsum_le_one hc).mpr hts).trans_lt (half_lt_self hε)

theorem sigmaFinPair_injective {m : ℕ → ℕ} :
    Function.Injective (fun i : Σ n : ℕ, Fin (m n) ↦ Nat.pair i.1 i.2.1) := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
  have hp := congrArg Nat.unpair h; simp only [Nat.unpair_pair, Prod.mk.injEq] at hp
  rcases hp with ⟨rfl, hj⟩; exact Sigma.ext rfl (heq_of_eq (Fin.ext hj))

theorem exists_nat_mul_mem_Icc {a r : ℝ≥0} (hr0 : 0 < r) (hle : r ≤ a) :
    ∃ m : ℕ, m ≠ 0 ∧ a ≤ m * r ∧ (m : ℝ≥0) * r ≤ 2 * a :=
  ⟨⌊a / r⌋₊ + 1, Nat.succ_ne_zero _,
    ((div_lt_iff₀ hr0).mp (by simpa using Nat.lt_floor_add_one (a / r))).le,
    calc ((⌊a / r⌋₊ + 1 : ℕ) : ℝ≥0) * r = ⌊a / r⌋₊ * r + r := by push_cast; ring
      _ ≤ a + a := add_le_add ((le_div_iff₀ hr0).mp (Nat.floor_le zero_le)) hle
      _ = 2 * a := (two_mul a).symm⟩

theorem exists_block_orliczSeqSpace (hF : IsYoungFunction F) {m : ℕ → ℕ} {t : ℕ → ℝ≥0}
    {emb : (Σ n : ℕ, Fin (m n)) → ℕ} (hemb : Function.Injective emb)
    (hmod : (∑' n : ℕ, (m n : ℝ≥0∞) * F (t n)) < ∞) :
    ∃ y : OrliczSeqSpace F hF, (∀ i, y (emb i) = (t i.1 : ℝ)) ∧
      ∀ k, (¬ ∃ i, emb i = k) → y k = 0 := by
  classical
  let yfn : ℕ → ℝ := Function.extend emb (fun i ↦ (t i.1 : ℝ)) 0
  have hy_emb : ∀ i, yfn (emb i) = (t i.1 : ℝ) := hemb.extend_apply _ _
  have hy_out : ∀ k, (¬ ∃ i, emb i = k) → yfn k = 0 := fun k hk ↦ Function.extend_apply' _ _ _ hk
  have hy_lt : orliczModular F yfn Measure.count < ∞ := by
    rw [orliczModular_def, lintegral_count, tsum_eq_iSup_sum]
    refine (iSup_le fun s ↦ ?_).trans_lt hmod
    let s' := s.preimage emb hemb.injOn
    calc ∑ k ∈ s, F ‖yfn k‖₊ = ∑ k ∈ s'.image emb, F ‖yfn k‖₊ :=
          (Finset.sum_subset (Finset.image_preimage emb s hemb.injOn ▸ Finset.filter_subset _ s)
            fun k hk hkn ↦ by
              simp [hy_out k fun ⟨i, hi⟩ ↦ hkn (Finset.mem_image.mpr
                ⟨i, Finset.mem_preimage.mpr (hi ▸ hk), hi⟩), hF.map_zero]).symm
      _ = ∑ i ∈ s', F (t i.1) :=
          (Finset.sum_image hemb.injOn).trans (Finset.sum_congr rfl fun i _ ↦ by simp [hy_emb])
      _ ≤ ∑' i : Σ n, Fin (m n), F (t i.1) := sum_le_tsum s'
      _ = ∑' n, (m n : ℝ≥0∞) * F (t n) := by rw [tsum_sigma']; simp [tsum_fintype]
  exact ⟨⟨yfn, memOrlicz_iff.mpr ⟨aesm_count yfn,
    eLuxemburgNorm_lt_top_of_orliczModular_lt_top hF hy_lt⟩⟩, hy_emb, hy_out⟩

/-- Sequential order continuity of `OrliczSeqSpace F hF` holds iff `SatisfiesDelta2AtZero F`. -/
theorem isSeqOrderContinuous_orliczSeqSpace_iff (hF : IsYoungFunction F) :
    IsSeqOrderContinuous ℕ (OrliczSeqSpace F hF) ↔ SatisfiesDelta2AtZero F := by
  refine ⟨fun hOC ↦ ?_, fun hΔ2 ↦ ?_⟩
  · have ha : youngZeroThreshold F = 0 := by
      rw [youngZeroThreshold_eq_zero_iff]; intro a ha_pos; by_contra hle
      have hFa : F a = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
      let x : OrliczSeqSpace F hF := ⟨fun _ ↦ (a : ℝ),
        (memOrlicz_count_iff_exists_tsum_lt_top hF _).mpr ⟨1, one_pos, by simp [hFa]⟩⟩
      let u (n : ℕ) : OrliczSeqSpace F hF := (a : ℝ) • seqSingle ℕ (OrliczSeqSpace F hF) n
      have hnn : ∀ n, IsSeqNonneg ℕ (u n) := fun n ↦ isSeqNonneg_iff.mpr fun k ↦ by
        classical rw [coe_smul, seqSingle_apply]; split_ifs <;> positivity
      have hdisj : Pairwise fun m n ↦ IsSeqDisjoint ℕ (u m) (u n) := fun m n hmn ↦
        isSeqDisjoint_iff_eq_zero_or_eq_zero.mpr fun k ↦ by
          classical rw [coe_smul, coe_smul, seqSingle_apply, seqSingle_apply]
          by_cases hk : k = m; exacts [.inr (by subst hk; simp [hmn]), .inl (by simp [hk])]
      have hdom : ∀ n k, u n k ≤ |x k| := fun n k ↦ by
        classical
        change (a : ℝ) * (seqSingle ℕ (OrliczSeqSpace F hF) n).toFun k ≤ |x.toFun k|
        dsimp [x]
        rw [OrliczSeqSpace.seqSingle_toFun, abs_of_nonneg a.coe_nonneg]
        split_ifs <;> simp
      have htend := isSeqOrderContinuous_iff.mp hOC x u hnn hdisj hdom
      have hc : ∀ n, ‖u n‖ = (a : ℝ) * ‖seqSingle ℕ (OrliczSeqSpace F hF) 0‖ := fun n ↦ by
        rw [norm_smul, Real.norm_of_nonneg a.coe_nonneg, norm_seqSingle_orliczSeqSpace_eq hF n]
      simp_rw [hc] at htend
      exact (mul_pos (NNReal.coe_pos.mpr ha_pos)
        (norm_seqSingle_pos (Γ := ℕ) (E := OrliczSeqSpace F hF) 0)).ne
        (tendsto_nhds_unique htend tendsto_const_nhds)
    refine ⟨ha, ?_⟩; by_contra hnot; push Not at hnot
    let p2 (k : ℕ) : ℝ≥0 := (1 / 2) ^ k
    have hp2_e : ∀ k, (p2 k : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) ^ k := fun k ↦ by
      simp [p2, ENNReal.coe_pow, ENNReal.inv_pow]
    have hδ_ex : ∀ n : ℕ, ∃ δ : ℝ≥0, 0 < δ ∧ F (2 * δ) ≤ (p2 (n + 2) : ℝ≥0∞) := fun n ↦ by
      have hpos : (0 : ℝ≥0∞) < ((1 / 2 : ℝ≥0) ^ (n + 2) : ℝ≥0) :=
        ENNReal.coe_pos.mpr (pow_pos (by norm_num) (n + 2))
      obtain ⟨δ', hδ', hlt⟩ := exists_pos_apply_lt_young hF hpos
      refine ⟨δ' / 2, half_pos hδ', ?_⟩
      rw [mul_div_cancel₀ _ two_ne_zero]
      exact hlt.le.trans_eq (congrArg ENNReal.ofNNReal rfl)
    choose δ hδ_pos hδ_le using hδ_ex
    choose t ht_le ht_gt using fun n ↦ hnot (2 ^ (n + 2)) (δ n) (hδ_pos n)
      ((hF.monotone (le_mul_of_one_le_left zero_le one_le_two)).trans_lt
        ((hδ_le n).trans_lt ENNReal.coe_lt_top))
    have hFt_le : ∀ n, F (t n) ≤ (p2 (n + 2) : ℝ≥0∞) := fun n ↦
      (hF.monotone ((le_mul_of_one_le_left zero_le one_le_two).trans
        (mul_le_mul_of_nonneg_left (ht_le n) zero_le))).trans (hδ_le n)
    have hm_ex : ∀ n : ℕ, ∃ m : ℕ, m ≠ 0 ∧ (p2 (n + 2) : ℝ≥0∞) ≤ m * F (t n) ∧
        (m : ℝ≥0∞) * F (t n) ≤ (p2 (n + 1) : ℝ≥0∞) := fun n ↦ by
      have hpos : 0 < F (t n) := youngZeroThreshold_eq_zero_iff.mp ha (t n)
        (pos_iff_ne_zero.mpr fun h0 ↦ by have := ht_gt n; simp [h0, hF.map_zero] at this)
      lift F (t n) to ℝ≥0 using ((hFt_le n).trans_lt ENNReal.coe_lt_top).ne with r hr
      obtain ⟨m, hm0, hlo, hhi⟩ := exists_nat_mul_mem_Icc
        (ENNReal.coe_pos.mp (hr ▸ hpos)) (ENNReal.coe_le_coe.mp (hr ▸ hFt_le n))
      have h2p : 2 * p2 (n + 2) = p2 (n + 1) := by
        dsimp [p2]; rw [← NNReal.coe_inj]; push_cast; rw [pow_succ]; ring
      exact ⟨m, hm0, by exact_mod_cast hlo, by exact_mod_cast hhi.trans_eq h2p⟩
    choose m hm0 hm_lo hm_hi using hm_ex
    let emb : (Σ n : ℕ, Fin (m n)) → ℕ := fun i ↦ Nat.pair i.1 i.2.1
    obtain ⟨x, hx_emb, hx_out⟩ := exists_block_orliczSeqSpace hF sigmaFinPair_injective
      (lt_of_le_of_lt (tsum_le_tsum hm_hi) (by
        simp_rw [hp2_e, pow_succ, mul_comm _ (1 / 2 : ℝ≥0∞), ENNReal.tsum_mul_left,
          ENNReal.tsum_geometric]; norm_num
        rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]; exact ENNReal.one_lt_top))
    let u (n : ℕ) := seqRestrictCLM ℕ (OrliczSeqSpace F hF) {k | (Nat.unpair k).1 = n} x
    have hx_nn : IsSeqNonneg ℕ x := isSeqNonneg_iff.mpr fun k ↦ by
      by_cases h : ∃ i, emb i = k
      · obtain ⟨i, rfl⟩ := h; change 0 ≤ x (emb i); rw [hx_emb]; positivity
      · change 0 ≤ x k; rw [hx_out k h]
    have hdisj : Pairwise fun n₁ n₂ ↦ IsSeqDisjoint ℕ (u n₁) (u n₂) := fun n₁ n₂ hne ↦
      isSeqDisjoint_iff_eq_zero_or_eq_zero.mpr fun k ↦ by
        by_cases hk : (Nat.unpair k).1 = n₁
        exacts [.inr (seqRestrictCLM_apply_of_notMem x (by simpa [hk] using hne)),
          .inl (seqRestrictCLM_apply_of_notMem x hk)]
    have hdom : ∀ n k, u n k ≤ |x k| := fun n k ↦ by
      classical
      have h := seqRestrictCLM_apply (Γ := ℕ) (E := OrliczSeqSpace F hF)
        {k | (Nat.unpair k).1 = n} x k
      change (seqRestrictCLM ℕ (OrliczSeqSpace F hF) {k | (Nat.unpair k).1 = n} x) k = _ at h
      split_ifs at h with hk
      · rw [show u n k = x k from h]; exact le_abs_self _
      · rw [show u n k = 0 from h]; exact abs_nonneg _
    have hu_gt : ∀ n, (1 / 2 : ℝ) < ‖u n‖ := fun n ↦ by
      by_contra! hle
      have hint := (orliczSeqSpace_norm_le_iff_tsum_le_one (x := u n) (c := 1 / 2)
        (by norm_num)).mp (by simpa using hle)
      let s : Finset ℕ := (Finset.univ : Finset (Fin (m n))).map
        ⟨fun j ↦ emb ⟨n, j⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp
          (sigmaFinPair_injective h)).2⟩
      have hrow : F (2 * t n) * (m n : ℝ≥0∞) ≤ 1 := by
        refine (mul_comm (F (2 * t n)) (m n : ℝ≥0∞)).trans_le
          ((le_of_eq ?_).trans ((sum_le_tsum s).trans hint))
        dsimp only [s]; rw [Finset.sum_map]
        have hc : ∀ j : Fin (m n), F (‖(u n) (emb ⟨n, j⟩)‖₊ / (1 / 2)) = F (2 * t n) := fun j ↦ by
          have hv : u n (emb ⟨n, j⟩) = (t n : ℝ) :=
            (seqRestrictCLM_apply_of_mem x (by simp [emb])).trans (hx_emb ⟨n, j⟩)
          rw [hv, NNReal.nnNorm_eq]; congr 1; rw [← NNReal.coe_inj]; push_cast; ring
        exact ((Finset.sum_congr rfl fun j _ ↦ hc j).trans
          (by simp [Finset.sum_const, nsmul_eq_mul])).symm
      exact (lt_of_le_of_lt (by
        calc (1 : ℝ≥0∞) = ((2 ^ (n + 2) * p2 (n + 2) : ℝ≥0) : ℝ≥0∞) := by
              rw [← ENNReal.coe_one]; congr 1; dsimp [p2]; rw [← NNReal.coe_inj]; push_cast
              rw [← mul_pow]; norm_num
          _ ≤ ((2 ^ (n + 2) : ℝ≥0) : ℝ≥0∞) * ((m n : ℝ≥0∞) * F (t n)) := by
              rw [ENNReal.coe_mul]; exact mul_le_mul_of_nonneg_left (hm_lo n) zero_le
          _ = (((2 ^ (n + 2) : ℝ≥0) : ℝ≥0∞) * F (t n)) * (m n : ℝ≥0∞) := by ring)
        (ENNReal.mul_lt_mul_left (Nat.cast_ne_zero.mpr (hm0 n)) (ENNReal.natCast_ne_top (m n))
          (ht_gt n))).not_ge hrow
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      (isSeqOrderContinuous_iff.mp hOC x u (fun _ ↦ isSeqNonneg_seqRestrictCLM _ hx_nn) hdisj hdom)
      (1 / 2) (by norm_num)
    exact (by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN N le_rfl :
      ‖u N‖ < 1 / 2).not_ge (hu_gt N).le
  · rw [isSeqOrderContinuous_iff]; intro x u hnn hdisj hdom
    let d : ℝ≥0 := ‖x‖₊ + 1; have hd : 0 < d := add_pos_of_nonneg_of_pos zero_le one_pos
    have htd : (∑' k, F (‖x k‖₊ / d)) ≤ 1 :=
      (orliczSeqSpace_norm_le_iff_tsum_le_one hd).mp (by simp [d])
    let v (n : ℕ) : OrliczSeqSpace F hF := (d : ℝ)⁻¹ • u n
    have hmod_eq : ∀ n, orliczModular F (v n) Measure.count = ∑' k, F (‖u n k‖₊ / d) := fun n ↦ by
      rw [orliczModular_def, lintegral_count]; refine tsum_congr fun k ↦ congrArg F ?_
      change ‖((d : ℝ)⁻¹ • u n).toFun k‖₊ = ‖(u n).toFun k‖₊ / d
      rw [smul_toFun_apply, nnNorm_mul, nnNorm_inv, NNReal.nnNorm_eq, div_eq_inv_mul]
    have hcol : ∀ k, (∑' n, F (‖u n k‖₊ / d)) ≤ F (‖x k‖₊ / d) := fun k ↦ by
      by_cases hex : ∃ n, u n k ≠ 0
      · obtain ⟨n₀, hn₀⟩ := hex
        rw [tsum_eq_single n₀ fun n hn ↦ by
          have h0 : u n k = 0 :=
            (isSeqDisjoint_iff_eq_zero_or_eq_zero.mp (hdisj hn) k).resolve_right hn₀
          simp [h0, hF.map_zero]]
        refine hF.monotone (div_le_div_of_nonneg_right ?_ zero_le)
        have hle_abs : |(u n₀).toFun k| ≤ |x.toFun k| := by
          have hnn0 : 0 ≤ (u n₀).toFun k := isSeqNonneg_iff.mp (hnn n₀) k
          exact (abs_of_nonneg hnn0).symm ▸ hdom n₀ k
        exact NNReal.coe_le_coe.mp (by simpa [coe_nnNorm, Real.norm_eq_abs] using hle_abs)
      · push Not at hex; simp [hex, hF.map_zero]
    have hsum_lt : (∑' n, orliczModular F (v n) Measure.count) < ∞ := by
      simp_rw [hmod_eq]; rw [tsum_comm]
      exact ((tsum_le_tsum hcol).trans htd).trans_lt ENNReal.one_lt_top
    have hv0 := (tendsto_zero_iff_tendsto_orliczModular hF hΔ2).mpr
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum_lt.ne)
    exact tendsto_zero_iff_norm_tendsto_zero.mp
      (by simpa [v, smul_smul, hd.ne'] using hv0.const_smul (d : ℝ))

/-- `OrliczSeqSpace F hF` is separable if and only if `SatisfiesDelta2AtZero F`. -/
theorem separableSpace_orliczSeqSpace_iff (hF : IsYoungFunction F) :
    SeparableSpace (OrliczSeqSpace F hF) ↔ SatisfiesDelta2AtZero F :=
  (separableSpace_iff_isSeqOrderContinuous (Γ := ℕ)).trans
    (isSeqOrderContinuous_orliczSeqSpace_iff hF)

/-- Unit-sphere modular attainment `‖x‖ = 1 ↔ orliczModular F x Measure.count = 1` when
`SatisfiesDelta2AtZero F` and `1 ≤ youngAtFiniteThreshold F`. -/
theorem norm_eq_one_iff_modular_eq_one (hF : IsYoungFunction F) (hΔ2 : SatisfiesDelta2AtZero F)
    (hb : 1 ≤ youngAtFiniteThreshold F) (x : OrliczSeqSpace F hF) :
    ‖x‖ = 1 ↔ orliczModular F x Measure.count = 1 := by
  refine ⟨fun hx1 ↦ ?_, fun hmod1 ↦ ?_⟩
  · have hle : orliczModular F x Measure.count ≤ 1 := by
      rw [orliczModular_def, lintegral_count]
      simpa using (orliczSeqSpace_norm_le_iff_tsum_le_one (x := x) one_pos).mp hx1.le
    rcases lt_or_eq_of_le hle with hlt | heq; swap; · exact heq
    exfalso; obtain ⟨ha, K, t₀, ht₀, _, hK⟩ := hΔ2
    lift orliczModular F x Measure.count to ℝ≥0 using
      (hlt.trans ENNReal.one_lt_top).ne with m hm
    have hm1 : m < 1 := ENNReal.coe_lt_one_iff.mp (hm ▸ hlt)
    let η : ℝ≥0 := (1 - m) / 2; have hη : 0 < η := half_pos (tsub_pos_of_lt hm1)
    have hmη : (m : ℝ≥0∞) + η + η = 1 := by
      rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_one, ENNReal.coe_inj,
        ← NNReal.coe_inj]
      dsimp [η]; push_cast [hm1.le]; ring
    have hlt_b : ∀ k, (‖x k‖₊ : ℝ≥0∞) < youngFiniteThreshold F := fun k ↦ by_contra fun hge ↦ by
      have hF_ge : youngAtFiniteThreshold F ≤ F ‖x k‖₊ := iSup₂_le fun t ht ↦
        hF.monotone (ENNReal.coe_le_coe.mp ((le_iSup₂_of_le t ht le_rfl).trans (not_lt.mp hge)))
      have hF_le : F ‖x k‖₊ ≤ orliczModular F x Measure.count := by
        rw [orliczModular_def, lintegral_count]; exact le_tsum (fun j ↦ F ‖x j‖₊) k
      exact hlt.not_ge (hb.trans (hF_ge.trans (hF_le.trans_eq hm.symm)))
    have hts : (∑' k, F ‖x k‖₊) < ∞ := by
      rw [← lintegral_count, ← orliczModular_def]; exact hm ▸ ENNReal.coe_lt_top
    have htail0 : Tendsto (fun N ↦ (K : ℝ≥0∞) * ∑' k, if N ≤ k then F ‖x k‖₊ else 0)
        atTop (𝓝 0) := by
      simpa using
        ENNReal.Tendsto.const_mul (tendsto_tail_tsum_ennreal hts) (.inr ENNReal.coe_ne_top)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (((tendsto_coord_zero_of_youngZeroThreshold_eq_zero hF ha x).eventually
        (Iic_mem_nhds (half_pos ht₀))).and
        (htail0.eventually (Iio_mem_nhds (ENNReal.coe_pos.mpr hη))))
    let c (n : ℕ) : ℝ≥0 := 1 - (1 / 2) ^ (n + 1)
    have hc_ge : ∀ n, (1 / 2 : ℝ≥0) ≤ c n := fun n ↦ by
      have hhalf : (1 / 2 : ℝ≥0) = 1 - 1 / 2 := by rw [← NNReal.coe_inj]; push_cast; norm_num
      have hpow_le : (1 / 2 : ℝ≥0) ^ (n + 1) ≤ (1 / 2 : ℝ≥0) := by
        simpa using pow_le_pow_of_le_one (zero_le : (0 : ℝ≥0) ≤ 1 / 2) (by norm_num)
          (Nat.le_add_left 1 n)
      exact hhalf.trans_le (tsub_le_tsub_left hpow_le 1)
    have hc_pos : ∀ n, 0 < c n := fun n ↦ (by norm_num : (0 : ℝ≥0) < 1 / 2).trans_le (hc_ge n)
    have hc_lt1 : ∀ n, c n < 1 := fun n ↦ tsub_lt_self one_pos (pow_pos (by norm_num) _)
    have hc_t : Tendsto c atTop (𝓝 1) := by
      have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ≥0) - ((1 / 2 : ℝ≥0) ^ (n + 1))) atTop
          (𝓝 ((1 : ℝ≥0) - 0)) :=
        tendsto_const_nhds.sub ((tendsto_pow_atTop_nhds_zero_of_lt_one
          (zero_le : (0 : ℝ≥0) ≤ 1 / 2) (by norm_num)).comp (tendsto_add_atTop_nat 1))
      simpa [c] using hsub
    have hhead : Tendsto (fun n ↦ ∑ k ∈ Finset.range N₀, F (‖x k‖₊ / c n)) atTop
        (𝓝 (∑ k ∈ Finset.range N₀, F ‖x k‖₊)) :=
      tendsto_sum_finset (Finset.range N₀) fun k _ ↦ by
        have hcont := (continuousAt_of_lt_youngFiniteThreshold hF (by simpa using hlt_b k)).comp
          (continuousAt_const.div continuousAt_id one_ne_zero)
        simpa [Function.comp_def, div_one] using hcont.tendsto.comp hc_t
    have hhd_lt : (∑ k ∈ Finset.range N₀, F ‖x k‖₊) < (m : ℝ≥0∞) + η := by
      refine (le_trans (sum_le_tsum (Finset.range N₀)) ?_).trans_lt
        (ENNReal.lt_add_right ENNReal.coe_ne_top (ENNReal.coe_ne_zero.mpr hη.ne'))
      rw [← lintegral_count, ← orliczModular_def, hm]
    obtain ⟨n, hn⟩ := (hhead.eventually (Iio_mem_nhds hhd_lt)).exists
    have htl : (∑' k, if N₀ ≤ k then F (‖x k‖₊ / c n) else 0) ≤ η := by
      have hmul_le : (K : ℝ≥0∞) * ∑' k : ℕ, (if N₀ ≤ k then F ‖x k‖₊ else 0) ≤ (η : ℝ≥0∞) :=
        (mem_Iio.mp (hN₀ N₀ le_rfl).2).le
      refine (tsum_le_tsum (g := fun k ↦ if N₀ ≤ k then (K : ℝ≥0∞) * F ‖x k‖₊ else 0)
        fun k ↦ ?_).trans ?_
      · by_cases hk : N₀ ≤ k
        · simp only [hk, ↓reduceIte]
          have hdiv : ‖x.toFun k‖₊ / c n ≤ 2 * ‖x.toFun k‖₊ := by
            rw [div_le_iff₀ (hc_pos n)]
            calc ‖x.toFun k‖₊ = 2 * ‖x.toFun k‖₊ * (1 / 2) := by ring
              _ ≤ 2 * ‖x.toFun k‖₊ * c n := mul_le_mul_of_nonneg_left (hc_ge n) zero_le
          exact (hF.monotone hdiv).trans
            (hK _ ((mem_Iic.mp (hN₀ k hk).1).trans (half_le_self ht₀.le)))
        · simp [hk]
      · calc ∑' k : ℕ, (if N₀ ≤ k then (K : ℝ≥0∞) * F ‖x k‖₊ else 0)
            = ∑' k : ℕ, (K : ℝ≥0∞) * (if N₀ ≤ k then F ‖x k‖₊ else 0) :=
              tsum_congr fun k ↦ by split_ifs <;> simp
          _ = (K : ℝ≥0∞) * ∑' k : ℕ, (if N₀ ≤ k then F ‖x k‖₊ else 0) := ENNReal.tsum_mul_left
          _ ≤ (η : ℝ≥0∞) := hmul_le
    have htot : (∑' k, F (‖x k‖₊ / c n)) ≤ 1 := by
      rw [tsum_eq_sum_range_add_tail _ N₀]
      exact (add_le_add (mem_Iio.mp hn).le htl).trans_eq hmη
    exact (NNReal.coe_lt_one.mpr (hc_lt1 n)).not_ge
      (hx1 ▸ (orliczSeqSpace_norm_le_iff_tsum_le_one (hc_pos n)).mpr htot)
  · have hle1 : ‖x‖ ≤ 1 := by
      simpa using (orliczSeqSpace_norm_le_iff_tsum_le_one (x := x) one_pos).mpr
        (by rw [← lintegral_count]; simpa [orliczModular_def] using hmod1.le)
    exact le_antisymm hle1
      (ENNReal.one_le_ofReal.mp (hmod1 ▸ orliczModular_le_ofReal_norm_of_le_one hF hle1))

/-- Strict monotonicity of `OrliczSeqSpace F hF` under `SatisfiesDelta2AtZero F`
and `1 ≤ F(b_F)`. -/
theorem isStrictlyMonotone_orliczSeqSpace (hF : IsYoungFunction F)
    (hΔ2 : SatisfiesDelta2AtZero F) (hb : 1 ≤ youngAtFiniteThreshold F) :
    IsStrictlyMonotone ℕ (OrliczSeqSpace F hF) := by
  rw [isStrictlyMonotone_iff_forall]; intro k₀; by_contra hnot
  obtain ⟨a, _, ha1, hak₀, ha'1⟩ := exists_norm_eq_one_of_not_isStrictlyMonotoneAt hnot
  let a' := seqRestrictCLM ℕ (OrliczSeqSpace F hF) ({k₀}ᶜ : Set ℕ) a
  have hsp : orliczModular F a Measure.count = orliczModular F a' Measure.count + F ‖a k₀‖₊ := by
    rw [orliczModular_def, orliczModular_def, lintegral_count, lintegral_count,
      ← tsum_ite_eq k₀ (fun _ ↦ F ‖a k₀‖₊), ← tsum_add]; refine tsum_congr fun k ↦ ?_
    by_cases hk : k = k₀
    · subst hk; have h0 : a' k = 0 := seqRestrictCLM_apply_of_notMem a (by simp)
      change F ‖a k‖₊ = F ‖a' k‖₊ + if k = k then F ‖a k‖₊ else 0; simp [h0, hF.map_zero]
    · have hm : a' k = a k := seqRestrictCLM_apply_of_mem a (by simpa using hk)
      change F ‖a k‖₊ = F ‖a' k‖₊ + if k = k₀ then F ‖a k₀‖₊ else 0; simp [hm, hk]
  rw [(norm_eq_one_iff_modular_eq_one hF hΔ2 hb a).mp ha1,
    (norm_eq_one_iff_modular_eq_one hF hΔ2 hb a').mp ha'1] at hsp
  exact (youngZeroThreshold_eq_zero_iff.mp hΔ2.1 _ (nnNorm_pos.mpr hak₀.ne')).ne
    ((ENNReal.add_left_inj ENNReal.one_ne_top).mp (by rw [zero_add, add_comm]; exact hsp))

/-- Pointwise Kadets--Klee property (`H(point-wise)`) of `OrliczSeqSpace F hF` when
`SatisfiesDelta2AtZero F` and `1 ≤ youngAtFiniteThreshold F`. -/
theorem tendsto_of_tendsto_pointwise_orliczSeqSpace (hF : IsYoungFunction F)
    (hΔ2 : SatisfiesDelta2AtZero F) (hb : 1 ≤ youngAtFiniteThreshold F)
    {u : ℕ → OrliczSeqSpace F hF} {x : OrliczSeqSpace F hF}
    (hu : ∀ n, ‖u n‖ = 1) (hx : ‖x‖ = 1)
    (hpt : ∀ k, Tendsto (fun n ↦ u n k) atTop (𝓝 (x k))) : Tendsto u atTop (𝓝 x) := by
  have hmu : ∀ n, orliczModular F (u n) Measure.count = 1 :=
    fun n ↦ (norm_eq_one_iff_modular_eq_one hF hΔ2 hb (u n)).mp (hu n)
  have hmx : orliczModular F x Measure.count = 1 :=
    (norm_eq_one_iff_modular_eq_one hF hΔ2 hb x).mp hx
  let w (n : ℕ) : OrliczSeqSpace F hF := (1 / 2 : ℝ) • (u n - x)
  have hhalf_e : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
    simp only [one_div]; exact ENNReal.inv_two_add_inv_two
  have hw_bd : ∀ n k, F ‖w n k‖₊ ≤ (1 / 2 : ℝ≥0∞) * F ‖u n k‖₊ + (1 / 2 : ℝ≥0∞) * F ‖x k‖₊ :=
    fun n k ↦ by
      have hle : ‖w n k‖₊ ≤ (1 / 2 : ℝ≥0) * ‖u n k‖₊ + (1 / 2 : ℝ≥0) * ‖x k‖₊ := by
        rw [← NNReal.coe_le_coe]; push_cast
        simp only [w, OrliczSeqSpace.smul_toFun, OrliczSeqSpace.sub_toFun, Pi.smul_apply,
          Pi.sub_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
          show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
        linarith [abs_sub ((u n).toFun k) (x.toFun k)]
      exact (hF.monotone hle).trans (by
        have hc := hF.convex_le (a := ‖u n k‖₊) (b := ‖x k‖₊)
          (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)
        rwa [ENNReal.coe_div two_ne_zero, ENNReal.coe_one, ENNReal.coe_ofNat] at hc)
  have hFu_t : ∀ k, Tendsto (fun n ↦ F ‖u n k‖₊) atTop (𝓝 (F ‖x k‖₊)) := fun k ↦ by
    have hnn_t := (continuous_nnNorm.tendsto (x k)).comp (hpt k)
    rcases lt_or_ge (‖x k‖₊ : ℝ≥0∞) (youngFiniteThreshold F) with hlt_b | hge_b
    · exact (continuousAt_of_lt_youngFiniteThreshold hF hlt_b).tendsto.comp hnn_t
    · refine (hF.continuousWithinAt_Iic ‖x k‖₊).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hnn_t (Eventually.of_forall
          fun n ↦ ENNReal.coe_le_coe.mp ((le_iSup₂_of_le _ ?_ le_rfl).trans hge_b)))
      have hmn := hmu n; rw [orliczModular_def, lintegral_count] at hmn
      exact (le_tsum (fun j ↦ F ‖(u n).toFun j‖₊) k).trans_lt (hmn ▸ ENNReal.one_lt_top)
  have hFw_t : ∀ k, Tendsto (fun n ↦ F ‖w n k‖₊) atTop (𝓝 0) := fun k ↦ by
    have h0 : Tendsto (fun n ↦ w n k) atTop (𝓝 0) := by
      simpa [w] using ((hpt k).sub_const (x k)).const_mul (1 / 2 : ℝ)
    have hw_pt : Tendsto (fun n ↦ ‖w n k‖₊) atTop (𝓝 0) := by
      simpa only [Function.comp_def, nnNorm_zero] using (continuous_nnNorm.tendsto (0 : ℝ)).comp h0
    simpa [Function.comp_def, hF.map_zero] using (continuousAt_of_lt_youngFiniteThreshold hF
      (ENNReal.coe_zero.symm ▸ youngFiniteThreshold_pos hF)).tendsto.comp hw_pt
  let g (n k : ℕ) : ℝ≥0∞ :=
    ((1 / 2 : ℝ≥0∞) * F ‖u n k‖₊ + (1 / 2 : ℝ≥0∞) * F ‖x k‖₊) - F ‖w n k‖₊
  have hg_t : ∀ k, Tendsto (fun n ↦ g n k) atTop (𝓝 (F ‖x k‖₊)) := fun k ↦ by
    have hFx_top : F ‖x k‖₊ ≠ ∞ := ((show F ‖x k‖₊ ≤ orliczModular F x Measure.count by
      rw [orliczModular_def, lintegral_count]; exact le_tsum (fun j ↦ F ‖x j‖₊) k).trans_lt
      (hmx ▸ ENNReal.one_lt_top)).ne
    have hs := (ENNReal.Tendsto.const_mul (hFu_t k)
      (.inr (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ∞))).add
      (tendsto_const_nhds (x := (1 / 2 : ℝ≥0∞) * F ‖x k‖₊))
    rw [← add_mul, hhalf_e, one_mul] at hs
    simpa only [g, tsub_zero] using ENNReal.Tendsto.sub hs (hFw_t k) (.inl hFx_top)
  have hg_int : ∀ n, ∫⁻ k, g n k ∂Measure.count = 1 - orliczModular F (w n) Measure.count :=
    fun n ↦ ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top <| by
      rw [orliczModular_def, ← lintegral_add_left (measurable_of_countable _),
        lintegral_congr (fun k ↦ tsub_add_cancel_of_le (hw_bd n k)),
        lintegral_add_left (measurable_of_countable _),
        lintegral_const_mul _ (measurable_of_countable _),
        lintegral_const_mul _ (measurable_of_countable _),
        ← orliczModular_def, ← orliczModular_def, hmu n, hmx, mul_one, hhalf_e]
  have hfatou : (1 : ℝ≥0∞) ≤ Filter.liminf (fun n ↦ 1 - orliczModular F (w n) Measure.count)
      atTop := by
    conv_lhs => rw [← hmx, orliczModular_def]
    exact (lintegral_congr fun k ↦ (hg_t k).liminf_eq.symm).trans_le
      ((lintegral_liminf_le fun _ ↦ measurable_of_countable _).trans_eq (by simp_rw [hg_int]))
  have hw_mod : Tendsto (fun n ↦ orliczModular F (w n) Measure.count) atTop (𝓝 0) := by
    rw [tendsto_order]
    refine ⟨fun _ hlt ↦ (not_lt_zero hlt).elim, fun ε hε ↦ by_contra fun hn ↦ ?_⟩
    exact (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
      (lt_min hε (by norm_num : (0 : ℝ≥0∞) < 1 / 2)).ne').not_ge
      (hfatou.trans (liminf_le_of_frequently_le' ((Filter.not_eventually.mp hn).mono fun _ hge ↦
        tsub_le_tsub_left ((min_le_left _ _).trans (not_lt.mp hge)) 1)))
  exact tendsto_sub_nhds_zero_iff.mp <| by
    simpa [w, smul_smul] using
      ((tendsto_zero_iff_tendsto_orliczModular hF hΔ2).mpr hw_mod).const_smul (2 : ℝ)

end OrderContinuityAndPointwiseKK

section PowerYoungWitnesses

/-- `powerYoung 2` is finite-valued on `ℝ≥0`. -/
theorem powerYoung_two_finite : ∀ t : ℝ≥0, powerYoung 2 t < ∞ := fun t ↦ by
  rw [powerYoung_apply]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top

/-- Every power Young function `powerYoung p` (`1 ≤ p`) satisfies `SatisfiesDelta2AtZero`. -/
theorem satisfiesDelta2AtZero_powerYoung {p : ℝ} (hp : 1 ≤ p) :
    SatisfiesDelta2AtZero (powerYoung p) := by
  obtain ⟨K, hK⟩ := satisfiesDelta2_iff.mp (satisfiesDelta2_powerYoung (zero_le_one.trans hp))
  refine ⟨youngZeroThreshold_eq_zero_iff.mpr fun t ht ↦ ?_, K, 1, one_pos, ?_, fun t _ ↦ hK t⟩
  · rw [powerYoung_apply]
    exact ENNReal.rpow_pos (ENNReal.coe_pos.mpr ht) ENNReal.coe_ne_top
  · rw [powerYoung_apply, ENNReal.coe_one, ENNReal.one_rpow]
    exact ENNReal.one_lt_top

/-- `youngAtFiniteThreshold (powerYoung 2) = ∞`, hence at least `1`. -/
theorem youngAtFiniteThreshold_powerYoung_two_eq_top :
    youngAtFiniteThreshold (powerYoung 2) = ∞ := by
  refine youngAtFiniteThreshold_eq_top_of_eq_top (isYoungFunction_powerYoung (by norm_num)) ?_
  refine eq_top_iff.mpr ?_
  rw [youngFiniteThreshold_def]
  exact ENNReal.le_of_forall_nnreal_lt fun r _ ↦ le_iSup₂_of_le r (powerYoung_two_finite r) le_rfl

/-- `1 ≤ youngAtFiniteThreshold (powerYoung 2)`. -/
theorem youngAtFiniteThreshold_powerYoung_two : 1 ≤ youngAtFiniteThreshold (powerYoung 2) :=
  youngAtFiniteThreshold_powerYoung_two_eq_top ▸ le_top

/-- Unconditional witness instantiating `norm_eq_one_iff_modular_eq_one` on `powerYoung 2`. -/
theorem norm_eq_one_iff_modular_eq_one_powerYoung_two
    (x : OrliczSeqSpace (powerYoung 2) (isYoungFunction_powerYoung (by norm_num))) :
    ‖x‖ = 1 ↔ orliczModular (powerYoung 2) x Measure.count = 1 :=
  norm_eq_one_iff_modular_eq_one (isYoungFunction_powerYoung (by norm_num))
    (satisfiesDelta2AtZero_powerYoung (by norm_num)) youngAtFiniteThreshold_powerYoung_two x

/-- Unconditional witness instantiating `isStrictlyMonotone_orliczSeqSpace` on `powerYoung 2`. -/
theorem isStrictlyMonotone_orliczSeqSpace_powerYoung_two :
    IsStrictlyMonotone ℕ
      (OrliczSeqSpace (powerYoung 2) (isYoungFunction_powerYoung (by norm_num))) :=
  isStrictlyMonotone_orliczSeqSpace (isYoungFunction_powerYoung (by norm_num))
    (satisfiesDelta2AtZero_powerYoung (by norm_num)) youngAtFiniteThreshold_powerYoung_two

/-- Unconditional witness instantiating `tendsto_of_tendsto_pointwise_orliczSeqSpace`
on `powerYoung 2`. -/
theorem tendsto_of_tendsto_pointwise_orliczSeqSpace_powerYoung_two
    {u : ℕ → OrliczSeqSpace (powerYoung 2) (isYoungFunction_powerYoung (by norm_num))}
    {x : OrliczSeqSpace (powerYoung 2) (isYoungFunction_powerYoung (by norm_num))}
    (hu : ∀ n, ‖u n‖ = 1) (hx : ‖x‖ = 1)
    (hpt : ∀ k, Tendsto (fun n ↦ u n k) atTop (𝓝 (x k))) : Tendsto u atTop (𝓝 x) :=
  tendsto_of_tendsto_pointwise_orliczSeqSpace (isYoungFunction_powerYoung (by norm_num))
    (satisfiesDelta2AtZero_powerYoung (by norm_num)) youngAtFiniteThreshold_powerYoung_two
    hu hx hpt

end PowerYoungWitnesses

end Papers.arxiv_2411_09430
