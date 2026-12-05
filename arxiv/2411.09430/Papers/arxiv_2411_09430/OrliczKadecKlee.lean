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

public import PaperLib.Analysis.NormedSpace.KadecKlee
public import PaperLib.MeasureTheory.Function.OrliczSpace
public import Papers.arxiv_2411_09430.Defs
public import Papers.arxiv_2411_09430.Duality
public import Papers.arxiv_2411_09430.OrliczSequence

import PaperLib.Analysis.NormedSpace.NearlyUniformConvexity
import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weak Kadets--Klee Property in Orlicz Sequence Spaces (Appendix A)

Weak Kadets--Klee characterization for Orlicz sequence spaces `OrliczSeqSpace F hF`
(`arXiv:2411.09430v1`, Appendix A, Theorem A.1 and Example A.2): `HasPosRightSlopeAtZero` and
`IsLinearNearZero`, the linear isomorphism `orliczSeqSpaceEquivLpOne : OrliczSeqSpace F hF ≃L[ℝ]
lp (fun _ : ℕ ↦ ℝ) 1` and inherited Schur property, `hasKadecKlee_orliczSeqSpace_iff` (Theorem A.1),
the strictly convex truncated quadratic counterexample `quadTruncYoung` showing literal linearity
at zero fails necessity (`not_iff_linearNearZero_orliczSeqSpace`), and `halfTruncLinearYoung`
(Example A.2) having `H(weak)` while failing `SM` and `H(point-wise)`.
-/

public section

namespace Papers.arxiv_2411_09430

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal

section AppendixA

/-- Positive right-hand slope at zero: `c * t ≤ F(t)` on `[0, δ]` for some `c, δ > 0`. -/
def HasPosRightSlopeAtZero (F : ℝ≥0 → ℝ≥0∞) : Prop :=
  ∃ c : ℝ≥0, 0 < c ∧ ∃ δ : ℝ≥0, 0 < δ ∧ ∀ t ≤ δ, ((c * t : ℝ≥0) : ℝ≥0∞) ≤ F t
@[simp, grind =] theorem hasPosRightSlopeAtZero_iff {F : ℝ≥0 → ℝ≥0∞} :
    HasPosRightSlopeAtZero F ↔
      ∃ c : ℝ≥0, 0 < c ∧ ∃ δ : ℝ≥0, 0 < δ ∧ ∀ t ≤ δ, ((c * t : ℝ≥0) : ℝ≥0∞) ≤ F t := by rfl

/-- Exact linearity of `F` on a positive neighborhood `[0, δ]` of zero (`F(t) = c * t`). -/
def IsLinearNearZero (F : ℝ≥0 → ℝ≥0∞) : Prop :=
  ∃ c : ℝ≥0, 0 < c ∧ ∃ δ : ℝ≥0, 0 < δ ∧ ∀ t ≤ δ, F t = ((c * t : ℝ≥0) : ℝ≥0∞)
@[simp, grind =] theorem isLinearNearZero_iff {F : ℝ≥0 → ℝ≥0∞} :
    IsLinearNearZero F ↔
      ∃ c : ℝ≥0, 0 < c ∧ ∃ δ : ℝ≥0, 0 < δ ∧ ∀ t ≤ δ, F t = ((c * t : ℝ≥0) : ℝ≥0∞) := by rfl

theorem IsLinearNearZero.hasPosRightSlopeAtZero {F : ℝ≥0 → ℝ≥0∞} (h : IsLinearNearZero F) :
    HasPosRightSlopeAtZero F :=
  let ⟨c, hc, δ, hδ, hlin⟩ := h; ⟨c, hc, δ, hδ, fun t ht ↦ (hlin t ht).ge⟩

/-- For a Young function `F`, `HasPosRightSlopeAtZero F` iff `c * t ≤ F(t)` for all `t : ℝ≥0`. -/
theorem hasPosRightSlopeAtZero_iff_forall {F : ℝ≥0 → ℝ≥0∞} (hF : IsYoungFunction F) :
    HasPosRightSlopeAtZero F ↔ ∃ c : ℝ≥0, 0 < c ∧ ∀ t : ℝ≥0, ((c * t : ℝ≥0) : ℝ≥0∞) ≤ F t := by
  refine ⟨fun ⟨c, hc, δ, hδ, hle⟩ ↦ ⟨c, hc, fun t ↦ ?_⟩,
    fun ⟨c, hc, hall⟩ ↦ ⟨c, hc, 1, one_pos, fun t _ ↦ hall t⟩⟩
  rcases le_or_gt t δ with ht | ht; · exact hle t ht
  have ht0 : 0 < t := hδ.trans ht
  have hsc : ((c * δ : ℝ≥0) : ℝ≥0∞) ≤ ((δ / t : ℝ≥0) : ℝ≥0∞) * F t := (hle δ le_rfl).trans <| by
    simpa [div_mul_cancel₀ δ ht0.ne'] using hF.map_mul_le (div_le_one_of_le₀ ht.le zero_le) t
  have hm := mul_le_mul_of_nonneg_left hsc (zero_le : (0 : ℝ≥0∞) ≤ ((t / δ : ℝ≥0) : ℝ≥0∞))
  have h1 : (t / δ) * (c * δ) = c * t := by have := hδ.ne'; field_simp
  have h2 : (t / δ) * (δ / t) = 1 := by have := hδ.ne'; have := ht0.ne'; field_simp
  rwa [← ENNReal.coe_mul, h1, ← mul_assoc, ← ENNReal.coe_mul, h2, ENNReal.coe_one, one_mul] at hm

private lemma exists_linear_upper_bound {F : ℝ≥0 → ℝ≥0∞} (hF : IsYoungFunction F) :
    ∃ x₁ M : ℝ≥0, 0 < x₁ ∧ F x₁ < ∞ ∧ ∀ t ≤ x₁, F t ≤ (((M / x₁) * t : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨x₁, hx₁, hFx₁⟩ := hF.exists_lt_top; lift F x₁ to ℝ≥0 using hFx₁.ne with M hM
  refine ⟨x₁, M, hx₁, hM ▸ ENNReal.coe_lt_top, fun t ht ↦ ?_⟩
  have hsc : F t ≤ (((t / x₁) * M : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_mul, hM]
    simpa [div_mul_cancel₀ t hx₁.ne'] using hF.map_mul_le (div_le_one_of_le₀ ht zero_le) x₁
  exact hsc.trans_eq (congrArg ENNReal.ofNNReal (by have := hx₁.ne'; field_simp))

/-- Positive right-hand slope at zero implies `SatisfiesDelta2AtZero F`. -/
theorem HasPosRightSlopeAtZero.satisfiesDelta2AtZero {F : ℝ≥0 → ℝ≥0∞} (hF : IsYoungFunction F)
    (hs : HasPosRightSlopeAtZero F) : SatisfiesDelta2AtZero F := by
  obtain ⟨c, hc, hall⟩ := (hasPosRightSlopeAtZero_iff_forall hF).mp hs
  obtain ⟨x₁, M, hx₁, hFx₁, hup⟩ := exists_linear_upper_bound hF
  rw [satisfiesDelta2AtZero_iff]
  refine ⟨youngZeroThreshold_eq_zero_iff.mpr fun t ht ↦
    (ENNReal.coe_pos.mpr (mul_pos hc ht)).trans_le (hall t), 2 * (M / x₁) / c, x₁ / 2,
    half_pos hx₁, (hF.monotone (half_le_self zero_le)).trans_lt hFx₁, fun t ht ↦ ?_⟩
  have hid : (M / x₁) * (2 * t) = (2 * (M / x₁) / c) * (c * t) := by have := hc.ne'; field_simp
  exact (hup (2 * t) ((le_div_iff₀' two_pos).mp ht)).trans
    ((by rw [hid, ENNReal.coe_mul] : (((M / x₁) * (2 * t) : ℝ≥0) : ℝ≥0∞) = _).trans_le
      (mul_le_mul_of_nonneg_left (hall t) zero_le))

private lemma eLuxemburgNorm_equiv_lp_one {F : ℝ≥0 → ℝ≥0∞} (hF : IsYoungFunction F)
    (hs : HasPosRightSlopeAtZero F) :
    ∃ c A : ℝ≥0, 0 < c ∧ 0 < A ∧ ∀ f : ℕ → ℝ,
      (c : ℝ≥0∞) * eLpNorm f 1 Measure.count ≤ eLuxemburgNorm F f Measure.count ∧
        eLuxemburgNorm F f Measure.count ≤ (A : ℝ≥0∞) * eLpNorm f 1 Measure.count := by
  obtain ⟨c, hc, hall⟩ := (hasPosRightSlopeAtZero_iff_forall hF).mp hs
  obtain ⟨x₁, M, hx₁, _, hup⟩ := exists_linear_upper_bound hF
  let A : ℝ≥0 := max x₁⁻¹ (M / x₁); have hA : 0 < A := (inv_pos.mpr hx₁).trans_le (le_max_left _ _)
  refine ⟨c, A, hc, hA, fun f ↦ ⟨?_, ?_⟩⟩
  · rw [eLuxemburgNorm_def]; refine le_iInf₂ fun d hd ↦ le_iInf fun hint ↦ ?_
    have h1 : ((c / d : ℝ≥0) : ℝ≥0∞) * eLpNorm f 1 Measure.count ≤ 1 := by
      rw [eLpNorm_count_eq_tsum one_ne_zero ENNReal.one_ne_top]
      simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one]
      rw [← ENNReal.tsum_mul_left, ← lintegral_count]; refine (lintegral_mono fun k ↦ ?_).trans hint
      have hck : ((c / d : ℝ≥0) : ℝ≥0∞) * ‖f k‖ₑ = ((c * (‖f k‖₊ / d) : ℝ≥0) : ℝ≥0∞) := by
        rw [eNorm_eq_nnNorm, ← ENNReal.coe_mul]; congr 1; have := hd.ne'; field_simp
      exact hck ▸ hall (‖f k‖₊ / d)
    have hm := mul_le_mul_of_nonneg_left h1 (zero_le : (0 : ℝ≥0∞) ≤ (d : ℝ≥0∞))
    rwa [mul_one, ← mul_assoc, ← ENNReal.coe_mul, mul_div_cancel₀ c hd.ne'] at hm
  · rcases eq_or_ne (eLpNorm f 1 Measure.count) ∞ with htop | hfin
    · rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hA.ne')]; exact le_top
    · rcases eq_or_ne (eLpNorm f 1 Measure.count) 0 with h0 | h0
      · rw [h0, mul_zero, (eLuxemburgNorm_eq_zero_iff_ae_eq_zero hF (aesm_count f)).mpr
          ((eLpNorm_eq_zero_iff one_ne_zero).mp h0)]
      · lift eLpNorm f 1 Measure.count to ℝ≥0 using hfin with s hs_eq
        have hs0 : 0 < s := ENNReal.coe_pos.mp (pos_iff_ne_zero.mpr (hs_eq ▸ h0))
        rw [← ENNReal.coe_mul, eLuxemburgNorm_le_coe_iff hF (aesm_count f) (mul_pos hA hs0),
          lintegral_count]
        have hpt : ∀ k, F (‖f k‖₊ / (A * s)) ≤ (s : ℝ≥0∞)⁻¹ * ‖f k‖ₑ := fun k ↦ by
          have hk_s : ‖f k‖₊ ≤ s := ENNReal.coe_le_coe.mp
            (eNorm_eq_nnNorm (f k) ▸ hs_eq ▸ eNorm_le_eLpNorm_count f k one_ne_zero)
          have harg : ‖f k‖₊ / (A * s) ≤ x₁ := ((div_le_div_of_nonneg_right hk_s zero_le).trans_eq
            (by rw [div_mul_eq_div_div_swap, div_self hs0.ne', one_div])).trans
            (inv_le_of_inv_le₀ hx₁ (le_max_left _ _))
          refine (hup _ harg).trans ?_
          have hdiv_coe : ((s⁻¹ * ‖f k‖₊ : ℝ≥0) : ℝ≥0∞) = (s : ℝ≥0∞)⁻¹ * ‖f k‖ₑ := by
            rw [eNorm_eq_nnNorm, ENNReal.coe_mul, ENNReal.coe_inv hs0.ne']
          rw [← hdiv_coe, ENNReal.coe_le_coe]
          calc (M / x₁) * (‖f k‖₊ / (A * s))
              ≤ A * (‖f k‖₊ / (A * s)) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le
            _ = s⁻¹ * ‖f k‖₊ := by have := hA.ne'; have := hs0.ne'; field_simp
        have hts_s : (∑' k, ‖f k‖ₑ) = s := by
          have := hs_eq; rw [eLpNorm_count_eq_tsum one_ne_zero ENNReal.one_ne_top] at this
          simpa using this.symm
        exact (tsum_le_tsum hpt).trans_eq (by
          rw [ENNReal.tsum_mul_left, hts_s,
            ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hs0.ne') ENNReal.coe_ne_top])

/-- Continuous linear isomorphism `OrliczSeqSpace F hF ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1` when `F` has
positive right-hand slope at zero. -/
noncomputable def orliczSeqSpaceEquivLpOne {F : ℝ≥0 → ℝ≥0∞} (hF : IsYoungFunction F)
    (hs : HasPosRightSlopeAtZero F) : OrliczSeqSpace F hF ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 := by
  have hex := eLuxemburgNorm_equiv_lp_one hF hs
  let c : ℝ≥0 := hex.choose
  let A : ℝ≥0 := hex.choose_spec.choose
  have hc : 0 < c := hex.choose_spec.choose_spec.1
  have hbd : ∀ f : ℕ → ℝ,
      (c : ℝ≥0∞) * eLpNorm f 1 Measure.count ≤ eLuxemburgNorm F f Measure.count ∧
        eLuxemburgNorm F f Measure.count ≤ (A : ℝ≥0∞) * eLpNorm f 1 Measure.count :=
    hex.choose_spec.choose_spec.2.2
  let e : OrliczSeqSpace F hF ≃ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
    { toFun := fun x ↦ ⟨x.toFun, (memℓp_iff_eLpNorm_count_lt_top one_ne_zero).mpr <| by
        by_contra htop; have h1 := (hbd x.toFun).1
        rw [eq_top_iff.mpr (not_lt.mp htop), ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hc.ne')] at h1
        exact x.eLuxemburgNorm_lt_top.not_ge h1⟩
      invFun := fun y ↦ ⟨y, memOrlicz_iff.mpr ⟨aesm_count y, (hbd y).2.trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top
          ((memℓp_iff_eLpNorm_count_lt_top one_ne_zero).mp (lp.memℓp y)))⟩⟩
      left_inv := fun _ ↦ OrliczSeqSpace.ext rfl, right_inv := fun _ ↦ lp.ext rfl
      map_add' := fun _ _ ↦ lp.ext rfl, map_smul' := fun _ _ ↦ lp.ext (funext fun _ ↦ rfl) }
  exact
    { e with
      continuous_toFun := (e.toLinearMap.mkContinuous (c⁻¹ : ℝ) fun x ↦ by
        have hm := ENNReal.toReal_mono x.eLuxemburgNorm_lt_top.ne (hbd x.toFun).1
        have he_n : (eLpNorm x.toFun 1 Measure.count).toReal = ‖e x‖ := by
          change (eLpNorm (⇑(e x)) 1 Measure.count).toReal = ‖e x‖
          rw [lp.eLpNorm_count (e x), toReal_eNorm]
        rw [ENNReal.toReal_mul, ENNReal.coe_toReal, he_n, ← OrliczSeqSpace.norm_def] at hm
        exact (le_inv_mul_iff₀ (NNReal.coe_pos.mpr hc)).mpr hm).continuous
      continuous_invFun := (e.symm.toLinearMap.mkContinuous A fun y ↦ by
        have htop_rhs : (A : ℝ≥0∞) * eLpNorm (⇑y) 1 Measure.count < ∞ :=
          ENNReal.mul_lt_top ENNReal.coe_lt_top
            ((memℓp_iff_eLpNorm_count_lt_top one_ne_zero).mp (lp.memℓp y))
        have hm := ENNReal.toReal_mono htop_rhs.ne (hbd y).2
        have he_n : (eLpNorm (⇑y) 1 Measure.count).toReal = ‖y‖ := by
          rw [lp.eLpNorm_count y, toReal_eNorm]
        rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, he_n] at hm).continuous }

@[simp] theorem orliczSeqSpaceEquivLpOne_apply {F : ℝ≥0 → ℝ≥0∞} (hF : IsYoungFunction F)
    (hs : HasPosRightSlopeAtZero F) (x : OrliczSeqSpace F hF) (n : ℕ) :
    orliczSeqSpaceEquivLpOne hF hs x n = x n := by
  unfold orliczSeqSpaceEquivLpOne; rfl
@[simp] theorem orliczSeqSpaceEquivLpOne_symm_apply {F : ℝ≥0 → ℝ≥0∞} (hF : IsYoungFunction F)
    (hs : HasPosRightSlopeAtZero F) (y : lp (fun _ : ℕ ↦ ℝ) 1) (n : ℕ) :
    (orliczSeqSpaceEquivLpOne hF hs).symm y n = y n := by
  unfold orliczSeqSpaceEquivLpOne; rfl

/-- When `HasPosRightSlopeAtZero F`, `OrliczSeqSpace F hF` inherits the Schur property
from `ℓ^1`. -/
theorem tendsto_of_tendsto_weak_of_hasPosRightSlopeAtZero {F : ℝ≥0 → ℝ≥0∞} (hF : IsYoungFunction F)
    (hs : HasPosRightSlopeAtZero F) {u : ℕ → OrliczSeqSpace F hF} {x : OrliczSeqSpace F hF}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (OrliczSeqSpace F hF) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (OrliczSeqSpace F hF) x))) : Tendsto u atTop (𝓝 x) := by
  let e := orliczSeqSpaceEquivLpOne hF hs
  have he_w : Tendsto (fun n ↦ toWeakSpace ℝ _ (e (u n))) atTop (𝓝 (toWeakSpace ℝ _ (e x))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hw ⊢
    exact fun g ↦ hw (g.comp (e : OrliczSeqSpace F hF →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1))
  simpa [Function.comp_def] using
    (e.symm.continuous.tendsto (e x)).comp (lp.tendsto_of_tendsto_toWeakSpace_one he_w)

private lemma isSeqOrderContinuous_of_hasKadecKlee {Γ E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]
    [NormedSpace.HasKadecKlee ℝ E] : IsSeqOrderContinuous Γ E := by
  rw [isSeqOrderContinuous_iff]; intro x u hnn hdisj hdom; let w : E := seqAbs Γ E x
  have hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E 0)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro f; simp only [map_zero]
    have hbd : ∀ s : Finset ℕ, ∑ k ∈ s, |f (u k)| ≤ ‖f‖ * ‖w‖ := fun s ↦ by
      let z : E := ∑ k ∈ s, (if 0 ≤ f (u k) then (1 : ℝ) else -1) • u k
      have hzn : ‖z‖ ≤ ‖w‖ := norm_le_of_abs_le (Γ := Γ) fun γ ↦ by
        dsimp only [z]; rw [coe_sum, seqAbs_apply, abs_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ by
          have hs1 : |if 0 ≤ f (u k) then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
          rw [coe_smul, abs_mul, hs1, one_mul,
            abs_of_nonneg (isSeqNonneg_iff.mp (hnn k) γ)]).trans ?_)
        rcases eq_or_ne (∑ k ∈ s, u k γ) 0 with h0 | hne0; · rw [h0]; exact abs_nonneg _
        obtain ⟨k₀, hk₀, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
        rw [Finset.sum_eq_single k₀ (fun k _ hk ↦
          (isSeqDisjoint_iff_eq_zero_or_eq_zero.mp (hdisj hk) γ).resolve_right hne)
          (fun h' ↦ absurd hk₀ h')]
        exact hdom k₀ γ
      have hfz : f z = ∑ k ∈ s, |f (u k)| := by
        dsimp only [z]; rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, smul_eq_mul]; split_ifs with h
        exacts [by rw [one_mul, abs_of_nonneg h], by push Not at h; rw [abs_of_neg h]; ring]
      exact hfz ▸ (le_abs_self (f z)).trans
        ((f.le_opNorm z).trans (mul_le_mul_of_nonneg_left hzn (norm_nonneg f)))
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (by simpa using (summable_of_sum_le (fun _ ↦ abs_nonneg _) hbd).tendsto_atTop_zero)
  have hw_wk : Tendsto (fun n ↦ toWeakSpace ℝ E (w - u n)) atTop (𝓝 (toWeakSpace ℝ E w)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu_weak ⊢
    exact fun f ↦ by simpa [map_sub] using tendsto_const_nhds.sub (hu_weak f)
  have hw_le : ∀ n, ‖w - u n‖ ≤ ‖w‖ := fun n ↦ norm_le_of_seqNonneg_of_seqLe
    (isSeqNonneg_iff.mpr fun γ ↦ by rw [coe_sub, seqAbs_apply]; exact sub_nonneg.mpr (hdom n γ))
    (seqLe_iff.mpr fun γ ↦ by rw [coe_sub]; exact sub_le_self _ (isSeqNonneg_iff.mp (hnn n) γ))
  have hw_nm : Tendsto (fun n ↦ ‖w - u n‖) atTop (𝓝 ‖w‖) := tendsto_order.mpr
    ⟨fun a ha ↦ by_contra fun hn ↦ ha.not_ge ((NormedSpace.norm_le_liminf_of_tendsto_weak
        hw_wk).trans (liminf_le_of_frequently_le ((Filter.not_eventually.mp hn).mono
        fun _ h ↦ not_lt.mp h) (isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩))),
      fun b hb ↦ Eventually.of_forall fun n ↦ (hw_le n).trans_lt hb⟩
  have hc := NormedSpace.tendsto_iff_tendsto_weak_and_tendsto_norm.mpr ⟨hw_wk, hw_nm⟩
  exact tendsto_zero_iff_norm_tendsto_zero.mp
    (by simpa [sub_sub_cancel] using (tendsto_const_nhds (x := w)).sub hc)

private lemma tendsto_kotheDual_zero_of_not_hasPosRightSlopeAtZero {F : ℝ≥0 → ℝ≥0∞}
    (hF : IsYoungFunction F) (hnot : ¬ HasPosRightSlopeAtZero F)
    (L : KotheDual ℕ (OrliczSeqSpace F hF)) : Tendsto L atTop (𝓝 0) := by
  by_contra hnt; rw [Metric.tendsto_atTop] at hnt; push Not at hnt; obtain ⟨ε, hε, hbad⟩ := hnt
  choose step hstep_ge hstep_abs using fun N ↦
    let ⟨k, hk, hd⟩ := hbad N; (⟨k, hk, by simpa [Real.dist_eq] using hd⟩ : ∃ k ≥ N, ε ≤ |L k|)
  let φ : ℕ → ℕ := Nat.rec (step 0) fun _ prev ↦ step (prev + 1)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ hstep_ge (φ k + 1)
  have hφ_abs : ∀ k, ε ≤ |L (φ k)| := fun k ↦ by
    cases k with | zero => exact hstep_abs 0 | succ k => exact hstep_abs (φ k + 1)
  choose t ht_le ht_lt using fun n : ℕ ↦ by
    rw [hasPosRightSlopeAtZero_iff] at hnot; push Not at hnot
    exact hnot ((1 / 2 : ℝ≥0) ^ (n + 1)) (pow_pos (by norm_num) _)
      ((1 / 2 : ℝ≥0) ^ (n + 1)) (pow_pos (by norm_num) _)
  have ht0 : ∀ n, 0 < t n := fun n ↦ pos_iff_ne_zero.mpr fun h0 ↦ by
    have := ht_lt n; simp [h0, hF.map_zero] at this
  choose m _ hm_ge hm_le using fun n ↦
    exists_nat_mul_mem_Icc (ht0 n) ((ht_le n).trans (pow_le_one₀ zero_le (by norm_num)))
  let emb (i : Σ n : ℕ, Fin (m n)) : ℕ := φ (Nat.pair i.1 i.2.1)
  have hemb : Function.Injective emb := hφ_mono.injective.comp sigmaFinPair_injective
  have hmod_lt : (∑' n, (m n : ℝ≥0∞) * F (t n)) < ∞ := by
    refine lt_of_le_of_lt (tsum_le_tsum fun n ↦ ?_)
      (by rw [ENNReal.tsum_geometric (r := (1 / 2 : ℝ≥0∞))]; norm_num)
    calc (m n : ℝ≥0∞) * F (t n)
        ≤ (m n : ℝ≥0∞) * (((1 / 2 : ℝ≥0) ^ (n + 1) * t n : ℝ≥0) : ℝ≥0∞) :=
          mul_le_mul_of_nonneg_left (ht_lt n).le zero_le
      _ = (((m n : ℝ≥0) * t n : ℝ≥0) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
          rw [← ENNReal.coe_natCast, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_pow,
            one_div, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat, ← one_div]; ring
      _ ≤ ((2 : ℝ≥0) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (by simpa using hm_le n)) zero_le
      _ = (1 / 2 : ℝ≥0∞) ^ n := by
          rw [ENNReal.coe_ofNat, pow_succ, mul_comm (2 : ℝ≥0∞), mul_assoc, one_div,
            ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  obtain ⟨y, hy_emb, _⟩ := exists_block_orliczSeqSpace hF hemb hmod_lt
  have hcomp := (L.summable_abs_mul y).comp_injective hemb
  have hrow_sum : Summable (fun n : ℕ ↦ ∑ j : Fin (m n), |L (emb ⟨n, j⟩) * y (emb ⟨n, j⟩)|) :=
    summable_of_sum_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun s ↦
      (Finset.sum_sigma s (fun _ ↦ Finset.univ)
        (fun i : Σ n, Fin (m n) ↦ |L.toFun (emb i) * y.toFun (emb i)|)).symm.trans_le
        (hcomp.sum_le_tsum _ fun _ _ ↦ abs_nonneg _)
  have hge_eps : ∀ n, ε ≤ ∑ j : Fin (m n), |L (emb ⟨n, j⟩) * y (emb ⟨n, j⟩)| := fun n ↦
    (le_mul_of_one_le_right hε.le (by exact_mod_cast hm_ge n : (1 : ℝ) ≤ m n * t n)).trans <|
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring :
        ε * ((m n : ℝ) * t n) = ∑ _ : Fin (m n), ε * (t n : ℝ)).trans_le <|
      Finset.sum_le_sum fun j _ ↦ by
        rw [hy_emb ⟨n, j⟩, abs_mul, abs_of_nonneg (t n).coe_nonneg]
        exact mul_le_mul_of_nonneg_right (hφ_abs _) (t n).coe_nonneg
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hrow_sum.tendsto_atTop_zero ε hε
  exact ((le_abs_self _).trans_lt
    (by simpa only [Real.dist_eq, sub_zero] using hN N le_rfl)).not_ge (hge_eps N)

private lemma norm_threshold_add_seqSingle_eq_one {F : ℝ≥0 → ℝ≥0∞} (hF : IsYoungFunction F)
    {b c : ℝ≥0} (hb : youngFiniteThreshold F = (b : ℝ≥0∞)) (hsum : F b + F c ≤ 1) {i j : ℕ}
    (hij : i ≠ j) :
    ‖(b : ℝ) • seqSingle ℕ (OrliczSeqSpace F hF) i +
      (c : ℝ) • seqSingle ℕ (OrliczSeqSpace F hF) j‖ = 1 := by
  let e := seqSingle ℕ (OrliczSeqSpace F hF)
  let z : OrliczSeqSpace F hF := (b : ℝ) • e i + (c : ℝ) • e j
  have hzi : z.toFun i = (b : ℝ) := by classical simp [z, e, hij]
  have hzj : z.toFun j = (c : ℝ) := by classical simp [z, e, hij.symm]
  have hle1 : ‖z‖ ≤ 1 := (orliczSeqSpace_norm_le_iff_tsum_le_one (x := z) one_pos).mpr <| by
    classical simp_rw [div_one]; rw [tsum_eq_sum (s := ({i, j} : Finset ℕ)) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have h0 : z.toFun k = 0 := by simp [z, e, hk.1, hk.2]
      simp [h0, hF.map_zero], Finset.sum_pair hij]; simpa [hzi, hzj] using hsum
  refine le_antisymm hle1 ?_; by_contra! hlt1
  have hb0 : 0 < b := ENNReal.coe_pos.mp (hb ▸ youngFiniteThreshold_pos hF)
  let r : ℝ≥0 := ⟨(‖z‖ + 1) / 2, by positivity⟩
  have hr0 : 0 < r := NNReal.coe_pos.mp (by positivity : 0 < (‖z‖ + 1) / 2)
  have hr1 : r < 1 := NNReal.coe_lt_one.mp (by linarith : (‖z‖ + 1) / 2 < 1)
  have hint := (orliczSeqSpace_norm_le_iff_tsum_le_one (x := z) hr0).mp
    (by linarith : ‖z‖ ≤ (‖z‖ + 1) / 2)
  have hzi_nn : ‖z.toFun i‖₊ = b := by simp [hzi]
  have htop : F (‖z.toFun i‖₊ / r) = ∞ := eq_top_of_youngFiniteThreshold_lt
    (hb ▸ ENNReal.coe_lt_coe.mpr (by
      rw [hzi_nn, lt_div_iff₀ hr0]; simpa using mul_lt_mul_of_pos_left hr1 hb0))
  exact ENNReal.one_lt_top.not_ge ((htop ▸ le_tsum (fun k ↦ F (‖z.toFun k‖₊ / r)) i).trans hint)

/-- **Weak Kadets--Klee characterization for Orlicz sequence spaces**: `OrliczSeqSpace F hF` has
`NormedSpace.HasKadecKlee ℝ` iff `SatisfiesDelta2AtZero F` and either `HasPosRightSlopeAtZero F`
(so `ℓ_F ≃L[ℝ] ℓ_1`) or `1 ≤ youngAtFiniteThreshold F`. -/
theorem hasKadecKlee_orliczSeqSpace_iff {F : ℝ≥0 → ℝ≥0∞} (hF : IsYoungFunction F) :
    NormedSpace.HasKadecKlee ℝ (OrliczSeqSpace F hF) ↔
      SatisfiesDelta2AtZero F ∧ (HasPosRightSlopeAtZero F ∨ 1 ≤ youngAtFiniteThreshold F) := by
  refine ⟨fun hKK ↦ ?_, fun ⟨hΔ2, hcase⟩ ↦ ?_⟩
  · have := hKK
    refine ⟨(isSeqOrderContinuous_orliczSeqSpace_iff hF).mp isSeqOrderContinuous_of_hasKadecKlee,
      ?_⟩
    by_contra hnor; push Not at hnor; obtain ⟨hns, hb_lt⟩ := hnor
    lift youngFiniteThreshold F to ℝ≥0 using
      (fun htop ↦ hb_lt.not_ge (youngAtFiniteThreshold_eq_top_of_eq_top hF htop ▸ le_top))
      with b hb_eq
    have hFb : F b = youngAtFiniteThreshold F :=
      (youngAtFiniteThreshold_eq_apply hF hb_eq.symm).symm
    obtain ⟨η, hη, hFη_lt⟩ := exists_pos_apply_lt_young hF (tsub_pos_iff_lt.mpr (hFb ▸ hb_lt))
    have hFη : F b + F η ≤ 1 :=
      (add_le_add le_rfl hFη_lt.le).trans_eq (add_tsub_cancel_of_le (hFb ▸ hb_lt.le))
    let e (k : ℕ) := seqSingle ℕ (OrliczSeqSpace F hF) k
    let x : OrliczSeqSpace F hF := (b : ℝ) • e 0
    let u (n : ℕ) : OrliczSeqSpace F hF := x + (η : ℝ) • e (n + 1)
    have hx1 : ‖x‖ = 1 := by
      simpa [x, e] using norm_threshold_add_seqSingle_eq_one hF hb_eq.symm (c := 0)
        (by simp [hF.map_zero, hFb, hb_lt.le]) (i := 0) (j := 1) zero_ne_one
    have hu1 : ∀ n, ‖u n‖ = 1 := fun n ↦
      norm_threshold_add_seqSingle_eq_one hF hb_eq.symm hFη (Nat.succ_ne_zero n).symm
    have hwk : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ x)) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro f
      have hd := (tendsto_kotheDual_zero_of_not_hasPosRightSlopeAtZero hF hns
        (kotheDualOfStrongDual f)).comp (tendsto_add_atTop_nat 1)
      simpa [u, e] using tendsto_const_nhds.add (hd.const_mul (η : ℝ))
    have hn_t := tendsto_iff_norm_sub_tendsto_zero.mp
      (NormedSpace.tendsto_iff_tendsto_weak_and_tendsto_norm.mpr ⟨hwk, by simp [hu1, hx1]⟩)
    have hconst : ∀ n, ‖u n - x‖ = (η : ℝ) * ‖e 0‖ := fun n ↦ by
      simp only [u, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg η.coe_nonneg, e,
        norm_seqSingle_orliczSeqSpace_eq hF (n + 1)]
    simp_rw [hconst] at hn_t
    exact (mul_pos (NNReal.coe_pos.mpr hη)
      (norm_seqSingle_pos (Γ := ℕ) (E := OrliczSeqSpace F hF) 0)).ne
      (tendsto_nhds_unique hn_t tendsto_const_nhds)
  · rcases hcase with hs | hb
    · exact NormedSpace.hasKadecKlee_iff.mpr fun _ _ hw _ ↦
        tendsto_of_tendsto_weak_of_hasPosRightSlopeAtZero hF hs hw
    · exact NormedSpace.hasKadecKlee_iff_sphere.mpr fun u x hu hx hw ↦
        tendsto_of_tendsto_pointwise_orliczSeqSpace hF hΔ2 hb hu hx fun k ↦ by
          have hk := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw
            (seqEvalCLM ℕ (OrliczSeqSpace F hF) k)
          simp_rw [seqEvalCLM_apply] at hk; exact hk

private lemma isYoungFunction_ite_le {b : ℝ≥0} (hb : 0 < b) {g : ℝ≥0 → ℝ≥0} (hg0 : g 0 = 0)
    (hgc : Continuous g) (hgpos : 0 < g b)
    (hgconv : ∀ a c t₁ t₂ : ℝ≥0, a ≤ b → c ≤ b → t₁ + t₂ = 1 →
      g (t₁ * a + t₂ * c) ≤ t₁ * g a + t₂ * g c) :
    IsYoungFunction (fun t ↦ if t ≤ b then (g t : ℝ≥0∞) else ∞) ∧
      youngFiniteThreshold (fun t ↦ if t ≤ b then (g t : ℝ≥0∞) else ∞) = (b : ℝ≥0∞) ∧
      youngAtFiniteThreshold (fun t ↦ if t ≤ b then (g t : ℝ≥0∞) else ∞) = (g b : ℝ≥0∞) := by
  let F (t : ℝ≥0) : ℝ≥0∞ := if t ≤ b then (g t : ℝ≥0∞) else ∞
  have hYF : IsYoungFunction F := isYoungFunction_iff.mpr <| by
    refine ⟨by simp [F, hg0], fun a c t₁ t₂ ht ↦ ?_, fun x ↦ ?_,
      ⟨⟨b, hb, by simp [F]⟩, ⟨b, by simp [F, hgpos]⟩⟩⟩
    · by_cases ha : a ≤ b
      · by_cases hc : c ≤ b
        · have hcomb : t₁ * a + t₂ * c ≤ b := (add_le_add (mul_le_mul_of_nonneg_left ha zero_le)
            (mul_le_mul_of_nonneg_left hc zero_le)).trans_eq (by rw [← add_mul, ht, one_mul])
          simpa [F, ha, hc, hcomb, ← ENNReal.coe_mul, ← ENNReal.coe_add] using
            ENNReal.coe_le_coe.mpr (hgconv a c t₁ t₂ ha hc ht)
        · rcases eq_or_ne t₂ 0 with rfl | ht₂ <;>
            [(rw [add_zero] at ht; subst ht; simp [F, ha]);
              simp [F, hc, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr ht₂)]]
      · rcases eq_or_ne t₁ 0 with rfl | ht₁ <;>
          [(rw [zero_add] at ht; subst ht; simp [F]);
            simp [F, ha, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr ht₁)]]
    · rcases le_or_gt x b with hx | hx
      · exact ((ENNReal.continuous_coe.comp hgc).continuousWithinAt).congr
          (fun y (hy : y ≤ x) ↦ by simp [F, hy.trans hx]) (by simp [F, hx])
      · refine ((continuousAt_const (y := (∞ : ℝ≥0∞))).congr ?_).continuousWithinAt
        filter_upwards [Ioi_mem_nhds hx] with y (hy : b < y); simp [F, not_le.mpr hy]
  have hbF : youngFiniteThreshold F = (b : ℝ≥0∞) := by
    rw [youngFiniteThreshold_def]
    exact le_antisymm
      (iSup₂_le fun t ht ↦ ENNReal.coe_le_coe.mpr (by by_contra h; simp [F, h] at ht))
      (le_iSup₂_of_le b (by simp [F]) le_rfl)
  exact ⟨hYF, hbF, (youngAtFiniteThreshold_eq_apply_of_lt_top hYF hbF (by simp [F])).trans
    (by simp [F])⟩

/-- Strictly convex truncated quadratic Young function
`F(t) = t / 4 + t^2 / 4` (`t ≤ 1`), `∞` (`t > 1`). -/
noncomputable def quadTruncYoung (t : ℝ≥0) : ℝ≥0∞ :=
  if t ≤ 1 then ((t / 4 + t ^ 2 / 4 : ℝ≥0) : ℝ≥0∞) else ∞
@[simp, grind =] theorem quadTruncYoung_apply (t : ℝ≥0) :
    quadTruncYoung t = if t ≤ 1 then ((t / 4 + t ^ 2 / 4 : ℝ≥0) : ℝ≥0∞) else ∞ := by rfl

private lemma quadTruncYoung_props :
    IsYoungFunction quadTruncYoung ∧ youngFiniteThreshold quadTruncYoung = 1 ∧
      youngAtFiniteThreshold quadTruncYoung = 1 / 2 := by
  have hp := isYoungFunction_ite_le (b := 1) one_pos (g := fun t ↦ t / 4 + t ^ 2 / 4)
    (by norm_num) (by fun_prop) (by norm_num) fun a c t₁ t₂ _ _ ht ↦ by
      rw [← NNReal.coe_le_coe]; push_cast; have ht' : (t₁ : ℝ) + t₂ = 1 := mod_cast ht
      nlinarith [show 0 ≤ (t₁ : ℝ) * t₂ * ((a : ℝ) - c) ^ 2 by positivity]
  exact ⟨hp.1, hp.2.1.trans (by simp), hp.2.2.trans (by norm_num [ENNReal.coe_div])⟩

theorem isYoungFunction_quadTruncYoung : IsYoungFunction quadTruncYoung := quadTruncYoung_props.1
theorem youngAtFiniteThreshold_quadTruncYoung :
    youngAtFiniteThreshold quadTruncYoung = 1 / 2 := quadTruncYoung_props.2.2
theorem hasPosRightSlopeAtZero_quadTruncYoung : HasPosRightSlopeAtZero quadTruncYoung :=
  ⟨1 / 4, by norm_num, 1, one_pos, fun t ht ↦ by
    simp only [quadTruncYoung_apply, ht, ↓reduceIte, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast; linarith [sq_nonneg (t : ℝ)]⟩
theorem satisfiesDelta2AtZero_quadTruncYoung : SatisfiesDelta2AtZero quadTruncYoung :=
  hasPosRightSlopeAtZero_quadTruncYoung.satisfiesDelta2AtZero isYoungFunction_quadTruncYoung
theorem hasKadecKlee_quadTruncYoung :
    NormedSpace.HasKadecKlee ℝ (OrliczSeqSpace quadTruncYoung isYoungFunction_quadTruncYoung) :=
  (hasKadecKlee_orliczSeqSpace_iff isYoungFunction_quadTruncYoung).mpr
    ⟨satisfiesDelta2AtZero_quadTruncYoung, .inl hasPosRightSlopeAtZero_quadTruncYoung⟩

/-- Strict convexity prevents `quadTruncYoung` from being linear on any neighborhood of zero. -/
theorem not_isLinearNearZero_quadTruncYoung : ¬ IsLinearNearZero quadTruncYoung := by
  rintro ⟨c, _, δ, hδ, hlin⟩; let s : ℝ≥0 := min δ 1 / 2
  have hs0 : 0 < (s : ℝ) := NNReal.coe_pos.mpr (half_pos (lt_min hδ one_pos))
  have h2s : 2 * s = min δ 1 := by dsimp [s]; rw [← NNReal.coe_inj]; push_cast; ring
  have hs1 : s ≤ 1 := (half_le_self zero_le).trans (min_le_right _ _)
  have h2s1 : 2 * s ≤ 1 := h2s ▸ min_le_right _ _
  have h1 := hlin s ((half_le_self zero_le).trans (min_le_left _ _))
  have h2 := hlin (2 * s) (h2s ▸ min_le_left _ _)
  simp only [quadTruncYoung_apply, hs1, h2s1, ↓reduceIte, ENNReal.coe_inj, ← NNReal.coe_inj]
    at h1 h2
  push_cast at h1 h2; nlinarith

/-- Counterexample showing that replacing `HasPosRightSlopeAtZero` with literal `IsLinearNearZero`
breaks necessity in the weak Kadets--Klee characterization. -/
theorem not_iff_linearNearZero_orliczSeqSpace :
    ¬ (NormedSpace.HasKadecKlee ℝ (OrliczSeqSpace quadTruncYoung isYoungFunction_quadTruncYoung) ↔
      SatisfiesDelta2AtZero quadTruncYoung ∧
        (IsLinearNearZero quadTruncYoung ∨ 1 ≤ youngAtFiniteThreshold quadTruncYoung)) := by
  intro hiff; rcases (hiff.mp hasKadecKlee_quadTruncYoung).2 with hlin | hb
  · exact not_isLinearNearZero_quadTruncYoung hlin
  · rw [youngAtFiniteThreshold_quadTruncYoung] at hb; norm_num at hb

/-- Truncated linear Young function `F(t) = t` on `[0, 1/2]` and `∞` on `(1/2, ∞)`. -/
noncomputable def halfTruncLinearYoung (t : ℝ≥0) : ℝ≥0∞ := if t ≤ 1 / 2 then (t : ℝ≥0∞) else ∞
@[simp, grind =] theorem halfTruncLinearYoung_apply (t : ℝ≥0) :
    halfTruncLinearYoung t = if t ≤ 1 / 2 then (t : ℝ≥0∞) else ∞ := by rfl

private lemma halfTruncLinearYoung_of_le {t : ℝ≥0} (ht : t ≤ 1 / 2) :
    halfTruncLinearYoung t = (t : ℝ≥0∞) := by rw [halfTruncLinearYoung_apply, ite_eq_left ht]

private lemma halfTruncLinearYoung_props :
    IsYoungFunction halfTruncLinearYoung ∧
      youngFiniteThreshold halfTruncLinearYoung = ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∧
      youngAtFiniteThreshold halfTruncLinearYoung = 1 / 2 := by
  have hp := isYoungFunction_ite_le (b := 1 / 2) (by norm_num) (g := id) rfl continuous_id
    (by norm_num) fun _ _ _ _ _ _ _ ↦ le_rfl
  exact ⟨hp.1, hp.2.1, hp.2.2.trans (by norm_num [ENNReal.coe_div])⟩

theorem isYoungFunction_halfTruncLinearYoung : IsYoungFunction halfTruncLinearYoung :=
  halfTruncLinearYoung_props.1
theorem youngFiniteThreshold_halfTruncLinearYoung :
    youngFiniteThreshold halfTruncLinearYoung = 1 / 2 :=
  halfTruncLinearYoung_props.2.1.trans (by norm_num [ENNReal.coe_div])
theorem youngAtFiniteThreshold_halfTruncLinearYoung :
    youngAtFiniteThreshold halfTruncLinearYoung = 1 / 2 := halfTruncLinearYoung_props.2.2
theorem hasPosRightSlopeAtZero_halfTruncLinearYoung :
    HasPosRightSlopeAtZero halfTruncLinearYoung :=
  ⟨1, one_pos, 1 / 2, by norm_num, fun _ ht ↦ by rw [halfTruncLinearYoung_of_le ht, one_mul]⟩

/-- `OrliczSeqSpace halfTruncLinearYoung` has the Schur property. -/
theorem tendsto_of_tendsto_weak_halfTruncLinearYoung
    {u : ℕ → OrliczSeqSpace halfTruncLinearYoung isYoungFunction_halfTruncLinearYoung}
    {x : OrliczSeqSpace halfTruncLinearYoung isYoungFunction_halfTruncLinearYoung}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ x))) :
    Tendsto u atTop (𝓝 x) :=
  tendsto_of_tendsto_weak_of_hasPosRightSlopeAtZero isYoungFunction_halfTruncLinearYoung
    hasPosRightSlopeAtZero_halfTruncLinearYoung hw

/-- `OrliczSeqSpace halfTruncLinearYoung` has the weak Kadets--Klee property. -/
theorem hasKadecKlee_halfTruncLinearYoung :
    NormedSpace.HasKadecKlee ℝ
      (OrliczSeqSpace halfTruncLinearYoung isYoungFunction_halfTruncLinearYoung) :=
  NormedSpace.hasKadecKlee_iff.mpr fun _ _ hw _ ↦ tendsto_of_tendsto_weak_halfTruncLinearYoung hw

/-- Norm formula `‖x‖ = max (∑' n, |x n|) (2 * ⨆ n, |x n|)`
on `OrliczSeqSpace halfTruncLinearYoung`. -/
theorem norm_halfTruncLinearYoung_eq_max
    (x : OrliczSeqSpace halfTruncLinearYoung isYoungFunction_halfTruncLinearYoung) :
    ‖x‖ = max (∑' n : ℕ, |x n|) (2 * ⨆ n : ℕ, |x n|) := by
  let y := orliczSeqSpaceEquivLpOne isYoungFunction_halfTruncLinearYoung
    hasPosRightSlopeAtZero_halfTruncLinearYoung x
  have hsum : Summable (fun n ↦ |x n|) := by
    simpa [y, Real.rpow_one, Real.norm_eq_abs] using (lp.memℓp y).summable one_pos
  have hbdd : BddAbove (Set.range fun n ↦ |x n|) := hsum.tendsto_atTop_zero.bddAbove_range
  have he_tsum : (∑' n : ℕ, (‖x n‖₊ : ℝ≥0∞)) = ENNReal.ofReal (∑' n, |x n|) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hsum]
    exact tsum_congr fun n ↦ by rw [← Real.norm_eq_abs, ofReal_norm, eNorm_eq_nnNorm]
  let m : ℝ := max (∑' n, |x n|) (2 * ⨆ n, |x n|)
  have hcond : ∀ {c : ℝ≥0}, 0 < c → (‖x‖ ≤ c ↔ m ≤ c) := fun {c} hc ↦ by
    rw [orliczSeqSpace_norm_le_iff_tsum_le_one hc]; dsimp [m]; rw [max_le_iff]
    refine ⟨fun hle ↦ ?_, fun ⟨hl1, hsup⟩ ↦ ?_⟩
    · have hk_le : ∀ n, ‖x n‖₊ / c ≤ 1 / 2 := fun n ↦ by_contra fun hgt ↦
        ENNReal.one_lt_top.not_ge (((by rw [halfTruncLinearYoung_apply, ite_eq_right hgt] :
          halfTruncLinearYoung (‖x n‖₊ / c) = ∞) ▸
          le_tsum (fun j ↦ halfTruncLinearYoung (‖x j‖₊ / c)) n).trans hle)
      refine ⟨?_, (le_div_iff₀' two_pos).mp (ciSup_le fun n ↦ by
        have := NNReal.coe_le_coe.mpr ((div_le_iff₀ hc).mp (hk_le n))
        push_cast at this; rw [Real.norm_eq_abs] at this; linarith)⟩
      have h1 : (∑' n, ((‖x n‖₊ / c : ℝ≥0) : ℝ≥0∞)) ≤ 1 := by
        simpa only [fun n ↦ halfTruncLinearYoung_of_le (hk_le n)] using hle
      simp_rw [ENNReal.coe_div hc.ne', ENNReal.div_eq_inv_mul, ENNReal.tsum_mul_left, he_tsum]
        at h1
      exact ENNReal.ofReal_le_coe.mp (((ENNReal.inv_mul_le_iff (ENNReal.coe_ne_zero.mpr hc.ne')
        ENNReal.coe_ne_top).mp h1).trans_eq (mul_one _))
    · have hk_le : ∀ n, ‖x n‖₊ / c ≤ 1 / 2 := fun n ↦ by
        rw [div_le_iff₀ hc, ← NNReal.coe_le_coe]; push_cast; rw [Real.norm_eq_abs]
        linarith [le_ciSup hbdd n]
      simp_rw [fun n ↦ halfTruncLinearYoung_of_le (hk_le n), ENNReal.coe_div hc.ne',
        ENNReal.div_eq_inv_mul, ENNReal.tsum_mul_left, he_tsum]
      rw [ENNReal.inv_mul_le_iff (ENNReal.coe_ne_zero.mpr hc.ne') ENNReal.coe_ne_top, mul_one]
      exact ENNReal.ofReal_le_coe.mpr hl1
  rcases eq_or_ne x 0 with rfl | hx0; · simp
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hm_le : m ≤ ‖x‖ := (hcond (c := ⟨‖x‖, hx_pos.le⟩) (NNReal.coe_pos.mp hx_pos)).mp le_rfl
  refine le_antisymm ?_ hm_le; by_contra! hgt
  have hm_nn : 0 ≤ m := le_max_of_le_left (tsum_nonneg fun _ ↦ abs_nonneg _)
  let c₁ : ℝ≥0 := ⟨(m + ‖x‖) / 2, by positivity⟩
  have hc₁ : 0 < c₁ := NNReal.coe_pos.mp (by linarith : 0 < (m + ‖x‖) / 2)
  exact (show (c₁ : ℝ) < ‖x‖ by change (m + ‖x‖) / 2 < ‖x‖; linarith).not_ge
    ((hcond hc₁).mpr (by linarith : m ≤ (m + ‖x‖) / 2))

private lemma norm_half_seqSingle_halfTruncLinearYoung (k : ℕ) :
    ‖((1 / 2 : ℝ≥0) : ℝ) • seqSingle ℕ
      (OrliczSeqSpace halfTruncLinearYoung isYoungFunction_halfTruncLinearYoung) k‖ = 1 := by
  simpa using norm_threshold_add_seqSingle_eq_one isYoungFunction_halfTruncLinearYoung
    halfTruncLinearYoung_props.2.1 (c := 0) (by
      rw [halfTruncLinearYoung_of_le le_rfl, halfTruncLinearYoung_of_le zero_le,
        ← ENNReal.coe_add, ENNReal.coe_le_one_iff]; norm_num) (Nat.ne_add_one k)

/-- `OrliczSeqSpace halfTruncLinearYoung` fails localized strict monotonicity at every `n : ℕ`. -/
theorem not_isStrictlyMonotoneAt_halfTruncLinearYoung (n : ℕ) :
    ¬ IsStrictlyMonotoneAt ℕ
      (OrliczSeqSpace halfTruncLinearYoung isYoungFunction_halfTruncLinearYoung) n := by
  let E := OrliczSeqSpace halfTruncLinearYoung isYoungFunction_halfTruncLinearYoung
  let x : E := ((1 / 2 : ℝ≥0) : ℝ) • seqSingle ℕ E (n + 1)
  let y : E := x + ((1 / 4 : ℝ≥0) : ℝ) • seqSingle ℕ E n
  have hx1 : ‖x‖ = 1 := norm_half_seqSingle_halfTruncLinearYoung (n + 1)
  have hy1 : ‖y‖ = 1 := norm_threshold_add_seqSingle_eq_one isYoungFunction_halfTruncLinearYoung
    halfTruncLinearYoung_props.2.1 (c := 1 / 4) (by
      rw [halfTruncLinearYoung_of_le le_rfl,
        halfTruncLinearYoung_of_le (by rw [← NNReal.coe_le_coe]; push_cast; norm_num),
        ← ENNReal.coe_add, ENNReal.coe_le_one_iff, ← NNReal.coe_le_coe]
      push_cast; norm_num) (Nat.succ_ne_self n)
  rw [isStrictlyMonotoneAt_iff_zero]; push Not; classical
  exact ⟨x, y,
    isSeqNonneg_iff.mpr fun k ↦ by
      dsimp [x]; rw [coe_smul, seqSingle_apply]; split_ifs <;> positivity,
    isSeqNonneg_iff.mpr fun k ↦ by
      dsimp [y, x]; rw [coe_add, coe_smul, coe_smul, seqSingle_apply, seqSingle_apply]
      split_ifs <;> positivity,
    fun k hk ↦ by simp [y, E, seqSingle_apply, hk], by simp [x, E, seqSingle_apply],
    by simp [y, x, E, seqSingle_apply], by rw [hx1, hy1]⟩

/-- `OrliczSeqSpace halfTruncLinearYoung` fails the pointwise Kadets--Klee property. -/
theorem exists_not_tendsto_of_tendsto_pointwise_halfTruncLinearYoung :
    ∃ (u : ℕ → OrliczSeqSpace halfTruncLinearYoung isYoungFunction_halfTruncLinearYoung)
      (x : OrliczSeqSpace halfTruncLinearYoung isYoungFunction_halfTruncLinearYoung),
      (∀ n, ‖u n‖ = 1) ∧ ‖x‖ = 1 ∧ (∀ k, Tendsto (fun n ↦ u n k) atTop (𝓝 (x k))) ∧
        ¬ Tendsto u atTop (𝓝 x) := by
  let E := OrliczSeqSpace halfTruncLinearYoung isYoungFunction_halfTruncLinearYoung
  let x : E := ((1 / 2 : ℝ≥0) : ℝ) • seqSingle ℕ E 0
  let u (n : ℕ) : E := x + ((1 / 2 : ℝ≥0) : ℝ) • seqSingle ℕ E (n + 1)
  have hu1 : ∀ n, ‖u n‖ = 1 := fun n ↦
    norm_threshold_add_seqSingle_eq_one isYoungFunction_halfTruncLinearYoung
      halfTruncLinearYoung_props.2.1 (c := 1 / 2)
      (by rw [halfTruncLinearYoung_of_le le_rfl, ← ENNReal.coe_add, ENNReal.coe_le_one_iff]
          norm_num)
      (Nat.succ_ne_zero n).symm
  have hpt : ∀ k, Tendsto (fun n ↦ u n k) atTop (𝓝 (x k)) := fun k ↦
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k, fun n hn ↦ by
      classical simp [u, E, (Nat.lt_succ_of_le hn).ne]⟩)
  refine ⟨u, x, hu1, norm_half_seqSingle_halfTruncLinearYoung 0, hpt, fun hconv ↦ ?_⟩
  have hn_t : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hconv).congr fun n ↦ by
      rw [show u n - x = ((1 / 2 : ℝ≥0) : ℝ) • seqSingle ℕ E (n + 1) by simp [u]]
      exact norm_half_seqSingle_halfTruncLinearYoung (n + 1)
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hn_t)

end AppendixA

end Papers.arxiv_2411_09430
