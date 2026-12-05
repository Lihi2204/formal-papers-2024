module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Hoang, Kabe Moen, Carlos Pérez, "A new
   look at subrepresentation formulas", arXiv:2406.13772 (v1), https://arxiv.org/abs/2406.13772.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13772.FractionalRelativeIsoperimetric

import PaperLib.Analysis.Sobolev.WeightedPoincareSobolev.Subrepresentation
import Mathlib.MeasureTheory.Integral.Prod

/-!
# BBM Lorentz and Strong Fractional Poincaré–Sobolev Inequalities on Balls and Cubes

This module formalizes the endpoint Lorentz `(n / α)', 1` and strong `(n / α)'` Bourgain–Brezis–
Mironescu (BBM) fractional Poincaré–Sobolev inequalities on Euclidean balls `Metric.ball x₀ R` and
Euclidean open cubes `MeasureTheory.openCube c R` (`2 ≤ n`, `0 < α < 1`, `(n / α)' = n / (n - α)`)
from `arXiv:2406.13772v1` under standard Lean axioms, upgrading
`fractional_relative_isoperimetric` via coarea/layer-cake truncation (`[MPW]`).

## Main declarations

* `Papers.arxiv_2406_13772.exists_normalizedELorentzNorm_ball_sub_setAverage_le_bbm`
* `Papers.arxiv_2406_13772.exists_normalizedELorentzNorm_openCube_sub_setAverage_le_bbm`
* `Papers.arxiv_2406_13772.exists_eLpNorm_ball_sub_setAverage_le_bbm`
* `Papers.arxiv_2406_13772.exists_eLpNorm_openCube_sub_setAverage_le_bbm`

## Source correspondence

Corresponds to `main.tex`, Section 2:

* Equation (7) (`\label{PS-BBM-Lorentz}`, line 566):
  `exists_normalizedELorentzNorm_ball_sub_setAverage_le_bbm`,
  `exists_normalizedELorentzNorm_openCube_sub_setAverage_le_bbm`.
* Equation (5) (`\label{PS-BBM}`, line 537):
  `exists_eLpNorm_ball_sub_setAverage_le_bbm`,
  `exists_eLpNorm_openCube_sub_setAverage_le_bbm`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Module Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2406_13772

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### 1. Coarea / Layer-Cake Upgrade to Lorentz `(n / α)', 1` and Strong `(n / α)'` -/

section CoareaUpgrade

private lemma lintegral_Ioi_indicator_sub_eq {a b m : ℝ} (ha : m ≤ a) (hb : m ≤ b) :
    ∫⁻ s in Ioi (0 : ℝ),
        ‖({ _x : Unit | m + s < a} : Set Unit).indicator (fun _ ↦ (1 : ℝ)) () -
          ({ _x : Unit | m + s < b} : Set Unit).indicator (fun _ ↦ (1 : ℝ)) ()‖ₑ ∂volume =
      ‖a - b‖ₑ := by
  wlog hab : a ≤ b generalizing a b
  · have hba : b ≤ a := le_of_not_ge hab
    rw [eNorm_sub_rev a b]
    calc ∫⁻ s in Ioi (0 : ℝ),
          ‖({x : Unit | m + s < a} : Set Unit).indicator (fun _ ↦ (1 : ℝ)) () -
            ({x : Unit | m + s < b} : Set Unit).indicator (fun _ ↦ (1 : ℝ)) ()‖ₑ ∂volume
        = ∫⁻ s in Ioi (0 : ℝ),
            ‖({x : Unit | m + s < b} : Set Unit).indicator (fun _ ↦ (1 : ℝ)) () -
              ({x : Unit | m + s < a} : Set Unit).indicator (fun _ ↦ (1 : ℝ)) ()‖ₑ ∂volume := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_; rw [eNorm_sub_rev]
      _ = ‖b - a‖ₑ := this hb ha hba
  have hcongr : ∫⁻ s in Ioi (0 : ℝ),
        ‖({x : Unit | m + s < a} : Set Unit).indicator (fun _ ↦ (1 : ℝ)) () -
          ({x : Unit | m + s < b} : Set Unit).indicator (fun _ ↦ (1 : ℝ)) ()‖ₑ ∂volume =
      ∫⁻ s in Ioi (0 : ℝ), (Ico (a - m) (b - m)).indicator (fun _ ↦ (1 : ℝ≥0∞)) s ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s (_ : 0 < s) ↦ ?_
    by_cases hsa : m + s < a <;> by_cases hsb : m + s < b
    · have hnotin : s ∉ Ico (a - m) (b - m) := fun h ↦ hsa.not_ge (by linarith [h.1])
      simp [hsa, hsb, hnotin]
    · exact False.elim (hsb (hsa.trans_le hab))
    · have hin : s ∈ Ico (a - m) (b - m) := ⟨by linarith, by linarith⟩
      simp [hsa, hsb, hin]
    · have hnotin : s ∉ Ico (a - m) (b - m) := fun h ↦ hsb (by linarith [h.2])
      simp [hsa, hsb, hnotin]
  rw [hcongr, setLIntegral_indicator measurableSet_Ico, setLIntegral_const, one_mul]
  have hcongr_set : Ico (a - m) (b - m) ∩ Ioi (0 : ℝ) =ᵐ[volume] Ioo (a - m) (b - m) := by
    rcases eq_or_lt_of_le ha with h_eq | ha'
    · rw [← h_eq, sub_self]
      have : Ico (0 : ℝ) (b - m) ∩ Ioi 0 = Ioo 0 (b - m) := by
        ext s; simp only [mem_inter_iff, mem_Ico, mem_Ioi, mem_Ioo]
        exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1.le, h.2⟩, h.1⟩⟩
      rw [this]
    · have : Ico (a - m) (b - m) ∩ Ioi 0 = Ico (a - m) (b - m) :=
        inter_eq_left.2 fun s hs ↦ (sub_pos.2 ha').trans_le hs.1
      rw [this]; exact Ioo_ae_eq_Ico.symm
  rw [measure_congr hcongr_set, Real.volume_Ioo, ← ofReal_norm, Real.norm_eq_abs,
    abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab)]
  congr 1; ring

private lemma measurable_double_lintegral_right {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (F : α → α → ℝ → ℝ≥0∞)
    (hF : Measurable fun p : (α × α) × ℝ ↦ F p.1.1 p.1.2 p.2) :
    Measurable fun s : ℝ ↦ ∫⁻ x, ∫⁻ y, F x y s ∂μ ∂μ := by
  have h1 : Measurable fun q : (α × ℝ) × α ↦ F q.1.1 q.2 q.1.2 :=
    hF.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
  have h_inner : Measurable fun p : α × ℝ ↦ ∫⁻ y, F p.1 y p.2 ∂μ :=
    Measurable.lintegral_prod_right' h1
  have h2 : Measurable fun q : ℝ × α ↦ ∫⁻ y, F q.2 y q.1 ∂μ :=
    h_inner.comp (measurable_snd.prodMk measurable_fst)
  exact Measurable.lintegral_prod_right' h2

private lemma eLorentzNorm_posPart_sub_const_le_bbm {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {U : Set (Euc n)} (hUo : IsOpen U) (hUconv : Convex ℝ U)
    (hU0 : 0 < volume U) (hUtop : volume U < ∞) {D κ : ℝ} (hD : 0 < D) (hκ : 0 < κ)
    (hdiam : ∀ x ∈ U, U ⊆ Metric.ball x D)
    (hlb : ∀ x ∈ U, ∀ r ∈ Ioc 0 D, ENNReal.ofReal (κ * r ^ n) ≤ volume (Metric.ball x r ∩ U))
    {g : Euc n → ℝ} (hgm : Measurable g) (m : ℝ)
    (hmed : ∀ s : ℝ, 0 < s → volume {x ∈ U | m + s < g x} ≤ volume U / 2) :
    let q : ℝ := (n : ℝ) / ((n : ℝ) - α)
    let C_iso : ℝ := 5 ^ (n + 1) * 2 ^ (n + 3) *
      (volume.real (Metric.ball (0 : Euc n) 1) + 1) * max (κ⁻¹) 1 / κ ^ 2
    MeasureTheory.eLorentzNorm (fun x ↦ max (g x - m) 0) (ENNReal.ofReal q) 1
        (volume.restrict U) ≤
      ENNReal.ofReal (2 * C_iso * (1 - α)) *
        ∫⁻ x in U, ∫⁻ y in U,
          ENNReal.ofReal (|g x - g y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by
  intro q C_iso
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hna_pos : 0 < (n : ℝ) - α := by linarith
  have hq_pos : 0 < q := div_pos hn_pos hna_pos
  have hq_le2 : q ≤ 2 := by dsimp [q]; rw [div_le_iff₀ hna_pos]; nlinarith
  have hq_inv : (1 : ℝ) / q = ((n : ℝ) - α) / n := by dsimp [q]; rw [one_div_div]
  let E_s : ℝ → Set (Euc n) := fun s ↦ {x ∈ U | m + s < g x}
  have hE_meas : ∀ s, MeasurableSet (E_s s) := fun s ↦
    hUo.measurableSet.inter (measurableSet_lt measurable_const hgm)
  have hlayer : MeasureTheory.eLorentzNorm (fun x ↦ max (g x - m) 0) (ENNReal.ofReal q) 1
      (volume.restrict U) =
      ENNReal.ofReal q * ∫⁻ s in Ioi (0 : ℝ), volume (E_s s) ^ (1 / q) ∂volume := by
    have hpow := MeasureTheory.eLorentzNorm_rpow_eq_lintegral_meas_lt
      (fun x ↦ max (g x - m) 0) hq_pos one_pos (volume.restrict U)
    rw [ENNReal.rpow_one] at hpow
    have h1_pow : MeasureTheory.eLorentzNorm (fun x ↦ max (g x - m) 0) (ENNReal.ofReal q) 1
        (volume.restrict U) =
        MeasureTheory.eLorentzNorm (fun x ↦ max (g x - m) 0) (ENNReal.ofReal q)
          (ENNReal.ofReal 1) (volume.restrict U) := by
      rw [ENNReal.ofReal_one]
    rw [h1_pow, hpow]; congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [sub_self, Real.rpow_zero, ENNReal.ofReal_one, one_mul, one_div (q : ℝ),
      Measure.restrict_apply' hUo.measurableSet]
    congr 2; ext x
    simp only [mem_ofPred_eq, mem_inter_iff, E_s, ← ofReal_norm, Real.norm_eq_abs]
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.le, abs_of_nonneg (le_max_right _ _)]
    constructor
    · rintro ⟨hx, hxU⟩; refine ⟨hxU, ?_⟩
      rcases lt_max_iff.1 hx with h | h
      · linarith
      · exact absurd h hs.not_gt
    · rintro ⟨hxU, h⟩; exact ⟨lt_max_iff.2 (Or.inl (by linarith)), hxU⟩
  have hiso_s : ∀ s ∈ Ioi (0 : ℝ), volume (E_s s) ^ (1 / q) ≤
      ENNReal.ofReal (C_iso * (1 - α)) *
        ∫⁻ x in U, ∫⁻ y in U,
          ENNReal.ofReal (|(E_s s).indicator (1 : Euc n → ℝ) x - (E_s s).indicator 1 y| /
            ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := fun s (hs : 0 < s) ↦ by
    rw [hq_inv]
    exact fractional_relative_isoperimetric hn hα0 hα1 hUo hUconv hU0 hUtop (hE_meas s)
      (fun _ hx ↦ hx.1) (hmed s hs) hD hκ hdiam hlb
  let Φ : Euc n → Euc n → ℝ → ℝ≥0∞ := fun x y s ↦
    ENNReal.ofReal (|(E_s s).indicator (1 : Euc n → ℝ) x - (E_s s).indicator 1 y| /
      ‖x - y‖ ^ ((n : ℝ) + α))
  have hΦ_meas : Measurable fun p : (Euc n × Euc n) × ℝ ↦ Φ p.1.1 p.1.2 p.2 := by
    have h_ind_m : Measurable fun q : Euc n × ℝ ↦ (E_s q.2).indicator (1 : Euc n → ℝ) q.1 := by
      have hset : MeasurableSet {q : Euc n × ℝ | q.1 ∈ U ∧ m + q.2 < g q.1} :=
        (hUo.measurableSet.preimage measurable_fst).inter
          (measurableSet_lt (measurable_const.add measurable_snd) (hgm.comp measurable_fst))
      have hfun : (fun q : Euc n × ℝ ↦ (E_s q.2).indicator (1 : Euc n → ℝ) q.1) =
          {q : Euc n × ℝ | q.1 ∈ U ∧ m + q.2 < g q.1}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext q; by_cases h : q.1 ∈ U ∧ m + q.2 < g q.1 <;> simp [E_s, h]
      rw [hfun]; exact measurable_const.indicator hset
    have h1 : Measurable fun p : (Euc n × Euc n) × ℝ ↦
        (E_s p.2).indicator (1 : Euc n → ℝ) p.1.1 :=
      h_ind_m.comp (measurable_fst.fst.prodMk measurable_snd)
    have h2 : Measurable fun p : (Euc n × Euc n) × ℝ ↦
        (E_s p.2).indicator (1 : Euc n → ℝ) p.1.2 :=
      h_ind_m.comp (measurable_fst.snd.prodMk measurable_snd)
    exact ENNReal.measurable_ofReal.comp
      (((measurable_norm).comp (h1.sub h2)).div
        (((measurable_fst.fst.sub measurable_fst.snd).norm).pow_const _))
  have h_tonelli : ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x in U, ∫⁻ y in U, Φ x y s ∂volume ∂volume ∂volume =
      ∫⁻ x in U, ∫⁻ y in U, ∫⁻ s in Ioi (0 : ℝ), Φ x y s ∂volume ∂volume ∂volume := by
    let μ_U : Measure (Euc n) := volume.restrict U
    let ν : Measure ℝ := volume.restrict (Ioi 0)
    have h1 : ∀ s, ∫⁻ x in U, ∫⁻ y in U, Φ x y s ∂volume ∂volume =
        ∫⁻ z : Euc n × Euc n, Φ z.1 z.2 s ∂(μ_U.prod μ_U) := fun s ↦
      (lintegral_prod (fun z : Euc n × Euc n ↦ Φ z.1 z.2 s)
        (hΦ_meas.comp (measurable_id.prodMk measurable_const)).aemeasurable).symm
    have h2 : ∫⁻ x in U, ∫⁻ y in U, ∫⁻ s in Ioi (0 : ℝ), Φ x y s ∂volume ∂volume ∂volume =
        ∫⁻ z : Euc n × Euc n, ∫⁻ s, Φ z.1 z.2 s ∂ν ∂(μ_U.prod μ_U) :=
      (lintegral_prod (fun z : Euc n × Euc n ↦ ∫⁻ s, Φ z.1 z.2 s ∂ν)
        hΦ_meas.lintegral_prod_right'.aemeasurable).symm
    simp_rw [h1, h2]
    exact (lintegral_lintegral_swap (μ := μ_U.prod μ_U) (ν := ν)
      (f := fun z s ↦ Φ z.1 z.2 s) hΦ_meas.aemeasurable).symm
  have h_fiber : ∀ x ∈ U, ∀ y ∈ U,
      ∫⁻ s in Ioi (0 : ℝ), Φ x y s ∂volume ≤
        ENNReal.ofReal (|g x - g y| / ‖x - y‖ ^ ((n : ℝ) + α)) := fun x hx y hy ↦ by
    rcases eq_or_ne x y with rfl | hxy
    · have h0 : ∀ s : ℝ, Φ x x s = 0 := fun s ↦ by dsimp [Φ]; simp
      simp [h0]
    · have hd_pos : 0 < ‖x - y‖ ^ ((n : ℝ) + α) :=
        Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy)) _
      have hcongr : ∫⁻ s in Ioi (0 : ℝ), Φ x y s ∂volume =
          ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((‖x - y‖ ^ ((n : ℝ) + α))⁻¹) *
            ‖({ _z : Unit | m + s < max (g x) m} : Set Unit).indicator (fun _ ↦ (1 : ℝ)) () -
              ({ _z : Unit | m + s < max (g y) m} : Set Unit).indicator (fun _ ↦ (1 : ℝ)) ()‖ₑ
            ∂volume := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
        dsimp [Φ]
        rw [div_eq_mul_inv, mul_comm, ENNReal.ofReal_mul (inv_nonneg.2 hd_pos.le),
          ← Real.norm_eq_abs, ofReal_norm]
        congr 1
        have hfx : (E_s s).indicator (1 : Euc n → ℝ) x =
            ({ _z : Unit | m + s < max (g x) m} : Set Unit).indicator (fun _ ↦ (1 : ℝ)) () := by
          have hiff : m + s < g x ↔ m + s < max (g x) m :=
            ⟨fun h ↦ lt_max_of_lt_left h, fun h ↦
              (lt_max_iff.1 h).elim id fun hm ↦ absurd hm (by linarith)⟩
          dsimp [E_s]; by_cases hgx : m + s < g x
          · have h1 : m + s < max (g x) m := hiff.1 hgx
            simp [hx, hgx, h1]
          · have h1 : ¬ m + s < max (g x) m := fun h ↦ hgx (hiff.2 h)
            simp [hx, hgx, h1]
        have hfy : (E_s s).indicator (1 : Euc n → ℝ) y =
            ({ _z : Unit | m + s < max (g y) m} : Set Unit).indicator (fun _ ↦ (1 : ℝ)) () := by
          have hiff : m + s < g y ↔ m + s < max (g y) m :=
            ⟨fun h ↦ lt_max_of_lt_left h, fun h ↦
              (lt_max_iff.1 h).elim id fun hm ↦ absurd hm (by linarith)⟩
          dsimp [E_s]; by_cases hgy : m + s < g y
          · have h1 : m + s < max (g y) m := hiff.1 hgy
            simp [hy, hgy, h1]
          · have h1 : ¬ m + s < max (g y) m := fun h ↦ hgy (hiff.2 h)
            simp [hy, hgy, h1]
        rw [hfx, hfy]
      have hm_ind : ∀ a : ℝ, Measurable fun s : ℝ ↦
          ({ _z : Unit | m + s < a} : Set Unit).indicator (fun _ ↦ (1 : ℝ)) () := fun a ↦ by
        have hfun : (fun s : ℝ ↦
            ({ _z : Unit | m + s < a} : Set Unit).indicator (fun _ ↦ (1 : ℝ)) ()) =
            {s : ℝ | m + s < a}.indicator (fun _ ↦ (1 : ℝ)) := by
          ext s; by_cases hs' : m + s < a <;> simp [hs']
        rw [hfun]
        exact measurable_const.indicator
          (measurableSet_lt (measurable_const.add measurable_id) measurable_const)
      rw [hcongr]
      have hmul_out : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((‖x - y‖ ^ ((n : ℝ) + α))⁻¹) *
          ‖({ _z : Unit | m + s < max (g x) m} : Set Unit).indicator (fun _ ↦ (1 : ℝ)) () -
            ({ _z : Unit | m + s < max (g y) m} : Set Unit).indicator (fun _ ↦ (1 : ℝ)) ()‖ₑ
          ∂volume =
          ENNReal.ofReal ((‖x - y‖ ^ ((n : ℝ) + α))⁻¹) *
            ∫⁻ s in Ioi (0 : ℝ),
              ‖({ _z : Unit | m + s < max (g x) m} : Set Unit).indicator (fun _ ↦ (1 : ℝ)) () -
                ({ _z : Unit | m + s < max (g y) m} : Set Unit).indicator (fun _ ↦ (1 : ℝ)) ()‖ₑ
              ∂volume :=
        lintegral_const_mul _ (((hm_ind (max (g x) m)).sub (hm_ind (max (g y) m))).eNorm)
      rw [hmul_out,
        lintegral_Ioi_indicator_sub_eq (le_max_right (g x) m) (le_max_right (g y) m)]
      rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_mul (inv_nonneg.2 hd_pos.le),
        mul_comm, ← div_eq_mul_inv]
      refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hd_pos.le)
      rcases le_total (g x) m with hgx | hgx <;> rcases le_total (g y) m with hgy | hgy
      · rw [max_eq_right hgx, max_eq_right hgy, sub_self, abs_zero]; exact abs_nonneg _
      · rw [max_eq_right hgx, max_eq_left hgy, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 hgy), abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_left hgx, max_eq_right hgy, abs_of_nonneg (sub_nonneg.2 hgx),
          abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_left hgx, max_eq_left hgy]
  have hm_s : Measurable fun s ↦ ∫⁻ x in U, ∫⁻ y in U, Φ x y s ∂volume ∂volume :=
    measurable_double_lintegral_right (volume.restrict U) Φ hΦ_meas
  have hmul_const : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (C_iso * (1 - α)) *
        ∫⁻ x in U, ∫⁻ y in U, Φ x y s ∂volume ∂volume ∂volume =
      ENNReal.ofReal (C_iso * (1 - α)) *
        ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x in U, ∫⁻ y in U, Φ x y s ∂volume ∂volume ∂volume :=
    lintegral_const_mul _ hm_s
  have h1a : 0 < 1 - α := by linarith
  have hq_prod : ENNReal.ofReal q * ENNReal.ofReal (C_iso * (1 - α)) ≤
      ENNReal.ofReal (2 * C_iso * (1 - α)) := by
    rw [← ENNReal.ofReal_mul hq_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ C_iso * (1 - α) := by positivity
    nlinarith [hq_le2]
  have hstep1 : MeasureTheory.eLorentzNorm (fun x ↦ max (g x - m) 0) (ENNReal.ofReal q) 1
      (volume.restrict U) ≤
      ENNReal.ofReal q * (ENNReal.ofReal (C_iso * (1 - α)) *
        ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x in U, ∫⁻ y in U, Φ x y s ∂volume ∂volume ∂volume) := by
    rw [hlayer, ← hmul_const]
    exact mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi hiso_s) _
  have hstep2 : ENNReal.ofReal q * (ENNReal.ofReal (C_iso * (1 - α)) *
        ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x in U, ∫⁻ y in U, Φ x y s ∂volume ∂volume ∂volume) =
      (ENNReal.ofReal q * ENNReal.ofReal (C_iso * (1 - α))) *
        ∫⁻ x in U, ∫⁻ y in U, ∫⁻ s in Ioi (0 : ℝ), Φ x y s ∂volume ∂volume ∂volume := by
    rw [← mul_assoc, h_tonelli]
  have hstep3 : (ENNReal.ofReal q * ENNReal.ofReal (C_iso * (1 - α))) *
        ∫⁻ x in U, ∫⁻ y in U, ∫⁻ s in Ioi (0 : ℝ), Φ x y s ∂volume ∂volume ∂volume ≤
      ENNReal.ofReal (2 * C_iso * (1 - α)) *
        ∫⁻ x in U, ∫⁻ y in U,
          ENNReal.ofReal (|g x - g y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume :=
    mul_le_mul hq_prod (setLIntegral_mono' hUo.measurableSet fun x hx ↦
      setLIntegral_mono' hUo.measurableSet fun y hy ↦ h_fiber x hx y hy) zero_le zero_le
  exact hstep1.trans (hstep2.le.trans hstep3)

private lemma exists_median_measure_le_half {n : ℕ} {U : Set (Euc n)} (hUm : MeasurableSet U)
    (hU0 : 0 < volume U) (hUtop : volume U < ∞) {g : Euc n → ℝ}
    (hg_int : IntegrableOn g U volume) (hgm : Measurable g) :
    ∃ m : ℝ, (∀ s : ℝ, 0 < s → volume {x ∈ U | m + s < g x} ≤ volume U / 2) ∧
      (∀ s : ℝ, 0 < s → volume {x ∈ U | g x < m - s} ≤ volume U / 2) := by
  let S : Set ℝ := {t : ℝ | volume {x ∈ U | t < g x} ≤ volume U / 2}
  have hS_ne : S.Nonempty := by
    have hUpos_r : 0 < volume.real U := ENNReal.toReal_pos hU0.ne' hUtop.ne
    let t : ℝ := 2 * (∫ x in U, |g x| ∂volume) / volume.real U + 1
    have ht_pos : 0 < t := by
      have : 0 ≤ ∫ x in U, |g x| ∂volume := integral_nonneg fun _ ↦ abs_nonneg _
      positivity
    refine ⟨t, ?_⟩
    have hmark : ENNReal.ofReal t * volume {x ∈ U | t < g x} ≤
        ∫⁻ x in U, ‖g x‖ₑ ∂volume := by
      have hsub : {x ∈ U | t < g x} ⊆ {x ∈ U | ENNReal.ofReal t ≤ ‖g x‖ₑ} := by
        intro x ⟨hxU, hx⟩
        refine ⟨hxU, ?_⟩
        rw [← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (hx.le.trans (le_abs_self _))
      have h_mul := mul_meas_ge_le_lintegral₀
        (hgm.eNorm.aemeasurable.restrict (μ := volume) (s := U)) (ENNReal.ofReal t)
      rw [Measure.restrict_apply' hUm] at h_mul
      have hset_eq : {a | ENNReal.ofReal t ≤ ‖g a‖ₑ} ∩ U = {x ∈ U | ENNReal.ofReal t ≤ ‖g x‖ₑ} := by
        ext x; exact and_comm
      rw [hset_eq] at h_mul
      exact (mul_le_mul_right (measure_mono hsub) _).trans h_mul
    have hnorm_lt : ∫⁻ x in U, ‖g x‖ₑ ∂volume = ENNReal.ofReal (∫ x in U, |g x| ∂volume) := by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hg_int]
      simp only [Real.norm_eq_abs]
    rw [hnorm_lt] at hmark
    have hdiv : volume {x ∈ U | t < g x} ≤
        ENNReal.ofReal (∫ x in U, |g x| ∂volume) / ENNReal.ofReal t :=
      (ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 ht_pos).ne')
        (.inl ENNReal.ofReal_ne_top)).2 (by rw [mul_comm]; exact hmark)
    refine hdiv.trans ?_
    rw [ENNReal.div_le_iff_le_mul (.inl (ENNReal.ofReal_pos.2 ht_pos).ne')
      (.inl ENNReal.ofReal_ne_top), ← ofReal_measureReal hUtop.ne, ENNReal.div_eq_inv_mul,
      show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) by
        rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hint_nn : 0 ≤ ∫ x in U, |g x| ∂volume := integral_nonneg fun _ ↦ abs_nonneg _
    calc ∫ x in U, |g x| ∂volume
        = (1 / 2 * volume.real U) * (2 * (∫ x in U, |g x| ∂volume) / volume.real U) := by
          field_simp [hUpos_r.ne']
      _ ≤ (1 / 2 * volume.real U) * t := by
          gcongr; dsimp [t]; linarith
  have hS_bdd : BddBelow S := by
    have hUpos_r : 0 < volume.real U := ENNReal.toReal_pos hU0.ne' hUtop.ne
    let b : ℝ := 3 * (∫ x in U, |g x| ∂volume) / volume.real U + 1
    have hb_pos : 0 < b := by
      have : 0 ≤ ∫ x in U, |g x| ∂volume := integral_nonneg fun _ ↦ abs_nonneg _
      positivity
    refine ⟨-b, fun t ht ↦ ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    have hmark : ENNReal.ofReal b * volume {x ∈ U | g x < -b} ≤
        ∫⁻ x in U, ‖g x‖ₑ ∂volume := by
      have hsub : {x ∈ U | g x < -b} ⊆ {x ∈ U | ENNReal.ofReal b ≤ ‖g x‖ₑ} := by
        intro x ⟨hxU, hx⟩
        refine ⟨hxU, ?_⟩
        rw [← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (by linarith [neg_abs_le (g x)])
      have h_mul := mul_meas_ge_le_lintegral₀
        (hgm.eNorm.aemeasurable.restrict (μ := volume) (s := U)) (ENNReal.ofReal b)
      rw [Measure.restrict_apply' hUm] at h_mul
      have hset_eq : {a | ENNReal.ofReal b ≤ ‖g a‖ₑ} ∩ U = {x ∈ U | ENNReal.ofReal b ≤ ‖g x‖ₑ} := by
        ext x; exact and_comm
      rw [hset_eq] at h_mul
      exact (mul_le_mul_right (measure_mono hsub) _).trans h_mul
    have hnorm_lt : ∫⁻ x in U, ‖g x‖ₑ ∂volume = ENNReal.ofReal (∫ x in U, |g x| ∂volume) := by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hg_int]
      simp only [Real.norm_eq_abs]
    rw [hnorm_lt] at hmark
    have hlt_half : volume {x ∈ U | g x < -b} < volume U / 2 := by
      have hdiv : volume {x ∈ U | g x < -b} ≤
          ENNReal.ofReal (∫ x in U, |g x| ∂volume) / ENNReal.ofReal b :=
        (ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 hb_pos).ne')
          (.inl ENNReal.ofReal_ne_top)).2 (by rw [mul_comm]; exact hmark)
      refine hdiv.trans_lt ?_
      rw [ENNReal.div_lt_iff (.inl (ENNReal.ofReal_pos.2 hb_pos).ne')
        (.inl ENNReal.ofReal_ne_top), ← ofReal_measureReal hUtop.ne, ENNReal.div_eq_inv_mul,
        show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) by
          rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
      have hint_nn : 0 ≤ ∫ x in U, |g x| ∂volume := integral_nonneg fun _ ↦ abs_nonneg _
      have heq : (1 / 2 * volume.real U) * (3 * (∫ x in U, |g x| ∂volume) / volume.real U) =
          (3 / 2) * ∫ x in U, |g x| ∂volume := by
        field_simp [hUpos_r.ne']
      calc ∫ x in U, |g x| ∂volume
          < (3 / 2) * ∫ x in U, |g x| ∂volume + 1 / 2 * volume.real U := by linarith
        _ = (1 / 2 * volume.real U) * b := by
            dsimp [b]; linarith
    have hU_sub : U ⊆ {x ∈ U | g x < -b} ∪ {x ∈ U | t < g x} := fun x hx ↦ by
      by_cases hx1 : g x < -b
      · exact Or.inl ⟨hx, hx1⟩
      · exact Or.inr ⟨hx, by linarith⟩
    have hU_le : volume U ≤ volume {x ∈ U | g x < -b} + volume {x ∈ U | t < g x} :=
      (measure_mono hU_sub).trans (measure_union_le _ _)
    have hfin_t : volume {x ∈ U | t < g x} ≠ ∞ :=
      (measure_mono (fun _ (h : _ ∈ {x ∈ U | t < g x}) ↦ h.1) |>.trans_lt hUtop).ne
    have hlt_strict : volume {x ∈ U | g x < -b} + volume {x ∈ U | t < g x} <
        volume U / 2 + volume U / 2 :=
      ENNReal.add_lt_add_of_lt_of_le hfin_t hlt_half ht
    rw [ENNReal.add_halves] at hlt_strict
    exact hlt_strict.not_ge hU_le
  refine ⟨sInf S, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨t₀, ht₀, ht₀_lt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : sInf S < sInf S + s)
    refine (measure_mono fun x hx ↦ ?_).trans ht₀
    exact ⟨hx.1, ht₀_lt.trans hx.2⟩
  · have hnot : sInf S - s / 2 ∉ S := fun h ↦ (csInf_le hS_bdd h).not_gt (by linarith)
    have hgt : volume U / 2 < volume {x ∈ U | sInf S - s / 2 < g x} := by simpa [S] using hnot
    have hdisj : Disjoint {x ∈ U | g x < sInf S - s} {x ∈ U | sInf S - s / 2 < g x} := by
      rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.2]
    have hsub : {x ∈ U | g x < sInf S - s} ∪ {x ∈ U | sInf S - s / 2 < g x} ⊆ U :=
      union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1)
    have hsum : volume {x ∈ U | g x < sInf S - s} + volume {x ∈ U | sInf S - s / 2 < g x} ≤
        volume U := by
      have hm2 : MeasurableSet {x ∈ U | sInf S - s / 2 < g x} :=
        hUm.inter (measurableSet_lt measurable_const hgm)
      rw [← measure_union hdisj hm2]
      exact measure_mono hsub
    by_contra hcon; rw [not_le] at hcon
    have hlt := ENNReal.add_lt_add hcon hgt
    rw [ENNReal.add_halves] at hlt
    exact hlt.not_ge hsum

private lemma normalizedELorentzNorm_sub_setAverage_le_bbm_of_domain {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {U : Set (Euc n)} (hUo : IsOpen U) (hUconv : Convex ℝ U)
    (hU0 : 0 < volume U) (hUtop : volume U < ∞) {D κ : ℝ} (hD : 0 < D) (hκ : 0 < κ)
    (hdiam : ∀ x ∈ U, U ⊆ Metric.ball x D)
    (hlb : ∀ x ∈ U, ∀ r ∈ Ioc 0 D, ENNReal.ofReal (κ * r ^ n) ≤ volume (Metric.ball x r ∩ U))
    {f : Euc n → ℝ} (hf : IntegrableOn f U volume) :
    let q : ℝ := (n : ℝ) / ((n : ℝ) - α)
    let C_iso : ℝ := 5 ^ (n + 1) * 2 ^ (n + 3) *
      (volume.real (Metric.ball (0 : Euc n) 1) + 1) * max (κ⁻¹) 1 / κ ^ 2
    normalizedELorentzNorm U (fun x ↦ f x - ⨍ y in U, f y ∂volume) (ENNReal.ofReal q) 1 ≤
      ENNReal.ofReal (64 * C_iso * (1 - α)) * (volume U) ^ (α / n) *
        ⨍⁻ x in U, ∫⁻ y in U,
          ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by
  intro q C_iso
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hna_pos : 0 < (n : ℝ) - α := by linarith
  have hq_pos : 0 < q := div_pos hn_pos hna_pos
  have hq_gt1 : 1 < q := (one_lt_div hna_pos).2 (by linarith)
  have hq_inv : (1 : ℝ) / q = ((n : ℝ) - α) / n := by dsimp [q]; rw [one_div_div]
  have hf_ind : AEStronglyMeasurable (U.indicator f) volume :=
    (aestronglyMeasurable_indicator_iff hUo.measurableSet).2 hf.1
  let g : Euc n → ℝ := hf_ind.mk (U.indicator f)
  have hgm : Measurable g := hf_ind.stronglyMeasurable_mk.measurable
  have hfg_ae : f =ᵐ[volume.restrict U] g := by
    have h1 : U.indicator f =ᵐ[volume.restrict U] g := ae_restrict_of_ae hf_ind.ae_eq_mk
    have h0 : f =ᵐ[volume.restrict U] U.indicator f :=
      (ae_restrict_mem hUo.measurableSet).mono fun x hx ↦ (indicator_of_mem hx f).symm
    exact h0.trans h1
  have hg_int : IntegrableOn g U volume := hf.congr_fun_ae hfg_ae
  have havg_eq : ⨍ y in U, f y ∂volume = ⨍ y in U, g y ∂volume := average_congr hfg_ae
  have hlhs_congr : normalizedELorentzNorm U (fun x ↦ f x - ⨍ y in U, f y ∂volume)
      (ENNReal.ofReal q) 1 =
      normalizedELorentzNorm U (fun x ↦ g x - ⨍ y in U, g y ∂volume) (ENNReal.ofReal q) 1 := by
    rw [havg_eq]
    exact normalizedELorentzNorm_congr_ae (hfg_ae.mono fun x hx ↦ by rw [hx])
      (ENNReal.ofReal q) 1
  have hrhs_congr : ⨍⁻ x in U, ∫⁻ y in U,
        ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume =
      ⨍⁻ x in U, ∫⁻ y in U,
        ENNReal.ofReal (|g x - g y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by
    rw [setLAverage_eq, setLAverage_eq]; congr 1
    have hswap1 : ∫⁻ x in U, ∫⁻ y in U,
          ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume =
        ∫⁻ x in U, ∫⁻ y in U,
          ENNReal.ofReal (|f x - g y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by
      refine setLIntegral_congr_fun hUo.measurableSet fun x _ ↦ ?_
      refine lintegral_congr_ae (hfg_ae.mono fun y hy ↦ ?_)
      change ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α)) =
        ENNReal.ofReal (|f x - g y| / ‖x - y‖ ^ ((n : ℝ) + α))
      rw [hy]
    have hswap2 : ∫⁻ x in U, ∫⁻ y in U,
          ENNReal.ofReal (|f x - g y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume =
        ∫⁻ x in U, ∫⁻ y in U,
          ENNReal.ofReal (|g x - g y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by
      calc ∫⁻ x in U, ∫⁻ y in U,
            ENNReal.ofReal (|f x - g y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume
          = ∫⁻ x in U, ∫⁻ y in U,
              ENNReal.ofReal (|g y - f x| / ‖y - x‖ ^ ((n : ℝ) + α)) ∂volume ∂volume :=
            setLIntegral_congr_fun hUo.measurableSet fun x _ ↦
              setLIntegral_congr_fun hUo.measurableSet fun y _ ↦ by
                rw [abs_sub_comm, norm_sub_rev]
        _ = ∫⁻ y in U, ∫⁻ x in U,
              ENNReal.ofReal (|g y - f x| / ‖y - x‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by
            have hKae : AEStronglyMeasurable (fun p : Euc n × Euc n ↦
                ENNReal.ofReal (|g p.2 - f p.1| / ‖p.2 - p.1‖ ^ ((n : ℝ) + α)))
                ((volume.restrict U).prod (volume.restrict U)) := by
              have hfa : AEStronglyMeasurable (fun p : Euc n × Euc n ↦ f p.1)
                  ((volume.restrict U).prod (volume.restrict U)) :=
                hf.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
              have hga : AEStronglyMeasurable (fun p : Euc n × Euc n ↦ g p.2)
                  ((volume.restrict U).prod (volume.restrict U)) :=
                (hgm.comp measurable_snd).aestronglyMeasurable
              have hdenm : Measurable (fun p : Euc n × Euc n ↦
                  (‖p.2 - p.1‖ ^ ((n : ℝ) + α))⁻¹) :=
                ((continuous_norm.comp
                  (continuous_snd.sub continuous_fst)).measurable.pow_const _).inv
              have hprod_ae : AEStronglyMeasurable
                  (fun p : Euc n × Euc n ↦ |g p.2 - f p.1| * (‖p.2 - p.1‖ ^ ((n : ℝ) + α))⁻¹)
                  ((volume.restrict U).prod (volume.restrict U)) :=
                ((hga.sub hfa).norm).mul hdenm.aestronglyMeasurable
              simpa only [div_eq_mul_inv] using
                ENNReal.continuous_ofReal.comp_aestronglyMeasurable hprod_ae
            exact lintegral_lintegral_swap hKae.aemeasurable
        _ = ∫⁻ y in U, ∫⁻ x in U,
              ENNReal.ofReal (|g y - g x| / ‖y - x‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by
            refine setLIntegral_congr_fun hUo.measurableSet fun y _ ↦ ?_
            refine lintegral_congr_ae (hfg_ae.mono fun x hx ↦ ?_)
            change ENNReal.ofReal (|g y - f x| / ‖y - x‖ ^ ((n : ℝ) + α)) =
              ENNReal.ofReal (|g y - g x| / ‖y - x‖ ^ ((n : ℝ) + α))
            rw [hx]
    rw [hswap1, hswap2]
  rw [hlhs_congr, hrhs_congr]
  obtain ⟨m, hm_pos, hm_neg⟩ :=
    exists_median_measure_le_half hUo.measurableSet hU0 hUtop hg_int hgm
  have hplus := eLorentzNorm_posPart_sub_const_le_bbm hn hα0 hα1 hUo hUconv hU0 hUtop hD hκ
    hdiam hlb hgm m hm_pos
  have hminus_raw := eLorentzNorm_posPart_sub_const_le_bbm hn hα0 hα1 hUo hUconv hU0 hUtop hD hκ
    hdiam hlb hgm.neg (-m) fun s hs ↦ by
      have hset : {x ∈ U | -m + s < (-g) x} = {x ∈ U | g x < m - s} := by
        ext x; simp only [mem_ofPred_eq, Pi.neg_apply]
        exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, by linarith⟩, fun ⟨hx, h⟩ ↦ ⟨hx, by linarith⟩⟩
      rw [hset]; exact hm_neg s hs
  have hminus_eq1 : (fun x ↦ max ((-g) x - -m) 0) = (fun x ↦ max (m - g x) 0) := by
    ext x; dsimp only [Pi.neg_apply]; ring_nf
  have hminus_eq2 : ∫⁻ x in U, ∫⁻ y in U,
        ENNReal.ofReal (|(-g) x - (-g) y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume =
      ∫⁻ x in U, ∫⁻ y in U,
        ENNReal.ofReal (|g x - g y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by
    refine setLIntegral_congr_fun hUo.measurableSet fun x _ ↦
      setLIntegral_congr_fun hUo.measurableSet fun y _ ↦ ?_
    dsimp only [Pi.neg_apply]
    rw [show -g x - -g y = -(g x - g y) by ring, abs_neg]
  have hminus : MeasureTheory.eLorentzNorm (fun x ↦ max (m - g x) 0) (ENNReal.ofReal q) 1
      (volume.restrict U) ≤
      ENNReal.ofReal (2 * C_iso * (1 - α)) *
        ∫⁻ x in U, ∫⁻ y in U,
          ENNReal.ofReal (|g x - g y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by
    rw [← hminus_eq1, ← hminus_eq2]; exact hminus_raw
  have hsplit_g : (fun x ↦ g x - m) =
      (fun x ↦ max (g x - m) 0) + (fun x ↦ -max (m - g x) 0) := by
    ext x; dsimp only [Pi.add_apply]
    rcases le_total (g x) m with h | h
    · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring
    · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]; ring
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq_pos).ne'
  have htri_m : MeasureTheory.eLorentzNorm (fun x ↦ g x - m) (ENNReal.ofReal q) 1
      (volume.restrict U) ≤
      ENNReal.ofReal (2 ^ (1 / q) * 4 * C_iso * (1 - α)) *
        ∫⁻ x in U, ∫⁻ y in U,
          ENNReal.ofReal (|g x - g y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by
    rw [hsplit_g]
    have htri := MeasureTheory.eLorentzNorm_add_le
      (fun x ↦ max (g x - m) 0) (fun x ↦ -max (m - g x) 0) hq0 one_ne_zero (volume.restrict U)
    have hneg_norm : MeasureTheory.eLorentzNorm (fun x ↦ -max (m - g x) 0)
        (ENNReal.ofReal q) 1 (volume.restrict U) =
        MeasureTheory.eLorentzNorm (fun x ↦ max (m - g x) 0)
          (ENNReal.ofReal q) 1 (volume.restrict U) :=
      MeasureTheory.eLorentzNorm_neg (fun x ↦ max (m - g x) 0) (ENNReal.ofReal q) 1
        (volume.restrict U)
    rw [hneg_norm, inv_one, ENNReal.toReal_one, sub_self, max_self, add_zero, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hq_pos.le, ← one_div] at htri
    have hadd_le : MeasureTheory.eLorentzNorm (fun x ↦ max (g x - m) 0) (ENNReal.ofReal q) 1
          (volume.restrict U) +
        MeasureTheory.eLorentzNorm (fun x ↦ max (m - g x) 0) (ENNReal.ofReal q) 1
          (volume.restrict U) ≤
      ENNReal.ofReal (4 * C_iso * (1 - α)) *
        ∫⁻ x in U, ∫⁻ y in U,
          ENNReal.ofReal (|g x - g y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by
      have h1a : 0 < 1 - α := by linarith
      calc _ ≤ ENNReal.ofReal (2 * C_iso * (1 - α)) * _ +
              ENNReal.ofReal (2 * C_iso * (1 - α)) * _ := add_le_add hplus hminus
        _ = (ENNReal.ofReal (2 * C_iso * (1 - α)) + ENNReal.ofReal (2 * C_iso * (1 - α))) * _ :=
            (add_mul _ _ _).symm
        _ = ENNReal.ofReal (4 * C_iso * (1 - α)) * _ := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 2; ring
    refine htri.trans ((mul_le_mul_right hadd_le _).trans_eq ?_)
    have h1a : 0 < 1 - α := by linarith
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; ring
  have hnorm_m : normalizedELorentzNorm U (fun x ↦ g x - m) (ENNReal.ofReal q) 1 ≤
      ENNReal.ofReal (8 * C_iso * (1 - α)) * (volume U) ^ (α / n) *
        ⨍⁻ x in U, ∫⁻ y in U,
          ENNReal.ofReal (|g x - g y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by
    rw [normalizedELorentzNorm_eq_mul_eLorentzNorm_indicator hUo.measurableSet hU0.ne' hUtop.ne]
    have hequi : MeasureTheory.EquimeasurableENorm (U.indicator (fun x ↦ g x - m)) volume
        (fun x ↦ g x - m) (volume.restrict U) :=
      (MeasureTheory.equimeasurableENorm_iff.2 fun c ↦ by
        rw [Measure.restrict_apply' hUo.measurableSet]
        congr 1; ext x; by_cases hx : x ∈ U <;> simp [hx]).symm
    rw [hequi.eLorentzNorm_eq, ENNReal.toReal_inv, ENNReal.toReal_ofReal hq_pos.le, ← one_div,
      hq_inv]
    have havg_conv : ∫⁻ x in U, ∫⁻ y in U,
          ENNReal.ofReal (|g x - g y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume =
        volume U * ⨍⁻ x in U, ∫⁻ y in U,
          ENNReal.ofReal (|g x - g y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by
      rw [setLAverage_eq, ENNReal.mul_div_cancel hU0.ne' hUtop.ne]
    have hvol_comb : volume U ^ (-(((n : ℝ) - α) / n)) * volume U = volume U ^ (α / n) := by
      nth_rw 2 [← ENNReal.rpow_one (volume U)]
      rw [← ENNReal.rpow_add _ _ hU0.ne' hUtop.ne]
      congr 1; field_simp [hn_pos.ne']; ring
    have h2_le : (2 : ℝ) ^ (1 / q) * 4 ≤ 8 := by
      have h1q : 1 / q ≤ 1 := (div_le_one hq_pos).2 hq_gt1.le
      have : (2 : ℝ) ^ (1 / q) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two h1q).trans_eq (Real.rpow_one 2)
      linarith
    have h1a : 0 < 1 - α := by linarith
    calc volume U ^ (-(((n : ℝ) - α) / n)) *
          MeasureTheory.eLorentzNorm (fun x ↦ g x - m) (ENNReal.ofReal q) 1 (volume.restrict U)
        ≤ volume U ^ (-(((n : ℝ) - α) / n)) *
            (ENNReal.ofReal (2 ^ (1 / q) * 4 * C_iso * (1 - α)) *
              (volume U * ⨍⁻ x in U, ∫⁻ y in U,
                ENNReal.ofReal (|g x - g y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume)) := by
          gcongr; rw [← havg_conv]; exact htri_m
      _ = ENNReal.ofReal (2 ^ (1 / q) * 4 * C_iso * (1 - α)) *
            (volume U ^ (-(((n : ℝ) - α) / n)) * volume U) *
            ⨍⁻ x in U, ∫⁻ y in U,
              ENNReal.ofReal (|g x - g y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by ring
      _ ≤ ENNReal.ofReal (8 * C_iso * (1 - α)) * (volume U) ^ (α / n) *
            ⨍⁻ x in U, ∫⁻ y in U,
              ENNReal.ofReal (|g x - g y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by
          rw [hvol_comb]; gcongr
  let μ_U : Measure (Euc n) := (volume U)⁻¹ • volume.restrict U
  have hμ_univ : μ_U univ = 1 := by
    dsimp [μ_U]; rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, ENNReal.inv_mul_cancel hU0.ne' hUtop.ne]
  have havg_sub_m : ‖⨍ y in U, g y ∂volume - m‖ₑ ≤
      normalizedELorentzNorm U (fun x ↦ g x - m) (ENNReal.ofReal q) 1 := by
    have h_eq_avg : ⨍ y in U, g y ∂volume - m = ⨍ y in U, (g y - m) ∂volume := by
      rw [setAverage_eq, setAverage_eq, integral_sub hg_int (integrableOn_const hUtop.ne),
        setIntegral_const, smul_eq_mul, smul_sub, smul_eq_mul, smul_eq_mul,
        measureReal_def]
      have hne : (volume U).toReal ≠ 0 := (ENNReal.toReal_pos hU0.ne' hUtop.ne).ne'
      change (volume U).toReal⁻¹ * ∫ x in U, g x ∂volume - m =
        (volume U).toReal⁻¹ * ∫ a in U, g a ∂volume -
          (volume U).toReal⁻¹ * ((volume U).toReal * m)
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    have h_l1 : ‖⨍ y in U, g y ∂volume - m‖ₑ ≤ ⨍⁻ y in U, ‖g y - m‖ₑ ∂volume := by
      rw [h_eq_avg, setAverage_eq, smul_eq_mul, eNorm_mul,
        Real.eNorm_of_nonneg (inv_nonneg.2 measureReal_nonneg), setLAverage_eq,
        ENNReal.div_eq_inv_mul, measureReal_def,
        ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hU0.ne' hUtop.ne),
        ENNReal.ofReal_toReal hUtop.ne]
      exact mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _
    have h_l1_eq : ⨍⁻ y in U, ‖g y - m‖ₑ ∂volume = ∫⁻ y, ‖g y - m‖ₑ ∂μ_U := by
      dsimp [μ_U]; rw [lintegral_smul_measure, setLAverage_eq, ENNReal.div_eq_inv_mul, smul_eq_mul]
    have h_layer_1 : ∫⁻ y, ‖g y - m‖ₑ ∂μ_U =
        ∫⁻ t in Ioi (0 : ℝ), μ_U {y | ENNReal.ofReal t < ‖g y - m‖ₑ} ∂volume := by
      have hp1 := MeasureTheory.eLorentzNorm_rpow_eq_lintegral_meas_lt
        (fun y ↦ g y - m) one_pos one_pos μ_U
      rw [ENNReal.ofReal_one, one_mul, div_one, ENNReal.rpow_one] at hp1
      have hgm_ae : AEStronglyMeasurable (fun y ↦ g y - m) μ_U :=
        (hgm.sub (measurable_const (a := m))).aestronglyMeasurable.smul_measure _
      have hdiag := MeasureTheory.eLorentzNorm_same_eq_eLpNorm hgm_ae 1
      rw [MeasureTheory.eLpNorm_one_eq_lintegral_eNorm hgm_ae] at hdiag
      rw [← hdiag, hp1]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp
    have h_layer_q : normalizedELorentzNorm U (fun x ↦ g x - m) (ENNReal.ofReal q) 1 =
        ENNReal.ofReal q *
          ∫⁻ t in Ioi (0 : ℝ), μ_U {y | ENNReal.ofReal t < ‖g y - m‖ₑ} ^ (1 / q) ∂volume := by
      rw [normalizedELorentzNorm_def]
      have hpq := MeasureTheory.eLorentzNorm_rpow_eq_lintegral_meas_lt
        (fun y ↦ g y - m) hq_pos one_pos μ_U
      rw [ENNReal.ofReal_one, ENNReal.rpow_one] at hpq
      rw [hpq]
      congr 1; refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp [one_div]
    calc ‖⨍ y in U, g y ∂volume - m‖ₑ
        ≤ ∫⁻ y, ‖g y - m‖ₑ ∂μ_U := h_l1.trans_eq h_l1_eq
      _ = ∫⁻ t in Ioi (0 : ℝ), μ_U {y | ENNReal.ofReal t < ‖g y - m‖ₑ} ∂volume := h_layer_1
      _ ≤ 1 * ∫⁻ t in Ioi (0 : ℝ), μ_U {y | ENNReal.ofReal t < ‖g y - m‖ₑ} ^ (1 / q) ∂volume := by
          rw [one_mul]
          refine setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_
          have hle1 : μ_U {y | ENNReal.ofReal t < ‖g y - m‖ₑ} ≤ 1 :=
            (measure_mono (subset_univ _)).trans_eq hμ_univ
          simpa using ENNReal.rpow_le_rpow_of_exponent_ge hle1 (div_le_one hq_pos |>.2 hq_gt1.le)
      _ ≤ ENNReal.ofReal q *
            ∫⁻ t in Ioi (0 : ℝ), μ_U {y | ENNReal.ofReal t < ‖g y - m‖ₑ} ^ (1 / q) ∂volume := by
          gcongr; exact ENNReal.one_le_ofReal.2 hq_gt1.le
      _ = normalizedELorentzNorm U (fun x ↦ g x - m) (ENNReal.ofReal q) 1 := h_layer_q.symm
  have hconst_c :
      normalizedELorentzNorm U (fun _ ↦ m - ⨍ y in U, g y ∂volume) (ENNReal.ofReal q) 1 =
      ENNReal.ofReal q * ‖⨍ y in U, g y ∂volume - m‖ₑ := by
    rw [normalizedELorentzNorm_def]
    have hind : (univ : Set (Euc n)).indicator (fun _ ↦ m - ⨍ y in U, g y ∂volume) =
        fun _ ↦ m - ⨍ y in U, g y ∂volume := by ext; simp
    rw [← hind, MeasureTheory.eLorentzNorm_indicator univ _ hq0 ENNReal.ofReal_ne_top one_ne_zero
      ENNReal.one_ne_top μ_U, hμ_univ, ENNReal.one_rpow, mul_one, inv_one,
      ENNReal.toReal_one, ENNReal.toReal_ofReal hq_pos.le, div_one, ENNReal.rpow_one,
      eNorm_sub_rev]
  have hsplit_avg : (fun x ↦ g x - ⨍ y in U, g y ∂volume) =
      (fun x ↦ g x - m) + (fun _ ↦ m - ⨍ y in U, g y ∂volume) := by
    ext x; dsimp only [Pi.add_apply]; ring
  rw [hsplit_avg, normalizedELorentzNorm_def]
  have htri_avg := MeasureTheory.eLorentzNorm_add_le
    (fun x ↦ g x - m) (fun _ ↦ m - ⨍ y in U, g y ∂volume) hq0 one_ne_zero μ_U
  rw [inv_one, ENNReal.toReal_one, sub_self, max_self, add_zero, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hq_pos.le, ← one_div] at htri_avg
  have h2q_le2 : ENNReal.ofReal (2 ^ (1 / q)) ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal
      ((Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_one hq_pos |>.2 hq_gt1.le)).trans_eq
        (Real.rpow_one 2))
  have hq_le2' : ENNReal.ofReal q ≤ 2 := by
    have hq2 : q ≤ 2 := by dsimp [q]; rw [div_le_iff₀ hna_pos]; nlinarith
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal hq2
  calc MeasureTheory.eLorentzNorm
        ((fun x ↦ g x - m) + (fun _ ↦ m - ⨍ y in U, g y ∂volume)) (ENNReal.ofReal q) 1 μ_U
      ≤ ENNReal.ofReal (2 ^ (1 / q)) *
          (normalizedELorentzNorm U (fun x ↦ g x - m) (ENNReal.ofReal q) 1 +
            normalizedELorentzNorm U (fun _ ↦ m - ⨍ y in U, g y ∂volume) (ENNReal.ofReal q) 1) :=
        htri_avg
    _ ≤ 2 * (normalizedELorentzNorm U (fun x ↦ g x - m) (ENNReal.ofReal q) 1 +
          2 * normalizedELorentzNorm U (fun x ↦ g x - m) (ENNReal.ofReal q) 1) := by
        refine mul_le_mul h2q_le2 (add_le_add le_rfl ?_) zero_le zero_le
        rw [hconst_c]; exact mul_le_mul hq_le2' havg_sub_m zero_le zero_le
    _ = 6 * normalizedELorentzNorm U (fun x ↦ g x - m) (ENNReal.ofReal q) 1 := by ring
    _ ≤ 6 * (ENNReal.ofReal (8 * C_iso * (1 - α)) * (volume U) ^ (α / n) *
          ⨍⁻ x in U, ∫⁻ y in U,
            ENNReal.ofReal (|g x - g y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume) :=
        mul_le_mul_right hnorm_m 6
    _ ≤ ENNReal.ofReal (64 * C_iso * (1 - α)) * (volume U) ^ (α / n) *
          ⨍⁻ x in U, ∫⁻ y in U,
            ENNReal.ofReal (|g x - g y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by
        rw [← mul_assoc, ← mul_assoc, show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]
        have h1a : 0 < 1 - α := by linarith
        refine mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) _
        nlinarith [show (0 : ℝ) ≤ C_iso * (1 - α) by positivity]

end CoareaUpgrade

/-! ### 4. BBM Lorentz and Strong Fractional Poincaré–Sobolev Inequalities on Balls and Cubes -/

section ExportedTheorems
/-- **BBM Lorentz fractional Poincaré–Sobolev inequality on Euclidean balls**
(**`\eqref{PS-BBM-Lorentz}`**). For `2 ≤ n`, there exists a purely dimensional constant `c_n > 0`
such that for all `0 < α < 1`, every Euclidean ball `ball x₀ R` (`0 < R`), and every integrable
function `f` on `ball x₀ R`, the normalized Lorentz `L^{(n/α)', 1}` oscillation norm
(`(n / α)' = n / (n - α)`) is bounded by `c_n * (1 - α) * R ^ α` times the localized BBM
fractional seminorm on `ball x₀ R`. -/
theorem exists_normalizedELorentzNorm_ball_sub_setAverage_le_bbm {n : ℕ} (hn : 2 ≤ n) :
    ∃ c_n : ℝ, 0 < c_n ∧
      ∀ (α : ℝ), 0 < α → α < 1 →
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R →
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ),
        IntegrableOn f (Metric.ball x₀ R) volume →
        normalizedELorentzNorm (Metric.ball x₀ R)
            (fun x ↦ f x - ⨍ y in Metric.ball x₀ R, f y ∂volume)
            (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - α))) 1 ≤
          ENNReal.ofReal (c_n * (1 - α) * R ^ α) *
            ⨍⁻ x in Metric.ball x₀ R, ∫⁻ y in Metric.ball x₀ R,
              ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by
  have hn1 : 1 ≤ n := by omega
  have : Nontrivial (Euc n) := (Module.finrank_pos_iff (R := ℝ) (M := Euc n)).1
    (by rw [finrank_euclideanSpace_fin]; omega)
  let ω_n : ℝ := volume.real (Metric.ball (0 : Euc n) 1)
  have hω_pos : 0 < ω_n := ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne
  let κ : ℝ := (2 : ℝ)⁻¹ ^ n * ω_n
  let C_iso : ℝ := 5 ^ (n + 1) * 2 ^ (n + 3) * (ω_n + 1) * max (κ⁻¹) 1 / κ ^ 2
  let c_n : ℝ := 64 * C_iso * (ω_n + 1)
  refine ⟨c_n, by positivity, fun α hα0 hα1 x₀ R hR f hf ↦ ?_⟩
  obtain ⟨hD, hκ, hU0, hUtop, hdiam, hlb⟩ := ball_geometric_bounds hn1 x₀ hR
  have hdom := normalizedELorentzNorm_sub_setAverage_le_bbm_of_domain hn hα0 hα1 isOpen_ball
    (convex_ball x₀ R) hU0 hUtop hD hκ hdiam hlb hf
  have hvol : volume (Metric.ball x₀ R) ^ (α / n) ≤ ENNReal.ofReal ((ω_n + 1) * R ^ α) := by
    rw [Measure.addHaar_ball volume x₀ hR.le, finrank_euclideanSpace_fin,
      show volume (Metric.ball (0 : Euc n) 1) = ENNReal.ofReal ω_n from
        (ofReal_measureReal measure_ball_lt_top.ne).symm,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.mul_rpow (by positivity) hω_pos.le, ← Real.rpow_natCast R n,
      ← Real.rpow_mul hR.le, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
    have hω_rpow : ω_n ^ (α / n) ≤ ω_n + 1 := by
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hαn : 0 ≤ α / n := by positivity
      have hαn1 : α / n ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < n)).2 (by linarith)
      rcases le_or_gt ω_n 1 with hle | hgt
      · exact (Real.rpow_le_one hω_pos.le hle hαn).trans (by linarith)
      · exact (Real.rpow_le_self_of_one_le hgt.le hαn1).trans (by linarith)
    calc R ^ α * ω_n ^ (α / n) = ω_n ^ (α / n) * R ^ α := mul_comm _ _
      _ ≤ (ω_n + 1) * R ^ α := by gcongr
  refine hdom.trans (mul_le_mul_left ?_ _)
  have h1a : 0 < 1 - α := by linarith
  calc ENNReal.ofReal (64 * C_iso * (1 - α)) * volume (Metric.ball x₀ R) ^ (α / n)
      ≤ ENNReal.ofReal (64 * C_iso * (1 - α)) * ENNReal.ofReal ((ω_n + 1) * R ^ α) := by gcongr
    _ = ENNReal.ofReal (c_n * (1 - α) * R ^ α) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp [c_n]; ring

/-- **BBM Lorentz fractional Poincaré–Sobolev inequality on Euclidean open cubes
(`\eqref{PS-BBM-Lorentz}`).** For `2 ≤ n`, there exists a purely dimensional constant `c_n > 0`
such that for all `0 < α < 1`, every open cube `openCube c R` (`0 < R`, side length `2 * R`), and
every integrable function `f` on `openCube c R`, the normalized Lorentz `L^{(n/α)', 1}` oscillation
norm (`(n / α)' = n / (n - α)`) is bounded by `c_n * (1 - α) * (2 * R) ^ α` times the localized
BBM fractional seminorm on `openCube c R`. -/
theorem exists_normalizedELorentzNorm_openCube_sub_setAverage_le_bbm {n : ℕ} (hn : 2 ≤ n) :
    ∃ c_n : ℝ, 0 < c_n ∧
      ∀ (α : ℝ), 0 < α → α < 1 →
      ∀ (c : Fin n → ℝ) (R : ℝ), 0 < R →
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ),
        IntegrableOn f (MeasureTheory.openCube c R : Set (EuclideanSpace ℝ (Fin n))) volume →
        normalizedELorentzNorm (MeasureTheory.openCube c R : Set (EuclideanSpace ℝ (Fin n)))
            (fun x ↦ f x - ⨍ y in (MeasureTheory.openCube c R : Set _), f y ∂volume)
            (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - α))) 1 ≤
          ENNReal.ofReal (c_n * (1 - α) * (2 * R) ^ α) *
            ⨍⁻ x in (MeasureTheory.openCube c R : Set _),
              ∫⁻ y in (MeasureTheory.openCube c R : Set _),
                ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by
  have hn1 : 1 ≤ n := by omega
  have : Nontrivial (Euc n) := (Module.finrank_pos_iff (R := ℝ) (M := Euc n)).1
    (by rw [finrank_euclideanSpace_fin]; omega)
  let ω_n : ℝ := volume.real (Metric.ball (0 : Euc n) 1)
  have hω_pos : 0 < ω_n := ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne
  let κ : ℝ := (2 * Real.sqrt n)⁻¹ ^ n * ω_n
  let C_iso : ℝ := 5 ^ (n + 1) * 2 ^ (n + 3) * (ω_n + 1) * max (κ⁻¹) 1 / κ ^ 2
  let c_n : ℝ := 64 * C_iso
  refine ⟨c_n, by positivity, fun α hα0 hα1 c R hR f hf ↦ ?_⟩
  obtain ⟨hD, hκ, hU0, hUtop, hdiam, hlb⟩ := openCube_geometric_bounds hn1 c hR
  have hdom := normalizedELorentzNorm_sub_setAverage_le_bbm_of_domain hn hα0 hα1
    (MeasureTheory.openCube c R).isOpen (MeasureTheory.convex_openCube c R)
    hU0 hUtop hD hκ hdiam hlb hf
  have hvol : volume (MeasureTheory.openCube c R : Set (Euc n)) ^ (α / n) =
      ENNReal.ofReal ((2 * R) ^ α) := by
    rw [MeasureTheory.volume_openCube c hR, ENNReal.ofReal_rpow_of_pos (by positivity),
      ← Real.rpow_natCast (2 * R) n, ← Real.rpow_mul (by positivity),
      mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
  refine hdom.trans (mul_le_mul_left (le_of_eq ?_) _)
  have h1a : 0 < 1 - α := by linarith
  rw [hvol, ← ENNReal.ofReal_mul (by positivity)]

private lemma setLAverage_rpow_le_normalizedELorentzNorm {n : ℕ} {U : Set (Euc n)}
    {q : ℝ} (hq1 : 1 ≤ q) {f : Euc n → ℝ} (hf : AEStronglyMeasurable f (volume.restrict U)) :
    (⨍⁻ x in U, ‖f x‖ₑ ^ q ∂volume) ^ (1 / q) ≤
      normalizedELorentzNorm U f (ENNReal.ofReal q) 1 := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  let μ_U : Measure (Euc n) := (volume U)⁻¹ • volume.restrict U
  have hfm : AEStronglyMeasurable f μ_U := hf.smul_measure _
  have h_lavg : (⨍⁻ x in U, ‖f x‖ₑ ^ q ∂volume) ^ (1 / q) =
      MeasureTheory.eLpNorm f (ENNReal.ofReal q) μ_U := by
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
      ENNReal.ofReal_ne_top hfm, ENNReal.toReal_ofReal hq0.le]
    congr 1; dsimp [μ_U]; rw [lintegral_smul_measure, setLAverage_eq, ENNReal.div_eq_inv_mul,
      smul_eq_mul]
  rw [h_lavg, ← MeasureTheory.eLorentzNorm_same_eq_eLpNorm hfm (ENNReal.ofReal q),
    normalizedELorentzNorm_def]
  have hle := MeasureTheory.eLorentzNorm_le_of_exponent_le f (ENNReal.ofReal_pos.2 hq0).ne'
    ENNReal.ofReal_ne_top one_ne_zero (ENNReal.one_le_ofReal.2 hq1) μ_U
  have hcoef : ENNReal.ofReal (((1 : ℝ≥0∞).toReal / (ENNReal.ofReal q).toReal) ^
      (((1 : ℝ≥0∞)⁻¹).toReal - ((ENNReal.ofReal q)⁻¹).toReal)) ≤ 1 := by
    rw [ENNReal.toReal_one, inv_one, ENNReal.toReal_one, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hq0.le, one_div (q : ℝ)]
    refine ENNReal.ofReal_le_one.2 (Real.rpow_le_one (by positivity) ?_ ?_)
    · rw [← one_div]; exact (div_le_one hq0).2 hq1
    · rw [← one_div]; exact sub_nonneg.2 ((div_le_one hq0).2 hq1)
  exact hle.trans (mul_le_of_le_one_left zero_le hcoef)

/-- **BBM strong fractional Poincaré–Sobolev inequality on Euclidean balls (`\eqref{PS-BBM}`).**
For `2 ≤ n`, there exists a purely dimensional constant `c_n > 0` such that for all `0 < α < 1`,
every Euclidean ball `ball x₀ R` (`0 < R`), and every integrable function `f` on `ball x₀ R`, the
normalized `L^{(n/α)'}` oscillation norm (`(n / α)' = n / (n - α)`) is bounded by
`c_n * (1 - α) * R ^ α` times the localized BBM fractional seminorm on `ball x₀ R`. -/
theorem exists_eLpNorm_ball_sub_setAverage_le_bbm {n : ℕ} (hn : 2 ≤ n) :
    ∃ c_n : ℝ, 0 < c_n ∧
      ∀ (α : ℝ), 0 < α → α < 1 →
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R →
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ),
        IntegrableOn f (Metric.ball x₀ R) volume →
        (⨍⁻ x in Metric.ball x₀ R,
            ‖f x - ⨍ y in Metric.ball x₀ R, f y ∂volume‖ₑ ^ ((n : ℝ) / ((n : ℝ) - α)) ∂volume) ^
              (1 / ((n : ℝ) / ((n : ℝ) - α))) ≤
          ENNReal.ofReal (c_n * (1 - α) * R ^ α) *
            ⨍⁻ x in Metric.ball x₀ R, ∫⁻ y in Metric.ball x₀ R,
              ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by
  obtain ⟨c_n, hc_pos, hlor⟩ := exists_normalizedELorentzNorm_ball_sub_setAverage_le_bbm hn
  refine ⟨c_n, hc_pos, fun α hα0 hα1 x₀ R hR f hf ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have : Nontrivial (Euc n) := (Module.finrank_pos_iff (R := ℝ) (M := Euc n)).1
    (by rw [finrank_euclideanSpace_fin]; omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hna_pos : 0 < (n : ℝ) - α := by linarith
  have hq1 : 1 ≤ (n : ℝ) / ((n : ℝ) - α) := (one_le_div hna_pos).2 (by linarith)
  exact (setLAverage_rpow_le_normalizedELorentzNorm hq1
    (hf.1.sub aestronglyMeasurable_const)).trans (hlor α hα0 hα1 x₀ R hR f hf)

/-- **BBM strong fractional Poincaré–Sobolev inequality on Euclidean open cubes**
(**`\eqref{PS-BBM}`**). For `2 ≤ n`, there exists a purely dimensional constant `c_n > 0` such
that for all `0 < α < 1`, every open cube `openCube c R` (`0 < R`, side length `2 * R`), and every
integrable function `f` on `openCube c R`, the normalized `L^{(n/α)'}` oscillation norm
(`(n / α)' = n / (n - α)`) is bounded by `c_n * (1 - α) * (2 * R) ^ α` times the localized BBM
fractional seminorm on `openCube c R`. -/
theorem exists_eLpNorm_openCube_sub_setAverage_le_bbm {n : ℕ} (hn : 2 ≤ n) :
    ∃ c_n : ℝ, 0 < c_n ∧
      ∀ (α : ℝ), 0 < α → α < 1 →
      ∀ (c : Fin n → ℝ) (R : ℝ), 0 < R →
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ),
        IntegrableOn f (MeasureTheory.openCube c R : Set (EuclideanSpace ℝ (Fin n))) volume →
        (⨍⁻ x in (MeasureTheory.openCube c R : Set _),
            ‖f x - ⨍ y in (MeasureTheory.openCube c R : Set _), f y ∂volume‖ₑ ^
              ((n : ℝ) / ((n : ℝ) - α)) ∂volume) ^ (1 / ((n : ℝ) / ((n : ℝ) - α))) ≤
          ENNReal.ofReal (c_n * (1 - α) * (2 * R) ^ α) *
            ⨍⁻ x in (MeasureTheory.openCube c R : Set _),
              ∫⁻ y in (MeasureTheory.openCube c R : Set _),
                ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by
  obtain ⟨c_n, hc_pos, hlor⟩ := exists_normalizedELorentzNorm_openCube_sub_setAverage_le_bbm hn
  refine ⟨c_n, hc_pos, fun α hα0 hα1 c R hR f hf ↦ ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hna_pos : 0 < (n : ℝ) - α := by linarith
  have hq1 : 1 ≤ (n : ℝ) / ((n : ℝ) - α) := (one_le_div hna_pos).2 (by linarith)
  exact (setLAverage_rpow_le_normalizedELorentzNorm hq1
    (hf.1.sub aestronglyMeasurable_const)).trans (hlor α hα0 hα1 c R hR f hf)

end ExportedTheorems

end Papers.arxiv_2406_13772
