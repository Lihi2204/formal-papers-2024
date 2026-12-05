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

public import Papers.arxiv_2411_09430.ClassicalTopologies

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Nakano Sequence Spaces `ℓ_{p_n}` (Example 2.d.6 & Table 2, Row 4)

Formalization of Nakano sequence spaces `NakanoSeqSpace p hp` (`1 ≤ p_n ≤ ∞`) from
`arXiv:2411.09430` (`main.tex` lines 783--795, 2419, 2507--2512): `H(point-wise)` holds iff
`⨆ n, p n < ∞`; `H(weak)` holds iff `⨆ n, p n < ∞` when `∀ n, p n < ∞`; and
`errata_table2_nakano_weak_counterexample` exhibits `p₀ = ∞, p_{n+1} = 1` where `H(weak)` holds
despite `⨆ n, p n = ∞`.
-/

public noncomputable section

namespace Papers.arxiv_2411_09430

open Filter MeasureTheory Metric TopologicalSpace Topology
open Set hiding ext
open scoped ENNReal NNReal

private lemma completeSpace_of_seq {E : Type*} [NormedAddCommGroup E]
    (toSeq : E → ℕ → ℝ) (h_ext : ∀ x y : E, (∀ k, toSeq x k = toSeq y k) → x = y)
    (h_add : ∀ x y k, toSeq (x + y) k = toSeq x k + toSeq y k)
    (h_sub : ∀ x y k, toSeq (x - y) k = toSeq x k - toSeq y k)
    (h_bd : ∀ k, ∃ C : ℝ, 0 < C ∧ ∀ x : E, |toSeq x k| ≤ C * ‖x‖)
    (h_tail : ∀ (u : ℕ → E) (z : ℕ → ℝ), CauchySeq u →
      (∀ k, Tendsto (fun m ↦ toSeq (u m) k) atTop (𝓝 (z k))) → ∀ {ε : ℝ}, 0 < ε →
      ∃ N, ∀ n ≥ N, ∃ y : E, (∀ k, toSeq y k = z k - toSeq (u n) k) ∧ ‖y‖ ≤ ε) :
    CompleteSpace E := Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
  choose z hz using fun k ↦ cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨C, hC, hCk⟩ := h_bd k
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / C) (div_pos hε hC)
    exact ⟨N, fun m hm n hn ↦ by
      rw [Real.dist_eq, ← h_sub (u m) (u n) k]
      exact (hCk _).trans_lt ((lt_div_iff₀' hC).mp (by simpa [dist_eq_norm] using hN m hm n hn))⟩
  obtain ⟨N₁, hN₁⟩ := h_tail u z hu hz one_pos; obtain ⟨y₁, hy₁, _⟩ := hN₁ N₁ le_rfl
  refine ⟨y₁ + u N₁, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := h_tail u z hu hz (half_pos hε)
  refine ⟨N, fun n hn ↦ let ⟨y, hy, hyn⟩ := hN n hn; ?_⟩
  rw [dist_comm, dist_eq_norm, ← h_ext y (y₁ + u N₁ - u n) fun k ↦ by
    rw [hy, h_sub, h_add, hy₁]; ring]
  exact hyn.trans_lt (half_lt_self hε)

private lemma toReal_ge_one {q : ℝ≥0∞} (hq : 1 ≤ q) (h : q ≠ ∞) : 1 ≤ q.toReal := by
  simpa using ENNReal.toReal_mono h hq
private def nakanoTerm (q : ℝ≥0∞) (t : ℝ≥0) : ℝ≥0∞ :=
  if q = ∞ then barrierYoung t else powerYoung q.toReal t
private lemma isYoungFunction_nakanoTerm {q : ℝ≥0∞} (hq : 1 ≤ q) :
    IsYoungFunction (nakanoTerm q) := by
  by_cases h : q = ∞
  · exact (funext fun _ ↦ ite_eq_left h : nakanoTerm q = _) ▸ isYoungFunction_barrierYoung
  · exact (funext fun _ ↦ ite_eq_right h : nakanoTerm q = _) ▸
      isYoungFunction_powerYoung (toReal_ge_one hq h)
private lemma nakanoTerm_le_one_iff {q : ℝ≥0∞} (hq : 1 ≤ q) {t : ℝ≥0} :
    nakanoTerm q t ≤ 1 ↔ t ≤ 1 := by
  by_cases h : q = ∞
  · by_cases ht : t ≤ 1 <;> simp [nakanoTerm, h, barrierYoung_apply, ht]
  · simp only [nakanoTerm, ite_eq_right h, powerYoung_apply]
    rw [← ENNReal.one_rpow q.toReal, ENNReal.rpow_le_rpow_iff
      (zero_lt_one.trans_le (toReal_ge_one hq h)), ENNReal.coe_le_one_iff]
private lemma nakanoTerm_le_self_of_le_one {q : ℝ≥0∞} (hq : 1 ≤ q) {t : ℝ≥0} (ht : t ≤ 1) :
    nakanoTerm q t ≤ t := by
  by_cases h : q = ∞; · simp [nakanoTerm, h, barrierYoung_apply, ht]
  · simpa [nakanoTerm, ite_eq_right h, powerYoung_apply] using
      ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.coe_le_one_iff.mpr ht) (toReal_ge_one hq h)
private lemma nakanoTerm_eq_ofReal {q : ℝ≥0∞} (hq : q ≠ ∞) (hq1 : 1 ≤ q) (a : ℝ) {c : ℝ≥0}
    (_ : 0 < c) : nakanoTerm q (‖a‖₊ / c) = ENNReal.ofReal ((|a| / c) ^ q.toReal) := by
  rw [nakanoTerm, ite_eq_right hq, powerYoung_apply,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (zero_le_one.trans (toReal_ge_one hq1 hq)),
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs]

/-- Extended Luxemburg--Nakano norm for variable exponents `p : ℕ → ℝ≥0∞`. -/
def eNakanoNorm (p : ℕ → ℝ≥0∞) (f : ℕ → ℝ) : ℝ≥0∞ :=
  ⨅ (c : ℝ≥0) (_ : 0 < c) (_ : ∑' n : ℕ, nakanoTerm (p n) (‖f n‖₊ / c) ≤ 1), (c : ℝ≥0∞)

/-- Membership predicate for the Nakano sequence space `ℓ_{p_n}` (`main.tex` lines 783--795). -/
def MemNakano (p : ℕ → ℝ≥0∞) (f : ℕ → ℝ) : Prop := eNakanoNorm p f < ∞

@[simp] theorem memNakano_iff {p : ℕ → ℝ≥0∞} {f : ℕ → ℝ} :
    MemNakano p f ↔ eNakanoNorm p f < ∞ := Iff.rfl

private lemma enorm_apply_le_eNakanoNorm {p : ℕ → ℝ≥0∞} (hp : ∀ n, 1 ≤ p n) (f : ℕ → ℝ) (n : ℕ) :
    ‖f n‖ₑ ≤ eNakanoNorm p f := le_iInf₂ fun c hc0 ↦ le_iInf fun hc ↦ by
  have hn := (le_tsum (fun k ↦ nakanoTerm (p k) (‖f k‖₊ / c)) n).trans hc
  rw [nakanoTerm_le_one_iff (hp n), div_le_one₀ hc0] at hn
  exact eNorm_eq_nnNorm (f n) ▸ ENNReal.coe_le_coe.mpr hn

theorem eNakanoNorm_mono {p : ℕ → ℝ≥0∞} (hp : ∀ n, 1 ≤ p n) {f g : ℕ → ℝ}
    (h : ∀ n, |f n| ≤ |g n|) : eNakanoNorm p f ≤ eNakanoNorm p g :=
  le_iInf₂ fun c hc ↦ le_iInf fun hg ↦ iInf₂_le_of_le c hc <| iInf_le _ <| (tsum_le_tsum fun n ↦
    (isYoungFunction_nakanoTerm (hp n)).monotone (div_le_div_of_nonneg_right
      (by simpa [← NNReal.coe_le_coe, Real.norm_eq_abs] using h n) zero_le)).trans hg

private lemma eNakanoNorm_le_coe_iff {p : ℕ → ℝ≥0∞} (hp : ∀ n, 1 ≤ p n) (f : ℕ → ℝ)
    {c : ℝ≥0} (hc : 0 < c) :
    eNakanoNorm p f ≤ (c : ℝ≥0∞) ↔ ∑' n : ℕ, nakanoTerm (p n) (‖f n‖₊ / c) ≤ 1 := by
  refine ⟨fun hle ↦ ?_, fun h ↦ iInf₂_le_of_le c hc (iInf_le _ h)⟩
  let cS (k : ℕ) : ℝ≥0 := c * (1 + 1 / ((k : ℝ≥0) + 1))
  have hc_lt (k) : c < cS k := lt_mul_of_one_lt_right hc (lt_add_of_pos_right 1 (by positivity))
  have hc_lim : Tendsto cS atTop (𝓝 c) := NNReal.tendsto_coe.mp <| by
    simpa [cS] using (tendsto_const_nhds (x := (c : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat)
  rw [tsum_eq_iSup_sum]; refine iSup_le fun K ↦ le_of_tendsto (f := fun k ↦
    ∑ n ∈ K, nakanoTerm (p n) (‖f n‖₊ / cS k)) (tendsto_sum_finset K fun n _ ↦
      ((isYoungFunction_nakanoTerm (hp n)).continuousWithinAt_Iic _).tendsto.comp <|
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun k ↦ ‖f n‖₊ / cS k)
          (tendsto_const_nhds.div hc_lim hc.ne') (Eventually.of_forall fun k ↦
            div_le_div_of_nonneg_left (by positivity : (0 : ℝ≥0) ≤ ‖f n‖₊) hc (hc_lt k).le))
    (Eventually.of_forall fun k ↦ (CompleteLattice.summable.sum_le_tsum K fun _ _ ↦ zero_le).trans
      <| by
        have hlt := hle.trans_lt (ENNReal.coe_lt_coe.2 (hc_lt k))
        rw [eNakanoNorm] at hlt; simp_rw [iInf_lt_iff] at hlt
        obtain ⟨d, hd0, hdc, hdt⟩ := hlt
        exact (tsum_le_tsum fun n ↦ (isYoungFunction_nakanoTerm (hp n)).monotone
          (div_le_div_of_nonneg_left (by positivity : (0 : ℝ≥0) ≤ ‖f n‖₊) hd0
            (ENNReal.coe_le_coe.1 hdt.le))).trans hdc)

theorem eNakanoNorm_zero {p : ℕ → ℝ≥0∞} (hp : ∀ n, 1 ≤ p n) : eNakanoNorm p 0 = 0 :=
  nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun _ hc _ ↦ by
    simpa only [zero_add] using
      (eNakanoNorm_le_coe_iff hp 0 hc).2 (by simp [(isYoungFunction_nakanoTerm (hp _)).map_zero])

theorem eNakanoNorm_smul {p : ℕ → ℝ≥0∞} (hp : ∀ n, 1 ≤ p n) (k : ℝ) (f : ℕ → ℝ) :
    eNakanoNorm p (k • f) = ‖k‖ₑ * eNakanoNorm p f := by
  rcases eq_or_ne k 0 with rfl | hk; · simp [eNakanoNorm_zero hp]
  have hs (c : ℝ) (hc : c ≠ 0) (g : ℕ → ℝ) : eNakanoNorm p (c • g) ≤ ‖c‖ₑ * eNakanoNorm p g := by
    have hc0 := nnNorm_pos.2 hc; have hce := eNorm_ne_zero.2 hc
    rw [← ENNReal.inv_mul_le_iff hce eNorm_ne_top]
    refine le_iInf₂ fun d hd ↦ le_iInf fun hdg ↦ (mul_le_mul_of_nonneg_left
      ((eNakanoNorm_le_coe_iff hp _ (mul_pos hc0 hd)).2 <| by
        convert hdg using 3 with n; rw [Pi.smul_apply, nnNorm_smul, mul_div_mul_left _ _ hc0.ne'])
      zero_le).trans_eq (by rw [ENNReal.coe_mul, ← eNorm_eq_nnNorm, ← mul_assoc,
        ENNReal.inv_mul_cancel hce eNorm_ne_top, one_mul])
  exact le_antisymm (hs k hk f) <| (inv_smul_smul₀ hk f ▸ mul_le_mul_of_nonneg_left
    (hs k⁻¹ (inv_ne_zero hk) (k • f)) zero_le).trans_eq
    (by rw [← mul_assoc, ← eNorm_mul, mul_inv_cancel₀ hk, eNorm_one, one_mul])

theorem eNakanoNorm_add_le {p : ℕ → ℝ≥0∞} (hp : ∀ n, 1 ≤ p n) (f g : ℕ → ℝ) :
    eNakanoNorm p (f + g) ≤ eNakanoNorm p f + eNakanoNorm p g := by
  have hz {h : ℕ → ℝ} (h0 : eNakanoNorm p h = 0) : h = 0 := funext fun n ↦
    eNorm_eq_zero.1 (nonpos_iff_eq_zero.1 ((enorm_apply_le_eNakanoNorm hp h n).trans_eq h0))
  rcases eq_or_ne (eNakanoNorm p f) ∞ with hf | hf; · simp [hf]
  rcases eq_or_ne (eNakanoNorm p g) ∞ with hg | hg; · simp [hg]
  rcases eq_or_ne (eNakanoNorm p f) 0 with hf0 | hf0; · simp [hz hf0]
  rcases eq_or_ne (eNakanoNorm p g) 0 with hg0 | hg0; · simp [hz hg0]
  lift eNakanoNorm p f to ℝ≥0 using hf with a ha; lift eNakanoNorm p g to ℝ≥0 using hg with b hb
  have ha0 := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hf0)
  have hb0 := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hg0); have hab0 := add_pos ha0 hb0
  have ht : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab0.ne']
  rw [← ENNReal.coe_add, eNakanoNorm_le_coe_iff hp (f + g) hab0]
  refine ((tsum_le_tsum fun n ↦ ((isYoungFunction_nakanoTerm (hp n)).monotone <| by
    rw [div_mul_div_comm, mul_comm a, mul_div_mul_right _ _ ha0.ne', div_mul_div_comm, mul_comm b,
      mul_div_mul_right _ _ hb0.ne', ← add_div]
    exact div_le_div_of_nonneg_right (nnNorm_add_le (f n) (g n)) zero_le).trans
      ((isYoungFunction_nakanoTerm (hp n)).convex_le ht)).trans_eq
    (by rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left])).trans <| (add_le_add
    (mul_le_mul_of_nonneg_left ((eNakanoNorm_le_coe_iff hp f ha0).1 ha.symm.le) zero_le)
    (mul_le_mul_of_nonneg_left ((eNakanoNorm_le_coe_iff hp g hb0).1 hb.symm.le) zero_le)).trans_eq
      (by rw [mul_one, mul_one, ← ENNReal.coe_add, ht, ENNReal.coe_one])

/-- Nakano sequence space `ℓ_{p_n}` (`main.tex` lines 783--795) for `1 ≤ p_n ≤ ∞`. -/
@[ext] structure NakanoSeqSpace (p : ℕ → ℝ≥0∞) (hp : ∀ n, 1 ≤ p n) where
  /-- Underlying scalar sequence. -/
  toFun : ℕ → ℝ
  /-- Membership condition `MemNakano p toFun`. -/
  mem' : MemNakano p toFun

section NakanoCore
open NakanoSeqSpace (ext)
variable {p : ℕ → ℝ≥0∞} {hp : ∀ n, 1 ≤ p n}

theorem memNakano_zero (hp : ∀ n, 1 ≤ p n) : MemNakano p 0 := by
  rw [MemNakano, eNakanoNorm_zero hp]; exact ENNReal.zero_lt_top
theorem memNakano_mono (hp : ∀ n, 1 ≤ p n) {f g : ℕ → ℝ} (hf : MemNakano p f)
    (h : ∀ n, |g n| ≤ |f n|) : MemNakano p g := (eNakanoNorm_mono hp h).trans_lt hf
theorem memNakano_add (hp : ∀ n, 1 ≤ p n) {f g : ℕ → ℝ} (hf : MemNakano p f)
    (hg : MemNakano p g) : MemNakano p (f + g) :=
  (eNakanoNorm_add_le hp f g).trans_lt (ENNReal.add_lt_top.2 ⟨hf, hg⟩)
theorem memNakano_smul (hp : ∀ n, 1 ≤ p n) (c : ℝ) {f : ℕ → ℝ} (hf : MemNakano p f) :
    MemNakano p (c • f) := (eNakanoNorm_smul hp c f).trans_lt (ENNReal.mul_lt_top eNorm_lt_top hf)

instance NakanoSeqSpace.instCoeFun : CoeFun (NakanoSeqSpace p hp) (fun _ ↦ ℕ → ℝ) := ⟨(·.toFun)⟩
@[simp] theorem NakanoSeqSpace.mk_apply (f : ℕ → ℝ) (hf : MemNakano p f) (n : ℕ) :
    (⟨f, hf⟩ : NakanoSeqSpace p hp) n = f n := rfl

instance NakanoSeqSpace.instAddCommGroup : AddCommGroup (NakanoSeqSpace p hp) :=
  @Function.Injective.addCommGroup _ (ℕ → ℝ) ⟨fun x y ↦ ⟨x.1 + y.1, memNakano_add hp x.2 y.2⟩⟩
    ⟨⟨0, memNakano_zero hp⟩⟩
    ⟨fun n x ↦ ⟨n • x.1, Nat.cast_smul_eq_nsmul ℝ n x.1 ▸ memNakano_smul hp (n : ℝ) x.2⟩⟩
    ⟨fun x ↦ ⟨-x.1, memNakano_mono hp x.2 fun _ ↦ by simp⟩⟩ ⟨fun x y ↦ ⟨x.1 - y.1,
      sub_eq_add_neg x.1 y.1 ▸ memNakano_add hp x.2 (memNakano_mono hp y.2 fun _ ↦ by simp)⟩⟩
    ⟨fun n x ↦ ⟨n • x.1, Int.cast_smul_eq_zsmul ℝ n x.1 ▸ memNakano_smul hp (n : ℝ) x.2⟩⟩
    _ (·.toFun) (fun _ _ h ↦ ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance NakanoSeqSpace.instModule : Module ℝ (NakanoSeqSpace p hp) :=
  @Function.Injective.module ℝ (ℕ → ℝ) _ _ _ _ _ ⟨fun c x ↦ ⟨c • x.1, memNakano_smul hp c x.2⟩⟩
    { toFun := (·.toFun), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ ext h) (fun _ _ ↦ rfl)
instance NakanoSeqSpace.instNorm : Norm (NakanoSeqSpace p hp) := ⟨fun x ↦ (eNakanoNorm p x).toReal⟩

theorem NakanoSeqSpace.normedSpaceCore : NormedSpace.Core ℝ (NakanoSeqSpace p hp) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_smul c x := by
    change (eNakanoNorm p (c • x.1)).toReal = ‖c‖ * (eNakanoNorm p x.1).toReal
    rw [eNakanoNorm_smul hp c x.1, ENNReal.toReal_mul, toReal_eNorm]
  norm_triangle x y := (ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨x.2, y.2⟩).ne
    (eNakanoNorm_add_le hp x.1 y.1)).trans_eq (ENNReal.toReal_add x.2.ne y.2.ne)
  norm_eq_zero_iff x := ⟨fun h ↦ ext (funext fun n ↦ eNorm_eq_zero.mp (nonpos_iff_eq_zero.mp
    ((enorm_apply_le_eNakanoNorm hp x n).trans_eq
      ((ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right x.2.ne)))), fun h ↦ by
    subst h; change (eNakanoNorm p (0 : NakanoSeqSpace p hp).1).toReal = 0
    rw [show (0 : NakanoSeqSpace p hp).1 = 0 from rfl, eNakanoNorm_zero hp, ENNReal.toReal_zero]⟩

instance NakanoSeqSpace.instNormedAddCommGroup : NormedAddCommGroup (NakanoSeqSpace p hp) :=
  .ofCore NakanoSeqSpace.normedSpaceCore
instance NakanoSeqSpace.instNormedSpace : NormedSpace ℝ (NakanoSeqSpace p hp) :=
  .ofCore NakanoSeqSpace.normedSpaceCore

private lemma nakano_norm_le_iff {c : ℝ≥0} (hc : 0 < c) (x : NakanoSeqSpace p hp) :
    ‖x‖ ≤ c ↔ ∑' n : ℕ, nakanoTerm (p n) (‖x n‖₊ / c) ≤ 1 := by
  rw [← ENNReal.ofReal_le_ofReal_iff c.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    show ENNReal.ofReal ‖x‖ = eNakanoNorm p x from ENNReal.ofReal_toReal x.2.ne,
    eNakanoNorm_le_coe_iff hp x hc]
private lemma nakano_abs_le_norm (x : NakanoSeqSpace p hp) (n : ℕ) : |x n| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs, ← ENNReal.ofReal_le_ofReal_iff (norm_nonneg x),
    show ENNReal.ofReal ‖x‖ = eNakanoNorm p x from ENNReal.ofReal_toReal x.2.ne, ofReal_norm]
  exact enorm_apply_le_eNakanoNorm hp x n

instance NakanoSeqSpace.instCompleteSpace : CompleteSpace (NakanoSeqSpace p hp) :=
  completeSpace_of_seq (·.toFun) (fun _ _ h ↦ ext (funext h)) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun k ↦ ⟨1, one_pos, fun x ↦ (nakano_abs_le_norm x k).trans_eq
      (one_mul _).symm⟩) fun u z hu hz {ε} hε ↦ by
    let c : ℝ≥0 := ⟨ε, hε.le⟩; have hc : 0 < c := NNReal.coe_pos.mpr hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε; refine ⟨N, fun n hn ↦ ?_⟩
    have hmn {m} (hm : N ≤ m) : ‖u m - u n‖ ≤ c := (dist_eq_norm (u m) (u n) ▸ hN m hm n hn).le
    have hts : ∑' k, nakanoTerm (p k) (‖z k - (u n).1 k‖₊ / c) ≤ 1 := by
      rw [tsum_eq_iSup_sum]; refine iSup_le fun K ↦ ?_; let K₁ := K.filter fun k ↦ p k ≠ ∞
      rw [show ∑ k ∈ K, nakanoTerm (p k) (‖z k - (u n).1 k‖₊ / c) =
          ∑ k ∈ K₁, nakanoTerm (p k) (‖z k - (u n).1 k‖₊ / c) from
        (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hk₁ ↦ by
          have hpk : p k = ∞ := by_contra fun hne ↦ hk₁ (Finset.mem_filter.mpr ⟨hk, hne⟩)
          have hlim : |z k - (u n).1 k| ≤ c := le_of_tendsto ((hz k).sub_const _).abs
            (eventually_atTop.mpr ⟨N, fun m hm ↦ (nakano_abs_le_norm (u m - u n) k).trans (hmn hm)⟩)
          have hd : ‖z k - (u n).1 k‖₊ / c ≤ 1 := by
            rwa [div_le_one₀ hc, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
          simp [nakanoTerm, hpk, barrierYoung_apply, hd]).symm]
      refine le_of_tendsto (f := fun m ↦ ∑ k ∈ K₁,
        nakanoTerm (p k) (‖(u m).1 k - (u n).1 k‖₊ / c)) (tendsto_sum_finset K₁ fun k hk ↦
          let hpk := (Finset.mem_filter.mp hk).2
          by simp_rw [nakanoTerm_eq_ofReal hpk (hp k) _ hc]; exact
            (ENNReal.continuous_ofReal.tendsto _).comp ((((hz k).sub_const _).abs.div_const
              (c : ℝ)).rpow_const (.inr (zero_le_one.trans (toReal_ge_one (hp k) hpk)))))
        (eventually_atTop.mpr ⟨N, fun m hm ↦ (CompleteLattice.summable.sum_le_tsum K₁
          fun _ _ ↦ zero_le).trans ((nakano_norm_le_iff hc (u m - u n)).1 (hmn hm))⟩)
    exact ⟨⟨z - (u n).1, ((eNakanoNorm_le_coe_iff hp _ hc).2 hts).trans_lt ENNReal.coe_lt_top⟩,
      fun _ ↦ rfl, (nakano_norm_le_iff hc _).2 hts⟩

instance NakanoSeqSpace.instIsBanachSequenceSpace :
    IsBanachSequenceSpace ℕ (NakanoSeqSpace p hp) where
  ext _ _ h := ext (funext h); coe_add _ _ _ := rfl; coe_smul c x n := smul_eq_mul c (x.1 n)
  mem_finsetIndicator S := by
    classical let c : ℝ≥0 := (S.card : ℝ≥0) + 1; have hc : 0 < c := by positivity
    refine ⟨⟨(S : Set ℕ).indicator 1, ((eNakanoNorm_le_coe_iff hp _ hc).2 ?_).trans_lt
      ENNReal.coe_lt_top⟩, fun _ ↦ rfl⟩
    rw [tsum_eq_sum (s := S) fun n hn ↦ by
      simp [Set.indicator_of_notMem (Finset.mem_coe.not.mpr hn), zero_div,
        (isYoungFunction_nakanoTerm (hp n)).map_zero]]
    refine (Finset.sum_le_sum (g := fun _ ↦ (((1 : ℝ≥0) / c : ℝ≥0) : ℝ≥0∞)) fun n hn ↦ by
      rw [show ‖(S : Set ℕ).indicator (1 : ℕ → ℝ) n‖₊ = 1 by simp [Finset.mem_coe.mpr hn]]
      exact nakanoTerm_le_self_of_le_one (hp n)
        (div_le_one_of_le₀ (le_add_of_nonneg_left zero_le) zero_le)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.coe_natCast, ← ENNReal.coe_mul,
      ENNReal.coe_le_one_iff, mul_one_div]
    exact div_le_one_of_le₀ (le_add_of_nonneg_right zero_le) zero_le
  solid x y hy := ⟨⟨y, memNakano_mono hp x.2 hy⟩, fun _ ↦ rfl,
    ENNReal.toReal_mono x.2.ne (eNakanoNorm_mono hp hy)⟩

private lemma norm_seqSingle_nakano (k : ℕ) : ‖seqSingle ℕ (NakanoSeqSpace p hp) k‖ = 1 := by
  classical have hseq (m : ℕ) : (seqSingle ℕ (NakanoSeqSpace p hp) k).1 m =
    if m = k then 1 else 0 := seqSingle_apply (Γ := ℕ) (E := NakanoSeqSpace p hp) k m
  refine le_antisymm ((nakano_norm_le_iff one_pos _).2 <| by
    rw [tsum_eq_single k fun n hn ↦ by
      simp [hseq n, hn, (isYoungFunction_nakanoTerm (hp n)).map_zero]]
    simpa [hseq k] using (nakanoTerm_le_one_iff (hp k)).2 le_rfl) ?_
  simpa [hseq k] using nakano_abs_le_norm (seqSingle ℕ (NakanoSeqSpace p hp) k) k

end NakanoCore

section NakanoKadecKlee
variable {p : ℕ → ℝ≥0∞} {hp : ∀ n, 1 ≤ p n}

private lemma nakano_norm_le_of_tsum_le (hp_top : (⨆ n, p n) < ∞) {y : NakanoSeqSpace p hp}
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hs : Summable fun n ↦ |y n| ^ (p n).toReal)
    (hle : ∑' n, |y n| ^ (p n).toReal ≤ ε ^ (⨆ n, p n).toReal) : ‖y‖ ≤ ε := by
  let P := (⨆ n, p n).toReal; have hc : (0 : ℝ≥0) < ⟨ε, hε0.le⟩ := NNReal.coe_pos.mpr hε0
  refine (nakano_norm_le_iff hc y).2 <| (tsum_le_tsum (g := fun n ↦
    ENNReal.ofReal ((ε ^ P)⁻¹ * |y n| ^ (p n).toReal)) fun n ↦ ?_).trans ?_
  · rw [nakanoTerm_eq_ofReal ((le_iSup p n).trans_lt hp_top).ne (hp n) (y n) hc]
    refine ENNReal.ofReal_le_ofReal ?_
    change (|y n| / ε) ^ (p n).toReal ≤ (ε ^ P)⁻¹ * |y n| ^ (p n).toReal
    rw [div_eq_mul_inv, Real.mul_rpow (abs_nonneg _) (inv_nonneg.2 hε0.le), mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.inv_rpow hε0.le P ▸ Real.rpow_le_rpow_of_exponent_le
      ((one_le_inv₀ hε0).2 hε1) (ENNReal.toReal_mono hp_top.ne (le_iSup p n))) (by positivity)
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hs.mul_left _), tsum_mul_left,
      ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one]
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq
      (inv_mul_cancel₀ (Real.rpow_pos_of_pos hε0 P).ne')

private lemma nakano_tsum_eq_one_of_norm_eq_one (hp_top : (⨆ n, p n) < ∞)
    {y : NakanoSeqSpace p hp} (hy : ‖y‖ = 1) :
    Summable (fun n ↦ |y n| ^ (p n).toReal) ∧ ∑' n, |y n| ^ (p n).toReal = 1 := by
  have hts : ∑' n, ENNReal.ofReal (|y n| ^ (p n).toReal) ≤ 1 := (tsum_congr fun n ↦ by
    simpa using nakanoTerm_eq_ofReal ((le_iSup p n).trans_lt hp_top).ne (hp n) (y n)
      one_pos).symm.trans_le ((nakano_norm_le_iff one_pos y).1 hy.le)
  obtain ⟨hs, hle⟩ := summable_tsum_of_bdd (fun n ↦ Real.rpow_nonneg (abs_nonneg _) _) fun N ↦ by
    rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, ENNReal.ofReal_one,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _]
    exact (CompleteLattice.summable.sum_le_tsum (Finset.range N) fun _ _ ↦ zero_le).trans hts
  refine ⟨hs, le_antisymm hle ?_⟩; by_contra! hlt; set S := ∑' n, |y n| ^ (p n).toReal
  have hS0 : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  rcases eq_or_lt_of_le hS0 with h0 | hSpos
  · have hy0 : y = 0 := NakanoSeqSpace.ext (funext fun n ↦ abs_eq_zero.mp <|
      (Real.rpow_eq_zero (abs_nonneg _) (zero_lt_one.trans_le (toReal_ge_one (hp n)
        ((le_iSup p n).trans_lt hp_top).ne)).ne').mp <|
      le_antisymm ((hs.le_tsum n fun _ _ ↦ by positivity).trans_eq h0.symm) (by positivity))
    rw [hy0, norm_zero] at hy; exact zero_ne_one hy
  · let P := (⨆ n, p n).toReal; have hP1 := toReal_ge_one ((hp 0).trans (le_iSup p 0)) hp_top.ne
    have hε1 : S ^ (1 / P) < 1 := Real.rpow_lt_one hS0 hlt (one_div_pos.mpr (by linarith))
    linarith [nakano_norm_le_of_tsum_le hp_top (Real.rpow_pos_of_pos hSpos _) hε1.le hs
      (by dsimp [P]; rw [one_div, Real.rpow_inv_rpow hS0 (by linarith)])]

private lemma not_hasAbstractKadecKlee_pointwise_nakano_of_eq_top {n₀ : ℕ} (hn₀ : p n₀ = ∞) :
    ¬ HasAbstractKadecKlee (NakanoSeqSpace p hp) (pointwiseTop ℕ (NakanoSeqSpace p hp)) := by
  classical intro hKK; let E := NakanoSeqSpace p hp; let e := seqSingle ℕ E
  let x : E := e n₀; let u (m : ℕ) : E := x + (1 / 2 : ℝ) • e (n₀ + m + 1)
  have hu_at (m k : ℕ) :
      u m k = (if k = n₀ then 1 else 0) + (1 / 2 : ℝ) * (if k = n₀ + m + 1 then 1 else 0) := by
    change CoeFun.coe (e n₀ + (1 / 2 : ℝ) • e (n₀ + m + 1)) k = _
    rw [coe_add, coe_smul, seqSingle_apply, seqSingle_apply]
  have hu1 (m : ℕ) : ‖u m‖ = 1 := le_antisymm ((nakano_norm_le_iff one_pos _).2 <| by
    have hne : n₀ ≠ n₀ + m + 1 := by omega
    rw [tsum_eq_sum (s := ({n₀, n₀ + m + 1} : Finset ℕ)) fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [show u m k = 0 from by simp [hu_at, hk.1, hk.2],
          (isYoungFunction_nakanoTerm (hp k)).map_zero], Finset.sum_pair hne]
    have h0 : ‖u m n₀‖₊ = 1 := by ext; simp [hu_at, hne]
    have h1 : ‖u m (n₀ + m + 1)‖₊ = (1 / 2 : ℝ≥0) := by ext; simp [hu_at, hne.symm]
    simpa [nakanoTerm, hn₀, h0, h1, barrierYoung_apply, ENNReal.coe_div] using
      (nakanoTerm_le_self_of_le_one (hp (n₀ + m + 1)) (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)).trans
        (by norm_num))
    (by simpa [hu_at, show n₀ ≠ n₀ + m + 1 by omega] using nakano_abs_le_norm (u m) n₀)
  have hpt : Tendsto u atTop (@nhds _ (pointwiseTop ℕ E) x) := tendsto_pointwiseTop_iff.mpr fun k ↦
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k, fun m hm ↦ by
      simp [u, x, e, seqSingle_apply_ne (by omega : k ≠ n₀ + m + 1)]⟩)
  let _ : TopologicalSpace E := UniformSpace.toTopologicalSpace
  exact (by norm_num : (1 / 2 : ℝ) ≠ 0) (tendsto_const_nhds_iff.mp <|
    (tendsto_iff_norm_sub_tendsto_zero.mp (hasAbstractKadecKlee_iff.mp hKK hu1
      (norm_seqSingle_nakano n₀) hpt)).congr fun m ↦ by
    change ‖u m - x‖ = 1 / 2; dsimp [u, x, e, E]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num), norm_seqSingle_nakano,
      mul_one])

private lemma not_isSeqOrderContinuous_nakano_of_iSup_eq_top (hp_fin : ∀ n, p n < ∞)
    (hp_top : ⨆ n, p n = ∞) : ¬ IsSeqOrderContinuous ℕ (NakanoSeqSpace p hp) := by
  classical
  have hex (m M : ℕ) : ∃ n, M ≤ n ∧ (m : ℝ) + 1 ≤ (p n).toReal := by
    by_contra! hlt; exact hp_top.not_lt ((iSup_le fun n ↦ by
      by_cases hn : n < M
      · exact (Finset.le_sup (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
      · exact (ENNReal.ofReal_toReal (hp_fin n).ne).symm.trans_le
          ((ENNReal.ofReal_le_ofReal (hlt n (not_lt.mp hn)).le).trans (le_max_left _ _))).trans_lt
      (max_lt ENNReal.ofReal_lt_top ((Finset.sup_lt_iff bot_lt_top).mpr fun k _ ↦ hp_fin k)))
  choose step hstep_ge hstep_p using hex
  let φ : ℕ → ℕ := Nat.rec (step 0 0) fun k n ↦ step (k + 1) (n + 1)
  have hφ_strict : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hstep_ge (k + 1) (φ k + 1))
  have hφ_p : ∀ k : ℕ, (k : ℝ) + 1 ≤ (p (φ k)).toReal
    | 0 => hstep_p 0 0 | k + 1 => hstep_p (k + 1) (φ k + 1)
  let x_seq : ℕ → ℝ := (Set.range φ).indicator 1
  have hx_mem : MemNakano p x_seq := ((eNakanoNorm_le_coe_iff hp x_seq two_pos).2 <| by
    rw [← hφ_strict.injective.tsum_eq (f := fun n ↦ nakanoTerm (p n) (‖x_seq n‖₊ / 2))
      fun n hn ↦ by
        simp only [Function.mem_support, ne_eq] at hn; by_contra hnr
        exact hn (by simp [x_seq, Set.indicator_of_notMem hnr,
          (isYoungFunction_nakanoTerm (hp n)).map_zero])]
    refine (tsum_le_tsum (g := fun k : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (k + 1)) fun k ↦ ?_).trans_eq ?_
    · dsimp only; rw [show ‖x_seq (φ k)‖₊ = 1 by simp [x_seq], nakanoTerm,
        ite_eq_right (hp_fin (φ k)).ne, powerYoung_apply, ENNReal.coe_div two_ne_zero,
        ENNReal.coe_one, ENNReal.coe_ofNat, ← ENNReal.rpow_natCast]
      exact ENNReal.rpow_le_rpow_of_exponent_ge (by norm_num) (by exact_mod_cast hφ_p k)
    · have h2 : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
        rw [← ENNReal.coe_ofNat, ← ENNReal.coe_inv two_ne_zero, ← ENNReal.coe_one,
          ← ENNReal.coe_sub]; norm_num
      simp_rw [pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric (r := (1 / 2 : ℝ≥0∞)),
        show (1 / 2 : ℝ≥0∞) = 2⁻¹ from one_div 2, h2, inv_inv]
      exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top).trans_lt ENNReal.coe_lt_top
  exact not_isSeqOrderContinuous_of_subseq ⟨x_seq, hx_mem⟩ hφ_strict.injective one_pos
    (fun k ↦ by change 1 ≤ |((Set.range φ).indicator (1 : ℕ → ℝ)) (φ k)|; simp)
    fun k ↦ norm_seqSingle_nakano (φ k)

/-- **Table 2, Row 4 (`H(point-wise)` for `ℓ_{p_n}`)** (`main.tex` lines 2419, 2507--2512):
`NakanoSeqSpace p hp` has `H(point-wise)` iff `⨆ n, p n < ∞`. -/
theorem hasAbstractKadecKlee_pointwiseTop_nakano_iff {p : ℕ → ℝ≥0∞} {hp : ∀ n, 1 ≤ p n} :
    HasAbstractKadecKlee (NakanoSeqSpace p hp) (pointwiseTop ℕ (NakanoSeqSpace p hp)) ↔
      (⨆ n, p n) < ∞ := by
  refine ⟨fun hKK ↦ ?_, fun hp_top ↦ hasAbstractKadecKlee_iff.mpr fun u x hu hx hpt ↦ ?_⟩
  · by_contra! htop; have htop' : ⨆ n, p n = ∞ := top_le_iff.mp htop
    by_cases hp_fin : ∀ n, p n < ∞
    · exact not_hasAbstractKadecKlee_pointwise_of_not_oc
        (not_isSeqOrderContinuous_nakano_of_iSup_eq_top hp_fin htop') hKK
    · push Not at hp_fin; obtain ⟨n₀, hn₀⟩ := hp_fin
      exact not_hasAbstractKadecKlee_pointwise_nakano_of_eq_top (top_le_iff.mp hn₀) hKK
  · let _ : TopologicalSpace (NakanoSeqSpace p hp) := UniformSpace.toTopologicalSpace
    rw [tendsto_pointwiseTop_iff] at hpt; refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    let δ := min ε 1; have hδ0 : 0 < δ := lt_min hε one_pos
    let R := (δ / 4) ^ (⨆ n, p n).toReal
    have hR : 0 < R := Real.rpow_pos_of_pos (by positivity) _
    let a (y : NakanoSeqSpace p hp) (n : ℕ) := |y n| ^ (p n).toReal
    obtain ⟨hax_sum, hax_one⟩ := nakano_tsum_eq_one_of_norm_eq_one hp_top hx
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hax_sum.hasSum.tendsto_sum_nat (R / 4) (by positivity)
    have hM_lt : 1 - ∑ n ∈ Finset.range M, a x n < R / 4 := by
      have h := hM M le_rfl; rwa [hax_one, dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
        ((hax_sum.sum_le_tsum _ fun _ _ ↦ by positivity).trans_eq hax_one))] at h
    have hsum_u : Tendsto (fun m ↦ ∑ n ∈ Finset.range M, a (u m) n) atTop
        (𝓝 (∑ n ∈ Finset.range M, a x n)) := tendsto_sum_finset _ fun n _ ↦
      (((continuous_abs.tendsto _).comp (hpt n)).rpow_const (.inr ENNReal.toReal_nonneg)).congr
        fun _ ↦ rfl
    have hhead_u : Tendsto (fun m ↦ ∑ n ∈ Finset.range M, a ((1 / 2 : ℝ) • (u m - x)) n) atTop
        (𝓝 0) := by
      have h0 := tendsto_sum_finset (Finset.range M) fun n _ ↦ by
        have hp0 := zero_lt_one.trans_le (toReal_ge_one (hp n) ((le_iSup p n).trans_lt hp_top).ne)
        have ht := (((hpt n).sub_const (CoeFun.coe x n)).const_mul (1 / 2 : ℝ)).abs.rpow_const
          (.inr hp0.le)
        rwa [sub_self, mul_zero, abs_zero, Real.zero_rpow hp0.ne'] at ht
      simp only [Finset.sum_const_zero] at h0
      exact h0.congr fun m ↦ Finset.sum_congr rfl fun n _ ↦ rfl
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hsum_u.eventually (Ioi_mem_nhds
      (sub_lt_self _ (by positivity : 0 < R / 4)))).and
      (hhead_u.eventually (Iio_mem_nhds (by positivity : 0 < R / 2))))
    refine ⟨N, fun m hm ↦ ?_⟩; rw [dist_eq_norm]
    obtain ⟨hau_sum, hau_one⟩ := nakano_tsum_eq_one_of_norm_eq_one hp_top (hu m)
    let v : NakanoSeqSpace p hp := (1 / 2 : ℝ) • (u m - x)
    have hconv (n : ℕ) : a v n ≤ (a (u m) n + a x n) / 2 := by
      have hp1 : 1 ≤ (p n).toReal := toReal_ge_one (hp n) ((le_iSup p n).trans_lt hp_top).ne
      have h1 : |v n| ≤ (|u m n| + |x n|) / 2 := by
        change |(1 / 2 : ℝ) * (u m n - x n)| ≤ _
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith [abs_sub (u m n) (x n)]
      exact (Real.rpow_le_rpow (abs_nonneg _) h1 (zero_le_one.trans hp1)).trans (by
        simpa [a, smul_eq_mul, div_eq_inv_mul, mul_add] using (convexOn_rpow hp1).2
          (by simp : |u m n| ∈ Set.Ici 0) (by simp : |x n| ∈ Set.Ici 0)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    obtain ⟨hv_sum, hv_tsum⟩ := summable_tsum_of_bdd (f := a v) (C := R)
      (fun n ↦ Real.rpow_nonneg (abs_nonneg _) _) fun K ↦ by
        have ht {y : NakanoSeqSpace p hp} (hs : Summable (a y)) (h1 : ∑' n, a y n = 1) :
            ∑ n ∈ Finset.range (max K M) \ Finset.range M, a y n ≤
              1 - ∑ n ∈ Finset.range M, a y n := by
          linarith [Finset.sum_sdiff (Finset.range_mono (le_max_right K M)) (f := a y),
            hs.sum_le_tsum (Finset.range (max K M)) fun _ _ ↦ by positivity]
        have hdiff : ∑ n ∈ Finset.range (max K M) \ Finset.range M, a v n ≤
            ((1 - ∑ n ∈ Finset.range M, a (u m) n) + (1 - ∑ n ∈ Finset.range M, a x n)) / 2 :=
          (Finset.sum_le_sum fun n _ ↦ hconv n).trans <| by
            rw [← Finset.sum_div, Finset.sum_add_distrib]
            exact div_le_div_of_nonneg_right (add_le_add (ht hau_sum hau_one)
              (ht hax_sum hax_one)) two_pos.le
        linarith [Finset.sum_le_sum_of_subset_of_nonneg (f := a v)
          (Finset.range_mono (le_max_left K M)) fun _ _ _ ↦ (by positivity),
          Finset.sum_sdiff (Finset.range_mono (le_max_right K M)) (f := a v),
          (hN m hm).1, (hN m hm).2, hM_lt, hdiff]
    have hv_norm := nakano_norm_le_of_tsum_le hp_top (by positivity)
      (by linarith [min_le_right ε 1]) hv_sum hv_tsum
    have hnorm : ‖u m - x‖ = 2 * ‖v‖ := by
      dsimp [v]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
    linarith [min_le_left ε 1]

/-- **Repaired Table 2, Row 4 (`H(weak)` for `ℓ_{p_n}`)** (`main.tex` lines 2419, 2507--2512):
when `∀ n, p n < ∞`, `NakanoSeqSpace p hp` has `H(weak)` iff `⨆ n, p n < ∞`. -/
theorem hasKadecKlee_nakano_iff {p : ℕ → ℝ≥0∞} {hp : ∀ n, 1 ≤ p n} (hp_fin : ∀ n, p n < ∞) :
    NormedSpace.HasKadecKlee ℝ (NakanoSeqSpace p hp) ↔ (⨆ n, p n) < ∞ :=
  ⟨fun hKK ↦ by
    by_contra! htop; exact not_hasKadecKlee_of_not_oc
      (not_isSeqOrderContinuous_nakano_of_iSup_eq_top hp_fin (top_le_iff.mp htop)) hKK,
   fun hp_top ↦ hasKadecKlee_of_pointwise
     (hasAbstractKadecKlee_pointwiseTop_nakano_iff.mpr hp_top)⟩

/-- Variable exponent `nakanoErrExp 0 = ∞` and `nakanoErrExp (n + 1) = 1`, giving `ℝ ⊕_∞ ℓ₁`. -/
def nakanoErrExp : ℕ → ℝ≥0∞ | 0 => ∞ | _ + 1 => 1

theorem one_le_nakanoErrExp (n : ℕ) : 1 ≤ nakanoErrExp n := by cases n <;> simp [nakanoErrExp]

private lemma nakano_split_tsum (f : ℕ → ℝ≥0∞) : ∑' n, f n = f 0 + ∑' n, f (n + 1) := by
  rw [tsum_eq_add_tsum_ite 0]; congr 1
  exact (Nat.succ_injective.tsum_eq
    fun | 0, h => by simp at h | n + 1, _ => ⟨n, rfl⟩).symm.trans (tsum_congr fun n ↦ by simp)

private lemma nakanoErr_sum_y {c : ℝ≥0} (hc : 0 < c) (y : lp (fun _ : ℕ ↦ ℝ) 1) :
    ∑' n, nakanoTerm (nakanoErrExp (n + 1)) (‖y n‖₊ / c) = (c : ℝ≥0∞)⁻¹ * ENNReal.ofReal ‖y‖ := by
  have hy1 := lp.norm_rpow_eq_tsum (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal) y
  simp only [ENNReal.toReal_one, Real.rpow_one] at hy1
  have hlp1 : ∑' n, ‖y n‖ₑ = ENNReal.ofReal ‖y‖ := by
    rw [hy1, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _)
      (((lp.memℓp y).summable (by simp)).congr fun _ ↦ by simp)]
    exact tsum_congr fun n ↦ (ofReal_norm (y n)).symm
  rw [← hlp1, ← ENNReal.tsum_mul_left]; refine tsum_congr fun n ↦ ?_
  simp [nakanoErrExp, nakanoTerm, ENNReal.one_ne_top, powerYoung_apply, ENNReal.coe_div hc.ne',
    ENNReal.div_eq_inv_mul, eNorm_eq_nnNorm]

private lemma nakanoErr_sum_le_iff {c : ℝ≥0} (hc : 0 < c) (a : ℝ) (y : lp (fun _ : ℕ ↦ ℝ) 1) :
    nakanoTerm (nakanoErrExp 0) (‖a‖₊ / c) + (c : ℝ≥0∞)⁻¹ * ENNReal.ofReal ‖y‖ ≤ 1 ↔
      max |a| ‖y‖ ≤ c := by
  by_cases ha : ‖a‖₊ / c ≤ 1
  · have ha' : |a| ≤ c := by rwa [div_le_one₀ hc, ← NNReal.coe_le_coe, coe_nnNorm] at ha
    rw [show nakanoTerm (nakanoErrExp 0) (‖a‖₊ / c) = 0 by simp [nakanoErrExp, nakanoTerm,
      barrierYoung_apply, ha], zero_add, ENNReal.inv_mul_le_iff (ENNReal.coe_ne_zero.2 hc.ne')
      ENNReal.coe_ne_top, mul_one, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff c.coe_nonneg]
    exact ⟨fun h ↦ max_le ha' h, fun h ↦ (le_max_right _ _).trans h⟩
  · exact iff_of_false (by simp [nakanoErrExp, nakanoTerm, barrierYoung_apply, ha]) fun h ↦ ha <|
      (div_le_one₀ hc).2 <| NNReal.coe_le_coe.1 <| by
        simpa [Real.norm_eq_abs] using (le_max_left |a| ‖y‖).trans h

private lemma nakanoErr_mem_tail (x : NakanoSeqSpace nakanoErrExp one_le_nakanoErrExp) :
    Memℓp (fun n ↦ x (n + 1)) 1 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, 0 < c ∧ ‖x‖ ≤ c := ⟨‖x‖₊ + 1, by positivity, by simp⟩
  have htail : ∑' n, (‖x (n + 1)‖ₑ / c) ≤ 1 := (tsum_congr fun n ↦ by
    simp [nakanoErrExp, nakanoTerm, ENNReal.one_ne_top, powerYoung_apply,
      ENNReal.coe_div hc.1.ne', eNorm_eq_nnNorm]).trans_le
    (le_add_self.trans ((nakano_split_tsum _).symm.trans_le ((nakano_norm_le_iff hc.1 x).1 hc.2)))
  rw [memℓp_gen_iff (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  refine (summable_tsum_of_bdd (C := (c : ℝ)) (fun _ ↦ abs_nonneg _) fun N ↦ ?_).1
  rw [← ENNReal.ofReal_le_ofReal_iff c.coe_nonneg,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _, ENNReal.ofReal_coe_nnreal]
  calc ∑ n ∈ Finset.range N, ENNReal.ofReal |x (n + 1)|
      = (c : ℝ≥0∞) * ∑ n ∈ Finset.range N, (‖x (n + 1)‖ₑ / c) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by
          rw [← Real.norm_eq_abs, ofReal_norm,
            ENNReal.mul_div_cancel (ENNReal.coe_ne_zero.2 hc.1.ne') ENNReal.coe_ne_top]
    _ ≤ c := (mul_le_mul_of_nonneg_left ((CompleteLattice.summable.sum_le_tsum (Finset.range N)
          fun _ _ ↦ zero_le).trans htail) zero_le).trans_eq (mul_one _)

private def nakanoErrSeq (a : ℝ) (y : lp (fun _ : ℕ ↦ ℝ) 1) : ℕ → ℝ
  | 0 => a | k + 1 => y k

private def nakanoErrEquiv :
    NakanoSeqSpace nakanoErrExp one_le_nakanoErrExp ≃ₗᵢ[ℝ] ℝ × lp (fun _ : ℕ ↦ ℝ) 1 where
  toFun x := (x 0, ⟨fun n ↦ x (n + 1), nakanoErr_mem_tail x⟩)
  invFun p := ⟨nakanoErrSeq p.1 p.2, by
    let c : ℝ≥0 := max ‖p.1‖₊ ‖p.2‖₊ + 1; have hc : 0 < c := by positivity
    refine ((eNakanoNorm_le_coe_iff one_le_nakanoErrExp _ hc).2 ?_).trans_lt ENNReal.coe_lt_top
    rw [nakano_split_tsum]; dsimp only [nakanoErrSeq]; rw [nakanoErr_sum_y hc p.2]
    exact (nakanoErr_sum_le_iff hc p.1 p.2).2 (by simp [c])⟩
  left_inv _ := NakanoSeqSpace.ext (funext fun | 0 => rfl | _ + 1 => rfl)
  right_inv _ := Prod.ext rfl (lp.ext (funext fun _ ↦ rfl))
  map_add' _ _ := Prod.ext rfl (lp.ext (funext fun _ ↦ rfl))
  map_smul' _ _ := Prod.ext rfl (lp.ext (funext fun _ ↦ rfl))
  norm_map' x := by
    let y : lp (fun _ : ℕ ↦ ℝ) 1 := ⟨fun n ↦ x (n + 1), nakanoErr_mem_tail x⟩
    have hcond {c : ℝ≥0} (hc : 0 < c) : ‖x‖ ≤ c ↔ max |x 0| ‖y‖ ≤ c := by
      rw [nakano_norm_le_iff hc x, nakano_split_tsum, nakanoErr_sum_y hc y,
        nakanoErr_sum_le_iff hc (x 0) y]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    · exact (hcond (c := ⟨‖x‖ + ε, by positivity⟩)
        (NNReal.coe_lt_coe.mp (by change (0 : ℝ) < ‖x‖ + ε; positivity))).1
        (by change ‖x‖ ≤ ‖x‖ + ε; linarith)
    · exact (hcond (c := ⟨max |x 0| ‖y‖ + ε, by positivity⟩)
        (NNReal.coe_lt_coe.mp (by change (0 : ℝ) < max |x 0| ‖y‖ + ε; positivity))).2
        (by change max |x 0| ‖y‖ ≤ max |x 0| ‖y‖ + ε; linarith)

/-- **Erratum counterexample to literal Table 2, Row 4** (`main.tex` lines 784, 2419):
without `∀ n, p n < ∞`, `ℓ_{nakanoErrExp}` has `sup_n p_n = ∞`, fails `H(point-wise)`, yet is
isometric to `ℝ × ℓ₁` and therefore has the Schur property and `H(weak)`. -/
theorem errata_table2_nakano_weak_counterexample :
    ¬ ((⨆ n, nakanoErrExp n) < ∞) ∧
      NormedSpace.HasKadecKlee ℝ (NakanoSeqSpace nakanoErrExp one_le_nakanoErrExp) ∧
      ¬ HasAbstractKadecKlee (NakanoSeqSpace nakanoErrExp one_le_nakanoErrExp)
        (pointwiseTop ℕ (NakanoSeqSpace nakanoErrExp one_le_nakanoErrExp)) := by
  have hsup : ¬ ((⨆ n, nakanoErrExp n) < ∞) :=
    not_lt.mpr (le_iSup_of_le 0 (by simp [nakanoErrExp]))
  refine ⟨hsup, (LinearIsometryEquiv.hasKadecKlee_iff nakanoErrEquiv).mpr ?_,
    fun hKK ↦ hsup (hasAbstractKadecKlee_pointwiseTop_nakano_iff.mp hKK)⟩
  refine NormedSpace.hasKadecKlee_iff.mpr fun u z hu _ ↦ ?_
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu
  exact (by simpa using hu (ContinuousLinearMap.fst ℝ ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) :
    Tendsto (fun m ↦ (u m).1) atTop (𝓝 z.1)).prodMk_nhds (lp.tendsto_of_tendsto_toWeakSpace_one <|
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦ by
      simpa using hu (f.comp (ContinuousLinearMap.snd ℝ ℝ _)))

end NakanoKadecKlee

end Papers.arxiv_2411_09430
