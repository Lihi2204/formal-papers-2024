module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiranjib Mukherjee, Konstantin Recke,
   "Coarse embeddability, $L^1$-compression and Percolations on General Graphs",
   arXiv:2406.04222, https://arxiv.org/abs/2406.04222. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.LpCompression.Defs
public import Papers.arxiv_2406_04222.Defs

import PaperLib.Geometry.Metric.LpCompression.SimplicialTree
import PaperLib.Topology.Coarse.LpEmbedding
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Count

/-!
# Measure-Space and Sequence-Space $L^p$-Compression Bridge on Graphs and Groups

Bidirectional equivalence between the measure-space $L^p$-compression exponent
(`HasLpCompressionExp`, `graphLpCompressionExp`, `graphL1CompressionExp`, `groupL1CompressionExp`)
for `arXiv:2406.04222v4` and the canonical sequence-space $\ell^p(\mathbb{N})$ compression exponent
(`Metric.HasLpCompressionWith`, `Metric.lpCompressionExponent`) on connected locally finite graphs
and finitely generated groups, proved under standard Lean axioms, together with the exact
evaluation $\alpha_1^*(T) = 1$ on locally finite simplicial trees.

## Main declarations
- `hasLpCompressionExp_of_hasLpCompressionWith`, `hasLpCompressionWith_of_hasLpCompressionExp`,
  `hasLpCompressionExp_iff_hasLpCompressionWith`, `graphLpCompressionExp_eq_lpCompressionExponent`,
  `graphL1CompressionExp_eq_lpCompressionExponent`,
  `IsCayleyGenSet.groupL1CompressionExp_eq_lpCompressionExponent`.
- `le_graphLpCompressionExp`, `graphLpCompressionExp_mem_Icc`, `graphL1CompressionExp_mem_Icc`,
  `groupL1CompressionExp_mem_Icc`, `hasLpCompressionExp_one_of_isTree`,
  `graphL1CompressionExp_eq_one_of_isTree`, `graphLpCompressionExp_eq_one_of_isTree`.

## Source correspondence
- `General_percolation.tex` (`20 October, 2026`):
  - `\label{equ-DefL1Compression}`, `\label{rem-Lp}` ($L^p(Y, \nu)$ vs. $\ell^p(\mathbb{N})$
    definitions on connected graphs and finitely generated groups):
    `hasLpCompressionExp_iff_hasLpCompressionWith`,
    `graphLpCompressionExp_eq_lpCompressionExponent`,
    `graphL1CompressionExp_eq_lpCompressionExponent`,
    `IsCayleyGenSet.groupL1CompressionExp_eq_lpCompressionExponent`.
  - Simplicial-tree benchmark (`\alpha_1^*(T) = 1`): `graphL1CompressionExp_eq_one_of_isTree`,
    `graphLpCompressionExp_eq_one_of_isTree`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2406_04222

universe u

/-! ### 1. Finite-Exponent $\ell^p$ Power Sum Inequality and Counting-Measure Embedding -/

section Helpers

private lemma sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) {r : ℝ} (hr : 1 ≤ r) :
    ∑ i ∈ s, a i ^ r ≤ (∑ i ∈ s, a i) ^ r := by
  have hS : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha
  rcases hS.eq_or_lt with hS0 | hSpos
  · have ha0 : ∀ i ∈ s, a i = 0 := fun i hi ↦
      (Finset.sum_eq_zero_iff_of_nonneg ha).mp hS0.symm i hi
    rw [← hS0, Real.zero_rpow (by linarith)]
    exact (Finset.sum_eq_zero fun i hi ↦ by rw [ha0 i hi, Real.zero_rpow (by linarith)]).le
  · have hdiv : ∑ i ∈ s, (a i / ∑ j ∈ s, a j) ^ r ≤ 1 := by
      calc ∑ i ∈ s, (a i / ∑ j ∈ s, a j) ^ r
          ≤ ∑ i ∈ s, a i / ∑ j ∈ s, a j := Finset.sum_le_sum fun i hi ↦ by
            have h0 : 0 ≤ a i / ∑ j ∈ s, a j := div_nonneg (ha i hi) hSpos.le
            have h1 : a i / ∑ j ∈ s, a j ≤ 1 :=
              (div_le_one hSpos).mpr (Finset.single_le_sum ha hi)
            rcases h0.eq_or_lt with h0' | hpos
            · rw [← h0', Real.zero_rpow (by linarith)]
            · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos h1 hr
        _ = (∑ i ∈ s, a i) / ∑ j ∈ s, a j := (Finset.sum_div _ _ _).symm
        _ = 1 := div_self hSpos.ne'
    have hrpow_pos : 0 < (∑ j ∈ s, a j) ^ r := Real.rpow_pos_of_pos hSpos r
    have hmul : ∑ i ∈ s, a i ^ r = (∑ j ∈ s, a j) ^ r * ∑ i ∈ s, (a i / ∑ j ∈ s, a j) ^ r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Real.div_rpow (ha i hi) hSpos.le, mul_div_cancel₀ _ hrpow_pos.ne']
    rw [hmul]; exact mul_le_of_le_one_right hrpow_pos.le hdiv

private lemma add_rpow_le_rpow_add {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1 ≤ r) :
    a ^ r + b ^ r ≤ (a + b) ^ r := by
  have h := sum_rpow_le_rpow_sum (Finset.univ : Finset (Fin 2))
    (a := ![a, b]) (fun i _ ↦ by fin_cases i <;> assumption) hr
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h

private lemma exists_isometric_toLp_count {α : Type u} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ∃ (mα : MeasurableSpace α) (Φ : lp (fun _ : α ↦ ℝ) p → Lp ℝ p (@Measure.count α mα)),
      ∀ x y : lp (fun _ : α ↦ ℝ) p, ‖Φ x - Φ y‖ = ‖x - y‖ := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have hp₁ : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp₁).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have heLp : ∀ x : lp (fun _ : α ↦ ℝ) p, eLpNorm (⇑x) p Measure.count = ‖x‖ₑ := fun x ↦ by
    have hmeas : Measurable (⇑x) := fun _ _ ↦ trivial
    have hsum : Summable fun i : α ↦ ‖x i‖ ^ p.toReal := (memℓp_gen_iff hp_pos).mp (lp.memℓp x)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hmeas.aestronglyMeasurable, lintegral_count,
      ← ofReal_norm, lp.norm_eq_tsum_rpow hp_pos,
      ← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ by positivity) (by positivity),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
    simp only [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  have hmem : ∀ x : lp (fun _ : α ↦ ℝ) p, MemLp (⇑x) p Measure.count := fun x ↦ by
    change eLpNorm (⇑x) p Measure.count < ∞; rw [heLp x]; exact eNorm_lt_top
  refine ⟨⊤, fun x ↦ MemLp.toLp (⇑x) (hmem x), fun x y ↦ ?_⟩
  rw [← MemLp.toLp_sub (hmem x) (hmem y), Lp.norm_toLp, show eLpNorm (⇑x - ⇑y) p Measure.count =
    eLpNorm (⇑(x - y)) p Measure.count from rfl, heLp (x - y), toReal_eNorm]

end Helpers

/-! ### 2. Sequence-to-Measure Bridge on Connected Graphs -/

section SeqToMeasure

/-- On any connected graph $G$, polynomial $\ell^p(\mathbb{N})$ compression at exponent
$\alpha \le 1$ ($1 \le p < \infty$) implies Lipschitz $L^p(\nu)$ compression
`HasLpCompressionExp` at exponent $\alpha$, by adjoining unit vertex-indicator coordinates on
$(\mathbb{N} \oplus V, \mathrm{count})$ to separate distinct vertices at short graph distances. -/
theorem hasLpCompressionExp_of_hasLpCompressionWith {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {V : Type u} {G : SimpleGraph V} (hG : G.Connected) {α : ℝ} (hα : α ≤ 1)
    (h : @Metric.HasLpCompressionWith p _ α V hG.metricSpace.toPseudoMetricSpace) :
    @HasLpCompressionExp p _ V hG.metricSpace.toPseudoMetricSpace α := by
  classical
  let _ : MetricSpace V := hG.metricSpace
  rw [Metric.hasLpCompressionWith_iff] at h
  obtain ⟨hα0, f₀, L, C, hL, hC, hf₀⟩ := h
  have hp₁ : 1 ≤ p := Fact.out
  have hp_ge1 : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp hp₁
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp_ge1
  have hdist_ge_one : ∀ {u v : V}, u ≠ v → (1 : ℝ) ≤ dist u v := fun {u v} huv ↦ by
    have hpos : 0 < dist u v := dist_pos.mpr huv
    rw [hG.metricSpace_dist_eq] at hpos ⊢
    exact_mod_cast Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hpos : G.dist u v ≠ 0)
  let raw : V → ℕ ⊕ V → ℝ := fun v ↦ Sum.elim (fun n ↦ f₀ v n) fun w ↦ if w = v then 1 else 0
  have hmem : ∀ v : V, Memℓp (raw v) p := fun v ↦ by
    rw [memℓp_gen_iff hp_pos]
    refine Summable.sum _ ((lp.memℓp (f₀ v)).summable hp_pos) ?_
    refine summable_of_ne_finset_zero (s := {v}) fun w hw ↦ ?_
    rw [Finset.mem_singleton] at hw
    simp [raw, hw, Real.zero_rpow hp_pos.ne']
  let g : V → lp (fun _ : ℕ ⊕ V ↦ ℝ) p := fun v ↦ ⟨raw v, hmem v⟩
  have hg_inr : ∀ v w : V, (g v) (Sum.inr w) = if w = v then 1 else 0 := fun _ _ ↦ rfl
  have hg_rpow : ∀ {u v : V}, u ≠ v →
      ‖g u - g v‖ ^ p.toReal = ‖f₀ u - f₀ v‖ ^ p.toReal + 2 := fun {u v} huv ↦ by
    let term : ℕ ⊕ V → ℝ := fun x ↦ ‖(g u - g v) x‖ ^ p.toReal
    have hleft : Summable (term ∘ Sum.inl) := (lp.memℓp (f₀ u - f₀ v)).summable hp_pos
    have hzero : ∀ w ∉ ({u, v} : Finset V), (term ∘ Sum.inr) w = 0 := fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [term, hg_inr, hw.1, hw.2, Real.zero_rpow hp_pos.ne']
    have hright : Summable (term ∘ Sum.inr) := summable_of_ne_finset_zero hzero
    rw [lp.norm_rpow_eq_tsum hp_pos (g u - g v), (hleft.hasSum.sum hright.hasSum).tsum_eq]
    congr 1
    · exact (lp.norm_rpow_eq_tsum hp_pos (f₀ u - f₀ v)).symm
    · rw [tsum_eq_sum hzero, Finset.sum_pair huv]
      simp [term, hg_inr, huv, huv.symm]; norm_num
  obtain ⟨mY, Φ, hΦ⟩ := exists_isometric_toLp_count (α := ℕ ⊕ V) hp
  let F : V → Lp ℝ p (@Measure.count (ℕ ⊕ V) mY) := fun v ↦ Φ (g v)
  let K : ℝ≥0 := ⟨L + C + 2, by positivity⟩
  have hLip : LipschitzWith K F := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [dist_eq_norm, hΦ (g u) (g v)]
    change ‖g u - g v‖ ≤ (L + C + 2) * dist u v
    by_cases huv : u = v
    · subst huv; simp
    · have hd1 : (1 : ℝ) ≤ dist u v := hdist_ge_one huv
      have hguv_le : ‖g u - g v‖ ≤ ‖f₀ u - f₀ v‖ + 2 := by
        rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp_pos, hg_rpow huv]
        have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ p.toReal := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp_ge1
        exact (by linarith : _ ≤ ‖f₀ u - f₀ v‖ ^ p.toReal + (2 : ℝ) ^ p.toReal).trans
          (add_rpow_le_rpow_add (norm_nonneg _) (by positivity) hp_ge1)
      have hf₀_up : ‖f₀ u - f₀ v‖ ≤ L * dist u v + C := by
        simpa only [dist_eq_norm] using (hf₀ u v).2
      have hC2 : C + 2 ≤ (C + 2) * dist u v := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hd1 (by positivity)
      linarith
  let c : ℝ := min ((2 * L)⁻¹) ((2 * L * (C + 1))⁻¹)
  have hc : 0 < c := by dsimp [c]; positivity
  have hlow : ∀ u v : V, u ≠ v → c * dist u v ^ α ≤ ‖F u - F v‖ := fun u v huv ↦ by
    rw [hΦ (g u) (g v)]
    have hf₀_le : ‖f₀ u - f₀ v‖ ≤ ‖g u - g v‖ := by
      rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp_pos, hg_rpow huv]; linarith
    have hone_le : (1 : ℝ) ≤ ‖g u - g v‖ := by
      rw [← Real.rpow_le_rpow_iff zero_le_one (norm_nonneg _) hp_pos, Real.one_rpow, hg_rpow huv]
      linarith [Real.rpow_nonneg (norm_nonneg (f₀ u - f₀ v)) p.toReal]
    have hpow_nn : 0 ≤ dist u v ^ α := Real.rpow_nonneg dist_nonneg α
    by_cases hcase : C ≤ (2 * L)⁻¹ * dist u v ^ α
    · have hf₀_lo : L⁻¹ * dist u v ^ α - C ≤ ‖f₀ u - f₀ v‖ := by
        simpa only [dist_eq_norm] using (hf₀ u v).1
      have hc1 : c * dist u v ^ α ≤ (2 * L)⁻¹ * dist u v ^ α :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hpow_nn
      have hhalf : (2 * L)⁻¹ * dist u v ^ α + (2 * L)⁻¹ * dist u v ^ α =
          L⁻¹ * dist u v ^ α := by field_simp [hL.ne']; ring
      linarith
    · push Not at hcase
      have hpow_lt : dist u v ^ α ≤ 2 * L * (C + 1) := by
        have h2L : 0 < 2 * L := by positivity
        have hlt : dist u v ^ α < 2 * L * C := by
          have := mul_lt_mul_of_pos_left hcase h2L
          rwa [← mul_assoc, mul_inv_cancel₀ h2L.ne', one_mul] at this
        linarith
      calc c * dist u v ^ α
          ≤ (2 * L * (C + 1))⁻¹ * dist u v ^ α :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hpow_nn
        _ ≤ (2 * L * (C + 1))⁻¹ * (2 * L * (C + 1)) :=
            mul_le_mul_of_nonneg_left hpow_lt (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
        _ ≤ ‖g u - g v‖ := hone_le
  exact HasLpCompressionExp.of_lp ⟨hα0, hα⟩ (@Measure.count (ℕ ⊕ V) mY) hc hLip hlow

/-- Every connected graph achieves `HasLpCompressionExp` at exponent $0$ for $1 \le p < \infty$. -/
theorem hasLpCompressionExp_zero_of_connected {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {V : Type u} {G : SimpleGraph V} (hG : G.Connected) :
    @HasLpCompressionExp p _ V hG.metricSpace.toPseudoMetricSpace 0 :=
  hasLpCompressionExp_of_hasLpCompressionWith hp hG zero_le_one
    (@Metric.hasLpCompressionWith_zero p _ V hG.metricSpace.toPseudoMetricSpace)

end SeqToMeasure

/-! ### 3. Measure-to-Sequence Bridge on Locally Finite Connected Graphs -/

section MeasureToSeq

private def inShiftedShell (k : ℕ) (u : ℝ) : Prop :=
  (2 : ℝ) ^ (k + 1) ≤ u ∧ u ≤ (2 : ℝ) ^ (k + 3)

private noncomputable def shiftedTent (k : ℕ) (u : ℝ) : ℝ :=
  max 0 (min ((u - (2 : ℝ) ^ (k + 1)) / (2 : ℝ) ^ (k + 1))
    (((2 : ℝ) ^ (k + 3) - u) / (2 : ℝ) ^ (k + 2)))

private lemma shiftedTent_nonneg (k : ℕ) (u : ℝ) : 0 ≤ shiftedTent k u := le_max_left _ _

private lemma shiftedTent_le_one (k : ℕ) (u : ℝ) : shiftedTent k u ≤ 1 := by
  refine max_le zero_le_one ?_
  by_cases hu : u ≤ (2 : ℝ) ^ (k + 2)
  · have : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by ring
    exact (min_le_left _ _).trans ((div_le_one (by positivity)).mpr (by linarith))
  · have : (2 : ℝ) ^ (k + 3) = 2 * (2 : ℝ) ^ (k + 2) := by ring
    exact (min_le_right _ _).trans ((div_le_one (by positivity)).mpr (by linarith))

private lemma inShiftedShell_of_shiftedTent_ne_zero {k : ℕ} {u : ℝ} (h : shiftedTent k u ≠ 0) :
    inShiftedShell k u := by
  have hpos : 0 < shiftedTent k u := lt_of_le_of_ne (shiftedTent_nonneg k u) h.symm
  simp only [shiftedTent, lt_max_iff, lt_self_iff_false, false_or, lt_min_iff] at hpos
  exact ⟨by linarith [(div_pos_iff_of_pos_right (by positivity)).mp hpos.1],
    by linarith [(div_pos_iff_of_pos_right (by positivity)).mp hpos.2]⟩

private lemma abs_max_zero_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
    simp only [max_eq_left, max_eq_right, ha, hb] <;> rw [abs_le] <;>
    exact ⟨by linarith [neg_abs_le (a - b), le_abs_self (a - b)],
      by linarith [neg_abs_le (a - b), le_abs_self (a - b)]⟩

private lemma abs_min_sub_min_le (a b c d : ℝ) :
    |min a b - min c d| ≤ max |a - c| |b - d| := by
  rw [abs_le]
  have hac := abs_le.mp (le_max_left |a - c| |b - d|)
  have hbd := abs_le.mp (le_max_right |a - c| |b - d|)
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd <;>
    simp only [min_eq_left, min_eq_right, hab, hcd] <;> exact ⟨by linarith, by linarith⟩

private lemma abs_shiftedTent_sub_le (k : ℕ) (t s : ℝ) :
    |shiftedTent k t - shiftedTent k s| ≤ |t - s| / (2 : ℝ) ^ (k + 1) := by
  have hpow1 : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hpow2 : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
  have h1 : |(t - (2 : ℝ) ^ (k + 1)) / (2 : ℝ) ^ (k + 1) -
      (s - (2 : ℝ) ^ (k + 1)) / (2 : ℝ) ^ (k + 1)| = |t - s| / (2 : ℝ) ^ (k + 1) := by
    rw [← sub_div, show t - (2 : ℝ) ^ (k + 1) - (s - (2 : ℝ) ^ (k + 1)) = t - s by ring,
      abs_div, abs_of_pos hpow1]
  have h2 : |((2 : ℝ) ^ (k + 3) - t) / (2 : ℝ) ^ (k + 2) -
      ((2 : ℝ) ^ (k + 3) - s) / (2 : ℝ) ^ (k + 2)| = |t - s| / (2 : ℝ) ^ (k + 2) := by
    rw [← sub_div, show (2 : ℝ) ^ (k + 3) - t - ((2 : ℝ) ^ (k + 3) - s) = -(t - s) by ring,
      abs_div, abs_neg, abs_of_pos hpow2]
  refine ((abs_max_zero_sub_le _ _).trans (abs_min_sub_min_le _ _ _ _)).trans ?_
  rw [h1, h2]
  exact max_le le_rfl (div_le_div_of_nonneg_left (abs_nonneg _) hpow1
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)))

private lemma exists_shiftedTent_support_and_half {u : ℝ} (hu : 4 ≤ u) :
    (∃ r : ℕ, ∀ k : ℕ, k ≠ r → k ≠ r + 1 → shiftedTent k u = 0) ∧
      ∃ k : ℕ, (1 / 2 : ℝ) ≤ shiftedTent k u := by
  have hex : ∃ n : ℕ, u < (2 : ℝ) ^ (n + 2) := by
    obtain ⟨N, hN⟩ := exists_nat_gt u
    have hnat : ((N + 2 : ℕ) : ℝ) < (2 : ℝ) ^ (N + 2) :=
      by exact_mod_cast Nat.lt_two_pow_self (n := N + 2)
    exact ⟨N, by push_cast at hnat; linarith⟩
  have hr_lt : u < (2 : ℝ) ^ (Nat.find hex + 2) := Nat.find_spec hex
  have hr_ne : Nat.find hex ≠ 0 := by intro h0; rw [h0] at hr_lt; norm_num at hr_lt; linarith
  obtain ⟨r, hr_eq⟩ := Nat.exists_eq_succ_of_ne_zero hr_ne
  have hr_le : (2 : ℝ) ^ (r + 2) ≤ u := not_lt.mp (Nat.find_min hex (by omega))
  have hr_hi : u < (2 : ℝ) ^ (r + 3) := by rwa [hr_eq] at hr_lt
  refine ⟨⟨r, fun k hkr hkr1 ↦ ?_⟩, ?_⟩
  · simp only [shiftedTent, max_eq_left_iff]
    by_cases hlt : k < r
    · have := (pow_le_pow_right₀ one_le_two (show k + 3 ≤ r + 2 by omega)).trans hr_le
      exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    · have := hr_hi.le.trans (pow_le_pow_right₀ one_le_two (show r + 3 ≤ k + 1 by omega))
      exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  · have h2r2 : (2 : ℝ) ^ (r + 2) = 2 * (2 : ℝ) ^ (r + 1) := by ring
    have h2r3 : (2 : ℝ) ^ (r + 3) = 4 * (2 : ℝ) ^ (r + 1) := by ring
    have h2r4 : (2 : ℝ) ^ (r + 4) = 8 * (2 : ℝ) ^ (r + 1) := by ring
    by_cases hmid : u ≤ 3 * (2 : ℝ) ^ (r + 1)
    · exact ⟨r, le_max_of_le_right (le_min (by rw [le_div_iff₀ (by positivity)]; linarith)
        (by rw [le_div_iff₀ (by positivity)]; linarith))⟩
    · exact ⟨r + 1, le_max_of_le_right (le_min (by rw [le_div_iff₀ (by positivity)]; linarith)
        (by rw [le_div_iff₀ (by positivity)]; linarith))⟩

private lemma inShiftedShell_of_half_le {k : ℕ} {t s D : ℝ} (hD : D ≤ t + s)
    (hhalf : (1 / 2 : ℝ) ≤ shiftedTent k s) (hclose : |t - s| < (1 / 32) * D) :
    inShiftedShell k t := by
  have habs := abs_lt.mp hclose
  have hmin : (1 / 2 : ℝ) ≤ min ((s - (2 : ℝ) ^ (k + 1)) / (2 : ℝ) ^ (k + 1))
      (((2 : ℝ) ^ (k + 3) - s) / (2 : ℝ) ^ (k + 2)) :=
    (le_max_iff.mp hhalf).resolve_left (by norm_num)
  have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1))).mp
    (hmin.trans (min_le_left _ _))
  have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 2))).mp
    (hmin.trans (min_le_right _ _))
  have h3 : (2 : ℝ) ^ (k + 3) = 4 * (2 : ℝ) ^ (k + 1) := by ring
  have h4 : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by ring
  exact ⟨by by_contra! ht_lo; linarith, by by_contra! ht_hi; linarith⟩

private noncomputable def lpDirectSum (p : ℝ≥0∞) (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    (a : ℝ) (v : ℕ → lp (fun _ : ℕ ↦ ℝ) p) (S : Finset ℕ) (hS : ∀ k ∉ S, v k = 0) :
    lp (fun _ : ℕ ↦ ℝ) p :=
  let raw : ℕ → ℝ := fun | 0 => a | n + 1 => v (Nat.pairEquiv.symm n).1 (Nat.pairEquiv.symm n).2
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have h1 : ∀ k : ℕ, Summable fun n : ℕ ↦ ‖v k n‖ ^ p.toReal := fun k ↦
    (lp.memℓp (v k)).summable hp_pos
  have h2 : Summable fun k : ℕ ↦ ∑' n : ℕ, ‖v k n‖ ^ p.toReal :=
    summable_of_ne_finset_zero (s := S) fun k hk ↦ by simp [hS k hk, Real.zero_rpow hp_pos.ne']
  have hsum_prod : Summable fun q : ℕ × ℕ ↦ ‖v q.1 q.2‖ ^ p.toReal :=
    (summable_prod_of_nonneg (fun _ ↦ by positivity)).mpr ⟨h1, h2⟩
  ⟨raw, (memℓp_gen_iff hp_pos).mpr ((summable_nat_add_iff 1).mp
    ((Equiv.summable_iff Nat.pairEquiv.symm).mpr hsum_prod))⟩

private lemma lpDirectSum_sub_norm_rpow {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    {a b : ℝ} {v w : ℕ → lp (fun _ : ℕ ↦ ℝ) p}
    {S T : Finset ℕ} (hS : ∀ k ∉ S, v k = 0) (hT : ∀ k ∉ T, w k = 0) :
    ‖lpDirectSum p hp0 hp_top a v S hS - lpDirectSum p hp0 hp_top b w T hT‖ ^ p.toReal =
      |a - b| ^ p.toReal + ∑ k ∈ S ∪ T, ‖v k - w k‖ ^ p.toReal := by
  classical
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let diff := lpDirectSum p hp0 hp_top a v S hS - lpDirectSum p hp0 hp_top b w T hT
  have h0 : diff 0 = a - b := rfl
  have hsucc : ∀ n : ℕ, diff (n + 1) =
      (v (Nat.pairEquiv.symm n).1 - w (Nat.pairEquiv.symm n).1) (Nat.pairEquiv.symm n).2 :=
    fun _ ↦ rfl
  have h1 : ∀ k : ℕ, Summable fun n : ℕ ↦ ‖(v k - w k) n‖ ^ p.toReal := fun k ↦
    (lp.memℓp (v k - w k)).summable hp_pos
  have hzero : ∀ k ∉ S ∪ T, v k = 0 ∧ w k = 0 := fun k hk ↦
    ⟨hS k fun h ↦ hk (Finset.mem_union_left _ h), hT k fun h ↦ hk (Finset.mem_union_right _ h)⟩
  have h2 : Summable fun k : ℕ ↦ ∑' n : ℕ, ‖(v k - w k) n‖ ^ p.toReal :=
    summable_of_ne_finset_zero (s := S ∪ T) fun k hk ↦ by
      simp [(hzero k hk).1, (hzero k hk).2, Real.zero_rpow hp_pos.ne']
  have hprod : Summable fun q : ℕ × ℕ ↦ ‖(v q.1 - w q.1) q.2‖ ^ p.toReal :=
    (summable_prod_of_nonneg (fun _ ↦ by positivity)).mpr ⟨h1, h2⟩
  rw [show ‖lpDirectSum p hp0 hp_top a v S hS - lpDirectSum p hp0 hp_top b w T hT‖ = ‖diff‖
    from rfl, lp.norm_rpow_eq_tsum hp_pos, ((lp.memℓp diff).summable hp_pos).tsum_eq_zero_add,
    h0, Real.norm_eq_abs]
  simp_rw [hsucc]
  rw [Equiv.tsum_eq Nat.pairEquiv.symm (fun q : ℕ × ℕ ↦ ‖(v q.1 - w q.1) q.2‖ ^ p.toReal),
    hprod.tsum_prod' h1]
  congr 1; trans ∑' k : ℕ, ‖v k - w k‖ ^ p.toReal
  · congr 1; ext k; exact (lp.norm_rpow_eq_tsum hp_pos (v k - w k)).symm
  · exact tsum_eq_sum fun k hk ↦ by simp [(hzero k hk).1, (hzero k hk).2, Real.zero_rpow hp_pos.ne']

private lemma abs_sub_le_norm_lpDirectSum_sub {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    {a b : ℝ} {v w : ℕ → lp (fun _ : ℕ ↦ ℝ) p}
    {S T : Finset ℕ} (hS : ∀ k ∉ S, v k = 0) (hT : ∀ k ∉ T, w k = 0) :
    |a - b| ≤ ‖lpDirectSum p hp0 hp_top a v S hS - lpDirectSum p hp0 hp_top b w T hT‖ := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [← Real.rpow_le_rpow_iff (abs_nonneg _) (lp.norm_nonneg' _) hp_pos,
    lpDirectSum_sub_norm_rpow hp0 hp_top hS hT]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (lp.norm_nonneg' _) _)

private lemma norm_block_le_norm_lpDirectSum_sub {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    {a b : ℝ} {v w : ℕ → lp (fun _ : ℕ ↦ ℝ) p}
    {S T : Finset ℕ} (hS : ∀ k ∉ S, v k = 0) (hT : ∀ k ∉ T, w k = 0) (k : ℕ) :
    ‖v k - w k‖ ≤ ‖lpDirectSum p hp0 hp_top a v S hS - lpDirectSum p hp0 hp_top b w T hT‖ := by
  classical
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  by_cases hk : k ∈ S ∪ T
  · rw [← Real.rpow_le_rpow_iff (lp.norm_nonneg' _) (lp.norm_nonneg' _) hp_pos,
      lpDirectSum_sub_norm_rpow hp0 hp_top hS hT]
    exact le_add_of_nonneg_of_le (Real.rpow_nonneg (abs_nonneg _) _)
      (Finset.single_le_sum (f := fun j ↦ ‖v j - w j‖ ^ p.toReal)
        (fun _ _ ↦ Real.rpow_nonneg (lp.norm_nonneg' _) _) hk)
  · simp [hS k fun h ↦ hk (Finset.mem_union_left _ h),
      hT k fun h ↦ hk (Finset.mem_union_right _ h), lp.norm_nonneg']

private lemma norm_lpDirectSum_sub_le {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp_top : p ≠ ∞)
    {a b : ℝ} {v w : ℕ → lp (fun _ : ℕ ↦ ℝ) p}
    {S T : Finset ℕ} (hS : ∀ k ∉ S, v k = 0) (hT : ∀ k ∉ T, w k = 0) :
    ‖lpDirectSum p (zero_lt_one.trans_le hp₁).ne' hp_top a v S hS -
      lpDirectSum p (zero_lt_one.trans_le hp₁).ne' hp_top b w T hT‖ ≤
      |a - b| + ∑ k ∈ S ∪ T, ‖v k - w k‖ := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp₁).ne'
  have hp_ge1 : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp_top hp₁
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp_ge1
  have hsum_nn : 0 ≤ ∑ k ∈ S ∪ T, ‖v k - w k‖ := Finset.sum_nonneg fun _ _ ↦ lp.norm_nonneg' _
  rw [← Real.rpow_le_rpow_iff (lp.norm_nonneg' _) (add_nonneg (abs_nonneg _) hsum_nn) hp_pos,
    lpDirectSum_sub_norm_rpow hp0 hp_top hS hT]
  exact (add_le_add_right (sum_rpow_le_rpow_sum (S ∪ T) (fun _ _ ↦ lp.norm_nonneg' _) hp_ge1)
    (|a - b| ^ p.toReal)).trans (add_rpow_le_rpow_add (abs_nonneg _) hsum_nn hp_ge1)

private lemma exists_lp_transfer_of_finite_shells {V Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (h' : V → Lp ℝ p ν)
    (hfin : ∀ k : ℕ, {v : V | inShiftedShell k (‖h' v‖ + 4)}.Finite) :
    ∃ F : V → lp (fun _ : ℕ ↦ ℝ) p, ∀ x y : V,
      (1 / 32 : ℝ) * ‖h' x - h' y‖ - 1 / 2 ≤ ‖F x - F y‖ ∧
        ‖F x - F y‖ ≤ 25 * ‖h' x - h' y‖ + 4 := by
  classical
  have hp₁ : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp₁).ne'
  let U : V → ℝ := fun v ↦ ‖h' v‖ + 4
  have hU_ge4 : ∀ v : V, 4 ≤ U v := fun v ↦ by dsimp [U]; linarith [norm_nonneg (h' v)]
  have hU_lip : ∀ x y : V, |U x - U y| ≤ ‖h' x - h' y‖ := fun x y ↦ by
    simpa only [U, add_sub_add_right_eq_sub] using abs_norm_sub_norm_le (h' x) (h' y)
  let A : ℕ → Set V := fun k ↦ {v : V | inShiftedShell k (U v)}
  have happrox : ∀ k : ℕ, ∃ f : A k → lp (fun _ : ℕ ↦ ℝ) p,
      (∀ x : A k, |‖f x‖ - ‖h' x.1‖| < 1 / 2) ∧
      (∀ x y : A k, |‖f x - f y‖ - ‖h' x.1 - h' y.1‖| < 1) := fun k ↦ by
    have _ : Finite (A k) := (hfin k).to_subtype
    obtain ⟨f, hf1, hf2⟩ := CoarseSpace.exists_finset_lp_approx_of_Lp_ennreal hp₁ hp_top
      (fun x : A k ↦ h' x.1) (by norm_num : (0 : ℝ) < 1 / 2)
    exact ⟨f, hf1, fun x y ↦ by simpa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using hf2 x y⟩
  choose f₀ hf₀_norm hf₀_diff using happrox
  let f : ℕ → V → lp (fun _ : ℕ ↦ ℝ) p := fun k v ↦ if hv : v ∈ A k then f₀ k ⟨v, hv⟩ else 0
  let ψ : ℕ → V → ℝ := fun k v ↦ shiftedTent k (U v)
  have hsupp_ex : ∀ v : V, ∃ m : ℕ,
      ∀ k : ℕ, k ∉ ({m, m + 1} : Finset ℕ) → ψ k v • f k v = 0 := fun v ↦ by
    obtain ⟨⟨m, hm⟩, -⟩ := exists_shiftedTent_support_and_half (hU_ge4 v)
    refine ⟨m, fun k hk ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [show ψ k v = 0 from hm k hk.1 hk.2, zero_smul]
  choose mX hmX using hsupp_ex
  let S : V → Finset ℕ := fun v ↦ {mX v, mX v + 1}
  let F : V → lp (fun _ : ℕ ↦ ℝ) p := fun v ↦
    lpDirectSum p hp0 hp_top (U v) (fun k ↦ ψ k v • f k v) (S v) (hmX v)
  have hfk_bound : ∀ k v, v ∈ A k → ‖f k v‖ ≤ 4 * (2 : ℝ) ^ (k + 1) := fun k v hv ↦ by
    have h1 : |‖f k v‖ - ‖h' v‖| < 1 / 2 := by simpa [f, hv] using hf₀_norm k ⟨v, hv⟩
    have h2 : (2 : ℝ) ^ (k + 3) = 4 * (2 : ℝ) ^ (k + 1) := by ring
    linarith [(abs_lt.mp h1).2, hv.2]
  have hψ_fk : ∀ k u v, v ∈ A k → |ψ k u - ψ k v| * ‖f k v‖ ≤ 4 * |U u - U v| := fun k u v hv ↦ by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    calc |ψ k u - ψ k v| * ‖f k v‖
        ≤ (|U u - U v| / (2 : ℝ) ^ (k + 1)) * (4 * (2 : ℝ) ^ (k + 1)) :=
          mul_le_mul (abs_shiftedTent_sub_le k (U u) (U v)) (hfk_bound k v hv)
            (norm_nonneg _) (by positivity)
      _ = 4 * |U u - U v| := by field_simp [hpow.ne']
  have hψ_zero : ∀ k v, v ∉ A k → ψ k v = 0 := fun k v hv ↦ by
    by_contra hne; exact hv (inShiftedShell_of_shiftedTent_ne_zero hne)
  have hblock_off : ∀ k u v, v ∉ A k →
      ‖ψ k u • f k u - ψ k v • f k v‖ ≤ 4 * ‖h' u - h' v‖ := fun k u v hv ↦ by
    by_cases hu : u ∈ A k
    · rw [hψ_zero k v hv, zero_smul, sub_zero, ← sub_zero (ψ k u), ← hψ_zero k v hv,
        norm_smul, Real.norm_eq_abs, abs_sub_comm]
      exact (hψ_fk k v u hu).trans (by rw [abs_sub_comm]; linarith [hU_lip u v])
    · simp only [hψ_zero k u hu, hψ_zero k v hv, zero_smul, sub_self, norm_zero]; positivity
  have hblock_upper : ∀ k x y,
      ‖ψ k x • f k x - ψ k y • f k y‖ ≤ 5 * ‖h' x - h' y‖ + 1 := fun k x y ↦ by
    by_cases hx : x ∈ A k
    · by_cases hy : y ∈ A k
      · have hdiff : |‖f k x - f k y‖ - ‖h' x - h' y‖| < 1 := by
          simpa [f, hx, hy] using hf₀_diff k ⟨x, hx⟩ ⟨y, hy⟩
        have hdecomp : ψ k x • f k x - ψ k y • f k y =
            ψ k x • (f k x - f k y) + (ψ k x - ψ k y) • f k y := by rw [smul_sub, sub_smul]; abel
        have hterm1 : |ψ k x| * ‖f k x - f k y‖ ≤ ‖h' x - h' y‖ + 1 := by
          rw [abs_of_nonneg (shiftedTent_nonneg k (U x))]
          exact (mul_le_mul_of_nonneg_right (shiftedTent_le_one k (U x)) (norm_nonneg _)).trans
            (by linarith [(abs_lt.mp hdiff).2])
        calc ‖ψ k x • f k x - ψ k y • f k y‖
            ≤ ‖ψ k x • (f k x - f k y)‖ + ‖(ψ k x - ψ k y) • f k y‖ := by
              rw [hdecomp]; exact norm_add_le _ _
          _ = |ψ k x| * ‖f k x - f k y‖ + |ψ k x - ψ k y| * ‖f k y‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ 5 * ‖h' x - h' y‖ + 1 := by linarith [hterm1, hψ_fk k x y hy, hU_lip x y]
      · linarith [hblock_off k x y hy, norm_nonneg (h' x - h' y)]
    · rw [norm_sub_rev]
      have := hblock_off k y x hx; rw [norm_sub_rev (h' y) (h' x)] at this
      linarith [norm_nonneg (h' x - h' y)]
  refine ⟨F, fun x y ↦ ⟨?_, ?_⟩⟩
  · by_cases hcase : (1 / 32 : ℝ) * ‖h' x - h' y‖ ≤ |U x - U y|
    · exact (by linarith : _ ≤ |U x - U y|).trans
        (abs_sub_le_norm_lpDirectSum_sub hp0 hp_top (hmX x) (hmX y))
    · push Not at hcase
      obtain ⟨-, k, hψy_half⟩ := exists_shiftedTent_support_and_half (hU_ge4 y)
      have hy : y ∈ A k := inShiftedShell_of_shiftedTent_ne_zero (by linarith)
      have hx : x ∈ A k := inShiftedShell_of_half_le
        ((norm_sub_le (h' x) (h' y)).trans (by dsimp [U]; linarith)) hψy_half hcase
      have hdiff : |‖f k x - f k y‖ - ‖h' x - h' y‖| < 1 := by
        simpa [f, hx, hy] using hf₀_diff k ⟨x, hx⟩ ⟨y, hy⟩
      have hterm1 : (1 / 2 : ℝ) * ‖h' x - h' y‖ - 1 / 2 ≤ ‖ψ k y • (f k x - f k y)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (shiftedTent_nonneg k (U y))]
        by_cases hD1 : 1 ≤ ‖h' x - h' y‖
        · linarith [mul_le_mul hψy_half (by linarith [(abs_lt.mp hdiff).1] :
            ‖h' x - h' y‖ - 1 ≤ ‖f k x - f k y‖) (by linarith) (shiftedTent_nonneg k (U y))]
        · linarith [mul_nonneg (shiftedTent_nonneg k (U y)) (norm_nonneg (f k x - f k y))]
      have hterm2 : ‖(ψ k x - ψ k y) • f k x‖ ≤ (1 / 8 : ℝ) * ‖h' x - h' y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
        have := hψ_fk k y x hx; rw [abs_sub_comm (U y) (U x)] at this; linarith
      have hblk : ‖ψ k x • f k x - ψ k y • f k y‖ ≤ ‖F x - F y‖ :=
        norm_block_le_norm_lpDirectSum_sub hp0 hp_top (hmX x) (hmX y) k
      have hrev : ‖ψ k y • (f k x - f k y)‖ - ‖(ψ k x - ψ k y) • f k x‖ ≤
          ‖ψ k x • f k x - ψ k y • f k y‖ := by
        rw [show ψ k x • f k x - ψ k y • f k y =
          ψ k y • (f k x - f k y) + (ψ k x - ψ k y) • f k x by rw [smul_sub, sub_smul]; abel]
        have := norm_add_le (ψ k y • (f k x - f k y) + (ψ k x - ψ k y) • f k x)
          (-((ψ k x - ψ k y) • f k x))
        rw [add_neg_cancel_right, norm_neg] at this; linarith
      linarith [norm_nonneg (h' x - h' y)]
  · have hcard : (S x ∪ S y).card ≤ 4 :=
      (Finset.card_union_le (S x) (S y)).trans
        (Nat.add_le_add Finset.card_le_two Finset.card_le_two)
    calc ‖F x - F y‖
        ≤ |U x - U y| + ∑ k ∈ S x ∪ S y, ‖ψ k x • f k x - ψ k y • f k y‖ :=
          norm_lpDirectSum_sub_le hp₁ hp_top (hmX x) (hmX y)
      _ ≤ ‖h' x - h' y‖ + ∑ _k ∈ S x ∪ S y, (5 * ‖h' x - h' y‖ + 1) :=
          add_le_add (hU_lip x y) (Finset.sum_le_sum fun k _ ↦ hblock_upper k x y)
      _ = ‖h' x - h' y‖ + ((S x ∪ S y).card : ℝ) * (5 * ‖h' x - h' y‖ + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ‖h' x - h' y‖ + 4 * (5 * ‖h' x - h' y‖ + 1) := by gcongr; exact_mod_cast hcard
      _ ≤ 25 * ‖h' x - h' y‖ + 4 := by linarith [norm_nonneg (h' x - h' y)]

/-- On any locally finite connected graph $G$, Lipschitz $L^p(\nu)$ compression
`HasLpCompressionExp` at exponent $\alpha$ ($1 \le p < \infty$) implies sequence-space
$\ell^p(\mathbb{N})$ compression `Metric.HasLpCompressionWith` at exponent $\alpha$. -/
theorem hasLpCompressionWith_of_hasLpCompressionExp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {V : Type u} {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected) {α : ℝ}
    (h : @HasLpCompressionExp p _ V hG.metricSpace.toPseudoMetricSpace α) :
    @Metric.HasLpCompressionWith p _ α V hG.metricSpace.toPseudoMetricSpace := by
  let _ : MetricSpace V := hG.metricSpace
  rcases eq_or_lt_of_le ((hasLpCompressionExp_iff.mp h).1).1 with rfl | hα_pos
  · exact Metric.hasLpCompressionWith_zero p V
  · obtain ⟨_, Y, mY, ν, L, c, h_map, hc, hLip, hlow⟩ :=
      (hasLpCompressionExp_iff_forall_of_pos hα_pos).mp h
    obtain ⟨o⟩ := hG.nonempty
    let h' : V → Lp ℝ p ν := fun v ↦ h_map v - h_map o
    have hh'_sub : ∀ u v : V, h' u - h' v = h_map u - h_map v := fun u v ↦ by dsimp [h']; abel
    have hfin : ∀ k : ℕ, {v : V | inShiftedShell k (‖h' v‖ + 4)}.Finite := fun k ↦ by
      let B : ℝ := ((2 : ℝ) ^ (k + 3) / c) ^ (1 / α)
      refine (G.finite_metricBall o ⌊B⌋₊).subset fun v hv ↦ ?_
      have h1 : c * dist v o ^ α ≤ ‖h' v‖ := by simpa [h'] using hlow v o
      have hd_pow : dist v o ^ α ≤ (2 : ℝ) ^ (k + 3) / c :=
        (le_div_iff₀' hc).mpr (by linarith [hv.2])
      have hd_le : dist v o ≤ B := by
        have := Real.rpow_le_rpow (z := 1 / α) (Real.rpow_nonneg dist_nonneg α) hd_pow
          (by positivity)
        rwa [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hα_pos.ne', Real.rpow_one] at this
      obtain ⟨w, hw⟩ := (hG o v).exists_walk_length_eq_dist
      exact G.mem_metricBall_iff_exists_walk.mpr ⟨w, hw.le.trans (by
        rw [SimpleGraph.dist_comm]
        exact Nat.le_floor ((hG.metricSpace_dist_eq v o).symm.trans_le hd_le))⟩
    obtain ⟨F, hF⟩ := exists_lp_transfer_of_finite_shells hp h' hfin
    let L' : ℝ := max (25 * (L : ℝ) + 1) (32 / c)
    have hL'_pos : 0 < L' := lt_of_lt_of_le (by positivity : 0 < 32 / c) (le_max_right _ _)
    refine Metric.hasLpCompressionWith_iff p α V |>.mpr
      ⟨hα_pos.le, F, L', 4, hL'_pos, by norm_num, fun u v ↦ ?_⟩
    rw [dist_eq_norm]
    obtain ⟨hF_lo, hF_hi⟩ := hF u v
    rw [hh'_sub u v] at hF_lo hF_hi
    refine ⟨?_, ?_⟩
    · have hinv : (L')⁻¹ ≤ c / 32 := by
        simpa only [inv_div] using
          inv_anti₀ (by positivity : 0 < 32 / c) (le_max_right (25 * (L : ℝ) + 1) (32 / c))
      have hmul := mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg (x := dist u v) dist_nonneg α)
      linarith [hlow u v]
    · have hup : ‖h_map u - h_map v‖ ≤ (L : ℝ) * dist u v := by
        simpa only [dist_eq_norm] using hLip.dist_le_mul u v
      have hmul := mul_le_mul_of_nonneg_right
        (by linarith [le_max_left (25 * (L : ℝ) + 1) (32 / c)] : 25 * (L : ℝ) ≤ L')
        (dist_nonneg (x := u) (y := v))
      linarith

end MeasureToSeq

/-! ### 4. Equivalence of Compression Exponents and Graph/Group Evaluations -/

section EquivalencesAndEvaluations

/-- Equivalence between `HasLpCompressionExp` and `Metric.HasLpCompressionWith` at any exponent
$\alpha \le 1$ ($1 \le p < \infty$) on a locally finite connected graph. -/
theorem hasLpCompressionExp_iff_hasLpCompressionWith {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {V : Type u} {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected) {α : ℝ}
    (hα : α ≤ 1) :
    @HasLpCompressionExp p _ V hG.metricSpace.toPseudoMetricSpace α ↔
      @Metric.HasLpCompressionWith p _ α V hG.metricSpace.toPseudoMetricSpace :=
  ⟨hasLpCompressionWith_of_hasLpCompressionExp hp hG,
   hasLpCompressionExp_of_hasLpCompressionWith hp hG hα⟩

/-- Unconditional equivalence between `HasLpCompressionExp` and
`α ≤ 1 ∧ Metric.HasLpCompressionWith` ($1 \le p < \infty$) on a locally finite connected graph. -/
theorem hasLpCompressionExp_iff_le_one_and_hasLpCompressionWith {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {V : Type u} {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {α : ℝ} :
    @HasLpCompressionExp p _ V hG.metricSpace.toPseudoMetricSpace α ↔
      α ≤ 1 ∧ @Metric.HasLpCompressionWith p _ α V hG.metricSpace.toPseudoMetricSpace :=
  ⟨fun h ↦ ⟨(@hasLpCompressionExp_iff p _ V hG.metricSpace.toPseudoMetricSpace α).mp h |>.1.2,
      hasLpCompressionWith_of_hasLpCompressionExp hp hG h⟩,
   fun ⟨hα, h⟩ ↦ hasLpCompressionExp_of_hasLpCompressionWith hp hG hα h⟩

/-- On any locally finite connected graph $G$ and $1 \le p < \infty$, the measure-space
$L^p$-compression exponent `graphLpCompressionExp p G hG` equals the sequence-space
$\ell^p(\mathbb{N})$ compression exponent `Metric.lpCompressionExponent`. -/
theorem graphLpCompressionExp_eq_lpCompressionExponent {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {V : Type u} (G : SimpleGraph V) [G.LocallyFinite] (hG : G.Connected) :
    graphLpCompressionExp p G hG =
      @Metric.lpCompressionExponent p _ V hG.metricSpace.toPseudoMetricSpace := by
  rw [graphLpCompressionExp_def, @lpCompressionExp_def p _ V hG.metricSpace.toPseudoMetricSpace,
    @Metric.lpCompressionExponent_def p _ V hG.metricSpace.toPseudoMetricSpace]
  simp only [hasLpCompressionExp_iff_le_one_and_hasLpCompressionWith hp hG]

/-- On any locally finite connected graph $G$, the measure-space $L^1$-compression exponent
`graphL1CompressionExp G hG` equals the sequence-space $\ell^1(\mathbb{N})$ compression exponent
`Metric.lpCompressionExponent 1`. -/
theorem graphL1CompressionExp_eq_lpCompressionExponent {V : Type u} (G : SimpleGraph V)
    [G.LocallyFinite] (hG : G.Connected) :
    graphL1CompressionExp G hG =
      @Metric.lpCompressionExponent 1 _ V hG.metricSpace.toPseudoMetricSpace := by
  rw [graphL1CompressionExp_def, @l1CompressionExp_def V hG.metricSpace.toPseudoMetricSpace,
    ← graphLpCompressionExp_def 1 G hG]
  exact graphLpCompressionExp_eq_lpCompressionExponent (by simp) G hG

/-- If a connected graph $G$ achieves `HasLpCompressionExp` at exponent $\alpha$, then
$\alpha \le \mathrm{graphLpCompressionExp}(p, G)$. -/
theorem le_graphLpCompressionExp {p : ℝ≥0∞} [Fact (1 ≤ p)] {V : Type u} {G : SimpleGraph V}
    (hG : G.Connected) {α : ℝ}
    (h : @HasLpCompressionExp p _ V hG.metricSpace.toPseudoMetricSpace α) :
    α ≤ graphLpCompressionExp p G hG := by
  rw [graphLpCompressionExp_def, @lpCompressionExp_def p _ V hG.metricSpace.toPseudoMetricSpace]
  refine le_csSup ⟨1, fun β hβ ↦ ?_⟩ h
  exact ((@hasLpCompressionExp_iff p _ V hG.metricSpace.toPseudoMetricSpace β).mp hβ).1.2

/-- For $1 \le p < \infty$, the $L^p$-compression exponent of any connected graph lies in
$[0, 1]$. -/
theorem graphLpCompressionExp_mem_Icc {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {V : Type u}
    (G : SimpleGraph V) (hG : G.Connected) :
    graphLpCompressionExp p G hG ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨le_graphLpCompressionExp hG (hasLpCompressionExp_zero_of_connected hp hG), ?_⟩
  rw [graphLpCompressionExp_def, @lpCompressionExp_def p _ V hG.metricSpace.toPseudoMetricSpace]
  exact csSup_le ⟨0, hasLpCompressionExp_zero_of_connected hp hG⟩ fun β hβ ↦
    ((@hasLpCompressionExp_iff p _ V hG.metricSpace.toPseudoMetricSpace β).mp hβ).1.2

/-- The $L^1$-compression exponent of any connected graph lies in $[0, 1]$. -/
theorem graphL1CompressionExp_mem_Icc {V : Type u} (G : SimpleGraph V) (hG : G.Connected) :
    graphL1CompressionExp G hG ∈ Set.Icc (0 : ℝ) 1 := by
  rw [graphL1CompressionExp_def, @l1CompressionExp_def V hG.metricSpace.toPseudoMetricSpace,
    ← graphLpCompressionExp_def 1 G hG]
  exact graphLpCompressionExp_mem_Icc (by simp) G hG

/-- For any finitely generated group $\Gamma$ and finite symmetric generating set
`IsCayleyGenSet S`, `groupL1CompressionExp Γ` equals `Metric.lpCompressionExponent 1` for the word
metric of $\{1\} \cup S$. -/
theorem IsCayleyGenSet.groupL1CompressionExp_eq_lpCompressionExponent {Γ : Type u} [Group Γ]
    [Group.FG Γ] {S : Set Γ} (hS : IsCayleyGenSet S) :
    groupL1CompressionExp Γ = @Metric.lpCompressionExponent 1 _ Γ
      hS.isFiniteSymmGenSet_insert_one.wordMetricSpace.toPseudoMetricSpace := by
  let _ : (SimpleGraph.mulCayley S).LocallyFinite := hS.locallyFinite_mulCayley
  rw [hS.groupL1CompressionExp_eq_graphL1CompressionExp,
    graphL1CompressionExp_eq_lpCompressionExponent (SimpleGraph.mulCayley S)
      hS.connected_mulCayley, hS.mulCayley_metricSpace_eq]

/-- The $L^1$-compression exponent of any finitely generated group lies in $[0, 1]$. -/
theorem groupL1CompressionExp_mem_Icc (Γ : Type u) [Group Γ] [Group.FG Γ] :
    groupL1CompressionExp Γ ∈ Set.Icc (0 : ℝ) 1 := by
  have hS := IsCayleyGenSet.of_isFiniteSymmGenSet
    (Classical.choose_spec (Group.exists_isFiniteSymmGenSet Γ))
  rw [hS.groupL1CompressionExp_eq_graphL1CompressionExp]
  exact graphL1CompressionExp_mem_Icc _ _

/-- Every locally finite simplicial tree achieves `HasLpCompressionExp` at exponent $1$ (and hence
at every $\alpha \in [0, 1]$) for $p = 1$. -/
theorem hasLpCompressionExp_one_of_isTree {V : Type u} {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    @HasLpCompressionExp 1 _ V hT.connected.metricSpace.toPseudoMetricSpace α := by
  have _ : Countable V := hT.connected.countable_of_locallyFinite
  let _ : PseudoMetricSpace V := hT.connected.metricSpace.toPseudoMetricSpace
  exact hasLpCompressionExp_of_hasLpCompressionWith (by simp) hT.connected hα.2
    (hT.admitsLpEmbedding_one.hasLpCompressionWith_one.anti hα.1 hα.2)

/-- Every locally finite simplicial tree has $L^1$-compression exponent equal to $1$. -/
theorem graphL1CompressionExp_eq_one_of_isTree {V : Type u} {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) : graphL1CompressionExp T hT.connected = 1 := by
  have _ : Countable V := hT.connected.countable_of_locallyFinite
  rw [graphL1CompressionExp_eq_lpCompressionExponent T hT.connected]
  have h1 := hT.lpCompressionExponent_eq_one (q := 1) le_rfl
  simpa only [ENNReal.ofReal_one] using h1

/-- Every locally finite simplicial tree has $L^q$-compression exponent equal to $1$ for every
real exponent $q \ge 1$. -/
theorem graphLpCompressionExp_eq_one_of_isTree {V : Type u} {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {q : ℝ} (hq : 1 ≤ q) :
    let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
    graphLpCompressionExp (ENNReal.ofReal q) T hT.connected = 1 := by
  intro _
  have _ : Countable V := hT.connected.countable_of_locallyFinite
  rw [graphLpCompressionExp_eq_lpCompressionExponent ENNReal.ofReal_ne_top T hT.connected]
  exact hT.lpCompressionExponent_eq_one hq

end EquivalencesAndEvaluations

end Papers.arxiv_2406_04222
