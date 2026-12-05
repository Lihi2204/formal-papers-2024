module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2411_09086.PiecewiseBV

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# BV Jump Extraction and Oscillation Partitions

Interior jump-threshold extraction, one-sided limit variation bounds, endpoint-plus-interior
and midpoint-normalized total-variation splits, refined small-oscillation BV partitions, and
local integrability on bounded intervals from Section 5 of Manas Bhatnagar and Robin Young,
*Weak\* solutions III: A convergent front tracking scheme* (`arXiv:2411.09086`), formalized on
Banach spaces under standard Lean axioms.

## Main declarations

* `largeJumpSet`, `largeJumpSet_def`, `tendsto_rightLim_of_boundedVariationOn`,
  `tendsto_leftLim_of_boundedVariationOn`, `norm_leftLim_sub_rightLim_le_eVariationOn_Ioo`,
  `norm_sub_rightLim_le_eVariationOn_Ioo`, `finite_largeJumpSet`,
  `eVariationOn_Icc_eq_Ioo_add_endpoints`, `eVariationOn_Ioo_split`,
  `eVariationOn_Ioo_partition_sum`, `exists_bv_small_oscillation_partition`,
  `exists_bv_oscillation_partition`, `integrableOn_Icc_of_boundedVariationOn`.

## Source correspondence

* BV jump extraction and oscillation partition (`\eqref{BV0}`): `largeJumpSet`,
  `finite_largeJumpSet`, `exists_bv_small_oscillation_partition`,
  `exists_bv_oscillation_partition`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_09086

open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal

/-! ### 1. BV Jump Extraction and Oscillation Partitions -/

section BVJumpAndPartition

variable {E : Type*} [NormedAddCommGroup E]

/-- Interior discontinuity set $\{x \in (a, b) \mid \varepsilon_d \le \lVert u_0(x^+) - u_0(x^-)
\rVert\}$ exceeding jump threshold $\varepsilon_d$. -/
def largeJumpSet (u₀ : ℝ → E) (a b εd : ℝ) : Set ℝ :=
  {x ∈ Ioo a b | εd ≤ ‖Function.rightLim u₀ x - Function.leftLim u₀ x‖}

theorem largeJumpSet_def (u₀ : ℝ → E) (a b εd : ℝ) :
    largeJumpSet u₀ a b εd =
      {x ∈ Ioo a b | εd ≤ ‖Function.rightLim u₀ x - Function.leftLim u₀ x‖} := by
  rw [largeJumpSet]

section CompleteBV

variable [CompleteSpace E]

/-- One-sided right limit convergence at any `x ∈ [a, b)` for `BoundedVariationOn u₀ (Icc a b)`. -/
theorem tendsto_rightLim_of_boundedVariationOn {u₀ : ℝ → E} {a b x : ℝ}
    (hbv : BoundedVariationOn u₀ (Icc a b)) (hx : x ∈ Ico a b) :
    Tendsto u₀ (𝓝[>] x) (𝓝 (Function.rightLim u₀ x)) := by
  obtain ⟨l, hl⟩ := hbv.exists_tendsto_right x
  have hmem : Icc a b ∩ Ioi x ∈ 𝓝[>] x :=
    Filter.mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2)))
      fun _ hy ↦ ⟨⟨hx.1.trans hy.1.le, hy.2.le⟩, hy.1⟩
  have ht := hl.mono_left (nhdsWithin_le_iff.mpr hmem)
  rwa [rightLim_eq_of_tendsto ht]

/-- One-sided left limit convergence at any `x ∈ (a, b]` for `BoundedVariationOn u₀ (Icc a b)`. -/
theorem tendsto_leftLim_of_boundedVariationOn {u₀ : ℝ → E} {a b x : ℝ}
    (hbv : BoundedVariationOn u₀ (Icc a b)) (hx : x ∈ Ioc a b) :
    Tendsto u₀ (𝓝[<] x) (𝓝 (Function.leftLim u₀ x)) := by
  obtain ⟨l, hl⟩ := hbv.exists_tendsto_left x
  have hmem : Icc a b ∩ Iio x ∈ 𝓝[<] x :=
    Filter.mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx.1)))
      fun _ hy ↦ ⟨⟨hy.2.le, hy.1.le.trans hx.2⟩, hy.1⟩
  have ht := hl.mono_left (nhdsWithin_le_iff.mpr hmem)
  rwa [leftLim_eq_of_tendsto ht]

private lemma seq_Ioo_tendsto_right {c d : ℝ} (hcd : c < d) :
    let seqL : ℕ → ℝ := fun n ↦ c + (d - c) / ((n : ℝ) + 3)
    (∀ n, seqL n ∈ Ioo c d) ∧ Tendsto seqL atTop (𝓝[>] c) := by
  intro seqL
  have h1 : ∀ n : ℕ, (1 : ℝ) < (n : ℝ) + 3 :=
    fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hmem : ∀ n, seqL n ∈ Ioo c d := fun n ↦
    ⟨by dsimp [seqL]; linarith [div_pos (sub_pos.mpr hcd) (by positivity : (0 : ℝ) < n + 3)],
     by dsimp [seqL]; linarith [div_lt_self (sub_pos.mpr hcd) (h1 n)]⟩
  have h0 : Tendsto (fun n : ℕ ↦ (d - c) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop)
  exact ⟨hmem, tendsto_nhdsWithin_iff.mpr ⟨by simpa using h0.const_add c,
    Eventually.of_forall fun n ↦ (hmem n).1⟩⟩

/-- One-sided difference `‖u₀(d⁻) - u₀(c⁺)‖ₑ` is bounded by `eVariationOn u₀ (Ioo c d)`. -/
theorem norm_leftLim_sub_rightLim_le_eVariationOn_Ioo {u₀ : ℝ → E} {a b c d : ℝ}
    (hbv : BoundedVariationOn u₀ (Icc a b)) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    ‖Function.leftLim u₀ d - Function.rightLim u₀ c‖ₑ ≤ eVariationOn u₀ (Ioo c d) := by
  obtain ⟨hseqL_mem, htL⟩ := seq_Ioo_tendsto_right hcd
  let seqR : ℕ → ℝ := fun n ↦ d - (d - c) / ((n : ℝ) + 3)
  have h1 : ∀ n : ℕ, (1 : ℝ) < (n : ℝ) + 3 :=
    fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hseqR_mem : ∀ n, seqR n ∈ Ioo c d := fun n ↦
    ⟨by dsimp [seqR]; linarith [div_lt_self (sub_pos.mpr hcd) (h1 n)],
     by dsimp [seqR]; linarith [div_pos (sub_pos.mpr hcd) (by positivity : (0 : ℝ) < n + 3)]⟩
  have h0 : Tendsto (fun n : ℕ ↦ (d - c) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop)
  have htR : Tendsto seqR atTop (𝓝[<] d) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using tendsto_const_nhds.sub h0, Eventually.of_forall fun n ↦ (hseqR_mem n).2⟩
  have huL := (tendsto_rightLim_of_boundedVariationOn hbv ⟨hac, hcd.trans_le hdb⟩).comp htL
  have huR := (tendsto_leftLim_of_boundedVariationOn hbv ⟨hac.trans_lt hcd, hdb⟩).comp htR
  rw [← eDist_eq_eNorm_sub]
  exact le_of_tendsto (huR.edist huL) (Eventually.of_forall fun n ↦
    eVariationOn.edist_le u₀ (hseqR_mem n) (hseqL_mem n))

/-- Distance `‖u₀ y - u₀(c⁺)‖ₑ` for `y ∈ (c, d)` is bounded by `eVariationOn u₀ (Ioo c d)`. -/
theorem norm_sub_rightLim_le_eVariationOn_Ioo {u₀ : ℝ → E} {a b c d y : ℝ}
    (hbv : BoundedVariationOn u₀ (Icc a b)) (hac : a ≤ c) (hdb : d ≤ b) (hy : y ∈ Ioo c d) :
    ‖u₀ y - Function.rightLim u₀ c‖ₑ ≤ eVariationOn u₀ (Ioo c d) := by
  have hcd := hy.1.trans hy.2
  obtain ⟨hseqL_mem, htL⟩ := seq_Ioo_tendsto_right hcd
  have huL := (tendsto_rightLim_of_boundedVariationOn hbv ⟨hac, hcd.trans_le hdb⟩).comp htL
  rw [← eDist_eq_eNorm_sub]
  exact le_of_tendsto (tendsto_const_nhds.edist huL)
    (Eventually.of_forall fun n ↦ eVariationOn.edist_le u₀ hy (hseqL_mem n))

omit [CompleteSpace E] in
theorem sum_eVariationOn_Icc_le (u₀ : ℝ → E) : ∀ {n : ℕ} (a b : ℝ)
    (l r : Fin n → ℝ), (∀ i, a ≤ l i ∧ l i < r i ∧ r i ≤ b) →
    (∀ i j : Fin n, i < j → r i ≤ l j) →
    ∑ i : Fin n, eVariationOn u₀ (Icc (l i) (r i)) ≤ eVariationOn u₀ (Icc a b)
  | 0, _, _, _, _, _, _ => by simp
  | n + 1, a, b, l, r, hlr, hsep => by
    have hab0 : a ≤ r 0 := (hlr 0).1.trans (hlr 0).2.1.le
    have ih := sum_eVariationOn_Icc_le u₀ (r 0) b (fun i : Fin n ↦ l i.succ)
      (fun i : Fin n ↦ r i.succ)
      (fun i ↦ ⟨hsep 0 i.succ (Fin.succ_pos i), (hlr i.succ).2.1, (hlr i.succ).2.2⟩)
      (fun i j hij ↦ hsep i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))
    have hadd := eVariationOn.Icc_add_Icc u₀ (s := Icc a b) hab0 (hlr 0).2.2
      ⟨hab0, (hlr 0).2.2⟩
    rw [inter_eq_right.mpr (Icc_subset_Icc le_rfl (hlr 0).2.2),
      inter_eq_right.mpr (Icc_subset_Icc hab0 le_rfl), inter_self] at hadd
    rw [Fin.sum_univ_succ, ← hadd]
    exact add_le_add (eVariationOn.mono u₀ (Icc_subset_Icc (hlr 0).1 le_rfl)) ih

/-- Finiteness of `largeJumpSet u₀ a b εd` for any `u₀ ∈ BV([a, b])` and `εd > 0`. -/
theorem finite_largeJumpSet {u₀ : ℝ → E} {a b εd : ℝ} (hbv : BoundedVariationOn u₀ (Icc a b))
    (hε : 0 < εd) : (largeJumpSet u₀ a b εd).Finite := by
  by_contra hinf
  have hinf' : (largeJumpSet u₀ a b εd).Infinite := hinf
  let V := (eVariationOn u₀ (Icc a b)).toReal
  let M := ⌈2 * V / εd⌉₊ + 1
  obtain ⟨F, hF_sub, hF_card⟩ := hinf'.exists_subset_card_eq M
  let c : Fin M → ℝ := F.orderEmbOfFin hF_card
  have hc_mem : ∀ i : Fin M, c i ∈ largeJumpSet u₀ a b εd :=
    fun i ↦ hF_sub (F.orderEmbOfFin_mem hF_card i)
  have hc_mono : StrictMono c := (F.orderEmbOfFin hF_card).strictMono
  let lo : Fin M → ℝ := fun i ↦
    if h : i.val = 0 then a else (c ⟨i.val - 1, by omega⟩ + c i) / 2
  let hi : Fin M → ℝ := fun i ↦
    if h : i.val + 1 = M then b else (c i + c ⟨i.val + 1, by omega⟩) / 2
  have hlo_lt : ∀ i : Fin M, lo i < c i := fun i ↦ by
    dsimp only [lo]; split_ifs with h
    · exact (hc_mem i).1.1
    · linarith [hc_mono (Fin.lt_def.mpr (by dsimp; omega) : ⟨i.val - 1, by omega⟩ < i)]
  have hhi_lt : ∀ i : Fin M, c i < hi i := fun i ↦ by
    dsimp only [hi]; split_ifs with h
    · exact (hc_mem i).1.2
    · linarith [hc_mono (Fin.lt_def.mpr (by dsimp; omega) : i < ⟨i.val + 1, by omega⟩)]
  have hlo_ge : ∀ i, a ≤ lo i := fun i ↦ by
    dsimp only [lo]; split_ifs with h
    · exact le_rfl
    · linarith [(hc_mem ⟨i.val - 1, by omega⟩).1.1, (hc_mem i).1.1]
  have hhi_le : ∀ i, hi i ≤ b := fun i ↦ by
    dsimp only [hi]; split_ifs with h
    · exact le_rfl
    · linarith [(hc_mem i).1.2, (hc_mem ⟨i.val + 1, by omega⟩).1.2]
  have hsep : ∀ i j : Fin M, i < j → hi i ≤ lo j := fun i j hij ↦ by
    have hij' : i.val < j.val := hij
    have hi_ne : i.val + 1 ≠ M := by have := j.isLt; omega
    have hj_ne : j.val ≠ 0 := by omega
    simp only [hi, lo, hi_ne, hj_ne, ↓reduceDIte]
    have h1 := hc_mono.monotone (Fin.le_def.mpr (by dsimp; omega) : i ≤ ⟨j.val - 1, by omega⟩)
    have h2 := hc_mono.monotone (Fin.le_def.mpr (by dsimp; omega) : ⟨i.val + 1, by omega⟩ ≤ j)
    linarith
  have hpickL : ∀ i : Fin M, ∃ l ∈ Ioo (lo i) (c i),
      ‖u₀ l - Function.leftLim u₀ (c i)‖ < εd / 4 := fun i ↦
    ((tendsto_leftLim_of_boundedVariationOn hbv ⟨(hc_mem i).1.1, (hc_mem i).1.2.le⟩).eventually
      (Metric.ball_mem_nhds _ (by positivity : 0 < εd / 4)) |>.and
      (Ioo_mem_nhdsLT (hlo_lt i))).exists.elim fun l ⟨h1, h2⟩ ↦
      ⟨l, h2, by simpa [Metric.mem_ball, dist_eq_norm] using h1⟩
  have hpickR : ∀ i : Fin M, ∃ r ∈ Ioo (c i) (hi i),
      ‖u₀ r - Function.rightLim u₀ (c i)‖ < εd / 4 := fun i ↦
    ((tendsto_rightLim_of_boundedVariationOn hbv ⟨(hc_mem i).1.1.le, (hc_mem i).1.2⟩).eventually
      (Metric.ball_mem_nhds _ (by positivity : 0 < εd / 4)) |>.and
      (Ioo_mem_nhdsGT (hhi_lt i))).exists.elim fun r ⟨h1, h2⟩ ↦
      ⟨r, h2, by simpa [Metric.mem_ball, dist_eq_norm] using h1⟩
  choose l hl_mem hl_bd using hpickL
  choose r hr_mem hr_bd using hpickR
  have hjump : ∀ i : Fin M, ENNReal.ofReal (εd / 2) ≤ eVariationOn u₀ (Icc (l i) (r i)) :=
    fun i ↦ by
      have htri : ‖Function.rightLim u₀ (c i) - Function.leftLim u₀ (c i)‖ ≤
          ‖u₀ (r i) - Function.rightLim u₀ (c i)‖ + ‖u₀ (r i) - u₀ (l i)‖ +
            ‖u₀ (l i) - Function.leftLim u₀ (c i)‖ := by
        calc ‖Function.rightLim u₀ (c i) - Function.leftLim u₀ (c i)‖
            = ‖(Function.rightLim u₀ (c i) - u₀ (r i)) + (u₀ (r i) - u₀ (l i)) +
                (u₀ (l i) - Function.leftLim u₀ (c i))‖ := by congr 1; abel
          _ ≤ ‖(Function.rightLim u₀ (c i) - u₀ (r i)) + (u₀ (r i) - u₀ (l i))‖ +
                ‖u₀ (l i) - Function.leftLim u₀ (c i)‖ := norm_add_le _ _
          _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
          _ = _ := by rw [norm_sub_rev (Function.rightLim u₀ (c i))]
      have hge : εd / 2 ≤ ‖u₀ (r i) - u₀ (l i)‖ := by linarith [(hc_mem i).2, hl_bd i, hr_bd i]
      refine (ENNReal.ofReal_le_ofReal hge).trans ?_
      rw [ofReal_norm, ← eDist_eq_eNorm_sub]
      exact eVariationOn.edist_le u₀ ⟨(hl_mem i).2.le.trans (hr_mem i).1.le, le_rfl⟩
        ⟨le_rfl, (hl_mem i).2.le.trans (hr_mem i).1.le⟩
  have hsum := (Finset.sum_le_sum fun i _ ↦ hjump i).trans <|
    sum_eVariationOn_Icc_le u₀ a b l r
      (fun i ↦ ⟨(hlo_ge i).trans (hl_mem i).1.le, (hl_mem i).2.trans (hr_mem i).1,
        (hr_mem i).2.le.trans (hhi_le i)⟩)
      (fun i j hij ↦ (hr_mem i).2.le.trans ((hsep i j hij).trans (hl_mem j).1.le))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)] at hsum
  have hreal : (M : ℝ) * (εd / 2) ≤ V := (ENNReal.ofReal_le_iff_le_toReal hbv).mp hsum
  have hlt_M : 2 * V / εd < (M : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil _) (by dsimp [M]; push_cast; linarith)
  have hcontra := mul_lt_mul_of_pos_right hlt_M (by positivity : 0 < εd / 2)
  rw [show 2 * V / εd * (εd / 2) = V by field_simp] at hcontra
  linarith

/-- Endpoint-plus-interior decomposition of `eVariationOn u₀ (Icc a b)` for `a < b`. -/
theorem eVariationOn_Icc_eq_Ioo_add_endpoints {u₀ : ℝ → E} {a b : ℝ} (hab : a < b)
    (hbv : BoundedVariationOn u₀ (Icc a b)) :
    eVariationOn u₀ (Icc a b) =
      ‖Function.rightLim u₀ a - u₀ a‖ₑ + eVariationOn u₀ (Ioo a b) +
        ‖u₀ b - Function.leftLim u₀ b‖ₑ := by
  have hmemR : Icc a b ∩ Ioi a = Ioc a b := by ext y; simp; grind
  have hmemL : Ioc a b ∩ Iio b = Ioo a b := by ext y; simp; grind
  have hnhdsR : 𝓝[Icc a b ∩ Ioi a] a = 𝓝[>] a := by
    rw [show Icc a b ∩ Ioi a = Iic b ∩ Ioi a by ext y; simp; grind]
    exact nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds
      (mem_of_superset (Iio_mem_nhds hab) Iio_subset_Iic_self))
  have hnhdsL : 𝓝[Ioc a b ∩ Iio b] b = 𝓝[<] b := by
    rw [show Ioc a b ∩ Iio b = Ioi a ∩ Iio b by ext y; simp; grind]
    exact nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hab))
  have hnbR : (𝓝[Icc a b ∩ Ioi a] a).NeBot := by rw [hnhdsR]; infer_instance
  have hnbL : (𝓝[Ioc a b ∩ Iio b] b).NeBot := by rw [hnhdsL]; infer_instance
  have eq1 := eVariationOn.eVariationOn_on_inter_Ici_eq_Ioi_add_edist hnbR (left_mem_Icc.mpr hab.le)
    (hnhdsR ▸ tendsto_rightLim_of_boundedVariationOn hbv ⟨le_rfl, hab⟩)
  have eq2 := eVariationOn.eVariationOn_on_inter_Iic_eq_Iio_add_edist hnbL ⟨hab, le_rfl⟩
    (hnhdsL ▸ tendsto_leftLim_of_boundedVariationOn hbv ⟨hab, le_rfl⟩)
  rw [show Icc a b ∩ Ici a = Icc a b by ext y; simp; grind, hmemR] at eq1
  rw [show Ioc a b ∩ Iic b = Ioc a b by ext y; simp, hmemL] at eq2
  rw [eq1, eq2, edist_comm (u₀ a), eDist_eq_eNorm_sub, eDist_eq_eNorm_sub]; abel

section MidpointPartition

variable [NormedSpace ℝ E]

/-- Midpoint-normalized interior split of `eVariationOn u₀ (Ioo a b)` at `x ∈ (a, b)`. -/
theorem eVariationOn_Ioo_split {u₀ : ℝ → E} {a b x : ℝ} (hbv : BoundedVariationOn u₀ (Icc a b))
    (hx : x ∈ Ioo a b) (hmid : u₀ x = bvMidpoint u₀ x) :
    eVariationOn u₀ (Ioo a b) =
      eVariationOn u₀ (Ioo a x) + ‖Function.rightLim u₀ x - Function.leftLim u₀ x‖ₑ +
        eVariationOn u₀ (Ioo x b) := by
  have hun : Ioo a b = Ioc a x ∪ Ico x b := by ext y; simp; grind
  have huni := eVariationOn.union u₀ (s := Ioc a x) (t := Ico x b)
    ⟨⟨hx.1, le_rfl⟩, fun _ h ↦ h.2⟩ ⟨⟨le_rfl, hx.2⟩, fun _ h ↦ h.1⟩
  rw [← hun] at huni
  have heqL : Ioc a x ∩ Iio x = Ioo a x := by ext y; simp; grind
  have heqR : Ico x b ∩ Ioi x = Ioo x b := by ext y; simp; grind
  have hnhL : 𝓝[Ioc a x ∩ Iio x] x = 𝓝[<] x := by
    rw [show Ioc a x ∩ Iio x = Ioi a ∩ Iio x by ext y; simp; grind]
    exact nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx.1))
  have hnhR : 𝓝[Ico x b ∩ Ioi x] x = 𝓝[>] x := by
    rw [show Ico x b ∩ Ioi x = Iio b ∩ Ioi x by ext y; simp; grind]
    exact nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2))
  have hnbL : (𝓝[Ioc a x ∩ Iio x] x).NeBot := by rw [hnhL]; infer_instance
  have hnbR : (𝓝[Ico x b ∩ Ioi x] x).NeBot := by rw [hnhR]; infer_instance
  have s1 := eVariationOn.eVariationOn_on_inter_Iic_eq_Iio_add_edist hnbL ⟨hx.1, le_rfl⟩
    (hnhL ▸ tendsto_leftLim_of_boundedVariationOn hbv ⟨hx.1, hx.2.le⟩)
  have s2 := eVariationOn.eVariationOn_on_inter_Ici_eq_Ioi_add_edist hnbR ⟨le_rfl, hx.2⟩
    (hnhR ▸ tendsto_rightLim_of_boundedVariationOn hbv ⟨hx.1.le, hx.2⟩)
  rw [show Ioc a x ∩ Iic x = Ioc a x by ext y; simp, heqL] at s1
  rw [show Ico x b ∩ Ici x = Ico x b by ext y; simp, heqR] at s2
  have hhalf : ‖(2 : ℝ)⁻¹‖ₑ = (2 : ℝ≥0∞)⁻¹ := by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (by norm_num),
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have hjump : edist (u₀ x) (Function.leftLim u₀ x) + edist (u₀ x) (Function.rightLim u₀ x) =
      ‖Function.rightLim u₀ x - Function.leftLim u₀ x‖ₑ := by
    have hd1 : u₀ x - Function.leftLim u₀ x =
        (2 : ℝ)⁻¹ • (Function.rightLim u₀ x - Function.leftLim u₀ x) := by
      rw [hmid, bvMidpoint_def]; module
    have hd2 : u₀ x - Function.rightLim u₀ x =
        (-(2 : ℝ)⁻¹) • (Function.rightLim u₀ x - Function.leftLim u₀ x) := by
      rw [hmid, bvMidpoint_def]; module
    rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, hd1, hd2, eNorm_smul, eNorm_smul, hhalf,
      eNorm_neg, hhalf, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  rw [huni, s1, s2, ← hjump]; abel

/-- Exact partition sum identity for `eVariationOn u₀ (Ioo a b)` under midpoint normalization on
`(a, b)`. -/
theorem eVariationOn_Ioo_partition_sum {u₀ : ℝ → E} {a b : ℝ}
    (hbv : BoundedVariationOn u₀ (Icc a b)) {m : ℕ} (hm : 1 ≤ m) (x : Fin (m + 1) → ℝ)
    (hx_mono : StrictMono x) (hxa : x 0 = a) (hxb : x (Fin.last m) = b)
    (hmid : ∀ z ∈ Ioo a b, u₀ z = bvMidpoint u₀ z) :
    eVariationOn u₀ (Ioo a b) =
      (∑ j : Fin m, eVariationOn u₀ (Ioo (x j.castSucc) (x j.succ))) +
        ∑ j : Fin (m - 1),
          ‖Function.rightLim u₀ (x ⟨j.val + 1, by omega⟩) -
            Function.leftLim u₀ (x ⟨j.val + 1, by omega⟩)‖ₑ := by
  induction m generalizing a with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      change eVariationOn u₀ (Ioo a b) =
        (∑ j : Fin 1, eVariationOn u₀ (Ioo (x j.castSucc) (x j.succ))) +
          ∑ j : Fin 0, ‖Function.rightLim u₀ (x ⟨j.val + 1, by omega⟩) -
            Function.leftLim u₀ (x ⟨j.val + 1, by omega⟩)‖ₑ
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.sum_univ_one]
      have h0 : (0 : Fin 1).castSucc = 0 := rfl
      have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
      rw [h0, h1, hxa, hxb]
    | succ k =>
      let x' : Fin (k + 2) → ℝ := fun i ↦ x i.succ
      have hx'_mono : StrictMono x' := fun i j hij ↦ hx_mono (Fin.succ_lt_succ_iff.mpr hij)
      have hx1_mem : x 1 ∈ Ioo a b := by
        rw [← hxa, ← hxb]
        exact ⟨hx_mono (Fin.lt_def.mpr (by simp)), hx_mono (Fin.lt_def.mpr (by simp))⟩
      have hih := ih (hbv.mono (Icc_subset_Icc hx1_mem.1.le le_rfl)) (by omega) x' hx'_mono rfl hxb
        fun z hz ↦ hmid z ⟨hx1_mem.1.trans hz.1, hz.2⟩
      rw [eVariationOn_Ioo_split hbv hx1_mem (hmid _ hx1_mem), hih, ← hxa]
      have hsum1 : ∑ j : Fin (k + 2), eVariationOn u₀ (Ioo (x j.castSucc) (x j.succ)) =
          eVariationOn u₀ (Ioo (x 0) (x 1)) +
            ∑ j : Fin (k + 1), eVariationOn u₀ (Ioo (x' j.castSucc) (x' j.succ)) := by
        rw [Fin.sum_univ_succ]; rfl
      have hsum2 : ∑ j : Fin (k + 2 - 1),
            ‖Function.rightLim u₀ (x ⟨j.val + 1, by omega⟩) -
              Function.leftLim u₀ (x ⟨j.val + 1, by omega⟩)‖ₑ =
          ‖Function.rightLim u₀ (x 1) - Function.leftLim u₀ (x 1)‖ₑ +
            ∑ j : Fin (k + 1 - 1),
              ‖Function.rightLim u₀ (x' ⟨j.val + 1, by omega⟩) -
                Function.leftLim u₀ (x' ⟨j.val + 1, by omega⟩)‖ₑ := by
        change ∑ j : Fin (k + 1), _ = _ + ∑ j : Fin k, _
        rw [Fin.sum_univ_succ]; rfl
      rw [hsum1, hsum2]; abel

end MidpointPartition

omit [CompleteSpace E] in
/-- Existence of a finite partition of `[a, b]` containing a given finite set `S₀ ⊆ (a, b)` such
that every open subinterval `(x_j, x_{j+1})` has oscillation
`eVariationOn u₀ (Ioo x_j x_{j+1}) ≤ η`. -/
theorem exists_bv_small_oscillation_partition {u₀ : ℝ → E} {a b η : ℝ} (hab : a < b)
    (hbv : BoundedVariationOn u₀ (Icc a b)) {S₀ : Set ℝ} (hS : S₀.Finite) (hSsub : S₀ ⊆ Ioo a b)
    (hη : 0 < η) :
    ∃ (m : ℕ) (x : Fin (m + 1) → ℝ),
      1 ≤ m ∧ StrictMono x ∧ x 0 = a ∧ x (Fin.last m) = b ∧ S₀ ⊆ Set.range x ∧
      ∀ j : Fin m, eVariationOn u₀ (Ioo (x j.castSucc) (x j.succ)) ≤ ENNReal.ofReal η := by
  classical
  have hcov : ∀ z ∈ Icc a b, ∃ l r : ℝ, z ∈ Ioo l r ∧
      eVariationOn u₀ (Ioo (max a l) z) ≤ ENNReal.ofReal η ∧
      eVariationOn u₀ (Ioo z (min b r)) ≤ ENNReal.ofReal η := fun z hz ↦ by
    have hL : ∃ l < z, eVariationOn u₀ (Ioo (max a l) z) ≤ ENNReal.ofReal η := by
      rcases eq_or_lt_of_le hz.1 with haz | haz
      · refine ⟨z - 1, by linarith, ?_⟩
        rw [← haz, max_eq_left (by linarith), Ioo_self,
          eVariationOn.subsingleton _ subsingleton_empty]
        exact bot_le
      · obtain ⟨δ, hδ, hU⟩ := Metric.mem_nhdsWithin_iff.mp <|
          (hbv.tendsto_eVariationOn_Ico_zero z).eventually
            (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη))
        let l := max ((a + z) / 2) (z - δ / 2)
        have hlt_z : l < z := max_lt (by linarith) (by linarith)
        have ha_lt_l : a < l := lt_max_of_lt_left (by linarith)
        have hl_ball : l ∈ Metric.ball z δ := Metric.mem_ball.mpr (by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [le_max_right ((a + z) / 2) (z - δ / 2)], by linarith⟩)
        refine ⟨l, hlt_z, ?_⟩
        rw [max_eq_right ha_lt_l.le]
        refine (eVariationOn.mono u₀ ?_).trans
          (le_of_lt (hU ⟨hl_ball, ⟨ha_lt_l.le, hlt_z.le.trans hz.2⟩⟩))
        exact fun _ hy ↦ ⟨⟨ha_lt_l.le.trans hy.1.le, hy.2.le.trans hz.2⟩, hy.1.le, hy.2⟩
    have hR : ∃ r > z, eVariationOn u₀ (Ioo z (min b r)) ≤ ENNReal.ofReal η := by
      rcases eq_or_lt_of_le hz.2 with hzb | hzb
      · refine ⟨z + 1, by linarith, ?_⟩
        rw [hzb, min_eq_left (by linarith), Ioo_self,
          eVariationOn.subsingleton _ subsingleton_empty]
        exact bot_le
      · obtain ⟨δ, hδ, hU⟩ := Metric.mem_nhdsWithin_iff.mp <|
          (hbv.tendsto_eVariationOn_Ioc_zero z).eventually
            (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη))
        let r := min ((z + b) / 2) (z + δ / 2)
        have hz_lt : z < r := lt_min (by linarith) (by linarith)
        have hr_lt_b : r < b := min_lt_of_left_lt (by linarith)
        have hr_ball : r ∈ Metric.ball z δ := Metric.mem_ball.mpr (by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith, by linarith [min_le_right ((z + b) / 2) (z + δ / 2)]⟩)
        refine ⟨r, hz_lt, ?_⟩
        rw [min_eq_right hr_lt_b.le]
        refine (eVariationOn.mono u₀ ?_).trans
          (le_of_lt (hU ⟨hr_ball, ⟨hz.1.trans hz_lt.le, hr_lt_b.le⟩⟩))
        exact fun _ hy ↦ ⟨⟨hz.1.trans hy.1.le, hy.2.le.trans hr_lt_b.le⟩, hy.1, hy.2.le⟩
    obtain ⟨l, hl, hl_bd⟩ := hL
    obtain ⟨r, hr, hr_bd⟩ := hR
    exact ⟨l, r, ⟨hl, hr⟩, hl_bd, hr_bd⟩
  choose l r hzr hl_bd hr_bd using fun z : Icc a b ↦ hcov z z.2
  obtain ⟨T, hT_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun z : Icc a b ↦ Ioo (l z) (r z)) (fun _ ↦ isOpen_Ioo)
    fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hzr ⟨z, hz⟩⟩
  let P : Finset ℝ := {a, b} ∪ hS.toFinset ∪ T.biUnion fun z ↦ {z.1, max a (l z), min b (r z)}
  have haP : a ∈ P := Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
  have hbP : b ∈ P := Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
  have hP_sub : ↑P ⊆ Icc a b := fun y hy ↦ by
    simp only [P, Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Finset.mem_coe,
      Finset.mem_biUnion, mem_union, mem_insert_iff, mem_singleton_iff, Finset.mem_insert,
      Finset.mem_singleton] at hy
    rcases hy with ((rfl | rfl) | hyS) | ⟨z, _, rfl | rfl | rfl⟩
    · exact left_mem_Icc.mpr hab.le
    · exact right_mem_Icc.mpr hab.le
    · exact Ioo_subset_Icc_self (hSsub (hS.mem_toFinset.mp hyS))
    · exact z.2
    · exact ⟨le_max_left _ _, max_le hab.le ((hzr z).1.le.trans z.2.2)⟩
    · exact ⟨le_min hab.le (z.2.1.trans (hzr z).2.le), min_le_left _ _⟩
  have hP_card : 2 ≤ P.card :=
    (Finset.card_pair hab.ne).symm.trans_le <| Finset.card_le_card fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
  obtain ⟨m, hm, hcard⟩ : ∃ m, 1 ≤ m ∧ P.card = m + 1 := ⟨P.card - 1, by omega, by omega⟩
  let iso := P.orderIsoOfFin hcard
  let x : Fin (m + 1) → ℝ := fun i ↦ (iso i).1
  have hx_mono : StrictMono x := fun i j hij ↦ iso.strictMono hij
  have hx_surj : ∀ {p : ℝ}, p ∈ P → ∃ i : Fin (m + 1), x i = p :=
    fun {p} hp ↦ ⟨iso.symm ⟨p, hp⟩, congrArg Subtype.val (iso.apply_symm_apply ⟨p, hp⟩)⟩
  have hxa : x 0 = a := le_antisymm (let ⟨i₀, hi₀⟩ := hx_surj haP
    hi₀ ▸ hx_mono.monotone (Fin.zero_le i₀)) (hP_sub (iso 0).2).1
  have hxb : x (Fin.last m) = b := le_antisymm (hP_sub (iso (Fin.last m)).2).2
    (let ⟨i₀, hi₀⟩ := hx_surj hbP; hi₀ ▸ hx_mono.monotone (Fin.le_last i₀))
  have hno_btwn : ∀ (j : Fin m) {p : ℝ}, p ∈ P → ¬(x j.castSucc < p ∧ p < x j.succ) := by
    intro j p hp ⟨hp1, hp2⟩; obtain ⟨i₀, hi₀⟩ := hx_surj hp
    rw [← hi₀] at hp1 hp2
    have h1 : j.val < i₀.val := hx_mono.lt_iff_lt.mp hp1
    have h2 : i₀.val < j.val + 1 := hx_mono.lt_iff_lt.mp hp2
    omega
  refine ⟨m, x, hm, hx_mono, hxa, hxb, fun s hs ↦
    hx_surj (Finset.mem_union_left _ (Finset.mem_union_right _ (hS.mem_toFinset.mpr hs))),
    fun j ↦ ?_⟩
  let mid := (x j.castSucc + x j.succ) / 2
  have hlt_j : x j.castSucc < x j.succ := hx_mono j.castSucc_lt_succ
  have hmid_icc : mid ∈ Icc a b :=
    ⟨(hP_sub (iso j.castSucc).2).1.trans (by dsimp [mid]; linarith),
     (by dsimp [mid]; linarith : mid ≤ x j.succ).trans (hP_sub (iso j.succ).2).2⟩
  obtain ⟨z, hzT, hmid_mem⟩ := mem_iUnion₂.mp (hT_cov hmid_icc)
  have hmem_bi : ∀ y ∈ ({z.1, max a (l z), min b (r z)} : Finset ℝ), y ∈ P :=
    fun y hy ↦ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, hzT, hy⟩)
  have hle_l : max a (l z) ≤ x j.castSucc := by
    by_contra hnot
    exact hno_btwn j (hmem_bi _ (by simp)) ⟨lt_of_not_ge hnot,
      max_lt ((hP_sub (iso j.castSucc).2).1.trans_lt hlt_j)
        (hmid_mem.1.trans (by dsimp [mid]; linarith))⟩
  have hle_r : x j.succ ≤ min b (r z) := by
    by_contra hnot
    exact hno_btwn j (hmem_bi _ (by simp)) ⟨lt_min (hlt_j.trans_le (hP_sub (iso j.succ).2).2)
      ((by dsimp [mid]; linarith : x j.castSucc < mid).trans hmid_mem.2), lt_of_not_ge hnot⟩
  rcases le_or_gt z.1 (x j.castSucc) with hzL | hzL
  · refine (eVariationOn.mono u₀ ?_).trans (hr_bd z)
    exact fun _ hy ↦ ⟨hzL.trans_lt hy.1, hy.2.trans_le hle_r⟩
  · have hzR : x j.succ ≤ z.1 := by
      by_contra hnot; exact hno_btwn j (hmem_bi _ (by simp)) ⟨hzL, lt_of_not_ge hnot⟩
    refine (eVariationOn.mono u₀ ?_).trans (hl_bd z)
    exact fun _ hy ↦ ⟨hle_l.trans_lt hy.1, hy.2.trans_le hzR⟩

theorem sum_Ico_sub_eq {E' : Type*} [AddCommGroup E'] (g : ℕ → E') {a b : ℕ} (hab : a ≤ b) :
    ∑ r ∈ Finset.Ico a b, (g (r + 1) - g r) = g b - g a := by
  induction b with
  | zero => simp [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (Nat.lt_succ_iff.mp hlt), ih (Nat.lt_succ_iff.mp hlt)]; abel

omit [CompleteSpace E] in
private lemma bv_sum_sub_le_partition [NormedSpace ℝ E] {u₀ : ℝ → E} {a b : ℝ}
    (hmid : ∀ z ∈ Ioo a b, u₀ z = bvMidpoint u₀ z) {m : ℕ} (x : Fin (m + 1) → ℝ)
    (hx_mono : StrictMono x) (hxa : x 0 = a) (hxb : x (Fin.last m) = b) {n : ℕ} (hn : 1 ≤ n)
    {p : ℕ → ℕ} (hp_bounds : ∀ i ≤ n, 0 < p i ∧ p i < m) (hp_lt : ∀ i < n, p i < p (i + 1)) :
    let xExt : ℕ → ℝ := fun r ↦ if hr : r ≤ m then x ⟨r, Nat.lt_succ_of_le hr⟩ else b
    let D : ℕ → ℝ := fun r ↦ ‖Function.leftLim u₀ (xExt (r + 1)) - Function.rightLim u₀ (xExt r)‖
    let J : ℕ → ℝ := fun r ↦ ‖Function.rightLim u₀ (xExt r) - Function.leftLim u₀ (xExt r)‖
    ∑ i ∈ Finset.range n, ‖u₀ (xExt (p (i + 1))) - u₀ (xExt (p i))‖ ≤
      (∑ r ∈ Finset.range m, D r) + ∑ r ∈ Finset.Ico 1 m, J r := by
  intro xExt D J
  have hxExt_mem : ∀ r, 0 < r → r < m → xExt r ∈ Ioo a b := fun r hr0 hrm ↦ by
    simp only [xExt, hrm.le, ↓reduceDIte]; rw [← hxa, ← hxb]
    exact ⟨hx_mono (Fin.lt_def.mpr hr0), hx_mono (Fin.lt_def.mpr hrm)⟩
  have hmid_norm : ∀ z ∈ Ioo a b,
      ‖u₀ z - Function.leftLim u₀ z‖ =
        (2 : ℝ)⁻¹ * ‖Function.rightLim u₀ z - Function.leftLim u₀ z‖ ∧
      ‖Function.rightLim u₀ z - u₀ z‖ =
        (2 : ℝ)⁻¹ * ‖Function.rightLim u₀ z - Function.leftLim u₀ z‖ := fun z hz ↦ by
    have h1 : u₀ z - Function.leftLim u₀ z =
        (2 : ℝ)⁻¹ • (Function.rightLim u₀ z - Function.leftLim u₀ z) := by
      rw [hmid z hz, bvMidpoint_def]; module
    have h2 : Function.rightLim u₀ z - u₀ z =
        (2 : ℝ)⁻¹ • (Function.rightLim u₀ z - Function.leftLim u₀ z) := by
      rw [hmid z hz, bvMidpoint_def]; module
    rw [h1, h2, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; exact ⟨rfl, rfl⟩
  have hp_le : ∀ {i j}, i ≤ j → j ≤ n → p i ≤ p j := fun {i j} hij hjn ↦ by
    have hd : ∀ d, i + d ≤ n → p i ≤ p (i + d) := fun d ↦ by
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih => intro h; exact (ih (by omega)).trans (hp_lt (i + d) (by omega)).le
    have := hd (j - i) (by omega); rwa [Nat.add_sub_cancel' hij] at this
  have hcons : ∀ k ≤ n, (∑ i ∈ Finset.range k, ∑ r ∈ Finset.Ico (p i) (p (i + 1)),
        ‖u₀ (xExt (r + 1)) - u₀ (xExt r)‖) =
      ∑ r ∈ Finset.Ico (p 0) (p k), ‖u₀ (xExt (r + 1)) - u₀ (xExt r)‖ := fun k ↦ by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; rw [Finset.sum_range_succ, ih (by omega),
        Finset.sum_Ico_consecutive _ (hp_le (Nat.zero_le k) (Nat.le_of_succ_le hk)) (hp_lt k hk).le]
  have hsum_tri : ∑ i ∈ Finset.range n, ‖u₀ (xExt (p (i + 1))) - u₀ (xExt (p i))‖ ≤
      ∑ r ∈ Finset.Ico (p 0) (p n), ‖u₀ (xExt (r + 1)) - u₀ (xExt r)‖ := by
    rw [← hcons n le_rfl]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [← sum_Ico_sub_eq (fun r ↦ u₀ (xExt r)) (hp_lt i (Finset.mem_range.mp hi)).le]
    exact norm_sum_le _ _
  have hstep : ∑ r ∈ Finset.Ico (p 0) (p n), ‖u₀ (xExt (r + 1)) - u₀ (xExt r)‖ ≤
      (∑ r ∈ Finset.Ico (p 0) (p n), D r) +
        (∑ r ∈ Finset.Ico (p 0) (p n), J r) + (2⁻¹ * J (p n) - 2⁻¹ * J (p 0)) := by
    have hterm : ∑ r ∈ Finset.Ico (p 0) (p n), ‖u₀ (xExt (r + 1)) - u₀ (xExt r)‖ ≤
        ∑ r ∈ Finset.Ico (p 0) (p n), (D r + J r + (2⁻¹ * J (r + 1) - 2⁻¹ * J r)) :=
      Finset.sum_le_sum fun r hr ↦ by
        have hr' := Finset.mem_Ico.mp hr
        have hm_r := (hmid_norm _ (hxExt_mem r ((hp_bounds 0 (by omega)).1.trans_le hr'.1)
          (hr'.2.trans (hp_bounds n le_rfl).2))).2
        have hm_r1 := (hmid_norm _ (hxExt_mem (r + 1) (by omega)
          ((Nat.succ_le_of_lt hr'.2).trans_lt (hp_bounds n le_rfl).2))).1
        have htri : ‖u₀ (xExt (r + 1)) - u₀ (xExt r)‖ ≤
            ‖u₀ (xExt (r + 1)) - Function.leftLim u₀ (xExt (r + 1))‖ + D r +
              ‖Function.rightLim u₀ (xExt r) - u₀ (xExt r)‖ := by
          calc ‖u₀ (xExt (r + 1)) - u₀ (xExt r)‖
              = ‖(u₀ (xExt (r + 1)) - Function.leftLim u₀ (xExt (r + 1))) +
                  (Function.leftLim u₀ (xExt (r + 1)) - Function.rightLim u₀ (xExt r)) +
                  (Function.rightLim u₀ (xExt r) - u₀ (xExt r))‖ := by congr 1; abel
            _ ≤ ‖(u₀ (xExt (r + 1)) - Function.leftLim u₀ (xExt (r + 1))) +
                  (Function.leftLim u₀ (xExt (r + 1)) - Function.rightLim u₀ (xExt r))‖ +
                  ‖Function.rightLim u₀ (xExt r) - u₀ (xExt r)‖ := norm_add_le _ _
            _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
        change ‖_‖ ≤ _ + ‖Function.rightLim u₀ (xExt r) - Function.leftLim u₀ (xExt r)‖ + _
        linarith
    refine hterm.trans_eq ?_
    simp_rw [Finset.sum_add_distrib,
      sum_Ico_sub_eq (fun r ↦ (2 : ℝ)⁻¹ * J r) (hp_le (Nat.zero_le n) le_rfl)]
  have hD_le : ∑ r ∈ Finset.Ico (p 0) (p n), D r ≤ ∑ r ∈ Finset.range m, D r :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun r hr ↦ Finset.mem_range.mpr ((Finset.mem_Ico.mp hr).2.trans (hp_bounds n le_rfl).2))
      fun _ _ _ ↦ norm_nonneg _
  have hJ_le : (∑ r ∈ Finset.Ico (p 0) (p n), J r) + J (p n) ≤ ∑ r ∈ Finset.Ico 1 m, J r := by
    rw [add_comm, ← Finset.sum_insert (by simp : p n ∉ Finset.Ico (p 0) (p n))]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ ?_) fun _ _ _ ↦ norm_nonneg _
    simp only [Finset.mem_insert, Finset.mem_Ico] at hr ⊢
    rcases hr with rfl | ⟨h1, h2⟩
    · exact hp_bounds n le_rfl
    · exact ⟨(hp_bounds 0 (by omega)).1.trans_le h1, h2.trans (hp_bounds n le_rfl).2⟩
  linarith [show 0 ≤ J (p 0) from norm_nonneg _, show 0 ≤ J (p n) from norm_nonneg _]

/-- Refines a BV oscillation partition to also satisfy the midpoint-normalized total-variation
approximation (`BV0`) within `η` on both `(a, b)` and `[a, b]`. -/
theorem exists_bv_oscillation_partition [NormedSpace ℝ E] {u₀ : ℝ → E} {a b η : ℝ} (hab : a < b)
    (hbv : BoundedVariationOn u₀ (Icc a b)) {S₀ : Set ℝ} (hS : S₀.Finite) (hSsub : S₀ ⊆ Ioo a b)
    (hmid : ∀ z ∈ Ioo a b, u₀ z = bvMidpoint u₀ z) (hη : 0 < η) :
    ∃ (m : ℕ) (x : Fin (m + 1) → ℝ),
      1 ≤ m ∧ StrictMono x ∧ x 0 = a ∧ x (Fin.last m) = b ∧ S₀ ⊆ Set.range x ∧
      (∀ j : Fin m, eVariationOn u₀ (Ioo (x j.castSucc) (x j.succ)) ≤ ENNReal.ofReal η) ∧
      0 ≤ (eVariationOn u₀ (Ioo a b)).toReal -
        ((∑ j : Fin m, ‖Function.leftLim u₀ (x j.succ) - Function.rightLim u₀ (x j.castSucc)‖) +
          ∑ j : Fin (m - 1),
            ‖Function.rightLim u₀ (x ⟨j.val + 1, by omega⟩) -
              Function.leftLim u₀ (x ⟨j.val + 1, by omega⟩)‖) ∧
      (eVariationOn u₀ (Ioo a b)).toReal -
        ((∑ j : Fin m, ‖Function.leftLim u₀ (x j.succ) - Function.rightLim u₀ (x j.castSucc)‖) +
          ∑ j : Fin (m - 1),
            ‖Function.rightLim u₀ (x ⟨j.val + 1, by omega⟩) -
              Function.leftLim u₀ (x ⟨j.val + 1, by omega⟩)‖) ≤ η ∧
      (eVariationOn u₀ (Icc a b)).toReal -
        (‖Function.rightLim u₀ a - u₀ a‖ + ‖u₀ b - Function.leftLim u₀ b‖ +
          (∑ j : Fin m, ‖Function.leftLim u₀ (x j.succ) - Function.rightLim u₀ (x j.castSucc)‖) +
          ∑ j : Fin (m - 1),
            ‖Function.rightLim u₀ (x ⟨j.val + 1, by omega⟩) -
              Function.leftLim u₀ (x ⟨j.val + 1, by omega⟩)‖) ≤ η := by
  classical
  have hbv_Ioo : BoundedVariationOn u₀ (Ioo a b) := hbv.mono Ioo_subset_Icc_self
  let V := (eVariationOn u₀ (Ioo a b)).toReal
  have hfin_Icc : ∀ {m : ℕ} (hm : 1 ≤ m) (x : Fin (m + 1) → ℝ) (hx_mono : StrictMono x)
      (hxa : x 0 = a) (hxb : x (Fin.last m) = b),
      (∑ j : Fin m, ‖Function.leftLim u₀ (x j.succ) - Function.rightLim u₀ (x j.castSucc)‖) +
        (∑ j : Fin (m - 1), ‖Function.rightLim u₀ (x ⟨j.val + 1, by omega⟩) -
          Function.leftLim u₀ (x ⟨j.val + 1, by omega⟩)‖) ≤ V := by
    intro m hm x hx_mono hxa hxb
    have hsplit := eVariationOn_Ioo_partition_sum hbv hm x hx_mono hxa hxb hmid
    have hsum_enorm : (∑ j : Fin m,
          ‖Function.leftLim u₀ (x j.succ) - Function.rightLim u₀ (x j.castSucc)‖ₑ) +
        ∑ j : Fin (m - 1), ‖Function.rightLim u₀ (x ⟨j.val + 1, by omega⟩) -
          Function.leftLim u₀ (x ⟨j.val + 1, by omega⟩)‖ₑ ≤ eVariationOn u₀ (Ioo a b) := by
      rw [hsplit]
      refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) le_rfl
      exact norm_leftLim_sub_rightLim_le_eVariationOn_Ioo hbv
        (hxa ▸ hx_mono.monotone (Fin.zero_le _)) (hx_mono j.castSucc_lt_succ)
        (hxb ▸ hx_mono.monotone (Fin.le_last _))
    have hreal := ENNReal.toReal_mono hbv_Ioo hsum_enorm
    rw [ENNReal.toReal_add (ENNReal.sum_lt_top.mpr fun _ _ ↦ eNorm_lt_top).ne
        (ENNReal.sum_lt_top.mpr fun _ _ ↦ eNorm_lt_top).ne,
      ENNReal.toReal_sum (fun _ _ ↦ eNorm_ne_top),
      ENNReal.toReal_sum (fun _ _ ↦ eNorm_ne_top)] at hreal
    simpa [toReal_eNorm, V] using hreal
  have hIcc_diff : (eVariationOn u₀ (Icc a b)).toReal =
      ‖Function.rightLim u₀ a - u₀ a‖ + ‖u₀ b - Function.leftLim u₀ b‖ + V := by
    have heq := congrArg ENNReal.toReal (eVariationOn_Icc_eq_Ioo_add_endpoints hab hbv)
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨eNorm_ne_top, hbv_Ioo⟩) eNorm_ne_top,
      ENNReal.toReal_add eNorm_ne_top hbv_Ioo, toReal_eNorm, toReal_eNorm] at heq
    linarith
  by_cases hV_small : V ≤ η / 2
  · obtain ⟨m, x, hm, hx_mono, hxa, hxb, hSx, hosc⟩ :=
      exists_bv_small_oscillation_partition hab hbv hS hSsub hη
    have hnonneg : 0 ≤ (∑ j : Fin m, ‖Function.leftLim u₀ (x j.succ) -
          Function.rightLim u₀ (x j.castSucc)‖) +
        ∑ j : Fin (m - 1), ‖Function.rightLim u₀ (x ⟨j.val + 1, by omega⟩) -
          Function.leftLim u₀ (x ⟨j.val + 1, by omega⟩)‖ :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    refine ⟨m, x, hm, hx_mono, hxa, hxb, hSx, hosc,
      by linarith [hfin_Icc hm x hx_mono hxa hxb], by linarith, ?_⟩
    rw [hIcc_diff]; linarith
  · have hV_gt : η / 2 < V := lt_of_not_ge hV_small
    have hlt_var : ENNReal.ofReal (V - η / 2) < eVariationOn u₀ (Ioo a b) := by
      rw [← ENNReal.ofReal_toReal hbv_Ioo]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    rw [eVariationOn.eVariationOn_eq_strictMonoOn] at hlt_var
    obtain ⟨⟨n, y, hy_mono, hy_mem⟩, hsum_gt⟩ := lt_iSup_iff.mp hlt_var
    have hn_pos : 1 ≤ n := by
      by_contra h0; have hn0 : n = 0 := by omega
      subst hn0; simp at hsum_gt
    let S₁ : Set ℝ := S₀ ∪ ↑((Finset.range (n + 1)).image y)
    have hS₁_sub : S₁ ⊆ Ioo a b := union_subset hSsub fun z hz ↦ by
      simp only [Finset.coe_image, Finset.mem_coe, mem_image, Finset.mem_range] at hz
      obtain ⟨i, hi, rfl⟩ := hz; exact hy_mem i (Nat.le_of_lt_succ hi)
    obtain ⟨m, x, hm, hx_mono, hxa, hxb, hSx, hosc⟩ :=
      exists_bv_small_oscillation_partition hab hbv (hS.union (Finset.finite_toSet _)) hS₁_sub hη
    have hy_in_x : ∀ i : ℕ, ∃ p : Fin (m + 1), i ≤ n → x p = y i := fun i ↦ by
      by_cases hi : i ≤ n
      · obtain ⟨q, hq⟩ := hSx (Or.inr (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩)))
        exact ⟨q, fun _ ↦ hq⟩
      · exact ⟨0, fun h ↦ absurd h hi⟩
    choose pFin hp_eq using hy_in_x
    let p : ℕ → ℕ := fun i ↦ (pFin i).val
    have hp_bounds : ∀ i ≤ n, 0 < p i ∧ p i < m := fun i hi ↦ by
      have hmem := hy_mem i hi; rw [← hp_eq i hi] at hmem
      exact ⟨hx_mono.lt_iff_lt.mp (hxa.symm ▸ hmem.1), hx_mono.lt_iff_lt.mp (hxb.symm ▸ hmem.2)⟩
    have hp_lt : ∀ i < n, p i < p (i + 1) := fun i hi ↦ hx_mono.lt_iff_lt.mp <| by
      change x (pFin i) < x (pFin (i + 1))
      rw [hp_eq i hi.le, hp_eq (i + 1) (Nat.succ_le_of_lt hi)]
      exact hy_mono hi.le (Nat.succ_le_of_lt hi) (Nat.lt_succ_self i)
    let xExt : ℕ → ℝ := fun r ↦ if hr : r ≤ m then x ⟨r, Nat.lt_succ_of_le hr⟩ else b
    have hbv_bd := bv_sum_sub_le_partition hmid x hx_mono hxa hxb hn_pos hp_bounds hp_lt
    have hsum_y_eq : ∑ i ∈ Finset.range n, ‖u₀ (y (i + 1)) - u₀ (y i)‖ =
        ∑ i ∈ Finset.range n, ‖u₀ (xExt (p (i + 1))) - u₀ (xExt (p i))‖ :=
      Finset.sum_congr rfl fun i hi ↦ by
        have h1 := (hp_bounds i (Finset.mem_range.mp hi).le).2.le
        have h2 := (hp_bounds (i + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).2.le
        simp only [xExt, h1, h2, ↓reduceDIte]
        rw [show (⟨p i, Nat.lt_succ_of_le h1⟩ : Fin (m + 1)) = pFin i from Fin.ext rfl,
          show (⟨p (i + 1), Nat.lt_succ_of_le h2⟩ : Fin (m + 1)) = pFin (i + 1) from Fin.ext rfl,
          hp_eq i (Finset.mem_range.mp hi).le,
          hp_eq (i + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hi))]
    have hD_eq : (∑ r ∈ Finset.range m,
          ‖Function.leftLim u₀ (xExt (r + 1)) - Function.rightLim u₀ (xExt r)‖) =
        ∑ j : Fin m, ‖Function.leftLim u₀ (x j.succ) - Function.rightLim u₀ (x j.castSucc)‖ := by
      rw [← Fin.sum_univ_eq_sum_range _ m]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [xExt, j.isLt.le, Nat.succ_le_of_lt j.isLt, ↓reduceDIte]; rfl
    have hJ_eq : (∑ r ∈ Finset.Ico 1 m,
          ‖Function.rightLim u₀ (xExt r) - Function.leftLim u₀ (xExt r)‖) =
        ∑ j : Fin (m - 1), ‖Function.rightLim u₀ (x ⟨j.val + 1, by omega⟩) -
          Function.leftLim u₀ (x ⟨j.val + 1, by omega⟩)‖ := by
      have hsh : Finset.Ico 1 m = (Finset.range (m - 1)).image (· + 1) := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1', h2'⟩ ↦ ⟨r - 1, by omega, by omega⟩, fun ⟨k, _, hk'⟩ ↦ by omega⟩
      rw [hsh, Finset.sum_image (fun _ _ _ _ h ↦ by omega),
        ← Fin.sum_univ_eq_sum_range _ (m - 1)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        have hj1 : j.val + 1 ≤ m := by have := j.isLt; omega
        simp only [xExt, hj1, ↓reduceDIte]
    have hsum_real : V - η / 2 < ∑ i ∈ Finset.range n, ‖u₀ (y (i + 1)) - u₀ (y i)‖ := by
      refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).mp ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
      simpa only [eDist_eq_eNorm_sub, ofReal_norm] using hsum_gt
    rw [hsum_y_eq] at hsum_real
    have htot := hsum_real.trans_le (hbv_bd.trans_eq (congrArg₂ (· + ·) hD_eq hJ_eq))
    refine ⟨m, x, hm, hx_mono, hxa, hxb, fun s hs ↦ hSx (Or.inl hs), hosc,
      by linarith [hfin_Icc hm x hx_mono hxa hxb], by linarith, ?_⟩
    rw [hIcc_diff]; linarith

/-- Any function of bounded variation on `[a, b]` (`a ≤ b`) is `IntegrableOn` `Icc a b`. -/
theorem integrableOn_Icc_of_boundedVariationOn {E' : Type*} [NormedAddCommGroup E']
    [MeasurableSpace E'] [BorelSpace E'] [SecondCountableTopology E']
    {u₀ : ℝ → E'} {a b : ℝ} (hab : a ≤ b) (hbv : BoundedVariationOn u₀ (Icc a b)) :
    IntegrableOn u₀ (Icc a b) := by
  let g := Set.IccExtend hab (fun z : Icc a b ↦ u₀ z.1)
  have hmeas_g : Measurable g :=
    measurable_of_countable_not_continuousAt (hbv.IccExtend hab).countable_not_continuousAt
  have hC : ∀ x ∈ Icc a b, ‖u₀ x‖ ≤ ‖u₀ a‖ + (eVariationOn u₀ (Icc a b)).toReal := fun x hx ↦ by
    have hd := hbv.dist_le hx (left_mem_Icc.mpr hab)
    rw [dist_eq_norm] at hd
    exact (norm_le_norm_add_norm_sub' (u₀ x) (u₀ a)).trans (by linarith)
  have hae : AEStronglyMeasurable u₀ (volume.restrict (Icc a b)) :=
    hmeas_g.stronglyMeasurable.aestronglyMeasurable.congr <|
      ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ by
        simpa [g] using Set.IccExtend_of_mem (h := hab) (fun z : Icc a b ↦ u₀ z.1) hx
  exact IntegrableOn.of_bound measure_Icc_lt_top hae _
    (ae_restrict_of_forall_mem measurableSet_Icc hC)

end CompleteBV

end BVJumpAndPartition

end Papers.arxiv_2411_09086
