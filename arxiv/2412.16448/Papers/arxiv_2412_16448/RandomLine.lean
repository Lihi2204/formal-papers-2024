module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cosmas Kravaris, "Lower Bounds for the
   Universal TSP on the Plane", arXiv:2412.16448, https://arxiv.org/abs/2412.16448, DOI:
   https://doi.org/10.1007/s00454-026-00850-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2412_16448.Basic
public import Papers.arxiv_2412_16448.BacktrackCharging
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Random Line Expectation and Case A Parameter Optimization

Formalization of Section 7 of Cosmas Kravaris, *"Lower bounds for the universal TSP on the
plane"* (`main.tex`, `arXiv:2412.16448`, lines 620–656):

1. `exists_good_line`: averaging over the `M` grid angles and offsets in `[-3, 3]` yields a line `L`
   whose bad-square weight satisfies `badSigma L r c choice ≥ r * w / (12 * c * M)`.
2. `caseA_lower_bound`: optimizing `l = 0.01 M^(-4)`, `w = 1000 √(M log r / r)`, and
   `c = ⌊log₂(1000 √(r M))⌋ + 1` yields a subset `S ⊆ [0, 1]^2` of size `2 ≤ |S| ≤ 2^(r + 5)` with
   competitive ratio `orderCost S / tsp S ≥ 10^(-10) √(r / (M^9 log r))`.

## Main declarations

- `Papers.arxiv_2412_16448.exists_good_line`
- `Papers.arxiv_2412_16448.caseA_lower_bound`

## Source correspondence

- `main.tex`, Section 7 (lines 620–656).

## Formalization Notes

None in this module.
-/

public section
namespace Papers.arxiv_2412_16448
private theorem gridAngle_def (M : ℕ) (k : ZMod M) :
    gridAngle M k = 2 * Real.pi * (k.val : ℝ) / (M : ℝ) := rfl
private theorem unitDir_def (θ : ℝ) : unitDir θ = !₂[Real.cos θ, Real.sin θ] := rfl
private theorem unitNormal_def (θ : ℝ) : unitNormal θ = !₂[-Real.sin θ, Real.cos θ] := rfl
private theorem normalCoord_def (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    normalCoord θ x = -Real.sin θ * x 0 + Real.cos θ * x 1 := rfl
private theorem tangentCoord_def (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    tangentCoord θ x = Real.cos θ * x 0 + Real.sin θ * x 1 := rfl
private theorem memDyadicSquare_def {t : ℕ} (Q : DyadicSquare t) (p : UnitSquare) :
    memDyadicSquare Q p ↔
      (Q.a.1 : ℝ) * dyadicSide t ≤ p.1 0 ∧ p.1 0 ≤ ((Q.a.1 : ℝ) + 1) * dyadicSide t ∧
      (Q.b.1 : ℝ) * dyadicSide t ≤ p.1 1 ∧ p.1 1 ≤ ((Q.b.1 : ℝ) + 1) * dyadicSide t := Iff.rfl
private theorem orderCost_def {α : Type*} [MetricSpace α] [LinearOrder α] (S : Finset α) :
    orderCost S = pathCost (S.sort (· ≤ ·)) := rfl
private theorem PassesThrough_def {M t : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (L : OrientedLine M) (Q : DyadicSquare t)
    (bt : Backtrack M le (dyadicSide t * l) (dyadicSide t * w)) : PassesThrough L Q bt ↔
      L.angleIdx = bt.angleIdx ∧ |L.offset - bt.offset| ≤ (1 / 4) * (dyadicSide t * w) := Iff.rfl
private theorem badSquares_def {M r : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (L : OrientedLine M) (c t : ℕ) (hct : c * t ≤ r) (choice : BacktrackChoice M r le l w) :
    badSquares L c t hct choice = @Finset.filter _ (fun Q : DyadicSquare (c * t) ↦
      PassesThrough L Q (choice.bt (c * t) hct Q)) (Classical.decPred _) Finset.univ := rfl
private theorem badSigma_def {M : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (L : OrientedLine M) (r c : ℕ) (choice : BacktrackChoice M r le l w) :
    badSigma L r c choice = ∑ t ∈ Finset.Icc 0 (r / c), if hct : c * t ≤ r then
      ∑ _Q ∈ badSquares L c t hct choice, dyadicSide (c * t) else 0 := rfl
/-! ### Section 7: Random line expectation -/
private theorem offset_abs_le_five_halves {M k : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (hw₁ : w ≤ 1) (bt : Backtrack M le (dyadicSide k * l) (dyadicSide k * w)) :
    |bt.offset| ≤ 5 / 2 := by
  let θ := gridAngle M bt.angleIdx
  have hnorm_p : |normalCoord θ bt.p.1| ≤ 2 := by
    have h0 : |bt.p.1 0| ≤ 1 := abs_le.mpr ⟨by linarith [bt.p.2.1.1], bt.p.2.1.2⟩
    have h1 : |bt.p.1 1| ≤ 1 := abs_le.mpr ⟨by linarith [bt.p.2.2.1], bt.p.2.2.2⟩
    have ha : |normalCoord θ bt.p.1| ≤ |-Real.sin θ * bt.p.1 0| + |Real.cos θ * bt.p.1 1| :=
      abs_add_le _ _
    rw [abs_mul, abs_neg, abs_mul] at ha
    have hs := Real.abs_sin_le_one θ; have hc := Real.abs_cos_le_one θ
    nlinarith [abs_nonneg (Real.sin θ), abs_nonneg (Real.cos θ), abs_nonneg (bt.p.1 0),
      abs_nonneg (bt.p.1 1)]
  have hs_le : dyadicSide k ≤ 1 := by simpa using dyadicSide_anti (Nat.zero_le k)
  have h1 := bt.p_near_line; have htri := abs_sub_le bt.offset (normalCoord θ bt.p.1) 0
  rw [sub_zero, sub_zero, abs_sub_comm bt.offset] at htri; nlinarith [dyadicSide_pos k]
private theorem intervalIntegral_indicator_Icc_of_subset {u v s : ℝ}
    (hu : -3 < u) (huv : u ≤ v) (hv : v < 3) :
    ∫ b in (-3 : ℝ)..3, (Set.Icc u v).indicator (fun _ ↦ s) b = (v - u) * s := by
  have hsub : Set.Icc u v ⊆ Set.Ioc (-3 : ℝ) 3 :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [intervalIntegral.integral_of_le (by norm_num : (-3 : ℝ) ≤ 3),
    MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_left.mpr hsub, MeasureTheory.integral_const,
    MeasureTheory.Measure.real, MeasureTheory.Measure.restrict_apply_univ,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
private theorem intervalIntegrable_indicator_Icc (u v s : ℝ) :
    IntervalIntegrable ((Set.Icc u v).indicator (fun _ ↦ s)) MeasureTheory.volume (-3) 3 :=
  ⟨MeasureTheory.IntegrableOn.indicator (MeasureTheory.integrableOn_const (hs := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) measurableSet_Icc,
   MeasureTheory.IntegrableOn.indicator (MeasureTheory.integrableOn_const (hs := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) measurableSet_Icc⟩
private theorem intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume (-3) 3) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume (-3) 3 :=
  (show (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i by ext x; simp) ▸ IntervalIntegrable.sum s hf
private theorem badSigma_eq_sum_indicator {M r c : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (choice : BacktrackChoice M r le l w) (k : ZMod M) (b : ℝ) : badSigma ⟨k, b⟩ r c choice =
      ∑ t ∈ Finset.Icc 0 (r / c), if ht : c * t ≤ r then
        ∑ Q : DyadicSquare (c * t),
          let bt := choice.bt (c * t) ht Q; let δ := (1 / 4 : ℝ) * (dyadicSide (c * t) * w)
          (Set.Icc (bt.offset - δ) (bt.offset + δ)).indicator
            (fun _ ↦ if k = bt.angleIdx then dyadicSide (c * t) else 0) b
      else 0 := by
  rw [badSigma_def]; refine Finset.sum_congr rfl fun t _ ↦ ?_; split_ifs with ht
  · rw [badSquares_def, Finset.sum_filter]; refine Finset.sum_congr rfl fun Q _ ↦ ?_
    let bt := choice.bt (c * t) ht Q; let δ := (1 / 4 : ℝ) * (dyadicSide (c * t) * w)
    have hmem_iff : PassesThrough ⟨k, b⟩ Q bt ↔
        k = bt.angleIdx ∧ b ∈ Set.Icc (bt.offset - δ) (bt.offset + δ) := by
      simp only [PassesThrough_def, Set.mem_Icc, abs_le]; dsimp only [δ]
      exact ⟨fun ⟨hk, h1, h2⟩ ↦ ⟨hk, by linarith, by linarith⟩,
        fun ⟨hk, h1, h2⟩ ↦ ⟨hk, by linarith, by linarith⟩⟩
    by_cases hb : b ∈ Set.Icc (bt.offset - δ) (bt.offset + δ)
    · rw [Set.indicator_of_mem hb]; dsimp only [bt] at hmem_iff hb
      split_ifs with hp hk hk' <;>
        first | rfl | exact absurd (hmem_iff.mp hp).1 hk | exact absurd (hmem_iff.mpr ⟨hk', hb⟩) hp
    · rw [Set.indicator_of_notMem hb]; dsimp only [bt] at hmem_iff hb
      split_ifs with hp <;> first | rfl | exact absurd (hmem_iff.mp hp).2 hb
  · rfl
private theorem intervalIntegrable_badSigma {M r c : ℕ} {le : LinearOrder UnitSquare} {l w : ℝ}
    (choice : BacktrackChoice M r le l w) (k : ZMod M) :
    IntervalIntegrable (fun b ↦ badSigma ⟨k, b⟩ r c choice) MeasureTheory.volume (-3) 3 := by
  rw [show (fun b ↦ badSigma ⟨k, b⟩ r c choice) = _ from funext (badSigma_eq_sum_indicator choice
    k)]
  refine intervalIntegrable_finset_sum _ _ fun t _ ↦ ?_; split_ifs
  exacts [intervalIntegrable_finset_sum _ _ fun Q _ ↦ intervalIntegrable_indicator_Icc _ _ _,
    intervalIntegrable_const]
/-- **Random line expectation (`main.tex`, lines 623–637)**: averaging over `k : ZMod M` and
`b ∈ [-3, 3]` yields `∃ L : OrientedLine M, badSigma L r c choice ≥ r * w / (12 * c * M)`. -/
theorem exists_good_line {M r c : ℕ} [NeZero M] {le : LinearOrder UnitSquare} {l w : ℝ}
    (hc : 1 ≤ c) (hw₀ : 0 < w) (hw₁ : w ≤ 1) (choice : BacktrackChoice M r le l w) :
    (r : ℝ) * w / (12 * (c : ℝ) * (M : ℝ)) ≤
      ⨆ (k : ZMod M), ⨆ (b : ℝ), badSigma ⟨k, b⟩ r c choice ∧
    ∃ L : OrientedLine M, (r : ℝ) * w / (12 * (c : ℝ) * (M : ℝ)) ≤ badSigma L r c choice := by
  have hsum_int : (r : ℝ) * w / (2 * (c : ℝ)) ≤
      ∑ k : ZMod M, ∫ b in (-3 : ℝ)..3, badSigma ⟨k, b⟩ r c choice := by
    have hper_k : ∀ k : ZMod M, ∫ b in (-3 : ℝ)..3, badSigma ⟨k, b⟩ r c choice =
        ∑ t ∈ Finset.Icc 0 (r / c), if ht : c * t ≤ r then ∑ Q : DyadicSquare (c * t),
          if k = (choice.bt (c * t) ht Q).angleIdx then (1 / 2 : ℝ) * w * (dyadicSide (c * t)) ^ 2
          else 0 else 0 := by
      intro k
      rw [show (fun b ↦ badSigma ⟨k, b⟩ r c choice) = _ from
        funext (badSigma_eq_sum_indicator choice k), intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun t _ ↦ ?_; split_ifs with ht
        · rw [intervalIntegral.integral_finsetSum]
          · refine Finset.sum_congr rfl fun Q _ ↦ ?_
            let bt := choice.bt (c * t) ht Q; let δ := (1 / 4 : ℝ) * (dyadicSide (c * t) * w)
            have hs_pos := dyadicSide_pos (c * t)
            have hs_le : dyadicSide (c * t) ≤ 1 := by simpa using dyadicSide_anti (Nat.zero_le _)
            have hδ_pos : 0 < δ := by positivity
            have hδ_le : δ ≤ 1 / 4 := by dsimp [δ]; nlinarith
            have hoff := offset_abs_le_five_halves hw₁ bt; rw [abs_le] at hoff
            have hint := intervalIntegral_indicator_Icc_of_subset (u := bt.offset - δ)
              (v := bt.offset + δ) (s := if k = bt.angleIdx then dyadicSide (c * t) else 0)
              (by linarith) (by linarith) (by linarith)
            dsimp only [bt, δ] at hint ⊢; rw [hint]; split_ifs <;> ring
          · intro Q _; exact intervalIntegrable_indicator_Icc _ _ _
        · simp
      · intro t _; split_ifs with ht
        · exact intervalIntegrable_finset_sum _ _ fun Q _ ↦ intervalIntegrable_indicator_Icc _ _ _
        · exact intervalIntegrable_const
    simp_rw [hper_k]; rw [Finset.sum_comm]; have hper_t : ∀ t ∈ Finset.Icc 0 (r / c),
        (∑ k : ZMod M, if ht : c * t ≤ r then ∑ Q : DyadicSquare (c * t),
          if k = (choice.bt (c * t) ht Q).angleIdx then (1 / 2 : ℝ) * w * (dyadicSide (c * t)) ^ 2
          else 0 else 0) = (1 / 2 : ℝ) * w := by
      intro t ht_mem
      have ht : c * t ≤ r :=
        (Nat.mul_le_mul_left c (Finset.mem_Icc.mp ht_mem).2).trans (Nat.mul_div_le r c)
      simp only [ht, ↓reduceDIte]; rw [Finset.sum_comm]
      have hQ_term : ∀ Q : DyadicSquare (c * t),
          (∑ k : ZMod M, if k = (choice.bt (c * t) ht Q).angleIdx then
            (1 / 2 : ℝ) * w * (dyadicSide (c * t)) ^ 2 else 0) =
          (1 / 2 : ℝ) * w * (dyadicSide (c * t)) ^ 2 := fun _ ↦ by simp
      simp_rw [hQ_term, Finset.sum_const, Finset.card_univ, card_dyadicSquare, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      have hpow_eq : (2 : ℝ) ^ (2 * (c * t)) * (dyadicSide (c * t)) ^ 2 = 1 := by
        rw [dyadicSide_eq_inv_pow, one_div, inv_pow, ← pow_mul, mul_comm (c * t) 2,
          mul_inv_cancel₀ (by positivity)]
      nlinarith
    rw [Finset.sum_congr rfl hper_t, Finset.sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul]
    have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_le : (r : ℝ) ≤ (c : ℝ) * ((r / c + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.lt_mul_div_succ r (by omega : 0 < c)).le
    have hdiv_le := (div_le_iff₀' hc_pos).mpr hr_le
    exact (mul_le_mul_of_nonneg_right hdiv_le (by positivity)).trans_eq' (by ring)
  have hex : ∃ L : OrientedLine M,
      (r : ℝ) * w / (12 * (c : ℝ) * (M : ℝ)) ≤ badSigma L r c choice := by
    by_cases hr0 : r = 0
    · subst hr0; refine ⟨⟨0, 0⟩, ?_⟩; simpa using badSigma_nonneg ⟨0, 0⟩ 0 c choice
    · let B : ℝ := (r : ℝ) * w / (12 * (c : ℝ) * (M : ℝ))
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
      have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr (by omega)
      have hr_pos : 0 < r := by omega
      have hB_pos : 0 < B := by dsimp [B]; positivity
      by_contra hall; push Not at hall
      have hk_lt : ∀ k : ZMod M, ∫ b in (-3 : ℝ)..3, badSigma ⟨k, b⟩ r c choice < 6 * B := by
        intro k
        have hint_pos : 0 < ∫ b in Set.Ioc (-3 : ℝ) 3, (B - badSigma ⟨k, b⟩ r c choice) := by
          have hpos_ae : ∀ᵐ b ∂(MeasureTheory.volume.restrict (Set.Ioc (-3 : ℝ) 3)),
              0 < B - badSigma ⟨k, b⟩ r c choice :=
            Filter.Eventually.of_forall fun b ↦ sub_pos.mpr (hall ⟨k, b⟩)
          have hsupp : Set.Ioc (-3 : ℝ) 3 ⊆
              Function.support (fun b ↦ B - badSigma ⟨k, b⟩ r c choice) :=
            fun b _ ↦ ne_of_gt (sub_pos.mpr (hall ⟨k, b⟩))
          have hvol_pos : 0 < MeasureTheory.volume.restrict (Set.Ioc (-3 : ℝ) 3)
              (Function.support fun b ↦ B - badSigma ⟨k, b⟩ r c choice) := by
            rw [MeasureTheory.Measure.restrict_apply' measurableSet_Ioc,
              Set.inter_eq_right.mpr hsupp, Real.volume_Ioc]; norm_num
          exact (MeasureTheory.integral_pos_iff_support_of_nonneg_ae (hpos_ae.mono fun _ h ↦ h.le)
            (intervalIntegrable_const.sub (intervalIntegrable_badSigma choice k)).1).mpr hvol_pos
        have hconst : (∫ _b in (-3 : ℝ)..3, B) = 6 * B := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [← intervalIntegral.integral_of_le (by norm_num : (-3 : ℝ) ≤ 3),
          intervalIntegral.integral_sub intervalIntegrable_const
            (intervalIntegrable_badSigma choice k), hconst] at hint_pos; linarith
      have hsum_lt : ∑ k : ZMod M, ∫ b in (-3 : ℝ)..3, badSigma ⟨k, b⟩ r c choice <
          (r : ℝ) * w / (2 * (c : ℝ)) := by
        calc ∑ k : ZMod M, ∫ b in (-3 : ℝ)..3, badSigma ⟨k, b⟩ r c choice
            < ∑ _k : ZMod M, (6 * B) :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hk_lt k
          _ = (M : ℝ) * (6 * B) := by simp [ZMod.card]
          _ = (r : ℝ) * w / (2 * (c : ℝ)) := by dsimp [B]; field_simp [hM_pos.ne', hc_pos.ne']; ring
      linarith
  rcases hex with ⟨⟨k₀, b₀⟩, hL₀⟩; have hb_le : ∀ (k : ZMod M) (b : ℝ),
      badSigma ⟨k, b⟩ r c choice ≤ ∑ t ∈ Finset.Icc 0 (r / c), 12 := by
    intro k b; rw [badSigma_def]; refine Finset.sum_le_sum fun t ht ↦ ?_; have hct : c * t ≤ r :=
      (Nat.mul_le_mul_left c (Finset.mem_Icc.mp ht).2).trans (Nat.mul_div_le r c)
    simp only [hct, ↓reduceDIte]; have hs_pos := dyadicSide_pos (c * t)
    have hcard : ((badSquares ⟨k, b⟩ c t hct choice).card : ℝ) ≤ 12 * (2 : ℝ) ^ (c * t) := by
      exact_mod_cast card_badSquares_le hw₀ hw₁ ⟨k, b⟩ c t hct choice
    have hpow_eq : (2 : ℝ) ^ (c * t) * dyadicSide (c * t) = 1 := by
      rw [dyadicSide_eq_inv_pow, mul_one_div_cancel (by positivity)]
    rw [Finset.sum_const, nsmul_eq_mul]; nlinarith [hs_pos]
  let B_sup := ∑ t ∈ Finset.Icc 0 (r / c), (12 : ℝ)
  exact ⟨hL₀.trans ((le_ciSup ⟨B_sup, by rintro _ ⟨b, rfl⟩; exact hb_le k₀ b⟩ b₀).trans
    (le_ciSup ⟨B_sup, by rintro _ ⟨k, rfl⟩; exact ciSup_le (hb_le k)⟩ k₀)), ⟨⟨k₀, b₀⟩, hL₀⟩⟩
/-! ### Section 7: Case A parameter optimization -/
private theorem sixteen_le_of_M_bound {M r : ℕ} (hM : 180 ^ 2 < M)
    (hM_bound : (M : ℝ) ≤ (1 / 10 ^ 5 : ℝ) * ((r : ℝ) / Real.log (r : ℝ)) ^ ((1 : ℝ) / 9)) :
    16 ≤ r := by
  by_contra hlt
  have hr15 : r ≤ 15 := by omega
  have hM_gt : (32400 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  rcases le_or_gt r 1 with hr1 | hr2
  · have hlog0 : Real.log (r : ℝ) = 0 := by
      have : r = 0 ∨ r = 1 := by omega
      rcases this with rfl | rfl <;> simp
    have h0 : ((r : ℝ) / Real.log (r : ℝ)) ^ ((1 : ℝ) / 9) = 0 := by
      rw [hlog0, div_zero, Real.zero_rpow (by norm_num)]
    linarith
  · have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
        exact lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have h := Real.log_lt_log (Real.exp_pos (1 / 2 : ℝ)) hexp_half
      rwa [Real.log_exp] at h
    have hlogr : (1 / 2 : ℝ) < Real.log (r : ℝ) :=
      hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hr2))
    have hdiv_le : (r : ℝ) / Real.log (r : ℝ) ≤ 30 := by
      have hr_real : (r : ℝ) ≤ 15 := by exact_mod_cast hr15
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hrpow_le : ((r : ℝ) / Real.log (r : ℝ)) ^ ((1 : ℝ) / 9) ≤ 30 := by
      have h1 : ((r : ℝ) / Real.log (r : ℝ)) ^ ((1 : ℝ) / 9) ≤ (30 : ℝ) ^ ((1 : ℝ) / 9) :=
        Real.rpow_le_rpow (by positivity) hdiv_le (by norm_num)
      have h2 : (30 : ℝ) ^ ((1 : ℝ) / 9) ≤ (30 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_one] at h2
      exact h1.trans h2
    linarith
private theorem log_pos_of_sixteen_le {r : ℕ} (hr : 16 ≤ r) : 2 < Real.log (r : ℝ) := by
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2 : Real.exp 2 < (r : ℝ) := by
    have hr_real : (16 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ < 3 ^ 2 := by gcongr
      _ < (r : ℝ) := by linarith
  have hlog := Real.log_lt_log (Real.exp_pos 2) hexp2; rwa [Real.log_exp] at hlog
private theorem caseA_width_lt_length {M r : ℕ} (hM : 180 ^ 2 < M) (hr : 16 ≤ r)
    (hM_bound : (M : ℝ) ≤ (1 / 10 ^ 5 : ℝ) * ((r : ℝ) / Real.log (r : ℝ)) ^ ((1 : ℝ) / 9)) :
    1000 * Real.sqrt ((M : ℝ) * Real.log (r : ℝ) / (r : ℝ)) < (1 / 100 : ℝ) / (M : ℝ) ^ 4 := by
  have hM_gt : (32400 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hlog_gt := log_pos_of_sixteen_le hr; have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr_div_log_pos : 0 < (r : ℝ) / Real.log (r : ℝ) := by positivity
  have hM9 : (M : ℝ) ^ 9 ≤ ((1 / 10 ^ 45 : ℝ) * (r : ℝ)) / Real.log (r : ℝ) := by
    have hpow := pow_le_pow_left₀ hM_pos.le hM_bound 9
    rw [mul_pow, ← Real.rpow_natCast (((r : ℝ) / Real.log (r : ℝ)) ^ ((1 : ℝ) / 9)) 9,
      ← Real.rpow_mul hr_div_log_pos.le,
      show (1 / 10 ^ 5 : ℝ) ^ 9 = 1 / 10 ^ 45 by norm_num] at hpow
    norm_num at hpow; rw [← mul_div_assoc] at hpow; norm_num at hpow ⊢; exact hpow
  have hprod : (M : ℝ) * Real.log (r : ℝ) / (r : ℝ) ≤ ((1 / 10 ^ 22 : ℝ) / (M : ℝ) ^ 4) ^ 2 := by
    rw [div_le_iff₀ hr_pos, show ((1 / 10 ^ 22 : ℝ) / (M : ℝ) ^ 4) ^ 2 * (r : ℝ) =
      ((1 / 10 ^ 44 : ℝ) * (r : ℝ)) / (M : ℝ) ^ 8 by ring, le_div_iff₀ (by positivity)]
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < Real.log (r : ℝ))).mp hM9
    nlinarith [show (M : ℝ) * Real.log (r : ℝ) * (M : ℝ) ^ 8 = (M : ℝ) ^ 9 * Real.log (r : ℝ) by
      ring]
  have hsqrt : Real.sqrt ((M : ℝ) * Real.log (r : ℝ) / (r : ℝ)) ≤ (1 / 10 ^ 22 : ℝ) / (M : ℝ) ^ 4 :=
    (Real.sqrt_le_sqrt hprod).trans (Real.sqrt_sq (by positivity)).le
  exact (mul_le_mul_of_nonneg_left hsqrt (by norm_num)).trans_lt
    ((div_lt_div_of_pos_right (by norm_num : 1000 * (1 / 10 ^ 22 : ℝ) < 1 / 100)
      (by positivity : (0 : ℝ) < (M : ℝ) ^ 4)).trans_eq' (by ring))
private theorem caseA_scale_params {M r : ℕ} (hM : 180 ^ 2 < M) (hr : 16 ≤ r)
    (hM_bound : (M : ℝ) ≤ (1 / 10 ^ 5 : ℝ) * ((r : ℝ) / Real.log (r : ℝ)) ^ ((1 : ℝ) / 9)) :
    let c := Nat.log 2 (Nat.floor (1000 * Real.sqrt ((r : ℝ) * (M : ℝ)))) + 1
    1 ≤ c ∧ 1000 * Real.sqrt ((r : ℝ) * (M : ℝ)) < (2 : ℝ) ^ c ∧ (c : ℝ) < Real.log (r : ℝ) := by
  have hM_gt : (32400 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hlog_gt := log_pos_of_sixteen_le hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hr_div_log_pos : 0 < (r : ℝ) / Real.log (r : ℝ) := by positivity
  let X : ℝ := 1000 * Real.sqrt ((r : ℝ) * (M : ℝ))
  have hX_nonneg : 0 ≤ X := by dsimp [X]; positivity
  have hX_ge : 1000 ≤ X := by
    have hrm : (1 : ℝ) ≤ (r : ℝ) * (M : ℝ) := by
      nlinarith [show (16 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr]
    have hsqrt1 : 1 ≤ Real.sqrt ((r : ℝ) * (M : ℝ)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hrm
    dsimp [X]; linarith
  let N : ℕ := Nat.floor X
  have hN_ge : 1000 ≤ N := Nat.le_floor hX_ge
  let c : ℕ := Nat.log 2 N + 1
  have hc_ge : 1 ≤ c := by omega
  have hc_gt_X : X < (2 : ℝ) ^ c := by
    have h2 : ((N + 1 : ℕ) : ℝ) ≤ ((2 ^ c : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N
    push_cast at h2; exact (Nat.lt_floor_add_one X).trans_le h2
  have hc_le_2X : (2 : ℝ) ^ c ≤ 2 * X := by
    have h2 : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    push_cast at h2
    have hpow : (2 : ℝ) ^ c = 2 * (2 : ℝ) ^ Nat.log 2 N := by
      dsimp [c]; rw [pow_succ']
    linarith [Nat.floor_le hX_nonneg]
  have hc_lt_log : (c : ℝ) < Real.log (r : ℝ) := by
    have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hexp2 : Real.exp 2 < 8 := by
      calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ < 2.7182818286 ^ 2 := by gcongr
        _ < 8 := by norm_num
    have hM9 : (M : ℝ) ^ 9 ≤ ((1 / 10 ^ 45 : ℝ) * (r : ℝ)) / Real.log (r : ℝ) := by
      have hpow := pow_le_pow_left₀ hM_pos.le hM_bound 9
      rw [mul_pow, ← Real.rpow_natCast (((r : ℝ) / Real.log (r : ℝ)) ^ ((1 : ℝ) / 9)) 9,
        ← Real.rpow_mul hr_div_log_pos.le,
        show (1 / 10 ^ 5 : ℝ) ^ 9 = 1 / 10 ^ 45 by norm_num] at hpow
      norm_num at hpow; rw [← mul_div_assoc] at hpow; norm_num at hpow ⊢; exact hpow
    have h1045 : 10 ^ 45 * (M : ℝ) ^ 9 ≤ (r : ℝ) := by
      have hdiv : ((1 / 10 ^ 45 : ℝ) * (r : ℝ)) / Real.log (r : ℝ) ≤ (1 / 10 ^ 45 : ℝ) * (r : ℝ) :=
        div_le_self (by positivity) (by linarith)
      linarith
    have h2X_cub : (2 * X) ^ 3 ≤ (r : ℝ) ^ 2 := by
      refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
      have hlhs : ((2 * X) ^ 3) ^ 2 = 2000 ^ 6 * ((r : ℝ) * (M : ℝ)) ^ 3 := by
        dsimp [X]
        rw [show ((2 * (1000 * Real.sqrt ((r : ℝ) * (M : ℝ)))) ^ 3) ^ 2 =
          2000 ^ 6 * (Real.sqrt ((r : ℝ) * (M : ℝ)) ^ 2) ^ 3 by ring,
          Real.sq_sqrt (by positivity)]
      have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
      have hM3_le : 2000 ^ 6 * (M : ℝ) ^ 3 ≤ (r : ℝ) := by
        have hpow3 : (M : ℝ) ^ 3 ≤ (M : ℝ) ^ 9 := pow_le_pow_right₀ hM_ge1 (by norm_num)
        nlinarith [show (2000 : ℝ) ^ 6 ≤ 10 ^ 45 by norm_num]
      calc ((2 * X) ^ 3) ^ 2 = 2000 ^ 6 * (M : ℝ) ^ 3 * (r : ℝ) ^ 3 := by rw [hlhs]; ring
        _ ≤ (r : ℝ) * (r : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hM3_le (by positivity)
        _ = ((r : ℝ) ^ 2) ^ 2 := by ring
    have hexp_2c : Real.exp (2 * (c : ℝ)) < (r : ℝ) ^ 2 := by
      have hpow_lt := pow_lt_pow_left₀ hexp2 (Real.exp_pos 2).le (show c ≠ 0 by omega)
      have h8_eq : (8 : ℝ) ^ c = ((2 : ℝ) ^ c) ^ 3 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul, mul_comm 3 c, pow_mul]
      have h2c_cub : ((2 : ℝ) ^ c) ^ 3 ≤ (r : ℝ) ^ 2 :=
        (pow_le_pow_left₀ (by positivity) hc_le_2X 3).trans h2X_cub
      have hexp_eq : Real.exp (2 * (c : ℝ)) = (Real.exp 2) ^ c := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos (2 * (c : ℝ))) hexp_2c
    rw [Real.log_exp, Real.log_pow] at hlog; push_cast at hlog; linarith
  exact ⟨hc_ge, hc_gt_X, hc_lt_log⟩
/-- **Case A lower bound (`main.tex`, Proposition 2.1, lines 220–223 & Section 7, lines 638–655)**:
given `BacktrackChoice M r le l w` with `l = 0.01 M^(-4)` and `w = 1000 √(M log r / r)`, yields
`2 ≤ |S| ≤ 2^(r + 5)` with `orderCost S / tsp S ≥ 10^(-10) √(r / (M^9 log r))`. -/
theorem caseA_lower_bound {M r : ℕ} (hM : 180 ^ 2 < M)
    (hM_bound : (M : ℝ) ≤ (1 / 10 ^ 5 : ℝ) * ((r : ℝ) / Real.log (r : ℝ)) ^ ((1 : ℝ) / 9))
    {le : LinearOrder UnitSquare} {l w : ℝ} (hl : l = (1 / 100 : ℝ) / (M : ℝ) ^ 4)
    (hw : w = 1000 * Real.sqrt ((M : ℝ) * Real.log (r : ℝ) / (r : ℝ)))
    (hchoice : Nonempty (BacktrackChoice M r le l w)) :
    ∃ S : Finset UnitSquare, 2 ≤ S.card ∧ S.card ≤ 2 ^ (r + 5) ∧
      (1 / 10 ^ 10 : ℝ) * Real.sqrt ((r : ℝ) / ((M : ℝ) ^ 9 * Real.log (r : ℝ))) ≤
        @orderCost UnitSquare _ le S / tsp S := by
  have hr : 16 ≤ r := sixteen_le_of_M_bound hM hM_bound
  have : NeZero M := ⟨by omega⟩; have hM_gt : (32400 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hlog_gt := log_pos_of_sixteen_le hr; have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := (by positivity); have hl_pos : 0 < l := by rw [hl]; positivity
  have hl_le1 : l ≤ 1 := by
    rw [hl, div_le_one (by positivity)]
    nlinarith [show (1 : ℝ) ≤ (M : ℝ) ^ 4 by exact one_le_pow₀ (by linarith)]
  have hw_pos : 0 < w := by rw [hw]; positivity
  have hw_lt_l : w < l := by rw [hw, hl]; exact caseA_width_lt_length hM hr hM_bound
  have hw_le1 : w ≤ 1 := hw_lt_l.le.trans hl_le1; let choice := Classical.choice hchoice
  let c := Nat.log 2 (Nat.floor (1000 * Real.sqrt ((r : ℝ) * (M : ℝ)))) + 1
  obtain ⟨hc_ge, hc_gt, hc_lt_log⟩ := caseA_scale_params hM hr hM_bound
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨_, L, hL_sigma⟩ := exists_good_line hc_ge hw_pos hw_le1 choice
  have hw_sq : w ^ 2 = 1000000 * ((M : ℝ) * Real.log (r : ℝ) / (r : ℝ)) := by
    rw [hw, mul_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hc1 : 37440 / w ≤ (r : ℝ) * w / (24 * (c : ℝ) * (M : ℝ)) := by
    rw [div_le_div_iff₀ hw_pos (by positivity)]
    have h1 : (r : ℝ) * w ^ 2 = 1000000 * Real.log (r : ℝ) * (M : ℝ) := by
      rw [hw_sq]; field_simp [hr_pos.ne']
    nlinarith [show (r : ℝ) * w * w = (r : ℝ) * w ^ 2 by ring]
  have hc2 :
      34560 * (r : ℝ) / ((c : ℝ) * (2 : ℝ) ^ c) < (r : ℝ) * w / (24 * (c : ℝ) * (M : ℝ)) := by
    have hsqrt_prod : Real.sqrt ((M : ℝ) * Real.log (r : ℝ) / (r : ℝ)) *
        Real.sqrt ((r : ℝ) * (M : ℝ)) = (M : ℝ) * Real.sqrt (Real.log (r : ℝ)) := by
      have heq : ((M : ℝ) * Real.log (r : ℝ) / (r : ℝ)) * ((r : ℝ) * (M : ℝ)) =
          ((M : ℝ) * Real.sqrt (Real.log (r : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hr_pos.ne']
      rw [← Real.sqrt_mul (by positivity), heq, Real.sqrt_sq (by positivity)]
    have hsqrt_log : (1 : ℝ) ≤ Real.sqrt (Real.log (r : ℝ)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hw2c : 829440 * (M : ℝ) < w * (2 : ℝ) ^ c := by
      have hmul := mul_lt_mul_of_pos_left hc_gt hw_pos
      have hlhs : w * (1000 * Real.sqrt ((r : ℝ) * (M : ℝ))) =
          1000000 * (M : ℝ) * Real.sqrt (Real.log (r : ℝ)) := by
        rw [hw]; linear_combination 1000000 * hsqrt_prod
      nlinarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 : (r : ℝ) * (c : ℝ) * (829440 * (M : ℝ)) < (r : ℝ) * (c : ℝ) * (w * (2 : ℝ) ^ c) := by
      gcongr
    linarith [show 34560 * (r : ℝ) * (24 * (c : ℝ) * (M : ℝ)) =
        (r : ℝ) * (c : ℝ) * (829440 * (M : ℝ)) by ring,
      show (r : ℝ) * (c : ℝ) * (w * (2 : ℝ) ^ c) = (r : ℝ) * w * ((c : ℝ) * (2 : ℝ) ^ c) by ring]
  have hsigma_gt :
      badSigma L r c choice > 37440 / w + 34560 * (r : ℝ) / ((c : ℝ) * (2 : ℝ) ^ c) := by
    have hhalf : (r : ℝ) * w / (24 * (c : ℝ) * (M : ℝ)) +
        (r : ℝ) * w / (24 * (c : ℝ) * (M : ℝ)) = (r : ℝ) * w / (12 * (c : ℝ) * (M : ℝ)) := by ring
    linarith
  obtain ⟨hcard2, hratio⟩ :=
    backtrack_ratio_of_sigma_gt hw_pos hw_lt_l hl_le1 L hc_ge choice hsigma_gt
  refine ⟨backtrackSet L r c choice, hcard2, backtrackSet_card_le hw_pos hw_le1 L hc_ge choice, ?_⟩
  have hratio_eq : l / (5760 * w) =
      (1 / 576000000 : ℝ) * Real.sqrt ((r : ℝ) / ((M : ℝ) ^ 9 * Real.log (r : ℝ))) := by
    rw [hl, hw]; have hsqrt_inv : (Real.sqrt ((M : ℝ) * Real.log (r : ℝ) / (r : ℝ)))⁻¹ =
        Real.sqrt ((r : ℝ) / ((M : ℝ) * Real.log (r : ℝ))) := by rw [← Real.sqrt_inv, inv_div]
    have hM4 : (1 / (M : ℝ) ^ 4) = Real.sqrt (1 / (M : ℝ) ^ 8) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ) ^ 4)]; congr 1; ring
    calc (1 / 100 : ℝ) / (M : ℝ) ^ 4 /
          (5760 * (1000 * Real.sqrt ((M : ℝ) * Real.log (r : ℝ) / (r : ℝ))))
        = (1 / 576000000 : ℝ) * (Real.sqrt (1 / (M : ℝ) ^ 8) *
            Real.sqrt ((r : ℝ) / ((M : ℝ) * Real.log (r : ℝ)))) := by rw [← hM4, ← hsqrt_inv]; ring
      _ = (1 / 576000000 : ℝ) * Real.sqrt ((r : ℝ) / ((M : ℝ) ^ 9 * Real.log (r : ℝ))) := by
          rw [← Real.sqrt_mul (by positivity)]; congr 2; ring
  exact (by rw [hratio_eq]; gcongr; norm_num :
    (1 / 10 ^ 10 : ℝ) * Real.sqrt ((r : ℝ) / ((M : ℝ) ^ 9 * Real.log (r : ℝ))) ≤
      l / (5760 * w)).trans hratio

end Papers.arxiv_2412_16448
