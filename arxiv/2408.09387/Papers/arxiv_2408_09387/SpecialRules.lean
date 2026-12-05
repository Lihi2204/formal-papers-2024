module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Blatt, Uta Freiberg, Vladimir
   Shikhman, "Mathematics of Family Planning in Talmud", arXiv:2408.09387 (v1),
   https://arxiv.org/abs/2408.09387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09387.Defs
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Finset.Powerset
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Stopping-Time Distribution and Beit Hillel / Beit Shammai Formulas (`arXiv:2408.09387v1`)

This module establishes:
1. Elementary geometric and binomial series identities (including ratio-test summability).
2. The exact probability mass function of `familyStoppingTime ξ n k` for `(n, k) ≠ (0, 0)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2408_09387

section SeriesHelpers

private lemma nat_choose_succ_mul_sub (ℓ c : ℕ) (hc : c ≤ ℓ) :
    Nat.choose (ℓ + 1) c * (ℓ + 1 - c) = Nat.choose ℓ c * (ℓ + 1) := by
  induction ℓ generalizing c with
  | zero =>
    have hc0 : c = 0 := by omega
    subst hc0
    simp
  | succ ℓ ih =>
    rcases c with _ | c
    · simp
    · have hc' : c ≤ ℓ := Nat.succ_le_succ_iff.mp hc
      have h1 : Nat.choose (ℓ + 2) (c + 1) =
          Nat.choose (ℓ + 1) c + Nat.choose (ℓ + 1) (c + 1) :=
        Nat.choose_succ_succ (ℓ + 1) c
      have h2 : Nat.choose (ℓ + 1) (c + 1) =
          Nat.choose ℓ c + Nat.choose ℓ (c + 1) :=
        Nat.choose_succ_succ ℓ c
      have ha : Nat.choose (ℓ + 1) c * (ℓ + 1 - c) = Nat.choose ℓ c * (ℓ + 1) := ih c hc'
      have hb : Nat.choose (ℓ + 1) (c + 1) * (ℓ + 1 - (c + 1)) =
          Nat.choose ℓ (c + 1) * (ℓ + 1) := by
        by_cases hcc : c + 1 ≤ ℓ
        · exact ih (c + 1) hcc
        · have heq : ℓ = c := by omega
          subst heq
          simp
      have hsub1 : ℓ + 2 - (c + 1) = ℓ + 1 - c := by omega
      have hsub2 : ℓ + 1 - c = (ℓ + 1 - (c + 1)) + 1 := by omega
      rw [h1, h2, hsub1]
      calc (Nat.choose (ℓ + 1) c + Nat.choose (ℓ + 1) (c + 1)) * (ℓ + 1 - c)
          = Nat.choose (ℓ + 1) c * (ℓ + 1 - c) +
              Nat.choose (ℓ + 1) (c + 1) * ((ℓ + 1 - (c + 1)) + 1) := by
            rw [add_mul, ← hsub2]
        _ = Nat.choose ℓ c * (ℓ + 1) +
              (Nat.choose (ℓ + 1) (c + 1) * (ℓ + 1 - (c + 1)) +
                Nat.choose (ℓ + 1) (c + 1)) := by
            rw [ha]
            congr 1
        _ = (Nat.choose ℓ c + Nat.choose ℓ (c + 1)) * (ℓ + 1) +
              (Nat.choose ℓ c + Nat.choose ℓ (c + 1)) := by
            rw [← add_assoc, hb, h2]; ring
        _ = (Nat.choose ℓ c + Nat.choose ℓ (c + 1)) * (ℓ + 2) := by ring

/-- Ratio-test summability of `(ℓ + 1) * choose ℓ c * r ^ ℓ` for `0 ≤ r < 1`. -/
theorem summable_succ_mul_choose_mul_pow (c : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun ℓ : ℕ ↦ ((ℓ + 1 : ℝ) * (Nat.choose ℓ c : ℝ) * r ^ ℓ)) := by
  let q : ℝ := (1 + r) / 2
  have hq1 : q < 1 := by dsimp [q]; linarith
  refine summable_of_ratio_norm_eventually_le hq1 ?_
  have hlim : Tendsto (fun ℓ : ℕ ↦
      ((ℓ + 2 : ℝ) / (ℓ + 1 : ℝ)) * ((ℓ + 1 : ℝ) / (ℓ + 1 - c : ℝ)) * r)
      atTop (𝓝 (1 * 1 * r)) := by
    refine ((Tendsto.mul ?_ ?_).mul tendsto_const_nhds)
    · have h1 : Tendsto (fun ℓ : ℕ ↦ (1 : ℝ) + 1 / (ℓ + 1 : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with ℓ _
      have hpos : (ℓ + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hpos]
      ring
    · have h2 : Tendsto (fun ℓ : ℕ ↦
          (1 : ℝ) + (c : ℝ) / ((ℓ : ℝ) + (1 - (c : ℝ)))) atTop (𝓝 (1 + 0)) := by
        refine tendsto_const_nhds.add ?_
        have hsub : Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) + (1 - (c : ℝ))) atTop atTop :=
          tendsto_atTop_add_const_right atTop (1 - (c : ℝ)) tendsto_natCast_atTop_atTop
        exact tendsto_const_nhds.div_atTop hsub
      rw [add_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop (c + 1)] with ℓ hℓ
      have hden : (ℓ + 1 : ℝ) - (c : ℝ) ≠ 0 := by
        have : (c : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : c + 1 ≤ ℓ)
        linarith
      have heq1 : (ℓ : ℝ) + (1 - (c : ℝ)) = (ℓ + 1 : ℝ) - (c : ℝ) := by ring
      rw [heq1]
      field_simp [hden]
      ring
  rw [one_mul, one_mul] at hlim
  have hlt : r < q := by dsimp [q]; linarith
  filter_upwards [eventually_ge_atTop (c + 1), hlim.eventually (gt_mem_nhds hlt)] with ℓ hℓ hratio
  have hℓ1_pos : (0 : ℝ) < (ℓ + 1 : ℝ) := by positivity
  have hch_pos : (0 : ℝ) < (Nat.choose ℓ c : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hden_pos : (0 : ℝ) < (ℓ + 1 : ℝ) - (c : ℝ) := by
    have : (c : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : c + 1 ≤ ℓ)
    linarith
  have hnorm_succ : ‖((ℓ + 1 : ℕ) + 1 : ℝ) * (Nat.choose (ℓ + 1) c : ℝ) * r ^ (ℓ + 1)‖ =
      ((ℓ + 2 : ℝ) * (Nat.choose (ℓ + 1) c : ℝ) * r ^ (ℓ + 1)) := by
    rw [Real.norm_of_nonneg (by positivity)]
    push_cast
    ring
  have hnorm_cur : ‖((ℓ + 1 : ℝ) * (Nat.choose ℓ c : ℝ) * r ^ ℓ)‖ =
      ((ℓ + 1 : ℝ) * (Nat.choose ℓ c : ℝ) * r ^ ℓ) :=
    Real.norm_of_nonneg (by positivity)
  rw [hnorm_succ, hnorm_cur]
  have hchoose : (Nat.choose (ℓ + 1) c : ℝ) * ((ℓ + 1 : ℝ) - (c : ℝ)) =
      (Nat.choose ℓ c : ℝ) * (ℓ + 1 : ℝ) := by
    have hcast : ((Nat.choose (ℓ + 1) c * (ℓ + 1 - c) : ℕ) : ℝ) =
        ((Nat.choose ℓ c * (ℓ + 1) : ℕ) : ℝ) :=
      congrArg Nat.cast (nat_choose_succ_mul_sub ℓ c (by omega))
    push_cast [Nat.cast_sub (by omega : c ≤ ℓ + 1)] at hcast
    exact hcast
  have hstep : (ℓ + 2 : ℝ) * (Nat.choose (ℓ + 1) c : ℝ) * r ^ (ℓ + 1) =
      (((ℓ + 2 : ℝ) / (ℓ + 1 : ℝ)) * ((ℓ + 1 : ℝ) / ((ℓ + 1 : ℝ) - (c : ℝ))) * r) *
        ((ℓ + 1 : ℝ) * (Nat.choose ℓ c : ℝ) * r ^ ℓ) := by
    have hch1 : (Nat.choose (ℓ + 1) c : ℝ) =
        (Nat.choose ℓ c : ℝ) * (ℓ + 1 : ℝ) / ((ℓ + 1 : ℝ) - (c : ℝ)) := by
      rw [eq_div_iff hden_pos.ne']
      exact hchoose
    rw [hch1, pow_succ]
    field_simp [hℓ1_pos.ne', hden_pos.ne']
  rw [hstep]
  exact mul_le_mul_of_nonneg_right hratio.le (by positivity)

/-- Summability of `choose ℓ c * r ^ ℓ` for `0 ≤ r < 1`. -/
theorem summable_choose_mul_pow (c : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun ℓ : ℕ ↦ ((Nat.choose ℓ c : ℝ) * r ^ ℓ)) := by
  refine (summable_succ_mul_choose_mul_pow c hr0 hr1).of_nonneg_of_le
    (fun ℓ ↦ by positivity) (fun ℓ ↦ ?_)
  have h1 : (1 : ℝ) ≤ (ℓ + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  nlinarith [show (0 : ℝ) ≤ (Nat.choose ℓ c : ℝ) * r ^ ℓ by positivity]

/-- `∑' ℓ : ℕ, r ^ (ℓ + 1) = r / (1 - r)` for `|r| < 1`. -/
theorem tsum_pow_succ_of_abs_lt_one {r : ℝ} (hr : |r| < 1) :
    (∑' ℓ : ℕ, r ^ (ℓ + 1)) = r / (1 - r) := by
  have hs := hasSum_geometric_of_abs_lt_one hr
  have hmul := hs.mul_left r
  simp_rw [← pow_succ'] at hmul
  rw [hmul.tsum_eq, div_eq_mul_inv]

/-- `∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * r ^ ℓ) = 1 / (1 - r) ^ 2` for `|r| < 1`. -/
theorem tsum_succ_mul_pow_of_abs_lt_one {r : ℝ} (hr : |r| < 1) :
    (∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * r ^ ℓ)) = 1 / (1 - r) ^ 2 := by
  have hr' : ‖r‖ < 1 := by simpa [Real.norm_eq_abs] using hr
  have hs1 := hasSum_coe_mul_geometric_of_norm_lt_one hr'
  have hs2 := hasSum_geometric_of_abs_lt_one hr
  have hadd := hs1.add hs2
  have hfun : (fun ℓ : ℕ ↦ (ℓ : ℝ) * r ^ ℓ + r ^ ℓ) =
      fun ℓ : ℕ ↦ ((ℓ + 1 : ℝ) * r ^ ℓ) := by
    ext ℓ; ring
  rw [hfun] at hadd
  rw [hadd.tsum_eq]
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt (abs_lt.mp hr).2)
  field_simp [hne]
  ring

/-- `∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * r ^ (ℓ + 1)) = r / (1 - r) ^ 2` for `|r| < 1`. -/
theorem tsum_succ_mul_pow_succ_of_abs_lt_one {r : ℝ} (hr : |r| < 1) :
    (∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * r ^ (ℓ + 1))) = r / (1 - r) ^ 2 := by
  have hmul : (fun ℓ : ℕ ↦ ((ℓ + 1 : ℝ) * r ^ (ℓ + 1))) =
      fun ℓ : ℕ ↦ r * ((ℓ + 1 : ℝ) * r ^ ℓ) := by
    ext ℓ; rw [pow_succ']; ring
  rw [hmul, tsum_mul_left, tsum_succ_mul_pow_of_abs_lt_one hr]
  ring

end SeriesHelpers

section StoppingTimePMF

/-- Theoretical probability mass `ℙ(T_{n,k} = ℓ + 1)` for `(n, k) ≠ (0, 0)` and `ℓ : ℕ`. -/
def stoppingTimePmf (p : ℝ) (n k ℓ : ℕ) : ℝ :=
  (if 1 ≤ n ∧ n - 1 + k ≤ ℓ then
    (Nat.choose ℓ (n - 1) : ℝ) * p ^ n * (1 - p) ^ (ℓ + 1 - n) else 0) +
  (if 1 ≤ k ∧ n + (k - 1) ≤ ℓ then
    (Nat.choose ℓ (k - 1) : ℝ) * p ^ (ℓ + 1 - k) * (1 - p) ^ k else 0)

theorem stoppingTimePmf_def (p : ℝ) (n k ℓ : ℕ) :
    stoppingTimePmf p n k ℓ =
      (if 1 ≤ n ∧ n - 1 + k ≤ ℓ then
        (Nat.choose ℓ (n - 1) : ℝ) * p ^ n * (1 - p) ^ (ℓ + 1 - n) else 0) +
      (if 1 ≤ k ∧ n + (k - 1) ≤ ℓ then
        (Nat.choose ℓ (k - 1) : ℝ) * p ^ (ℓ + 1 - k) * (1 - p) ^ k else 0) := by
  unfold stoppingTimePmf
  rfl

lemma stoppingTimePmf_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k ℓ : ℕ) :
    0 ≤ stoppingTimePmf p n k ℓ := by
  unfold stoppingTimePmf
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

lemma stoppingTimePmf_eq_zero_of_lt {p : ℝ} {n k ℓ : ℕ} (hℓ : ℓ + 1 < n + k) :
    stoppingTimePmf p n k ℓ = 0 := by
  unfold stoppingTimePmf
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), add_zero]

lemma stoppingTimePmf_swap (p : ℝ) (n k ℓ : ℕ) :
    stoppingTimePmf (1 - p) k n ℓ = stoppingTimePmf p n k ℓ := by
  unfold stoppingTimePmf
  have h1p : 1 - (1 - p) = p := by ring
  rw [h1p, add_comm]
  congr 1
  · split_ifs with h1 h2
    · ring
    · omega
    · omega
    · rfl
  · split_ifs with h1 h2
    · ring
    · omega
    · omega
    · rfl

private lemma pow_sub_eq_inv_mul_pow {x : ℝ} (hx : x ≠ 0) {c ℓ : ℕ} (hcℓ : c ≤ ℓ) :
    x ^ (ℓ - c) = (x ^ c)⁻¹ * x ^ ℓ := by
  have hmul : x ^ c * x ^ (ℓ - c) = x ^ ℓ := by
    rw [← pow_add, Nat.add_sub_of_le hcℓ]
  calc x ^ (ℓ - c) = (x ^ c)⁻¹ * (x ^ c * x ^ (ℓ - c)) := by
        rw [inv_mul_cancel_left₀ (pow_ne_zero c hx)]
    _ = (x ^ c)⁻¹ * x ^ ℓ := by rw [hmul]

lemma summable_stoppingTimePmf {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n k : ℕ) :
    Summable (stoppingTimePmf p n k) := by
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  unfold stoppingTimePmf
  refine Summable.add ?_ ?_
  · refine (summable_choose_mul_pow (n - 1) h1p_pos.le
      (sub_lt_self 1 hp0)).mul_left (p ^ n * ((1 - p) ^ (n - 1))⁻¹) |>.of_nonneg_of_le
      (fun ℓ ↦ by split_ifs <;> positivity) (fun ℓ ↦ ?_)
    split_ifs with h
    · rcases n with _ | n
      · exact absurd h.1 (by omega)
      · have h2 : n + k ≤ ℓ := by simpa [Nat.succ_sub_one] using h.2
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
        rw [pow_sub_eq_inv_mul_pow h1p_pos.ne' (by omega)]
        exact le_of_eq (by ring)
    · positivity
  · refine (summable_choose_mul_pow (k - 1) hp0.le hp1).mul_left ((1 - p) ^ k * (p ^ (k - 1))⁻¹)
      |>.of_nonneg_of_le (fun ℓ ↦ by split_ifs <;> positivity) (fun ℓ ↦ ?_)
    split_ifs with h
    · rcases k with _ | k
      · exact absurd h.1 (by omega)
      · have h2 : n + k ≤ ℓ := by simpa [Nat.succ_sub_one] using h.2
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
        rw [pow_sub_eq_inv_mul_pow hp0.ne' (by omega)]
        exact le_of_eq (by ring)
    · positivity

lemma summable_succ_mul_stoppingTimePmf {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n k : ℕ) :
    Summable (fun ℓ : ℕ ↦ ((ℓ + 1 : ℝ) * stoppingTimePmf p n k ℓ)) := by
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  unfold stoppingTimePmf
  have hfun : (fun ℓ : ℕ ↦ ((ℓ + 1 : ℝ) *
      ((if 1 ≤ n ∧ n - 1 + k ≤ ℓ then
        (Nat.choose ℓ (n - 1) : ℝ) * p ^ n * (1 - p) ^ (ℓ + 1 - n) else 0) +
       (if 1 ≤ k ∧ n + (k - 1) ≤ ℓ then
        (Nat.choose ℓ (k - 1) : ℝ) * p ^ (ℓ + 1 - k) * (1 - p) ^ k else 0)))) =
      fun ℓ : ℕ ↦
        (if 1 ≤ n ∧ n - 1 + k ≤ ℓ then
          (ℓ + 1 : ℝ) * (Nat.choose ℓ (n - 1) : ℝ) * p ^ n * (1 - p) ^ (ℓ + 1 - n) else 0) +
        (if 1 ≤ k ∧ n + (k - 1) ≤ ℓ then
          (ℓ + 1 : ℝ) * (Nat.choose ℓ (k - 1) : ℝ) * p ^ (ℓ + 1 - k) * (1 - p) ^ k else 0) := by
    ext ℓ; split_ifs <;> ring
  rw [hfun]
  refine Summable.add ?_ ?_
  · refine (summable_succ_mul_choose_mul_pow (n - 1) h1p_pos.le
      (sub_lt_self 1 hp0)).mul_left (p ^ n * ((1 - p) ^ (n - 1))⁻¹) |>.of_nonneg_of_le
      (fun ℓ ↦ by split_ifs <;> positivity) (fun ℓ ↦ ?_)
    split_ifs with h
    · rcases n with _ | n
      · exact absurd h.1 (by omega)
      · have h2 : n + k ≤ ℓ := by simpa [Nat.succ_sub_one] using h.2
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
        rw [pow_sub_eq_inv_mul_pow h1p_pos.ne' (by omega)]
        exact le_of_eq (by ring)
    · positivity
  · refine (summable_succ_mul_choose_mul_pow (k - 1) hp0.le hp1).mul_left
      ((1 - p) ^ k * (p ^ (k - 1))⁻¹)
      |>.of_nonneg_of_le (fun ℓ ↦ by split_ifs <;> positivity) (fun ℓ ↦ ?_)
    split_ifs with h
    · rcases k with _ | k
      · exact absurd h.1 (by omega)
      · have h2 : n + k ≤ ℓ := by simpa [Nat.succ_sub_one] using h.2
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
        rw [pow_sub_eq_inv_mul_pow hp0.ne' (by omega)]
        exact le_of_eq (by ring)
    · positivity

private lemma bernoulliMeasure_singleton_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliMeasure true false ⟨p, hp0, hp1⟩ {true} = ENNReal.ofReal p := by
  rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl (by decide)]
  congr 1
  exact Subtype.ext (Real.coe_toNNReal p hp0).symm

private lemma bernoulliMeasure_singleton_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliMeasure true false ⟨p, hp0, hp1⟩ {false} = ENNReal.ofReal (1 - p) := by
  rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by decide) rfl]
  congr 1
  exact Subtype.ext (Real.coe_toNNReal (1 - p) (sub_nonneg.mpr hp1)).symm

private lemma canonicalBirthMeasure_boysCount_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ℓ a : ℕ) :
    (canonicalBirthMeasure p hp0.le hp1.le).real {ω | boysCount canonicalBirthSeq ℓ ω = a} =
      (Nat.choose ℓ a : ℝ) * p ^ a * (1 - p) ^ (ℓ - a) := by
  let ber := bernoulliMeasure true false ⟨p, hp0.le, hp1.le⟩
  let S : Finset (Finset.range ℓ → Bool) :=
    Finset.univ.filter (fun f ↦ (Finset.univ.filter (fun x ↦ f x = true)).card = a)
  have hpre : {ω : ℕ → Bool | boysCount canonicalBirthSeq ℓ ω = a} =
      (Finset.range ℓ).restrict ⁻¹' (S : Set (Finset.range ℓ → Bool)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, S, boysCount_def, canonicalBirthSeq_apply, Finset.restrict]
    refine iff_of_eq (congrArg (· = a) (Finset.card_bij
      (s := (Finset.range ℓ).filter (fun i : ℕ ↦ ω i = true))
      (t := Finset.univ.filter (fun x : Finset.range ℓ ↦ ω x = true))
      (fun i hi ↦ (⟨i, (Finset.mem_filter.mp hi).1⟩ : Finset.range ℓ)) ?_ ?_ ?_))
    · intro i hi
      simp [(Finset.mem_filter.mp hi).2]
    · intro i₁ _ i₂ _ h
      exact Subtype.mk.inj h
    · rintro ⟨i, hi⟩ hmem
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, (Finset.mem_filter.mp hmem).2⟩, rfl⟩
  rw [measureReal_def, hpre,
    ← Measure.map_apply (Finset.measurable_restrict _) (Finset.measurableSet _),
    canonicalBirthMeasure_def, Measure.infinitePi_map_restrict (μ := fun _ : ℕ ↦ ber),
    ← sum_measure_singleton]
  have hterm : ∀ f ∈ S, Measure.pi (fun _ : Finset.range ℓ ↦ ber) {f} =
      ENNReal.ofReal (p ^ a * (1 - p) ^ (ℓ - a)) := by
    intro f hf
    rw [Measure.pi_singleton]
    have hca : (Finset.univ.filter (fun x : Finset.range ℓ ↦ f x = true)).card = a :=
      (Finset.mem_filter.mp hf).2
    have hcb : (Finset.univ.filter (fun x : Finset.range ℓ ↦ f x = false)).card = ℓ - a := by
      have hsdiff : (Finset.univ.filter (fun x : Finset.range ℓ ↦ f x = false)) =
          Finset.univ \ Finset.univ.filter (fun x : Finset.range ℓ ↦ f x = true) := by
        ext x
        cases f x <;> simp
      rw [hsdiff, Finset.card_sdiff]
      simp only [Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_coe, Finset.card_range]
      exact congrArg (ℓ - ·) hca
    have hprod : (∏ x : Finset.range ℓ, ber {f x}) =
        (∏ _x ∈ Finset.univ.filter (fun x : Finset.range ℓ ↦ f x = true), ENNReal.ofReal p) *
        (∏ _x ∈ Finset.univ.filter (fun x : Finset.range ℓ ↦ f x = false),
          ENNReal.ofReal (1 - p)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not
        (s := (Finset.univ : Finset (Finset.range ℓ)))
        (p := fun x ↦ f x = true) (f := fun x ↦ ber {f x})]
      congr 1
      · refine Finset.prod_congr rfl fun x hx ↦ ?_
        rw [(Finset.mem_filter.mp hx).2]
        exact bernoulliMeasure_singleton_true hp0.le hp1.le
      · refine Finset.prod_congr rfl fun x hx ↦ ?_
        have hfalse : f x = false := by
          cases hfx : f x <;> simp_all
        rw [hfalse]
        exact bernoulliMeasure_singleton_false hp0.le hp1.le
    rw [hprod, Finset.prod_const, Finset.prod_const, hca, hcb,
      ← ENNReal.ofReal_pow hp0.le, ← ENNReal.ofReal_pow (sub_nonneg.mpr hp1.le),
      ← ENNReal.ofReal_mul (by positivity)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)]
  have hcard : S.card = Nat.choose ℓ a := by
    have hbij : S.card = (Finset.univ.powersetCard a : Finset (Finset (Finset.range ℓ))).card := by
      refine Finset.card_bij
        (fun f _ ↦ Finset.univ.filter (fun x : Finset.range ℓ ↦ f x = true)) ?_ ?_ ?_
      · intro f hf
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hf).2⟩
      · intro f₁ _ f₂ _ heq
        ext x
        have hx := Finset.ext_iff.mp heq x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        cases hf1 : f₁ x <;> cases hf2 : f₂ x <;> simp_all
      · intro A hA
        refine ⟨fun x ↦ decide (x ∈ A), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have : Finset.univ.filter (fun x : Finset.range ℓ ↦ decide (x ∈ A) = true) = A := by
            ext x; simp
          rw [this, (Finset.mem_powersetCard.mp hA).2]
        · ext x; simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe, Finset.card_range]
  rw [hcard]
  ring

lemma canonicalBirthMeasure_birth_and_boysCount_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ℓ a : ℕ} (_ha : a ≤ ℓ) :
    (canonicalBirthMeasure p hp0.le hp1.le).real
        {ω | canonicalBirthSeq ℓ ω = true ∧ boysCount canonicalBirthSeq ℓ ω = a} =
      (Nat.choose ℓ a : ℝ) * p ^ (a + 1) * (1 - p) ^ (ℓ - a) := by
  let ber := bernoulliMeasure true false ⟨p, hp0.le, hp1.le⟩
  have hindep : IndepFun (fun ω : ℕ → Bool ↦ boysCount canonicalBirthSeq ℓ ω)
      (fun ω : ℕ → Bool ↦ canonicalBirthSeq ℓ ω)
      (canonicalBirthMeasure p hp0.le hp1.le) := by
    have hbase : iIndepFun (fun i (ω : ℕ → Bool) ↦ ω i)
        (Measure.infinitePi (fun _ : ℕ ↦ ber)) :=
      iIndepFun_infinitePi
        (P := fun _ : ℕ ↦ ber) (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)
    rw [canonicalBirthMeasure_def]
    have hfin := iIndepFun.indepFun_finset (Finset.range ℓ) {ℓ} (by simp) hbase
      (fun i ↦ measurable_pi_apply i)
    let f1 : (Finset.range ℓ → Bool) → ℕ :=
      fun g ↦ ((Finset.univ : Finset (Finset.range ℓ)).filter (fun x ↦ g x = true)).card
    let f2 : (({ℓ} : Finset ℕ) → Bool) → Bool := fun g ↦ g ⟨ℓ, Finset.mem_singleton_self ℓ⟩
    have hcomp : IndepFun (f1 ∘ fun ω (x : Finset.range ℓ) ↦ ω x)
        (f2 ∘ fun ω (x : ({ℓ} : Finset ℕ)) ↦ ω x)
        (Measure.infinitePi (fun _ : ℕ ↦ ber)) :=
      hfin.comp (measurable_of_countable f1) (measurable_of_countable f2)
    have heq1 : (f1 ∘ fun ω (x : Finset.range ℓ) ↦ ω x) =
        fun ω : ℕ → Bool ↦ boysCount canonicalBirthSeq ℓ ω := by
      ext ω
      simp only [Function.comp_apply, f1, boysCount_def, canonicalBirthSeq_apply]
      refine Finset.card_bij (fun x hx ↦ (x : ℕ)) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩
      · intro x₁ _ x₂ _ h
        exact Subtype.ext h
      · intro i hi
        have hmem := Finset.mem_filter.mp hi
        exact ⟨⟨i, hmem.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.2⟩, rfl⟩
    have heq2 : (f2 ∘ fun ω (x : ({ℓ} : Finset ℕ)) ↦ ω x) =
        fun ω : ℕ → Bool ↦ canonicalBirthSeq ℓ ω := by
      ext ω; simp [f2]
    rw [heq1, heq2] at hcomp
    exact hcomp
  have hinter :
      {ω : ℕ → Bool | canonicalBirthSeq ℓ ω = true ∧ boysCount canonicalBirthSeq ℓ ω = a} =
      (fun ω ↦ boysCount canonicalBirthSeq ℓ ω) ⁻¹' {a} ∩
      (fun ω ↦ canonicalBirthSeq ℓ ω) ⁻¹' {true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact and_comm
  rw [hinter, measureReal_def,
    hindep.measure_inter_preimage_eq_mul {a} {true}
      (measurableSet_singleton _) (measurableSet_singleton _),
    ENNReal.toReal_mul, ← measureReal_def]
  have hboys : (canonicalBirthMeasure p hp0.le hp1.le).real
      ((fun ω : ℕ → Bool ↦ boysCount canonicalBirthSeq ℓ ω) ⁻¹' {a}) =
      (Nat.choose ℓ a : ℝ) * p ^ a * (1 - p) ^ (ℓ - a) :=
    canonicalBirthMeasure_boysCount_eq hp0 hp1 ℓ a
  have hℓ : (canonicalBirthMeasure p hp0.le hp1.le
      ((fun ω : ℕ → Bool ↦ canonicalBirthSeq ℓ ω) ⁻¹' {true})).toReal = p := by
    have hpre : (fun ω : ℕ → Bool ↦ canonicalBirthSeq ℓ ω) ⁻¹' {true} =
        (fun ω : ℕ → Bool ↦ ω ℓ) ⁻¹' {true} := by
      ext ω; simp
    rw [hpre, ← Measure.map_apply (measurable_pi_apply ℓ) (measurableSet_singleton _),
      canonicalBirthMeasure_def, Measure.infinitePi_map_eval,
      bernoulliMeasure_singleton_true hp0.le hp1.le, ENNReal.toReal_ofReal hp0.le]
  rw [hboys, hℓ, pow_succ]
  ring

lemma canonicalBirthMeasure_birth_and_girlsCount_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ℓ b : ℕ} (hb : b ≤ ℓ) :
    (canonicalBirthMeasure p hp0.le hp1.le).real
        {ω | canonicalBirthSeq ℓ ω = false ∧ girlsCount canonicalBirthSeq ℓ ω = b} =
      (Nat.choose ℓ b : ℝ) * p ^ (ℓ - b) * (1 - p) ^ (b + 1) := by
  let ber := bernoulliMeasure true false ⟨p, hp0.le, hp1.le⟩
  have hindep : IndepFun (fun ω : ℕ → Bool ↦ girlsCount canonicalBirthSeq ℓ ω)
      (fun ω : ℕ → Bool ↦ canonicalBirthSeq ℓ ω)
      (canonicalBirthMeasure p hp0.le hp1.le) := by
    have hbase : iIndepFun (fun i (ω : ℕ → Bool) ↦ ω i)
        (Measure.infinitePi (fun _ : ℕ ↦ ber)) :=
      iIndepFun_infinitePi
        (P := fun _ : ℕ ↦ ber) (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)
    rw [canonicalBirthMeasure_def]
    have hfin := iIndepFun.indepFun_finset (Finset.range ℓ) {ℓ} (by simp) hbase
      (fun i ↦ measurable_pi_apply i)
    let f1 : (Finset.range ℓ → Bool) → ℕ :=
      fun g ↦ ((Finset.univ : Finset (Finset.range ℓ)).filter (fun x ↦ g x = false)).card
    let f2 : (({ℓ} : Finset ℕ) → Bool) → Bool := fun g ↦ g ⟨ℓ, Finset.mem_singleton_self ℓ⟩
    have hcomp : IndepFun (f1 ∘ fun ω (x : Finset.range ℓ) ↦ ω x)
        (f2 ∘ fun ω (x : ({ℓ} : Finset ℕ)) ↦ ω x)
        (Measure.infinitePi (fun _ : ℕ ↦ ber)) :=
      hfin.comp (measurable_of_countable f1) (measurable_of_countable f2)
    have heq1 : (f1 ∘ fun ω (x : Finset.range ℓ) ↦ ω x) =
        fun ω : ℕ → Bool ↦ girlsCount canonicalBirthSeq ℓ ω := by
      ext ω
      simp only [Function.comp_apply, f1, girlsCount_def, canonicalBirthSeq_apply]
      refine Finset.card_bij (fun x hx ↦ (x : ℕ)) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩
      · intro x₁ _ x₂ _ h
        exact Subtype.ext h
      · intro i hi
        have hmem := Finset.mem_filter.mp hi
        exact ⟨⟨i, hmem.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.2⟩, rfl⟩
    have heq2 : (f2 ∘ fun ω (x : ({ℓ} : Finset ℕ)) ↦ ω x) =
        fun ω : ℕ → Bool ↦ canonicalBirthSeq ℓ ω := by
      ext ω; simp [f2]
    rw [heq1, heq2] at hcomp
    exact hcomp
  have hinter :
      {ω : ℕ → Bool | canonicalBirthSeq ℓ ω = false ∧ girlsCount canonicalBirthSeq ℓ ω = b} =
      (fun ω ↦ girlsCount canonicalBirthSeq ℓ ω) ⁻¹' {b} ∩
      (fun ω ↦ canonicalBirthSeq ℓ ω) ⁻¹' {false} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact and_comm
  rw [hinter, measureReal_def,
    hindep.measure_inter_preimage_eq_mul {b} {false}
      (measurableSet_singleton _) (measurableSet_singleton _),
    ENNReal.toReal_mul, ← measureReal_def]
  have hgirls : (canonicalBirthMeasure p hp0.le hp1.le).real
      ((fun ω : ℕ → Bool ↦ girlsCount canonicalBirthSeq ℓ ω) ⁻¹' {b}) =
      (Nat.choose ℓ b : ℝ) * p ^ (ℓ - b) * (1 - p) ^ b := by
    have heq : (fun ω : ℕ → Bool ↦ girlsCount canonicalBirthSeq ℓ ω) ⁻¹' {b} =
        {ω : ℕ → Bool | boysCount canonicalBirthSeq ℓ ω = ℓ - b} := by
      ext ω
      have htot := boysCount_add_girlsCount canonicalBirthSeq ℓ ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      omega
    rw [heq, canonicalBirthMeasure_boysCount_eq hp0 hp1 ℓ (ℓ - b),
      Nat.choose_symm hb, Nat.sub_sub_self hb]
  have hℓ : (canonicalBirthMeasure p hp0.le hp1.le
      ((fun ω : ℕ → Bool ↦ canonicalBirthSeq ℓ ω) ⁻¹' {false})).toReal = 1 - p := by
    have hpre : (fun ω : ℕ → Bool ↦ canonicalBirthSeq ℓ ω) ⁻¹' {false} =
        (fun ω : ℕ → Bool ↦ ω ℓ) ⁻¹' {false} := by
      ext ω; simp
    rw [hpre, ← Measure.map_apply (measurable_pi_apply ℓ) (measurableSet_singleton _),
      canonicalBirthMeasure_def, Measure.infinitePi_map_eval,
      bernoulliMeasure_singleton_false hp0.le hp1.le, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1.le)]
  rw [hgirls, hℓ, pow_succ]
  ring

/-- Exact probability mass function of `familyStoppingTime ξ n k` under `IsBirthProcess p ξ μ`. -/
theorem IsBirthProcess.measureReal_familyStoppingTime_eq_succ
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) (n k ℓ : ℕ) :
    μ.real {ω | familyStoppingTime ξ n k ω = ((ℓ + 1 : ℕ) : ℕ∞)} =
      stoppingTimePmf p n k ℓ := by
  have hmap := h.map_seq_eq_canonical
  have hmeas_seq : Measurable (fun ω i ↦ ξ i ω) := measurable_pi_iff.mpr h.measurable
  have hmeas_can : ∀ i : ℕ, Measurable (canonicalBirthSeq i) := fun i ↦ by
    have : canonicalBirthSeq i = fun f : ℕ → Bool ↦ f i := by ext f; simp
    rw [this]
    exact measurable_pi_apply i
  have hpre_seq : {ω | familyStoppingTime ξ n k ω = ((ℓ + 1 : ℕ) : ℕ∞)} =
      (fun ω i ↦ ξ i ω) ⁻¹'
        {ω' | familyStoppingTime canonicalBirthSeq n k ω' = ((ℓ + 1 : ℕ) : ℕ∞)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, familyStoppingTime_def,
      boysCount_def, girlsCount_def, canonicalBirthSeq_apply]
  have hmeas_set : MeasurableSet {ω' : ℕ → Bool |
      familyStoppingTime canonicalBirthSeq n k ω' = ((ℓ + 1 : ℕ) : ℕ∞)} :=
    (birthFiltration canonicalBirthSeq hmeas_can).le (ℓ + 1) _
      ((isStoppingTime_familyStoppingTime canonicalBirthSeq
        hmeas_can n k).measurableSet_eq_of_countable (ℓ + 1))
  rw [measureReal_def, hpre_seq, ← Measure.map_apply hmeas_seq hmeas_set, hmap, ← measureReal_def]
  have hsplit : {ω' : ℕ → Bool |
      familyStoppingTime canonicalBirthSeq n k ω' = ((ℓ + 1 : ℕ) : ℕ∞)} =
      {ω' | 1 ≤ n ∧ canonicalBirthSeq ℓ ω' = true ∧
        boysCount canonicalBirthSeq ℓ ω' = n - 1 ∧ k ≤ girlsCount canonicalBirthSeq ℓ ω'} ∪
      {ω' | 1 ≤ k ∧ canonicalBirthSeq ℓ ω' = false ∧
        girlsCount canonicalBirthSeq ℓ ω' = k - 1 ∧ n ≤ boysCount canonicalBirthSeq ℓ ω'} := by
    ext ω'; exact familyStoppingTime_eq_succ_iff ω'
  have hdisj : Disjoint
      {ω' : ℕ → Bool | 1 ≤ n ∧ canonicalBirthSeq ℓ ω' = true ∧
        boysCount canonicalBirthSeq ℓ ω' = n - 1 ∧ k ≤ girlsCount canonicalBirthSeq ℓ ω'}
      {ω' : ℕ → Bool | 1 ≤ k ∧ canonicalBirthSeq ℓ ω' = false ∧
        girlsCount canonicalBirthSeq ℓ ω' = k - 1 ∧ n ≤ boysCount canonicalBirthSeq ℓ ω'} := by
    rw [Set.disjoint_left]
    intro ω' h1 h2
    have hb1 : canonicalBirthSeq ℓ ω' = true := h1.2.1
    have hb2 : canonicalBirthSeq ℓ ω' = false := h2.2.1
    rw [hb1] at hb2
    exact Bool.noConfusion hb2
  have hm1 : MeasurableSet
      {ω' : ℕ → Bool | 1 ≤ n ∧ canonicalBirthSeq ℓ ω' = true ∧
        boysCount canonicalBirthSeq ℓ ω' = n - 1 ∧ k ≤ girlsCount canonicalBirthSeq ℓ ω'} := by
    by_cases h1 : 1 ≤ n
    · have heq : {ω' : ℕ → Bool | 1 ≤ n ∧ canonicalBirthSeq ℓ ω' = true ∧
          boysCount canonicalBirthSeq ℓ ω' = n - 1 ∧ k ≤ girlsCount canonicalBirthSeq ℓ ω'} =
          {ω' | canonicalBirthSeq ℓ ω' = true} ∩
          ({ω' | boysCount canonicalBirthSeq ℓ ω' = n - 1} ∩
           {ω' | k ≤ girlsCount canonicalBirthSeq ℓ ω'}) := by
        ext ω'; simp [h1]
      rw [heq]
      refine (measurableSet_eq_fun (hmeas_can ℓ) measurable_const).inter ?_
      refine (measurableSet_eq_fun (measurable_boysCount _ hmeas_can ℓ) measurable_const).inter ?_
      exact measurableSet_le measurable_const (measurable_girlsCount _ hmeas_can ℓ)
    · have heq : {ω' : ℕ → Bool | 1 ≤ n ∧ canonicalBirthSeq ℓ ω' = true ∧
          boysCount canonicalBirthSeq ℓ ω' = n - 1 ∧
          k ≤ girlsCount canonicalBirthSeq ℓ ω'} = ∅ := by
        ext ω'; simp [h1]
      rw [heq]
      exact MeasurableSet.empty
  have hm2 : MeasurableSet
      {ω' : ℕ → Bool | 1 ≤ k ∧ canonicalBirthSeq ℓ ω' = false ∧
        girlsCount canonicalBirthSeq ℓ ω' = k - 1 ∧ n ≤ boysCount canonicalBirthSeq ℓ ω'} := by
    by_cases h1 : 1 ≤ k
    · have heq : {ω' : ℕ → Bool | 1 ≤ k ∧ canonicalBirthSeq ℓ ω' = false ∧
          girlsCount canonicalBirthSeq ℓ ω' = k - 1 ∧ n ≤ boysCount canonicalBirthSeq ℓ ω'} =
          {ω' | canonicalBirthSeq ℓ ω' = false} ∩
          ({ω' | girlsCount canonicalBirthSeq ℓ ω' = k - 1} ∩
           {ω' | n ≤ boysCount canonicalBirthSeq ℓ ω'}) := by
        ext ω'; simp [h1]
      rw [heq]
      refine (measurableSet_eq_fun (hmeas_can ℓ) measurable_const).inter ?_
      refine (measurableSet_eq_fun (measurable_girlsCount _ hmeas_can ℓ) measurable_const).inter ?_
      exact measurableSet_le measurable_const (measurable_boysCount _ hmeas_can ℓ)
    · have heq : {ω' : ℕ → Bool | 1 ≤ k ∧ canonicalBirthSeq ℓ ω' = false ∧
          girlsCount canonicalBirthSeq ℓ ω' = k - 1 ∧
          n ≤ boysCount canonicalBirthSeq ℓ ω'} = ∅ := by
        ext ω'; simp [h1]
      rw [heq]
      exact MeasurableSet.empty
  rw [hsplit, measureReal_union hdisj hm2]
  unfold stoppingTimePmf
  congr 1
  · by_cases hcond : 1 ≤ n ∧ n - 1 + k ≤ ℓ
    · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hcond hnot)]
      have h1 : 1 ≤ n := hcond.1
      have h2 : n - 1 + k ≤ ℓ := hcond.2
      have hset : {ω' : ℕ → Bool | 1 ≤ n ∧ canonicalBirthSeq ℓ ω' = true ∧
          boysCount canonicalBirthSeq ℓ ω' = n - 1 ∧ k ≤ girlsCount canonicalBirthSeq ℓ ω'} =
          {ω' | canonicalBirthSeq ℓ ω' = true ∧ boysCount canonicalBirthSeq ℓ ω' = n - 1} := by
        ext ω'
        simp only [Set.mem_ofPred_eq, h1, true_and]
        constructor
        · rintro ⟨ha, hb, _⟩; exact ⟨ha, hb⟩
        · rintro ⟨ha, hb⟩
          have htot := boysCount_add_girlsCount canonicalBirthSeq ℓ ω'
          exact ⟨ha, hb, by omega⟩
      have hsub_le : n - 1 ≤ ℓ := by omega
      rw [hset, canonicalBirthMeasure_birth_and_boysCount_eq h.pos h.lt_one hsub_le]
      have hpow : n - 1 + 1 = n := Nat.sub_add_cancel h1
      have hexp : ℓ - (n - 1) = ℓ + 1 - n := by omega
      rw [hpow, hexp]
    · rw [ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes hcond)]
      have hemp : {ω' : ℕ → Bool | 1 ≤ n ∧ canonicalBirthSeq ℓ ω' = true ∧
          boysCount canonicalBirthSeq ℓ ω' = n - 1 ∧
          k ≤ girlsCount canonicalBirthSeq ℓ ω'} = ∅ := by
        ext ω'
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hn, _, hb, hg⟩
        have htot := boysCount_add_girlsCount canonicalBirthSeq ℓ ω'
        omega
      rw [hemp, measureReal_empty]
  · by_cases hcond : 1 ≤ k ∧ n + (k - 1) ≤ ℓ
    · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hcond hnot)]
      have h1 : 1 ≤ k := hcond.1
      have h2 : n + (k - 1) ≤ ℓ := hcond.2
      have hset : {ω' : ℕ → Bool | 1 ≤ k ∧ canonicalBirthSeq ℓ ω' = false ∧
          girlsCount canonicalBirthSeq ℓ ω' = k - 1 ∧ n ≤ boysCount canonicalBirthSeq ℓ ω'} =
          {ω' | canonicalBirthSeq ℓ ω' = false ∧ girlsCount canonicalBirthSeq ℓ ω' = k - 1} := by
        ext ω'
        simp only [Set.mem_ofPred_eq, h1, true_and]
        constructor
        · rintro ⟨ha, hg, _⟩; exact ⟨ha, hg⟩
        · rintro ⟨ha, hg⟩
          have htot := boysCount_add_girlsCount canonicalBirthSeq ℓ ω'
          exact ⟨ha, hg, by omega⟩
      have hsub_le : k - 1 ≤ ℓ := by omega
      rw [hset, canonicalBirthMeasure_birth_and_girlsCount_eq h.pos h.lt_one hsub_le]
      have hpow : k - 1 + 1 = k := Nat.sub_add_cancel h1
      have hexp : ℓ - (k - 1) = ℓ + 1 - k := by omega
      rw [hpow, hexp]
    · rw [ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes hcond)]
      have hemp : {ω' : ℕ → Bool | 1 ≤ k ∧ canonicalBirthSeq ℓ ω' = false ∧
          girlsCount canonicalBirthSeq ℓ ω' = k - 1 ∧
          n ≤ boysCount canonicalBirthSeq ℓ ω'} = ∅ := by
        ext ω'
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hk, _, hg, hb⟩
        have htot := boysCount_add_girlsCount canonicalBirthSeq ℓ ω'
        omega
      rw [hemp, measureReal_empty]

end StoppingTimePMF

end Papers.arxiv_2408_09387
