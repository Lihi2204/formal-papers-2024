module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Abbe, Colin Sandon, Vladyslav
   Shashkov, Maryna Viazovska, "Polynomial Freiman-Ruzsa, Reed-Muller codes and Shannon
   capacity", arXiv:2411.13493 (v2), https://arxiv.org/abs/2411.13493. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.QuantileConvergence
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Binomial Asymptotics, Layer Thresholds, and Probability Inequalities (Section 5.2)

First part of Section 5.2 (`main-2.tex`, lines 1011–1214) of
Emmanuel Abbe, Colin Sandon, Vladyslav Shashkov, and Maryna Viazovska, *Polynomial Freiman-Ruzsa,
Reed-Muller codes and Shannon capacity*, `arXiv:2411.13493v2`.

We formalize cumulative binomial sums `binomSumLE`/`binomFracLE`, quantitative Berry–Esseen /
De Moivre–Laplace asymptotics, the layer average `layerAvg`, the threshold sequences `rThreshold`,
`rStar`, and `cStar`, the Claim (line 1044), Corollary `\label{r_star}` (line 1057), the below-
capacity inverse lemma `exists_eps_omega_eventually_le_floor_of_limsup_lt`, and Hoeffding's and
Doob's inequalities (lines 1131, 1196).

## Source note
- Corollary `\label{r_star}` (line 1057) states `ε ∈ (0, 1)` without requiring `ε < 1 - H(δ)` (when
  `ε ≥ 1 - H(δ)`, `1 - H(δ)/(1 - ε) ≤ 0` and `cStar` does not exist); formalized here with
  `0 < Hδ < 1` and `ε < 1 - Hδ`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2411_13493

/-! ### 1. Binomial Cumulative Sums and Berry–Esseen / De Moivre–Laplace Asymptotics -/

section BinomialAsymptotics

/-- Cumulative binomial sum `∑_{0 ≤ i ≤ m, i ≤ r} choose m i`. -/
def binomSumLE (m : ℕ) (r : ℤ) : ℕ :=
  ∑ i ∈ (range (m + 1)).filter (fun i : ℕ ↦ (i : ℤ) ≤ r), Nat.choose m i

lemma binomSumLE_def (m : ℕ) (r : ℤ) :
    binomSumLE m r = ∑ i ∈ (range (m + 1)).filter (fun i : ℕ ↦ (i : ℤ) ≤ r), Nat.choose m i := rfl

/-- Normalized cumulative binomial weight `binomSumLE m r / 2 ^ m`. -/
def binomFracLE (m : ℕ) (r : ℤ) : ℝ := (binomSumLE m r : ℝ) / (2 : ℝ) ^ m

lemma binomFracLE_def (m : ℕ) (r : ℤ) : binomFracLE m r = (binomSumLE m r : ℝ) / (2 : ℝ) ^ m := rfl

@[simp] lemma binomSumLE_of_neg (m : ℕ) {r : ℤ} (hr : r < 0) : binomSumLE m r = 0 :=
  sum_eq_zero fun _ hi ↦ by have := (mem_filter.mp hi).2; omega

@[simp] lemma binomFracLE_of_neg (m : ℕ) {r : ℤ} (hr : r < 0) : binomFracLE m r = 0 := by
  simp [binomFracLE, binomSumLE_of_neg m hr]

lemma binomSumLE_mono (m : ℕ) {r₁ r₂ : ℤ} (h : r₁ ≤ r₂) : binomSumLE m r₁ ≤ binomSumLE m r₂ :=
  sum_le_sum_of_subset fun _ hi ↦ by
    simp only [mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.trans h⟩

lemma binomFracLE_mono (m : ℕ) {r₁ r₂ : ℤ} (h : r₁ ≤ r₂) : binomFracLE m r₁ ≤ binomFracLE m r₂ :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (binomSumLE_mono m h)) (by positivity)

lemma binomSumLE_natCast (m k : ℕ) :
    binomSumLE m (k : ℤ) = ∑ i ∈ range (k + 1), Nat.choose m i := by
  unfold binomSumLE
  rw [show (range (m + 1)).filter (fun i : ℕ ↦ (i : ℤ) ≤ (k : ℤ)) = range (min (m + 1) (k + 1)) by
    ext i; simp only [mem_filter, mem_range, Int.ofNat_le, lt_min_iff]; omega]
  rcases le_total m k with hmk | hkm
  · rw [min_eq_left (Nat.succ_le_succ hmk)]
    exact sum_subset (range_mono (Nat.succ_le_succ hmk)) fun i _ hi ↦
      Nat.choose_eq_zero_of_lt (by rw [mem_range] at hi; omega)
  · rw [min_eq_right (Nat.succ_le_succ hkm)]

lemma binomSumLE_of_ge (m : ℕ) {r : ℤ} (hr : (m : ℤ) ≤ r) : binomSumLE m r = 2 ^ m := by
  rw [binomSumLE, filter_true_of_mem fun i hi ↦ by rw [mem_range] at hi; omega,
    Nat.sum_range_choose]

@[simp] lemma binomSumLE_self (m : ℕ) : binomSumLE m m = 2 ^ m := binomSumLE_of_ge m le_rfl

lemma binomSumLE_le_two_pow (m : ℕ) (r : ℤ) : binomSumLE m r ≤ 2 ^ m := by
  rw [binomSumLE, ← Nat.sum_range_choose m]; exact sum_le_sum_of_subset (filter_subset _ _)

lemma binomFracLE_nonneg (m : ℕ) (r : ℤ) : 0 ≤ binomFracLE m r := by rw [binomFracLE]; positivity

lemma binomFracLE_le_one (m : ℕ) (r : ℤ) : binomFracLE m r ≤ 1 := by
  rw [binomFracLE, div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
  exact_mod_cast binomSumLE_le_two_pow m r

@[simp] lemma binomFracLE_self (m : ℕ) : binomFracLE m m = 1 := by
  rw [binomFracLE, binomSumLE_self, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]

lemma binomSumLE_natCast_eq_add_choose (m k : ℕ) :
    binomSumLE m (k : ℤ) = binomSumLE m ((k : ℤ) - 1) + Nat.choose m k := by
  cases k with
  | zero =>
    rw [Nat.cast_zero, zero_sub, binomSumLE_of_neg m (by norm_num : (-1 : ℤ) < 0), zero_add,
      show binomSumLE m (0 : ℤ) = binomSumLE m (0 : ℕ) from rfl, binomSumLE_natCast, sum_range_one]
  | succ k =>
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring,
      binomSumLE_natCast, binomSumLE_natCast, sum_range_succ]

lemma binomFracLE_sub_pred (m k : ℕ) :
    binomFracLE m (k : ℤ) - binomFracLE m ((k : ℤ) - 1) = (Nat.choose m k : ℝ) / (2 : ℝ) ^ m := by
  rw [binomFracLE, binomFracLE, binomSumLE_natCast_eq_add_choose m k]; push_cast; ring

private def halfUnit : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private lemma inv_sqrt_two_pi_le_one : (sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ <| (Real.le_sqrt (by norm_num) (by positivity)).mpr <| by
    simp only [NNReal.coe_one, mul_one]; nlinarith [Real.pi_gt_three]

/-- `binomFracLE m r` equals `Bin(m, 1 / 2).real {k : ℕ | (k : ℤ) ≤ r}`. -/
theorem binomFracLE_eq_binomial_real (m : ℕ) (r : ℤ) :
    binomFracLE m r =
      Bin(m, (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)).real {k : ℕ | (k : ℤ) ≤ r} := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [binomFracLE_of_neg m hr, show ({k : ℕ | (k : ℤ) ≤ r} : Set ℕ) = ∅ by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; omega,
      measureReal_empty]
  · lift r to ℕ using hr
    rw [show ({k : ℕ | (k : ℤ) ≤ (r : ℤ)} : Set ℕ) = Set.Iic r by ext k; simp [Set.mem_Iic],
      binomial_real_Iic_eq_sum, binomFracLE, binomSumLE_natCast, Nat.cast_sum, sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    change (Nat.choose m i : ℝ) / (2 : ℝ) ^ m =
      (Nat.choose m i : ℝ) * (1 / 2 : ℝ) ^ i * (1 - 1 / 2 : ℝ) ^ (m - i)
    rcases le_or_gt i m with him | hmi
    · rw [mul_assoc, show (1 / 2 : ℝ) ^ i * (1 - 1 / 2 : ℝ) ^ (m - i) = ((2 : ℝ) ^ m)⁻¹ by
        rw [show (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
          ← pow_add, Nat.add_sub_of_le him, inv_pow], div_eq_mul_inv]
    · simp [Nat.choose_eq_zero_of_lt hmi]

private lemma integral_bernoulli_comp {m : ℕ} (i : Fin m) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ω : Fin m → ℕ, g (ω i : ℝ) ∂(Measure.pi fun _ : Fin m ↦ Ber((1 : ℕ), 0, halfUnit)) =
      (1 / 2 : ℝ) * g 1 + (1 / 2 : ℝ) * g 0 := by
  have hlaw := TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin m ↦ halfUnit) i
  have h1 := integral_map hlaw.aemeasurable hg.aestronglyMeasurable
  rw [hlaw.map_eq, integral_bernoulliMeasure] at h1
  change (1 / 2 : ℝ) • g 1 + (1 - 1 / 2 : ℝ) • g 0 = ∫ ω : Fin m → ℕ, g (ω i : ℝ) ∂_ at h1
  simp only [smul_eq_mul] at h1; linarith

/-- **Quantitative Berry–Esseen / De Moivre–Laplace bound**: for `m ≥ 1` and `r : ℤ`,
`|binomFracLE m r - Φ((2 r - m) / √m)| ≤ 27 / √m`. -/
theorem abs_binomFracLE_sub_cdf_gaussianReal_le {m : ℕ} (hm : 1 ≤ m) (r : ℤ) :
    |binomFracLE m r - cdf (gaussianReal 0 1) ((2 * (r : ℝ) - (m : ℝ)) / sqrt m)| ≤
      27 / sqrt m := by
  let μ : Measure (Fin m → ℕ) := Measure.pi fun _ : Fin m ↦ Ber((1 : ℕ), 0, halfUnit)
  let X : ℕ → (Fin m → ℕ) → ℝ := fun j ω ↦ if h : j < m then (ω ⟨j, h⟩ : ℝ) - 1 / 2 else 0
  have hX_meas : ∀ j < m, AEMeasurable (X j) μ := fun j hj ↦ by
    rw [show X j = fun ω ↦ (ω ⟨j, hj⟩ : ℝ) - 1 / 2 by ext ω; simp [X, hj]]
    exact ((Measurable.of_discrete.comp (measurable_pi_apply (⟨j, hj⟩ : Fin m))).sub_const
      _).aemeasurable
  have hind : iIndepFun ((range m).restrict X) μ := by
    let e : (range m) → Fin m := fun j ↦ ⟨j.1, mem_range.mp j.2⟩
    convert ((iIndepFun_eval_pi_bernoulliMeasure (Fin m) halfUnit).comp
      (fun _ k ↦ (k : ℝ) - 1 / 2) (fun _ ↦ Measurable.of_discrete)).precomp
      (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h) : Function.Injective e) using 1
    ext ⟨j, hj⟩ ω; simp [X, e, mem_range.mp hj]
  have hmcube : Measurable (fun x : ℝ ↦ |x - 1 / 2| ^ 3) :=
    ((continuous_abs.comp (continuous_id.sub continuous_const)).pow 3).measurable
  have hX_int3 : ∀ j < m, Integrable (fun ω ↦ |X j ω| ^ 3) μ := fun j hj ↦ by
    have hlaw := TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin m ↦ halfUnit)
      ⟨j, hj⟩
    rw [show (fun ω ↦ |X j ω| ^ 3) = fun ω ↦ |(ω ⟨j, hj⟩ : ℝ) - 1 / 2| ^ 3 by ext ω; simp [X, hj]]
    exact (integrable_map_measure hmcube.aestronglyMeasurable hlaw.aemeasurable).mp
      (hlaw.map_eq ▸ integrable_bernoulliMeasure _ _ _ _)
  have hB_eq : ∑ j ∈ range m, ∫ ω, X j ω ^ 2 ∂μ = (m : ℝ) / 4 := by
    rw [show ∑ j ∈ range m, ∫ ω, X j ω ^ 2 ∂μ = ∑ _j ∈ range m, (1 / 4 : ℝ) from
      sum_congr rfl fun j hj ↦ by
        simpa [μ, X, mem_range.mp hj] using (integral_bernoulli_comp
          (g := fun x : ℝ ↦ (x - 1 / 2) ^ 2) ⟨j, mem_range.mp hj⟩
          ((measurable_id.sub_const _).pow_const 2)).trans (by norm_num),
      sum_const, card_range, nsmul_eq_mul]; ring
  have hC_eq : ∑ j ∈ range m, ∫ ω, |X j ω| ^ 3 ∂μ = (m : ℝ) / 8 := by
    rw [show ∑ j ∈ range m, ∫ ω, |X j ω| ^ 3 ∂μ = ∑ _j ∈ range m, (1 / 8 : ℝ) from
      sum_congr rfl fun j hj ↦ by
        simpa [μ, X, mem_range.mp hj] using (integral_bernoulli_comp
          (g := fun x : ℝ ↦ |x - 1 / 2| ^ 3) ⟨j, mem_range.mp hj⟩ hmcube).trans
          (by norm_num),
      sum_const, card_range, nsmul_eq_mul]; ring
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsq_pos : 0 < sqrt m := sqrt_pos.mpr hm_pos
  have hbe := abs_measureReal_sum_le_sub_cdf_gaussianReal_le hX_meas hind hX_int3
    (fun j hj ↦ by simpa [μ, X, hj] using (integral_bernoulli_comp (g := fun x : ℝ ↦ x - 1 / 2)
      ⟨j, hj⟩ (measurable_id.sub_const _)).trans (by norm_num))
    (by rw [hB_eq]; positivity) ((2 * (r : ℝ) - (m : ℝ)) / sqrt m)
  have hsqrtB : sqrt (∑ j ∈ range m, ∫ ω, X j ω ^ 2 ∂μ) = sqrt m / 2 := by
    rw [hB_eq, sqrt_div hm_pos.le,
      show sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
  have hsum_X : ∀ ω : Fin m → ℕ, ∑ j ∈ range m, X j ω = ((∑ i : Fin m, ω i : ℕ) : ℝ) - m / 2 :=
    fun ω ↦ by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ if h : j < m then (ω ⟨j, h⟩ : ℝ) - 1 / 2 else 0) m,
        show (∑ i : Fin m, if h : (i : ℕ) < m then (ω ⟨i, h⟩ : ℝ) - 1 / 2 else 0) =
          ∑ i : Fin m, ((ω i : ℝ) - 1 / 2) from sum_congr rfl fun i _ ↦ by simp [i.isLt],
        sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sum]; ring
  have hsq_ne : sqrt m ≠ 0 := hsq_pos.ne'; have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hset_eq : {ω : Fin m → ℕ | (sqrt (∑ j ∈ range m, ∫ ω', X j ω' ^ 2 ∂μ))⁻¹ *
        ∑ j ∈ range m, X j ω ≤ (2 * (r : ℝ) - (m : ℝ)) / sqrt m} =
      {ω : Fin m → ℕ | ((∑ i : Fin m, ω i : ℕ) : ℤ) ≤ r} := by
    ext ω; simp only [Set.mem_ofPred_eq, hsqrtB, hsum_X]
    rw [show (sqrt m / 2)⁻¹ * (((∑ i : Fin m, ω i : ℕ) : ℝ) - (m : ℝ) / 2) =
        (2 * ((∑ i : Fin m, ω i : ℕ) : ℝ) - (m : ℝ)) / sqrt m by field_simp,
      div_le_div_iff_of_pos_right hsq_pos]
    exact ⟨fun h ↦ by exact_mod_cast (by linarith : ((∑ i : Fin m, ω i : ℕ) : ℝ) ≤ (r : ℝ)),
      fun h ↦ by
        have hle : ((∑ i : Fin m, ω i : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast h
        linarith⟩
  have hlaw_sum : HasLaw (fun ω : Fin m → ℕ ↦ ∑ i : Fin m, ω i) Bin(m, halfUnit) μ := by
    simpa [Fintype.card_fin] using hasLaw_sum_pi_bernoulliMeasure (Fin m) halfUnit
  rw [hset_eq, show μ.real {ω : Fin m → ℕ | ((∑ i : Fin m, ω i : ℕ) : ℤ) ≤ r} = binomFracLE m r by
    rw [binomFracLE_eq_binomial_real]
    exact hlaw_sum.measureReal_eq (p := fun k : ℕ ↦ (k : ℤ) ≤ r) MeasurableSet.of_discrete] at hbe
  refine hbe.trans_eq ?_
  rw [hB_eq, hC_eq, rpow_neg (by positivity), div_rpow hm_pos.le (by norm_num : (0 : ℝ) ≤ 4),
    show (4 : ℝ) ^ (3 / 2 : ℝ) = 8 by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num,
    show (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) * sqrt m by
      rw [sqrt_eq_rpow, ← rpow_one_add' hm_pos.le (by norm_num)]; norm_num, inv_div]
  field_simp

/-- **Central binomial bound**: `(Nat.choose m k : ℝ) / 2 ^ m ≤ 56 / √m` for `m ≥ 1`. -/
theorem choose_div_two_pow_le {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (Nat.choose m k : ℝ) / (2 : ℝ) ^ m ≤ 56 / sqrt m := by
  have hsq_pos : 0 < sqrt m := sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have h1 := abs_binomFracLE_sub_cdf_gaussianReal_le hm (k : ℤ); rw [Int.cast_natCast] at h1
  have h2 := abs_binomFracLE_sub_cdf_gaussianReal_le hm ((k : ℤ) - 1); rw [abs_sub_comm] at h2
  set x₁ := (2 * (k : ℝ) - (m : ℝ)) / sqrt m
  set x₂ := (2 * (((k : ℤ) - 1 : ℤ) : ℝ) - (m : ℝ)) / sqrt m
  have hlip : |cdf (gaussianReal 0 1) x₁ - cdf (gaussianReal 0 1) x₂| ≤ 2 / sqrt m :=
    ((abs_cdf_gaussianReal_sub_le 0 one_ne_zero x₁ x₂).trans
      (mul_le_of_le_one_left (abs_nonneg _) inv_sqrt_two_pi_le_one)).trans_eq <| by
      dsimp [x₁, x₂]; push_cast
      rw [show (2 * (k : ℝ) - (m : ℝ)) / sqrt m - (2 * ((k : ℝ) - 1) - (m : ℝ)) / sqrt m =
        2 / sqrt m by ring, abs_of_pos (div_pos (by norm_num) hsq_pos)]
  rw [← binomFracLE_sub_pred m k]
  linarith [(abs_le.mp h1).2, (abs_le.mp h2).2, (abs_le.mp hlip).2,
    show (27 : ℝ) / sqrt m + 27 / sqrt m + 2 / sqrt m = 56 / sqrt m by ring]

/-- Quantitative De Moivre–Laplace bound at `r = ⌊m / 2 + C √m⌋`. -/
theorem abs_binomFracLE_floor_sub_cdf_le {m : ℕ} (hm : 1 ≤ m) (C : ℝ) :
    |binomFracLE m ⌊(m : ℝ) / 2 + C * sqrt m⌋ - cdf (gaussianReal 0 1) (2 * C)| ≤ 29 / sqrt m := by
  have hsq_pos : 0 < sqrt m := sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hsq_ne : sqrt m ≠ 0 := hsq_pos.ne'; set r : ℤ := ⌊(m : ℝ) / 2 + C * sqrt m⌋
  have hlip := (abs_cdf_gaussianReal_sub_le 0 one_ne_zero
    ((2 * (r : ℝ) - (m : ℝ)) / sqrt m) (2 * C)).trans <|
    mul_le_of_le_one_left (abs_nonneg _) inv_sqrt_two_pi_le_one
  have hdiff : |(2 * (r : ℝ) - (m : ℝ)) / sqrt m - 2 * C| ≤ 2 / sqrt m := by
    rw [show (2 * (r : ℝ) - (m : ℝ)) / sqrt m - 2 * C =
      (2 * (r : ℝ) - (m : ℝ) - 2 * C * sqrt m) / sqrt m by field_simp, abs_div, abs_of_pos hsq_pos]
    exact div_le_div_of_nonneg_right (abs_le.mpr
      ⟨by linarith [Int.sub_one_lt_floor ((m : ℝ) / 2 + C * sqrt m)],
       by linarith [Int.floor_le ((m : ℝ) / 2 + C * sqrt m)]⟩) hsq_pos.le
  have h1 := abs_binomFracLE_sub_cdf_gaussianReal_le hm r
  have htri := abs_sub_le (binomFracLE m r)
    (cdf (gaussianReal 0 1) ((2 * (r : ℝ) - (m : ℝ)) / sqrt m)) (cdf (gaussianReal 0 1) (2 * C))
  linarith [show (27 : ℝ) / sqrt m + 2 / sqrt m = 29 / sqrt m by ring]

lemma tendsto_const_div_sqrt (K : ℝ) : Tendsto (fun m : ℕ ↦ K / sqrt m) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := K)).mul
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop

/-- De Moivre–Laplace limit: `binomFracLE m ⌊m / 2 + C √m⌋ → Φ(2 C)`. -/
theorem tendsto_binomFracLE_floor (C : ℝ) :
    Tendsto (fun m : ℕ ↦ binomFracLE m ⌊(m : ℝ) / 2 + C * sqrt m⌋) atTop
      (𝓝 (cdf (gaussianReal 0 1) (2 * C))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (tendsto_const_div_sqrt 29)
  filter_upwards [eventually_ge_atTop 1] with m hm
  simpa [norm_eq_abs] using abs_binomFracLE_floor_sub_cdf_le hm C

end BinomialAsymptotics

/-! ### 2. Layer Thresholds `rThreshold`, `rStar`, `cStar`, Claim, and Corollary `r_star` -/

section Thresholds

/-- Average normalized layer increment `f^{avg}_{m, r} = (a m r - a m (r - 1)) / choose m r`. -/
def layerAvg (a : ℕ → ℤ → ℝ) (m r : ℕ) : ℝ :=
  (a m (r : ℤ) - a m ((r : ℤ) - 1)) / (Nat.choose m r : ℝ)

lemma layerAvg_def (a : ℕ → ℤ → ℝ) (m r : ℕ) :
    layerAvg a m r = (a m (r : ℤ) - a m ((r : ℤ) - 1)) / (Nat.choose m r : ℝ) := rfl

/-- Largest layer `r ≤ m` with `layerAvg a m r < 1 - ε` (or `0` if none exists). -/
def rThreshold (a : ℕ → ℤ → ℝ) (m : ℕ) (ε : ℝ) : ℕ := by
  classical
  let s := (range (m + 1)).filter fun r : ℕ ↦ layerAvg a m r < 1 - ε
  exact if h : s.Nonempty then s.max' h else 0

/-- Smallest layer `r ≤ m` with `binomFracLE m r ≥ 1 - Hδ / (1 - ε)` (or `0` if none exists). -/
def rStar (Hδ : ℝ) (m : ℕ) (ε : ℝ) : ℕ := by
  classical
  let s := (range (m + 1)).filter fun r : ℕ ↦ 1 - Hδ / (1 - ε) ≤ binomFracLE m (r : ℤ)
  exact if h : s.Nonempty then s.min' h else 0

/-- Unique asymptotic Gaussian shift constant `C*(Hδ, ε) = Φ⁻¹(1 - Hδ / (1 - ε)) / 2`. -/
def cStar (Hδ ε : ℝ) : ℝ := stdNormalQuantile (1 - Hδ / (1 - ε)) / 2

lemma cdf_two_mul_cStar {Hδ ε : ℝ} (hH0 : 0 < Hδ) (hε1 : ε < 1 - Hδ) :
    cdf (gaussianReal 0 1) (2 * cStar Hδ ε) = 1 - Hδ / (1 - ε) := by
  have h1e : 0 < 1 - ε := by linarith
  have hdiv_pos : 0 < Hδ / (1 - ε) := div_pos hH0 h1e
  have hdiv_lt : Hδ / (1 - ε) < 1 := (div_lt_one h1e).mpr (by linarith)
  rw [cStar, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact cdf_gaussianReal_stdNormalQuantile (by linarith) (by linarith)

private lemma sum_Ioc_sub_pred (f : ℤ → ℝ) {r₀ m : ℕ} (hr₀ : r₀ ≤ m) :
    ∑ r ∈ Ioc r₀ m, (f (r : ℤ) - f ((r : ℤ) - 1)) = f (m : ℤ) - f (r₀ : ℤ) := by
  induction m, hr₀ using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Ioc_succ_top hk, ih, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring]; ring

private lemma sum_Ioc_choose (m : ℕ) {r₀ : ℕ} (hr₀ : r₀ ≤ m) :
    (∑ r ∈ Ioc r₀ m, (Nat.choose m r : ℝ)) = (2 : ℝ) ^ m - (binomSumLE m (r₀ : ℤ) : ℝ) := by
  have hcast : ((∑ r ∈ range (r₀ + 1), Nat.choose m r : ℕ) : ℝ) +
      ((∑ r ∈ Ioc r₀ m, Nat.choose m r : ℕ) : ℝ) = (2 : ℝ) ^ m := by
    exact_mod_cast (show (∑ r ∈ range (r₀ + 1), Nat.choose m r) +
        (∑ r ∈ Ioc r₀ m, Nat.choose m r) = 2 ^ m by
      rw [← sum_union (disjoint_left.mpr fun _ h1 h2 ↦ by
          rw [mem_range] at h1; rw [mem_Ioc] at h2; omega),
        show range (r₀ + 1) ∪ Ioc r₀ m = range (m + 1) by
          ext x; simp only [mem_union, mem_range, mem_Ioc]; omega,
        Nat.sum_range_choose])
  rw [binomSumLE_natCast]; push_cast at hcast ⊢; linarith

/-- Nonemptiness of the sub-threshold layer set `{r ≤ m | layerAvg a m r < 1 - ε}` and lower
bound `1 - Hδ / (1 - ε) ≤ binomFracLE m (rThreshold a m ε)`. -/
theorem claim_binomFracLE_rThreshold_ge {a : ℕ → ℤ → ℝ} {Hδ ε : ℝ} (m : ℕ)
    (ha_bdd : ∀ r : ℤ, 0 ≤ a m r ∧ a m r ≤ binomSumLE m r)
    (ha_top : a m m = (2 : ℝ) ^ m * Hδ) (hε1 : ε < 1 - Hδ) (hH0 : 0 < Hδ) :
    (∃ r ≤ m, layerAvg a m r < 1 - ε) ∧ 1 - Hδ / (1 - ε) ≤ binomFracLE m (rThreshold a m ε) := by
  classical
  set s := (range (m + 1)).filter fun r : ℕ ↦ layerAvg a m r < 1 - ε
  have h1e : 0 < 1 - ε := by linarith
  have ha_neg1 : a m (-1) = 0 := by
    have hb := ha_bdd (-1); rw [binomSumLE_of_neg m (by norm_num), Nat.cast_zero] at hb; linarith
  have hs_ne : s.Nonempty := by
    by_contra hne; rw [not_nonempty_iff_eq_empty] at hne
    have hsum_ge := sum_le_sum fun r (hr : r ∈ range (m + 1)) ↦ by
      have hnot : r ∉ s := by rw [hne]; exact notMem_empty r
      simp only [s, mem_filter, hr, true_and, not_lt] at hnot
      exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos
        (Nat.lt_succ_iff.mp (mem_range.mp hr))))).mp hnot
    rw [← Finset.mul_sum, show ∑ r ∈ range (m + 1), (Nat.choose m r : ℝ) = (2 : ℝ) ^ m by
      exact_mod_cast Nat.sum_range_choose m, show ∑ r ∈ range (m + 1),
      (a m (r : ℤ) - a m ((r : ℤ) - 1)) = a m (m : ℤ) - a m (-1) by
        rw [show range (m + 1) = insert 0 (Ioc 0 m) by
          ext x; simp only [mem_range, mem_insert, mem_Ioc]; omega,
          sum_insert (by simp), sum_Ioc_sub_pred (a m) (Nat.zero_le m)]; simp,
      ha_neg1, sub_zero, ha_top] at hsum_ge
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
  have hr_eq : rThreshold a m ε = s.max' hs_ne := by
    unfold rThreshold; simp only [s, hs_ne, dite_true]
  set r₀ := rThreshold a m ε; have hr₀_mem : r₀ ∈ s := hr_eq ▸ max'_mem s hs_ne
  have hr₀_le : r₀ ≤ m := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hr₀_mem).1)
  refine ⟨⟨r₀, hr₀_le, (mem_filter.mp hr₀_mem).2⟩, ?_⟩
  have hsum := sum_le_sum fun r (hr : r ∈ Ioc r₀ m) ↦ by
    have hrm := (mem_Ioc.mp hr).2; have hgt := (mem_Ioc.mp hr).1
    have hnot : r ∉ s := fun hm ↦ by have := le_max' s r hm; rw [← hr_eq] at this; omega
    simp only [s, mem_filter, mem_range, Nat.lt_succ_iff, hrm, true_and, not_lt] at hnot
    exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hrm))).mp hnot
  rw [← Finset.mul_sum, sum_Ioc_choose m hr₀_le, sum_Ioc_sub_pred (a m) hr₀_le, ha_top] at hsum
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2ne : (2 : ℝ) ^ m ≠ 0 := h2pos.ne'; rw [binomFracLE]
  have hdiv : 1 - (binomSumLE m (r₀ : ℤ) : ℝ) / (2 : ℝ) ^ m ≤ Hδ / (1 - ε) := by
    rw [le_div_iff₀ h1e]
    have hmul : (1 - (binomSumLE m (r₀ : ℤ) : ℝ) / (2 : ℝ) ^ m) * (1 - ε) * (2 : ℝ) ^ m =
        (1 - ε) * ((2 : ℝ) ^ m - (binomSumLE m (r₀ : ℤ) : ℝ)) := by field_simp
    nlinarith [(ha_bdd r₀).1]
  linarith

/-- Basic characterization of `rThreshold a m ε` when `0 < Hδ` and `ε < 1 - Hδ`. -/
lemma rThreshold_spec {a : ℕ → ℤ → ℝ} {Hδ ε : ℝ} (m : ℕ)
    (ha_bdd : ∀ r : ℤ, 0 ≤ a m r ∧ a m r ≤ binomSumLE m r)
    (ha_top : a m m = (2 : ℝ) ^ m * Hδ) (hε1 : ε < 1 - Hδ) (hH0 : 0 < Hδ) :
    rThreshold a m ε ≤ m ∧ layerAvg a m (rThreshold a m ε) < 1 - ε := by
  classical
  obtain ⟨⟨r₁, hr₁m, hr₁lt⟩, _⟩ := claim_binomFracLE_rThreshold_ge m ha_bdd ha_top hε1 hH0
  set s := (range (m + 1)).filter fun r : ℕ ↦ layerAvg a m r < 1 - ε
  have hs_ne : s.Nonempty := ⟨r₁, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hr₁m), hr₁lt⟩⟩
  have hmem : rThreshold a m ε ∈ s := by
    unfold rThreshold; simp only [s, hs_ne, dite_true]; exact max'_mem s hs_ne
  exact ⟨Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hmem).1), (mem_filter.mp hmem).2⟩

/-- Basic characterization of `rStar Hδ m ε` when `0 < Hδ` and `ε < 1 - Hδ`. -/
lemma rStar_spec {Hδ ε : ℝ} (m : ℕ) (hH0 : 0 < Hδ) (hε1 : ε < 1 - Hδ) :
    rStar Hδ m ε ≤ m ∧ 1 - Hδ / (1 - ε) ≤ binomFracLE m (rStar Hδ m ε) ∧
      binomFracLE m ((rStar Hδ m ε : ℤ) - 1) < 1 - Hδ / (1 - ε) := by
  classical
  set s := (range (m + 1)).filter fun r : ℕ ↦ 1 - Hδ / (1 - ε) ≤ binomFracLE m (r : ℤ)
  have h1e : 0 < 1 - ε := by linarith
  have hdiv_pos : 0 < Hδ / (1 - ε) := div_pos hH0 h1e
  have hdiv_lt : Hδ / (1 - ε) < 1 := (div_lt_one h1e).mpr (by linarith)
  have hs_ne : s.Nonempty := ⟨m, by simp [s, hdiv_pos.le]⟩
  have hr_eq : rStar Hδ m ε = s.min' hs_ne := by unfold rStar; simp only [s, hs_ne, dite_true]
  have hmem : rStar Hδ m ε ∈ s := hr_eq ▸ min'_mem s hs_ne
  refine ⟨Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hmem).1), (mem_filter.mp hmem).2, ?_⟩
  rcases Nat.eq_zero_or_pos (rStar Hδ m ε) with h0 | hpos
  · rw [h0, Nat.cast_zero, zero_sub, binomFracLE_of_neg m (by norm_num)]; linarith
  · have hpred_not : rStar Hδ m ε - 1 ∉ s := fun h ↦ by
      have := min'_le s (rStar Hδ m ε - 1) h; rw [← hr_eq] at this; omega
    have hle_m : rStar Hδ m ε ≤ m := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hmem).1)
    simp only [s, mem_filter, mem_range, Nat.lt_succ_iff,
      show rStar Hδ m ε - 1 ≤ m by omega, true_and, not_le] at hpred_not
    rwa [show ((rStar Hδ m ε - 1 : ℕ) : ℤ) = (rStar Hδ m ε : ℤ) - 1 by omega] at hpred_not

/-- Threshold degree asymptotics (repaired with `0 < Hδ` and `ε < 1 - Hδ`): `rStar Hδ m ε`
lower-bounds `rThreshold a m ε`, satisfies `binomFracLE m (rStar Hδ m ε) → 1 - Hδ / (1 - ε)`,
and obeys `rStar Hδ m ε = m / 2 + cStar Hδ ε * √m + o(√m)` with unique coefficient `cStar`. -/
theorem corollary_rStar {Hδ ε : ℝ} (hH0 : 0 < Hδ) (hε1 : ε < 1 - Hδ) :
    (∀ (a : ℕ → ℤ → ℝ) (m : ℕ),
        (∀ r : ℤ, 0 ≤ a m r ∧ a m r ≤ binomSumLE m r) → a m m = (2 : ℝ) ^ m * Hδ →
        rStar Hδ m ε ≤ rThreshold a m ε) ∧
      Tendsto (fun m : ℕ ↦ binomFracLE m (rStar Hδ m ε)) atTop (𝓝 (1 - Hδ / (1 - ε))) ∧
      (Tendsto (fun m : ℕ ↦ ((rStar Hδ m ε : ℝ) - (m : ℝ) / 2 - cStar Hδ ε * sqrt m) / sqrt m)
          atTop (𝓝 0) ∧
        ∀ C : ℝ, Tendsto (fun m : ℕ ↦ ((rStar Hδ m ε : ℝ) - (m : ℝ) / 2 - C * sqrt m) / sqrt m)
            atTop (𝓝 0) → C = cStar Hδ ε) := by
  set p : ℝ := 1 - Hδ / (1 - ε)
  have hpart2 : Tendsto (fun m : ℕ ↦ binomFracLE m (rStar Hδ m ε)) atTop (𝓝 p) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (tendsto_const_div_sqrt 56)
    filter_upwards [eventually_ge_atTop 1] with m hm
    obtain ⟨_, hge, hlt⟩ := rStar_spec m hH0 hε1
    rw [norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hge)]
    linarith [binomFracLE_sub_pred m (rStar Hδ m ε), choose_div_two_pow_le hm (rStar Hδ m ε)]
  have hpart3a : Tendsto (fun m : ℕ ↦
      ((rStar Hδ m ε : ℝ) - (m : ℝ) / 2 - cStar Hδ ε * sqrt m) / sqrt m) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro η hη
    have hstrict := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
    have hcdf_eq : cdf (gaussianReal 0 1) (2 * cStar Hδ ε) = p := cdf_two_mul_cStar hH0 hε1
    have hcdf_tend : Tendsto (fun m : ℕ ↦
        cdf (gaussianReal 0 1) ((2 * (rStar Hδ m ε : ℝ) - (m : ℝ)) / sqrt m)) atTop (𝓝 p) := by
      have hbe0 : Tendsto (fun m : ℕ ↦
          cdf (gaussianReal 0 1) ((2 * (rStar Hδ m ε : ℝ) - (m : ℝ)) / sqrt m) -
            binomFracLE m (rStar Hδ m ε)) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (tendsto_const_div_sqrt 27)
        filter_upwards [eventually_ge_atTop 1] with m hm
        rw [norm_eq_abs, abs_sub_comm]
        simpa only [Int.cast_natCast] using
          abs_binomFracLE_sub_cdf_gaussianReal_le hm (rStar Hδ m ε)
      simpa using hbe0.add hpart2
    have hev : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧
        cdf (gaussianReal 0 1) (2 * cStar Hδ ε - 2 * η) <
          cdf (gaussianReal 0 1) ((2 * (rStar Hδ m ε : ℝ) - (m : ℝ)) / sqrt m) ∧
        cdf (gaussianReal 0 1) ((2 * (rStar Hδ m ε : ℝ) - (m : ℝ)) / sqrt m) <
          cdf (gaussianReal 0 1) (2 * cStar Hδ ε + 2 * η) := by
      filter_upwards [eventually_ge_atTop 1,
        hcdf_tend.eventually (eventually_gt_nhds (hcdf_eq ▸ hstrict (by linarith :
          2 * cStar Hδ ε - 2 * η < 2 * cStar Hδ ε))),
        hcdf_tend.eventually (eventually_lt_nhds (hcdf_eq ▸ hstrict (by linarith :
          2 * cStar Hδ ε < 2 * cStar Hδ ε + 2 * η)))] with m hm h1 h2
      exact ⟨hm, h1, h2⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    refine ⟨N, fun m hm ↦ ?_⟩; obtain ⟨hm1, hlt1, hlt2⟩ := hN m hm
    have hxm1 := hstrict.lt_iff_lt.mp hlt1; have hxm2 := hstrict.lt_iff_lt.mp hlt2
    have hsq_ne : sqrt m ≠ 0 := (sqrt_pos.mpr (Nat.cast_pos.mpr hm1)).ne'
    rw [dist_eq, sub_zero,
      show ((rStar Hδ m ε : ℝ) - (m : ℝ) / 2 - cStar Hδ ε * sqrt m) / sqrt m =
        ((2 * (rStar Hδ m ε : ℝ) - (m : ℝ)) / sqrt m - 2 * cStar Hδ ε) / 2 by field_simp, abs_lt]
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun a m ha_bdd ha_top ↦ ?_, hpart2, hpart3a, fun C hC ↦ ?_⟩
  · classical
    have hmem : rThreshold a m ε ∈ (range (m + 1)).filter
        fun r : ℕ ↦ 1 - Hδ / (1 - ε) ≤ binomFracLE m (r : ℤ) :=
      mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (rThreshold_spec m ha_bdd ha_top hε1 hH0).1),
         (claim_binomFracLE_rThreshold_ge m ha_bdd ha_top hε1 hH0).2⟩
    dsimp only [rStar]; split_ifs with hs
    · exact min'_le _ _ hmem
    · exact (hs ⟨_, hmem⟩).elim
  · have hsub := hpart3a.sub hC; rw [sub_self] at hsub
    have hconst : Tendsto (fun _ : ℕ ↦ C - cStar Hδ ε) atTop (𝓝 0) :=
      hsub.congr' <| by
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hsq : sqrt m ≠ 0 := (sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne'; field_simp; ring
    linarith [tendsto_nhds_unique tendsto_const_nhds hconst]

/-- Shifted degree index stays below `rStar Hδ (m - i - 1) ε` for `i < c * m` and `t < ω √m / 2`. -/
lemma exists_const_eventually_shift_le_rStar {Hδ ε ω : ℝ}
    (hH0 : 0 < Hδ) (hε1 : ε < 1 - Hδ) (hω0 : 0 < ω) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧
      ∀ᶠ m : ℕ in atTop, ∀ (i : ℕ) (t : ℤ), (i : ℝ) < c * (m : ℝ) → (t : ℝ) < ω * sqrt m / 2 →
        i + 1 ≤ m ∧
          ⌊(m : ℝ) / 2 + (cStar Hδ ε - ω) * sqrt m⌋ + (t - (i : ℤ)) / 2 ≤
            (rStar Hδ (m - i - 1) ε : ℤ) := by
  set C := cStar Hδ ε; have hη : 0 < ω / 4 := by linarith
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (show ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ (n : ℝ) / 2 + (C - ω / 4) * sqrt n ≤ (rStar Hδ n ε : ℝ) by
    filter_upwards [eventually_ge_atTop 1,
      (corollary_rStar hH0 hε1).2.2.1.eventually (Metric.ball_mem_nhds 0 hη)] with n hn hball
    have hsq : 0 < sqrt n := sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    rw [dist_eq, sub_zero, abs_div, abs_of_pos hsq] at hball
    exact ⟨hn, by linarith [(abs_lt.mp ((div_lt_iff₀ hsq).mp hball)).1]⟩)
  set c := min (1 / 4 : ℝ) (ω / (4 * (|C| + ω / 4 + 1)))
  have hc_bound : (|C| + ω / 4) * c ≤ ω / 4 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
    have hd : |C| + ω / 4 + 1 ≠ 0 := by positivity
    rw [show (|C| + ω / 4) * (ω / (4 * (|C| + ω / 4 + 1))) =
      (ω / 4) * ((|C| + ω / 4) / (|C| + ω / 4 + 1)) by field_simp]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  refine ⟨c, lt_min (by norm_num) (div_pos hω0 (by positivity)),
    (min_le_left _ _).trans (by norm_num), ?_⟩
  have hsq_top := tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 * N₀ + 4), hsq_top.eventually (eventually_ge_atTop 1),
    hsq_top.eventually (eventually_gt_atTop (((1 / 2 : ℝ) + (|C| + ω / 4)) / (ω / 4)))]
    with m hm hsq1 hsq2 i t hi ht
  dsimp only [Function.comp_apply] at hsq1 hsq2
  have hcm := mul_le_mul_of_nonneg_right (min_le_left (1 / 4 : ℝ) (ω / (4 * (|C| + ω / 4 + 1))))
    (Nat.cast_nonneg m)
  have hi4 : 4 * i < m := by exact_mod_cast (show (4 * (i : ℝ)) < m by linarith)
  refine ⟨by omega, ?_⟩
  set n := m - i - 1; have hn_spec := (hN₀ n (by omega)).2
  have hn_cast : (n : ℝ) = (m : ℝ) - (i : ℝ) - 1 := by
    simp only [n]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hsq_m : 0 < sqrt m := sqrt_pos.mpr hm_pos
  have hsq_diff : sqrt m - sqrt n ≤ c * sqrt m + 1 / sqrt m := by
    rw [show sqrt m - sqrt n = ((i : ℝ) + 1) / (sqrt m + sqrt n) from
      (eq_div_iff (by linarith [sqrt_nonneg n])).mpr <| by
        rw [show (sqrt m - sqrt n) * (sqrt m + sqrt n) = sqrt m ^ 2 - sqrt n ^ 2 by ring,
          sq_sqrt hm_pos.le, sq_sqrt (Nat.cast_nonneg n), hn_cast]; ring]
    calc _ ≤ ((i : ℝ) + 1) / sqrt m :=
          div_le_div_of_nonneg_left (by positivity) hsq_m (by linarith [sqrt_nonneg n])
      _ ≤ (c * (m : ℝ) + 1) / sqrt m := div_le_div_of_nonneg_right (by linarith) hsq_m.le
      _ = c * sqrt m + 1 / sqrt m := by rw [add_div, mul_div_assoc, div_sqrt]
  have hsq_nn : 0 ≤ sqrt m - sqrt n := sub_nonneg.mpr (sqrt_le_sqrt (by linarith))
  have hC_term : |(C - ω / 4) * (sqrt m - sqrt n)| ≤ (|C| + ω / 4) * (c * sqrt m + 1 / sqrt m) := by
    rw [abs_mul, abs_of_nonneg hsq_nn]
    exact mul_le_mul ((abs_sub C (ω / 4)).trans_eq (by rw [abs_of_pos hη])) hsq_diff hsq_nn
      (by positivity)
  have hediv : (((t - (i : ℤ)) / 2 : ℤ) : ℝ) ≤ ((t : ℝ) - (i : ℝ)) / 2 := by
    have : (2 : ℝ) * (((t - (i : ℤ)) / 2 : ℤ) : ℝ) ≤ (t : ℝ) - (i : ℝ) := by
      exact_mod_cast Int.mul_ediv_self_le (x := t - (i : ℤ)) (by norm_num : (2 : ℤ) ≠ 0)
    linarith
  have hdiv_le : (|C| + ω / 4) / sqrt m ≤ |C| + ω / 4 := div_le_self (by positivity) hsq1
  have hlt_sq : (1 / 2 : ℝ) + (|C| + ω / 4) < (ω / 4) * sqrt m := by
    have := (div_lt_iff₀ hη).mp hsq2; linarith
  have hm_ineq : (1 / 2 : ℝ) + (|C| + ω / 4) / sqrt m < (ω / 4) * sqrt m := by linarith
  exact_mod_cast show ((⌊(m : ℝ) / 2 + (C - ω) * sqrt m⌋ + (t - (i : ℤ)) / 2 : ℤ) : ℝ) ≤
      (rStar Hδ n ε : ℝ) by
    push_cast; have h1 := (abs_le.mp hC_term).2
    have h2 := mul_le_mul_of_nonneg_right hc_bound hsq_m.le
    have hmul : (|C| + ω / 4) * (c * sqrt m + 1 / sqrt m) =
        (|C| + ω / 4) * c * sqrt m + (|C| + ω / 4) / sqrt m := by ring
    linarith [Int.floor_le ((m : ℝ) / 2 + (C - ω) * sqrt m)]

/-- **Asymptotic inverse below capacity**: if `0 < Hδ < 1` and
`limsup (binomFracLE m (r m)) < 1 - Hδ`, then there exist `ε ∈ (0, 1 - Hδ)` and `ω ∈ (0, 1)` such
that `(r m : ℤ) ≤ ⌊m / 2 + (cStar Hδ ε - ω) * √m⌋` eventually. -/
theorem exists_eps_omega_eventually_le_floor_of_limsup_lt {Hδ : ℝ} {r : ℕ → ℕ}
    (hH0 : 0 < Hδ) (hH1 : Hδ < 1)
    (hlim : Filter.limsup (fun m : ℕ ↦ binomFracLE m (r m)) atTop < 1 - Hδ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 - Hδ ∧ ∃ ω : ℝ, 0 < ω ∧ ω < 1 ∧
      ∀ᶠ m : ℕ in atTop, (r m : ℤ) ≤ ⌊(m : ℝ) / 2 + (cStar Hδ ε - ω) * sqrt m⌋ := by
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun m : ℕ ↦ binomFracLE m (r m)) :=
    Filter.isBoundedUnder_of ⟨1, fun m ↦ binomFracLE_le_one m (r m)⟩
  have hL_nn : 0 ≤ Filter.limsup (fun m : ℕ ↦ binomFracLE m (r m)) atTop :=
    le_csInf ⟨1, Eventually.of_forall fun m ↦ binomFracLE_le_one m (r m)⟩ fun _ hb ↦ by
      obtain ⟨m, hm⟩ := hb.exists; exact (binomFracLE_nonneg m (r m)).trans hm
  set L := Filter.limsup (fun m : ℕ ↦ binomFracLE m (r m)) atTop
  set θ := (L + (1 - Hδ)) / 2; set θ' := (θ + (1 - Hδ)) / 2; set ε := 1 - Hδ / (1 - θ')
  have h1mθ' : 0 < 1 - θ' := by dsimp [θ, θ']; linarith
  have hε0 : 0 < ε := by dsimp [ε]; rw [sub_pos, div_lt_one h1mθ']; dsimp [θ, θ']; linarith
  have hε1 : ε < 1 - Hδ := by
    have : Hδ < Hδ / (1 - θ') := (lt_div_iff₀ h1mθ').mpr (by dsimp [θ, θ']; nlinarith)
    dsimp [ε]; linarith
  have hp_eq : 1 - Hδ / (1 - ε) = θ' := by
    rw [show 1 - ε = Hδ / (1 - θ') by dsimp [ε]; ring, div_div_cancel₀ hH0.ne']; ring
  set Cθ := stdNormalQuantile θ / 2; set Cε := cStar Hδ ε
  have hC_lt : Cθ < Cε := by
    dsimp [Cθ, Cε]; rw [cStar, hp_eq]
    linarith [strictMonoOn_stdNormalQuantile ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩
      ⟨by dsimp [θ, θ']; linarith, by dsimp [θ, θ']; linarith⟩
      (by dsimp [θ, θ']; linarith : θ < θ')]
  set ω := min ((Cε - Cθ) / 2) (1 / 2)
  have hcdf_gt : θ < cdf (gaussianReal 0 1) (2 * (Cε - ω)) := by
    rw [← show cdf (gaussianReal 0 1) (2 * Cθ) = θ by
      dsimp [Cθ]; rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      exact cdf_gaussianReal_stdNormalQuantile (by dsimp [θ]; linarith)
        (by dsimp [θ]; linarith)]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
      (by linarith [min_le_left ((Cε - Cθ) / 2) (1 / 2)])
  refine ⟨ε, hε0, hε1, ω, lt_min (by linarith) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  filter_upwards [Filter.eventually_lt_of_limsup_lt (by dsimp [θ]; linarith : L < θ) hbdd,
    (tendsto_binomFracLE_floor (Cε - ω)).eventually (eventually_gt_nhds hcdf_gt)] with m h1 h2
  by_contra hnot; push Not at hnot; linarith [binomFracLE_mono m hnot.le]

end Thresholds

/-! ### 3. Hoeffding's Inequality and Doob's Maximal Inequality -/

section HoeffdingAndDoob

/-- Hoeffding's upper-tail inequality for sums of independent bounded real random variables. -/
theorem hoeffding_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → ℝ} {a b : Fin n → ℝ}
    (hind : iIndepFun X P) (hmeas : ∀ i : Fin n, AEMeasurable (X i) P)
    (hbdd : ∀ i : Fin n, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (a i) (b i)) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ (∑ i : Fin n, X i ω) - ∑ i : Fin n, P[X i]} ≤
      exp (-2 * t ^ 2 / ∑ i : Fin n, (b i - a i) ^ 2) := by
  have hbound := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (hind.comp (fun (i : Fin n) (x : ℝ) ↦ x - ∫ ω', X i ω' ∂P) (fun _ ↦ measurable_id.sub_const _))
    (fun i (_ : i ∈ univ) ↦ hasSubgaussianMGF_of_mem_Icc (hmeas i) (hbdd i)) ht
  rw [show {ω | t ≤ (∑ i : Fin n, X i ω) - ∑ i : Fin n, P[X i]} =
      {ω | t ≤ ∑ i : Fin n, (X i ω - ∫ ω', X i ω' ∂P)} by ext ω; simp [sum_sub_distrib]]
  refine hbound.trans_eq ?_; congr 1
  rw [show 2 * (((∑ i : Fin n, (‖b i - a i‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) =
      (∑ i : Fin n, (b i - a i) ^ 2) / 2 by
    rw [NNReal.coe_sum]; simp_rw [show ∀ i : Fin n, (((‖b i - a i‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) =
      (b i - a i) ^ 2 / 4 from fun i ↦ by push_cast; rw [norm_eq_abs, div_pow, sq_abs]; ring,
      ← sum_div]; ring]; ring

/-- Hoeffding's lower-tail inequality for sums of independent bounded real random variables. -/
theorem hoeffding_lower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → ℝ} {a b : Fin n → ℝ}
    (hind : iIndepFun X P) (hmeas : ∀ i : Fin n, AEMeasurable (X i) P)
    (hbdd : ∀ i : Fin n, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (a i) (b i)) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (∑ i : Fin n, X i ω) - ∑ i : Fin n, P[X i] ≤ -t} ≤
      exp (-2 * t ^ 2 / ∑ i : Fin n, (b i - a i) ^ 2) := by
  have hup := hoeffding_upper (a := fun i ↦ -b i) (b := fun i ↦ -a i)
    (hind.comp (fun _ (x : ℝ) ↦ -x) (fun _ ↦ measurable_neg)) (fun i ↦ (hmeas i).neg)
    (fun i ↦ by filter_upwards [hbdd i] with ω ⟨h1, h2⟩; exact ⟨neg_le_neg h2, neg_le_neg h1⟩) ht
  rw [show {ω | (∑ i : Fin n, X i ω) - ∑ i : Fin n, P[X i] ≤ -t} =
      {ω | t ≤ (∑ i : Fin n, (-X i ω)) - ∑ i : Fin n, P[fun ω' ↦ -X i ω']} by
    ext ω; simp only [Set.mem_ofPred_eq, sum_neg_distrib, integral_neg]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
  exact hup.trans_eq <| by congr 2; exact sum_congr rfl fun _ _ ↦ by ring

/-- Doob's maximal inequality for discrete-time real submartingales. -/
theorem doob_maximal_ineq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {𝒢 : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hsub : Submartingale X 𝒢 μ) (n : ℕ) {C : ℝ} (hC : 0 < C) :
    μ.real {ω | C ≤ (range (n + 1)).sup' nonempty_range_add_one fun k ↦ X k ω} ≤
      (∫ ω, max (X n ω) 0 ∂μ) / C := by
  let Y : ℕ → Ω → ℝ := X ⊔ 0; have hY_nn : 0 ≤ Y := le_sup_right
  have hY_sub : Submartingale Y 𝒢 μ := hsub.sup (martingale_zero ℝ 𝒢 μ).submartingale
  let ε : ℝ≥0 := ⟨C, hC.le⟩; have hmax := maximal_ineq hY_sub hY_nn (ε := ε) n
  rw [← show {ω | C ≤ (range (n + 1)).sup' nonempty_range_add_one fun k ↦ X k ω} =
      {ω | (ε : ℝ) ≤ (range (n + 1)).sup' nonempty_range_add_one fun k ↦ Y k ω} by
    ext ω; simp only [Set.mem_ofPred_eq, le_sup'_iff, mem_range, ε, Y, Pi.sup_apply,
      Pi.zero_apply, le_max_iff]
    exact ⟨fun ⟨k, hk, hle⟩ ↦ ⟨k, hk, Or.inl hle⟩,
      fun ⟨k, hk, h⟩ ↦ h.elim (fun hle ↦ ⟨k, hk, hle⟩) (fun h0 ↦ (not_lt.mpr h0 hC).elim)⟩] at hmax
  have htoReal := (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top μ _)) ENNReal.ofReal_ne_top).mpr hmax
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae (ae_of_all _ fun ω ↦ hY_nn n ω))] at htoReal
  have hmul : C * μ.real _ ≤ ∫ ω, max (X n ω) 0 ∂μ := (show C * μ.real _ ≤ _ from htoReal).trans <|
    by simpa [Y] using setIntegral_le_integral (hY_sub.integrable n) (ae_of_all _ fun ω ↦ hY_nn n ω)
  exact (le_div_iff₀ hC).mpr (by linarith)

end HoeffdingAndDoob

end Papers.arxiv_2411_13493

end
