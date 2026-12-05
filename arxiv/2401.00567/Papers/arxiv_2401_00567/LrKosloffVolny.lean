module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: el Houcein el Abdalaoui, Michael Lin, "Mean
   ergodic theorems in $L^r(\mu)$ and $H^r(\mathbb T)$, $0<r<1$", arXiv:2401.00567,
   https://arxiv.org/abs/2401.00567. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00567.RokhlinNoninvertible
public import PaperLib.MeasureTheory.MeasurableSpace.CountableCocountable
public import PaperLib.SetTheory.Ordinal.CocountableMeasure

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Kosloff–Volný Divergence and Cocountable Sharpness (`arXiv:2401.00567`, §2)

Formalizes the Kosloff–Volný coboundary-closure counterexample showing that elements of
$\overline{(I - T)L^r(\mu)}$ need not have $L^r$-convergent or a.e.-convergent Cesàro averages,
together with the cocountable sharpness counterexample on
$(\mathbb{R}, \mathrm{countableCocountable})$ showing that the standard Borel / Lebesgue-space
hypothesis is essential.

## Main declarations

- `exists_inCoboundaryClosure_cesaroAvg_not_lr_or_ae_convergent`: produces
  $f \in \overline{(I - T)L^r(\mu)}$ whose Cesàro averages converge neither in $L^r(\mu)$ nor
  $\mu$-a.e.
- `cocountable_real_shift_inCoboundaryClosure_eq_zero` and
  `cocountable_real_shift_counterexample_kv`: prove that on
  $(\mathbb{R}, \mathrm{countableCocountable}\ \mathbb{R})$ with the cocountable probability
  measure and unit shift `θ(x) = x + 1` (an ergodic, aperiodic, measure-preserving probability
  system), every $f \in \overline{(I - T)L^r}$ vanishes a.e. and has $L^r$ and a.e. convergent
  Cesàro averages to $0$.

## Source correspondence

`arXiv:2401.00567`, Section 2:
- `exists_inCoboundaryClosure_cesaroAvg_not_lr_or_ae_convergent`: repaired `Proposition \ref{kv}` +
  Remark (with `[StandardBorelSpace X]`).
- `cocountable_real_shift_inCoboundaryClosure_eq_zero`,
  `cocountable_real_shift_counterexample_kv`: sharpness counterexample for `Proposition \ref{kv}`
  without a Lebesgue / standard Borel space hypothesis.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2401_00567

section KosloffVolnyAndCocountable

private def kvSeq (j : ℕ) : ℕ := 2 ^ (2 ^ (j + 1))

private lemma two_le_kvSeq (j : ℕ) : 2 ≤ kvSeq j :=
  (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by omega) Nat.one_le_two_pow)

private lemma two_pow_succ_le_kvSeq (j : ℕ) : 2 ^ (j + 1) ≤ kvSeq j :=
  Nat.pow_le_pow_right (by omega) (Nat.lt_two_pow_self (n := j + 1)).le

private noncomputable def kvBase {X : Type*} (B : ℕ → Set X) (α : ℝ) (j : ℕ) (x : X) : ℝ :=
  (kvSeq j : ℝ) ^ α⁻¹ * (B j).indicator (fun _ ↦ (1 : ℝ)) x

private noncomputable def kvPotential {X : Type*} (θ : X → X) (B : ℕ → Set X) (α : ℝ)
    (j : ℕ) (x : X) : ℝ :=
  ∑ m ∈ Finset.range (kvSeq j), (koopman θ)^[m] (kvBase B α j) x

private noncomputable def kvStep {X : Type*} (θ : X → X) (B : ℕ → Set X) (α : ℝ) (j : ℕ) :
    X → ℝ :=
  kvBase B α j - (koopman θ)^[kvSeq j] (kvBase B α j)

private lemma kvBase_measurable {X : Type*} [MeasurableSpace X] {B : ℕ → Set X}
    (hB_meas : ∀ j, MeasurableSet (B j)) (α : ℝ) (j : ℕ) : Measurable (kvBase B α j) :=
  (measurable_const.indicator (hB_meas j)).const_mul _

private lemma kvBase_abs_le {X : Type*} (B : ℕ → Set X) (α : ℝ) (j : ℕ) (x : X) :
    |kvBase B α j x| ≤ (kvSeq j : ℝ) ^ α⁻¹ := by
  dsimp only [kvBase]
  rw [abs_mul, abs_of_nonneg (by positivity),
    abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
  exact mul_le_of_le_one_right (by positivity) (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _)

private lemma kvPotential_measurable {X : Type*} [MeasurableSpace X] {θ : X → X}
    (hθ : Measurable θ) {B : ℕ → Set X} (hB_meas : ∀ j, MeasurableSet (B j)) (α : ℝ) (j : ℕ) :
    Measurable (kvPotential θ B α j) := by
  rw [show kvPotential θ B α j = fun x ↦ ∑ m ∈ Finset.range (kvSeq j),
      kvBase B α j (θ^[m] x) from funext fun x ↦ by simp only [kvPotential, koopman_iterate_apply]]
  exact Finset.measurable_sum _ fun m _ ↦ (kvBase_measurable hB_meas α j).comp (hθ.iterate m)

private lemma kvPotential_abs_le {X : Type*} (θ : X → X) (B : ℕ → Set X) (α : ℝ) (j : ℕ)
    (x : X) : |kvPotential θ B α j x| ≤ (kvSeq j : ℝ) * (kvSeq j : ℝ) ^ α⁻¹ := by
  calc |kvPotential θ B α j x|
      ≤ ∑ m ∈ Finset.range (kvSeq j), |(koopman θ)^[m] (kvBase B α j) x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ Finset.range (kvSeq j), (kvSeq j : ℝ) ^ α⁻¹ := Finset.sum_le_sum fun m _ ↦ by
        rw [koopman_iterate_apply]; exact kvBase_abs_le B α j _
    _ = (kvSeq j : ℝ) * (kvSeq j : ℝ) ^ α⁻¹ := by simp

private lemma kvStep_eq_sub_koopman {X : Type*} (θ : X → X) (B : ℕ → Set X) (α : ℝ) (j : ℕ) :
    kvStep θ B α j = kvPotential θ B α j - koopman θ (kvPotential θ B α j) := by
  ext x; dsimp only [kvStep, kvPotential, Pi.sub_apply, koopman_apply]
  rw [← Finset.sum_sub_distrib]
  have hst : ∀ m, (koopman θ)^[m] (kvBase B α j) x - (koopman θ)^[m] (kvBase B α j) (θ x) =
      (koopman θ)^[m] (kvBase B α j) x - (koopman θ)^[m + 1] (kvBase B α j) x := fun m ↦ by
    rw [koopman_iterate_apply, koopman_iterate_apply, koopman_iterate_apply,
      Function.iterate_succ_apply]
  simp_rw [hst]
  rw [Finset.sum_range_sub' (fun m ↦ (koopman θ)^[m] (kvBase B α j) x) (kvSeq j),
    Function.iterate_zero_apply]

private lemma kvStep_measurable {X : Type*} [MeasurableSpace X] {θ : X → X}
    (hθ : Measurable θ) {B : ℕ → Set X} (hB_meas : ∀ j, MeasurableSet (B j)) (α : ℝ) (j : ℕ) :
    Measurable (kvStep θ B α j) := by
  rw [show kvStep θ B α j = fun x ↦ kvBase B α j x - kvBase B α j (θ^[kvSeq j] x) from
    funext fun x ↦ by simp only [kvStep, Pi.sub_apply, koopman_iterate_apply]]
  exact (kvBase_measurable hB_meas α j).sub
    ((kvBase_measurable hB_meas α j).comp (hθ.iterate (kvSeq j)))

private lemma kvStep_norm_le {X : Type*} (θ : X → X) (B : ℕ → Set X) (α : ℝ) (j : ℕ) (x : X) :
    ‖kvStep θ B α j x‖ ≤ 2 * (kvSeq j : ℝ) ^ α⁻¹ := by
  dsimp only [kvStep, Pi.sub_apply]; rw [koopman_iterate_apply, Real.norm_eq_abs]
  exact (abs_sub _ _).trans
    (by linarith [kvBase_abs_le B α j x, kvBase_abs_le B α j (θ^[kvSeq j] x)])

private lemma kvStep_mem_coboundarySet {X : Type*} [MeasurableSpace X] {θ : X → X}
    {μ : Measure X} [IsProbabilityMeasure μ] (hθ : MeasurePreserving θ μ μ)
    {r : ℝ} (α : ℝ) (hr0 : 0 < r) {B : ℕ → Set X}
    (hB_meas : ∀ j, MeasurableSet (B j)) (j : ℕ) :
    kvStep θ B α j ∈ coboundarySet θ μ r := by
  have hgj_meas := kvPotential_measurable hθ.measurable hB_meas α j
  refine ⟨kvPotential θ B α j, ⟨hgj_meas.aestronglyMeasurable,
    (integrable_const (((kvSeq j : ℝ) * (kvSeq j : ℝ) ^ α⁻¹) ^ r)).mono'
      ((Real.continuous_rpow_const hr0.le).comp_aestronglyMeasurable
        hgj_meas.aestronglyMeasurable.norm) (ae_of_all _ fun x ↦ ?_)⟩, ae_of_all _ fun x ↦ ?_⟩
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (kvPotential_abs_le θ B α j x) hr0.le
  · rw [kvStep_eq_sub_koopman]; rfl

private lemma kvStep_lrDist_le {X : Type*} [MeasurableSpace X] {θ : X → X}
    {μ : Measure X} [IsProbabilityMeasure μ] (hθ : MeasurePreserving θ μ μ)
    {r α : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hα0 : 0 < α) (hrα : r < α)
    {B : ℕ → Set X} (hB_meas : ∀ j, MeasurableSet (B j))
    (hB_le : ∀ j, μ.real (B j) ≤ (2 * kvSeq j : ℝ)⁻¹) (j : ℕ) :
    lrDist μ r (kvStep θ B α j) 0 ≤ 2 * ((2 : ℝ) ^ (r / α - 1)) ^ (j + 1) := by
  have hdj_pos : (0 : ℝ) < kvSeq j := Nat.cast_pos.mpr (by have := two_le_kvSeq j; omega)
  have hfj_meas : Measurable (fun x ↦ ‖kvBase B α j x‖ ^ r) :=
    (kvBase_measurable hB_meas α j).norm.pow_const r
  have hfj_int : Integrable (fun x ↦ ‖kvBase B α j x‖ ^ r) μ := by
    refine (integrable_const (((kvSeq j : ℝ) ^ α⁻¹) ^ r)).mono'
      hfj_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs]
    exact Real.rpow_le_rpow (abs_nonneg _) (kvBase_abs_le B α j x) hr0.le
  have hfj_dist : lrDist μ r (kvBase B α j) 0 ≤ ((2 : ℝ) ^ (r / α - 1)) ^ (j + 1) := by
    have heq : (fun x ↦ ‖kvBase B α j x - (0 : X → ℝ) x‖ ^ r) =
        fun x ↦ ((kvSeq j : ℝ) ^ α⁻¹) ^ r * (B j).indicator (fun _ ↦ (1 : ℝ)) x := by
      ext x; dsimp only [kvBase, Pi.zero_apply]
      by_cases hx : x ∈ B j
      · simp [hx, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (kvSeq j : ℝ) ^ α⁻¹)]
      · simp [hx, Real.zero_rpow hr0.ne']
    rw [lrDist_apply, heq, integral_const_mul, integral_indicator_const _ (hB_meas j),
      smul_eq_mul, mul_one]
    have hcr : ((kvSeq j : ℝ) ^ α⁻¹) ^ r = (kvSeq j : ℝ) ^ (r / α) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_eq_div]
    have hμ_le : μ.real (B j) ≤ (kvSeq j : ℝ)⁻¹ :=
      (hB_le j).trans (inv_anti₀ hdj_pos (by linarith [Nat.cast_nonneg (α := ℝ) (kvSeq j)]))
    calc ((kvSeq j : ℝ) ^ α⁻¹) ^ r * μ.real (B j) ≤ (kvSeq j : ℝ) ^ (r / α) * (kvSeq j : ℝ)⁻¹ := by
          rw [hcr]; exact mul_le_mul_of_nonneg_left hμ_le (by positivity)
      _ = (kvSeq j : ℝ) ^ (r / α - 1) := by
          rw [Real.rpow_sub hdj_pos, Real.rpow_one, ← div_eq_mul_inv]
      _ ≤ ((2 : ℝ) ^ (r / α - 1)) ^ (j + 1) := by
          have hd_ge : (2 : ℝ) ^ (j + 1) ≤ (kvSeq j : ℝ) := by
            exact_mod_cast two_pow_succ_le_kvSeq j
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (r / α - 1)), ← Real.rpow_mul zero_le_two,
            mul_comm (r / α - 1), Real.rpow_mul zero_le_two, Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hd_ge
            (sub_nonpos.mpr ((div_le_one hα0).mpr hrα.le))
  have hkoop_dist : lrDist μ r ((koopman θ)^[kvSeq j] (kvBase B α j)) 0 =
      lrDist μ r (kvBase B α j) 0 := by
    simp only [lrDist_apply, Pi.zero_apply, sub_zero, koopman_iterate_apply]
    conv_rhs => rw [← (hθ.iterate (kvSeq j)).map_eq]
    exact (integral_map (hθ.iterate (kvSeq j)).aemeasurable
      (by rw [(hθ.iterate (kvSeq j)).map_eq]; exact hfj_meas.aestronglyMeasurable)).symm
  have hsub_eq : (fun x ↦ ‖kvStep θ B α j x - kvBase B α j x‖ ^ r) =
      fun x ↦ ‖kvBase B α j (θ^[kvSeq j] x)‖ ^ r := by ext x; simp [kvStep, koopman_iterate_apply]
  calc lrDist μ r (kvStep θ B α j) 0
      ≤ lrDist μ r (kvStep θ B α j) (kvBase B α j) + lrDist μ r (kvBase B α j) 0 :=
        lrDist_triangle hr0 hr1.le
          (by rw [hsub_eq]; exact (hθ.iterate (kvSeq j)).integrable_comp_of_integrable hfj_int)
          (by simpa using hfj_int)
    _ = lrDist μ r ((koopman θ)^[kvSeq j] (kvBase B α j)) 0 + lrDist μ r (kvBase B α j) 0 := by
        congr 1; simp only [lrDist_apply, Pi.zero_apply, sub_zero, koopman_iterate_apply]
        exact congrArg (∫ x, · x ∂μ) hsub_eq
    _ ≤ 2 * ((2 : ℝ) ^ (r / α - 1)) ^ (j + 1) := by rw [hkoop_dist]; linarith

private lemma kvSeries_memLr_and_inCoboundaryClosure {X : Type*} [MeasurableSpace X] {θ : X → X}
    {μ : Measure X} [IsProbabilityMeasure μ] (hθ : MeasurePreserving θ μ μ)
    {r α : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hα0 : 0 < α) (hrα : r < α)
    {B : ℕ → Set X} (hB_meas : ∀ j, MeasurableSet (B j))
    (hB_le : ∀ j, μ.real (B j) ≤ (2 * kvSeq j : ℝ)⁻¹) :
    MemLr μ r (fun x ↦ ∑' j : ℕ, kvStep θ B α j x) ∧
      InCoboundaryClosure θ μ r (fun x ↦ ∑' j : ℕ, kvStep θ B α j x) := by
  let u := kvStep θ B α; let f : X → ℝ := fun x ↦ ∑' j : ℕ, u j x
  have hu_meas : ∀ j, Measurable (u j) := kvStep_measurable hθ.measurable hB_meas α
  have hu_lr : ∀ j, lrDist μ r (u j) 0 ≤ 2 * ((2 : ℝ) ^ (r / α - 1)) ^ (j + 1) :=
    kvStep_lrDist_le hθ hr0 hr1 hα0 hrα hB_meas hB_le
  have hgeom_lt1 : (2 : ℝ) ^ (r / α - 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr ((div_lt_one hα0).mpr hrα))
  have hgeom_sum : Summable (fun j : ℕ ↦ 2 * ((2 : ℝ) ^ (r / α - 1)) ^ (j + 1)) :=
    ((summable_geometric_of_lt_one (by positivity) hgeom_lt1).comp_injective
      Nat.succ_injective).mul_left 2
  have hu_supp_null : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, u j x = 0 := by
    have hsum_supp : (∑' j : ℕ, μ (B j ∪ θ^[kvSeq j] ⁻¹' B j)) ≠ ⊤ := by
      have hterm_le : ∀ j : ℕ, μ (B j ∪ θ^[kvSeq j] ⁻¹' B j) ≤ (2⁻¹ : ℝ≥0∞) ^ j := fun j ↦ by
        have hle : μ (B j ∪ θ^[kvSeq j] ⁻¹' B j) ≤ 2 * μ (B j) := (measure_union_le _ _).trans_eq
          (by rw [(hθ.iterate (kvSeq j)).measure_preimage (hB_meas j).nullMeasurableSet, two_mul])
        have hreal : (μ (B j ∪ θ^[kvSeq j] ⁻¹' B j)).toReal ≤ (1 / 2 : ℝ) ^ j := by
          calc (μ (B j ∪ θ^[kvSeq j] ⁻¹' B j)).toReal ≤ 2 * μ.real (B j) := by
                have := ENNReal.toReal_mono
                  (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)) hle
                rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this
            _ ≤ 2 * (2 * kvSeq j : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (hB_le j) zero_le_two
            _ = (kvSeq j : ℝ)⁻¹ := by field_simp
            _ ≤ (1 / 2 : ℝ) ^ (j + 1) := by
                rw [one_div, inv_pow]
                exact inv_anti₀ (by positivity) (by exact_mod_cast two_pow_succ_le_kvSeq j)
            _ ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        calc μ (B j ∪ θ^[kvSeq j] ⁻¹' B j)
            = ENNReal.ofReal (μ (B j ∪ θ^[kvSeq j] ⁻¹' B j)).toReal :=
              (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
          _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := ENNReal.ofReal_le_ofReal hreal
          _ = (2⁻¹ : ℝ≥0∞) ^ j := by
              rw [ENNReal.ofReal_pow (by norm_num), one_div,
                ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hterm_le)
      rw [ENNReal.tsum_geometric]; norm_num
    filter_upwards
      [ae_eventually_notMem (s := fun j ↦ B j ∪ θ^[kvSeq j] ⁻¹' B j) hsum_supp] with x hx
    filter_upwards [hx] with j hj
    simp [u, kvStep, kvBase, koopman_iterate_apply, show x ∉ B j from fun h ↦ hj (Or.inl h),
      show θ^[kvSeq j] x ∉ B j from fun h ↦ hj (Or.inr h)]
  have hsum_cob : ∀ M : ℕ, (fun x ↦ ∑ j ∈ Finset.range M, u j x) ∈ coboundarySet θ μ r := by
    intro M; induction M with
    | zero => exact ⟨0, memLr_zero μ hr0, ae_of_all _ fun _ ↦ by simp⟩
    | succ M ih =>
      rcases ih with ⟨g₁, hg₁_mem, hg₁_eq⟩
      rcases kvStep_mem_coboundarySet hθ α hr0 hB_meas M with ⟨g₂, hg₂_mem, hg₂_eq⟩
      refine ⟨g₁ + g₂, hg₁_mem.add hr0 hr1.le hg₂_mem, ?_⟩
      filter_upwards [hg₁_eq, hg₂_eq] with x h1 h2
      dsimp only [u]; rw [Finset.sum_range_succ, h1, h2]
      simp only [Pi.add_apply, koopman_apply]; ring
  have htail_lr : ∀ N : ℕ, Integrable (fun x ↦ ‖f x - ∑ j ∈ Finset.range N, u j x‖ ^ r) μ ∧
      lrDist μ r f (fun x ↦ ∑ j ∈ Finset.range N, u j x) ≤
        ∑' j : ℕ, 2 * ((2 : ℝ) ^ (r / α - 1)) ^ (N + j + 1) := by
    intro N
    have htail_ae : (fun x ↦ ‖f x - ∑ j ∈ Finset.range N, u j x‖ ^ r) ≤ᵐ[μ]
        (fun x ↦ ∑' j : ℕ, ‖u (N + j) x‖ ^ r) := by
      filter_upwards [hu_supp_null] with x hx
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hx
      have hsumm_u : Summable (fun j ↦ u j x) := summable_of_ne_finset_zero (s := Finset.range M)
        fun j hj ↦ hM j (not_lt.mp (Finset.mem_range.not.mp hj))
      have hf_sub : f x - ∑ j ∈ Finset.range N, u j x = ∑' j : ℕ, u (N + j) x := by
        dsimp only [f]; rw [← hsumm_u.sum_add_tsum_nat_add N, add_sub_cancel_left]
        exact tsum_congr fun j ↦ by rw [Nat.add_comm]
      rw [hf_sub, tsum_eq_sum (s := Finset.range M) fun j hj ↦
        hM (N + j) (by have := Finset.mem_range.not.mp hj; omega)]
      have hfin_subadd : ∀ (S : Finset ℕ),
          ‖∑ j ∈ S, u (N + j) x‖ ^ r ≤ ∑ j ∈ S, ‖u (N + j) x‖ ^ r := by
        intro S; induction S using Finset.induction_on with
        | empty => simp [Real.zero_rpow hr0.ne']
        | @insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (norm_add_rpow_le hr0 hr1.le).trans (add_le_add_right ih _)
      exact (hfin_subadd (Finset.range M)).trans ((summable_of_ne_finset_zero (s := Finset.range M)
        fun j hj ↦ by rw [hM (N + j) (by have := Finset.mem_range.not.mp hj; omega), norm_zero,
          Real.zero_rpow hr0.ne']).sum_le_tsum (Finset.range M) fun _ _ ↦
            Real.rpow_nonneg (norm_nonneg _) _)
    have hterm_int : ∀ j : ℕ, Integrable (fun x ↦ ‖u (N + j) x‖ ^ r) μ := fun j ↦
      (integrable_const ((2 * (kvSeq (N + j) : ℝ) ^ α⁻¹) ^ r)).mono'
        ((Real.continuous_rpow_const hr0.le).comp_aestronglyMeasurable
          (hu_meas (N + j)).aestronglyMeasurable.norm) (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            exact Real.rpow_le_rpow (norm_nonneg _) (kvStep_norm_le θ B α (N + j) x) hr0.le)
    have hsum_N : Summable (fun j : ℕ ↦ 2 * ((2 : ℝ) ^ (r / α - 1)) ^ (N + j + 1)) :=
      hgeom_sum.comp_injective fun a b (h : N + a = N + b) ↦ by omega
    have hdom_int := integrable_tsum_of_nonneg
      (fun j ↦ (Real.continuous_rpow_const hr0.le).measurable.comp (hu_meas (N + j)).norm)
      (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hterm_int
      (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (fun j ↦ by simpa [lrDist_apply] using hu_lr (N + j)) hsum_N)
    refine ⟨hdom_int.1.mono' ((Real.continuous_rpow_const hr0.le).comp_aestronglyMeasurable
      ((Measurable.tsum hu_meas).sub
        (Finset.measurable_sum _ fun j _ ↦ hu_meas j)).aestronglyMeasurable.norm)
      (htail_ae.mono fun x hx ↦ by
        rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]), ?_⟩
    have hsum_lr : Summable (fun j : ℕ ↦ lrDist μ r (u (N + j)) 0) :=
      Summable.of_nonneg_of_le (fun _ ↦ lrDist_nonneg _ _ _ _) (fun j ↦ hu_lr (N + j)) hsum_N
    calc lrDist μ r f (fun x ↦ ∑ j ∈ Finset.range N, u j x)
        ≤ ∫ x, ∑' j : ℕ, ‖u (N + j) x‖ ^ r ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hdom_int.1 htail_ae
      _ = ∑' j : ℕ, lrDist μ r (u (N + j)) 0 := by
          have hfin_lint : (∑' j : ℕ, ∫⁻ x, ‖‖u (N + j) x‖ ^ r‖ₑ ∂μ) ≠ ⊤ := by
            have heq_l : ∀ j : ℕ, ∫⁻ x, ‖‖u (N + j) x‖ ^ r‖ₑ ∂μ =
                ENNReal.ofReal (lrDist μ r (u (N + j)) 0) := fun j ↦ by
              simp only [lrDist_apply, Pi.zero_apply, sub_zero, Real.eNorm_eq_ofReal_abs,
                abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
              exact (ofReal_integral_eq_lintegral_ofReal (hterm_int j)
                (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).symm
            simp_rw [heq_l]
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ lrDist_nonneg _ _ _ _) hsum_lr]
            exact ENNReal.ofReal_ne_top
          rw [integral_tsum (fun j ↦ ((Real.continuous_rpow_const hr0.le).comp_aestronglyMeasurable
            (hu_meas (N + j)).aestronglyMeasurable.norm)) hfin_lint]
          exact tsum_congr fun j ↦ by simp [lrDist_apply]
      _ ≤ ∑' j : ℕ, 2 * ((2 : ℝ) ^ (r / α - 1)) ^ (N + j + 1) :=
          hsum_lr.tsum_le_tsum (fun j ↦ hu_lr (N + j)) hsum_N
  have hf_mem : MemLr μ r f :=
    ⟨(Measurable.tsum hu_meas).aestronglyMeasurable, by simpa using (htail_lr 0).1⟩
  refine ⟨hf_mem, ⟨hf_mem, fun ε hε ↦ ?_⟩⟩
  have ht_tail : Tendsto (fun N : ℕ ↦ ∑' j : ℕ, 2 * ((2 : ℝ) ^ (r / α - 1)) ^ (N + j + 1))
      atTop (nhds 0) := by
    have hsub := tendsto_const_nhds (x := ∑' j : ℕ, 2 * ((2 : ℝ) ^ (r / α - 1)) ^ (j + 1)).sub
      hgeom_sum.hasSum.tendsto_sum_nat
    rw [sub_self] at hsub; refine hsub.congr fun N ↦ ?_
    have hsplit := hgeom_sum.sum_add_tsum_nat_add N
    have hts : (∑' j : ℕ, 2 * ((2 : ℝ) ^ (r / α - 1)) ^ (N + j + 1)) =
        ∑' i : ℕ, 2 * ((2 : ℝ) ^ (r / α - 1)) ^ (i + N + 1) := tsum_congr fun j ↦ by ring_nf
    linarith
  obtain ⟨N, hN⟩ := (ht_tail.eventually_lt_const hε).exists
  exact ⟨fun x ↦ ∑ j ∈ Finset.range N, u j x, hsum_cob N, (htail_lr N).1,
    (htail_lr N).2.trans_lt hN⟩

private def kvGoodSet {X : Type*} (θ : X → X) (B : ℕ → Set X) (m : ℕ) : Set X :=
  (⋃ i ∈ Finset.Ico 1 (kvSeq m), θ^[i] ⁻¹' B m) \
    (⋃ j > m, ⋃ s ∈ Finset.range (kvSeq m), θ^[s] ⁻¹' (B j ∪ θ^[kvSeq j] ⁻¹' B j))

private lemma kvGoodSet_measurable {X : Type*} [MeasurableSpace X] {θ : X → X}
    (hθ : Measurable θ) {B : ℕ → Set X} (hB_meas : ∀ j, MeasurableSet (B j)) (m : ℕ) :
    MeasurableSet (kvGoodSet θ B m) :=
  (Finset.measurableSet_biUnion _ fun i _ ↦ hθ.iterate i (hB_meas m)).diff
    (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
      Finset.measurableSet_biUnion _ fun s _ ↦ hθ.iterate s
        ((hB_meas j).union (hθ.iterate (kvSeq j) (hB_meas j))))

private lemma kvGoodSet_eventually_measure_ge {X : Type*} [MeasurableSpace X] {θ : X → X}
    {μ : Measure X} [IsProbabilityMeasure μ] (hθ : MeasurePreserving θ μ μ)
    {B : ℕ → Set X} (hB_meas : ∀ j, MeasurableSet (B j))
    (hB_disj : ∀ j, Pairwise (Disjoint on fun i : Fin (2 * kvSeq j) ↦ θ^[i.1] ⁻¹' B j))
    (hB_err : ∀ j, μ (Set.univ \ ⋃ i : Fin (2 * kvSeq j), θ^[i.1] ⁻¹' B j) <
      ENNReal.ofReal ((2 : ℝ) ^ (-(j + 3 : ℤ))))
    (hB_le : ∀ j, μ.real (B j) ≤ (2 * kvSeq j : ℝ)⁻¹) :
    ∀ᶠ m in atTop, (1 / 4 : ℝ) ≤ μ.real (kvGoodSet θ B m) := by
  have ht_dm : Tendsto (fun m : ℕ ↦ (kvSeq m : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
        ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1))))
  have hkv_sq : ∀ m : ℕ, kvSeq (m + 1) = (kvSeq m) ^ 2 := fun m ↦ by
    dsimp only [kvSeq]; rw [show m + 1 + 1 = (m + 1) + 1 by omega, pow_succ', mul_comm 2, pow_mul]
  have ht_ratio : Tendsto (fun m : ℕ ↦ 2 * (kvSeq m : ℝ) / (kvSeq (m + 1) : ℝ)) atTop (nhds 0) := by
    simpa using (ht_dm.const_mul 2).congr fun m ↦ by
      have hpos : (kvSeq m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := two_le_kvSeq m; omega)
      rw [hkv_sq m, Nat.cast_pow, sq]; field_simp
  filter_upwards [(ht_dm.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 16)),
    (ht_ratio.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 16))] with m hdm hrat
  have hE_ge : (5 / 16 : ℝ) ≤ μ.real (⋃ i ∈ Finset.Ico 1 (kvSeq m), θ^[i] ⁻¹' B m) := by
    rw [Measure.real, measure_biUnion_finset (fun i₁ hi₁ i₂ hi₂ hne ↦ by
      have b₁ := Finset.mem_Ico.mp hi₁; have b₂ := Finset.mem_Ico.mp hi₂
      exact hB_disj m (show (⟨i₁, by omega⟩ : Fin (2 * kvSeq m)) ≠ ⟨i₂, by omega⟩ by
        intro h; exact hne (congrArg Fin.val h))) (fun i _ ↦ hθ.measurable.iterate i (hB_meas m)),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    simp only [(hθ.iterate _).measure_preimage (hB_meas m).nullMeasurableSet,
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have herr4 : μ (Set.univ \ ⋃ j : Fin (2 * kvSeq m), θ^[j.1] ⁻¹' B m) <
        ENNReal.ofReal (1 / 4 : ℝ) := (hB_err m).trans_le (ENNReal.ofReal_le_ofReal (by
      rw [show -(m + 3 : ℤ) = -((m + 3 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))))
    have h34 : (3 / 4 : ℝ) ≤ (2 * kvSeq m : ℝ) * μ.real (B m) := by
      simpa [Nat.cast_mul, Nat.cast_ofNat] using
        rokhlin_base_measure_lower hθ (B m) (hB_meas m) (hB_disj m) herr4
    rw [Nat.cast_sub (by have := two_le_kvSeq m; omega), Nat.cast_one]
    change 5 / 16 ≤ ((kvSeq m : ℝ) - 1) * μ.real (B m)
    have hμ_le : μ.real (B m) ≤ (kvSeq m : ℝ)⁻¹ :=
      (hB_le m).trans (inv_anti₀ (Nat.cast_pos.mpr (by have := two_le_kvSeq m; omega))
        (by linarith [Nat.cast_nonneg (α := ℝ) (kvSeq m)]))
    have hμ_lt : μ.real (B m) < 1 / 16 := hμ_le.trans_lt hdm
    linarith [show ((kvSeq m : ℝ) - 1) * μ.real (B m) =
        (kvSeq m : ℝ) * μ.real (B m) - μ.real (B m) by ring,
      show 2 * (kvSeq m : ℝ) * μ.real (B m) = 2 * ((kvSeq m : ℝ) * μ.real (B m)) by ring]
  have hF_le : μ.real (⋃ j > m, ⋃ s ∈ Finset.range (kvSeq m),
      θ^[s] ⁻¹' (B j ∪ θ^[kvSeq j] ⁻¹' B j)) ≤ 1 / 16 := by
    have hrew : (⋃ j > m, ⋃ s ∈ Finset.range (kvSeq m), θ^[s] ⁻¹' (B j ∪ θ^[kvSeq j] ⁻¹' B j)) =
        ⋃ j : ℕ, ⋃ s ∈ Finset.range (kvSeq m),
          θ^[s] ⁻¹' (B (m + 1 + j) ∪ θ^[kvSeq (m + 1 + j)] ⁻¹' B (m + 1 + j)) := by
      ext x; simp only [Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨j, hj, s, hs, hx⟩ ↦ ⟨j - (m + 1), s, hs, by
        rwa [show m + 1 + (j - (m + 1)) = j by omega]⟩,
        fun ⟨j, s, hs, hx⟩ ↦ ⟨m + 1 + j, by omega, s, hs, hx⟩⟩
    rw [hrew]
    have hsum_j : Summable (fun j : ℕ ↦ (kvSeq m : ℝ) * (kvSeq (m + 1 + j) : ℝ)⁻¹) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ by
        gcongr; rw [one_div, inv_pow]; refine inv_anti₀ (pow_pos (by norm_num : (0 : ℝ) < 2) j) ?_
        have hj2 : 2 ^ j ≤ 2 ^ (m + 1 + j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast hj2.trans (two_pow_succ_le_kvSeq (m + 1 + j)))
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _)
    have htot_enn : μ (⋃ j : ℕ, ⋃ s ∈ Finset.range (kvSeq m),
        θ^[s] ⁻¹' (B (m + 1 + j) ∪ θ^[kvSeq (m + 1 + j)] ⁻¹' B (m + 1 + j))) ≤
          ENNReal.ofReal (2 * (kvSeq m : ℝ) / (kvSeq (m + 1) : ℝ)) := by
      calc μ (⋃ j : ℕ, ⋃ s ∈ Finset.range (kvSeq m),
            θ^[s] ⁻¹' (B (m + 1 + j) ∪ θ^[kvSeq (m + 1 + j)] ⁻¹' B (m + 1 + j)))
          ≤ ∑' j : ℕ, ENNReal.ofReal ((kvSeq m : ℝ) * (kvSeq (m + 1 + j) : ℝ)⁻¹) :=
            (measure_iUnion_le _).trans (tsum_le_tsum fun j ↦ by
              calc μ (⋃ s ∈ Finset.range (kvSeq m),
                    θ^[s] ⁻¹' (B (m + 1 + j) ∪ θ^[kvSeq (m + 1 + j)] ⁻¹' B (m + 1 + j)))
                  ≤ (kvSeq m : ℝ≥0∞) * (2 * μ (B (m + 1 + j))) := by
                    refine (measure_biUnion_finset_le _ _).trans ?_
                    simp only [(hθ.iterate _).measure_preimage
                      ((hB_meas _).union (hθ.measurable.iterate _ (hB_meas _))).nullMeasurableSet,
                      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                    refine mul_le_mul_right ((measure_union_le _ _).trans_eq ?_) _
                    rw [(hθ.iterate _).measure_preimage (hB_meas _).nullMeasurableSet, two_mul]
                _ ≤ ENNReal.ofReal ((kvSeq m : ℝ) * (kvSeq (m + 1 + j) : ℝ)⁻¹) := by
                    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
                      ← ENNReal.ofReal_toReal (measure_ne_top μ (B (m + 1 + j)))]
                    refine mul_le_mul_right ?_ _
                    have h2 := ENNReal.ofReal_le_ofReal
                      (mul_le_mul_of_nonneg_left (hB_le (m + 1 + j)) zero_le_two)
                    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at h2
                    exact h2.trans (ENNReal.ofReal_le_ofReal (by
                      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul])))
        _ = ENNReal.ofReal (∑' j : ℕ, (kvSeq m : ℝ) * (kvSeq (m + 1 + j) : ℝ)⁻¹) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_j).symm
        _ ≤ ENNReal.ofReal (2 * (kvSeq m : ℝ) / (kvSeq (m + 1) : ℝ)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc ∑' j : ℕ, (kvSeq m : ℝ) * (kvSeq (m + 1 + j) : ℝ)⁻¹
                ≤ ∑' j : ℕ, ((kvSeq m : ℝ) / (kvSeq (m + 1) : ℝ)) * ((1 / 2 : ℝ) ^ j) :=
                  hsum_j.tsum_le_tsum (fun j ↦ by
                    rw [div_eq_mul_inv, one_div, inv_pow, mul_assoc, ← mul_inv]
                    refine mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos
                      (Nat.cast_pos.mpr (by have := two_le_kvSeq (m + 1); omega))
                      (pow_pos (by norm_num) j)) ?_) (Nat.cast_nonneg _)
                    dsimp only [kvSeq]; exact_mod_cast by
                      rw [← pow_add]; refine Nat.pow_le_pow_right (by omega) ?_
                      have h1 : 1 ≤ 2 ^ (m + 1 + 1) := Nat.one_le_two_pow
                      have h2 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
                      calc 2 ^ (m + 1 + 1) + j ≤ 2 ^ (m + 1 + 1) * (j + 1) := by nlinarith
                        _ ≤ 2 ^ (m + 1 + 1) * 2 ^ j := Nat.mul_le_mul_left _ h2
                        _ = 2 ^ (m + 1 + j + 1) := by
                            rw [← pow_add, show m + 1 + 1 + j = m + 1 + j + 1 by omega])
                    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
              _ = 2 * (kvSeq m : ℝ) / (kvSeq (m + 1) : ℝ) := by
                  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot_enn
    rw [ENNReal.toReal_ofReal (by positivity)] at h3; exact h3.trans hrat.le
  have h1 : μ (⋃ i ∈ Finset.Ico 1 (kvSeq m), θ^[i] ⁻¹' B m) ≤
      μ (kvGoodSet θ B m) +
        μ (⋃ j > m, ⋃ s ∈ Finset.range (kvSeq m), θ^[s] ⁻¹' (B j ∪ θ^[kvSeq j] ⁻¹' B j)) :=
    (measure_mono fun x hx ↦ by
      by_cases hF : x ∈ ⋃ j > m, ⋃ s ∈ Finset.range (kvSeq m),
        θ^[s] ⁻¹' (B j ∪ θ^[kvSeq j] ⁻¹' B j)
      · exact Or.inr hF
      · exact Or.inl ⟨hx, hF⟩).trans (measure_union_le _ _)
  have h2 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
  change μ.real _ ≤ μ.real (kvGoodSet θ B m) + μ.real _ at h2; linarith

private lemma kvGoodSet_eventually_cesaroAvg_ge {X : Type*} {θ : X → X}
    {B : ℕ → Set X}
    (hB_disj : ∀ j, Pairwise (Disjoint on fun i : Fin (2 * kvSeq j) ↦ θ^[i.1] ⁻¹' B j))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ᶠ m in atTop, ∀ x ∈ kvGoodSet θ B m,
      (1 / 2 : ℝ) * ((kvSeq m : ℝ) ^ (α⁻¹ - 1)) ≤
        |cesaroAvg θ (kvSeq m) (fun y ↦ ∑' j : ℕ, kvStep θ B α j y) x| := by
  let u := kvStep θ B α; let f : X → ℝ := fun y ↦ ∑' j : ℕ, u j y
  have hprev_small : Tendsto (fun m : ℕ ↦
      (∑ j ∈ Finset.range m, 2 * (kvSeq j : ℝ) * (kvSeq j : ℝ) ^ α⁻¹) / ((kvSeq m : ℝ) ^ α⁻¹))
      atTop (nhds 0) := by
    let c : ℝ := α⁻¹ - 1
    have hc : 0 < c := sub_pos.mpr ((one_lt_inv₀ hα0).mpr hα1)
    let k : ℝ := c * Real.log 2
    have hk : 0 < k := mul_pos hc (Real.log_pos one_lt_two)
    have hdom : ∀ m : ℕ,
        (∑ j ∈ Finset.range m, 2 * (kvSeq j : ℝ) * (kvSeq j : ℝ) ^ α⁻¹) / ((kvSeq m : ℝ) ^ α⁻¹) ≤
          2 * (m : ℝ) * Real.exp (-k * (m : ℝ)) := fun m ↦ by
      let Xm : ℝ := (2 : ℝ) ^ (2 ^ m : ℕ)
      have hXm_ge1 : 1 ≤ Xm := one_le_pow₀ one_le_two
      have hXm_pos : 0 < Xm := by positivity
      have hsum_le : ∑ j ∈ Finset.range m, 2 * (kvSeq j : ℝ) * (kvSeq j : ℝ) ^ α⁻¹ ≤
          (m : ℝ) * (2 * Xm ^ (1 + α⁻¹)) := by
        calc ∑ j ∈ Finset.range m, 2 * (kvSeq j : ℝ) * (kvSeq j : ℝ) ^ α⁻¹
            ≤ ∑ _j ∈ Finset.range m, 2 * Xm ^ (1 + α⁻¹) :=
              Finset.sum_le_sum fun j hj ↦ by
                have hj_lt := Finset.mem_range.mp hj
                have hdj : (kvSeq j : ℝ) ≤ Xm := by
                  dsimp only [kvSeq, Xm]; exact_mod_cast Nat.pow_le_pow_right (by omega)
                    (Nat.pow_le_pow_right (by omega) (by omega : j + 1 ≤ m))
                rw [Real.rpow_add hXm_pos, Real.rpow_one, mul_assoc]
                exact mul_le_mul_of_nonneg_left (mul_le_mul hdj
                  (Real.rpow_le_rpow (Nat.cast_nonneg _) hdj (by positivity))
                  (by positivity) hXm_pos.le) zero_le_two
          _ = (m : ℝ) * (2 * Xm ^ (1 + α⁻¹)) := by simp
      have hdm_eq : (kvSeq m : ℝ) ^ α⁻¹ = Xm ^ (2 * α⁻¹) := by
        have h1 : (kvSeq m : ℝ) = Xm ^ (2 : ℝ) := by
          dsimp only [kvSeq, Xm]
          rw [Nat.cast_pow, Nat.cast_ofNat, show 2 ^ (m + 1) = 2 ^ m * 2 by ring, pow_mul,
            ← Real.rpow_natCast ((2 : ℝ) ^ (2 ^ m)), Nat.cast_ofNat]
        rw [h1, ← Real.rpow_mul hXm_pos.le]
      have hexp_le : Xm ^ (-c) ≤ Real.exp (-k * (m : ℝ)) := by
        have h2m_le : (2 : ℝ) ^ m ≤ Xm := by
          dsimp only [Xm]; exact_mod_cast Nat.pow_le_pow_right (by omega)
            (Nat.lt_two_pow_self (n := m)).le
        calc Xm ^ (-c) ≤ ((2 : ℝ) ^ m) ^ (-c) :=
              Real.rpow_le_rpow_of_nonpos (pow_pos zero_lt_two m) h2m_le (neg_nonpos.mpr hc.le)
          _ = Real.exp (-k * (m : ℝ)) := by
              rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul zero_le_two,
                Real.rpow_def_of_pos zero_lt_two]; congr 1; dsimp only [k]; ring
      calc (∑ j ∈ Finset.range m, 2 * (kvSeq j : ℝ) * (kvSeq j : ℝ) ^ α⁻¹) / ((kvSeq m : ℝ) ^ α⁻¹)
          ≤ ((m : ℝ) * (2 * Xm ^ (1 + α⁻¹))) / (Xm ^ (2 * α⁻¹)) := by
            rw [hdm_eq]; exact div_le_div_of_nonneg_right hsum_le (by positivity)
        _ = 2 * (m : ℝ) * Xm ^ (-c) := by
            rw [mul_div_assoc, mul_div_assoc, ← Real.rpow_sub hXm_pos,
              show 1 + α⁻¹ - 2 * α⁻¹ = -c by dsimp only [c]; ring]; ring
        _ ≤ 2 * (m : ℝ) * Real.exp (-k * (m : ℝ)) := by gcongr
    have hlim0 : Tendsto (fun m : ℕ ↦ (2 / k) * ((k * (m : ℝ)) ^ 1 * Real.exp (-(k * (m : ℝ)))))
        atTop (nhds 0) := by
      simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hk)).const_mul (2 / k)
    refine squeeze_zero (fun _ ↦ by positivity) hdom (hlim0.congr fun m ↦ ?_)
    rw [pow_one, ← neg_mul]; field_simp [hk.ne']
  filter_upwards [hprev_small.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with m hm x hxG
  have hdm_pos : (0 : ℝ) < kvSeq m := Nat.cast_pos.mpr (by have := two_le_kvSeq m; omega)
  rcases hxG with ⟨hxE, hxF⟩; simp only [Set.mem_iUnion, exists_prop] at hxE
  rcases hxE with ⟨i₀, hi₀, hxi₀⟩; have hi₀_b := Finset.mem_Ico.mp hi₀
  have hsplit_f : ∀ s ∈ Finset.range (kvSeq m),
      f (θ^[s] x) = (∑ j ∈ Finset.range m, u j (θ^[s] x)) + u m (θ^[s] x) := by
    intro s hs
    have hzero_tail : ∀ j > m, u j (θ^[s] x) = 0 := fun j hj ↦ by
      have hnot_mem : θ^[s] x ∉ B j ∪ θ^[kvSeq j] ⁻¹' B j := fun hmem ↦
        hxF (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, Set.mem_iUnion₂.mpr ⟨s, hs, hmem⟩⟩⟩)
      simp only [u, kvStep, kvBase, Pi.sub_apply, koopman_iterate_apply, Set.indicator_of_notMem
        (fun h ↦ hnot_mem (Or.inl h)), Set.indicator_of_notMem
        (fun h ↦ hnot_mem (Or.inr (Set.mem_preimage.mpr h))), mul_zero, sub_self]
    rw [show f (θ^[s] x) = ∑' j : ℕ, u j (θ^[s] x) from rfl,
      tsum_eq_sum (s := Finset.range (m + 1)) fun j hj ↦
        hzero_tail j (by have := Finset.mem_range.not.mp hj; omega), Finset.sum_range_succ]
  have havg_eq : cesaroAvg θ (kvSeq m) f x =
      (∑ j ∈ Finset.range m, cesaroAvg θ (kvSeq m) (u j) x) + cesaroAvg θ (kvSeq m) (u m) x := by
    simp_rw [cesaroAvg_apply, koopman_iterate_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl hsplit_f, Finset.sum_add_distrib, Finset.sum_comm, mul_add,
      Finset.mul_sum]
  have hum_val : cesaroAvg θ (kvSeq m) (u m) x = (kvSeq m : ℝ) ^ (α⁻¹ - 1) := by
    rw [cesaroAvg_apply]; simp_rw [koopman_iterate_apply]
    have hsum_um : ∑ s ∈ Finset.range (kvSeq m), u m (θ^[s] x) = (kvSeq m : ℝ) ^ α⁻¹ := by
      rw [Finset.sum_eq_single i₀]
      · have hne_fin : (⟨i₀, by have := hi₀_b.2; omega⟩ : Fin (2 * kvSeq m)) ≠
            ⟨kvSeq m + i₀, by have := hi₀_b.2; omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        have hnot_dm : θ^[kvSeq m] (θ^[i₀] x) ∉ B m := by
          rw [← Function.iterate_add_apply]; exact Set.disjoint_left.mp (hB_disj m hne_fin) hxi₀
        simp [u, kvStep, kvBase, koopman_iterate_apply, Set.mem_preimage.mp hxi₀, hnot_dm]
      · intro s hs hne; have hs_lt := Finset.mem_range.mp hs
        have hne1 : (⟨i₀, by have := hi₀_b.2; omega⟩ : Fin (2 * kvSeq m)) ≠ ⟨s, by omega⟩ :=
          fun h ↦ hne (congrArg Fin.val h).symm
        have hne2 : (⟨i₀, by have := hi₀_b.2; omega⟩ : Fin (2 * kvSeq m)) ≠
            ⟨kvSeq m + s, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        have h2 : θ^[kvSeq m] (θ^[s] x) ∉ B m := by
          rw [← Function.iterate_add_apply]; exact Set.disjoint_left.mp (hB_disj m hne2) hxi₀
        have h1 : θ^[s] x ∉ B m := Set.disjoint_left.mp (hB_disj m hne1) hxi₀
        simp [u, kvStep, kvBase, koopman_iterate_apply, h1, h2]
      · exact fun h ↦ absurd (Finset.mem_range.mpr hi₀_b.2) h
    rw [hsum_um, smul_eq_mul, Real.rpow_sub hdm_pos, Real.rpow_one, div_eq_mul_inv, mul_comm]
  have hprev_bd : |∑ j ∈ Finset.range m, cesaroAvg θ (kvSeq m) (u j) x| ≤
      (1 / 2 : ℝ) * ((kvSeq m : ℝ) ^ (α⁻¹ - 1)) := by
    have hstep : ∀ j ∈ Finset.range m, |cesaroAvg θ (kvSeq m) (u j) x| ≤
        (kvSeq m : ℝ)⁻¹ * (2 * (kvSeq j : ℝ) * (kvSeq j : ℝ) ^ α⁻¹) := fun j _ ↦ by
      have htel := nsmul_cesaroAvg_sub_koopman θ (kvSeq m) (kvPotential θ B α j) x
      simp only [show kvSeq m ≠ 0 by have := two_le_kvSeq m; omega, ↓reduceIte,
        smul_eq_mul, koopman_iterate_apply] at htel
      have hces_eq : cesaroAvg θ (kvSeq m) (u j) x =
          (kvSeq m : ℝ)⁻¹ * (kvPotential θ B α j x - kvPotential θ B α j (θ^[kvSeq m] x)) := by
        rw [show u j = kvPotential θ B α j - koopman θ (kvPotential θ B α j) from
          kvStep_eq_sub_koopman θ B α j, cesaroAvg_sub, ← koopman_cesaroAvg, ← htel, ← mul_assoc,
          inv_mul_cancel₀ hdm_pos.ne', one_mul]
      rw [hces_eq, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
        linarith [kvPotential_abs_le θ B α j x, kvPotential_abs_le θ B α j (θ^[kvSeq m] x)]))
        (by positivity)
    have hinv_ne : ((kvSeq m : ℝ) ^ α⁻¹) ≠ 0 := (Real.rpow_pos_of_pos hdm_pos _).ne'
    calc |∑ j ∈ Finset.range m, cesaroAvg θ (kvSeq m) (u j) x|
        ≤ ∑ j ∈ Finset.range m, |cesaroAvg θ (kvSeq m) (u j) x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range m, (kvSeq m : ℝ)⁻¹ * (2 * (kvSeq j : ℝ) * (kvSeq j : ℝ) ^ α⁻¹) :=
          Finset.sum_le_sum hstep
      _ = ((∑ j ∈ Finset.range m, 2 * (kvSeq j : ℝ) * (kvSeq j : ℝ) ^ α⁻¹) /
            ((kvSeq m : ℝ) ^ α⁻¹)) * ((kvSeq m : ℝ) ^ (α⁻¹ - 1)) := by
          rw [← Finset.mul_sum, Real.rpow_sub hdm_pos, Real.rpow_one, div_eq_mul_inv,
            div_eq_mul_inv, mul_assoc, ← mul_assoc ((kvSeq m : ℝ) ^ α⁻¹)⁻¹,
            inv_mul_cancel₀ hinv_ne, one_mul]; ring
      _ ≤ (1 / 2 : ℝ) * ((kvSeq m : ℝ) ^ (α⁻¹ - 1)) :=
          mul_le_mul_of_nonneg_right hm.le (by positivity)
  rw [havg_eq, hum_val]
  have htri := abs_sub_abs_le_abs_sub ((kvSeq m : ℝ) ^ (α⁻¹ - 1))
    (-(∑ j ∈ Finset.range m, cesaroAvg θ (kvSeq m) (u j) x))
  rw [sub_neg_eq_add, add_comm, abs_neg, abs_of_nonneg (by positivity)] at htri
  linarith

/-- For an ergodic aperiodic measure-preserving transformation `θ` on a standard Borel probability
space `(X, μ)` and `0 < r < 1`, there exists `f ∈ \overline{(I - T)L^r(μ)}` whose Cesàro
averages `M_n(T)f` converge neither in the `L^r(μ)` metric nor `μ`-a.e. -/
theorem exists_inCoboundaryClosure_cesaroAvg_not_lr_or_ae_convergent {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] {θ : X → X} {μ : Measure X}
    [IsProbabilityMeasure μ] (hθ : Ergodic θ μ) [hθ_aper : MeasureTheory.IsAperiodic θ μ]
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ f : X → ℝ, MemLr μ r f ∧ InCoboundaryClosure θ μ r f ∧
      (¬ ∃ g : X → ℝ, MemLr μ r g ∧ TendstoLr μ r (fun n ↦ cesaroAvg θ n f) g) ∧
      (¬ ∀ᵐ x ∂μ, ∃ y : ℝ, Tendsto (fun n ↦ cesaroAvg θ n f x) atTop (nhds y)) := by
  let α : ℝ := (r + 1) / 2
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hrα : r < α := by dsimp [α]; linarith
  have hα1 : α < 1 := by dsimp [α]; linarith
  obtain ⟨B, hB_meas, hB_disj, hB_err, hB_bnds⟩ := rokhlin_tower_sequence hθ
    (fun j ↦ by have := two_le_kvSeq j; omega : ∀ j, 1 ≤ 2 * kvSeq j) (by omega : 2 ≤ 3)
  have hB_le : ∀ j, μ.real (B j) ≤ (2 * kvSeq j : ℝ)⁻¹ := fun j ↦ by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using (hB_bnds j).2
  let f : X → ℝ := fun x ↦ ∑' j : ℕ, kvStep θ B α j x
  obtain ⟨hf_mem, hf_clos⟩ :=
    kvSeries_memLr_and_inCoboundaryClosure hθ.toMeasurePreserving hr0 hr1 hα0 hrα hB_meas hB_le
  have hf_meas : Measurable f := Measurable.tsum (kvStep_measurable hθ.measurable hB_meas α)
  have hG_large :=
    kvGoodSet_eventually_measure_ge hθ.toMeasurePreserving hB_meas hB_disj hB_err hB_le
  have hG_val := kvGoodSet_eventually_cesaroAvg_ge hB_disj hα0 hα1
  have hd_top : Tendsto kvSeq atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1))
  have hgrowth : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) * ((kvSeq m : ℝ) ^ (α⁻¹ - 1))) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num)
      ((tendsto_rpow_atTop (sub_pos.mpr ((one_lt_inv₀ hα0).mpr hα1))).comp
        (tendsto_natCast_atTop_atTop.comp hd_top))
  refine ⟨f, hf_mem, hf_clos, ?_, ?_⟩
  · rintro ⟨g, hg_mem, hg_lr⟩
    have hces_mem : ∀ n, MemLr μ r (cesaroAvg θ n f) := fun n ↦ by
      have hsum_mem : MemLr μ r (fun x ↦ ∑ q ∈ Finset.range n, (koopman θ)^[q] f x) := by
        induction n with
        | zero => exact memLr_zero μ hr0
        | succ n ih =>
          simp_rw [Finset.sum_range_succ]
          exact ih.add hr0 hr1.le (memLr_koopman_iterate hθ.toMeasurePreserving hf_mem n)
      have hsm := hsum_mem.smul (n : ℝ)⁻¹
      refine ⟨hsm.1.congr (ae_of_all _ fun x ↦ by simp [cesaroAvg_apply, smul_eq_mul]),
        hsm.2.congr (ae_of_all _ fun x ↦ by simp [cesaroAvg_apply, smul_eq_mul])⟩
    have hdist_top : Tendsto (fun m : ℕ ↦ lrDist μ r (cesaroAvg θ (kvSeq m) f) 0) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_
        (((tendsto_rpow_atTop hr0).comp hgrowth).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4))
      filter_upwards [hG_large, hG_val] with m hm1 hm2
      calc (1 / 4 : ℝ) * ((1 / 2 : ℝ) * ((kvSeq m : ℝ) ^ (α⁻¹ - 1))) ^ r
          ≤ μ.real (kvGoodSet θ B m) * ((1 / 2 : ℝ) * ((kvSeq m : ℝ) ^ (α⁻¹ - 1))) ^ r :=
            mul_le_mul_of_nonneg_right hm1 (by positivity)
        _ = ∫ x in kvGoodSet θ B m, ((1 / 2 : ℝ) * ((kvSeq m : ℝ) ^ (α⁻¹ - 1))) ^ r ∂μ := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ x in kvGoodSet θ B m, ‖cesaroAvg θ (kvSeq m) f x - 0‖ ^ r ∂μ := by
            simp only [sub_zero]
            exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
              (hces_mem (kvSeq m)).2.integrableOn (kvGoodSet_measurable hθ.measurable hB_meas m)
              fun x hx ↦ Real.rpow_le_rpow (by positivity) (hm2 x hx) hr0.le
        _ ≤ lrDist μ r (cesaroAvg θ (kvSeq m) f) 0 := by
            rw [lrDist_apply]; simp only [Pi.zero_apply, sub_zero]
            exact setIntegral_le_integral (hces_mem (kvSeq m)).2
              (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    obtain ⟨N, hN⟩ := (hg_lr.tendsto_lrDist.eventually_lt_const zero_lt_one).exists_forall_of_atTop
    have hbdd : ∀ᶠ m in atTop, lrDist μ r (cesaroAvg θ (kvSeq m) f) 0 ≤
        2 + lrDist μ r (cesaroAvg θ N f) 0 := by
      filter_upwards [hd_top.eventually_ge_atTop N] with m hm
      have htri1 := lrDist_triangle hr0 hr1.le ((hces_mem (kvSeq m)).sub hr0 hr1.le hg_mem).2
        (hg_mem.sub hr0 hr1.le (hces_mem N)).2
      have htri2 := lrDist_triangle hr0 hr1.le ((hces_mem (kvSeq m)).sub hr0 hr1.le (hces_mem N)).2
        ((hces_mem N).sub hr0 hr1.le (memLr_zero μ hr0)).2
      rw [lrDist_comm μ r g (cesaroAvg θ N f)] at htri1
      linarith [show lrDist μ r (cesaroAvg θ (kvSeq m) f) g < 1 from hN (kvSeq m) hm,
        show lrDist μ r (cesaroAvg θ N f) g < 1 from hN N le_rfl]
    obtain ⟨m, hm1, hm2⟩ := (hbdd.and (hdist_top.eventually_gt_atTop
      (2 + lrDist μ r (cesaroAvg θ N f) 0))).exists
    linarith
  · intro hae_conv
    let B_set : ℕ → Set X := fun M ↦ {x | ∀ m : ℕ, |cesaroAvg θ (kvSeq m) f x| ≤ (M : ℝ)}
    have hB_univ : (⋃ M : ℕ, B_set M) =ᵐ[μ] Set.univ := by
      refine eventuallyEqSet_univ.mpr ?_
      filter_upwards [hae_conv] with x ⟨y, hy⟩
      obtain ⟨M, hM⟩ := exists_nat_gt (⨆ n : ℕ, |cesaroAvg θ n f x|)
      refine Set.mem_iUnion.mpr ⟨M, fun m ↦ ?_⟩
      have hle_sup := le_ciSup hy.norm.bddAbove_range (kvSeq m)
      dsimp only [Function.comp_apply, Real.norm_eq_abs] at hle_sup; linarith
    have ht_B : Tendsto (fun M ↦ μ (B_set M)) atTop (nhds (μ (⋃ M, B_set M))) :=
      tendsto_measure_iUnion_atTop fun _ _ hM _ hx m ↦ (hx m).trans (Nat.cast_le.mpr hM)
    rw [measure_congr hB_univ, measure_univ] at ht_B
    have h78_eq : (7 / 8 : ℝ≥0∞) = ENNReal.ofReal (7 / 8 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    have h78_lt1 : (7 / 8 : ℝ≥0∞) < 1 := by
      rw [h78_eq, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    obtain ⟨M, hM⟩ := (ht_B.eventually (Ioi_mem_nhds h78_lt1)).exists
    obtain ⟨m, hm1, hm2, hm3⟩ := (hG_large.and (hG_val.and
      (hgrowth.eventually_gt_atTop (M : ℝ)))).exists
    have hdisj : Disjoint (kvGoodSet θ B m) (B_set M) := Set.disjoint_left.mpr fun x hxG hxB ↦ by
      have h1 := hm2 x hxG; have h2 := hxB m; linarith
    have hB_set_meas : MeasurableSet (B_set M) := by
      rw [show B_set M = ⋂ q : ℕ, {x | |cesaroAvg θ (kvSeq q) f x| ≤ (M : ℝ)} by ext; simp [B_set]]
      refine MeasurableSet.iInter fun q ↦ measurableSet_le ?_ measurable_const
      rw [show (fun x ↦ |cesaroAvg θ (kvSeq q) f x|) = fun x ↦
          |((kvSeq q : ℝ)⁻¹) * ∑ k ∈ Finset.range (kvSeq q), f (θ^[k] x)| from
        funext fun x ↦ by simp only [cesaroAvg_apply, koopman_iterate_apply, smul_eq_mul]]
      exact (Measurable.const_mul (Finset.measurable_sum (Finset.range (kvSeq q)) fun k _ ↦
        hf_meas.comp (hθ.measurable.iterate k)) ((kvSeq q : ℝ)⁻¹)).norm
    have hle1 : μ (kvGoodSet θ B m) + μ (B_set M) ≤ 1 := by
      rw [← measure_union hdisj hB_set_meas]
      exact (measure_mono (subset_univ _)).trans_eq measure_univ
    have hGm_enn : ENNReal.ofReal (1 / 4 : ℝ) ≤ μ (kvGoodSet θ B m) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]; exact ENNReal.ofReal_le_ofReal hm1
    have hsum_gt : (1 : ℝ≥0∞) < μ (kvGoodSet θ B m) + μ (B_set M) :=
      lt_trans (by
        rw [h78_eq, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
        (ENNReal.add_lt_add_of_le_of_lt ENNReal.ofReal_ne_top hGm_enn hM)
    exact hle1.not_gt hsum_gt

private lemma ae_const_of_countableCocountable {α : Type*} [MeasurableSpace α] [Uncountable α]
    (μ : Measure α) (hm : ∀ {s : Set α}, MeasurableSet s → s.Countable ∨ sᶜ.Countable)
    (hμ : ∀ {s : Set α}, s.Countable → μ s = 0)
    {g : α → ℝ} (hg : AEStronglyMeasurable g μ) : ∃ c₀ : ℝ, g =ᵐ[μ] fun _ ↦ c₀ := by
  classical
  let g' := hg.mk g; have hg'_smeas := hg.stronglyMeasurable_mk; have hg'_ae := hg.ae_eq_mk
  let φ := hg'_smeas.approx
  let E : Set α := ⋃ n : ℕ, ⋃ c ∈ (φ n).range,
    if ((φ n) ⁻¹' {c}).Countable then (φ n) ⁻¹' {c} else ((φ n) ⁻¹' {c})ᶜ
  have hE_count : E.Countable := Set.countable_iUnion fun n ↦
    (Finset.countable_toSet _).biUnion fun c _ ↦ by
      split_ifs with hc
      exacts [hc, (hm ((φ n).measurableSet_fiber c)).resolve_left hc]
  have hE_compl : Eᶜ.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
    exact not_countable (α := α) (Set.countable_univ_iff.mp (hempty ▸ hE_count))
  obtain ⟨x₀, hx₀⟩ := hE_compl
  have hconst : ∀ x ∉ E, g' x = g' x₀ := fun x hx ↦ by
    have hφ_eq : ∀ n : ℕ, φ n x = φ n x₀ := fun n ↦ by
      set c := φ n x; have hc_mem : c ∈ (φ n).range := SimpleFunc.mem_range_self _ x
      by_cases hc : ((φ n) ⁻¹' {c}).Countable
      · exact absurd (Set.mem_iUnion.mpr ⟨n, Set.mem_biUnion hc_mem (by
          simp only [hc, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff, c])⟩) hx
      · have hx₀_not : x₀ ∉ ((φ n) ⁻¹' {c})ᶜ := fun hmem ↦ hx₀ (Set.mem_iUnion.mpr ⟨n,
          Set.mem_biUnion hc_mem (by simp only [hc, ↓reduceIte]; exact hmem)⟩)
        exact (Classical.not_not.mp hx₀_not).symm
    exact tendsto_nhds_unique (hg'_smeas.tendsto_approx x)
      ((hg'_smeas.tendsto_approx x₀).congr fun n ↦ (hφ_eq n).symm)
  have hE_ae : ∀ᵐ x ∂μ, x ∉ E := by
    rw [ae_iff]; exact hμ (hE_count.mono fun _ hx ↦ Classical.not_not.mp hx)
  refine ⟨g' x₀, ?_⟩; filter_upwards [hg'_ae, hE_ae] with x hxg hxE; rw [hxg]; exact hconst x hxE

private lemma inCoboundaryClosure_eq_zero_of_countableCocountable {α : Type*} [MeasurableSpace α]
    [Uncountable α] (μ : Measure α)
    (hm : ∀ {s : Set α}, MeasurableSet s → s.Countable ∨ sᶜ.Countable)
    (hμ : ∀ {s : Set α}, s.Countable → μ s = 0)
    {θ : α → α} (hθ : MeasurePreserving θ μ μ)
    {r : ℝ} (_hr : 0 < r) {f : α → ℝ}
    (hf_mem : MemLr μ r f) (hf : InCoboundaryClosure θ μ r f) :
    f =ᵐ[μ] 0 := by
  have hcob_zero : ∀ h g : α → ℝ, MemLr μ r g →
      (∀ᵐ x ∂μ, h x = g x - koopman θ g x) → h =ᵐ[μ] 0 := fun h g hg heq ↦ by
    obtain ⟨c₀, hg_const⟩ := ae_const_of_countableCocountable μ hm hμ hg.1
    filter_upwards [heq, hg_const, hθ.quasiMeasurePreserving.ae_eq_comp hg_const] with x h1 h2 h3
    rw [h1, h2, show koopman θ g x = c₀ from h3, sub_self, Pi.zero_apply]
  have hdist0 : lrDist μ r f 0 = 0 := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_) (lrDist_nonneg μ r f 0)
    obtain ⟨h, ⟨g, hg_mem, hgh⟩, _, hfh⟩ := hf.2 ε hε
    rw [lrDist_congr_ae EventuallyEq.rfl (hcob_zero h g hg_mem hgh).symm]; exact hfh.le
  rw [lrDist_apply] at hdist0
  have hae_r : (fun x ↦ ‖f x - (0 : α → ℝ) x‖ ^ r) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (by simpa only [Pi.zero_apply, sub_zero] using hf_mem.2)).mp hdist0
  filter_upwards [hae_r] with x hx
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs,
    Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg _)] at hx
  exact abs_eq_zero.mp hx.1

/-- On `(ℝ, countableCocountable ℝ)` with the cocountable `{0, 1}`-valued probability measure and
unit shift `θ(x) = x + 1`, every `f ∈ \overline{(I - T)L^r}` vanishes a.e. -/
theorem cocountable_real_shift_inCoboundaryClosure_eq_zero {r : ℝ} (hr : 0 < r)
    {f : ℝ → ℝ} (hf_mem : @MemLr ℝ ℝ (MeasurableSpace.countableCocountable ℝ) _
      (MeasureTheory.cocountableMeasure ℝ) r f)
    (hf : @InCoboundaryClosure ℝ ℝ (MeasurableSpace.countableCocountable ℝ) _
      (fun x : ℝ ↦ x + 1) (MeasureTheory.cocountableMeasure ℝ) r f) :
    f =ᵐ[MeasureTheory.cocountableMeasure ℝ] 0 :=
  @inCoboundaryClosure_eq_zero_of_countableCocountable ℝ
    (MeasurableSpace.countableCocountable ℝ) _ (MeasureTheory.cocountableMeasure ℝ)
    MeasurableSpace.measurableSet_countableCocountable_iff.mp
    MeasureTheory.cocountableMeasure_apply_of_countable
    (fun x : ℝ ↦ x + 1) MeasureTheory.measurePreserving_cocountable_add_one
    r hr f hf_mem hf

/-- Sharpness counterexample showing `Proposition \ref{kv}` fails without the
standard Borel / Lebesgue-space hypothesis: `(ℝ, countableCocountable ℝ, cocountableMeasure ℝ)`
with `θ(x) = x + 1` is an ergodic, aperiodic, measure-preserving probability space, yet every
`f ∈ \overline{(I - T)L^r}` vanishes a.e. and has `M_n(T)f → 0` both in `L^r` and a.e. -/
theorem cocountable_real_shift_counterexample_kv {r : ℝ} (hr0 : 0 < r) (_hr1 : r < 1) :
    let : MeasurableSpace ℝ := MeasurableSpace.countableCocountable ℝ
    let μ : Measure ℝ := MeasureTheory.cocountableMeasure ℝ
    let θ : ℝ → ℝ := fun x ↦ x + 1
    IsProbabilityMeasure μ ∧ Ergodic θ μ ∧ MeasureTheory.IsAperiodic θ μ ∧
      ∀ f : ℝ → ℝ, MemLr μ r f → InCoboundaryClosure θ μ r f →
        f =ᵐ[μ] 0 ∧ TendstoLr μ r (cesaroAvg θ · f) 0 ∧
          ∀ᵐ x ∂μ, Tendsto (fun n ↦ cesaroAvg θ n f x) atTop (nhds 0) := by
  let : MeasurableSpace ℝ := MeasurableSpace.countableCocountable ℝ
  let μ : Measure ℝ := MeasureTheory.cocountableMeasure ℝ
  let θ : ℝ → ℝ := fun x ↦ x + 1
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hmp : MeasurePreserving θ μ μ := MeasureTheory.measurePreserving_cocountable_add_one
  have herg : Ergodic θ μ := by
    refine Ergodic.of_preimage_eq hmp fun s hs _ ↦ ?_
    rw [Filter.eventuallyEmptyOrUniv_iff]
    rcases MeasurableSpace.measurableSet_countableCocountable_iff.mp hs with hsc | hscc
    · exact Or.inr (MeasureTheory.ae_cocountableMeasure_iff.mpr (by simpa using hsc))
    · exact Or.inl (MeasureTheory.ae_cocountableMeasure_iff.mpr hscc)
  have haper : MeasureTheory.IsAperiodic θ μ := MeasureTheory.isAperiodic_cocountable_add_one
  refine ⟨hprob, herg, haper, fun f hf_mem hf_clos ↦ ?_⟩
  have hf0 : f =ᵐ[μ] 0 := cocountable_real_shift_inCoboundaryClosure_eq_zero hr0 hf_mem hf_clos
  have hall : ∀ᵐ x ∂μ, ∀ k : ℕ, f (θ^[k] x) = 0 :=
    ae_all_iff.mpr fun k ↦ (hmp.iterate k).quasiMeasurePreserving.ae_eq_comp hf0
  have hces0 : ∀ n : ℕ, cesaroAvg θ n f =ᵐ[μ] 0 := fun n ↦ by
    filter_upwards [hall] with x hx
    simp only [cesaroAvg_apply, koopman_iterate_apply, smul_eq_mul, Pi.zero_apply]
    rw [Finset.sum_eq_zero fun k _ ↦ hx k, mul_zero]
  have hces_int : ∀ n : ℕ, Integrable (fun x ↦ ‖cesaroAvg θ n f x - (0 : ℝ → ℝ) x‖ ^ r) μ :=
    fun n ↦ (integrable_zero ℝ ℝ μ).congr (by
      filter_upwards [hces0 n] with x hx
      simp only [Pi.zero_apply] at hx ⊢
      rw [hx, sub_zero, norm_zero, Real.zero_rpow hr0.ne'])
  have htlr : TendstoLr μ r (cesaroAvg θ · f) 0 := by
    rw [tendstoLr_iff]
    refine ⟨memLr_zero μ hr0,
      Filter.Eventually.of_forall fun n ↦
        ⟨(memLr_zero μ hr0).1.congr (hces0 n).symm,
          (hces_int n).congr (ae_of_all _ fun x ↦ by simp)⟩,
      Filter.Eventually.of_forall hces_int,
      tendsto_const_nhds.congr fun n ↦ ?_⟩
    rw [lrDist_congr_ae (hces0 n) EventuallyEq.rfl, lrDist_self μ hr0 0]
  have htae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ cesaroAvg θ n f x) atTop (nhds 0) := by
    filter_upwards [hall] with x hx
    exact tendsto_const_nhds.congr fun n ↦ by
      simp only [cesaroAvg_apply, koopman_iterate_apply, smul_eq_mul]
      rw [Finset.sum_eq_zero fun k _ ↦ hx k, mul_zero]
  exact ⟨hf0, htlr, htae⟩

end KosloffVolnyAndCocountable

end Papers.arxiv_2401_00567
