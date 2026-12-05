module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Gravner, David Sivakoff, "Competing
   deterministic growth models in two dimensions", arXiv:2405.14723,
   https://arxiv.org/abs/2405.14723v1, DOI: https://doi.org/10.1214/25-ejp1424. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2405_14723.DiscreteProtection
public import Papers.arxiv_2405_14723.ProbabilityCouplings

import Mathlib.Analysis.PSeries
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Right-Gap Random Variables, Disjoint Blocking Regions, and Finite Expected Gaps

Formalizes the blocking-gap random variable `rightGap`, coordinate-block disjointness across
scales, layer failure probability bounds, stretched-exponential tail bounds, and uniform expected
gap bounds (`lem:finite gaps`) for both `ρ = 1` (untruncated) and general `1 ≤ ρ` (truncated at
`ℓ_max`):

1. **Generic right-gap random variable (`RightGap`)**:
   - `rightGap`, `le_rightGap_iff`, `rightGap_eq_zero_iff`, `rightGap_succ_of_not`,
     `measurable_rightGap`, `lintegral_rightGap_eq_tsum`, `M_gap`, and
     `tsum_ofReal_two_pow_neg_sqrt_ne_top`.
2. **Blocking indicators and disjoint activation regions (`BlockingIndicatorsAndDisjointness`)**:
   - `blockingBoolInd`, `blockingUpToBoolInd`, `actSitesLayer`, `actSitesUpTo`,
     `gapWidthConst`, `gapShift`, `firstFailLayer`, block-`σ`-algebra measurability, and
     `disjoint_actSitesUpTo_of_le`.
3. **Layer failure probability bounds and `lem:finite gaps` (`LayerFailureAndFiniteGaps`)**:
   - `finite_gaps_rho_one_tail`, `finite_gaps_rho_one`, `sup_expectation_rightGap_rho_one_le`,
     `finite_gaps_truncated_tail`, `finite_gaps_truncated`, and non-vacuity witness
     `exists_rightGap_zero_and_pos_finite_witness`.

## Source correspondence

Corresponds to `main.tex` (Section 3.2, lines 912-950, and
Section 4, lines 1052-1077).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_14723

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section RightGap

/-- Distance `inf {m ≥ 0 : I (k + m) ω}` (in `ℕ∞`) from `k` to the next active site to its
right (`main.tex` line 912). -/
noncomputable def rightGap {Ω : Type*} (I : ℤ → Ω → Prop) (k : ℤ) (ω : Ω) : ℕ∞ :=
  ⨅ m : ℕ, @ite ℕ∞ (I (k + (m : ℤ)) ω) (Classical.propDecidable _) (m : ℕ∞) ⊤

lemma rightGap_def {Ω : Type*} (I : ℤ → Ω → Prop) (k : ℤ) (ω : Ω) :
    rightGap I k ω =
      ⨅ m : ℕ, @ite ℕ∞ (I (k + (m : ℤ)) ω) (Classical.propDecidable _) (m : ℕ∞) ⊤ := by rfl

lemma rightGap_le_of_ind {Ω : Type*} {I : ℤ → Ω → Prop} {k : ℤ} {ω : Ω} {m : ℕ}
    (hm : I (k + (m : ℤ)) ω) : rightGap I k ω ≤ (m : ℕ∞) := by
  classical
  rw [rightGap_def]
  exact iInf_le_of_le m (by rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h])

lemma le_rightGap_iff {Ω : Type*} (I : ℤ → Ω → Prop) (k : ℤ) (ω : Ω) (n : ℕ) :
    (n : ℕ∞) ≤ rightGap I k ω ↔ ∀ m : ℕ, m < n → ¬ I (k + (m : ℤ)) ω := by
  classical
  rw [rightGap_def, le_iInf_iff]
  refine ⟨fun h m hm hIm ↦ ?_, fun h m ↦ ?_⟩
  · have hle := h m; rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hIm hnot, Nat.cast_le] at hle
    omega
  · by_cases hIm : I (k + (m : ℤ)) ω
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hIm hnot, Nat.cast_le]
      exact not_lt.mp fun hlt ↦ h m hlt hIm
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hIm]; exact le_top

@[simp] lemma rightGap_eq_zero_iff {Ω : Type*} (I : ℤ → Ω → Prop) (k : ℤ) (ω : Ω) :
    rightGap I k ω = 0 ↔ I k ω := by
  refine ⟨fun h0 ↦ by_contra fun hnot ↦ ?_,
    fun hk ↦ le_antisymm (rightGap_le_of_ind (m := 0) (by simpa using hk)) bot_le⟩
  have h1 : (1 : ℕ∞) ≤ rightGap I k ω := by
    rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, le_rightGap_iff]
    intro m hm; obtain rfl : m = 0 := Nat.lt_one_iff.mp hm; simpa using hnot
  rw [h0] at h1; exact absurd h1 (by decide)

lemma rightGap_pos_iff {Ω : Type*} (I : ℤ → Ω → Prop) (k : ℤ) (ω : Ω) :
    0 < rightGap I k ω ↔ ¬ I k ω := by
  rw [pos_iff_ne_zero, ne_eq, rightGap_eq_zero_iff]

lemma rightGap_eq_top_iff {Ω : Type*} (I : ℤ → Ω → Prop) (k : ℤ) (ω : Ω) :
    rightGap I k ω = ⊤ ↔ ∀ m : ℕ, ¬ I (k + (m : ℤ)) ω := by
  classical
  rw [rightGap_def, iInf_eq_top]
  refine forall_congr' fun m ↦ ?_
  by_cases h : I (k + (m : ℤ)) ω <;> simp [h]

private lemma enat_eq_of_nat_le_iff {a b : ℕ∞} (h : ∀ n : ℕ, (n : ℕ∞) ≤ a ↔ (n : ℕ∞) ≤ b) :
    a = b := by
  cases a with
  | top => cases b with
    | top => rfl
    | coe b' =>
      exact absurd (Nat.cast_le.mp ((h (b' + 1)).mp le_top :
        ((b' + 1 : ℕ) : ℕ∞) ≤ b')) (by omega)
  | coe a' => cases b with
    | top =>
      exact absurd (Nat.cast_le.mp ((h (a' + 1)).mpr le_top :
        ((a' + 1 : ℕ) : ℕ∞) ≤ a')) (by omega)
    | coe b' =>
      congr 1; exact Nat.le_antisymm (Nat.cast_le.mp ((h a').mp le_rfl))
        (Nat.cast_le.mp ((h b').mpr le_rfl))

lemma rightGap_succ_of_not {Ω : Type*} {I : ℤ → Ω → Prop} {k : ℤ} {ω : Ω}
    (hk : ¬ I k ω) : rightGap I k ω = rightGap I (k + 1) ω + 1 := by
  refine enat_eq_of_nat_le_iff fun n ↦ ?_
  cases n with
  | zero => simp
  | succ n =>
    have hsucc : ((n + 1 : ℕ) : ℕ∞) ≤ rightGap I (k + 1) ω + 1 ↔
        (n : ℕ∞) ≤ rightGap I (k + 1) ω := by
      cases h : rightGap I (k + 1) ω with | top => simp | coe r => norm_cast; omega
    rw [le_rightGap_iff, hsucc, le_rightGap_iff]
    refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
    · rw [show k + 1 + (m : ℤ) = k + ((m + 1 : ℕ) : ℤ) from by push_cast; ring]
      exact h (m + 1) (Nat.succ_lt_succ hm)
    · cases m with
      | zero => simpa using hk
      | succ m =>
        rw [show k + ((m + 1 : ℕ) : ℤ) = k + 1 + (m : ℤ) from by push_cast; ring]
        exact h m (Nat.lt_of_succ_lt_succ hm)

lemma measurableSet_le_rightGap {Ω : Type*} [MeasurableSpace Ω] {I : ℤ → Ω → Prop}
    (hI : ∀ j : ℤ, MeasurableSet {ω | I j ω}) (k : ℤ) (n : ℕ) :
    MeasurableSet {ω | (n : ℕ∞) ≤ rightGap I k ω} := by
  rw [show {ω | (n : ℕ∞) ≤ rightGap I k ω} =
      ⋂ m ∈ Finset.range n, {ω | I (k + (m : ℤ)) ω}ᶜ by ext ω; simp [le_rightGap_iff]]
  exact MeasurableSet.biInter (Finset.countable_toSet (Finset.range n)) fun m _ ↦
    (hI (k + (m : ℤ))).compl

lemma measurable_rightGap {Ω : Type*} [MeasurableSpace Ω] {I : ℤ → Ω → Prop}
    (hI : ∀ j : ℤ, MeasurableSet {ω | I j ω}) (k : ℤ) :
    Measurable (rightGap I k) := by
  refine measurable_to_countable' fun x ↦ ?_
  cases x with
  | top =>
    rw [show rightGap I k ⁻¹' {⊤} = ⋂ n : ℕ, {ω | (n : ℕ∞) ≤ rightGap I k ω} by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter,
        Set.mem_ofPred_eq, rightGap_eq_top_iff, le_rightGap_iff]
      exact ⟨fun h _ m _ ↦ h m, fun h m ↦ h (m + 1) m (Nat.lt_succ_self m)⟩]
    exact MeasurableSet.iInter (measurableSet_le_rightGap hI k)
  | coe n =>
    rw [show rightGap I k ⁻¹' {(n : ℕ∞)} =
        {ω | (n : ℕ∞) ≤ rightGap I k ω} \ {ω | ((n + 1 : ℕ) : ℕ∞) ≤ rightGap I k ω} by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
      refine ⟨fun h ↦ by rw [h]; exact ⟨le_rfl, by norm_cast; omega⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      cases hval : rightGap I k ω with
      | top => exact absurd (hval ▸ le_top) h2
      | coe v => rw [hval] at h1 h2; norm_cast at h1 h2 ⊢; omega]
    exact (measurableSet_le_rightGap hI k n).diff (measurableSet_le_rightGap hI k (n + 1))

private lemma ennreal_coe_enat_eq_tsum_indicator (n : ℕ∞) :
    ((n : ℕ∞) : ℝ≥0∞) =
      ∑' z : ℕ, ({m : ℕ∞ | ((z + 1 : ℕ) : ℕ∞) ≤ m}.indicator (fun _ ↦ (1 : ℝ≥0∞)) n) := by
  cases n with
  | top =>
    symm; rw [ENat.toENNReal_top]
    simp only [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq]; exact le_top :
      (⊤ : ℕ∞) ∈ {m : ℕ∞ | ((_ : ℕ) : ℕ∞) ≤ m})]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  | coe k =>
    rw [ENat.toENNReal_coe, tsum_eq_sum (s := Finset.range k) fun z hz ↦ Set.indicator_of_notMem
      (by simp only [Set.mem_ofPred_eq, Nat.cast_le, Finset.mem_range] at hz ⊢; omega) _]
    rw [Finset.sum_congr rfl fun z hz ↦ Set.indicator_of_mem
      (by simp only [Set.mem_ofPred_eq, Nat.cast_le]; exact Finset.mem_range.mp hz) _]
    simp

lemma lintegral_rightGap_eq_tsum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {I : ℤ → Ω → Prop} (hI : ∀ j : ℤ, MeasurableSet {ω | I j ω}) (k : ℤ) :
    ∫⁻ ω, ((rightGap I k ω : ℕ∞) : ℝ≥0∞) ∂μ =
      ∑' z : ℕ, μ {ω | ∀ m : ℕ, m < z + 1 → ¬ I (k + (m : ℤ)) ω} := by
  let f : ℕ → Ω → ℝ≥0∞ := fun z ↦
    {ω | ((z + 1 : ℕ) : ℕ∞) ≤ rightGap I k ω}.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hpoint : (fun ω ↦ ((rightGap I k ω : ℕ∞) : ℝ≥0∞)) = fun ω ↦ ∑' z : ℕ, f z ω :=
    funext fun ω ↦ ennreal_coe_enat_eq_tsum_indicator (rightGap I k ω)
  rw [hpoint, lintegral_tsum fun z ↦
    (measurable_const.indicator (measurableSet_le_rightGap hI k (z + 1))).aemeasurable]
  refine tsum_congr fun z ↦ ?_
  rw [lintegral_indicator (measurableSet_le_rightGap hI k (z + 1)), setLIntegral_const, one_mul]
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, le_rightGap_iff]

/-- Universal constant `M_gap = ∑' z : ℕ, 2 ^ (-√(z + 1))` bounding expected blocking gaps. -/
noncomputable def M_gap : ℝ := ∑' z : ℕ, (2 : ℝ) ^ (-Real.sqrt ((z + 1 : ℕ) : ℝ))

lemma M_gap_def : M_gap = ∑' z : ℕ, (2 : ℝ) ^ (-Real.sqrt ((z + 1 : ℕ) : ℝ)) := by rfl

lemma summable_two_pow_neg_sqrt :
    Summable fun z : ℕ ↦ (2 : ℝ) ^ (-Real.sqrt ((z + 1 : ℕ) : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := 24 / (Real.log 2) ^ 4
  have hbound : ∀ z : ℕ,
      (2 : ℝ) ^ (-Real.sqrt ((z + 1 : ℕ) : ℝ)) ≤ C * (1 / ((z + 1 : ℕ) : ℝ) ^ (2 : ℝ)) := by
    intro z
    have hz_pos : (0 : ℝ) < ((z + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos z)
    let x : ℝ := Real.log 2 * Real.sqrt ((z + 1 : ℕ) : ℝ)
    have hx_pos : 0 < x := mul_pos hlog2 (Real.sqrt_pos.mpr hz_pos)
    have hfac := Real.pow_div_factorial_le_exp x hx_pos.le 4
    have hx4 : x ^ 4 = (Real.log 2) ^ 4 * ((z + 1 : ℕ) : ℝ) ^ 2 := by
      dsimp only [x]; rw [mul_pow, show (Real.sqrt ((z + 1 : ℕ) : ℝ)) ^ 4 =
        ((Real.sqrt ((z + 1 : ℕ) : ℝ)) ^ 2) ^ 2 from by ring, Real.sq_sqrt hz_pos.le]
    rw [Real.rpow_neg (by norm_num), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_two]; rw [show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial]] at hfac
    have hinv : (Real.exp x)⁻¹ ≤ 24 / x ^ 4 := by
      rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) (pow_pos hx_pos 4)]
      linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 24)).mp hfac]
    refine hinv.trans_eq ?_; dsimp only [C]; rw [hx4]; field_simp [hlog2.ne', hz_pos.ne']
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbound
    (((summable_nat_add_iff 1).mpr ((Real.summable_one_div_nat_rpow (p := 2)).mpr
      (by norm_num))).mul_left C)

lemma M_gap_pos : 0 < M_gap := by
  rw [M_gap_def]
  have h0 : (2 : ℝ) ^ (-Real.sqrt ((0 + 1 : ℕ) : ℝ)) = 1 / 2 := by simp [Real.rpow_neg_one]
  have hle := Summable.le_tsum summable_two_pow_neg_sqrt 0 fun _ _ ↦ by positivity
  rw [h0] at hle; linarith

lemma tsum_ofReal_two_pow_neg_sqrt_eq :
    (∑' z : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-Real.sqrt ((z + 1 : ℕ) : ℝ)))) =
      ENNReal.ofReal M_gap := by
  rw [M_gap_def, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) summable_two_pow_neg_sqrt]

lemma tsum_ofReal_two_pow_neg_sqrt_ne_top :
    (∑' z : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-Real.sqrt ((z + 1 : ℕ) : ℝ)))) ≠ ⊤ := by
  rw [tsum_ofReal_two_pow_neg_sqrt_eq]; exact ENNReal.ofReal_ne_top

private lemma lintegral_rightGap_le_M_gap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {I : ℤ → Ω → Prop} (hI : ∀ j : ℤ, MeasurableSet {ω | I j ω}) (k : ℤ)
    (htail : ∀ z : ℕ, μ.real {ω | ∀ m : ℕ, m < z → ¬ I (k + m) ω} ≤
      (2 : ℝ) ^ (-Real.sqrt (z : ℝ))) :
    ∫⁻ ω, ((rightGap I k ω : ℕ∞) : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal M_gap := by
  rw [lintegral_rightGap_eq_tsum μ hI k, ← tsum_ofReal_two_pow_neg_sqrt_eq]
  refine tsum_le_tsum fun z ↦ ?_
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (htail (z + 1))

end RightGap

section BlockingIndicatorsAndDisjointness

/-- Untruncated `Bool`-configuration indicator of a successful blocking construction centered at
`(rescale L k, -rescale L (sigmaConst α m))` (`main.tex` line 912). -/
def blockingBoolInd (L α αBar : ℝ) (m ρ : ℕ) (k : ℤ) (β : ℤ × ℤ → Bool) : Prop :=
  IsSuccessfulBlockingBool L α αBar m ρ (rescale L (k : ℝ), -rescale L (sigmaConst α m)) β

lemma blockingBoolInd_def (L α αBar : ℝ) (m ρ : ℕ) (k : ℤ) (β : ℤ × ℤ → Bool) :
    blockingBoolInd L α αBar m ρ k β ↔ IsSuccessfulBlockingBool L α αBar m ρ
      (rescale L (k : ℝ), -rescale L (sigmaConst α m)) β := by exact Iff.rfl

@[simp, grind =] lemma blockingBoolInd_iff (L α αBar : ℝ) (m ρ : ℕ) (k : ℤ)
    (β : ℤ × ℤ → Bool) : blockingBoolInd L α αBar m ρ k β ↔ IsSuccessfulBlockingBool L α αBar m ρ
      (rescale L (k : ℝ), -rescale L (sigmaConst α m)) β := by exact Iff.rfl

/-- Truncated `Bool`-configuration indicator of a successful blocking construction up to layer
`ℓ_max` centered at `(rescale L k, -rescale L (sigmaConst α m))` (`main.tex` line 1052). -/
def blockingUpToBoolInd (L α αBar : ℝ) (m ρ ℓ_max : ℕ) (k : ℤ) (β : ℤ × ℤ → Bool) : Prop :=
  IsSuccessfulBlockingUpToBool L α αBar m ρ ℓ_max
    (rescale L (k : ℝ), -rescale L (sigmaConst α m)) β

lemma blockingUpToBoolInd_def (L α αBar : ℝ) (m ρ ℓ_max : ℕ) (k : ℤ) (β : ℤ × ℤ → Bool) :
    blockingUpToBoolInd L α αBar m ρ ℓ_max k β ↔ IsSuccessfulBlockingUpToBool L α αBar m ρ ℓ_max
      (rescale L (k : ℝ), -rescale L (sigmaConst α m)) β := by exact Iff.rfl

@[simp, grind =] lemma blockingUpToBoolInd_iff (L α αBar : ℝ) (m ρ ℓ_max : ℕ) (k : ℤ)
    (β : ℤ × ℤ → Bool) : blockingUpToBoolInd L α αBar m ρ ℓ_max k β ↔
      IsSuccessfulBlockingUpToBool L α αBar m ρ ℓ_max
        (rescale L (k : ℝ), -rescale L (sigmaConst α m)) β := by exact Iff.rfl

/-- Union of all activation-box lattice sites in layer `ℓ` centered at `k`. -/
noncomputable def actSitesLayer (L α αBar : ℝ) (m ℓ : ℕ) (k : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.range m).biUnion fun i ↦
    activationBox L α αBar m ℓ i (rescale L (k : ℝ), -rescale L (sigmaConst α m))

lemma actSitesLayer_def (L α αBar : ℝ) (m ℓ : ℕ) (k : ℤ) :
    actSitesLayer L α αBar m ℓ k = (Finset.range m).biUnion fun i ↦
      activationBox L α αBar m ℓ i (rescale L (k : ℝ), -rescale L (sigmaConst α m)) := by rfl

@[simp, grind =] lemma mem_actSitesLayer_iff {L α αBar : ℝ} {m ℓ : ℕ} {k : ℤ} {z : ℤ × ℤ} :
    z ∈ actSitesLayer L α αBar m ℓ k ↔ ∃ i : ℕ, i < m ∧
      z ∈ activationBox L α αBar m ℓ i (rescale L (k : ℝ), -rescale L (sigmaConst α m)) := by
  simp [actSitesLayer_def]

/-- Union of all activation-box lattice sites in layers `j ≤ ℓ` centered at `k`. -/
noncomputable def actSitesUpTo (L α αBar : ℝ) (m ℓ : ℕ) (k : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.range (ℓ + 1)).biUnion fun j ↦ actSitesLayer L α αBar m j k

lemma actSitesUpTo_def (L α αBar : ℝ) (m ℓ : ℕ) (k : ℤ) :
    actSitesUpTo L α αBar m ℓ k =
      (Finset.range (ℓ + 1)).biUnion fun j ↦ actSitesLayer L α αBar m j k := by rfl

@[simp, grind =] lemma mem_actSitesUpTo_iff {L α αBar : ℝ} {m ℓ : ℕ} {k : ℤ} {z : ℤ × ℤ} :
    z ∈ actSitesUpTo L α αBar m ℓ k ↔ ∃ j : ℕ, j ≤ ℓ ∧ z ∈ actSitesLayer L α αBar m j k := by
  simp [actSitesUpTo_def]

lemma activationBox_subset_actSitesLayer {L α αBar : ℝ} {m ℓ i : ℕ} (hi : i < m) (k : ℤ) :
    activationBox L α αBar m ℓ i (rescale L (k : ℝ), -rescale L (sigmaConst α m)) ⊆
      actSitesLayer L α αBar m ℓ k :=
  fun _ hz ↦ mem_actSitesLayer_iff.mpr ⟨i, hi, hz⟩

lemma actSitesLayer_subset_actSitesUpTo {L α αBar : ℝ} {m j ℓ : ℕ} (hj : j ≤ ℓ) (k : ℤ) :
    actSitesLayer L α αBar m j k ⊆ actSitesUpTo L α αBar m ℓ k :=
  fun _ hz ↦ mem_actSitesUpTo_iff.mpr ⟨j, hj, hz⟩

/-- Geometric width constant `D_gap > 2` used to separate blocking activation regions. -/
noncomputable def gapWidthConst (α αBar : ℝ) (m : ℕ) : ℝ :=
  max ((αBar - α) / 2) ((αBar - α) * blockingH α m 0) + 2

lemma gapWidthConst_def (α αBar : ℝ) (m : ℕ) :
    gapWidthConst α αBar m =
      max ((αBar - α) / 2) ((αBar - α) * blockingH α m 0) + 2 := by rfl

lemma two_lt_gapWidthConst {α αBar : ℝ} {m : ℕ} (hαBar : α < αBar) :
    2 < gapWidthConst α αBar m := by
  rw [gapWidthConst_def]
  linarith [le_max_left ((αBar - α) / 2) ((αBar - α) * blockingH α m 0)]

/-- Rescaled layer-`ℓ` separation `⌈D_gap * λ ^ ℓ⌉₊`. -/
noncomputable def gapShift (α αBar : ℝ) (m ℓ : ℕ) : ℕ :=
  ⌈gapWidthConst α αBar m * (compLambda α m) ^ ℓ⌉₊

lemma gapShift_def (α αBar : ℝ) (m ℓ : ℕ) :
    gapShift α αBar m ℓ = ⌈gapWidthConst α αBar m * (compLambda α m) ^ ℓ⌉₊ := by rfl

lemma one_le_gapShift {α αBar : ℝ} {m : ℕ} (hα : 0 < α) (hαBar : α < αBar)
    (hm : 2 / α < (m : ℝ)) (ℓ : ℕ) : 1 ≤ gapShift α αBar m ℓ := by
  rw [gapShift_def]
  have hpow : (1 : ℝ) ≤ (compLambda α m) ^ ℓ := one_le_pow₀ (one_lt_compLambda hα hm).le
  exact Nat.ceil_pos.mpr (by nlinarith [two_lt_gapWidthConst (m := m) hαBar])

lemma actWidth_add_two_le_gapShift {α αBar : ℝ} {m : ℕ} (hα : 0 < α) (hαBar : α < αBar)
    (hm : 2 / α < (m : ℝ)) {j ℓ : ℕ} (hj : j ≤ ℓ) :
    actWidth α αBar m j + 2 ≤ (gapShift α αBar m ℓ : ℝ) := by
  have hm2 : 2 < α * (m : ℝ) := (div_lt_iff₀' hα).mp hm
  have hlam := one_lt_compLambda hα hm
  have hpowℓ : (1 : ℝ) ≤ (compLambda α m) ^ ℓ := one_le_pow₀ hlam.le
  have hD := two_lt_gapWidthConst (m := m) hαBar
  rw [gapShift_def]; refine le_trans ?_ (Nat.le_ceil _)
  cases j with
  | zero =>
    rw [actWidth_zero, gapWidthConst_def]
    have hle : (αBar - α) / 2 + 2 ≤
        max ((αBar - α) / 2) ((αBar - α) * blockingH α m 0) + 2 :=
      add_le_add (le_max_left _ _) le_rfl
    exact hle.trans (le_mul_of_one_le_right (by linarith) hpowℓ)
  | succ j' =>
    rw [actWidth_succ, blockingH_eq_const_mul_blockingF, blockingF_def, gapWidthConst_def,
      add_mul]
    have hpow_le : (compLambda α m) ^ j' ≤ (compLambda α m) ^ ℓ :=
      pow_le_pow_right₀ hlam.le (Nat.le_of_succ_le hj)
    have h1 : (αBar - α) * (blockingH α m 0 * (compLambda α m) ^ j') ≤
        max ((αBar - α) / 2) ((αBar - α) * blockingH α m 0) * (compLambda α m) ^ ℓ := by
      rw [← mul_assoc]
      exact mul_le_mul (le_max_right _ _) hpow_le (pow_nonneg (zero_lt_one.trans hlam).le j')
        (le_trans (div_nonneg (sub_nonneg.mpr hαBar.le) zero_le_two) (le_max_left _ _))
    exact add_le_add h1 (le_mul_of_one_le_right zero_le_two hpowℓ)

lemma gapShift_le_two_mul {α αBar : ℝ} {m : ℕ} (hα : 0 < α) (hαBar : α < αBar)
    (hm : 2 / α < (m : ℝ)) (ℓ : ℕ) :
    (gapShift α αBar m ℓ : ℝ) ≤ 2 * gapWidthConst α αBar m * (compLambda α m) ^ ℓ := by
  have hpowℓ : (1 : ℝ) ≤ (compLambda α m) ^ ℓ := one_le_pow₀ (one_lt_compLambda hα hm).le
  have hprod : 1 ≤ gapWidthConst α αBar m * (compLambda α m) ^ ℓ := by
    nlinarith [two_lt_gapWidthConst (m := m) hαBar]
  rw [gapShift_def]; linarith [Nat.ceil_lt_add_one (zero_le_one.trans hprod)]

/-- Event `A_ℓ` that `ℓ` is the first failed layer of the blocking configuration at `k₀`
(`main.tex` line 921). -/
def firstFailLayer (L α αBar : ℝ) (m ρ : ℕ) (k₀ : ℤ) (ℓ : ℕ) : Set (ℤ × ℤ → Bool) :=
  {β | (∀ j < ℓ, IsSuccessfulLayerBool L α αBar m ρ j
      (rescale L (k₀ : ℝ), -rescale L (sigmaConst α m)) β) ∧
    ¬ IsSuccessfulLayerBool L α αBar m ρ ℓ (rescale L (k₀ : ℝ), -rescale L (sigmaConst α m)) β}

lemma firstFailLayer_def (L α αBar : ℝ) (m ρ : ℕ) (k₀ : ℤ) (ℓ : ℕ) :
    firstFailLayer L α αBar m ρ k₀ ℓ =
      {β | (∀ j < ℓ, IsSuccessfulLayerBool L α αBar m ρ j
          (rescale L (k₀ : ℝ), -rescale L (sigmaConst α m)) β) ∧
        ¬ IsSuccessfulLayerBool L α αBar m ρ ℓ
          (rescale L (k₀ : ℝ), -rescale L (sigmaConst α m)) β} := by rfl

@[simp, grind =] lemma mem_firstFailLayer_iff {L α αBar : ℝ} {m ρ : ℕ} {k₀ : ℤ} {ℓ : ℕ}
    {β : ℤ × ℤ → Bool} :
    β ∈ firstFailLayer L α αBar m ρ k₀ ℓ ↔
      (∀ j < ℓ, IsSuccessfulLayerBool L α αBar m ρ j
        (rescale L (k₀ : ℝ), -rescale L (sigmaConst α m)) β) ∧
      ¬ IsSuccessfulLayerBool L α αBar m ρ ℓ
        (rescale L (k₀ : ℝ), -rescale L (sigmaConst α m)) β := by exact Iff.rfl

lemma pairwiseDisjoint_firstFailLayer (L α αBar : ℝ) (m ρ : ℕ) (k₀ : ℤ) :
    Pairwise (Function.onFun Disjoint (firstFailLayer L α αBar m ρ k₀)) := by
  intro ℓ₁ ℓ₂ hne; rw [Function.onFun, Set.disjoint_left]; intro β h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h1.2 (h2.1 ℓ₁ hlt)
  · exact h2.2 (h1.1 ℓ₂ hgt)

lemma measurableSet_firstFailLayer (L α αBar : ℝ) (m ρ : ℕ) (k₀ : ℤ) (ℓ : ℕ) :
    MeasurableSet (firstFailLayer L α αBar m ρ k₀ ℓ) := by
  rw [show firstFailLayer L α αBar m ρ k₀ ℓ =
      (⋂ j ∈ Finset.range ℓ, {β | IsSuccessfulLayerBool L α αBar m ρ j
        (rescale L (k₀ : ℝ), -rescale L (sigmaConst α m)) β}) ∩
      {β | IsSuccessfulLayerBool L α αBar m ρ ℓ
        (rescale L (k₀ : ℝ), -rescale L (sigmaConst α m)) β}ᶜ by
    ext β; simp [mem_firstFailLayer_iff]]
  exact (MeasurableSet.biInter (Finset.countable_toSet (Finset.range ℓ)) fun j _ ↦
    measurableSet_isSuccessfulLayerBool L α αBar m ρ j _).inter
    (measurableSet_isSuccessfulLayerBool L α αBar m ρ ℓ _).compl

lemma measurableSet_blockSigma_isSuccessfulBoxBool (L α αBar : ℝ) (m ρ ℓ i : ℕ)
    (c : ℤ × ℤ) :
    MeasurableSet[TauCeti.Probability.blockSigma (fun z (β : ℤ × ℤ → Bool) ↦ β z)
        (activationBox L α αBar m ℓ i c : Set (ℤ × ℤ))]
      {β : ℤ × ℤ → Bool | IsSuccessfulBoxBool L α αBar m ρ ℓ i c β} := by
  rw [isSuccessfulBoxBool_eq_iUnion]
  refine MeasurableSet.biUnion (Finset.countable_toSet
    (Finset.Icc (c.2 + boxYLo L α m ℓ i) (c.2 + boxYHi L α m ℓ i - (ρ : ℤ) + 1)))
    fun y₀ hy₀ ↦ MeasurableSet.biInter (Finset.countable_toSet
      (Finset.Icc y₀ (y₀ + (ρ : ℤ) - 1))) fun y hy ↦ MeasurableSet.biUnion
        (Finset.countable_toSet
          (Finset.Icc (c.1 + actXLo L α m ℓ i) (c.1 + actXHi L α αBar m ℓ i))) fun x hx ↦ ?_
  rw [Finset.mem_Icc] at hy₀ hy hx
  exact (measurableSet_singleton true).preimage (TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := fun z (β : ℤ × ℤ → Bool) ↦ β z)
    (Finset.mem_coe.mpr (mem_activationBox_iff.mpr ⟨hx.1, hx.2, by omega, by omega⟩)))

lemma measurableSet_blockSigma_isSuccessfulLayerBool (L α αBar : ℝ) (m ρ ℓ : ℕ) (k : ℤ) :
    MeasurableSet[TauCeti.Probability.blockSigma (fun z (β : ℤ × ℤ → Bool) ↦ β z)
        (actSitesLayer L α αBar m ℓ k : Set (ℤ × ℤ))]
      {β : ℤ × ℤ → Bool | IsSuccessfulLayerBool L α αBar m ρ ℓ
        (rescale L (k : ℝ), -rescale L (sigmaConst α m)) β} := by
  rw [show {β : ℤ × ℤ → Bool | IsSuccessfulLayerBool L α αBar m ρ ℓ
      (rescale L (k : ℝ), -rescale L (sigmaConst α m)) β} =
      ⋂ i ∈ Finset.range m, {β | IsSuccessfulBoxBool L α αBar m ρ ℓ i
        (rescale L (k : ℝ), -rescale L (sigmaConst α m)) β} by
    ext β; simp [isSuccessfulLayerBool_def]]
  refine MeasurableSet.biInter (Finset.countable_toSet (Finset.range m)) fun i hi ↦
    TauCeti.Probability.blockSigma_mono
      (Finset.coe_subset.mpr (activationBox_subset_actSitesLayer (Finset.mem_range.mp hi) k))
      _ (measurableSet_blockSigma_isSuccessfulBoxBool L α αBar m ρ ℓ i _)

lemma measurableSet_blockSigma_firstFailLayer (L α αBar : ℝ) (m ρ : ℕ) (k₀ : ℤ) (ℓ : ℕ) :
    MeasurableSet[TauCeti.Probability.blockSigma (fun z (β : ℤ × ℤ → Bool) ↦ β z)
        (actSitesUpTo L α αBar m ℓ k₀ : Set (ℤ × ℤ))]
      (firstFailLayer L α αBar m ρ k₀ ℓ) := by
  rw [show firstFailLayer L α αBar m ρ k₀ ℓ =
      (⋂ j ∈ Finset.range ℓ, {β | IsSuccessfulLayerBool L α αBar m ρ j
        (rescale L (k₀ : ℝ), -rescale L (sigmaConst α m)) β}) ∩
      {β | IsSuccessfulLayerBool L α αBar m ρ ℓ
        (rescale L (k₀ : ℝ), -rescale L (sigmaConst α m)) β}ᶜ by
    ext β; simp [mem_firstFailLayer_iff]]
  refine (MeasurableSet.biInter (Finset.countable_toSet (Finset.range ℓ)) fun j hj ↦
    TauCeti.Probability.blockSigma_mono (Finset.coe_subset.mpr
        (actSitesLayer_subset_actSitesUpTo (Finset.mem_range.mp hj).le k₀))
      _ (measurableSet_blockSigma_isSuccessfulLayerBool L α αBar m ρ j k₀)).inter
    (MeasurableSet.compl (TauCeti.Probability.blockSigma_mono
      (Finset.coe_subset.mpr (actSitesLayer_subset_actSitesUpTo le_rfl k₀))
      _ (measurableSet_blockSigma_isSuccessfulLayerBool L α αBar m ρ ℓ k₀)))

private lemma measurableSet_blockSigma_not_tail_aux
    (L α αBar : ℝ) (m ρ : ℕ) (k₁ : ℤ) (r : ℕ) (S : Set ℕ) :
    MeasurableSet[TauCeti.Probability.blockSigma (fun z (β : ℤ × ℤ → Bool) ↦ β z)
        (⋃ k' ≥ k₁, ⋃ ℓ' : ℕ, (actSitesLayer L α αBar m ℓ' k' : Set (ℤ × ℤ)))]
      (⋂ j ∈ Finset.range r, (⋂ ℓ' ∈ S, {β | IsSuccessfulLayerBool L α αBar m ρ ℓ'
        (rescale L ((k₁ + (j : ℤ) : ℤ) : ℝ), -rescale L (sigmaConst α m)) β})ᶜ) := by
  refine MeasurableSet.biInter (Finset.countable_toSet (Finset.range r)) fun j _ ↦
    MeasurableSet.compl (MeasurableSet.biInter S.to_countable fun ℓ' _ ↦ ?_)
  exact (TauCeti.Probability.blockSigma_mono (Set.subset_iUnion₂_of_subset (k₁ + (j : ℤ))
    (by omega) (Set.subset_iUnion (fun ℓ'' ↦
      (actSitesLayer L α αBar m ℓ'' (k₁ + (j : ℤ)) : Set (ℤ × ℤ))) ℓ'))) _
    (measurableSet_blockSigma_isSuccessfulLayerBool L α αBar m ρ ℓ' (k₁ + (j : ℤ)))

/-- Disjointness of `actSitesUpTo L α αBar m ℓ k₀` from all future activation regions `k' ≥ k`
whenever `k₀ + s ≤ k` and `(s : ℝ) ≥ actWidth α αBar m j + 2` for all `j ≤ ℓ`. -/
theorem disjoint_actSitesUpTo_of_le {L α αBar : ℝ} {m ℓ : ℕ} {k₀ k s : ℤ}
    (hL : 1 ≤ L) (hα : 0 < α) (hm : 2 / α < (m : ℝ))
    (hs : ∀ j : ℕ, j ≤ ℓ → actWidth α αBar m j + 2 ≤ (s : ℝ)) (hk : k₀ + s ≤ k) :
    Disjoint (actSitesUpTo L α αBar m ℓ k₀ : Set (ℤ × ℤ))
      (⋃ k' ≥ k, ⋃ ℓ' : ℕ, (actSitesLayer L α αBar m ℓ' k' : Set (ℤ × ℤ))) := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hlam_pos : 0 < compLambda α m := zero_lt_one.trans (one_lt_compLambda hα hm)
  rw [Set.disjoint_left]; intro z hz1 hz2
  rw [Finset.mem_coe, mem_actSitesUpTo_iff] at hz1; rcases hz1 with ⟨j, hj, hzj⟩
  rw [mem_actSitesLayer_iff] at hzj; rcases hzj with ⟨i, hi, hzbox1⟩
  rw [Set.mem_iUnion₂] at hz2; rcases hz2 with ⟨k', hk', hz2'⟩
  rw [Set.mem_iUnion] at hz2'; rcases hz2' with ⟨ℓ', hzk'⟩
  rw [Finset.mem_coe, mem_actSitesLayer_iff] at hzk'; rcases hzk' with ⟨i', hi', hzbox2⟩
  rw [mem_activationBox_iff] at hzbox1 hzbox2
  have hji : (j, i) = (ℓ', i') := by
    by_contra hne
    have hy1 : z.2 + rescale L (sigmaConst α m) ∈
        Finset.Icc (boxYLo L α m j i) (boxYHi L α m j i) :=
      Finset.mem_Icc.mpr ⟨by dsimp only at hzbox1; omega, by dsimp only at hzbox1; omega⟩
    have hy2 : z.2 + rescale L (sigmaConst α m) ∈
        Finset.Icc (boxYLo L α m ℓ' i') (boxYHi L α m ℓ' i') :=
      Finset.mem_Icc.mpr ⟨by dsimp only at hzbox2; omega, by dsimp only at hzbox2; omega⟩
    exact Finset.disjoint_left.mp (boxY_disjoint_of_ne hL_pos hlam_pos hi hi' hne) hy1 hy2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hji
  have hlt_real : ((rescale L (k₀ : ℝ) + actXHi L α αBar m j i : ℤ) : ℝ) <
      ((rescale L (k' : ℝ) + actXLo L α m j i : ℤ) : ℝ) := by
    rw [actXHi_def]; push_cast
    have hr1 := rescale_lt_add_one L (k₀ : ℝ)
    have hr2 := rescale_lt_add_one L (actWidth α αBar m j)
    have hr3 := le_rescale L (k' : ℝ)
    have hsj := hs j hj
    have hkk' : (k₀ : ℝ) + (s : ℝ) ≤ (k' : ℝ) := by exact_mod_cast le_trans hk hk'
    have hLmul := mul_le_mul_of_nonneg_left
      (by linarith : (k₀ : ℝ) + actWidth α αBar m j + 2 ≤ k') hL_pos.le
    linarith
  have hlt_int : rescale L (k₀ : ℝ) + actXHi L α αBar m j i <
      rescale L (k' : ℝ) + actXLo L α m j i := Int.cast_lt.mp hlt_real
  omega

lemma disjoint_actSitesUpTo_gapShift {L α αBar : ℝ} {m ℓ : ℕ} (k₀ : ℤ)
    (hL : 1 ≤ L) (hα : 0 < α) (hαBar : α < αBar) (hm : 2 / α < (m : ℝ)) :
    Disjoint (actSitesUpTo L α αBar m ℓ k₀ : Set (ℤ × ℤ))
      (⋃ k' ≥ k₀ + (gapShift α αBar m ℓ : ℤ), ⋃ ℓ' : ℕ,
        (actSitesLayer L α αBar m ℓ' k' : Set (ℤ × ℤ))) :=
  disjoint_actSitesUpTo_of_le hL hα hm
    (fun _ hj ↦ by exact_mod_cast actWidth_add_two_le_gapShift hα hαBar hm hj) le_rfl

end BlockingIndicatorsAndDisjointness

section LayerFailureAndFiniteGaps

private lemma sqrt_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  have hsq : (Real.sqrt (x + y)) ^ 2 ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by
    rw [Real.sq_sqrt (add_nonneg hx hy)]
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy,
      mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]
  nlinarith [Real.sqrt_nonneg (x + y), Real.sqrt_nonneg x, Real.sqrt_nonneg y]

private lemma sqrt_pow_of_nonneg {a : ℝ} (ha : 0 ≤ a) :
    ∀ n : ℕ, Real.sqrt (a ^ n) = (Real.sqrt a) ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, Real.sqrt_mul (pow_nonneg ha n), sqrt_pow_of_nonneg ha n, pow_succ]

private lemma one_sub_exp_neg_ge_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - Real.exp (-1)) * x ≤ 1 - Real.exp (-x) := by
  have hcomb : -x = (1 - x) * 0 + x * (-1) := by ring
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (sub_nonneg.mpr hx1) hx0 (by ring)
  simp only [smul_eq_mul, Real.exp_zero, mul_one, ← hcomb] at hconv; linarith

private lemma layerSum_le_one {r c : ℝ} {m : ℕ} (hr : 1 < r) (hm : 1 ≤ m)
    (hc : max (1 / (r - 1)) (Real.log ((m : ℝ) / (1 - Real.exp (-1))) + 1) ≤ c) :
    0 < c ∧ Summable (fun ℓ : ℕ ↦ (m : ℝ) * Real.exp (-c * r ^ ℓ)) ∧
      ∑' ℓ : ℕ, (m : ℝ) * Real.exp (-c * r ^ ℓ) ≤ 1 := by
  let ε : ℝ := r - 1; have hε : 0 < ε := sub_pos.mpr hr
  have hc_eps : 1 / ε ≤ c := le_trans (le_max_left _ _) hc
  have hc_pos : 0 < c := lt_of_lt_of_le (one_div_pos.mpr hε) hc_eps
  have hc_log : Real.log ((m : ℝ) / (1 - Real.exp (-1))) + 1 ≤ c := le_trans (le_max_right _ _) hc
  have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let q : ℝ := Real.exp (-c * ε); have hce : 1 ≤ c * ε := (div_le_iff₀ hε).mp hc_eps
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_le : q ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have hq_lt : q < 1 := lt_of_le_of_lt hq_le (Real.exp_lt_one_iff.mpr (by norm_num))
  have hbound : ∀ ℓ : ℕ, (m : ℝ) * Real.exp (-c * r ^ ℓ) ≤ (m : ℝ) * Real.exp (-c) * q ^ ℓ := by
    intro ℓ
    have hpow : 1 + (ℓ : ℝ) * ε ≤ r ^ ℓ := by
      simpa [ε, add_sub_cancel] using one_add_mul_le_pow (a := ε) (by linarith) ℓ
    have hexp_le : Real.exp (-c * r ^ ℓ) ≤ Real.exp (-c) * q ^ ℓ := by
      rw [show Real.exp (-c) * q ^ ℓ = Real.exp (-c + (ℓ : ℝ) * (-c * ε)) from by
        dsimp only [q]; rw [Real.exp_add, ← Real.exp_nat_mul]]
      exact Real.exp_le_exp.mpr (by nlinarith)
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp_le hm_pos.le
  have hsum_geom : Summable fun ℓ : ℕ ↦ (m : ℝ) * Real.exp (-c) * q ^ ℓ :=
    (summable_geometric_of_lt_one hq_pos.le hq_lt).mul_left ((m : ℝ) * Real.exp (-c))
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbound hsum_geom
  have htsum_le :
      ∑' ℓ : ℕ, (m : ℝ) * Real.exp (-c * r ^ ℓ) ≤ ((m : ℝ) * Real.exp (-c)) * (1 - q)⁻¹ :=
    (Summable.tsum_le_tsum hbound hsum hsum_geom).trans_eq
      (by rw [tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt])
  have hexp_c : Real.exp (-c) ≤ (1 - Real.exp (-1)) / (m : ℝ) :=
    (Real.exp_le_exp.mpr (by linarith : -c ≤ -Real.log ((m : ℝ) / (1 - Real.exp (-1))))).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (div_pos hm_pos h1e), inv_div])
  have hm_exp : (m : ℝ) * Real.exp (-c) ≤ 1 - q := by
    have hmul := mul_le_mul_of_nonneg_left hexp_c hm_pos.le
    rw [mul_div_cancel₀ _ hm_pos.ne'] at hmul; linarith
  exact ⟨hc_pos, hsum, htsum_le.trans (by
    rw [← div_eq_mul_inv, div_le_one (sub_pos.mpr hq_lt)]; exact hm_exp)⟩

private lemma actWidth_ge_const_mul_pow {α αBar : ℝ} {m : ℕ} (hα : 0 < α) (hαBar : α < αBar)
    (hm : 2 / α < (m : ℝ)) (ℓ : ℕ) :
    min ((αBar - α) / 2) ((αBar - α) * blockingH α m 0 / compLambda α m) *
        (compLambda α m) ^ ℓ ≤ actWidth α αBar m ℓ := by
  have hlam_pos := zero_lt_one.trans (one_lt_compLambda hα hm)
  cases ℓ with
  | zero => rw [actWidth_zero, pow_zero, mul_one]; exact min_le_left _ _
  | succ j =>
    conv_rhs => rw [actWidth_succ, blockingH_eq_const_mul_blockingF, blockingF_def]
    refine (mul_le_mul_of_nonneg_right (min_le_right ((αBar - α) / 2)
      ((αBar - α) * blockingH α m 0 / compLambda α m))
      (pow_nonneg hlam_pos.le (j + 1))).trans_eq ?_
    rw [pow_succ']; field_simp [hlam_pos.ne']

private lemma layer_fail_prob_union_bound (L α αBar : ℝ) (m ρ ℓ : ℕ) (k₀ : ℤ)
    (BpU : unitInterval) {b : ℝ}
    (hbox : ∀ i : ℕ, i < m →
      (bernoulliHomMeasure (ℤ × ℤ) BpU).real {β | ¬ IsSuccessfulBoxBool L α αBar m ρ ℓ i
        (rescale L (k₀ : ℝ), -rescale L (sigmaConst α m)) β} ≤ b) :
    (bernoulliHomMeasure (ℤ × ℤ) BpU).real (firstFailLayer L α αBar m ρ k₀ ℓ) ≤
      (m : ℝ) * b := by
  let c₀ : ℤ × ℤ := (rescale L (k₀ : ℝ), -rescale L (sigmaConst α m))
  have hsub2 : {β : ℤ × ℤ → Bool | ¬ IsSuccessfulLayerBool L α αBar m ρ ℓ c₀ β} =
      ⋃ i ∈ Finset.range m, {β | ¬ IsSuccessfulBoxBool L α αBar m ρ ℓ i c₀ β} := by
    ext β; simp [isSuccessfulLayerBool_def]
  calc (bernoulliHomMeasure (ℤ × ℤ) BpU).real (firstFailLayer L α αBar m ρ k₀ ℓ)
    _ ≤ (bernoulliHomMeasure (ℤ × ℤ) BpU).real
          {β | ¬ IsSuccessfulLayerBool L α αBar m ρ ℓ c₀ β} :=
        measureReal_mono (fun _ h ↦ h.2) (measure_ne_top _ _)
    _ = (bernoulliHomMeasure (ℤ × ℤ) BpU).real
          (⋃ i ∈ Finset.range m,
            {β | ¬ IsSuccessfulBoxBool L α αBar m ρ ℓ i c₀ β}) := by rw [hsub2]
    _ ≤ ∑ i ∈ Finset.range m,
          (bernoulliHomMeasure (ℤ × ℤ) BpU).real
            {β | ¬ IsSuccessfulBoxBool L α αBar m ρ ℓ i c₀ β} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ Finset.range m, b := Finset.sum_le_sum fun i hi ↦ hbox i (Finset.mem_range.mp hi)
    _ = (m : ℝ) * b := by simp [nsmul_eq_mul]

private lemma layer_fail_prob_rho_one {α αBar B p : ℝ} {m : ℕ}
    (hα : 0 < α) (hαBar : α < αBar) (hm : 2 / α < (m : ℝ))
    (hB : 0 ≤ B) (hp : 0 < p) {BpU : unitInterval} (hBpU : (BpU : ℝ) = B * p)
    (k₀ : ℤ) (ℓ : ℕ) :
    let δ₁ := min ((αBar - α) / 2) ((αBar - α) * blockingH α m 0 / compLambda α m)
    (bernoulliHomMeasure (ℤ × ℤ) BpU).real
        (firstFailLayer (p ^ (-1 / 2 : ℝ)) α αBar m 1 k₀ ℓ) ≤
      (m : ℝ) * Real.exp (-B * δ₁ * (Real.sqrt (compLambda α m)) ^ ℓ) := by
  intro δ₁
  refine layer_fail_prob_union_bound (p ^ (-1 / 2 : ℝ)) α αBar m 1 ℓ k₀ BpU fun i _ ↦ ?_
  let L := p ^ (-1 / 2 : ℝ)
  let c₀ : ℤ × ℤ := (rescale L (k₀ : ℝ), -rescale L (sigmaConst α m))
  have hL_pos : 0 < L := Real.rpow_pos_of_pos hp _
  have hlam_pos : 0 < compLambda α m := zero_lt_one.trans (one_lt_compLambda hα hm)
  rw [show {β : ℤ × ℤ → Bool | ¬ IsSuccessfulBoxBool L α αBar m 1 ℓ i c₀ β} =
      {β | ∀ z ∈ activationBox L α αBar m ℓ i c₀, β z = false} by
    ext β; simp [isSuccessfulBoxBool_one_iff]]
  refine (bernoulliHomMeasure_real_forall_false_le_exp BpU _).trans ?_
  rw [Real.exp_le_exp, hBpU, card_activationBox]
  have hW_ge : L * actWidth α αBar m ℓ ≤ ((rescale L (actWidth α αBar m ℓ)).toNat : ℝ) :=
    (le_rescale L _).trans (by exact_mod_cast Int.self_le_toNat _)
  have hH_ge : L / (compLambda α m) ^ ((ℓ : ℝ) / 2) ≤ ((layerBoxHeight L α m ℓ).toNat : ℝ) :=
    (Int.le_ceil _).trans (by rw [← layerBoxHeight_def]; exact_mod_cast Int.self_le_toNat _)
  have hcard : L ^ 2 * (actWidth α αBar m ℓ / (compLambda α m) ^ ((ℓ : ℝ) / 2)) ≤
      (((rescale L (actWidth α αBar m ℓ)).toNat * (layerBoxHeight L α m ℓ).toNat : ℕ) : ℝ) := by
    push_cast
    calc L ^ 2 * (actWidth α αBar m ℓ / (compLambda α m) ^ ((ℓ : ℝ) / 2))
      _ = (L * actWidth α αBar m ℓ) * (L / (compLambda α m) ^ ((ℓ : ℝ) / 2)) := by ring
      _ ≤ _ := mul_le_mul hW_ge hH_ge (div_nonneg hL_pos.le (Real.rpow_nonneg hlam_pos.le _))
          (Nat.cast_nonneg _)
  have hpL2 : p * L ^ 2 = 1 := by
    dsimp only [L]; rw [sq, ← Real.rpow_add hp, show (-1 / 2 : ℝ) + -1 / 2 = -1 from by ring,
      Real.rpow_neg_one, mul_inv_cancel₀ hp.ne']
  have hpow_split : (compLambda α m) ^ ℓ / (compLambda α m) ^ ((ℓ : ℝ) / 2) =
      (Real.sqrt (compLambda α m)) ^ ℓ := by
    rw [← Real.rpow_natCast (compLambda α m) ℓ, ← Real.rpow_sub hlam_pos,
      show (ℓ : ℝ) - (ℓ : ℝ) / 2 = (ℓ : ℝ) / 2 from by ring, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul hlam_pos.le]; congr 1; ring
  have hδ : δ₁ * (Real.sqrt (compLambda α m)) ^ ℓ ≤
      actWidth α αBar m ℓ / (compLambda α m) ^ ((ℓ : ℝ) / 2) := by
    rw [← hpow_split, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (actWidth_ge_const_mul_pow hα hαBar hm ℓ)
      (Real.rpow_nonneg hlam_pos.le _)
  have hprod : B * δ₁ * (Real.sqrt (compLambda α m)) ^ ℓ ≤
      B * p * (((rescale L (actWidth α αBar m ℓ)).toNat *
        (layerBoxHeight L α m ℓ).toNat : ℕ) : ℝ) :=
    calc B * δ₁ * (Real.sqrt (compLambda α m)) ^ ℓ
      _ = B * (δ₁ * (Real.sqrt (compLambda α m)) ^ ℓ) := by ring
      _ ≤ B * (actWidth α αBar m ℓ / (compLambda α m) ^ ((ℓ : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hδ hB
      _ = B * p * (L ^ 2 * (actWidth α αBar m ℓ / (compLambda α m) ^ ((ℓ : ℝ) / 2))) := by
          rw [← mul_one (B * _), ← hpL2]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcard (mul_nonneg hB hp.le)
  linarith

private lemma prob_iInter_blocks_compl_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {ρ : ℕ} (K : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (R : ℕ → Fin ρ → Set Ω) (hR_meas : ∀ b j, MeasurableSet (R b j))
    (hR_ind : ∀ b, iIndepSet (R b) μ) (hR_ge : ∀ b j, q ≤ μ.real (R b j))
    (hB_ind : iIndepSet (fun b ↦ (⋂ j : Fin ρ, R b j)ᶜ) μ) :
    μ.real (⋂ b ∈ Finset.range K, (⋂ j : Fin ρ, R b j)ᶜ) ≤
      Real.exp (-((K : ℝ) * q ^ ρ)) := by
  have hBc_le : ∀ b : ℕ, μ.real (⋂ j : Fin ρ, R b j)ᶜ ≤ 1 - q ^ ρ := fun b ↦ by
    have hB_meas : MeasurableSet (⋂ j : Fin ρ, R b j) := MeasurableSet.iInter (hR_meas b)
    have hprod := (hR_ind b).meas_biInter Finset.univ
    simp only [Finset.mem_univ, Set.iInter_true] at hprod
    have hB_ge : q ^ ρ ≤ μ.real (⋂ j : Fin ρ, R b j) := by
      simp only [measureReal_def, hprod, ENNReal.toReal_prod]
      exact (by simp : q ^ ρ = ∏ _ : Fin ρ, q).trans_le
        (Finset.prod_le_prod₀ (fun _ _ ↦ hq0) fun j _ ↦ hR_ge b j)
    rw [probReal_compl_eq_one_sub hB_meas]; linarith
  have hprod := hB_ind.meas_biInter (Finset.range K)
  have hprod_real : μ.real (⋂ b ∈ Finset.range K, (⋂ j : Fin ρ, R b j)ᶜ) =
      ∏ b ∈ Finset.range K, μ.real (⋂ j : Fin ρ, R b j)ᶜ := by
    simp only [measureReal_def, hprod, ENNReal.toReal_prod]
  rw [hprod_real]
  calc ∏ b ∈ Finset.range K, μ.real (⋂ j : Fin ρ, R b j)ᶜ
    _ ≤ ∏ _ ∈ Finset.range K, (1 - q ^ ρ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun b _ ↦ hBc_le b
    _ = (1 - q ^ ρ) ^ K := by simp
    _ ≤ Real.exp (-(q ^ ρ) * (K : ℝ)) := one_sub_pow_le_exp_neg (pow_le_one₀ hq0 hq1) K
    _ = Real.exp (-((K : ℝ) * q ^ ρ)) := by ring_nf

private lemma not_consecRows_prob_le {ρ : ℕ} (hρ : 2 ≤ ρ) {x₀ x₁ y₀ y₁ : ℤ}
    (hy : 2 * (ρ : ℤ) ≤ y₁ + 1 - y₀) (BpU : unitInterval) :
    let H : ℕ := (y₁ + 1 - y₀).toNat
    let W : ℕ := (x₁ + 1 - x₀).toNat
    (bernoulliHomMeasure (ℤ × ℤ) BpU).real
        {β | ¬ ∃ y : ℤ, y₀ ≤ y ∧ y + (ρ : ℤ) - 1 ≤ y₁ ∧
          ∀ y' : ℤ, y ≤ y' → y' ≤ y + (ρ : ℤ) - 1 →
            ∃ x : ℤ, x₀ ≤ x ∧ x ≤ x₁ ∧ β (x, y') = true} ≤
      Real.exp (-((H : ℝ) / (2 * (ρ : ℝ))) * (1 - Real.exp (-(BpU : ℝ) * (W : ℝ))) ^ ρ) := by
  intro H W
  let K_rows := H / ρ
  have hH_eq : (H : ℤ) = y₁ + 1 - y₀ := Int.toNat_of_nonneg (by omega)
  have hH_ge : 2 * ρ ≤ H := by omega
  have hρ_pos : 0 < ρ := by omega
  let yStart : ℕ → ℤ := fun b ↦ y₀ + (b : ℤ) * (ρ : ℤ)
  let rowSet : ℕ → ℕ → Finset (ℤ × ℤ) := fun b j ↦
    (Finset.Icc x₀ x₁).map ⟨fun x ↦ (x, yStart b + (j : ℤ)), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  let rowEvent : ℕ → ℕ → Set (ℤ × ℤ → Bool) := fun b j ↦ {β | ∃ z ∈ rowSet b j, β z = true}
  let Z : ℤ × ℤ → (ℤ × ℤ → Bool) → Bool := fun z β ↦ β z
  have hrow_card : ∀ b j, (rowSet b j).card = W := fun b j ↦ by
    dsimp only [rowSet, W]; rw [Finset.card_map, Int.card_Icc]
  have hrow_disj : ∀ b : ℕ, Pairwise fun j₁ j₂ : Fin ρ ↦
      Disjoint (rowSet b j₁.1 : Set (ℤ × ℤ)) (rowSet b j₂.1 : Set (ℤ × ℤ)) := by
    intro b j₁ j₂ hne; rw [Set.disjoint_left]; intro z hz1 hz2
    simp only [Finset.mem_coe, rowSet, Finset.mem_map, Finset.mem_Icc] at hz1 hz2
    rcases hz1 with ⟨_, _, rfl⟩; rcases hz2 with ⟨_, _, heq⟩
    have h2 := (Prod.mk.inj heq).2; exact hne (Fin.ext (by omega))
  have hblock_disj : Pairwise fun b₁ b₂ : ℕ ↦
      Disjoint (⋃ j : Fin ρ, (rowSet b₁ j.1 : Set (ℤ × ℤ)))
        (⋃ j : Fin ρ, (rowSet b₂ j.1 : Set (ℤ × ℤ))) := by
    intro b₁ b₂ hne; rw [Set.disjoint_left]; intro z hz1 hz2
    rw [Set.mem_iUnion] at hz1 hz2; rcases hz1 with ⟨j₁, hj1⟩; rcases hz2 with ⟨j₂, hj2⟩
    simp only [Finset.mem_coe, rowSet, Finset.mem_map, Finset.mem_Icc] at hj1 hj2
    rcases hj1 with ⟨_, _, rfl⟩; rcases hj2 with ⟨_, _, heq⟩
    have h2 := (Prod.mk.inj heq).2; dsimp only [yStart] at h2
    have hj1_lt : (j₁.1 : ℤ) < (ρ : ℤ) := Int.ofNat_lt.mpr j₁.isLt
    have hj2_lt : (j₂.1 : ℤ) < (ρ : ℤ) := Int.ofNat_lt.mpr j₂.isLt
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm : ((b₁ : ℤ) + 1) * (ρ : ℤ) ≤ (b₂ : ℤ) * (ρ : ℤ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) (Int.natCast_nonneg ρ)
      rw [add_one_mul] at hm; omega
    · have hm : ((b₂ : ℤ) + 1) * (ρ : ℤ) ≤ (b₁ : ℤ) * (ρ : ℤ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) (Int.natCast_nonneg ρ)
      rw [add_one_mul] at hm; omega
  have hrow_meas_block : ∀ b : ℕ, ∀ j : Fin ρ,
      MeasurableSet[TauCeti.Probability.blockSigma Z (rowSet b j.1 : Set (ℤ × ℤ))]
        (rowEvent b j.1) := fun b j ↦ by
    rw [show rowEvent b j.1 = ⋃ z ∈ (rowSet b j.1 : Set (ℤ × ℤ)), Z z ⁻¹' {true} from by
      ext β; simp [rowEvent, Z]]
    exact MeasurableSet.biUnion (rowSet b j.1).countable_toSet fun _ hz ↦
      (measurableSet_singleton true).preimage
        (TauCeti.Probability.measurable_blockSigma_of_mem hz)
  have hrow_meas : ∀ b j, MeasurableSet (rowEvent b j) := fun b j ↦ by
    rw [show rowEvent b j = ⋃ z ∈ rowSet b j, (fun β : ℤ × ℤ → Bool ↦ β z) ⁻¹' {true} from by
      ext β; simp [rowEvent]]
    exact MeasurableSet.biUnion (rowSet b j).countable_toSet fun z _ ↦
      (measurableSet_singleton true).preimage (measurable_pi_apply z)
  have hblock_meas_block : ∀ b : ℕ,
      MeasurableSet[TauCeti.Probability.blockSigma Z (⋃ j : Fin ρ, (rowSet b j.1 : Set (ℤ × ℤ)))]
        (⋂ j : Fin ρ, rowEvent b j.1)ᶜ := fun b ↦
    MeasurableSet.compl (MeasurableSet.iInter fun j ↦
      (TauCeti.Probability.blockSigma_mono (Set.subset_iUnion _ j)) _ (hrow_meas_block b j))
  have hsub_fail : {β : ℤ × ℤ → Bool | ¬ ∃ y : ℤ, y₀ ≤ y ∧ y + (ρ : ℤ) - 1 ≤ y₁ ∧
      ∀ y' : ℤ, y ≤ y' → y' ≤ y + (ρ : ℤ) - 1 →
        ∃ x : ℤ, x₀ ≤ x ∧ x ≤ x₁ ∧ β (x, y') = true} ⊆
      ⋂ b ∈ Finset.range K_rows, (⋂ j : Fin ρ, rowEvent b j.1)ᶜ := by
    intro β hfail; rw [Set.mem_iInter₂]; intro b hb hblk; rw [Finset.mem_range] at hb; apply hfail
    have hy1 : y₀ ≤ yStart b := by
      have : (0 : ℤ) ≤ (b : ℤ) * (ρ : ℤ) := by positivity
      dsimp only [yStart]; omega
    have hy2 : yStart b + (ρ : ℤ) - 1 ≤ y₁ := by
      have hmul : ((b : ℤ) + 1) * (ρ : ℤ) ≤ (H : ℤ) := by
        exact_mod_cast le_trans (Nat.mul_le_mul_right ρ hb) (Nat.div_mul_le_self H ρ)
      rw [add_one_mul] at hmul; dsimp only [yStart]; omega
    refine ⟨yStart b, hy1, hy2, fun y hly huy ↦ ?_⟩
    let j : ℕ := (y - yStart b).toNat
    have hj_lt : j < ρ := (Int.toNat_lt (by omega)).mpr (by omega)
    have hy_eq : yStart b + (j : ℤ) = y := by
      dsimp only [j]; rw [Int.toNat_of_nonneg (by omega)]; ring
    rcases Set.mem_iInter.mp hblk ⟨j, hj_lt⟩ with ⟨z, hz, hztrue⟩
    simp only [rowSet, Finset.mem_map, Finset.mem_Icc] at hz
    rcases hz with ⟨x, ⟨hx1, hx2⟩, rfl⟩
    exact ⟨x, hx1, hx2, by simpa [hy_eq] using hztrue⟩
  let q : ℝ := 1 - Real.exp (-(BpU : ℝ) * (W : ℝ))
  have hq_nn : 0 ≤ q := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (by linarith [mul_nonneg BpU.2.1 (Nat.cast_nonneg (α := ℝ) W)]))
  have hq_le1 : q ≤ 1 := by dsimp only [q]; linarith [Real.exp_pos (-(BpU : ℝ) * (W : ℝ))]
  have hrow_ge : ∀ b (j : Fin ρ),
      q ≤ (bernoulliHomMeasure (ℤ × ℤ) BpU).real (rowEvent b j.1) := fun b j ↦ by
    dsimp only [q, rowEvent]; rw [← hrow_card b j.1]
    exact bernoulliHomMeasure_real_exists_true_ge BpU (rowSet b j.1)
  have hfail_le : (bernoulliHomMeasure (ℤ × ℤ) BpU).real
      {β | ¬ ∃ y : ℤ, y₀ ≤ y ∧ y + (ρ : ℤ) - 1 ≤ y₁ ∧ ∀ y' : ℤ, y ≤ y' → y' ≤ y + (ρ : ℤ) - 1 →
        ∃ x : ℤ, x₀ ≤ x ∧ x ≤ x₁ ∧ β (x, y') = true} ≤ Real.exp (-((K_rows : ℝ) * q ^ ρ)) :=
    (measureReal_mono hsub_fail (measure_ne_top _ _)).trans
      (prob_iInter_blocks_compl_le (bernoulliHomMeasure (ℤ × ℤ) BpU) K_rows hq_nn hq_le1
        (fun b j ↦ rowEvent b j.1) (fun b j ↦ hrow_meas b j.1)
        (fun b ↦ bernoulliHomMeasure_iIndepSet_of_disjoint BpU _ (hrow_disj b) _
          (hrow_meas_block b)) hrow_ge
        (bernoulliHomMeasure_iIndepSet_of_disjoint BpU _ hblock_disj _ hblock_meas_block))
  have hK_ge : 2 ≤ K_rows := (Nat.le_div_iff_mul_le hρ_pos).mpr hH_ge
  have hK_real : (H : ℝ) / (2 * (ρ : ℝ)) ≤ (K_rows : ℝ) := by
    have hH_lt_nat : H ≤ 2 * K_rows * ρ := by
      dsimp only [K_rows] at hK_ge ⊢; nlinarith [Nat.lt_mul_div_succ H hρ_pos]
    have hH_lt : (H : ℝ) ≤ ((2 * K_rows : ℕ) : ℝ) * (ρ : ℝ) := by exact_mod_cast hH_lt_nat
    push_cast at hH_lt; rw [div_le_iff₀ (by positivity)]; linarith
  refine hfail_le.trans (Real.exp_le_exp.mpr ?_); rw [neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_right hK_real (pow_nonneg hq_nn ρ))

private lemma box_fail_prob_rows_bound {ρ m ℓ i : ℕ} (hρ : 2 ≤ ρ) {L α αBar : ℝ}
    (hL : 0 < L) (hα : 0 < α) (hm : 2 / α < (m : ℝ))
    (BpU : unitInterval) (c₀ : ℤ × ℤ) (hH_ge : 2 * ρ ≤ (layerBoxHeight L α m ℓ).toNat) :
    let H := (layerBoxHeight L α m ℓ).toNat
    let W := (rescale L (actWidth α αBar m ℓ)).toNat
    (bernoulliHomMeasure (ℤ × ℤ) BpU).real
        {β | ¬ IsSuccessfulBoxBool L α αBar m ρ ℓ i c₀ β} ≤
      Real.exp (-((H : ℝ) / (2 * (ρ : ℝ))) * (1 - Real.exp (-(BpU : ℝ) * (W : ℝ))) ^ ρ) := by
  have hlam_pos := zero_lt_one.trans (one_lt_compLambda hα hm)
  have hH_pos := one_le_layerBoxHeight hL hlam_pos ℓ
  have hx_diff : c₀.1 + actXHi L α αBar m ℓ i + 1 - (c₀.1 + actXLo L α m ℓ i) =
      rescale L (actWidth α αBar m ℓ) := by rw [actXHi_def]; ring
  have hy_diff : c₀.2 + boxYHi L α m ℓ i + 1 - (c₀.2 + boxYLo L α m ℓ i) =
      layerBoxHeight L α m ℓ := by rw [boxYHi_def]; ring
  have hy : 2 * (ρ : ℤ) ≤ c₀.2 + boxYHi L α m ℓ i + 1 - (c₀.2 + boxYLo L α m ℓ i) := by
    rw [hy_diff]; have := Int.toNat_of_nonneg (by omega : 0 ≤ layerBoxHeight L α m ℓ); omega
  have h := not_consecRows_prob_le hρ (x₀ := c₀.1 + actXLo L α m ℓ i)
    (x₁ := c₀.1 + actXHi L α αBar m ℓ i) hy BpU
  dsimp only at h ⊢; rw [hx_diff, hy_diff] at h
  simp only [isSuccessfulBoxBool_def]; exact h

private lemma box_fail_exponent_rho_ge_two {ρ m ℓ : ℕ} (hρ : 2 ≤ ρ) {α αBar L B p H W : ℝ}
    (hα : 0 < α) (hαBar : α < αBar) (hm : 2 / α < (m : ℝ)) (hB : 0 ≤ B) (hp : 0 < p)
    (hpL : L ^ (ρ + 1) * p ^ ρ = 1) (hH : L / (compLambda α m) ^ ((ℓ : ℝ) / 2) ≤ H)
    (hW : L * actWidth α αBar m ℓ ≤ W) (hL_pos : 0 < L)
    (hsub2 : 1 < B * p * W →
      B ^ ρ * (min ((αBar - α) / 2) ((αBar - α) * blockingH α m 0 / compLambda α m) ^ ρ *
        (1 - Real.exp (-1)) ^ ρ / (2 * (ρ : ℝ))) * (Real.sqrt (compLambda α m)) ^ ℓ ≤
      (1 - Real.exp (-1)) ^ ρ / (2 * (ρ : ℝ)) * H) :
    let w₀ := min ((αBar - α) / 2) ((αBar - α) * blockingH α m 0 / compLambda α m)
    let δ_ρ := w₀ ^ ρ * (1 - Real.exp (-1)) ^ ρ / (2 * (ρ : ℝ))
    B ^ ρ * δ_ρ * (Real.sqrt (compLambda α m)) ^ ℓ ≤
      (H / (2 * (ρ : ℝ))) * (1 - Real.exp (-(B * p) * W)) ^ ρ := by
  intro w₀ δ_ρ
  have hm2 : 2 < α * (m : ℝ) := (div_lt_iff₀' hα).mp hm
  have hlam := one_lt_compLambda hα hm
  have hlam_pos := zero_lt_one.trans hlam
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hρ)
  have h2ρ : (0 : ℝ) ≤ 2 * (ρ : ℝ) := by positivity
  have hact_nn : 0 ≤ actWidth α αBar m ℓ := (actWidth_pos hαBar hm2 ℓ).le
  have hw₀_nn : 0 ≤ w₀ := le_min (div_nonneg (sub_nonneg.mpr hαBar.le) zero_le_two)
    (div_nonneg (mul_nonneg (sub_nonneg.mpr hαBar.le) (blockingH_pos hm2 0).le) hlam_pos.le)
  have hW_nn : 0 ≤ W := le_trans (mul_nonneg hL_pos.le hact_nn) hW
  have hH_nn : 0 ≤ H := le_trans (div_nonneg hL_pos.le (Real.rpow_nonneg hlam_pos.le _)) hH
  have h1e_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  by_cases hBpW : B * p * W ≤ 1
  · have h1e := one_sub_exp_neg_ge_of_le_one (mul_nonneg (mul_nonneg hB hp.le) hW_nn) hBpW
    have hpow_ge :
        ((1 - Real.exp (-1)) * (B * p * W)) ^ ρ ≤ (1 - Real.exp (-(B * p) * W)) ^ ρ := by
      rw [show -(B * p) * W = -(B * p * W) from by ring]
      exact pow_le_pow_left₀
        (mul_nonneg h1e_pos.le (mul_nonneg (mul_nonneg hB hp.le) hW_nn)) h1e ρ
    have hW_lb : (1 - Real.exp (-1)) * (B * p * (L * actWidth α αBar m ℓ)) ≤
        (1 - Real.exp (-1)) * (B * p * W) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW (mul_nonneg hB hp.le)) h1e_pos.le
    have h0_le : 0 ≤ (1 - Real.exp (-1)) * (B * p * (L * actWidth α αBar m ℓ)) :=
      mul_nonneg h1e_pos.le (mul_nonneg (mul_nonneg hB hp.le) (mul_nonneg hL_pos.le hact_nn))
    have hprod_lb := mul_le_mul (div_le_div_of_nonneg_right hH h2ρ)
      ((pow_le_pow_left₀ h0_le hW_lb ρ).trans hpow_ge) (pow_nonneg h0_le ρ)
      (div_nonneg hH_nn h2ρ)
    have hlam_pow : (Real.sqrt (compLambda α m)) ^ ℓ ≤
        ((compLambda α m) ^ ℓ) ^ ρ / (compLambda α m) ^ ((ℓ : ℝ) / 2) := by
      have h1 : (compLambda α m) ^ ((ℓ : ℝ) / 2) = (Real.sqrt (compLambda α m)) ^ ℓ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hlam_pos.le]; congr 1; ring
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlam_pos _), h1]
      calc (Real.sqrt (compLambda α m)) ^ ℓ * (Real.sqrt (compLambda α m)) ^ ℓ
        _ = ((Real.sqrt (compLambda α m)) ^ 2) ^ ℓ := by ring
        _ = (compLambda α m) ^ ℓ := by rw [Real.sq_sqrt hlam_pos.le]
        _ ≤ ((compLambda α m) ^ ℓ) ^ ρ := le_self_pow₀ (one_le_pow₀ hlam.le) (by omega)
    have hact_div : w₀ ^ ρ * (Real.sqrt (compLambda α m)) ^ ℓ ≤
        (actWidth α αBar m ℓ) ^ ρ / (compLambda α m) ^ ((ℓ : ℝ) / 2) := by
      have hact_pow : (w₀ * (compLambda α m) ^ ℓ) ^ ρ ≤ (actWidth α αBar m ℓ) ^ ρ :=
        pow_le_pow_left₀ (mul_nonneg hw₀_nn (pow_nonneg hlam_pos.le ℓ))
          (actWidth_ge_const_mul_pow hα hαBar hm ℓ) ρ
      refine (mul_le_mul_of_nonneg_left hlam_pow (pow_nonneg hw₀_nn ρ)).trans ?_
      rw [← mul_div_assoc, ← mul_pow]
      exact div_le_div_of_nonneg_right hact_pow (Real.rpow_nonneg hlam_pos.le _)
    have hlhs_le : B ^ ρ * δ_ρ * (Real.sqrt (compLambda α m)) ^ ℓ ≤
        L / (compLambda α m) ^ ((ℓ : ℝ) / 2) / (2 * (ρ : ℝ)) *
          ((1 - Real.exp (-1)) * (B * p * (L * actWidth α αBar m ℓ))) ^ ρ :=
      calc B ^ ρ * δ_ρ * (Real.sqrt (compLambda α m)) ^ ℓ
        _ = B ^ ρ * ((1 - Real.exp (-1)) ^ ρ / (2 * (ρ : ℝ))) *
              (w₀ ^ ρ * (Real.sqrt (compLambda α m)) ^ ℓ) := by dsimp only [δ_ρ]; ring
        _ ≤ B ^ ρ * ((1 - Real.exp (-1)) ^ ρ / (2 * (ρ : ℝ))) *
              ((actWidth α αBar m ℓ) ^ ρ / (compLambda α m) ^ ((ℓ : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hact_div (by positivity)
        _ = B ^ ρ * ((1 - Real.exp (-1)) ^ ρ / (2 * (ρ : ℝ))) * (L ^ (ρ + 1) * p ^ ρ) *
              ((actWidth α αBar m ℓ) ^ ρ / (compLambda α m) ^ ((ℓ : ℝ) / 2)) := by
            rw [hpL, mul_one]
        _ = _ := by rw [mul_pow, mul_pow, mul_pow, mul_pow, pow_succ']; ring
    exact hlhs_le.trans hprod_lb
  · have hexp_ge : 1 - Real.exp (-1) ≤ 1 - Real.exp (-(B * p) * W) :=
      sub_le_sub_left (Real.exp_le_exp.mpr (by linarith [lt_of_not_ge hBpW])) 1
    have hprod_ge := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1e_pos.le hexp_ge ρ)
      (div_nonneg hH_nn h2ρ)
    refine (hsub2 (lt_of_not_ge hBpW)).trans (le_trans ?_ hprod_ge); ring_nf; rfl

private lemma layer_fail_prob_truncated {ρ m : ℕ} (hρ : 1 ≤ ρ) {α αBar B C : ℝ}
    (hα : 0 < α) (hαBar : α < αBar) (hm : 2 / α < (m : ℝ)) (hC : 0 < C) :
    let w₀ := min ((αBar - α) / 2) ((αBar - α) * blockingH α m 0 / compLambda α m)
    let δ_ρ := w₀ ^ ρ * (1 - Real.exp (-1)) ^ ρ / (2 * (ρ : ℝ))
    0 < δ_ρ ∧ (1 ≤ B → ∃ p₀ > 0, ∀ p : ℝ, 0 < p → p ≤ p₀ →
      B * p ≤ 1 ∧ ∀ (BpU : unitInterval), (BpU : ℝ) = B * p →
      ∀ ℓ_max : ℕ,
        p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) * blockingG α m ℓ_max ≤ compLambda α m * (C / p) →
        ∀ (k₀ : ℤ) (ℓ : ℕ), ℓ ≤ ℓ_max →
          (bernoulliHomMeasure (ℤ × ℤ) BpU).real
              (firstFailLayer (p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1))) α αBar m ρ k₀ ℓ) ≤
            (m : ℝ) * Real.exp (-B ^ ρ * δ_ρ * (Real.sqrt (compLambda α m)) ^ ℓ)) := by
  intro w₀ δ_ρ
  have hm2 : 2 < α * (m : ℝ) := (div_lt_iff₀' hα).mp hm
  have hlam := one_lt_compLambda hα hm
  have hlam_pos := zero_lt_one.trans hlam
  have hw₀_pos : 0 < w₀ := lt_min (by linarith)
    (div_pos (mul_pos (sub_pos.mpr hαBar) (blockingH_pos hm2 0)) hlam_pos)
  have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr hρ
  have hδ_pos : 0 < δ_ρ := div_pos (mul_pos (pow_pos hw₀_pos ρ) (pow_pos h1e ρ)) (by linarith)
  refine ⟨hδ_pos, fun hB1 ↦ ?_⟩
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  by_cases hρ1 : ρ = 1
  · subst hρ1
    refine ⟨1 / B, one_div_pos.mpr hB_pos, fun p hp hp_le ↦ ⟨(le_div_iff₀' hB_pos).mp hp_le,
      fun BpU hBpU _ _ k₀ ℓ _ ↦ ?_⟩⟩
    have h0 := layer_fail_prob_rho_one hα hαBar hm hB_pos.le hp hBpU k₀ ℓ
    rw [show -((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1) = -1 / 2 from by norm_num]
    simp only [pow_one] at h0 ⊢
    refine h0.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg m))
    have hδ_le : δ_ρ ≤ w₀ := by
      dsimp only [δ_ρ]; rw [pow_one, pow_one, show (2 * ((1 : ℕ) : ℝ)) = 2 from by norm_num]
      nlinarith [show 1 - Real.exp (-1) ≤ 1 by linarith [Real.exp_pos (-1)]]
    nlinarith [mul_nonneg hB_pos.le (pow_nonneg (Real.sqrt_nonneg (compLambda α m)) ℓ)]
  · have hρ2 : 2 ≤ ρ := by omega
    have hρ_real : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ2
    let K_C : ℝ := 2 * compLambda α m * C / α; have hK_C : 0 < K_C := by positivity
    let c_ρ' : ℝ := (1 - Real.exp (-1)) ^ ρ / (2 * (ρ : ℝ))
    have hc_ρ' : 0 < c_ρ' := div_pos (pow_pos h1e ρ) (by linarith)
    have hρp1 : (ρ : ℝ) + 1 ≠ 0 := by positivity
    let e₁ : ℝ := (2 * (ρ : ℝ) - 1) / (2 * ((ρ : ℝ) + 1))
    let e₂ : ℝ := ((ρ : ℝ) - 1) / ((ρ : ℝ) + 1)
    have he₁ : 0 < e₁ := div_pos (by linarith) (by linarith)
    have he₂ : 0 < e₂ := div_pos (by linarith) (by linarith)
    let p₁ : ℝ := (2 * (ρ : ℝ) * Real.sqrt K_C) ^ (-1 / e₁)
    let p₂ : ℝ := (c_ρ' / (K_C * B ^ ρ * δ_ρ)) ^ (1 / e₂)
    refine ⟨min (1 / B) (min p₁ p₂), lt_min (one_div_pos.mpr hB_pos)
      (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)),
      fun p hp hp_le ↦ ⟨(le_div_iff₀' hB_pos).mp (le_trans hp_le (min_le_left _ _)),
        fun BpU hBpU ℓ_max hℓmax k₀ ℓ hℓ ↦ ?_⟩⟩
    let L := p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)); have hL_pos : 0 < L := Real.rpow_pos_of_pos hp _
    have hpL_pow : L ^ (ρ + 1) * p ^ ρ = 1 := by
      have h1 : L ^ (ρ + 1) = p ^ (-(ρ : ℝ)) := by
        dsimp only [L]; rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
        congr 1; push_cast; field_simp [hρp1]
      rw [h1, ← Real.rpow_natCast p ρ, ← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero]
    have hpow_max : (compLambda α m) ^ ℓ_max ≤ K_C * p ^ (-1 / ((ρ : ℝ) + 1)) := by
      rw [blockingG_def] at hℓmax
      have hpL : (p * L)⁻¹ = p ^ (-1 / ((ρ : ℝ) + 1)) := by
        dsimp only [L]; rw [mul_comm p _, ← Real.rpow_add_one hp.ne', ← Real.rpow_neg hp.le]
        congr 1; field_simp [hρp1]; ring
      have hmul : L * (α / 2) * (compLambda α m) ^ ℓ_max ≤ compLambda α m * (C / p) := by
        rw [mul_assoc]; exact hℓmax
      refine ((le_div_iff₀' (mul_pos hL_pos (half_pos hα))).mpr hmul).trans_eq ?_
      rw [← hpL]; dsimp only [K_C]; field_simp [hL_pos.ne', hα.ne', hp.ne']
    have hceil_H : L / (compLambda α m) ^ ((ℓ : ℝ) / 2) ≤ ((layerBoxHeight L α m ℓ).toNat : ℝ) :=
      (Int.le_ceil _).trans (by rw [← layerBoxHeight_def]; exact_mod_cast Int.self_le_toNat _)
    have hH_lb_e1 : (Real.sqrt K_C)⁻¹ * p ^ (-e₁) ≤ (layerBoxHeight L α m ℓ : ℝ) := by
      have hceil : L / (compLambda α m) ^ ((ℓ : ℝ) / 2) ≤ (layerBoxHeight L α m ℓ : ℝ) := by
        rw [layerBoxHeight_def]; exact Int.le_ceil _
      have hlam_le : (compLambda α m) ^ ((ℓ : ℝ) / 2) ≤
          Real.sqrt K_C * p ^ (-1 / (2 * ((ρ : ℝ) + 1))) := by
        have h1 := Real.rpow_le_rpow_of_exponent_le hlam.le
          (div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hℓ) (by norm_num : (0 : ℝ) ≤ 2))
        have h2 :
            (compLambda α m) ^ ((ℓ_max : ℝ) / 2) = Real.sqrt ((compLambda α m) ^ ℓ_max) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hlam_pos.le]
          congr 1; ring
        have h3 := Real.sqrt_le_sqrt hpow_max
        rw [Real.sqrt_mul hK_C.le, Real.sqrt_eq_rpow (p ^ (-1 / ((ρ : ℝ) + 1))),
          ← Real.rpow_mul hp.le] at h3
        refine h1.trans (h2.symm ▸ h3.trans_eq ?_); congr 2; field_simp [hρp1]
      have hpow_e1 : L / p ^ (-1 / (2 * ((ρ : ℝ) + 1))) = p ^ (-e₁) := by
        dsimp only [L, e₁]; rw [← Real.rpow_sub hp]; congr 1; field_simp [hρp1]; ring
      calc (Real.sqrt K_C)⁻¹ * p ^ (-e₁)
        _ = L / (Real.sqrt K_C * p ^ (-1 / (2 * ((ρ : ℝ) + 1)))) := by rw [← hpow_e1]; ring
        _ ≤ _ := (div_le_div_of_nonneg_left hL_pos.le (Real.rpow_pos_of_pos hlam_pos _)
              hlam_le).trans hceil
    have hpe1 : 2 * (ρ : ℝ) * Real.sqrt K_C ≤ p ^ (-e₁) := by
      have hr := Real.rpow_le_rpow_of_nonpos hp
        (le_trans hp_le (le_trans (min_le_right _ _) (min_le_left _ _))) (neg_nonpos.mpr he₁.le)
      dsimp only [p₁] at hr
      rwa [← Real.rpow_mul (by positivity : 0 ≤ 2 * (ρ : ℝ) * Real.sqrt K_C),
        show (-1 / e₁) * (-e₁) = 1 from by field_simp [he₁.ne'], Real.rpow_one] at hr
    have hH_2rho : 2 * ρ ≤ (layerBoxHeight L α m ℓ).toNat := by
      have hle : (2 * (ρ : ℝ)) ≤ (layerBoxHeight L α m ℓ : ℝ) :=
        calc (2 * (ρ : ℝ)) = (Real.sqrt K_C)⁻¹ * (2 * (ρ : ℝ) * Real.sqrt K_C) := by
              field_simp [(Real.sqrt_pos.mpr hK_C).ne']
          _ ≤ (Real.sqrt K_C)⁻¹ * p ^ (-e₁) :=
              mul_le_mul_of_nonneg_left hpe1 (inv_nonneg.mpr (Real.sqrt_nonneg K_C))
          _ ≤ _ := hH_lb_e1
      have hH_int : (2 * ρ : ℤ) ≤ layerBoxHeight L α m ℓ := by exact_mod_cast hle
      omega
    have hsub2 : 1 < B * p * ((rescale L (actWidth α αBar m ℓ)).toNat : ℝ) →
        B ^ ρ * δ_ρ * (Real.sqrt (compLambda α m)) ^ ℓ ≤
        c_ρ' * ((layerBoxHeight L α m ℓ).toNat : ℝ) := fun _ ↦ by
      have hlam_sq : (compLambda α m) ^ ((ℓ : ℝ) / 2) * (Real.sqrt (compLambda α m)) ^ ℓ =
          (compLambda α m) ^ ℓ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hlam_pos.le,
          ← Real.rpow_add hlam_pos, ← Real.rpow_natCast]; congr 1; ring
      have hH_div : L / (compLambda α m) ^ ℓ_max ≤
          ((layerBoxHeight L α m ℓ).toNat : ℝ) / (Real.sqrt (compLambda α m)) ^ ℓ := by
        rw [le_div_iff₀ (pow_pos (Real.sqrt_pos.mpr hlam_pos) ℓ)]
        calc (L / (compLambda α m) ^ ℓ_max) * (Real.sqrt (compLambda α m)) ^ ℓ
          _ ≤ (L / (compLambda α m) ^ ℓ) * (Real.sqrt (compLambda α m)) ^ ℓ :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hL_pos.le
                (pow_pos hlam_pos ℓ) (pow_le_pow_right₀ hlam.le hℓ))
                (pow_nonneg (Real.sqrt_nonneg _) ℓ)
          _ = L / (compLambda α m) ^ ((ℓ : ℝ) / 2) := by
              rw [div_mul_eq_mul_div, div_eq_div_iff (pow_pos hlam_pos ℓ).ne'
                (Real.rpow_pos_of_pos hlam_pos _).ne']
              calc L * (Real.sqrt (compLambda α m)) ^ ℓ * (compLambda α m) ^ ((ℓ : ℝ) / 2)
                _ = L * ((compLambda α m) ^ ((ℓ : ℝ) / 2) *
                      (Real.sqrt (compLambda α m)) ^ ℓ) := by ring
                _ = L * (compLambda α m) ^ ℓ := by rw [hlam_sq]
          _ ≤ _ := hceil_H
      have hpow_e2 : L / p ^ (-1 / ((ρ : ℝ) + 1)) = p ^ (-e₂) := by
        dsimp only [L, e₂]; rw [← Real.rpow_sub hp]; congr 1; field_simp [hρp1]; ring
      have hL_max : K_C⁻¹ * p ^ (-e₂) ≤ L / (compLambda α m) ^ ℓ_max :=
        calc K_C⁻¹ * p ^ (-e₂) = L / (K_C * p ^ (-1 / ((ρ : ℝ) + 1))) := by rw [← hpow_e2]; ring
          _ ≤ L / (compLambda α m) ^ ℓ_max :=
              div_le_div_of_nonneg_left hL_pos.le (pow_pos hlam_pos ℓ_max) hpow_max
      have hpe2 : B ^ ρ * δ_ρ * K_C / c_ρ' ≤ p ^ (-e₂) := by
        have hr := Real.rpow_le_rpow_of_nonpos hp
          (le_trans hp_le (le_trans (min_le_right _ _) (min_le_right _ _)))
          (neg_nonpos.mpr he₂.le)
        dsimp only [p₂] at hr
        rw [← Real.rpow_mul (by positivity : 0 ≤ c_ρ' / (K_C * B ^ ρ * δ_ρ)),
          show (1 / e₂) * (-e₂) = -1 from by field_simp [he₂.ne'], Real.rpow_neg_one, inv_div]
          at hr
        rwa [show (K_C * B ^ ρ * δ_ρ) / c_ρ' = B ^ ρ * δ_ρ * K_C / c_ρ' by ring] at hr
      have hmain : B ^ ρ * δ_ρ ≤
          c_ρ' * (((layerBoxHeight L α m ℓ).toNat : ℝ) / (Real.sqrt (compLambda α m)) ^ ℓ) :=
        calc B ^ ρ * δ_ρ = c_ρ' * (K_C⁻¹ * (B ^ ρ * δ_ρ * K_C / c_ρ')) := by
              field_simp [hc_ρ'.ne', hK_C.ne']
          _ ≤ c_ρ' * (K_C⁻¹ * p ^ (-e₂)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpe2 (inv_nonneg.mpr hK_C.le))
                hc_ρ'.le
          _ ≤ _ := mul_le_mul_of_nonneg_left (hL_max.trans hH_div) hc_ρ'.le
      have hsq_pos : 0 < (Real.sqrt (compLambda α m)) ^ ℓ :=
        pow_pos (Real.sqrt_pos.mpr hlam_pos) ℓ
      calc B ^ ρ * δ_ρ * (Real.sqrt (compLambda α m)) ^ ℓ
        _ ≤ c_ρ' * (((layerBoxHeight L α m ℓ).toNat : ℝ) / (Real.sqrt (compLambda α m)) ^ ℓ) *
              (Real.sqrt (compLambda α m)) ^ ℓ := mul_le_mul_of_nonneg_right hmain hsq_pos.le
        _ = c_ρ' * ((layerBoxHeight L α m ℓ).toNat : ℝ) := by field_simp [hsq_pos.ne']
    have hW_ge : L * actWidth α αBar m ℓ ≤ ((rescale L (actWidth α αBar m ℓ)).toNat : ℝ) :=
      (le_rescale L _).trans (by exact_mod_cast Int.self_le_toNat _)
    have hexp_bd := box_fail_exponent_rho_ge_two hρ2 hα hαBar hm hB_pos.le hp hpL_pow hceil_H
      hW_ge hL_pos hsub2
    refine layer_fail_prob_union_bound L α αBar m ρ ℓ k₀ BpU fun i _ ↦ ?_
    refine (box_fail_prob_rows_bound hρ2 hL_pos hα hm BpU _ hH_2rho).trans
      (Real.exp_le_exp.mpr ?_)
    rw [hBpU]; nlinarith

private lemma tail_step_algebra {α αBar : ℝ} {m : ℕ} (hα : 0 < α) (hαBar : α < αBar)
    (hm : 2 / α < (m : ℝ)) (n ℓ : ℕ) {A : ℝ} :
    (m : ℝ) * Real.exp (-A * (Real.sqrt (compLambda α m)) ^ ℓ) *
        (2 : ℝ) ^ (-Real.sqrt ((n + 1 - gapShift α αBar m ℓ : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (-Real.sqrt ((n + 1 : ℕ) : ℝ)) *
        ((m : ℝ) * Real.exp (-(A - Real.log 2 * Real.sqrt (2 * gapWidthConst α αBar m)) *
          (Real.sqrt (compLambda α m)) ^ ℓ)) := by
  have hlam_pos := zero_lt_one.trans (one_lt_compLambda hα hm)
  have hD_pos := lt_trans zero_lt_two (two_lt_gapWidthConst (m := m) hαBar)
  let s := gapShift α αBar m ℓ
  have hsqrt1 : Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
      Real.sqrt ((n + 1 - s : ℕ) : ℝ) + Real.sqrt (s : ℝ) :=
    (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : n + 1 ≤ (n + 1 - s) + s))).trans
      (sqrt_add_le (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hsqrt_s : Real.sqrt (s : ℝ) ≤
      Real.sqrt (2 * gapWidthConst α αBar m) * (Real.sqrt (compLambda α m)) ^ ℓ := by
    have h1 := Real.sqrt_le_sqrt (gapShift_le_two_mul hα hαBar hm ℓ)
    rwa [Real.sqrt_mul (by positivity), sqrt_pow_of_nonneg hlam_pos.le] at h1
  have h2pow : (2 : ℝ) ^ (-Real.sqrt ((n + 1 - s : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (-Real.sqrt ((n + 1 : ℕ) : ℝ)) *
        Real.exp (Real.log 2 * Real.sqrt (2 * gapWidthConst α αBar m) *
          (Real.sqrt (compLambda α m)) ^ ℓ) :=
    calc (2 : ℝ) ^ (-Real.sqrt ((n + 1 - s : ℕ) : ℝ))
      _ ≤ (2 : ℝ) ^ (-Real.sqrt ((n + 1 : ℕ) : ℝ) +
            Real.sqrt (2 * gapWidthConst α αBar m) * (Real.sqrt (compLambda α m)) ^ ℓ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ (-Real.sqrt ((n + 1 : ℕ) : ℝ)) *
            (2 : ℝ) ^ (Real.sqrt (2 * gapWidthConst α αBar m) *
              (Real.sqrt (compLambda α m)) ^ ℓ) :=
          Real.rpow_add (by norm_num) _ _
      _ = (2 : ℝ) ^ (-Real.sqrt ((n + 1 : ℕ) : ℝ)) *
            Real.exp (Real.log 2 * Real.sqrt (2 * gapWidthConst α αBar m) *
              (Real.sqrt (compLambda α m)) ^ ℓ) := by
          congr 1; rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
  refine (mul_le_mul_of_nonneg_left h2pow
    (mul_nonneg (Nat.cast_nonneg m) (Real.exp_pos _).le)).trans_eq ?_
  rw [show -(A - Real.log 2 * Real.sqrt (2 * gapWidthConst α αBar m)) *
      (Real.sqrt (compLambda α m)) ^ ℓ = -A * (Real.sqrt (compLambda α m)) ^ ℓ +
      Real.log 2 * Real.sqrt (2 * gapWidthConst α αBar m) *
        (Real.sqrt (compLambda α m)) ^ ℓ by ring, Real.exp_add]
  ring

private lemma tail_bound_step {L α αBar : ℝ} {m ρ : ℕ}
    (hL : 1 ≤ L) (hα : 0 < α) (hαBar : α < αBar) (hm : 2 / α < (m : ℝ))
    (BpU : unitInterval) (k₀ : ℤ) (n : ℕ) {A : ℝ}
    (P : ℤ → (ℤ × ℤ → Bool) → Prop) (N : ℕ → Prop)
    (hc_sum : Summable fun ℓ : ℕ ↦
      (m : ℝ) * Real.exp (-(A - Real.log 2 * Real.sqrt (2 * gapWidthConst α αBar m)) *
        (Real.sqrt (compLambda α m)) ^ ℓ))
    (hc_le : ∑' ℓ : ℕ,
      (m : ℝ) * Real.exp (-(A - Real.log 2 * Real.sqrt (2 * gapWidthConst α αBar m)) *
        (Real.sqrt (compLambda α m)) ^ ℓ) ≤ 1)
    (hE_sub : {β : ℤ × ℤ → Bool | ∀ j : ℕ, j < n + 1 → ¬ P (k₀ + (j : ℤ)) β} ⊆
      ⋃ ℓ : ℕ, ⋃ (_ : N ℓ), firstFailLayer L α αBar m ρ k₀ ℓ ∩
        {β | ∀ j : ℕ, j < n + 1 - gapShift α αBar m ℓ →
          ¬ P (k₀ + (gapShift α αBar m ℓ : ℤ) + (j : ℤ)) β})
    (hT_meas : ∀ ℓ : ℕ, MeasurableSet {β | ∀ j : ℕ, j < n + 1 - gapShift α αBar m ℓ →
      ¬ P (k₀ + (gapShift α αBar m ℓ : ℤ) + (j : ℤ)) β})
    (hT_block : ∀ ℓ : ℕ,
      MeasurableSet[TauCeti.Probability.blockSigma (fun z (β : ℤ × ℤ → Bool) ↦ β z)
        (⋃ k' ≥ k₀ + (gapShift α αBar m ℓ : ℤ), ⋃ ℓ' : ℕ,
          (actSitesLayer L α αBar m ℓ' k' : Set (ℤ × ℤ)))]
        {β | ∀ j : ℕ, j < n + 1 - gapShift α αBar m ℓ →
          ¬ P (k₀ + (gapShift α αBar m ℓ : ℤ) + (j : ℤ)) β})
    (hfail : ∀ ℓ : ℕ, N ℓ →
      (bernoulliHomMeasure (ℤ × ℤ) BpU).real (firstFailLayer L α αBar m ρ k₀ ℓ) ≤
        (m : ℝ) * Real.exp (-A * (Real.sqrt (compLambda α m)) ^ ℓ))
    (hih : ∀ ℓ : ℕ, N ℓ →
      (bernoulliHomMeasure (ℤ × ℤ) BpU).real
          {β | ∀ j : ℕ, j < n + 1 - gapShift α αBar m ℓ →
            ¬ P (k₀ + (gapShift α αBar m ℓ : ℤ) + (j : ℤ)) β} ≤
        (2 : ℝ) ^ (-Real.sqrt ((n + 1 - gapShift α αBar m ℓ : ℕ) : ℝ))) :
    (bernoulliHomMeasure (ℤ × ℤ) BpU).real
        {β | ∀ j : ℕ, j < n + 1 → ¬ P (k₀ + (j : ℤ)) β} ≤
      (2 : ℝ) ^ (-Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
  let μ := bernoulliHomMeasure (ℤ × ℤ) BpU
  let T : ℕ → Set (ℤ × ℤ → Bool) := fun ℓ ↦
    {β | ∀ j : ℕ, j < n + 1 - gapShift α αBar m ℓ →
      ¬ P (k₀ + (gapShift α αBar m ℓ : ℤ) + (j : ℤ)) β}
  let E : ℕ → Set (ℤ × ℤ → Bool) := fun ℓ ↦ ⋃ (_ : N ℓ), firstFailLayer L α αBar m ρ k₀ ℓ ∩ T ℓ
  have hZ : iIndepFun (fun z (β : ℤ × ℤ → Bool) ↦ β z) μ := by
    dsimp only [μ]; rw [bernoulliHomMeasure_def]; exact iIndepFun_eval_bernoulliProdMeasure _
  have hE_disj : Pairwise (Function.onFun Disjoint E) := fun _ _ hne ↦
    (pairwiseDisjoint_firstFailLayer L α αBar m ρ k₀ hne).mono
      (Set.iUnion_subset fun _ ↦ Set.inter_subset_left)
      (Set.iUnion_subset fun _ ↦ Set.inter_subset_left)
  have hE_meas : ∀ ℓ : ℕ, MeasurableSet (E ℓ) := fun ℓ ↦
    MeasurableSet.iUnion fun _ ↦
      (measurableSet_firstFailLayer L α αBar m ρ k₀ ℓ).inter (hT_meas ℓ)
  let g : ℕ → ℝ := fun ℓ ↦ (2 : ℝ) ^ (-Real.sqrt ((n + 1 : ℕ) : ℝ)) *
    ((m : ℝ) * Real.exp (-(A - Real.log 2 * Real.sqrt (2 * gapWidthConst α αBar m)) *
      (Real.sqrt (compLambda α m)) ^ ℓ))
  have hμE_le : ∀ ℓ : ℕ, μ (E ℓ) ≤ ENNReal.ofReal (g ℓ) := fun ℓ ↦ by
    by_cases hN : N ℓ
    · have hE_eq : E ℓ = firstFailLayer L α αBar m ρ k₀ ℓ ∩ T ℓ := by ext β; simp [E, hN]
      have hind := TauCeti.Probability.indep_blockSigma_of_disjoint hZ
        (fun _ ↦ measurable_pi_apply _)
        (disjoint_actSitesUpTo_gapShift k₀ hL hα hαBar hm (ℓ := ℓ))
      have hmul := (hind.indepSet_of_measurableSet
        (measurableSet_blockSigma_firstFailLayer L α αBar m ρ k₀ ℓ)
        (hT_block ℓ)).measure_inter_eq_mul
      rw [hE_eq, hmul, ← ofReal_measureReal (measure_ne_top μ (firstFailLayer L α αBar m ρ k₀ ℓ)),
        ← ofReal_measureReal (measure_ne_top μ (T ℓ)), ← ENNReal.ofReal_mul measureReal_nonneg]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul (hfail ℓ hN) (hih ℓ hN) measureReal_nonneg
        (by positivity)).trans (tail_step_algebra hα hαBar hm n ℓ))
    · have hE_eq : E ℓ = ∅ := by ext β; simp [E, hN]
      simp [hE_eq]
  have hμ_le : μ {β | ∀ j : ℕ, j < n + 1 → ¬ P (k₀ + (j : ℤ)) β} ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-Real.sqrt ((n + 1 : ℕ) : ℝ))) :=
    calc μ {β | ∀ j : ℕ, j < n + 1 → ¬ P (k₀ + (j : ℤ)) β}
      _ ≤ μ (⋃ ℓ : ℕ, E ℓ) := measure_mono hE_sub
      _ = ∑' ℓ : ℕ, μ (E ℓ) := measure_iUnion hE_disj hE_meas
      _ ≤ ∑' ℓ : ℕ, ENNReal.ofReal (g ℓ) := tsum_le_tsum hμE_le
      _ = ENNReal.ofReal (∑' ℓ : ℕ, g ℓ) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            (hc_sum.mul_left _)).symm
      _ = ENNReal.ofReal ((2 : ℝ) ^ (-Real.sqrt ((n + 1 : ℕ) : ℝ)) * ∑' ℓ : ℕ,
            (m : ℝ) * Real.exp (-(A - Real.log 2 * Real.sqrt (2 * gapWidthConst α αBar m)) *
              (Real.sqrt (compLambda α m)) ^ ℓ)) := by congr 1; exact tsum_mul_left
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-Real.sqrt ((n + 1 : ℕ) : ℝ))) := by
          simpa using ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hc_le (by positivity))
  rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hμ_le

private lemma tail_induction_bound {L α αBar : ℝ} {m ρ : ℕ}
    (hL : 1 ≤ L) (hα : 0 < α) (hαBar : α < αBar) (hm : 2 / α < (m : ℝ))
    (BpU : unitInterval) {A : ℝ} (S : Set ℕ) (hS_down : ∀ a b : ℕ, a ≤ b → b ∈ S → a ∈ S)
    (P : ℤ → (ℤ × ℤ → Bool) → Prop)
    (hP_iff : ∀ k β, P k β ↔ ∀ ℓ ∈ S, IsSuccessfulLayerBool L α αBar m ρ ℓ
      (rescale L (k : ℝ), -rescale L (sigmaConst α m)) β)
    (hP_meas : ∀ k, MeasurableSet {β | P k β})
    (hc_sum : Summable fun ℓ : ℕ ↦
      (m : ℝ) * Real.exp (-(A - Real.log 2 * Real.sqrt (2 * gapWidthConst α αBar m)) *
        (Real.sqrt (compLambda α m)) ^ ℓ))
    (hc_le : ∑' ℓ : ℕ,
      (m : ℝ) * Real.exp (-(A - Real.log 2 * Real.sqrt (2 * gapWidthConst α αBar m)) *
        (Real.sqrt (compLambda α m)) ^ ℓ) ≤ 1)
    (hfail : ∀ (k₀ : ℤ) (ℓ : ℕ), ℓ ∈ S →
      (bernoulliHomMeasure (ℤ × ℤ) BpU).real (firstFailLayer L α αBar m ρ k₀ ℓ) ≤
        (m : ℝ) * Real.exp (-A * (Real.sqrt (compLambda α m)) ^ ℓ))
    (k₀ : ℤ) (z : ℕ) :
    (bernoulliHomMeasure (ℤ × ℤ) BpU).real {β | ∀ j : ℕ, j < z → ¬ P (k₀ + (j : ℤ)) β} ≤
      (2 : ℝ) ^ (-Real.sqrt (z : ℝ)) := by
  induction z using Nat.strong_induction_on generalizing k₀ with
  | ind z ih =>
    cases z with
    | zero => simp
    | succ n =>
      refine tail_bound_step hL hα hαBar hm BpU k₀ n P (fun ℓ ↦ ℓ ∈ S) hc_sum hc_le
        (fun β hβ ↦ ?_) (fun ℓ ↦ ?_) (fun ℓ ↦ ?_) (fun ℓ hℓ ↦ hfail k₀ ℓ hℓ)
        (fun ℓ _ ↦ ih (n + 1 - gapShift α αBar m ℓ)
          (by have := one_le_gapShift hα hαBar hm ℓ; omega)
          (k₀ + (gapShift α αBar m ℓ : ℤ)))
      · classical
        have h0 : ¬ P k₀ β := by simpa using hβ 0 (Nat.succ_pos n)
        rw [hP_iff] at h0; push Not at h0
        have hex : ∃ ℓ : ℕ, ¬ IsSuccessfulLayerBool L α αBar m ρ ℓ
            (rescale L (k₀ : ℝ), -rescale L (sigmaConst α m)) β := let ⟨ℓ, _, h⟩ := h0; ⟨ℓ, h⟩
        let ℓ := Nat.find hex
        have hℓS : ℓ ∈ S := let ⟨_, hℓ'S, hℓ'⟩ := h0; hS_down ℓ _ (Nat.find_le hℓ') hℓ'S
        refine Set.mem_iUnion.mpr ⟨ℓ, Set.mem_iUnion.mpr ⟨hℓS,
          ⟨⟨fun j hj ↦ not_not.mp (Nat.find_min hex hj), Nat.find_spec hex⟩, fun j hj ↦ ?_⟩⟩⟩
        convert hβ (gapShift α αBar m ℓ + j) (by omega) using 2; push_cast; ring
      · rw [show {β : ℤ × ℤ → Bool | ∀ j < n + 1 - gapShift α αBar m ℓ,
            ¬ P (k₀ + (gapShift α αBar m ℓ : ℤ) + (j : ℤ)) β} =
            ⋂ j ∈ Finset.range (n + 1 - gapShift α αBar m ℓ),
              {β | P (k₀ + (gapShift α αBar m ℓ : ℤ) + (j : ℤ)) β}ᶜ by ext β; simp]
        exact MeasurableSet.biInter (Finset.range (n + 1 - gapShift α αBar m ℓ)).countable_toSet
          fun _ _ ↦ (hP_meas _).compl
      · rw [show {β : ℤ × ℤ → Bool | ∀ j < n + 1 - gapShift α αBar m ℓ,
            ¬ P (k₀ + (gapShift α αBar m ℓ : ℤ) + (j : ℤ)) β} =
            ⋂ j ∈ Finset.range (n + 1 - gapShift α αBar m ℓ), (⋂ ℓ' ∈ S,
              {β | IsSuccessfulLayerBool L α αBar m ρ ℓ'
                (rescale L ((k₀ + (gapShift α αBar m ℓ : ℤ) + (j : ℤ) : ℤ) : ℝ),
                  -rescale L (sigmaConst α m)) β})ᶜ by ext β; simp [hP_iff]]
        exact measurableSet_blockSigma_not_tail_aux _ α αBar m ρ
          (k₀ + (gapShift α αBar m ℓ : ℤ)) (n + 1 - gapShift α αBar m ℓ) S

/-- Stretched-exponential tail bound for gaps between successful blocking configurations when
`ρ = 1` (`main.tex` lines 940-950), uniform across all `k₀ : ℤ` and `0 < p ≤ 1 / B`. -/
theorem finite_gaps_rho_one_tail {α αBar : ℝ} {m : ℕ} (hα : 0 < α) (hαBar : α < αBar)
    (hm : 2 / α < (m : ℝ)) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ B : ℝ, B₀ ≤ B → ∀ p : ℝ, 0 < p →
      ∀ (BpU : unitInterval), (BpU : ℝ) = B * p → ∀ (k₀ : ℤ) (z : ℕ),
        (bernoulliHomMeasure (ℤ × ℤ) BpU).real
            {β | ∀ j : ℕ, j < z → ¬ blockingBoolInd (p ^ (-1 / 2 : ℝ)) α αBar m 1 (k₀ + j) β} ≤
          (2 : ℝ) ^ (-Real.sqrt (z : ℝ)) := by
  have hm2 : 2 < α * (m : ℝ) := (div_lt_iff₀' hα).mp hm
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by
    rw [hm0, Nat.cast_zero, mul_zero] at hm2; linarith
  have hlam := one_lt_compLambda hα hm
  have hr_gt : 1 < Real.sqrt (compLambda α m) := by
    nlinarith [Real.sq_sqrt (zero_lt_one.trans hlam).le, Real.sqrt_nonneg (compLambda α m)]
  let δ₁ := min ((αBar - α) / 2) ((αBar - α) * blockingH α m 0 / compLambda α m)
  have hδ₁ : 0 < δ₁ := lt_min (by linarith)
    (div_pos (mul_pos (sub_pos.mpr hαBar) (blockingH_pos hm2 0)) (zero_lt_one.trans hlam))
  let B_req := Real.log 2 * Real.sqrt (2 * gapWidthConst α αBar m) +
    max (1 / (Real.sqrt (compLambda α m) - 1)) (Real.log ((m : ℝ) / (1 - Real.exp (-1))) + 1)
  refine ⟨max 1 (B_req / δ₁), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun B hB p hp BpU hBpU k₀ z ↦ ?_⟩
  have hB1 : 1 ≤ B := le_trans (le_max_left _ _) hB
  have hB_req : B_req ≤ B * δ₁ := (div_le_iff₀ hδ₁).mp (le_trans (le_max_right _ _) hB)
  have hp_le_one : p ≤ 1 := by have : B * p ≤ 1 := hBpU ▸ BpU.2.2; nlinarith
  have hL : 1 ≤ p ^ (-1 / 2 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_nonpos hp hp_le_one (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  have hc_ge : max (1 / (Real.sqrt (compLambda α m) - 1))
      (Real.log ((m : ℝ) / (1 - Real.exp (-1))) + 1) ≤
      B * δ₁ - Real.log 2 * Real.sqrt (2 * gapWidthConst α αBar m) := by
    dsimp only [B_req] at hB_req; linarith
  have ⟨_, hsum, htsum_le⟩ := layerSum_le_one hr_gt hm_pos hc_ge
  exact tail_induction_bound (ρ := 1) hL hα hαBar hm BpU Set.univ (fun _ _ _ _ ↦ trivial)
    (blockingBoolInd (p ^ (-1 / 2 : ℝ)) α αBar m 1)
    (fun k β ↦ by simp [blockingBoolInd_iff, isSuccessfulBlockingBool_def])
    (fun _ ↦ measurableSet_isSuccessfulBlockingBool _ α αBar m 1 _) hsum htsum_le
    (fun k' ℓ _ ↦ by
      simpa only [← neg_mul] using
        layer_fail_prob_rho_one hα hαBar hm (zero_le_one.trans hB1) hp hBpU k' ℓ) k₀ z

/-- Finite expected gap lemma (`main.tex` `\label{lem:finite gaps}`, line 914) for `ρ = 1`:
there exist `B₀ > 0` and finite `M > 0` such that for all `B ≥ B₀`, `p > 0` with `B * p ≤ 1`,
and `k : ℤ`, `E[Z_k] ≤ M`. -/
theorem finite_gaps_rho_one {α αBar : ℝ} {m : ℕ} (hα : 0 < α) (hαBar : α < αBar)
    (hm : 2 / α < (m : ℝ)) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∃ M : ℝ, 0 < M ∧
      ∀ B : ℝ, B₀ ≤ B → ∀ p : ℝ, 0 < p →
        ∀ (BpU : unitInterval), (BpU : ℝ) = B * p → ∀ k : ℤ,
          ∫⁻ β, ((rightGap (blockingBoolInd (p ^ (-1 / 2 : ℝ)) α αBar m 1) k β : ℕ∞) : ℝ≥0∞)
              ∂(bernoulliHomMeasure (ℤ × ℤ) BpU) ≤ ENNReal.ofReal M := by
  obtain ⟨B₀, hB₀, htail⟩ := finite_gaps_rho_one_tail hα hαBar hm
  exact ⟨B₀, hB₀, M_gap, M_gap_pos, fun B hB p hp BpU hBpU k ↦
    lintegral_rightGap_le_M_gap _ (fun _ ↦ measurableSet_isSuccessfulBlockingBool _ α αBar m 1 _)
      k (htail B hB p hp BpU hBpU k)⟩

/-- Supremum version of `lem:finite gaps` for `ρ = 1`: `sup_{0 < p ≤ 1/B} E[Z_k] ≤ M_gap`. -/
theorem sup_expectation_rightGap_rho_one_le {α αBar : ℝ} {m : ℕ} (hα : 0 < α)
    (hαBar : α < αBar) (hm : 2 / α < (m : ℝ)) :
    ∃ B₀ : ℝ, ∃ hB₀ : 0 < B₀, ∀ B : ℝ, ∀ hB : B₀ ≤ B, ∀ k : ℤ,
      ⨆ (p : {p : ℝ // 0 < p ∧ B * p ≤ 1}),
        (∫⁻ β, ((rightGap (blockingBoolInd (p.1 ^ (-1 / 2 : ℝ)) α αBar m 1) k β : ℕ∞) : ℝ≥0∞)
          ∂(bernoulliHomMeasure (ℤ × ℤ)
            ⟨B * p.1, mul_nonneg (lt_of_lt_of_le hB₀ hB).le p.2.1.le, p.2.2⟩)).toReal ≤
        M_gap := by
  obtain ⟨B₀, hB₀, htail⟩ := finite_gaps_rho_one_tail hα hαBar hm
  refine ⟨B₀, hB₀, fun B hB k ↦ ?_⟩
  have hB_pos : 0 < B := lt_of_lt_of_le hB₀ hB
  have : Nonempty {p : ℝ // 0 < p ∧ B * p ≤ 1} :=
    ⟨⟨1 / B, one_div_pos.mpr hB_pos, by rw [mul_one_div_cancel hB_pos.ne']⟩⟩
  refine ciSup_le fun p ↦ ENNReal.toReal_le_of_le_ofReal M_gap_pos.le ?_
  exact lintegral_rightGap_le_M_gap _
    (fun _ ↦ measurableSet_isSuccessfulBlockingBool _ α αBar m 1 _)
    k (htail B hB p.1 p.2.1 ⟨B * p.1, mul_nonneg hB_pos.le p.2.1.le, p.2.2⟩ rfl k)

/-- Stretched-exponential tail bound for truncated blocking gaps for arbitrary `1 ≤ ρ`
(`main.tex` lines 1052-1077), with `B₀` independent of `C` and holding for every `ℓ_max`
satisfying `L * blockingG α m ℓ_max ≤ compLambda α m * (C / p)`. -/
theorem finite_gaps_truncated_tail {ρ m : ℕ} (hρ : 1 ≤ ρ) {α αBar : ℝ}
    (hα : 0 < α) (hαBar : α < αBar) (hm : 2 / α < (m : ℝ)) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ B : ℝ, B₀ ≤ B → ∀ C : ℝ, 0 < C → ∃ p₀ > 0,
      ∀ p : ℝ, 0 < p → p ≤ p₀ → B * p ≤ 1 ∧
        ∀ (BpU : unitInterval), (BpU : ℝ) = B * p →
        ∀ ℓ_max : ℕ,
          p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) * blockingG α m ℓ_max ≤ compLambda α m * (C / p) →
          ∀ (k₀ : ℤ) (z : ℕ),
            (bernoulliHomMeasure (ℤ × ℤ) BpU).real
                {β | ∀ j : ℕ, j < z →
                  ¬ blockingUpToBoolInd (p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1))) α αBar m ρ ℓ_max
                    (k₀ + j) β} ≤
              (2 : ℝ) ^ (-Real.sqrt (z : ℝ)) := by
  have hm2 : 2 < α * (m : ℝ) := (div_lt_iff₀' hα).mp hm
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by
    rw [hm0, Nat.cast_zero, mul_zero] at hm2; linarith
  have hlam := one_lt_compLambda hα hm
  have hr_gt : 1 < Real.sqrt (compLambda α m) := by
    nlinarith [Real.sq_sqrt (zero_lt_one.trans hlam).le, Real.sqrt_nonneg (compLambda α m)]
  let w₀ := min ((αBar - α) / 2) ((αBar - α) * blockingH α m 0 / compLambda α m)
  let δ_ρ := w₀ ^ ρ * (1 - Real.exp (-1)) ^ ρ / (2 * (ρ : ℝ))
  have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hw₀ : 0 < w₀ := lt_min (by linarith)
    (div_pos (mul_pos (sub_pos.mpr hαBar) (blockingH_pos hm2 0)) (zero_lt_one.trans hlam))
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr hρ
  have hδ_pos : 0 < δ_ρ := div_pos (mul_pos (pow_pos hw₀ ρ) (pow_pos h1e ρ)) (by linarith)
  let B_req := Real.log 2 * Real.sqrt (2 * gapWidthConst α αBar m) +
    max (1 / (Real.sqrt (compLambda α m) - 1)) (Real.log ((m : ℝ) / (1 - Real.exp (-1))) + 1)
  refine ⟨max 1 (B_req / δ_ρ), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun B hB C hC ↦ ?_⟩
  have hB1 : 1 ≤ B := le_trans (le_max_left _ _) hB
  have hB_req : B_req ≤ B ^ ρ * δ_ρ :=
    ((div_le_iff₀ hδ_pos).mp (le_trans (le_max_right _ _) hB)).trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ hB1 (by omega)) hδ_pos.le)
  have ⟨_, h_prob⟩ := layer_fail_prob_truncated (B := B) hρ hα hαBar hm hC
  obtain ⟨p₀, hp₀, hp_bound⟩ := h_prob hB1
  refine ⟨p₀, hp₀, fun p hp hp_le ↦ ?_⟩
  obtain ⟨hpB, hfail_all⟩ := hp_bound p hp hp_le
  refine ⟨hpB, fun BpU hBpU ℓ_max hℓmax k₀ z ↦ ?_⟩
  have hp_le_one : p ≤ 1 := by nlinarith
  have hL : 1 ≤ p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) := by
    simpa using Real.rpow_le_rpow_of_nonpos hp hp_le_one
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ_pos.le) (by linarith))
  have hc_ge : max (1 / (Real.sqrt (compLambda α m) - 1))
      (Real.log ((m : ℝ) / (1 - Real.exp (-1))) + 1) ≤
      B ^ ρ * δ_ρ - Real.log 2 * Real.sqrt (2 * gapWidthConst α αBar m) := by
    dsimp only [B_req] at hB_req; linarith
  have ⟨_, hsum, htsum_le⟩ := layerSum_le_one hr_gt hm_pos hc_ge
  exact tail_induction_bound (ρ := ρ) hL hα hαBar hm BpU {ℓ | ℓ ≤ ℓ_max}
    (fun _ _ hab hb ↦ le_trans hab hb)
    (blockingUpToBoolInd (p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1))) α αBar m ρ ℓ_max)
    (fun k β ↦ by simp [blockingUpToBoolInd_iff, isSuccessfulBlockingUpToBool_def])
    (fun _ ↦ measurableSet_isSuccessfulBlockingUpToBool _ α αBar m ρ ℓ_max _) hsum htsum_le
    (fun k' ℓ hℓ ↦ by simpa only [← neg_mul] using hfail_all BpU hBpU ℓ_max hℓmax k' ℓ hℓ) k₀ z

/-- Finite expected gap lemma for arbitrary `1 ≤ ρ` (`main.tex` lines 1052-1077): there exist
`B₀ > 0` and finite `M > 0` (both independent of `C`!) such that for every `B ≥ B₀` and `C > 0`,
for all sufficiently small `p > 0` and every `ℓ_max` with
`L * blockingG α m ℓ_max ≤ compLambda α m * (C / p)`, `E[Z_k^{(ℓ_max)}] ≤ M`. -/
theorem finite_gaps_truncated {ρ m : ℕ} (hρ : 1 ≤ ρ) {α αBar : ℝ}
    (hα : 0 < α) (hαBar : α < αBar) (hm : 2 / α < (m : ℝ)) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∃ M : ℝ, 0 < M ∧ ∀ B : ℝ, B₀ ≤ B → ∀ C : ℝ, 0 < C → ∃ p₀ > 0,
      ∀ p : ℝ, 0 < p → p ≤ p₀ → B * p ≤ 1 ∧
        ∀ (BpU : unitInterval), (BpU : ℝ) = B * p →
        ∀ ℓ_max : ℕ,
          p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) * blockingG α m ℓ_max ≤ compLambda α m * (C / p) →
          ∀ k : ℤ,
            ∫⁻ β, ((rightGap (blockingUpToBoolInd (p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)))
                α αBar m ρ ℓ_max) k β : ℕ∞) : ℝ≥0∞)
              ∂(bernoulliHomMeasure (ℤ × ℤ) BpU) ≤ ENNReal.ofReal M := by
  obtain ⟨B₀, hB₀, htail⟩ := finite_gaps_truncated_tail hρ hα hαBar hm
  refine ⟨B₀, hB₀, M_gap, M_gap_pos, fun B hB C hC ↦ ?_⟩
  obtain ⟨p₀, hp₀, hp⟩ := htail B hB C hC
  exact ⟨p₀, hp₀, fun p hp_pos hp_le ↦
    ⟨(hp p hp_pos hp_le).1, fun BpU hBpU ℓ_max hℓmax k ↦
      lintegral_rightGap_le_M_gap _ (fun _ ↦ measurableSet_isSuccessfulBlockingUpToBool _
        α αBar m ρ ℓ_max _) k ((hp p hp_pos hp_le).2 BpU hBpU ℓ_max hℓmax k)⟩⟩

/-- Non-vacuity witness: `rightGap` takes both `0` and strictly positive finite values on explicit
`(ℤ × ℤ → Bool)` configurations (both for an explicit coordinate indicator and for
`blockingBoolInd`). -/
theorem exists_rightGap_zero_and_pos_finite_witness :
    ∃ (β₁ β₂ β₃ : ℤ × ℤ → Bool) (n : ℕ),
      rightGap (fun k β ↦ β (k, 0) = true) 0 β₁ = 0 ∧
      rightGap (fun k β ↦ β (k, 0) = true) 0 β₂ = (2 : ℕ∞) ∧
      rightGap (blockingBoolInd 1 1 2 3 1) 0 β₁ = 0 ∧
      0 < n ∧ rightGap (blockingBoolInd 1 1 2 3 1) 0 β₃ = (n : ℕ∞) := by
  classical
  let β₁ : ℤ × ℤ → Bool := fun _ ↦ true
  let β₂ : ℤ × ℤ → Bool := fun z ↦ decide (z.1 = 2)
  let β₃ : ℤ × ℤ → Bool := fun z ↦ decide (z ∉ actSitesLayer 1 1 2 3 0 0)
  have hm : (2 : ℝ) / 1 < (3 : ℝ) := by norm_num
  have hm2 : (2 : ℝ) < 1 * 3 := by norm_num
  have hlam := zero_lt_one.trans (one_lt_compLambda zero_lt_one hm)
  have hβ₁_blk : ∀ k : ℤ, blockingBoolInd 1 1 2 3 1 k β₁ := fun k ℓ i _ ↦
    (isSuccessfulBoxBool_one_iff _ _ _ _ _ _ _ _).mpr
      ⟨(rescale 1 k + actXLo 1 1 3 ℓ i, -rescale 1 (sigmaConst 1 3) + boxYLo 1 1 3 ℓ i),
        mem_activationBox_iff.mpr ⟨le_rfl,
          Int.add_le_add_left (actXLo_le_actXHi zero_lt_one one_lt_two hm2 ℓ i) _, le_rfl,
          Int.add_le_add_left (boxYLo_le_boxYHi zero_lt_one hlam ℓ i) _⟩, rfl⟩
  have hβ₃_zero : ¬ blockingBoolInd 1 1 2 3 1 0 β₃ := fun h ↦ by
    rcases (isSuccessfulBoxBool_one_iff _ _ _ _ _ _ _ _).mp (h 0 0 (by decide)) with
      ⟨z, hzbox, hzt⟩
    have hfalse : β₃ z = false := decide_eq_false
      (not_not.mpr (activationBox_subset_actSitesLayer (by decide : 0 < 3) 0 hzbox))
    rw [hfalse] at hzt; cases hzt
  let s : ℕ := gapShift 1 2 3 0
  have hβ₃_s : blockingBoolInd 1 1 2 3 1 (0 + (s : ℤ)) β₃ := by
    intro ℓ i hi; rw [isSuccessfulBoxBool_one_iff]
    let z : ℤ × ℤ := (rescale 1 ((0 + (s : ℤ) : ℤ) : ℝ) + actXLo 1 1 3 ℓ i,
      -rescale 1 (sigmaConst 1 3) + boxYLo 1 1 3 ℓ i)
    have hzbox : z ∈ activationBox 1 1 2 3 ℓ i
        (rescale 1 ((0 + (s : ℤ) : ℤ) : ℝ), -rescale 1 (sigmaConst 1 3)) :=
      mem_activationBox_iff.mpr ⟨le_rfl,
        Int.add_le_add_left (actXLo_le_actXHi zero_lt_one one_lt_two hm2 ℓ i) _, le_rfl,
        Int.add_le_add_left (boxYLo_le_boxYHi zero_lt_one hlam ℓ i) _⟩
    refine ⟨z, hzbox, decide_eq_true fun hmem ↦ Set.disjoint_left.mp
      (disjoint_actSitesUpTo_gapShift (L := 1) (α := 1) (αBar := 2) (m := 3) (ℓ := 0)
        0 le_rfl zero_lt_one one_lt_two hm)
      (Finset.mem_coe.mpr (actSitesLayer_subset_actSitesUpTo le_rfl 0 hmem))
      (Set.mem_iUnion₂.mpr ⟨0 + (s : ℤ), le_rfl, Set.mem_iUnion.mpr ⟨ℓ,
        Finset.mem_coe.mpr (activationBox_subset_actSitesLayer hi _ hzbox)⟩⟩)⟩
  have hpos : 0 < rightGap (blockingBoolInd 1 1 2 3 1) 0 β₃ :=
    (rightGap_pos_iff _ _ _).mpr hβ₃_zero
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top (ENat.natCast_ne_top s) (rightGap_le_of_ind hβ₃_s))
  refine ⟨β₁, β₂, β₃, n, (rightGap_eq_zero_iff _ _ _).mpr rfl, ?_,
    (rightGap_eq_zero_iff _ _ _).mpr (hβ₁_blk 0), Nat.cast_pos.mp (hn ▸ hpos), hn.symm⟩
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl]
  refine enat_eq_of_nat_le_iff fun k ↦ ?_
  rw [le_rightGap_iff, Nat.cast_le]; simp only [β₂, zero_add, decide_eq_true_eq]
  exact ⟨fun h ↦ by_contra fun hk ↦ by have h2 := h 2 (by omega); norm_num at h2,
    fun hk j hj ↦ by omega⟩

end LayerFailureAndFiniteGaps

end Papers.arxiv_2405_14723
