module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiakun Liu, H. Vincent Poor, Iickho Song,
   Wenyi Zhang, "A Rate-Distortion Analysis for Composite Sources Under Subsource-Dependent
   Fidelity Criteria", arXiv:2405.11818 (v2), https://arxiv.org/abs/2405.11818. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11818.HammingExample

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.LiminfLimsup
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Example 3: Quantized Gaussian Mixture Model (`arXiv:2405.11818v2`)

Worked Example 3 (`\label{exp:results.comparison.gmm}`, Section III-E) together with joint
non-vacuity witnesses for Theorem 4 (imperfect classification) and Corollary 6 from Jiakun Liu,
H. Vincent Poor, Iickho Song, and Wenyi Zhang, *"A Rate-Distortion Analysis for Composite Sources
Under Subsource-Dependent Fidelity Criteria"* (`arXiv:2405.11818v2`).

## Main declarations

- Example 3: `ex3BinMid`, `ex3Quantizer`,
  `ex3BinMid_ex3Quantizer`, `ex3CondMeasure`, `ex3PMF`, `ex3Subsource`, `ex3Dist`, `ex3Cls`,
  `ex3Cls_eq_zero_iff`, `ex3PMF_pos`, `ex3_subsourceProb`, `ex3_activeCriteria`,
  `ex3_reflect_symm`, `ex3_labelProb`, `ex3_labelEntropy`, `ex3_imperfect_classification`,
  `ex3_large_distortion`, `ex3_tendsto_ctcRD_sub_optRD_zero`.
- Joint non-vacuity witnesses: `nonvacuity_thm4_imperfect`, `nonvacuity_cor6`.

## Source correspondence & errata

Formalizes Example 3 in Section III-E and validates
joint satisfiability of Theorem 4 and Corollary 6. Source discrepancies: None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2405_11818

section Example3

/-- Bin midpoint $n / 256 + 1 / 512$ representing $\mathcal{X} = \hat{\mathcal{X}}$ for the
quantized Gaussian mixture model. -/
@[expose] def ex3BinMid (n : Fin 256) : ℝ := (n : ℝ) / 256 + 1 / 512

/-- Definitional unfolding of `ex3BinMid`. -/
lemma ex3BinMid_def (n : Fin 256) : ex3BinMid n = (n : ℝ) / 256 + 1 / 512 := rfl

private lemma ex3BinMid_sq_ge_of_ne {x xhat : Fin 256} (h : x ≠ xhat) :
    (1 / 256 : ℝ) ^ 2 ≤ (ex3BinMid x - ex3BinMid xhat) ^ 2 := by
  rw [ex3BinMid_def, ex3BinMid_def]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
  · have : (x.1 : ℝ) + 1 ≤ (xhat.1 : ℝ) := by exact_mod_cast hlt
    nlinarith
  · have : (xhat.1 : ℝ) + 1 ≤ (x.1 : ℝ) := by exact_mod_cast hgt
    nlinarith

/-- 8-bit uniform quantizer $Q : \mathbb{R} \to \mathrm{Fin}\,256$. -/
def ex3Quantizer (y : ℝ) : Fin 256 :=
  if y < 1 / 256 then 0
  else if h : y < 255 / 256 then
    ⟨Int.toNat ⌊256 * y⌋, by
      have h1 : (⌊256 * y⌋ : ℝ) < 255 := lt_of_le_of_lt (Int.floor_le _) (by linarith)
      have h2 : ⌊256 * y⌋ < 255 := by exact_mod_cast h1
      omega⟩
  else 255

/-- Agreement of `ex3BinMid (ex3Quantizer y)` with the piecewise uniform quantizer formula. -/
theorem ex3BinMid_ex3Quantizer (y : ℝ) :
    ex3BinMid (ex3Quantizer y) =
      if y < 1 / 256 then 1 / 512
      else if y < 255 / 256 then (⌊256 * y⌋ : ℝ) / 256 + 1 / 512
      else 511 / 512 := by
  dsimp only [ex3Quantizer, ex3BinMid]; split_ifs with h1 h2
  · norm_num
  · have hcast : ((Int.toNat ⌊256 * y⌋ : ℕ) : ℝ) = (⌊256 * y⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by linarith))
    simp [hcast]
  · norm_num

private lemma ex3Quantizer_preimage_zero : ex3Quantizer ⁻¹' {0} = Set.Iio (1 / 256) := by
  ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iio, ex3Quantizer]
  split_ifs with h1 h2
  · exact iff_of_true rfl h1
  · refine iff_of_false (fun h0 ↦ ?_) h1
    have : (1 : ℤ) ≤ ⌊256 * y⌋ := Int.le_floor.mpr (by push_cast; linarith)
    have := congrArg Fin.val h0; dsimp only [Fin.val_zero] at this; omega
  · exact iff_of_false (by decide) h1

private lemma ex3Quantizer_preimage_mid {k : Fin 256} (hk1 : 1 ≤ k.1) (hk2 : k.1 ≤ 254) :
    ex3Quantizer ⁻¹' {k} = Set.Ico ((k.1 : ℝ) / 256) (((k.1 : ℝ) + 1) / 256) := by
  ext y
  have hk1R : (1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast hk1
  have hk2R : (k.1 : ℝ) ≤ 254 := by exact_mod_cast hk2
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico, ex3Quantizer]
  split_ifs with h1 h2
  · exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
      fun ⟨hy1, _⟩ ↦ by linarith⟩
  · constructor
    · intro heq
      have hval : Int.toNat ⌊256 * y⌋ = k.1 := congrArg Fin.val heq
      have hnn : 0 ≤ ⌊256 * y⌋ := Int.floor_nonneg.mpr (by linarith)
      have hiff := Int.floor_eq_iff.mp (show ⌊256 * y⌋ = (k.1 : ℤ) by omega)
      constructor <;> (push_cast at hiff; linarith)
    · rintro ⟨hy1, hy2⟩; apply Fin.ext; dsimp only
      have : ⌊256 * y⌋ = (k.1 : ℤ) :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      omega
  · exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
      fun ⟨_, hy2⟩ ↦ by linarith⟩

private lemma ex3Quantizer_preimage_last : ex3Quantizer ⁻¹' {255} = Set.Ici (255 / 256) := by
  ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ici, ex3Quantizer]
  split_ifs with h1 h2
  · exact iff_of_false (by decide) (by linarith)
  · refine iff_of_false (fun h255 ↦ ?_) (by linarith)
    have : ⌊256 * y⌋ < 255 := by
      exact_mod_cast (lt_of_le_of_lt (Int.floor_le _) (by linarith) : (⌊256 * y⌋ : ℝ) < 255)
    have := congrArg Fin.val h255; dsimp at this; omega
  · exact iff_of_true rfl (by linarith)

private lemma ex3Quantizer_preimage_measurableSet (k : Fin 256) :
    MeasurableSet (ex3Quantizer ⁻¹' {k}) := by
  by_cases h0 : k.1 = 0
  · rw [show k = 0 from Fin.ext h0, ex3Quantizer_preimage_zero]; exact measurableSet_Iio
  · by_cases h255 : k.1 = 255
    · rw [show k = 255 from Fin.ext h255, ex3Quantizer_preimage_last]; exact measurableSet_Ici
    · rw [ex3Quantizer_preimage_mid (by omega) (by omega)]; exact measurableSet_Ico

/-- Conditional Gaussian distributions $Y \mid S = 0 \sim \mathcal{N}(0.3, 0.04)$ and
$Y \mid S = 1 \sim \mathcal{N}(0.7, 0.04)$. -/
def ex3CondMeasure (s : Fin 2) : Measure ℝ :=
  if s = 0 then gaussianReal (3 / 10) (1 / 25 : ℝ≥0) else gaussianReal (7 / 10) (1 / 25 : ℝ≥0)

private lemma ex3CondMeasure_sum_bins (s : Fin 2) :
    ∑ x : Fin 256, ex3CondMeasure s (ex3Quantizer ⁻¹' {x}) = 1 := by
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 256)) : Set (Fin 256))
      (fun x : Fin 256 ↦ ex3Quantizer ⁻¹' {x}) := fun i _ j _ hij ↦
    Set.disjoint_left.mpr fun y hy1 hy2 ↦
      hij ((Set.mem_singleton_iff.mp hy1).symm.trans (Set.mem_singleton_iff.mp hy2))
  rw [← measure_biUnion_finset hdisj (fun x _ ↦ ex3Quantizer_preimage_measurableSet x),
    show (⋃ x ∈ (Finset.univ : Finset (Fin 256)), ex3Quantizer ⁻¹' {x}) = Set.univ by ext y; simp]
  fin_cases s <;> dsimp [ex3CondMeasure] <;> exact measure_univ

/-- Joint PMF of $(S, X) = (S, Q(Y))$ for the quantized two-component Gaussian mixture model. -/
def ex3PMF : PMF (Fin 2 × Fin 256) :=
  PMF.ofFintype
    (fun p : Fin 2 × Fin 256 ↦ (2 : ℝ≥0∞)⁻¹ * ex3CondMeasure p.1 (ex3Quantizer ⁻¹' {p.2})) (by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ex3CondMeasure_sum_bins]
      rw [Fin.sum_univ_two, one_add_one_eq_two]
      exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num))

/-- Singleton subsource family $\mathcal{S}_0 = \{0\}$, $\mathcal{S}_1 = \{1\}$ for `ex3PMF`. -/
@[expose] def ex3Subsource : Fin 2 → Set (Fin 2) := fun l ↦ {l}

/-- Squared-error distortion $d_0(x, \hat{x}) = d_1(x, \hat{x}) = (x - \hat{x})^2$ on bin
midpoints for `ex3PMF`. -/
@[expose] def ex3Dist : Fin 2 → Fin 256 → Fin 256 → ℝ :=
  fun _ x xhat ↦ (ex3BinMid x - ex3BinMid xhat) ^ 2

/-- Threshold classifier $c(x) = \mathbf{1}_{x \ge 1/2}$ on `Fin 256`. -/
@[expose] def ex3Cls (x : Fin 256) : Fin 2 := if x.1 < 128 then 0 else 1

/-- Equivalence $c(x) = 0 \iff \mathrm{ex3BinMid}(x) < 1/2$. -/
theorem ex3Cls_eq_zero_iff (x : Fin 256) : ex3Cls x = 0 ↔ ex3BinMid x < 1 / 2 := by
  dsimp only [ex3Cls, ex3BinMid]; split_ifs with h
  · have : (x.1 : ℝ) ≤ 127 := by exact_mod_cast (show x.1 ≤ 127 by omega)
    simp; linarith
  · have : (128 : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast (show 128 ≤ x.1 by omega)
    simp; linarith

/-- Every bin $x \in \mathrm{Fin}\,256$ has strictly positive probability under both Gaussian
components of `ex3PMF`. -/
theorem ex3PMF_pos (s : Fin 2) (x : Fin 256) : 0 < ex3PMF (s, x) := by
  have hvol : 0 < volume (ex3Quantizer ⁻¹' {x}) := by
    by_cases h0 : x.1 = 0
    · rw [show x = 0 from Fin.ext h0, ex3Quantizer_preimage_zero]
      exact (by rw [Real.volume_Ioo]; simp :
        (0 : ℝ≥0∞) < volume (Set.Ioo (0 : ℝ) (1 / 256))).trans_le (measure_mono fun _ hy ↦ hy.2)
    · by_cases h255 : x.1 = 255
      · rw [show x = 255 from Fin.ext h255, ex3Quantizer_preimage_last]
        exact (by rw [Real.volume_Ioo]; norm_num :
          (0 : ℝ≥0∞) < volume (Set.Ioo (255 / 256 : ℝ) 1)).trans_le
          (measure_mono fun _ hy ↦ hy.1.le)
      · rw [ex3Quantizer_preimage_mid (by omega) (by omega)]
        refine lt_of_lt_of_le ?_ (measure_mono Set.Ioo_subset_Ico_self)
        rw [Real.volume_Ioo, show ((x.1 : ℝ) + 1) / 256 - (x.1 : ℝ) / 256 = 1 / 256 by ring]
        norm_num
  have hac : volume ≪ ex3CondMeasure s := by
    fin_cases s <;> dsimp [ex3CondMeasure] <;>
      exact gaussianReal_absolutelyContinuous' _ (by norm_num)
  dsimp only [ex3PMF]; rw [PMF.ofFintype_apply]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (by norm_num))
    (pos_iff_ne_zero.mpr fun h0 ↦ hvol.ne' (hac h0)).ne'

/-- Subsource probabilities for `ex3PMF`: $\Pr[S = 0] = \Pr[S = 1] = 1/2$. -/
theorem ex3_subsourceProb (l : Fin 2) :
    subsourceProb ex3PMF.toMeasure (ex3Subsource l) = 1 / 2 := by
  have hrow : ∀ s : Fin 2, (∑ x : Fin 256, ex3PMF (s, x)) = (2 : ℝ≥0∞)⁻¹ := fun s ↦ by
    dsimp only [ex3PMF]; simp_rw [PMF.ofFintype_apply]
    rw [← Finset.mul_sum, ex3CondMeasure_sum_bins, mul_one]
  rw [subsourceProb_toMeasure, Fintype.sum_prod_type, Finset.sum_eq_single l (fun _ _ hs ↦
      Finset.sum_eq_zero fun _ _ ↦ Set.indicator_of_notMem (by simp [ex3Subsource, hs]) _)
    (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
  simp only [ex3Subsource, Set.mem_singleton_iff, Set.indicator_of_mem]
  rw [← ENNReal.toReal_sum (fun x _ ↦ ex3PMF.apply_ne_top _), hrow l]; norm_num

/-- Both criteria are active for `ex3PMF`: $\bar{\Lambda} = \{0, 1\}$. -/
theorem ex3_activeCriteria : activeCriteria ex3PMF.toMeasure ex3Subsource = Finset.univ := by
  ext l; simp [mem_activeCriteria_iff, ex3_subsourceProb]

/-- Reflection symmetry of `ex3PMF`: $P(S = 1, X = 255 - k) = P(S = 0, X = k)$. -/
theorem ex3_reflect_symm (x : Fin 256) :
    ex3PMF (1, ⟨255 - x.1, by omega⟩) = ex3PMF (0, x) := by
  have hmap : ex3CondMeasure 1 = (ex3CondMeasure 0).map (fun y : ℝ ↦ 1 - y) := by
    dsimp only [ex3CondMeasure]; simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
    rw [gaussianReal_map_const_sub 1]; norm_num
  have : NullSingletonClass (ex3CondMeasure 0) := by
    dsimp only [ex3CondMeasure]; simp only [↓reduceIte]
    exact nullSingletonClass_gaussianReal (by norm_num)
  dsimp only [ex3PMF]; rw [PMF.ofFintype_apply, PMF.ofFintype_apply]; congr 1
  rw [hmap, Measure.map_apply (f := fun y : ℝ ↦ 1 - y) (by fun_prop)
    (ex3Quantizer_preimage_measurableSet _)]
  by_cases h0 : x.1 = 0
  · rw [show (⟨255 - x.1, by omega⟩ : Fin 256) = 255 from Fin.ext (by simp [h0]),
      show x = 0 from Fin.ext h0, ex3Quantizer_preimage_last, ex3Quantizer_preimage_zero]
    refine measure_eq_of_diff_subset_singleton (a := 1 / 256) (b := 1 / 256) ?_ ?_ <;>
    · intro y ⟨h1, h2⟩; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iio] at h1 h2
      exact Set.mem_singleton_iff.mpr (by linarith)
  · by_cases h255 : x.1 = 255
    · rw [show (⟨255 - x.1, by omega⟩ : Fin 256) = 0 from Fin.ext (by simp [h255]),
        show x = 255 from Fin.ext h255, ex3Quantizer_preimage_zero, ex3Quantizer_preimage_last]
      refine measure_eq_of_diff_subset_singleton (a := 255 / 256) (b := 255 / 256) ?_ ?_ <;>
      · intro y ⟨h1, h2⟩; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ici] at h1 h2
        exact Set.mem_singleton_iff.mpr (by linarith)
    · have hk' := ex3Quantizer_preimage_mid (k := ⟨255 - x.1, by omega⟩)
        (by dsimp; omega) (by dsimp; omega)
      rw [hk', ex3Quantizer_preimage_mid (k := x) (by omega) (by omega)]
      have hcast : ((255 - x.1 : ℕ) : ℝ) = 255 - (x.1 : ℝ) := Nat.cast_sub (by omega)
      refine measure_eq_of_diff_subset_singleton (a := ((x.1 : ℝ) + 1) / 256)
        (b := (x.1 : ℝ) / 256) ?_ ?_ <;>
      · intro y ⟨hy1, hy2⟩; simp only [Set.mem_preimage, Set.mem_Ico, hcast] at hy1 hy2
        exact Set.mem_singleton_iff.mpr (by by_contra hne; exact hy2 ⟨by linarith, by
          rcases lt_or_gt_of_ne hne with h | h <;> linarith⟩)

/-- Label probabilities for `ex3PMF`: $\Pr[c(X) = 0] = \Pr[c(X) = 1] = 1/2$. -/
theorem ex3_labelProb (u : Fin 2) : labelProb ex3PMF.toMeasure ex3Cls u = 1 / 2 := by
  classical
  let rev : Fin 256 ≃ Fin 256 :=
    { toFun := fun x ↦ ⟨255 - x.1, by omega⟩, invFun := fun x ↦ ⟨255 - x.1, by omega⟩,
      left_inv := fun x ↦ Fin.ext (by dsimp; omega),
      right_inv := fun x ↦ Fin.ext (by dsimp; omega) }
  have hrev_cls : ∀ x : Fin 256, ex3Cls (rev x) = 1 ↔ ex3Cls x = 0 := fun x ↦ by
    change ex3Cls ⟨255 - x.1, by omega⟩ = 1 ↔ ex3Cls x = 0
    dsimp only [ex3Cls]; split_ifs <;> simp <;> omega
  have heq : labelProb ex3PMF.toMeasure ex3Cls 0 = labelProb ex3PMF.toMeasure ex3Cls 1 := by
    rw [labelProb_toMeasure, labelProb_toMeasure, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_two]
    have hpair : ∀ s : Fin 2,
        (∑ x : Fin 256, if ex3Cls x = 0 then (ex3PMF (s, x)).toReal else 0) =
          ∑ x : Fin 256, if ex3Cls x = 1 then (ex3PMF (1 - s, x)).toReal else 0 := fun s ↦
      Fintype.sum_equiv rev _ _ fun x ↦ by
        have hsym : ex3PMF (1 - s, rev x) = ex3PMF (s, x) := by
          fin_cases s
          · exact ex3_reflect_symm x
          · have h1 := (ex3_reflect_symm (rev x)).symm
            rwa [show (⟨255 - (rev x).1, by omega⟩ : Fin 256) = x from Fin.ext (by
              change 255 - (255 - x.1) = x.1; omega)] at h1
        by_cases hx : ex3Cls x = 0 <;> simp [hx, hsym, (hrev_cls x).mpr, mt (hrev_cls x).mp]
    have h0 := hpair 0; have h1 := hpair 1
    rw [show (1 : Fin 2) - 0 = 1 by decide] at h0; rw [show (1 : Fin 2) - 1 = 0 by decide] at h1
    have hEq : (∑ x : Fin 256, if ex3Cls x = 0 then (ex3PMF (0, x)).toReal else 0) +
        (∑ x : Fin 256, if ex3Cls x = 0 then (ex3PMF (1, x)).toReal else 0) =
        (∑ x : Fin 256, if ex3Cls x = 1 then (ex3PMF (0, x)).toReal else 0) +
        (∑ x : Fin 256, if ex3Cls x = 1 then (ex3PMF (1, x)).toReal else 0) := by linarith
    convert hEq using 2 <;> refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> rfl
  have hsum : labelProb ex3PMF.toMeasure ex3Cls 0 + labelProb ex3PMF.toMeasure ex3Cls 1 = 1 := by
    rw [labelProb_toMeasure, labelProb_toMeasure, ← Finset.sum_add_distrib,
      ← pmf_sum_toReal_eq_one ex3PMF]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; generalize ex3Cls p.2 = c; fin_cases c <;> simp
  fin_cases u <;> dsimp <;> linarith

/-- Label entropy for `ex3PMF`: $H(c(X)) = 1$ bit. -/
theorem ex3_labelEntropy : bitEntropyRV (ex3Cls ∘ Prod.snd) ex3PMF.toMeasure = 1 := by
  have hprob : ∀ u : Fin 2,
      ex3PMF.toMeasure.real ((ex3Cls ∘ Prod.snd) ⁻¹' {u}) = 1 / 2 := fun u ↦ by
    rw [pmf_toMeasure_real_set, ← ex3_labelProb u, labelProb_toMeasure]
    exact Finset.sum_congr rfl fun p _ ↦ by by_cases hp : ex3Cls p.2 = u <;> simp [hp]
  exact bitEntropyRV_fin2_uniform (measurable_of_finite_domain _) (hprob 0) (hprob 1)

/-- Imperfect classification for `ex3PMF`: subsource $S = 0$ puts strictly positive mass on
symbols classified as label $1$. -/
theorem ex3_imperfect_classification :
    ∃ s x, ex3PMF (s, x) ≠ 0 ∧ s ∈ ex3Subsource 0 ∧ ex3Cls x ≠ 0 :=
  ⟨0, 128, (ex3PMF_pos 0 128).ne', rfl, by decide⟩

/-- Large-distortion limit for `ex3PMF`: whenever $D(0), D(1) \ge 1/4$,
$R^*(D) = R^{\mathrm{G}}(D) = 0$ and $R^{\mathrm{C}}(D) - R^*(D) = 1 = H(c(X))$. -/
theorem ex3_large_distortion {D : Fin 2 → ℝ} (h0 : 1 / 4 ≤ D 0) (h1 : 1 / 4 ≤ D 1) :
    optRD ex3PMF.toMeasure ex3Dist ex3Subsource D = 0 ∧
    labelRD ex3PMF.toMeasure ex3Dist ex3Subsource ex3Cls D = 0 ∧
    ctcRD ex3PMF.toMeasure ex3Dist ex3Subsource ex3Cls D = 1 ∧
    ctcRD ex3PMF.toMeasure ex3Dist ex3Subsource ex3Cls D -
        optRD ex3PMF.toMeasure ex3Dist ex3Subsource D =
      bitEntropyRV (ex3Cls ∘ Prod.snd) ex3PMF.toMeasure := by
  have hfeas : IsFeasibleChannel ex3PMF ex3Dist ex3Subsource D (fun _ ↦ PMF.pure 128) := by
    rw [isFeasibleChannel_iff_active]; intro l _
    have hsum : (∑ s : Fin 2, ∑ x : Fin 256, ∑ xhat : Fin 256, (ex3Subsource l).indicator
        (fun _ ↦ (ex3PMF (s, x)).toReal * (PMF.pure 128 xhat).toReal * ex3Dist l x xhat) s) ≤
        subsourceProb ex3PMF.toMeasure (ex3Subsource l) * (1 / 4) := by
      rw [subsourceProb_toMeasure, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_le_sum fun s _ ↦ ?_; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [Finset.sum_eq_single 128 (fun _ _ h ↦ by simp [h])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      by_cases hs : s ∈ ex3Subsource l
      · simp only [Set.indicator_of_mem hs, PMF.pure_apply_self, ENNReal.toReal_one, mul_one]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        dsimp only [ex3Dist, ex3BinMid]
        have : (0 : ℝ) ≤ (x.1 : ℝ) := Nat.cast_nonneg _
        have : (x.1 : ℝ) ≤ 255 := by exact_mod_cast Nat.le_pred_of_lt x.2
        rw [show ((128 : Fin 256).1 : ℝ) = 128 by norm_num]; nlinarith
      · simp [hs]
    refine hsum.trans (mul_le_mul_of_nonneg_left ?_ (subsourceProb_nonneg _ _))
    fin_cases l <;> assumption
  have hopt0 : optRD ex3PMF.toMeasure ex3Dist ex3Subsource D = 0 :=
    le_antisymm ((optRD_le_of_channel hfeas).trans_eq
      (by rw [channelMutualInfo_const, ENNReal.ofReal_zero])) bot_le
  have hlab0 : labelRD ex3PMF.toMeasure ex3Dist ex3Subsource ex3Cls D = 0 :=
    le_antisymm ((labelRD_le_optRD ex3PMF.toMeasure ex3Dist ex3Subsource
      (measurable_of_finite_domain ex3Cls) D).trans_eq hopt0) bot_le
  have hctc1 : ctcRD ex3PMF.toMeasure ex3Dist ex3Subsource ex3Cls D = 1 := by
    rw [ctcRD_eq_labelRD_add_entropy _ _ _ (measurable_of_finite_domain ex3Cls),
      hlab0, ex3_labelEntropy, zero_add]
  exact ⟨hopt0, hlab0, hctc1, by rw [hctc1, hopt0, ex3_labelEntropy, tsub_zero]⟩

/-- Vanishing CTC gap for `ex3PMF`: for any $D(0), D(1) > 0$ and $\mu \in \{0, 1\}$, letting
$D(\mu) = \delta \to 0^+$ drives $R^{\mathrm{C}}(D_\delta) - R^*(D_\delta) \to 0$. -/
theorem ex3_tendsto_ctcRD_sub_optRD_zero {D : Fin 2 → ℝ} (hD : ∀ l : Fin 2, 0 < D l)
    (μ : Fin 2) :
    Tendsto (fun δ ↦
      ctcRD ex3PMF.toMeasure ex3Dist ex3Subsource ex3Cls (updateLevel D μ δ) -
        optRD ex3PMF.toMeasure ex3Dist ex3Subsource (updateLevel D μ δ))
      (𝓝[Set.Ioo 0 (D μ)] 0) (𝓝 0) := by
  classical
  have hex_opt : ∀ δ ∈ Set.Ioo 0 (D μ),
      ∃ W : DiscreteChannel (Fin 256) (Fin 256),
        IsFeasibleChannel ex3PMF ex3Dist ex3Subsource (updateLevel D μ δ) W ∧
        optRD ex3PMF.toMeasure ex3Dist ex3Subsource (updateLevel D μ δ) =
          ENNReal.ofReal (channelMutualInfo (ex3PMF.map Prod.snd) W) := fun δ hδ ↦ by
    have hfeas_id : IsFeasibleChannel ex3PMF ex3Dist ex3Subsource (updateLevel D μ δ)
        (fun x ↦ PMF.pure x) := by
      rw [isFeasibleChannel_iff_active]; intro l _
      rw [Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun x _ ↦
        Finset.sum_eq_zero fun xhat _ ↦ by
          by_cases hs : s ∈ ex3Subsource l
          · by_cases hx : xhat = x <;> simp [hs, hx, ex3Dist]
          · simp [hs]]
      refine mul_nonneg (subsourceProb_nonneg _ _) ?_
      by_cases hl : l = μ
      · subst hl; rw [updateLevel_self]; exact hδ.1.le
      · rw [updateLevel_of_ne _ _ _ hl]; exact (hD l).le
    exact exists_channel_of_optRD_lt_top ex3PMF ex3Dist ex3Subsource (updateLevel D μ δ)
      ((optRD_le_of_channel hfeas_id).trans_lt ENNReal.ofReal_lt_top)
  let W_opt : ℝ → DiscreteChannel (Fin 256) (Fin 256) := fun δ ↦
    if hδ : δ ∈ Set.Ioo 0 (D μ) then (hex_opt δ hδ).choose else fun x ↦ PMF.pure x
  let P_fam : ℝ → Measure (Fin 2 × Fin 256 × Fin 256) := fun δ ↦
    (sideInfoJointPMF ex3PMF (W_opt δ)).toMeasure
  have hadm : ∀ δ ∈ Set.Ioo 0 (D μ), IsAdmissibleRV ex3PMF.toMeasure ex3Dist ex3Subsource
      (updateLevel D μ δ) (fun t : Fin 2 × Fin 256 × Fin 256 ↦ t.1) (fun t ↦ t.2.1)
      (fun t ↦ t.2.2) (P_fam δ) := fun δ hδ ↦ by
    rw [← isFeasibleChannel_iff_isAdmissibleRV_canonical]
    dsimp only [W_opt]; rw [dite_eq_left hδ]; exact (hex_opt δ hδ).choose_spec.1
  have htend_mi : Tendsto (fun δ ↦
      bitMutualInfoRV (fun t : Fin 2 × Fin 256 × Fin 256 ↦ t.2.1) (fun t ↦ t.2.2) (P_fam δ) -
        optRD ex3PMF.toMeasure ex3Dist ex3Subsource (updateLevel D μ δ))
      (𝓝[Set.Ioo 0 (D μ)] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [show bitMutualInfoRV (fun t : Fin 2 × Fin 256 × Fin 256 ↦ t.2.1) (fun t ↦ t.2.2)
          (P_fam δ) = ENNReal.ofReal (channelMutualInfo (ex3PMF.map Prod.snd) (W_opt δ)) by
        rw [← bitMutualInfo_channelJointPMF, ← map_snd_sideInfoJointPMF ex3PMF (W_opt δ),
          ← PMF.toMeasure_map _ _ measurable_snd, bitMutualInfoRV_def],
      show optRD ex3PMF.toMeasure ex3Dist ex3Subsource (updateLevel D μ δ) =
        ENNReal.ofReal (channelMutualInfo (ex3PMF.map Prod.snd) (W_opt δ)) by
        dsimp only [W_opt]; rw [dite_eq_left hδ]; exact (hex_opt δ hδ).choose_spec.2, tsub_self]
  set pmin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun x : Fin 256 ↦ (ex3PMF (μ, x)).toReal)
  have hpmin_pos : 0 < pmin := by
    rw [Finset.lt_inf'_iff]; intro x _
    exact ENNReal.toReal_pos (ex3PMF_pos μ x).ne' (ex3PMF.apply_ne_top _)
  set C : ℝ := (256 : ℝ) ^ 2 / (2 * pmin)
  have herr_le : ∀ δ ∈ Set.Ioo 0 (D μ),
      (P_fam δ).real {t : Fin 2 × Fin 256 × Fin 256 | ex3Cls t.2.2 ≠ ex3Cls t.2.1} ≤ C * δ := by
    intro δ hδ
    have hμ_feas := (isFeasibleChannel_iff_active ex3PMF ex3Dist ex3Subsource (updateLevel D μ δ)
      (W_opt δ)).mp
      (by dsimp only [W_opt]; rw [dite_eq_left hδ]; exact (hex_opt δ hδ).choose_spec.1)
      μ (by simp [ex3_activeCriteria])
    rw [ex3_subsourceProb, updateLevel_self] at hμ_feas
    have hdist_μ : (∑ x : Fin 256, ∑ xhat : Fin 256,
        (ex3PMF (μ, x)).toReal * (W_opt δ x xhat).toReal * ex3Dist μ x xhat) ≤ (1 / 2) * δ := by
      refine (le_of_eq ?_).trans hμ_feas
      rw [Finset.sum_eq_single μ
        (fun _ _ hs ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          Set.indicator_of_notMem (by simp [ex3Subsource, hs]) _)
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [ex3Subsource]
    let Q : Measure (Fin 256 × Fin 256) :=
      (channelJointPMF (ex3PMF.map Prod.snd) (W_opt δ)).toMeasure
    have hsub : (P_fam δ).real {t : Fin 2 × Fin 256 × Fin 256 | ex3Cls t.2.2 ≠ ex3Cls t.2.1} ≤
        Q.real {p : Fin 256 × Fin 256 | p.2 ≠ p.1} := by
      rw [Measure.real, Measure.real, show Q = (P_fam δ).map Prod.snd by
        rw [PMF.toMeasure_map _ _ measurable_snd, map_snd_sideInfoJointPMF],
        Measure.map_apply measurable_snd (Set.toFinite _).measurableSet]
      exact ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono fun t ht hEq ↦ ht (congrArg ex3Cls hEq))
    have hne_sum : Q.real {p : Fin 256 × Fin 256 | p.2 ≠ p.1} ≤
        C * (2 * ∑ x : Fin 256, ∑ xhat : Fin 256,
          (ex3PMF (μ, x)).toReal * (W_opt δ x xhat).toReal * ex3Dist μ x xhat) := by
      rw [pmf_toMeasure_real_set, Fintype.sum_prod_type, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun xhat _ ↦ ?_
      by_cases hne : xhat ≠ x
      · rw [Set.indicator_of_mem hne, channelJointPMF_apply, ENNReal.toReal_mul,
          show C * 2 = (256 : ℝ) ^ 2 / pmin by dsimp only [C]; field_simp [hpmin_pos.ne']]
        have hpX_le1 : (ex3PMF.map Prod.snd x).toReal ≤ 1 := by
          linarith [pmf_sum_toReal_eq_one (ex3PMF.map Prod.snd),
            Finset.single_le_sum (f := fun y : Fin 256 ↦ (ex3PMF.map Prod.snd y).toReal)
              (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x)]
        have hpmin_x : pmin ≤ (ex3PMF (μ, x)).toReal :=
          Finset.inf'_le (fun y : Fin 256 ↦ (ex3PMF (μ, y)).toReal) (Finset.mem_univ x)
        have hd_bound : (1 / 256 : ℝ) ^ 2 ≤ ex3Dist μ x xhat :=
          ex3BinMid_sq_ge_of_ne hne.symm
        have hw_nn : 0 ≤ (W_opt δ x xhat).toReal := ENNReal.toReal_nonneg
        have hp_nn : 0 ≤ (ex3PMF (μ, x)).toReal := ENNReal.toReal_nonneg
        calc (ex3PMF.map Prod.snd x).toReal * (W_opt δ x xhat).toReal
            ≤ ((ex3PMF (μ, x)).toReal / pmin) * (W_opt δ x xhat).toReal :=
              mul_le_mul_of_nonneg_right (hpX_le1.trans ((one_le_div hpmin_pos).mpr hpmin_x)) hw_nn
          _ ≤ ((ex3PMF (μ, x)).toReal / pmin) * (W_opt δ x xhat).toReal *
                ((256 : ℝ) ^ 2 * ex3Dist μ x xhat) :=
              le_mul_of_one_le_right (by positivity) (by nlinarith)
          _ = (256 : ℝ) ^ 2 / pmin * ((ex3PMF (μ, x)).toReal * (W_opt δ x xhat).toReal *
                ex3Dist μ x xhat) := by ring
      · rw [Set.indicator_of_notMem hne]
        exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
          ENNReal.toReal_nonneg) (sq_nonneg _))
    have hC_nn : 0 ≤ C := by positivity
    exact (hsub.trans hne_sum).trans (by nlinarith)
  have hpe_tendsto : Tendsto
      (fun δ ↦ (P_fam δ).real {t : Fin 2 × Fin 256 × Fin 256 | ex3Cls t.2.2 ≠ ex3Cls t.2.1})
      (𝓝[Set.Ioo 0 (D μ)] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by have hid : Tendsto (fun δ : ℝ ↦ δ) (𝓝[Set.Ioo 0 (D μ)] 0) (𝓝 (0 : ℝ)) :=
            tendsto_id.mono_left nhdsWithin_le_nhds
          simpa [mul_zero] using (tendsto_const_nhds (x := C)).mul hid)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (eventually_nhdsWithin_of_forall herr_le)
  have htend_ent : Tendsto (fun δ ↦
      bitCondEntropyRV (ex3Cls ∘ fun t : Fin 2 × Fin 256 × Fin 256 ↦ t.2.1) (fun t ↦ t.2.2)
        (P_fam δ)) (𝓝[Set.Ioo 0 (D μ)] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ ↦ Real.binEntropy
        ((P_fam δ).real {t : Fin 2 × Fin 256 × Fin 256 | ex3Cls t.2.2 ≠ ex3Cls t.2.1}) /
        Real.log 2) (𝓝[Set.Ioo 0 (D μ)] 0) (𝓝 0) := by
      have hb := (Real.binEntropy_continuous.tendsto 0).comp hpe_tendsto
      rw [Real.binEntropy_zero] at hb; simpa using hb.div_const (Real.log 2)
    have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1; rw [ENNReal.ofReal_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun δ ↦ ?_)
    rw [bitCondEntropyRV_eq_ofReal_condEntropyRVReal
      ((measurable_of_finite_domain ex3Cls).comp measurable_snd.fst) measurable_snd.snd]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (condEntropyRVReal_le_binEntropy_of_card_two (X := Fin 2) (Fintype.card_fin 2)
        ((measurable_of_finite_domain ex3Cls).comp measurable_snd.fst).aemeasurable
        measurable_snd.snd.aemeasurable (measurable_of_finite_domain ex3Cls)) log_two_pos.le)
  exact tendsto_ctcRD_sub_optRD_zero ex3PMF.toMeasure ex3Dist ex3Subsource
    (measurable_of_finite_domain ex3Cls) D μ
    P_fam (fun _ t ↦ t.1) (fun _ t ↦ t.2.1) (fun _ t ↦ t.2.2) hadm htend_mi htend_ent

end Example3

section NonvacuityGMM

/-- Joint non-vacuity witness for the distortion-allocation representation of $R^{\mathrm{G}}(D)$
on the imperfect-classification quantized Gaussian mixture model `ex3PMF`. -/
theorem nonvacuity_thm4_imperfect (D : Fin 2 → ℝ) :
    (∀ l u : Fin 2,
      0 < jointSubsourceLabelProb ex3PMF.toMeasure ex3Subsource ex3Cls l u) ∧
    labelRD ex3PMF.toMeasure ex3Dist ex3Subsource ex3Cls D =
      sInf {r : ℝ≥0∞ | ∃ δ : Fin 2 → Fin 2 → ℝ,
        IsDistortionAllocation ex3PMF.toMeasure ex3Subsource ex3Cls D δ ∧
        r = ∑ u ∈ activeLabels ex3PMF.toMeasure ex3Cls,
          ENNReal.ofReal (labelProb ex3PMF.toMeasure ex3Cls u) *
            optRD (condLabelPMF ex3PMF ex3Cls u).toMeasure ex3Dist ex3Subsource
              (fun l ↦ δ l u)} := by
  refine ⟨fun l u ↦ ?_, ?_⟩
  · classical
    rw [jointSubsourceLabelProb_toMeasure]
    let x₀ : Fin 256 := if u = 0 then 0 else 128
    have hx₀ : ex3Cls x₀ = u := by fin_cases u <;> decide
    have hle := Finset.single_le_sum
      (f := fun p : Fin 2 × Fin 256 ↦
        if ex3Cls p.2 = u then
          (ex3Subsource l).indicator (fun _ ↦ (ex3PMF p).toReal) p.1
        else 0)
      (fun p _ ↦ by
        by_cases h : ex3Cls p.2 = u <;>
          simp [h, Set.indicator_nonneg fun _ _ ↦ ENNReal.toReal_nonneg])
      (Finset.mem_univ (l, x₀))
    simp only [hx₀, ↓reduceIte, ex3Subsource, Set.indicator_of_mem (Set.mem_singleton l)] at hle
    exact (ENNReal.toReal_pos (ex3PMF_pos l x₀).ne' (ex3PMF.apply_ne_top _)).trans_le
      (hle.trans_eq (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl))
  · have halloc := labelRD_eq_sInf_allocation ex3PMF.toMeasure ex3Dist ex3Subsource
      (measurable_of_finite_domain ex3Cls) D (fun _ _ _ ↦ sq_nonneg _)
    have hsum_eq : ∀ δ : Fin 2 → Fin 2 → ℝ,
        (∑ u ∈ activeLabels ex3PMF.toMeasure ex3Cls,
          ENNReal.ofReal (labelProb ex3PMF.toMeasure ex3Cls u) *
            optRD (condLabelMeasure ex3PMF.toMeasure ex3Cls u) ex3Dist ex3Subsource
              (fun l ↦ δ l u)) =
        ∑ u ∈ activeLabels ex3PMF.toMeasure ex3Cls,
          ENNReal.ofReal (labelProb ex3PMF.toMeasure ex3Cls u) *
            optRD (condLabelPMF ex3PMF ex3Cls u).toMeasure ex3Dist ex3Subsource
              (fun l ↦ δ l u) := fun δ ↦
      Finset.sum_congr rfl fun u hu ↦ by
        rw [condLabelPMF_toMeasure_eq_condLabelMeasure ex3PMF ex3Cls
          ((mem_activeLabels_iff _ _ _).mp hu)]
    simpa only [hsum_eq] using halloc

/-- Joint non-vacuity witness for the vanishing CTC-gap limit on `ex3PMF` at
$D = (1/20, 1/20)$. -/
theorem nonvacuity_cor6 :
    let D : Fin 2 → ℝ := fun _ ↦ 1 / 20
    (∀ μ : Fin 2, (Set.Ioo 0 (D μ)).Nonempty) ∧
    (∀ μ : Fin 2, Tendsto (fun δ ↦
      ctcRD ex3PMF.toMeasure ex3Dist ex3Subsource ex3Cls (updateLevel D μ δ) -
        optRD ex3PMF.toMeasure ex3Dist ex3Subsource (updateLevel D μ δ))
      (𝓝[Set.Ioo 0 (D μ)] 0) (𝓝 0)) :=
  ⟨fun _ ↦ ⟨1 / 40, by norm_num, by norm_num⟩,
    fun μ ↦ ex3_tendsto_ctcRD_sub_optRD_zero (D := fun _ ↦ 1 / 20) (fun _ ↦ by norm_num) μ⟩

end NonvacuityGMM

end Papers.arxiv_2405_11818

end
