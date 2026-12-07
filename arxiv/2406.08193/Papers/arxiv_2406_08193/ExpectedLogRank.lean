module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Minimal Communication-Cost Statistical Learning", arXiv:2406.08193 (v1),
   https://arxiv.org/abs/2406.08193v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08193.ORCBridge

import Mathlib.MeasureTheory.Group.LIntegral
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Rényi Representation and Codebook-Size Monotonicity for Expected ORC Log-Rank

This module formalizes Rényi's representation of exponential order statistics and monotonicity of
the expected ORC log-rank $\mathbb{E}[\log(K + 1)]$ in the codebook size $N$ (`Theis & Yosri 2022`,
Theorem 3.2; `main.tex`, Section V Part iii, line 328):

* **Rényi representation**: `renyiOrder`, `map_renyiOrder_eq_map_sort`, and
  `map_orderedGumbel_orcGumbelTupleLaw`.
* **Codebook-size monotonicity**: `orcIndexLaw_eq_map_renyi` and `expectedLogRank_orcIndexLaw_mono`.

## Main declarations

* `Papers.arxiv_2406_08193.renyiOrder`
* `Papers.arxiv_2406_08193.map_renyiOrder_eq_map_sort`
* `Papers.arxiv_2406_08193.map_orderedGumbel_orcGumbelTupleLaw`
* `Papers.arxiv_2406_08193.expectedLogRank_orcIndexLaw_mono`

## Source correspondence

* `main.tex`, Section V Part iii (line 328).
-/

public section

noncomputable section

namespace Papers.arxiv_2406_08193

open MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Papers.arxiv_2406_08193

/-! ### 3. Rényi's Representation, Monotonicity, and Expected Log-Rank Bound -/

section ExpectedLogRank

variable {W : Type*} [MeasurableSpace W]

/-- Rényi's representation of the order statistics of $M$ i.i.d. standard exponential variables
from independent $\mathrm{Exp}(1)$ increments $z_0, \dots, z_{M-1}$:
$E_{(k)} = \sum_{j \le k} z_j / (M - j)$. -/
def renyiOrder (M : ℕ) (z : Fin M → ℝ) (k : Fin M) : ℝ :=
  ∑ j : Fin M, if j ≤ k then z j / ((M : ℝ) - (j : ℝ)) else 0

/-- Definitional unfolding of `renyiOrder`. -/
theorem renyiOrder_def (M : ℕ) (z : Fin M → ℝ) (k : Fin M) :
    renyiOrder M z k = ∑ j : Fin M, if j ≤ k then z j / ((M : ℝ) - (j : ℝ)) else 0 := by rfl

theorem measurable_renyiOrder (M : ℕ) : Measurable (renyiOrder M) := by
  refine measurable_pi_iff.mpr fun k ↦ Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  by_cases hjk : j ≤ k
  · simp only [hjk, ↓reduceIte]; exact (measurable_pi_apply j).div_const _
  · simp only [hjk, ↓reduceIte]; exact measurable_const

private lemma renyiOrder_pos {M : ℕ} {z : Fin M → ℝ} (hz : ∀ i, 0 < z i) (k : Fin M) :
    0 < renyiOrder M z k := by
  have hle := Finset.single_le_sum (f := fun j : Fin M ↦
    if j ≤ k then z j / ((M : ℝ) - (j : ℝ)) else 0) (fun j _ ↦ by
      split_ifs
      · exact div_nonneg (hz j).le (sub_nonneg.mpr (Nat.cast_le.mpr j.isLt.le))
      · exact le_rfl) (Finset.mem_univ k)
  simp only [le_refl, ↓reduceIte] at hle
  exact lt_of_lt_of_le (div_pos (hz k) (sub_pos.mpr (Nat.cast_lt.mpr k.isLt))) hle

private lemma strictMono_renyiOrder {M : ℕ} {z : Fin M → ℝ} (hz : ∀ i, 0 < z i) :
    StrictMono (renyiOrder M z) := fun a b hab ↦ by
  have hsub : renyiOrder M z b - renyiOrder M z a =
      ∑ j : Fin M, if a < j ∧ j ≤ b then z j / ((M : ℝ) - (j : ℝ)) else 0 := by
    rw [renyiOrder, renyiOrder, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hja : j ≤ a <;> by_cases hjb : j ≤ b
    · simp [hja, hjb]
    · exact absurd (hja.trans hab.le) hjb
    · have haj : a < j := lt_of_not_ge hja
      simp [hja, hjb, haj]
    · have haj : a < j := lt_of_not_ge hja
      simp [hja, hjb]
  have hterm : 0 < ∑ j : Fin M, if a < j ∧ j ≤ b then z j / ((M : ℝ) - (j : ℝ)) else 0 := by
    have hle := Finset.single_le_sum (f := fun j : Fin M ↦
      if a < j ∧ j ≤ b then z j / ((M : ℝ) - (j : ℝ)) else 0) (fun j _ ↦ by
        split_ifs
        · exact div_nonneg (hz j).le (sub_nonneg.mpr (Nat.cast_le.mpr j.isLt.le))
        · exact le_rfl) (Finset.mem_univ b)
    simp only [hab, le_refl, and_self, ↓reduceIte] at hle
    exact lt_of_lt_of_le (div_pos (hz b) (sub_pos.mpr (Nat.cast_lt.mpr b.isLt))) hle
  linarith

private lemma renyiOrder_succ {m : ℕ} (z₀ : ℝ) (z' : Fin m → ℝ) :
    renyiOrder (m + 1) (Fin.insertNth 0 z₀ z') =
      Fin.insertNth 0 (z₀ / ((m : ℝ) + 1)) (fun i ↦ z₀ / ((m : ℝ) + 1) + renyiOrder m z' i) := by
  ext k
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
  · rw [Fin.insertNth_apply_same, renyiOrder, Fin.sum_univ_succ]
    simp only [Nat.cast_add, Nat.cast_one, Fin.val_zero, CharP.cast_eq_zero, sub_zero, le_refl,
      ↓reduceIte, Fin.insertNth_apply_same, Fin.le_zero_iff, Fin.succ_ne_zero, add_eq_left]
    exact Finset.sum_eq_zero fun _ _ ↦ rfl
  · rw [show i.succ = (0 : Fin (m + 1)).succAbove i from rfl,
      Fin.insertNth_apply_succAbove, show (0 : Fin (m + 1)).succAbove i = i.succ from rfl,
      renyiOrder, Fin.sum_univ_succ, renyiOrder]
    simp only [Fin.zero_le, ↓reduceIte, Fin.insertNth_apply_same, Fin.val_zero,
      CharP.cast_eq_zero, Nat.cast_add, Nat.cast_one, sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hins : Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ) 0 z₀ z' j.succ = z' j := by
      rw [← Fin.succAbove_zero, Fin.insertNth_apply_succAbove]
    rw [hins]
    simp only [Fin.succ_le_succ_iff]
    split_ifs with hj
    · congr 1; simp only [Nat.cast_add, Nat.cast_one, Fin.val_succ]; ring
    · rfl

private def simplex (M : ℕ) : Set (Fin M → ℝ) :=
  {t | (∀ i, 0 < t i) ∧ StrictMono t}

private lemma measurableSet_simplex (M : ℕ) : MeasurableSet (simplex M) := by
  have heq : simplex M = (⋂ i : Fin M, {t : Fin M → ℝ | 0 < t i}) ∩
      (⋂ a : Fin M, ⋂ b : Fin M, ⋂ (_ : a < b), {t : Fin M → ℝ | t a < t b}) := by
    ext t; simp [simplex, StrictMono]
  rw [heq]
  exact ((MeasurableSet.iInter fun i ↦
    measurableSet_lt measurable_const (measurable_pi_apply i)).inter
    (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply b)))

private def expDens (M : ℕ) (t : Fin M → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-∑ i : Fin M, t i))

private lemma measurable_expDens (M : ℕ) : Measurable (expDens M) :=
  Measurable.ennreal_ofReal (Real.measurable_exp.comp
    ((Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).neg))

private lemma lintegral_expMeasure_eq {r : ℝ} {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(expMeasure r) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-(r * x))) * g x ∂volume := by
  rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi r]
  have hpdf_eq : exponentialPDF r = fun x ↦
      ENNReal.ofReal (if 0 ≤ x then r * Real.exp (-(r * x)) else 0) := by
    ext x; exact exponentialPDF_eq r x
  have hpdf : Measurable (exponentialPDF r) := hpdf_eq ▸
    Measurable.ennreal_ofReal (Measurable.ite measurableSet_Ici
      (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg))
      measurable_const)
  have h1 : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-(r * x))) * g x ∂volume =
      ∫⁻ x in Ioi (0 : ℝ), (exponentialPDF r * g) x ∂volume :=
    setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      simp only [Pi.mul_apply, exponentialPDF_of_nonneg (mem_Ioi.mp hx).le]
  rw [h1, ← lintegral_withDensity_eq_lintegral_mul₀ (μ := volume.restrict (Ioi 0))
    hpdf.aemeasurable hg.aemeasurable]

private lemma measurableSet_pi_pos (M : ℕ) :
    MeasurableSet {t : Fin M → ℝ | ∀ i, 0 < t i} := by
  rw [show {t : Fin M → ℝ | ∀ i, 0 < t i} = ⋂ i, {t | 0 < t i} by ext t; simp]
  exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)

private lemma lintegral_pi_expMeasure (M : ℕ) {f : (Fin M → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t, f t ∂(Measure.pi fun _ : Fin M ↦ expMeasure 1) =
      ∫⁻ t in {t : Fin M → ℝ | ∀ i, 0 < t i}, expDens M t * f t ∂volume := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  induction M with
  | zero =>
    rw [show {t : Fin 0 → ℝ | ∀ i, 0 < t i} = univ by ext t; simp,
      Measure.restrict_univ, Measure.pi_of_empty, Measure.volume_pi_eq_dirac]
    simp [expDens]
  | succ m ih =>
    let Φ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hpresE := (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ expMeasure 1) 0).symm
    have hpresV := (MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    have hlhs : ∫⁻ t, f t ∂(Measure.pi fun _ : Fin (m + 1) ↦ expMeasure 1) =
        ∫⁻ t₀ in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t₀)) *
          ∫⁻ t' in {t' : Fin m → ℝ | ∀ i, 0 < t' i},
            expDens m t' * f (Φ.symm (t₀, t')) ∂volume ∂volume := by
      rw [← hpresE.lintegral_comp hf,
        lintegral_prod (fun p : ℝ × (Fin m → ℝ) ↦ f (Φ.symm p))
          (hf.comp Φ.symm.measurable).aemeasurable,
        lintegral_expMeasure_eq (g := fun t₀ ↦ ∫⁻ t', f (Φ.symm (t₀, t'))
          ∂(Measure.pi fun _ : Fin m ↦ expMeasure 1))
          (hf.comp Φ.symm.measurable).lintegral_prod_right']
      refine setLIntegral_congr_fun measurableSet_Ioi fun t₀ _ ↦ ?_
      simp only [one_mul]; congr 1
      exact ih (hf.comp (Φ.symm.measurable.comp measurable_prodMk_left))
    have hrhs : ∫⁻ t in {t : Fin (m + 1) → ℝ | ∀ i, 0 < t i}, expDens (m + 1) t * f t ∂volume =
        ∫⁻ t₀ in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t₀)) *
          ∫⁻ t' in {t' : Fin m → ℝ | ∀ i, 0 < t' i},
            expDens m t' * f (Φ.symm (t₀, t')) ∂volume ∂volume := by
      let H : (Fin (m + 1) → ℝ) → ℝ≥0∞ :=
        {t : Fin (m + 1) → ℝ | ∀ i, 0 < t i}.indicator (fun t ↦ expDens (m + 1) t * f t)
      have hH_meas : Measurable H := ((measurable_expDens (m + 1)).mul hf).indicator
        (measurableSet_pi_pos (m + 1))
      rw [← lintegral_indicator (measurableSet_pi_pos (m + 1)),
        show (fun t ↦ {t : Fin (m + 1) → ℝ | ∀ i, 0 < t i}.indicator
          (fun t ↦ expDens (m + 1) t * f t) t) = H from rfl,
        ← hpresV.lintegral_comp hH_meas, Measure.volume_eq_prod,
        lintegral_prod (fun p : ℝ × (Fin m → ℝ) ↦ H (Φ.symm p))
          (hH_meas.comp Φ.symm.measurable).aemeasurable,
        ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr_ae (ae_of_all _ fun t₀ ↦ ?_)
      by_cases ht₀ : 0 < t₀
      · have ht₀' : t₀ ∈ Ioi (0 : ℝ) := ht₀
        rw [indicator_of_mem ht₀']
        have hsub : ∀ t' : Fin m → ℝ, H (Φ.symm (t₀, t')) =
              ENNReal.ofReal (Real.exp (-t₀)) * ({t' : Fin m → ℝ | ∀ i, 0 < t' i}.indicator
                (fun t' ↦ expDens m t' * f (Φ.symm (t₀, t'))) t') := fun t' ↦ by
          dsimp only [H]
          by_cases ht' : ∀ i : Fin m, 0 < t' i
          · have hall : ∀ i : Fin (m + 1), 0 < (Φ.symm (t₀, t')) i := fun i ↦ by
              rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
              · simpa [Φ] using ht₀
              · simpa [Φ] using ht' j
            rw [indicator_of_mem hall, indicator_of_mem ht']
            have hsum : ∑ i : Fin (m + 1), (Φ.symm (t₀, t')) i = t₀ + ∑ i : Fin m, t' i := by
              rw [Fin.sum_univ_succ]; simp [Φ]
            rw [expDens, expDens, hsum, neg_add, Real.exp_add,
              ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
          · have hnot : ¬ ∀ i : Fin (m + 1), 0 < (Φ.symm (t₀, t')) i := fun h ↦ ht' fun j ↦ by
              simpa [Φ] using h j.succ
            rw [indicator_of_notMem hnot, indicator_of_notMem ht', mul_zero]
        simp_rw [hsub, lintegral_const_mul' (ENNReal.ofReal (Real.exp (-t₀))) _
          ENNReal.ofReal_ne_top, lintegral_indicator (measurableSet_pi_pos m)]
      · rw [indicator_of_notMem ht₀]
        have h0 : ∀ t' : Fin m → ℝ, H (Φ.symm (t₀, t')) = 0 := fun t' ↦
          indicator_of_notMem (fun h ↦ ht₀ (by simpa [Φ] using h 0)) _
        simp_rw [h0, lintegral_zero]
    exact hlhs.trans hrhs.symm

private lemma lintegral_map_renyiOrder (M : ℕ) {f : (Fin M → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f (renyiOrder M z) ∂(Measure.pi fun _ : Fin M ↦ expMeasure 1) =
      (Nat.factorial M : ℝ≥0∞) * ∫⁻ t in simplex M, expDens M t * f t ∂volume := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  induction M with
  | zero =>
    rw [show simplex 0 = univ by ext t; simp [simplex, StrictMono], Measure.restrict_univ,
      Measure.pi_of_empty, Measure.volume_pi_eq_dirac]
    simp [expDens, Subsingleton.elim (renyiOrder 0 isEmptyElim) isEmptyElim]
  | succ m ih =>
    let Φ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hpresE := (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ expMeasure 1) 0).symm
    have hpresV := (MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hscale : MeasurePreserving (((m : ℝ) + 1)⁻¹ * ·) (expMeasure 1)
        (expMeasure ((m : ℝ) + 1)) :=
      ⟨measurable_const_mul _, by
        rw [TauCeti.Probability.expMeasure_map_const_mul (inv_pos.mpr hm1_pos), one_div, inv_inv]⟩
    rw [← hpresE.lintegral_comp (f := fun z ↦ f (renyiOrder (m + 1) z))
      (hf.comp (measurable_renyiOrder (m + 1))),
      lintegral_prod (fun p : ℝ × (Fin m → ℝ) ↦ f (renyiOrder (m + 1) (Φ.symm p)))
        ((hf.comp (measurable_renyiOrder (m + 1))).comp Φ.symm.measurable).aemeasurable]
    have hrew : ∀ (z₀ : ℝ) (z' : Fin m → ℝ), f (renyiOrder (m + 1) (Φ.symm (z₀, z'))) =
        f (Fin.insertNth 0 (((m : ℝ) + 1)⁻¹ * z₀)
          (fun i ↦ ((m : ℝ) + 1)⁻¹ * z₀ + renyiOrder m z' i)) := fun z₀ z' ↦ by
      have h1 : Φ.symm (z₀, z') = Fin.insertNth 0 z₀ z' := rfl
      rw [h1, renyiOrder_succ, inv_mul_eq_div]
    simp_rw [hrew]
    have hins : ∀ (a : ℝ) (b : Fin m → ℝ) (j : Fin m),
        Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ) 0 a b j.succ = b j := fun a b j ↦ by
      rw [← Fin.succAbove_zero, Fin.insertNth_apply_succAbove]
    have houter : ∀ x₀ : ℝ, Measurable (fun y : Fin m → ℝ ↦
        f (Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ) 0 x₀ (fun i ↦ x₀ + y i))) := fun x₀ ↦
      hf.comp (measurable_pi_iff.mpr fun k ↦ by
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
        · simp
        · simp_rw [hins]; fun_prop)
    have hmeas_ren := measurable_renyiOrder m
    have hmeas_in : Measurable (fun x₀ : ℝ ↦ ∫⁻ z',
        f (Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ) 0 x₀
          (fun i ↦ x₀ + renyiOrder m z' i)) ∂(Measure.pi fun _ : Fin m ↦ expMeasure 1)) := by
      refine Measurable.lintegral_prod_right' (f := fun p : ℝ × (Fin m → ℝ) ↦
        f (Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ) 0 p.1
          (fun i ↦ p.1 + renyiOrder m p.2 i))) ?_
      refine hf.comp (measurable_pi_iff.mpr fun k ↦ ?_)
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
      · simpa using measurable_fst
      · simp_rw [hins]
        exact measurable_fst.add ((measurable_pi_apply j).comp (hmeas_ren.comp measurable_snd))
    have hstep1 : ∫⁻ z₀, ∫⁻ z', f (Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ) 0
          (((m : ℝ) + 1)⁻¹ * z₀) (fun i ↦ ((m : ℝ) + 1)⁻¹ * z₀ + renyiOrder m z' i))
          ∂(Measure.pi fun _ : Fin m ↦ expMeasure 1) ∂(expMeasure 1) =
        ∫⁻ x₀, (Nat.factorial m : ℝ≥0∞) * ∫⁻ y in simplex m,
          expDens m y * f (Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ) 0 x₀ (fun i ↦ x₀ + y i))
          ∂volume ∂(expMeasure ((m : ℝ) + 1)) := by
      change ∫⁻ z₀, (fun x₀ ↦ ∫⁻ z', f (Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ) 0 x₀
          (fun i ↦ x₀ + renyiOrder m z' i)) ∂(Measure.pi fun _ : Fin m ↦ expMeasure 1))
        (((m : ℝ) + 1)⁻¹ * z₀) ∂(expMeasure 1) = _
      rw [hscale.lintegral_comp hmeas_in]
      exact lintegral_congr fun x₀ ↦ ih (houter x₀)
    have hmeas_out : Measurable (fun x₀ : ℝ ↦ (Nat.factorial m : ℝ≥0∞) * ∫⁻ y in simplex m,
        expDens m y * f (Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ) 0 x₀ (fun i ↦ x₀ + y i))
        ∂volume) := by
      refine Measurable.const_mul (Measurable.lintegral_prod_right' (f := fun p : ℝ × (Fin m → ℝ) ↦
        expDens m p.2 * f (Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ) 0 p.1
          (fun i ↦ p.1 + p.2 i))) ?_) _
      refine ((measurable_expDens m).comp measurable_snd).mul
        (hf.comp (measurable_pi_iff.mpr fun k ↦ ?_))
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
      · simpa using measurable_fst
      · simp_rw [hins]; fun_prop
    rw [hstep1, lintegral_expMeasure_eq hmeas_out]
    have htrans : ∀ x₀ : ℝ, 0 < x₀ →
        ENNReal.ofReal (((m : ℝ) + 1) * Real.exp (-(((m : ℝ) + 1) * x₀))) *
          ((Nat.factorial m : ℝ≥0∞) * ∫⁻ y in simplex m, expDens m y *
            f (Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ) 0 x₀ (fun i ↦ x₀ + y i)) ∂volume) =
        (Nat.factorial (m + 1) : ℝ≥0∞) * ∫⁻ y : Fin m → ℝ,
          (simplex (m + 1)).indicator (fun t ↦ expDens (m +
            1) t * f t) (Φ.symm (x₀, y)) ∂volume := by
      intro x₀ hx₀
      rw [← lintegral_indicator (measurableSet_simplex m),
        ← MeasureTheory.lintegral_add_left_eq_self (μ := (volume : Measure (Fin m → ℝ)))
          (fun y ↦ (simplex m).indicator (fun y ↦ expDens m y *
            f (Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ) 0 x₀ (fun i ↦ x₀ + y i))) y)
          (fun _ ↦ -x₀)]
      have hfac : (Nat.factorial (m + 1) : ℝ≥0∞) =
          ENNReal.ofReal ((m : ℝ) + 1) * (Nat.factorial m : ℝ≥0∞) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
          ENNReal.ofReal_add (Nat.cast_nonneg m) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]
      have hcoeff : ENNReal.ofReal (((m : ℝ) + 1) * Real.exp (-(((m : ℝ) + 1) * x₀))) *
            (Nat.factorial m : ℝ≥0∞) =
          (Nat.factorial (m + 1) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(((m : ℝ) + 1) * x₀))) := by
        rw [ENNReal.ofReal_mul hm1_pos.le, hfac]; ring
      rw [← mul_assoc, hcoeff, mul_assoc]
      congr 1
      rw [← lintegral_const_mul' (ENNReal.ofReal (Real.exp (-(((m : ℝ) + 1) * x₀)))) _
        ENNReal.ofReal_ne_top]
      refine lintegral_congr fun y ↦ ?_
      have hΦ_eq : Φ.symm (x₀, y) = Fin.insertNth 0 x₀ y := rfl
      have hstrict : StrictMono ((fun _ : Fin m ↦ -x₀) + y) ↔ StrictMono y :=
        ⟨fun h a b hab ↦ by have h1 := h hab; simp only [Pi.add_apply] at h1; linarith,
          fun h a b hab ↦ by simp only [Pi.add_apply]; linarith [h hab]⟩
      have hmem_iff : (fun _ : Fin m ↦ -x₀) + y ∈ simplex m ↔ Φ.symm (x₀, y) ∈ simplex (m + 1) := by
        simp only [simplex, mem_ofPred_eq, Pi.add_apply, neg_add_eq_sub, sub_pos, hΦ_eq]
        rw [hstrict]
        constructor
        · rintro ⟨hy_gt, hy_mono⟩
          refine ⟨fun i ↦ ?_, fun a b hab ↦ ?_⟩
          · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · simpa using hx₀
            · rw [hins]; exact hx₀.trans (hy_gt j)
          · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨ja, rfl⟩ <;>
              rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨jb, rfl⟩
            · exact absurd hab (lt_irrefl _)
            · rw [Fin.insertNth_apply_same, hins]; exact hy_gt jb
            · exact absurd hab (Fin.not_lt_zero _)
            · rw [hins, hins]; exact hy_mono (Fin.succ_lt_succ_iff.mp hab)
        · rintro ⟨_, ht_mono⟩
          refine ⟨fun i ↦ ?_, fun a b hab ↦ ?_⟩
          · have hlt := ht_mono (Fin.succ_pos i)
            rwa [Fin.insertNth_apply_same, hins] at hlt
          · have hlt := ht_mono (Fin.succ_lt_succ_iff.mpr hab)
            rwa [hins, hins] at hlt
      by_cases hy : (fun _ : Fin m ↦ -x₀) + y ∈ simplex m
      · have hy' : Φ.symm (x₀, y) ∈ simplex (m + 1) := hmem_iff.mp hy
        rw [indicator_of_mem hy, indicator_of_mem hy']
        have hfin : (fun i : Fin m ↦ x₀ + ((fun _ : Fin m ↦ -x₀) + y) i) = y := by
          ext i; simp only [Pi.add_apply]; ring
        have hsum : -(((m : ℝ) + 1) * x₀) + -∑ i : Fin m, ((fun _ : Fin m ↦ -x₀) + y) i =
            -∑ i : Fin (m + 1), (Φ.symm (x₀, y)) i := by
          rw [hΦ_eq, Fin.sum_univ_succ, Fin.insertNth_apply_same]
          simp_rw [hins, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul]
          ring
        rw [hfin, expDens, expDens, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_add, hsum, hΦ_eq]
      · have hy' : Φ.symm (x₀, y) ∉ simplex (m + 1) := by rwa [← hmem_iff]
        rw [indicator_of_notMem hy, indicator_of_notMem hy', mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi htrans,
      lintegral_const_mul (μ := volume.restrict (Ioi 0)) (Nat.factorial (m + 1) : ℝ≥0∞)
        (f := fun x₀ ↦ ∫⁻ y : Fin m → ℝ, (simplex (m + 1)).indicator
          (fun t ↦ expDens (m + 1) t * f t) (Φ.symm (x₀, y)) ∂volume)
        (Measurable.lintegral_prod_right' (f := fun p : ℝ × (Fin m → ℝ) ↦
          (simplex (m + 1)).indicator (fun t ↦ expDens (m + 1) t * f t) (Φ.symm p))
          ((((measurable_expDens (m + 1)).mul hf).indicator (measurableSet_simplex (m + 1))).comp
            Φ.symm.measurable))]
    congr 1; rw [← lintegral_indicator measurableSet_Ioi]
    have h0 : ∀ x₀ : ℝ,
        (Ioi (0 : ℝ)).indicator (fun x₀ ↦ ∫⁻ y : Fin m → ℝ,
          (simplex (m + 1)).indicator (fun t ↦ expDens (m +
            1) t * f t) (Φ.symm (x₀, y)) ∂volume) x₀ =
        ∫⁻ y : Fin m → ℝ, (simplex (m + 1)).indicator (fun t ↦ expDens (m + 1) t * f t)
          (Φ.symm (x₀, y)) ∂volume := fun x₀ ↦ by
      by_cases hx₀ : 0 < x₀
      · exact indicator_of_mem (mem_Ioi.mpr hx₀) _
      · rw [indicator_of_notMem hx₀]; symm
        refine lintegral_eq_zero_iff' (((((measurable_expDens (m + 1)).mul hf).indicator
          (measurableSet_simplex (m + 1))).comp (Φ.symm.measurable.comp
            measurable_prodMk_left)).aemeasurable) |>.mpr (ae_of_all _ fun y ↦
          indicator_of_notMem (fun h ↦ hx₀ (by simpa [simplex, Φ] using h.1 0)) _)
    simp_rw [h0]
    let H := (simplex (m + 1)).indicator (fun t ↦ expDens (m + 1) t * f t)
    have hH : Measurable H := ((measurable_expDens (m + 1)).mul hf).indicator
      (measurableSet_simplex (m + 1))
    have hprodV : ∫⁻ p : ℝ × (Fin m → ℝ), H (Φ.symm p) ∂(volume.prod volume) =
        ∫⁻ x₀ : ℝ, ∫⁻ y : Fin m → ℝ, H (Φ.symm (x₀, y)) ∂volume ∂volume :=
      lintegral_prod (fun p : ℝ × (Fin m → ℝ) ↦ H (Φ.symm p))
        (hH.comp Φ.symm.measurable).aemeasurable
    rw [← hprodV, ← Measure.volume_eq_prod, hpresV.lintegral_comp hH,
      lintegral_indicator (measurableSet_simplex (m + 1))]

theorem measurableSet_sort_eq {M : ℕ} (σ : Equiv.Perm (Fin M)) :
    MeasurableSet {e : Fin M → ℝ | Tuple.sort e = σ} := by
  have heq : {e : Fin M → ℝ | Tuple.sort e = σ} =
      (⋂ i : Fin M, ⋂ j : Fin M, ⋂ (_ : i ≤ j), {e : Fin M → ℝ | e (σ i) ≤ e (σ j)}) ∩
        (⋂ i : Fin M, ⋂ j : Fin M,
          ({e : Fin M → ℝ | e i = e j}ᶜ ∪ {e : Fin M → ℝ | i ≤ j ↔ σ⁻¹ i ≤ σ⁻¹ j})) := by
    ext e
    simp only [mem_ofPred_eq, eq_comm (a := Tuple.sort e), Tuple.eq_sort_iff, Monotone,
      Tuple.isStable_iff, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    exact and_congr_right' (forall₂_congr fun _ _ ↦ imp_iff_not_or)
  rw [heq]
  have hpi : ∀ k : Fin M, Measurable (fun e : Fin M → ℝ ↦ e k) := measurable_pi_apply
  exact (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_le (hpi (σ i)) (hpi (σ j))).inter
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      ((measurableSet_eq_fun (hpi i) (hpi j)).compl).union (MeasurableSet.const _))

theorem measurable_comp_sort (M : ℕ) :
    Measurable (fun e : Fin M → ℝ ↦ e ∘ Tuple.sort e) := by
  refine measurable_pi_iff.mpr fun i s hs ↦ ?_
  have hpre : (fun e : Fin M → ℝ ↦ e (Tuple.sort e i)) ⁻¹' s =
      ⋃ σ : Equiv.Perm (Fin M), ({e : Fin M → ℝ | Tuple.sort e = σ} ∩ {e | e (σ i) ∈ s}) := by
    ext e; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨Tuple.sort e, rfl, h⟩, fun ⟨_, hσ, h⟩ ↦ hσ.symm ▸ h⟩
  change MeasurableSet ((fun e : Fin M → ℝ ↦ e (Tuple.sort e i)) ⁻¹' s)
  rw [hpre]
  exact MeasurableSet.iUnion fun σ ↦
    (measurableSet_sort_eq σ).inter ((measurable_pi_apply (σ i)) hs)

private lemma ae_injective_pi_expMeasure (M : ℕ) :
    ∀ᵐ e ∂(Measure.pi fun _ : Fin M ↦ expMeasure 1), Function.Injective e := by
  filter_upwards [ae_expRace_distinct_and_pos (fun _ : Fin M ↦ (1 : ℝ))] with e ⟨_, hdist⟩ i j heq
  by_contra hij
  exact absurd (by simp [heq]) (hdist i j hij one_ne_zero one_ne_zero)

/-- **Rényi's Representation**: the sorted order statistics of $M$ i.i.d. $\mathrm{Exp}(1)$
variables have the same joint law as `renyiOrder M` of $M$ i.i.d. $\mathrm{Exp}(1)$ variables. -/
theorem map_renyiOrder_eq_map_sort (M : ℕ) :
    (Measure.pi fun _ : Fin M ↦ expMeasure 1).map (renyiOrder M) =
      (Measure.pi fun _ : Fin M ↦ expMeasure 1).map (fun e ↦ e ∘ Tuple.sort e) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  set E := Measure.pi fun _ : Fin M ↦ expMeasure 1
  ext s hs
  rw [Measure.map_apply (measurable_renyiOrder M) hs,
    Measure.map_apply (measurable_comp_sort M) hs]
  have hlint_lhs : E (renyiOrder M ⁻¹' s) =
      (Nat.factorial M : ℝ≥0∞) * ∫⁻ t in simplex M, expDens M t * s.indicator 1 t ∂volume := by
    have h1 := lintegral_map_renyiOrder M (f := s.indicator 1) (measurable_one.indicator hs)
    have hpre : (fun z ↦ s.indicator (1 : (Fin M → ℝ) → ℝ≥0∞) (renyiOrder M z)) =
        (renyiOrder M ⁻¹' s).indicator 1 := by
      ext z; by_cases hz : renyiOrder M z ∈ s <;> simp [hz]
    rw [hpre, lintegral_indicator ((measurable_renyiOrder M) hs)] at h1
    simpa [Pi.one_apply, setLIntegral_const, one_mul] using h1
  have hU_ae : ∀ᵐ e ∂E, (∀ i, 0 < e i) ∧ Function.Injective e :=
    expRace_ae_pos.and (ae_injective_pi_expMeasure M)
  let Ψ : Equiv.Perm (Fin M) → (Fin M → ℝ) ≃ᵐ (Fin M → ℝ) := fun σ ↦
    MeasurableEquiv.piCongrLeft (fun _ : Fin M ↦ ℝ) σ.symm
  have hΨ_eq : ∀ σ (e : Fin M → ℝ), (Ψ σ) e = e ∘ σ := fun σ e ↦ by
    ext i; change Equiv.piCongrLeft (fun _ : Fin M ↦ ℝ) σ.symm e i = e (σ i)
    simpa [Ψ] using Equiv.piCongrLeft_apply_apply (fun _ : Fin M ↦ ℝ) σ.symm e (σ i)
  let A : Equiv.Perm (Fin M) → Set (Fin M → ℝ) := fun σ ↦ {e | e ∘ σ ∈ simplex M}
  have hA_eq : ∀ σ, A σ = (Ψ σ) ⁻¹' simplex M := fun σ ↦ by ext e; simp [A, hΨ_eq]
  have hA_meas : ∀ σ, MeasurableSet (A σ) := fun σ ↦
    hA_eq σ ▸ (Ψ σ).measurable (measurableSet_simplex M)
  have hA_disj : Pairwise (Function.onFun Disjoint A) := fun σ₁ σ₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_iff]
    rintro e ⟨h1, h2⟩
    have hinj : Function.Injective e := fun i j hij ↦
      σ₁.symm.injective (h1.2.injective (by simpa using hij))
    have hstab : ∀ σ : Equiv.Perm (Fin M), e ∘ σ ∈ simplex M → Tuple.sort e = σ := fun σ hσ ↦
      (Tuple.eq_sort_iff.mpr ⟨hσ.2.monotone, (Tuple.isStable_iff e σ).mpr fun i j hij ↦ by
        simp [hinj hij]⟩).symm
    exact hne ((hstab σ₁ h1).symm.trans (hstab σ₂ h2))
  have hUnion_ae : ((fun e : Fin M → ℝ ↦ e ∘ Tuple.sort e) ⁻¹' s) =ᵐ[E]
      ⋃ σ : Equiv.Perm (Fin M), A σ ∩ {e | e ∘ σ ∈ s} := by
    filter_upwards [hU_ae] with e ⟨hpos, hinj⟩
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, A]
    constructor
    · intro hes
      refine ⟨Tuple.sort e, ⟨fun i ↦ hpos _, ?_⟩, hes⟩
      exact (Tuple.monotone_sort e).strictMono_of_injective (hinj.comp (Tuple.sort e).injective)
    · rintro ⟨σ, hA, hes⟩
      have hsσ : Tuple.sort e = σ := (Tuple.eq_sort_iff.mpr ⟨hA.2.monotone,
        (Tuple.isStable_iff e σ).mpr fun i j hij ↦ by simp [hinj hij]⟩).symm
      simpa [hsσ] using hes
  have hterm_eq : ∀ σ : Equiv.Perm (Fin M), E (A σ ∩ {e | e ∘ σ ∈ s}) = E (simplex M ∩ s) :=
    fun σ ↦ by
    have hpres := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin M ↦ expMeasure 1) σ.symm
    have hpre : (Ψ σ) ⁻¹' (simplex M ∩ s) = A σ ∩ {e | e ∘ σ ∈ s} := by ext e; simp [A, hΨ_eq]
    rw [← hpre, hpres.measure_preimage ((measurableSet_simplex M).inter hs).nullMeasurableSet]
  have hA_disj_inter : Pairwise (Function.onFun Disjoint fun σ : Equiv.Perm (Fin M) ↦
      A σ ∩ {e | e ∘ σ ∈ s}) := fun σ₁ σ₂ hne ↦
    (hA_disj hne).mono inter_subset_left inter_subset_left
  have hsum_rhs : E ((fun e : Fin M → ℝ ↦ e ∘ Tuple.sort e) ⁻¹' s) =
      (Nat.factorial M : ℝ≥0∞) * E (simplex M ∩ s) := by
    rw [measure_congr hUnion_ae, measure_iUnion hA_disj_inter fun σ ↦
      (hA_meas σ).inter ((show {e | e ∘ σ ∈ s} = (Ψ σ) ⁻¹' s by ext e; simp [hΨ_eq]) ▸
        (Ψ σ).measurable hs)]
    simp_rw [hterm_eq, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
  have hpi_sim : E (simplex M ∩ s) =
      ∫⁻ t in simplex M, expDens M t * s.indicator 1 t ∂volume := by
    have h1 := lintegral_pi_expMeasure M (f := (simplex M).indicator (s.indicator 1))
      ((measurable_one.indicator hs).indicator (measurableSet_simplex M))
    have hpre2 : (fun t ↦ (simplex M).indicator (s.indicator (1 : (Fin M → ℝ) → ℝ≥0∞)) t) =
        (simplex M ∩ s).indicator 1 := by
      ext t; by_cases ht : t ∈ simplex M <;> by_cases hts : t ∈ s <;> simp [ht, hts]
    rw [hpre2, lintegral_indicator ((measurableSet_simplex M).inter hs)] at h1
    simp only [Pi.one_apply, setLIntegral_const, one_mul] at h1
    rw [h1, ← lintegral_indicator (measurableSet_pi_pos M),
      ← lintegral_indicator (measurableSet_simplex M)]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ simplex M
    · rw [indicator_of_mem ht, indicator_of_mem ht.1, indicator_of_mem ht]
    · by_cases htpos : ∀ i, 0 < t i
      · rw [indicator_of_mem htpos, indicator_of_notMem ht, indicator_of_notMem ht, mul_zero]
      · rw [indicator_of_notMem htpos, indicator_of_notMem ht]
  rw [hlint_lhs, hsum_rhs, hpi_sim]

private lemma sortDesc_neg_log_eq_sort {M : ℕ} {e : Fin M → ℝ} (he : ∀ i, 0 < e i) :
    Tuple.sortDesc (fun i ↦ -Real.log (e i)) = Tuple.sort e := by
  symm
  refine Tuple.eq_sortDesc_iff.mpr ⟨fun i j hij ↦ ?_,
    (Tuple.isStable_iff (fun i ↦ -Real.log (e i)) (Tuple.sort e)).mpr fun i j hneg ↦ ?_⟩
  · exact neg_le_neg (Real.log_le_log (he _) ((Tuple.monotone_sort e) hij))
  · have hlog : Real.log (e i) = Real.log (e j) := by linarith
    exact (Tuple.isStable_iff e (Tuple.sort e)).mp (Tuple.isStable_sort e)
      ((Real.log_injOn_pos (he i) (he j)) hlog)

/-- **Rényi's Representation for Ordered Gumbel Variables**: the descendingly ordered Gumbel
sequence `orderedGumbel g` under `orcGumbelTupleLaw M` has the same law as
`fun z k ↦ -Real.log (renyiOrder M z k)` under i.i.d. $\mathrm{Exp}(1)$ increments `z`. -/
theorem map_orderedGumbel_orcGumbelTupleLaw (M : ℕ) :
    (orcGumbelTupleLaw M).map orderedGumbel =
      (Measure.pi fun _ : Fin M ↦ expMeasure 1).map (fun z k ↦ -Real.log (renyiOrder M z k)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  set E := Measure.pi fun _ : Fin M ↦ expMeasure 1
  let logNeg : (Fin M → ℝ) → (Fin M → ℝ) := fun t k ↦ -Real.log (t k)
  have hlogNeg_meas : Measurable logNeg :=
    measurable_pi_iff.mpr fun k ↦ (Real.measurable_log.comp (measurable_pi_apply k)).neg
  have hord_meas : Measurable (orderedGumbel (N := M)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_orderedGumbel_apply i
  rw [orcGumbelTupleLaw_eq_map_exp M, Measure.map_map hord_meas hlogNeg_meas]
  have hae : (orderedGumbel ∘ logNeg) =ᵐ[E] (logNeg ∘ fun e ↦ e ∘ Tuple.sort e) := by
    filter_upwards [expRace_ae_pos] with e he
    ext k; simp only [Function.comp_apply, orderedGumbel_def, logNeg, sortDesc_neg_log_eq_sort he]
  rw [Measure.map_congr hae, ← Measure.map_map hlogNeg_meas (measurable_comp_sort M),
    ← map_renyiOrder_eq_map_sort M, Measure.map_map hlogNeg_meas (measurable_renyiOrder M)]
  rfl

private lemma renyi_ratio_ineq {N M : ℕ} [NeZero N] (hNM : N ≤ M) {z : Fin M → ℝ}
    (hz : ∀ i, 0 < z i) {m k : Fin N} (hmk : m < k) :
    ((M : ℝ) * renyiOrder M z (Fin.castLE hNM k)) *
        ((N : ℝ) * renyiOrder N (fun i ↦ z (Fin.castLE hNM i)) m) ≤
      ((N : ℝ) * renyiOrder N (fun i ↦ z (Fin.castLE hNM i)) k) *
        ((M : ℝ) * renyiOrder M z (Fin.castLE hNM m)) := by
  let zN : Fin N → ℝ := fun i ↦ z (Fin.castLE hNM i)
  let c : Fin N → ℝ := fun j ↦ ((N : ℝ) * ((M : ℝ) - j)) / ((M : ℝ) * ((N : ℝ) - j))
  let a : Fin N → ℝ := fun j ↦ ((M : ℝ) / ((M : ℝ) - j)) * zN j
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (lt_of_lt_of_le (NeZero.pos N) hNM)
  have hc_mono : Monotone c := fun j₁ j₂ hj ↦ by
    have hN1 : 0 < (N : ℝ) - j₁ := sub_pos.mpr (Nat.cast_lt.mpr j₁.isLt)
    have hN2 : 0 < (N : ℝ) - j₂ := sub_pos.mpr (Nat.cast_lt.mpr j₂.isLt)
    dsimp [c]; rw [div_le_div_iff₀ (mul_pos hM_pos hN1) (mul_pos hM_pos hN2)]
    have hNM' : (N : ℝ) ≤ M := Nat.cast_le.mpr hNM
    have hj' : (j₁ : ℝ) ≤ j₂ := Nat.cast_le.mpr hj
    nlinarith [mul_nonneg (mul_nonneg hN_pos.le hM_pos.le)
      (mul_nonneg (sub_nonneg.mpr hNM') (sub_nonneg.mpr hj'))]
  have ha_pos : ∀ j, 0 < a j := fun j ↦ mul_pos (div_pos hM_pos
    (sub_pos.mpr (Nat.cast_lt.mpr (lt_of_lt_of_le j.isLt hNM)))) (hz _)
  have hSM : ∀ r : Fin N, (M : ℝ) * renyiOrder M z (Fin.castLE hNM r) =
      ∑ j : Fin N, if j ≤ r then a j else 0 := fun r ↦ by
    rw [renyiOrder, Finset.mul_sum]
    simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun j _ ↦ Fin.castLE hNM j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mp hj |>.2⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j hj ↦ ?_) (fun j _ ↦ by simp [a, zN]; ring)
    have hjr := (Finset.mem_filter.mp hj).2
    have hjN : (j : ℕ) < N := lt_of_le_of_lt hjr r.isLt
    exact ⟨⟨j, hjN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjr⟩, Fin.ext rfl⟩
  have hSN : ∀ r : Fin N, (N : ℝ) * renyiOrder N zN r =
      ∑ j : Fin N, if j ≤ r then c j * a j else 0 := fun r ↦ by
    rw [renyiOrder, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · have hMj : (M : ℝ) - j ≠ 0 :=
        (sub_pos.mpr (Nat.cast_lt.mpr (lt_of_lt_of_le j.isLt hNM))).ne'
      dsimp [c, a, zN]; field_simp [hM_pos.ne', hMj]
    · simp
  let Sm := ∑ j : Fin N, if j ≤ m then a j else 0
  let D := ∑ j : Fin N, if m < j ∧ j ≤ k then a j else 0
  let Sn_m := ∑ j : Fin N, if j ≤ m then c j * a j else 0
  let D_n := ∑ j : Fin N, if m < j ∧ j ≤ k then c j * a j else 0
  have hSk : (∑ j : Fin N, if j ≤ k then a j else 0) = Sm + D := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjm : j ≤ m
    · have hjk : j ≤ k := hjm.trans hmk.le
      simp [hjm, hjk]
    · have hmj : m < j := lt_of_not_ge hjm
      by_cases hjk : j ≤ k <;> simp [hjm, hjk, hmj]
  have hSnk : (∑ j : Fin N, if j ≤ k then c j * a j else 0) = Sn_m + D_n := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjm : j ≤ m
    · have hjk : j ≤ k := hjm.trans hmk.le
      simp [hjm, hjk]
    · have hmj : m < j := lt_of_not_ge hjm
      by_cases hjk : j ≤ k <;> simp [hjm, hjk, hmj]
  have h1 : Sn_m ≤ c m * Sm := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with hj <;> [exact mul_le_mul_of_nonneg_right (hc_mono hj) (ha_pos j).le; simp]
  have h2 : c m * D ≤ D_n := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with hj <;> [exact mul_le_mul_of_nonneg_right (hc_mono hj.1.le) (ha_pos j).le; simp]
  have hSm_nn : 0 ≤ Sm := Finset.sum_nonneg fun j _ ↦ by
    split_ifs <;> [exact (ha_pos j).le; exact le_rfl]
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun j _ ↦ by
    split_ifs <;> [exact (ha_pos j).le; exact le_rfl]
  rw [hSM k, hSM m, hSN k, hSN m, hSk, hSnk]
  have h3 := mul_le_mul_of_nonneg_right h1 hD_nn
  have h4 := mul_le_mul_of_nonneg_left h2 hSm_nn
  linarith

private lemma orcEncoder_renyi_mono {N M : ℕ} [NeZero N] [NeZero M] (hNM : N ≤ M)
    (P : Kernel W W) (Q : Measure W) (w : W) (c : Fin M → W) {z : Fin M → ℝ}
    (hz : ∀ i : Fin M, 0 < z i) :
    (orcEncoder P Q w (fun i ↦ c (Fin.castLE hNM i))
        (fun i ↦ -Real.log (renyiOrder N (fun j ↦ z (Fin.castLE hNM j)) i)) : ℕ) ≤
      (orcEncoder P Q w c (fun i ↦ -Real.log (renyiOrder M z i)) : ℕ) := by
  let cN : Fin N → W := fun i ↦ c (Fin.castLE hNM i)
  let zN : Fin N → ℝ := fun i ↦ z (Fin.castLE hNM i)
  let gN : Fin N → ℝ := fun i ↦ -Real.log (renyiOrder N zN i)
  let gM : Fin M → ℝ := fun i ↦ -Real.log (renyiOrder M z i)
  have hordN : orderedGumbel gN = gN := by
    ext i; simp only [orderedGumbel_def, Function.comp_apply]
    have hanti : Antitone gN := fun a b hab ↦ neg_le_neg (Real.log_le_log
      (renyiOrder_pos (fun i ↦ hz _) a) ((strictMono_renyiOrder (fun i ↦ hz _)).monotone hab))
    rw [show Tuple.sortDesc gN = 1 from (Tuple.eq_sortDesc_iff.mpr ⟨hanti,
      (Tuple.isStable_iff gN 1).mpr fun _ _ _ ↦ Iff.rfl⟩).symm]; rfl
  have hordM : orderedGumbel gM = gM := by
    ext i; simp only [orderedGumbel_def, Function.comp_apply]
    have hanti : Antitone gM := fun a b hab ↦ neg_le_neg (Real.log_le_log
      (renyiOrder_pos hz a) ((strictMono_renyiOrder hz).monotone hab))
    rw [show Tuple.sortDesc gM = 1 from (Tuple.eq_sortDesc_iff.mpr ⟨hanti,
      (Tuple.isStable_iff gM 1).mpr fun _ _ _ ↦ Iff.rfl⟩).symm]; rfl
  set k := orcEncoder P Q w cN gN
  set m := orcEncoder P Q w c gM
  by_contra hlt
  have hmk_nat : (m : ℕ) < (k : ℕ) := Nat.lt_of_not_ge hlt
  let m' : Fin N := ⟨m, lt_trans hmk_nat k.isLt⟩
  have hm'_lt : m' < k := hmk_nat
  have hcm' : Fin.castLE hNM m' = m := Fin.ext rfl
  have hk_eq : firstArgmax (fun i ↦ orcScore P Q w (cN i) (orderedGumbel gN i)) = k :=
    (orcEncoder_def P Q w cN gN).symm
  have h1 : orcScore P Q w (cN m') (gN m') < orcScore P Q w (cN k) (gN k) := by
    simpa only [hordN] using (firstArgmax_eq_iff.mp hk_eq).2 m' hm'_lt
  have h2 : orcScore P Q w (c (Fin.castLE hNM k)) (gM (Fin.castLE hNM k)) ≤
      orcScore P Q w (c m) (gM m) := by
    have hle := apply_le_firstArgmax
      (fun i ↦ orcScore P Q w (c i) (orderedGumbel gM i)) (Fin.castLE hNM k)
    rw [← orcEncoder_def P Q w c gM] at hle
    change orcScore P Q w (c (Fin.castLE hNM k)) (orderedGumbel gM (Fin.castLE hNM k)) ≤
      orcScore P Q w (c m) (orderedGumbel gM m) at hle
    rwa [hordM] at hle
  have hρk : rnDensity P Q w (c (Fin.castLE hNM k)) ≠ 0 := fun hk0 ↦ by
    simp [orcScore_def, cN, hk0] at h1
  have hρm : rnDensity P Q w (c m) ≠ 0 := fun hm0 ↦ by
    simp [orcScore_def, hρk, hm0] at h2
  have hρk_pos : 0 < rnDensity P Q w (c (Fin.castLE hNM k)) :=
    lt_of_le_of_ne (rnDensity_nonneg _ _ _ _) (Ne.symm hρk)
  have hρm_pos : 0 < rnDensity P Q w (c m) :=
    lt_of_le_of_ne (rnDensity_nonneg _ _ _ _) (Ne.symm hρm)
  have h1' : renyiOrder N zN k / rnDensity P Q w (c (Fin.castLE hNM k)) <
      renyiOrder N zN m' / rnDensity P Q w (c m) := by
    have h1_real : Real.log (rnDensity P Q w (c m)) + (-Real.log (renyiOrder N zN m')) <
        Real.log (rnDensity P Q w (c (Fin.castLE hNM k))) + (-Real.log (renyiOrder N zN k)) :=
      WithBot.coe_lt_coe.mp (by
        simpa only [orcScore_def, cN, hcm', hρk, hρm, ↓reduceIte] using h1)
    have hle_iff := orcScore_neg_log_le_iff
      (e₁ := renyiOrder N zN k) (e₂ := renyiOrder N zN m')
      hρk_pos.le hρm_pos.le
      (renyiOrder_pos (fun i ↦ hz _) k) (renyiOrder_pos (fun i ↦ hz _) m')
    simp only [hρk, hρm, ↓reduceIte, WithBot.coe_le_coe, WithTop.coe_le_coe,
      expTimeScore_def] at hle_iff
    rw [← not_le]; intro hle; have hle' := hle_iff.mpr hle; linarith
  have h2' : renyiOrder M z m / rnDensity P Q w (c m) ≤
      renyiOrder M z (Fin.castLE hNM k) / rnDensity P Q w (c (Fin.castLE hNM k)) := by
    have h2_real : Real.log (rnDensity P Q w (c (Fin.castLE hNM k))) +
          (-Real.log (renyiOrder M z (Fin.castLE hNM k))) ≤
        Real.log (rnDensity P Q w (c m)) + (-Real.log (renyiOrder M z m)) :=
      WithBot.coe_le_coe.mp (by simpa only [orcScore_def, hρk, hρm, ↓reduceIte] using h2)
    have hle_iff := orcScore_neg_log_le_iff
      (e₁ := renyiOrder M z (Fin.castLE hNM k)) (e₂ := renyiOrder M z m)
      hρk_pos.le hρm_pos.le
      (renyiOrder_pos hz (Fin.castLE hNM k)) (renyiOrder_pos hz m)
    simp only [hρk, hρm, ↓reduceIte, WithBot.coe_le_coe, WithTop.coe_le_coe,
      expTimeScore_def] at hle_iff
    exact hle_iff.mp h2_real
  have hprod1 := (div_lt_div_iff₀ hρk_pos hρm_pos).mp h1'
  have hprod2 := (div_le_div_iff₀ hρm_pos hρk_pos).mp h2'
  have hratio := renyi_ratio_ineq hNM hz hm'_lt
  rw [hcm'] at hratio
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hmul1 : (renyiOrder M z m * rnDensity P Q w (c (Fin.castLE hNM k))) *
        (renyiOrder N zN k * rnDensity P Q w (c m)) <
      (renyiOrder M z (Fin.castLE hNM k) * rnDensity P Q w (c m)) *
        (renyiOrder N zN m' * rnDensity P Q w (c (Fin.castLE hNM k))) :=
    mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hprod2 hprod1
      (mul_pos (renyiOrder_pos (z := zN) (fun i ↦ hz _) k) hρm_pos).le
      (mul_pos (renyiOrder_pos hz (Fin.castLE hNM k)) hρm_pos)
  have hmul2 : renyiOrder N zN k * renyiOrder M z m <
      renyiOrder N zN m' * renyiOrder M z (Fin.castLE hNM k) :=
    lt_of_mul_lt_mul_right (by linarith [hmul1] :
      (renyiOrder N zN k * renyiOrder M z m) *
        (rnDensity P Q w (c m) * rnDensity P Q w (c (Fin.castLE hNM k))) <
      (renyiOrder N zN m' * renyiOrder M z (Fin.castLE hNM k)) *
        (rnDensity P Q w (c m) * rnDensity P Q w (c (Fin.castLE hNM k))))
      (mul_pos hρm_pos hρk_pos).le
  have hmul3 := mul_lt_mul_of_pos_right hmul2 (mul_pos hN_pos hM_pos)
  linarith

private lemma measurePreserving_pi_castLE {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N M : ℕ} (hNM : N ≤ M) :
    MeasurePreserving (fun f : Fin M → α ↦ f ∘ Fin.castLE hNM)
      (Measure.pi fun _ : Fin M ↦ μ) (Measure.pi fun _ : Fin N ↦ μ) := by
  have hm : Measurable (fun f : Fin M → α ↦ f ∘ Fin.castLE hNM) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Fin.castLE hNM i)
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  have hpre : (fun f : Fin M → α ↦ f ∘ Fin.castLE hNM) ⁻¹' (Set.pi Set.univ s) =
      Set.pi Set.univ (fun j : Fin M ↦ if h : (j : ℕ) < N then s ⟨j, h⟩ else univ) := by
    ext f; simp only [mem_preimage, Set.mem_univ_pi, Function.comp_apply]
    constructor
    · intro hf j; split_ifs with hj
      · exact hf ⟨j, hj⟩
      · exact mem_univ _
    · intro hf i; simpa [i.isLt] using hf (Fin.castLE hNM i)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  have hterm : ∀ j : Fin M, μ (if h : (j : ℕ) < N then s ⟨j, h⟩ else univ) =
      if h : (j : ℕ) < N then μ (s ⟨j, h⟩) else 1 := fun j ↦ by
    split_ifs <;> [rfl; exact measure_univ]
  rw [Finset.prod_congr rfl fun j _ ↦ hterm j,
    ← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := fun j : Fin M ↦ (j : ℕ) < N)]
  have h1 : ∏ j ∈ Finset.univ.filter (fun j : Fin M ↦ (j : ℕ) < N),
        (if h : (j : ℕ) < N then μ (s ⟨j, h⟩) else 1) =
      ∏ i : Fin N, μ (s i) := by
    symm
    refine Finset.prod_bij (fun i _ ↦ Fin.castLE hNM i)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ ↦ by simp [i.isLt])
  have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin M ↦ ¬ (j : ℕ) < N),
        (if h : (j : ℕ) < N then μ (s ⟨j, h⟩) else 1) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by
      have hj' : ¬ (j : ℕ) < N := (Finset.mem_filter.mp hj).2
      simp [hj']
  rw [h1, h2, mul_one]

theorem orcIndexLaw_eq_map_renyi {N : ℕ} [NeZero N] (P : Kernel W W) (Q : Measure W) (w : W) :
    orcIndexLaw (N := N) P Q w =
      ((codebookMeasure Q N).prod (Measure.pi fun _ : Fin N ↦ expMeasure 1)).map
        (fun p ↦ orcEncoder P Q w p.1 (fun k ↦ -Real.log (renyiOrder N p.2 k))) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let E := Measure.pi fun _ : Fin N ↦ expMeasure 1
  let logRenyi : (Fin N → ℝ) → (Fin N → ℝ) := fun z k ↦ -Real.log (renyiOrder N z k)
  have hlogRenyi_meas : Measurable logRenyi :=
    measurable_pi_iff.mpr fun k ↦ (Real.measurable_log.comp
      ((measurable_pi_apply k).comp (measurable_renyiOrder N))).neg
  have hord_meas : Measurable (orderedGumbel (N := N)) :=
    measurable_pi_iff.mpr fun k ↦ measurable_orderedGumbel_apply k
  have hfirst_meas : Measurable (fun p : (Fin N → W) × (Fin N → ℝ) ↦
      firstArgmax (fun i ↦ orcScore P Q w (p.1 i) (p.2 i))) :=
    measurable_firstArgmax (measurableSet_orcScore_le P Q w
      (fun i ↦ (measurable_pi_apply i).comp measurable_fst)
      (fun i ↦ (measurable_pi_apply i).comp measurable_snd))
  have horc_eq : (fun p : (Fin N → W) × (Fin N → ℝ) ↦ orcEncoder P Q w p.1 p.2) =
      (fun p : (Fin N → W) × (Fin N → ℝ) ↦ firstArgmax (fun i ↦ orcScore P Q w (p.1 i) (p.2 i))) ∘
        Prod.map id orderedGumbel := by ext p; simp [orcEncoder_def]
  have hprod_eq :
      ((codebookMeasure Q N).prod (orcGumbelTupleLaw N)).map (Prod.map id orderedGumbel) =
        ((codebookMeasure Q N).prod E).map (Prod.map id logRenyi) := by
    rw [← Measure.map_prod_map (codebookMeasure Q N) (orcGumbelTupleLaw N) measurable_id hord_meas,
      ← Measure.map_prod_map (codebookMeasure Q N) E measurable_id hlogRenyi_meas,
      Measure.map_id, map_orderedGumbel_orcGumbelTupleLaw N]
  have hrenyi_eq : (fun p : (Fin N → W) × (Fin N → ℝ) ↦
        orcEncoder P Q w p.1 (logRenyi p.2)) =ᵐ[(codebookMeasure Q N).prod E]
      (fun p : (Fin N → W) × (Fin N → ℝ) ↦
        firstArgmax (fun i ↦ orcScore P Q w (p.1 i) (logRenyi p.2 i))) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae expRace_ae_pos] with ⟨c, z⟩ hz
    have hanti : Antitone (logRenyi z) := fun a b hab ↦ neg_le_neg (Real.log_le_log
      (renyiOrder_pos hz a) ((strictMono_renyiOrder hz).monotone hab))
    have hord : orderedGumbel (logRenyi z) = logRenyi z := by
      ext i; simp only [orderedGumbel_def, Function.comp_apply]
      rw [show Tuple.sortDesc (logRenyi z) = 1 from (Tuple.eq_sortDesc_iff.mpr ⟨hanti,
        (Tuple.isStable_iff (logRenyi z) 1).mpr fun _ _ _ ↦ Iff.rfl⟩).symm]; rfl
    simp [orcEncoder_def, hord]
  rw [orcIndexLaw_def, horc_eq, ← Measure.map_map hfirst_meas
      (measurable_id.prodMap hord_meas), hprod_eq, Measure.map_map hfirst_meas
      (measurable_id.prodMap hlogRenyi_meas)]
  exact (Measure.map_congr hrenyi_eq).symm

/-- **Expected Log-Rank Monotonicity in Codebook Size**: for $1 \le N \le M$, the expected
log-rank $\mathbb{E}[\log(K + 1)]$ under `orcIndexLaw` is monotone nondecreasing in $N$. -/
theorem expectedLogRank_orcIndexLaw_mono {N M : ℕ} [NeZero N] [NeZero M] (hNM : N ≤ M)
    (P : Kernel W W) (Q : Measure W) [IsProbabilityMeasure Q] (w : W) :
    ∫ k : Fin N, Real.log ((k : ℝ) + 1) ∂(orcIndexLaw P Q w) ≤
      ∫ k : Fin M, Real.log ((k : ℝ) + 1) ∂(orcIndexLaw P Q w) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let E := fun K : ℕ ↦ Measure.pi fun _ : Fin K ↦ expMeasure 1
  let Kfn : ∀ (K : ℕ) [NeZero K], (Fin K → W) × (Fin K → ℝ) → Fin K := fun K _ p ↦
    orcEncoder P Q w p.1 (fun k ↦ -Real.log (renyiOrder K p.2 k))
  have hK_meas : ∀ (K : ℕ) [NeZero K], Measurable (Kfn K) := fun K _ ↦ by
    simp only [Kfn, orcEncoder_def]
    exact measurable_firstArgmax (measurableSet_orcScore_le P Q w
      (fun i ↦ (measurable_pi_apply i).comp measurable_fst)
      (fun i ↦ (measurable_orderedGumbel_apply i).comp ((measurable_pi_iff.mpr fun k ↦
        (Real.measurable_log.comp ((measurable_pi_apply k).comp
          (measurable_renyiOrder K))).neg).comp measurable_snd)))
  rw [orcIndexLaw_eq_map_renyi (N := N), orcIndexLaw_eq_map_renyi (N := M),
    integral_map (hK_meas N).aemeasurable measurable_from_top.aestronglyMeasurable,
    integral_map (hK_meas M).aemeasurable measurable_from_top.aestronglyMeasurable]
  let Ψ : (Fin M → W) × (Fin M → ℝ) → (Fin N → W) × (Fin N → ℝ) :=
    Prod.map (· ∘ Fin.castLE hNM) (· ∘ Fin.castLE hNM)
  have hpres : MeasurePreserving Ψ ((codebookMeasure Q M).prod (E M))
      ((codebookMeasure Q N).prod (E N)) := by
    rw [codebookMeasure_def, codebookMeasure_def]
    exact (measurePreserving_pi_castLE Q hNM).prod (measurePreserving_pi_castLE (expMeasure 1) hNM)
  let logN : Fin N → ℝ := fun k ↦ Real.log ((k : ℝ) + 1)
  let logM : Fin M → ℝ := fun k ↦ Real.log ((k : ℝ) + 1)
  have hlogN : Measurable logN := measurable_from_top
  have hlogM : Measurable logM := measurable_from_top
  rw [← hpres.map_eq, integral_map (f := fun p : (Fin N → W) × (Fin N → ℝ) ↦ logN (Kfn N p))
    hpres.measurable.aemeasurable (hlogN.comp (hK_meas N)).aestronglyMeasurable]
  have hae_le : (fun p : (Fin M → W) × (Fin M → ℝ) ↦
        Real.log ((Kfn N (Ψ p) : ℝ) + 1)) ≤ᵐ[(codebookMeasure Q M).prod (E M)]
      (fun p : (Fin M → W) × (Fin M → ℝ) ↦ Real.log ((Kfn M p : ℝ) + 1)) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (expRace_ae_pos (N := M))] with ⟨c, z⟩ hz
    refine Real.log_le_log (by positivity) ?_
    change ((orcEncoder P Q w (fun i ↦ c (Fin.castLE hNM i))
      (fun i ↦ -Real.log (renyiOrder N (fun j ↦ z (Fin.castLE hNM j)) i)) : ℕ) : ℝ) + 1 ≤
      ((orcEncoder P Q w c (fun i ↦ -Real.log (renyiOrder M z i)) : ℕ) : ℝ) + 1
    exact_mod_cast Nat.add_le_add_right (orcEncoder_renyi_mono hNM P Q w c hz) 1
  exact integral_mono_ae (Integrable.of_mem_Icc 0 (Real.log ((N : ℝ) + 1))
    (hlogN.comp ((hK_meas N).comp hpres.measurable)).aemeasurable
    (ae_of_all _ fun p ↦ ⟨Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Kfn N (Ψ p))]),
      Real.log_le_log (by positivity)
        (by linarith [show ((Kfn N (Ψ p) : ℕ) : ℝ) ≤ N from
          Nat.cast_le.mpr (Kfn N (Ψ p)).isLt.le])⟩))
    (Integrable.of_mem_Icc 0 (Real.log ((M : ℝ) + 1))
      (hlogM.comp (hK_meas M)).aemeasurable
      (ae_of_all _ fun p ↦ ⟨Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Kfn M p)]),
        Real.log_le_log (by positivity)
          (by linarith [show ((Kfn M p : ℕ) : ℝ) ≤ M from
            Nat.cast_le.mpr (Kfn M p).isLt.le])⟩))
    hae_le


end ExpectedLogRank

end Papers.arxiv_2406_08193
