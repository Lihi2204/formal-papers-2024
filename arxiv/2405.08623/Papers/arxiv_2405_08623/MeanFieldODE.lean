module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier and Nicolas Gast,
"Accuracy of the Graphon Mean Field Approximation for Interacting Particle Systems",
arXiv:2405.08623 (v1), https://arxiv.org/abs/2405.08623v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2405_08623/README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Papers.arxiv_2405_08623.PiecewiseLipschitz

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Graphon Mean-Field Drift and Bilinear Hilbert-Space Regularity

Continuum transition-rate regularity, the bilinear Hilbert-space formulation of the graphon
mean-field drift `F^G`, and local Lipschitz and Fréchet-derivative bounds for Allmeier and Gast
(`arXiv:2405.08623v1`).

## Main declarations

- **Continuum rate predicates and intensity matrices**: `IsBoundedRates`, `IsNonnegRates`,
  `IsPiecewiseLipschitzRates`, `IsPiecewiseLipschitzRates.isBoundedRates`, `continuumUniMatrix`,
  `continuumPairMatrix`.
- **Graphon mean-field drift and Fréchet derivatives**: `graphonUniCLM`, `graphonPairBilin`,
  `graphonDrift`, `coeFn_graphonDrift`, `driftLipschitzConst`, `drift_lipschitz`,
  `graphonDriftDerivCLM`, `hasFDerivAt_graphonDrift`, `fderiv_graphonDrift`,
  `coeFn_graphonDriftDerivCLM`, `contDiff_graphonDrift`, `norm_fderiv_graphonDrift_sub_le`.

## Source correspondence

- `arXiv:2405.08623v1`, Section 4.1 and
  Section 4.2: `IsPiecewiseLipschitzRates`, `graphonDrift`.
- `arXiv:2405.08623v1`, Section 6.1:
  `drift_lipschitz`, `hasFDerivAt_graphonDrift`, `coeFn_graphonDriftDerivCLM`,
  `norm_fderiv_graphonDrift_sub_le`.

## Formalization Notes

- In `arXiv:2405.08623v1`, Lemma 3 (`\label{lemma:drift_lipschitz}`, L851), the displayed
  statement writes `L_{F^G} = 2 (C_R |S| + 2 C_R |S|^2 |||G|||)`; however, the proof's own final
  line (L875) derives `2 (C_R |S|^2 + 2 C_R |S|^3 |||G|||)`. Moreover, when `|||G||| → 0` while
  `‖G‖_∞ = 1` (for instance `G(u, v) = 1_{(0, ε]}(u)` with `|||G||| = √ε` and constant rates
  `r^{pair} = C_R` on `|S| = 16`), the `(x - y)^T ∫ R^{pair} G y dv` term has `L²` Lipschitz
  ratio exceeding `2 C_R |S|`. `drift_lipschitz` proves the exact L875 bound
  `2 (C_R |S|^2 + 2 C_R |S|^3 |||G|||)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_08623

open Finset Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### 1. Continuum Rate Regularity and Intensity Matrices -/

/-- Boundedness and measurability of continuum unilateral and pairwise transition rates on `(0, 1]`
and `(0, 1]²`. -/
def IsBoundedRates {S : Type*} (C_R : ℝ) (rUni : ℝ → S → S → ℝ)
    (rPair : ℝ → ℝ → S → S → S → ℝ) : Prop :=
  0 ≤ C_R ∧ (∀ s s', AEStronglyMeasurable (fun u ↦ rUni u s s') unitIocMeasure) ∧
    (∀ s s' sl, AEStronglyMeasurable (Function.uncurry (fun u v ↦ rPair u v s s' sl))
      (unitIocMeasure.prod unitIocMeasure)) ∧
    (∀ s s', ∀ u ∈ Set.Ioc (0 : ℝ) 1, |rUni u s s'| ≤ C_R) ∧
    (∀ s s' sl, ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, |rPair u v s s' sl| ≤ C_R)

/-- Definitional equality for `IsBoundedRates`. -/
lemma isBoundedRates_def {S : Type*} (C_R : ℝ) (rUni : ℝ → S → S → ℝ)
    (rPair : ℝ → ℝ → S → S → S → ℝ) :
    IsBoundedRates C_R rUni rPair = (0 ≤ C_R ∧
      (∀ s s', AEStronglyMeasurable (fun u ↦ rUni u s s') unitIocMeasure) ∧
      (∀ s s' sl, AEStronglyMeasurable (Function.uncurry (fun u v ↦ rPair u v s s' sl))
        (unitIocMeasure.prod unitIocMeasure)) ∧
      (∀ s s', ∀ u ∈ Set.Ioc (0 : ℝ) 1, |rUni u s s'| ≤ C_R) ∧
      (∀ s s' sl, ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1,
        |rPair u v s s' sl| ≤ C_R)) := by rfl

/-- Equivalence characterization of `IsBoundedRates`. -/
@[simp, grind =]
theorem isBoundedRates_iff {S : Type*} (C_R : ℝ) (rUni : ℝ → S → S → ℝ)
    (rPair : ℝ → ℝ → S → S → S → ℝ) :
    IsBoundedRates C_R rUni rPair ↔ 0 ≤ C_R ∧
      (∀ s s', AEStronglyMeasurable (fun u ↦ rUni u s s') unitIocMeasure) ∧
      (∀ s s' sl, AEStronglyMeasurable (Function.uncurry (fun u v ↦ rPair u v s s' sl))
        (unitIocMeasure.prod unitIocMeasure)) ∧
      (∀ s s', ∀ u ∈ Set.Ioc (0 : ℝ) 1, |rUni u s s'| ≤ C_R) ∧
      (∀ s s' sl, ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1,
        |rPair u v s s' sl| ≤ C_R) := by rfl

/-- Nonnegativity of off-diagonal unilateral and pairwise transition rates on `(0, 1]`. -/
def IsNonnegRates {S : Type*} (rUni : ℝ → S → S → ℝ)
    (rPair : ℝ → ℝ → S → S → S → ℝ) : Prop :=
  (∀ s s', s ≠ s' → ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ rUni u s s') ∧
    (∀ s s' sl, s ≠ s' → ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ rPair u v s s' sl)

/-- Definitional equality for `IsNonnegRates`. -/
lemma isNonnegRates_def {S : Type*} (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) :
    IsNonnegRates rUni rPair = ((∀ s s', s ≠ s' → ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ rUni u s s') ∧
      (∀ s s' sl, s ≠ s' → ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1,
        0 ≤ rPair u v s s' sl)) := by rfl

/-- Equivalence characterization of `IsNonnegRates`. -/
@[simp, grind =]
theorem isNonnegRates_iff {S : Type*} (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) :
    IsNonnegRates rUni rPair ↔ (∀ s s', s ≠ s' → ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ rUni u s s') ∧
      (∀ s s' sl, s ≠ s' → ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1,
        0 ≤ rPair u v s s' sl) := by rfl

/-- Bounded, nonnegative, piecewise Lipschitz continuum transition rates on a partition `P_R`. -/
def IsPiecewiseLipschitzRates {S : Type*} {K_R : ℕ} (P_R : IocPartition K_R) (C_R L_R : ℝ)
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) : Prop :=
  0 ≤ C_R ∧ IsNonnegRates rUni rPair ∧
    (∀ s s', ∀ u ∈ Set.Ioc (0 : ℝ) 1, |rUni u s s'| ≤ C_R) ∧
    (∀ s s' sl, ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, |rPair u v s s' sl| ≤ C_R) ∧
    (∀ s s', IsPiecewiseLipschitz1D P_R L_R (fun u ↦ rUni u s s')) ∧
    (∀ s s' sl, IsPiecewiseLipschitzOn P_R L_R (fun u v ↦ rPair u v s s' sl))

/-- Definitional equality for `IsPiecewiseLipschitzRates`. -/
lemma isPiecewiseLipschitzRates_def {S : Type*} {K_R : ℕ} (P_R : IocPartition K_R) (C_R L_R : ℝ)
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) :
    IsPiecewiseLipschitzRates P_R C_R L_R rUni rPair = (0 ≤ C_R ∧ IsNonnegRates rUni rPair ∧
      (∀ s s', ∀ u ∈ Set.Ioc (0 : ℝ) 1, |rUni u s s'| ≤ C_R) ∧
      (∀ s s' sl, ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, |rPair u v s s' sl| ≤ C_R) ∧
      (∀ s s', IsPiecewiseLipschitz1D P_R L_R (fun u ↦ rUni u s s')) ∧
      (∀ s s' sl, IsPiecewiseLipschitzOn P_R L_R (fun u v ↦ rPair u v s s' sl))) := by rfl

/-- Equivalence characterization of `IsPiecewiseLipschitzRates`. -/
@[simp, grind =]
theorem isPiecewiseLipschitzRates_iff {S : Type*} {K_R : ℕ} (P_R : IocPartition K_R) (C_R L_R : ℝ)
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) :
    IsPiecewiseLipschitzRates P_R C_R L_R rUni rPair ↔ 0 ≤ C_R ∧ IsNonnegRates rUni rPair ∧
      (∀ s s', ∀ u ∈ Set.Ioc (0 : ℝ) 1, |rUni u s s'| ≤ C_R) ∧
      (∀ s s' sl, ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, |rPair u v s s' sl| ≤ C_R) ∧
      (∀ s s', IsPiecewiseLipschitz1D P_R L_R (fun u ↦ rUni u s s')) ∧
      (∀ s s' sl, IsPiecewiseLipschitzOn P_R L_R (fun u v ↦ rPair u v s s' sl)) := by rfl

private lemma aestronglyMeasurable_of_isPiecewiseLipschitz1D {K : ℕ} {P : IocPartition K} {L : ℝ}
    {g : ℝ → ℝ} (hg : IsPiecewiseLipschitz1D P L g) :
    AEStronglyMeasurable g unitIocMeasure := by
  rw [isPiecewiseLipschitz1D_def] at hg
  have hpiece : ∀ i : Fin (K + 1),
      AEStronglyMeasurable ((P.cell i).indicator g) unitIocMeasure := fun i ↦ by
    have hcont : ContinuousOn g (P.cell i) := Metric.continuousOn_iff.mpr fun u hu ε hε ↦
      ⟨ε / (L + 1), div_pos hε (by linarith [hg.1]), fun u' hu' hd ↦ by
        rw [Real.dist_eq] at hd ⊢
        calc |g u' - g u| ≤ L * |u' - u| := hg.2 i u' hu' u hu
          _ ≤ (L + 1) * |u' - u| := by gcongr; linarith
          _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hd (by linarith [hg.1])
          _ = ε := mul_div_cancel₀ ε (by linarith [hg.1])⟩
    exact (aestronglyMeasurable_indicator_iff (P.measurableSet_cell i)).mpr
      (hcont.aestronglyMeasurable (P.measurableSet_cell i))
  refine (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ hpiece i).congr
    (ae_unitIocMeasure_of_forall_mem_Ioc fun u hu ↦ ?_)
  rw [← P.iUnion_cell, Set.mem_iUnion] at hu; rcases hu with ⟨i, hi⟩; dsimp only
  rw [Finset.sum_eq_single i (fun j _ hji ↦ Set.indicator_of_notMem
    (fun hj ↦ Set.disjoint_left.mp (P.disjoint_cell hji) hj hi) g)
    (fun h ↦ absurd (Finset.mem_univ i) h), Set.indicator_of_mem hi g]

/-- Piecewise Lipschitz continuum rates automatically satisfy `IsBoundedRates`. -/
theorem IsPiecewiseLipschitzRates.isBoundedRates {S : Type*} {K_R : ℕ} {P_R : IocPartition K_R}
    {C_R L_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (h : IsPiecewiseLipschitzRates P_R C_R L_R rUni rPair) :
    IsBoundedRates C_R rUni rPair := by
  rw [isPiecewiseLipschitzRates_iff] at h
  exact ⟨h.1, fun s s' ↦ aestronglyMeasurable_of_isPiecewiseLipschitz1D (h.2.2.2.2.1 s s'),
    fun s s' sl ↦ (h.2.2.2.2.2 s s' sl).aestronglyMeasurable, h.2.2.1, h.2.2.2.1⟩

/-- Continuum unilateral transition intensity matrix at `u ∈ (0, 1]`. -/
def continuumUniMatrix {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (u : ℝ) (s s' : S) : ℝ :=
  if s' = s then -∑ st ∈ Finset.univ.erase s, rUni u s st else rUni u s' s

/-- Definitional equality for `continuumUniMatrix`. -/
lemma continuumUniMatrix_def {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (u : ℝ) :
    continuumUniMatrix rUni u = fun s s' ↦
      if s' = s then -∑ st ∈ Finset.univ.erase s, rUni u s st else rUni u s' s := by rfl

/-- Pointwise evaluation of `continuumUniMatrix`. -/
@[simp, grind =]
lemma continuumUniMatrix_apply {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (u : ℝ) (s s' : S) :
    continuumUniMatrix rUni u s s' =
      if s' = s then -∑ st ∈ Finset.univ.erase s, rUni u s st else rUni u s' s := by rfl

/-- Continuum pairwise transition intensity tensor on `(0, 1]²`. -/
def continuumPairMatrix {S : Type*} [Fintype S] [DecidableEq S]
    (rPair : ℝ → ℝ → S → S → S → ℝ) (u v : ℝ) (s s' sl : S) : ℝ :=
  if s' = s then -∑ st ∈ Finset.univ.erase s, rPair u v s st sl else rPair u v s' s sl

/-- Definitional equality for `continuumPairMatrix`. -/
lemma continuumPairMatrix_def {S : Type*} [Fintype S] [DecidableEq S]
    (rPair : ℝ → ℝ → S → S → S → ℝ) (u v : ℝ) :
    continuumPairMatrix rPair u v = fun s s' sl ↦
      if s' = s then -∑ st ∈ Finset.univ.erase s, rPair u v s st sl else rPair u v s' s sl := by
  rfl

/-- Pointwise evaluation of `continuumPairMatrix`. -/
@[simp, grind =]
lemma continuumPairMatrix_apply {S : Type*} [Fintype S] [DecidableEq S]
    (rPair : ℝ → ℝ → S → S → S → ℝ) (u v : ℝ) (s s' sl : S) :
    continuumPairMatrix rPair u v s s' sl =
      if s' = s then -∑ st ∈ Finset.univ.erase s, rPair u v s st sl else rPair u v s' s sl := by
  rfl

/-- Column sums of `continuumUniMatrix` vanish identically. -/
lemma sum_continuumUniMatrix_left {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (u : ℝ) (s' : S) :
    ∑ s : S, continuumUniMatrix rUni u s s' = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s')]
  simp only [continuumUniMatrix_apply, ↓reduceIte]
  rw [Finset.sum_congr rfl fun s hs ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hs), neg_add_cancel]

/-- Target-state sums of `continuumPairMatrix` vanish identically. -/
lemma sum_continuumPairMatrix_left {S : Type*} [Fintype S] [DecidableEq S]
    (rPair : ℝ → ℝ → S → S → S → ℝ) (u v : ℝ) (s' sl : S) :
    ∑ s : S, continuumPairMatrix rPair u v s s' sl = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s')]
  simp only [continuumPairMatrix_apply, ↓reduceIte]
  rw [Finset.sum_congr rfl fun s hs ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hs), neg_add_cancel]

private lemma abs_continuumUniMatrix_le {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) (s s' : S) :
    |continuumUniMatrix rUni u s s'| ≤
      if s' = s then ((Finset.univ.erase s).card : ℝ) * C_R else C_R := by
  simp only [continuumUniMatrix_apply]; split_ifs
  · rw [abs_neg]; exact (Finset.abs_sum_le_sum_abs _ _).trans <| by
      simpa only [nsmul_eq_mul] using
        Finset.sum_le_card_nsmul _ _ C_R fun st _ ↦ hR.2.2.2.1 s st u hu
  · exact hR.2.2.2.1 s' s u hu

private lemma abs_continuumPairMatrix_le {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) {u v : ℝ}
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) (hv : v ∈ Set.Ioc (0 : ℝ) 1) (s s' sl : S) :
    |continuumPairMatrix rPair u v s s' sl| ≤
      if s' = s then ((Finset.univ.erase s).card : ℝ) * C_R else C_R := by
  simp only [continuumPairMatrix_apply]; split_ifs
  · rw [abs_neg]; exact (Finset.abs_sum_le_sum_abs _ _).trans <| by
      simpa only [nsmul_eq_mul] using
        Finset.sum_le_card_nsmul _ _ C_R fun st _ ↦ hR.2.2.2.2 s st sl u hu v hv
  · exact hR.2.2.2.2 s' s sl u hu v hv

/-! ### 2. Continuous Linear and Bilinear Drift Operators on `GraphonStateL2 S` -/

private lemma memLp_mul_ae_bdd {m : ℝ → ℝ} (hm : AEStronglyMeasurable m unitIocMeasure) {M : ℝ}
    (hb : ∀ᵐ u ∂unitIocMeasure, |m u| ≤ M) (f : UnitIocL2) :
    MemLp (fun u ↦ m u * f u) 2 unitIocMeasure := by
  have hmeas : AEStronglyMeasurable (fun u ↦ m u * f u) unitIocMeasure :=
    hm.mul (Lp.aestronglyMeasurable f)
  rw [memLp_two_iff_integrable_sq hmeas]
  refine (((Lp.memLp f).integrable_sq).const_mul (M ^ 2)).mono' (hmeas.pow 2) ?_
  filter_upwards [hb] with u hmu
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
  exact mul_le_mul_of_nonneg_right
    ((sq_abs (m u)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hmu 2)) (sq_nonneg _)

private def mulAeCLM (m : ℝ → ℝ) (hm : AEStronglyMeasurable m unitIocMeasure) (M : ℝ)
    (hM : 0 ≤ M) (hb : ∀ᵐ u ∂unitIocMeasure, |m u| ≤ M) : UnitIocL2 →L[ℝ] UnitIocL2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_mul_ae_bdd hm hb f).toLp (fun u ↦ m u * f u)
      map_add' := fun f g ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_mul_ae_bdd hm hb (f + g)).coeFn_toLp,
          (memLp_mul_ae_bdd hm hb f).coeFn_toLp, (memLp_mul_ae_bdd hm hb g).coeFn_toLp,
          Lp.coeFn_add f g, Lp.coeFn_add ((memLp_mul_ae_bdd hm hb f).toLp _)
            ((memLp_mul_ae_bdd hm hb g).toLp _)] with u hfg hf hg ha1 ha2
        rw [hfg, ha1, Pi.add_apply, mul_add, ha2, Pi.add_apply, hf, hg]
      map_smul' := fun c f ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_mul_ae_bdd hm hb (c • f)).coeFn_toLp,
          (memLp_mul_ae_bdd hm hb f).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_mul_ae_bdd hm hb f).toLp _)] with u hcf hf hs1 hs2
        rw [RingHom.id_apply, hcf, hs1, Pi.smul_apply, smul_eq_mul, hs2, Pi.smul_apply,
          smul_eq_mul, hf, mul_left_comm] }
    M fun f ↦ by
      have hsq : ‖(memLp_mul_ae_bdd hm hb f).toLp (fun u ↦ m u * f u)‖ ^ 2 ≤ (M * ‖f‖) ^ 2 := by
        rw [norm_sq_unitIocL2, mul_pow, norm_sq_unitIocL2, ← integral_const_mul]
        refine integral_mono_ae ((Lp.memLp _).integrable_sq)
          (((Lp.memLp f).integrable_sq).const_mul (M ^ 2)) ?_
        filter_upwards [hb, (memLp_mul_ae_bdd hm hb f).coeFn_toLp] with u hmu hcoe
        rw [hcoe, mul_pow]
        exact mul_le_mul_of_nonneg_right
          ((sq_abs (m u)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hmu 2)) (sq_nonneg _)
      exact le_of_sq_le_sq hsq (mul_nonneg hM (norm_nonneg f))

private lemma coeFn_mulAeCLM (m : ℝ → ℝ) (hm : AEStronglyMeasurable m unitIocMeasure) (M : ℝ)
    (hM : 0 ≤ M) (hb : ∀ᵐ u ∂unitIocMeasure, |m u| ≤ M) (f : UnitIocL2) :
    (mulAeCLM m hm M hM hb f : ℝ → ℝ) =ᵐ[unitIocMeasure] fun u ↦ m u * f u :=
  (memLp_mul_ae_bdd hm hb f).coeFn_toLp

private def IsBoundedMeasurable1D (m : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable m unitIocMeasure ∧ ∃ C ≥ 0, ∀ u ∈ Set.Ioc (0 : ℝ) 1, |m u| ≤ C

private def mulBoundedCLM (m : ℝ → ℝ) : UnitIocL2 →L[ℝ] UnitIocL2 :=
  @dite _ (IsBoundedMeasurable1D m) (Classical.propDecidable _)
    (fun hm ↦ mulAeCLM m hm.1 (Classical.choose hm.2) (Classical.choose_spec hm.2).1
      (ae_unitIocMeasure_of_forall_mem_Ioc (Classical.choose_spec hm.2).2))
    (fun _ ↦ 0)

private lemma coeFn_mulBoundedCLM {m : ℝ → ℝ} (hm : IsBoundedMeasurable1D m) (f : UnitIocL2) :
    (mulBoundedCLM m f : ℝ → ℝ) =ᵐ[unitIocMeasure] fun u ↦ m u * f u := by
  have heq : mulBoundedCLM m = mulAeCLM m hm.1 (Classical.choose hm.2)
      (Classical.choose_spec hm.2).1
      (ae_unitIocMeasure_of_forall_mem_Ioc (Classical.choose_spec hm.2).2) := by
    unfold mulBoundedCLM; split_ifs; rfl
  rw [heq]; exact coeFn_mulAeCLM _ _ _ _ _ f

private lemma norm_mulBoundedCLM_apply_le {m : ℝ → ℝ} (hm : IsBoundedMeasurable1D m) {M : ℝ}
    (hM : 0 ≤ M) (hbdd : ∀ u ∈ Set.Ioc (0 : ℝ) 1, |m u| ≤ M) (f : UnitIocL2) :
    ‖mulBoundedCLM m f‖ ≤ M * ‖f‖ := by
  have hsq : ‖mulBoundedCLM m f‖ ^ 2 ≤ (M * ‖f‖) ^ 2 := by
    rw [norm_sq_unitIocL2, mul_pow, norm_sq_unitIocL2, ← integral_const_mul]
    refine integral_mono_ae ((Lp.memLp _).integrable_sq)
      (((Lp.memLp f).integrable_sq).const_mul (M ^ 2)) ?_
    filter_upwards [ae_mem_Ioc_unitIocMeasure, coeFn_mulBoundedCLM hm f] with u hu hcoe
    rw [hcoe, mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((sq_abs (m u)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hbdd u hu) 2)) (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg hM (norm_nonneg f))

private lemma ae_abs_kernelIntegralCLM_le {K : ℝ → ℝ → ℝ} (hK : IsBoundedKernelOnIoc K) {M : ℝ}
    (hM : 0 ≤ M) (hbdd : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, |K u v| ≤ M)
    (g : UnitIocL2) : ∀ᵐ u ∂unitIocMeasure, |kernelIntegralCLM K hK g u| ≤ M * ‖g‖ := by
  filter_upwards [ae_mem_Ioc_unitIocMeasure, coeFn_kernelIntegralCLM K hK g,
    ae_integrable_kernel_mul K hK g] with u hu hcoe hint
  rw [hcoe]
  calc |∫ v, K u v * g v ∂unitIocMeasure|
      ≤ ∫ v, |K u v * g v| ∂unitIocMeasure := abs_integral_le_integral_abs
    _ ≤ ∫ v, M * |g v| ∂unitIocMeasure := integral_mono_ae hint.abs
        ((integrable_unitIocL2 g).abs.const_mul M)
        (ae_unitIocMeasure_of_forall_mem_Ioc fun v hv ↦ by
          dsimp only; rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hbdd u hu v hv) (abs_nonneg _))
    _ = M * ∫ v, |g v| ∂unitIocMeasure := integral_const_mul M _
    _ ≤ M * ‖g‖ := mul_le_mul_of_nonneg_left (integral_abs_le_norm_unitIocL2 g) hM

private def quadKernelBilinOf (K : ℝ → ℝ → ℝ) (hK : IsBoundedKernelOnIoc K) :
    UnitIocL2 →L[ℝ] UnitIocL2 →L[ℝ] UnitIocL2 :=
  let C := Classical.choose hK.2
  have hC := Classical.choose_spec hK.2
  let mCLM (g : UnitIocL2) := mulAeCLM (kernelIntegralCLM K hK g)
    (Lp.aestronglyMeasurable _) (C * ‖g‖) (mul_nonneg hC.1 (norm_nonneg g))
    (ae_abs_kernelIntegralCLM_le hK hC.1 hC.2 g)
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun f g ↦ mCLM g f)
      (fun f₁ f₂ g ↦ map_add (mCLM g) f₁ f₂)
      (fun c f g ↦ map_smul (mCLM g) c f)
      (fun f g₁ g₂ ↦ by
        rw [Lp.ext_iff]
        filter_upwards [coeFn_mulAeCLM _ _ _ _ _ f, coeFn_mulAeCLM _ _ _ _ _ f,
          coeFn_mulAeCLM _ _ _ _ _ f,
          Lp.coeFn_add (kernelIntegralCLM K hK g₁) (kernelIntegralCLM K hK g₂),
          Lp.coeFn_add (mCLM g₁ f) (mCLM g₂ f)] with u h12 h1 h2 hk ha
        change (mCLM (g₁ + g₂) f : ℝ → ℝ) u = _ at h12 ⊢
        change (mCLM g₁ f : ℝ → ℝ) u = _ at h1
        change (mCLM g₂ f : ℝ → ℝ) u = _ at h2
        rw [h12, ha, Pi.add_apply, h1, h2, map_add, hk, Pi.add_apply, add_mul])
      (fun c f g ↦ by
        rw [Lp.ext_iff]
        filter_upwards [coeFn_mulAeCLM _ _ _ _ _ f, coeFn_mulAeCLM _ _ _ _ _ f,
          Lp.coeFn_smul c (kernelIntegralCLM K hK g),
          Lp.coeFn_smul c (mCLM g f)] with u hcg hg hk hs
        change (mCLM (c • g) f : ℝ → ℝ) u = _ at hcg ⊢
        change (mCLM g f : ℝ → ℝ) u = _ at hg
        rw [hcg, hs, Pi.smul_apply, smul_eq_mul, hg, map_smul, hk, Pi.smul_apply, smul_eq_mul]
        ring))
    C fun f g ↦ by
      calc ‖mCLM g f‖ ≤ ‖mCLM g‖ * ‖f‖ := (mCLM g).le_opNorm f
        _ ≤ (C * ‖g‖) * ‖f‖ :=
            mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _
              (mul_nonneg hC.1 (norm_nonneg g)) _) (norm_nonneg f)
        _ = C * ‖f‖ * ‖g‖ := by ring

private def quadKernelBilin (K : ℝ → ℝ → ℝ) : UnitIocL2 →L[ℝ] UnitIocL2 →L[ℝ] UnitIocL2 :=
  @dite _ (IsBoundedKernelOnIoc K) (Classical.propDecidable _)
    (fun hK ↦ quadKernelBilinOf K hK) (fun _ ↦ 0)

private lemma coeFn_quadKernelBilin_kernel {K : ℝ → ℝ → ℝ} (hK : IsBoundedKernelOnIoc K)
    (f g : UnitIocL2) : (quadKernelBilin K f g : ℝ → ℝ) =ᵐ[unitIocMeasure]
      fun u ↦ f u * kernelIntegralCLM K hK g u := by
  have heq : quadKernelBilin K = quadKernelBilinOf K hK := by
    unfold quadKernelBilin; split_ifs; rfl
  have happ : quadKernelBilinOf K hK f g =
      mulAeCLM (kernelIntegralCLM K hK g) (Lp.aestronglyMeasurable _)
        (Classical.choose hK.2 * ‖g‖) (mul_nonneg (Classical.choose_spec hK.2).1 (norm_nonneg g))
        (ae_abs_kernelIntegralCLM_le hK (Classical.choose_spec hK.2).1
          (Classical.choose_spec hK.2).2 g) f := rfl
  rw [heq, happ]
  exact (coeFn_mulAeCLM _ _ _ _ _ f).mono fun u hu ↦ by dsimp only at hu ⊢; rw [hu, mul_comm]

private lemma coeFn_quadKernelBilin {K : ℝ → ℝ → ℝ} (hK : IsBoundedKernelOnIoc K)
    (f g : UnitIocL2) : (quadKernelBilin K f g : ℝ → ℝ) =ᵐ[unitIocMeasure]
      fun u ↦ f u * ∫ v, K u v * g v ∂unitIocMeasure := by
  filter_upwards [coeFn_quadKernelBilin_kernel hK f g, coeFn_kernelIntegralCLM K hK g] with u h1 h2
  rw [h1, h2]

private lemma norm_quadKernelBilin_apply_le {K : ℝ → ℝ → ℝ} (hK : IsBoundedKernelOnIoc K) {M : ℝ}
    (hM : 0 ≤ M) (hbdd : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, |K u v| ≤ M)
    (f g : UnitIocL2) : ‖quadKernelBilin K f g‖ ≤ M * ‖f‖ * ‖g‖ := by
  have hsq : ‖quadKernelBilin K f g‖ ^ 2 ≤ (M * ‖f‖ * ‖g‖) ^ 2 := by
    rw [norm_sq_unitIocL2, show (M * ‖f‖ * ‖g‖) ^ 2 = ‖f‖ ^ 2 * (M * ‖g‖) ^ 2 by ring,
      norm_sq_unitIocL2, ← integral_mul_const]
    refine integral_mono_ae ((Lp.memLp _).integrable_sq)
      (((Lp.memLp f).integrable_sq).mul_const ((M * ‖g‖) ^ 2)) ?_
    filter_upwards [coeFn_quadKernelBilin_kernel hK f g,
      ae_abs_kernelIntegralCLM_le hK hM hbdd g] with u hcoe hgu
    rw [hcoe, mul_pow]
    exact mul_le_mul_of_nonneg_left
      ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hgu 2)) (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg hM (norm_nonneg f)) (norm_nonneg g))

private lemma norm_quadKernelBilin_apply_le_of_ae_abs {K : ℝ → ℝ → ℝ} (hK : IsBoundedKernelOnIoc K)
    {f : UnitIocL2} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ᵐ u ∂unitIocMeasure, |f u| ≤ B) (g : UnitIocL2) :
    ‖quadKernelBilin K f g‖ ≤ B * kernelL2OpNorm K * ‖g‖ := by
  have hsq : ‖quadKernelBilin K f g‖ ^ 2 ≤ (B * ‖kernelIntegralCLM K hK g‖) ^ 2 := by
    rw [norm_sq_unitIocL2, mul_pow, norm_sq_unitIocL2, ← integral_const_mul]
    refine integral_mono_ae ((Lp.memLp _).integrable_sq)
      (((Lp.memLp (kernelIntegralCLM K hK g)).integrable_sq).const_mul (B ^ 2)) ?_
    filter_upwards [coeFn_quadKernelBilin_kernel hK f g, hf] with u hcoe hfu
    rw [hcoe, mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hfu 2)) (sq_nonneg _)
  exact (le_of_sq_le_sq hsq (mul_nonneg hB (norm_nonneg _))).trans <|
    (mul_le_mul_of_nonneg_left (norm_kernelIntegralCLM_apply_le hK g) hB).trans_eq (by ring)

private lemma norm_coord_le_norm_graphonStateL2 {S : Type*} [Fintype S]
    (x : GraphonStateL2 S) (s : S) : ‖x s‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.single_le_sum (fun t _ ↦ sq_nonneg ‖x t‖) (Finset.mem_univ s)

private lemma norm_graphonStateL2_le_sum {S : Type*} [Fintype S] (x : GraphonStateL2 S) :
    ‖x‖ ≤ ∑ s : S, ‖x s‖ := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun s _ ↦ norm_nonneg (x s)

private def stateLiftCLM {S : Type*} [Fintype S] [DecidableEq S] (s : S) :
    UnitIocL2 →L[ℝ] GraphonStateL2 S :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ WithLp.toLp 2 (fun t ↦ if t = s then f else 0)
      map_add' := fun f g ↦ by ext t : 1; dsimp; split_ifs <;> simp
      map_smul' := fun c f ↦ by ext t : 1; dsimp; split_ifs <;> simp }
    1 fun f ↦ by
      refine le_of_sq_le_sq ?_ (mul_nonneg zero_le_one (norm_nonneg f))
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single s (fun t _ hts ↦ by simp [hts])
        (fun hs ↦ absurd (Finset.mem_univ s) hs)]
      simp

/-- Continuous linear unilateral drift operator on `GraphonStateL2 S`. -/
def graphonUniCLM {S : Type*} [Fintype S] [DecidableEq S] (rUni : ℝ → S → S → ℝ) :
    GraphonStateL2 S →L[ℝ] GraphonStateL2 S :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : S ↦ UnitIocL2)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun s ↦ ∑ s' : S,
      (mulBoundedCLM (fun u ↦ continuumUniMatrix rUni u s s')).comp
        (PiLp.proj 2 (fun _ : S ↦ UnitIocL2) s'))

private lemma graphonUniCLM_coord {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (x : GraphonStateL2 S) (s : S) :
    graphonUniCLM rUni x s =
      ∑ s' : S, mulBoundedCLM (fun u ↦ continuumUniMatrix rUni u s s') (x s') := by
  simp only [graphonUniCLM, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply, FunLike.coe_sum,
    Finset.sum_apply, PiLp.proj_apply]

/-- Continuous bilinear pairwise interaction operator on `GraphonStateL2 S` associated with
`rPair` and kernel `G`. -/
def graphonPairBilin {S : Type*} [Fintype S] [DecidableEq S]
    (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ) :
    GraphonStateL2 S →L[ℝ] GraphonStateL2 S →L[ℝ] GraphonStateL2 S :=
  ∑ s : S, ∑ s' : S, ∑ sl : S,
    ((ContinuousLinearMap.compL ℝ (GraphonStateL2 S) UnitIocL2 (GraphonStateL2 S)
        (stateLiftCLM s)).comp
      (((quadKernelBilin (fun u v ↦ continuumPairMatrix rPair u v s s' sl * G u v)).comp
        (PiLp.proj 2 (fun _ : S ↦ UnitIocL2) s')).flip.comp
        (PiLp.proj 2 (fun _ : S ↦ UnitIocL2) sl)).flip)

private lemma graphonPairBilin_coord {S : Type*} [Fintype S] [DecidableEq S]
    (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ) (x y : GraphonStateL2 S) (s : S) :
    graphonPairBilin rPair G x y s = ∑ s' : S, ∑ sl : S,
      quadKernelBilin (fun u v ↦ continuumPairMatrix rPair u v s s' sl * G u v)
        (x s') (y sl) := by
  have hproj : ∀ z : GraphonStateL2 S,
      z s = (PiLp.proj 2 (fun _ : S ↦ UnitIocL2) s : GraphonStateL2 S →L[ℝ] UnitIocL2) z :=
    fun _ ↦ rfl
  rw [hproj, graphonPairBilin]
  simp only [FunLike.coe_sum, Finset.sum_apply, map_sum, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, PiLp.proj_apply]
  rw [Finset.sum_eq_single s]
  · refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun sl _ ↦ ?_
    change (if s = s then _ else 0) = _; simp
  · intro t _ hts; refine Finset.sum_eq_zero fun s' _ ↦ Finset.sum_eq_zero fun sl _ ↦ ?_
    change (if s = t then _ else 0) = 0; simp [Ne.symm hts]
  · intro hs; exact absurd (Finset.mem_univ s) hs

private lemma isBoundedMeasurable1D_continuumUniMatrix {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) (s s' : S) :
    IsBoundedMeasurable1D (fun u ↦ continuumUniMatrix rUni u s s') := by
  have hC : 0 ≤ C_R := hR.1
  refine ⟨?_, (Fintype.card S : ℝ) * C_R + C_R, by positivity, fun u hu ↦ ?_⟩
  · have heq : (fun u ↦ continuumUniMatrix rUni u s s') =
        if s' = s then fun u ↦ -∑ st ∈ Finset.univ.erase s, rUni u s st
        else fun u ↦ rUni u s' s := by
      ext u; simp only [continuumUniMatrix_apply]; split_ifs <;> rfl
    rw [heq]; split_ifs
    · exact (Finset.aestronglyMeasurable_fun_sum _ fun st _ ↦ hR.2.1 s st).neg
    · exact hR.2.1 s' s
  · refine (abs_continuumUniMatrix_le hR hu s s').trans ?_
    have hcard : ((Finset.univ.erase s).card : ℝ) ≤ (Fintype.card S : ℝ) := by
      exact_mod_cast Finset.card_le_univ _
    split_ifs
    · linarith [mul_le_mul_of_nonneg_right hcard hC]
    · linarith [mul_nonneg (Nat.cast_nonneg (Fintype.card S)) hC]

private lemma isBoundedKernelOnIoc_continuumPairMatrix_mul {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) {G : ℝ → ℝ → ℝ} (hG : IsBoundedKernelOnIoc G)
    (s s' sl : S) :
    IsBoundedKernelOnIoc (fun u v ↦ continuumPairMatrix rPair u v s s' sl * G u v) := by
  have hC : 0 ≤ C_R := hR.1
  rcases (isBoundedKernelOnIoc_def G).mp hG with ⟨hGm, C_G, hCG, hGb⟩
  have hm : AEStronglyMeasurable
      (Function.uncurry (fun u v ↦ continuumPairMatrix rPair u v s s' sl))
      (unitIocMeasure.prod unitIocMeasure) := by
    have heq : Function.uncurry (fun u v ↦ continuumPairMatrix rPair u v s s' sl) =
        if s' = s then fun p : ℝ × ℝ ↦ -∑ st ∈ Finset.univ.erase s, rPair p.1 p.2 s st sl
        else Function.uncurry (fun u v ↦ rPair u v s' s sl) := by
      ext ⟨u, v⟩; simp only [Function.uncurry_apply_pair, continuumPairMatrix_apply]
      split_ifs <;> rfl
    rw [heq]; split_ifs
    · exact (Finset.aestronglyMeasurable_fun_sum _ fun st _ ↦ hR.2.2.1 s st sl).neg
    · exact hR.2.2.1 s' s sl
  refine ⟨hm.mul hGm, ((Fintype.card S : ℝ) * C_R + C_R) * C_G, by positivity, fun u hu v hv ↦ ?_⟩
  rw [abs_mul]; refine mul_le_mul ?_ (hGb u hu v hv) (abs_nonneg _) (by positivity)
  refine (abs_continuumPairMatrix_le hR hu hv s s' sl).trans ?_
  have hcard : ((Finset.univ.erase s).card : ℝ) ≤ (Fintype.card S : ℝ) := by
    exact_mod_cast Finset.card_le_univ _
  split_ifs
  · linarith [mul_le_mul_of_nonneg_right hcard hC]
  · linarith [mul_nonneg (Nat.cast_nonneg (Fintype.card S)) hC]

private lemma coeFn_sum_unitIocL2 {ι : Type*} (I : Finset ι) (f : ι → UnitIocL2) :
    ((∑ i ∈ I, f i : UnitIocL2) : ℝ → ℝ) =ᵐ[unitIocMeasure] fun u ↦ ∑ i ∈ I, f i u := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    exact (Lp.coeFn_zero ℝ 2 unitIocMeasure).mono fun u hu ↦ by
      simpa only [Finset.sum_empty, Pi.zero_apply] using hu
  | @insert a I ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ I, f i), ih] with u hadd hsum
    rw [hadd, Pi.add_apply, hsum, Finset.sum_insert ha]

/-- Almost everywhere pointwise formula for `graphonUniCLM rUni x s`. -/
theorem coeFn_graphonUniCLM {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) (x : GraphonStateL2 S) (s : S) :
    (graphonUniCLM rUni x s : ℝ → ℝ) =ᵐ[unitIocMeasure]
      fun u ↦ ∑ s' : S, continuumUniMatrix rUni u s s' * x s' u := by
  rw [graphonUniCLM_coord]
  filter_upwards [coeFn_sum_unitIocL2 Finset.univ
      (fun s' : S ↦ mulBoundedCLM (fun u ↦ continuumUniMatrix rUni u s s') (x s')),
    ae_all_iff.mpr fun s' ↦ coeFn_mulBoundedCLM
      (isBoundedMeasurable1D_continuumUniMatrix hR s s') (x s')] with u hsum hpt
  rw [hsum]; exact Finset.sum_congr rfl fun s' _ ↦ hpt s'

/-- Almost everywhere pointwise formula for `graphonPairBilin rPair G x y s`. -/
theorem coeFn_graphonPairBilin {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) {G : ℝ → ℝ → ℝ} (hG : IsBoundedKernelOnIoc G)
    (x y : GraphonStateL2 S) (s : S) :
    (graphonPairBilin rPair G x y s : ℝ → ℝ) =ᵐ[unitIocMeasure]
      fun u ↦ ∑ s' : S, x s' u * ∫ v,
        (∑ sl : S, continuumPairMatrix rPair u v s s' sl * G u v * y sl v) ∂unitIocMeasure := by
  rw [graphonPairBilin_coord]
  have hK := fun s' sl ↦ isBoundedKernelOnIoc_continuumPairMatrix_mul hR hG s s' sl
  filter_upwards [coeFn_sum_unitIocL2 Finset.univ (fun s' : S ↦ ∑ sl : S,
      quadKernelBilin (fun u v ↦ continuumPairMatrix rPair u v s s' sl * G u v) (x s') (y sl)),
    ae_all_iff.mpr fun s' ↦ coeFn_sum_unitIocL2 Finset.univ
      (fun sl : S ↦ quadKernelBilin (fun u v ↦ continuumPairMatrix rPair u v s s' sl * G u v)
        (x s') (y sl)),
    ae_all_iff.mpr fun s' ↦ ae_all_iff.mpr fun sl ↦ coeFn_quadKernelBilin (hK s' sl) (x s') (y sl),
    ae_all_iff.mpr fun s' ↦ ae_all_iff.mpr fun sl ↦
      ae_integrable_kernel_mul _ (hK s' sl) (y sl)] with u ho hi hp hit
  rw [ho]; refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [hi s', Finset.sum_congr rfl fun sl _ ↦ hp s' sl, ← Finset.mul_sum,
    ← integral_finsetSum Finset.univ fun sl _ ↦ hit s' sl]

/-- Continuum graphon mean-field drift `F^G(x)` on `GraphonStateL2 S`, defined as the sum of the
linear unilateral operator `graphonUniCLM` and the quadratic pairwise operator
`graphonPairBilin`. -/
def graphonDrift {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    (x : GraphonStateL2 S) : GraphonStateL2 S :=
  graphonUniCLM rUni x + graphonPairBilin rPair G x x

/-- Definitional equality for `graphonDrift`. -/
lemma graphonDrift_def {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ) :
    graphonDrift rUni rPair G =
      fun x ↦ graphonUniCLM rUni x + graphonPairBilin rPair G x x := by rfl

/-- Evaluation of `graphonDrift` as linear plus quadratic terms. -/
@[simp, grind =]
lemma graphonDrift_apply {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    (x : GraphonStateL2 S) :
    graphonDrift rUni rPair G x = graphonUniCLM rUni x + graphonPairBilin rPair G x x := by rfl

/-- Almost everywhere pointwise formula for the graphon mean-field drift `graphonDrift`. -/
theorem coeFn_graphonDrift {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) {G : ℝ → ℝ → ℝ} (hG : IsBoundedKernelOnIoc G)
    (x : GraphonStateL2 S) (s : S) :
    (graphonDrift rUni rPair G x s : ℝ → ℝ) =ᵐ[unitIocMeasure]
      fun u ↦ ∑ s' : S, continuumUniMatrix rUni u s s' * x s' u +
        ∑ s' : S, x s' u * ∫ v,
          (∑ sl : S, continuumPairMatrix rPair u v s s' sl * G u v * x sl v) ∂unitIocMeasure := by
  have hadd : graphonDrift rUni rPair G x s =
      graphonUniCLM rUni x s + graphonPairBilin rPair G x x s := by simp [graphonDrift_apply]
  rw [hadd]
  filter_upwards [Lp.coeFn_add (graphonUniCLM rUni x s) (graphonPairBilin rPair G x x s),
    coeFn_graphonUniCLM hR x s, coeFn_graphonPairBilin hR hG x x s] with u ha hu hp
  rw [ha, Pi.add_apply, hu, hp]

/-! ### 3. Local Lipschitz Continuity and Fréchet Derivative of `graphonDrift` -/

private lemma sum_sq_matrix_bound {S : Type*} [Fintype S] [DecidableEq S] {C_R : ℝ}
    (_hC : 0 ≤ C_R) (s : S) :
    ∑ s' : S, (if s' = s then ((Finset.univ.erase s).card : ℝ) * C_R else C_R) ^ 2 ≤
      C_R ^ 2 * (Fintype.card S : ℝ) ^ 2 := by
  have hcard_er : ((Finset.univ.erase s).card : ℝ) + 1 = (Fintype.card S : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one (Finset.mem_univ s)
  have hle_er : ((Finset.univ.erase s).card : ℝ) ≤ (Fintype.card S : ℝ) := by linarith
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  simp only [↓reduceIte]
  have hrest : ∑ s' ∈ Finset.univ.erase s,
      (if s' = s then ((Finset.univ.erase s).card : ℝ) * C_R else C_R) ^ 2 =
      ((Finset.univ.erase s).card : ℝ) * C_R ^ 2 := by
    rw [Finset.sum_congr rfl fun s' hs' ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hs')],
      Finset.sum_const, nsmul_eq_mul]
  rw [hrest]
  have halg : (((Finset.univ.erase s).card : ℝ) * C_R) ^ 2 +
      ((Finset.univ.erase s).card : ℝ) * C_R ^ 2 =
      C_R ^ 2 * ((Finset.univ.erase s).card : ℝ) * (((Finset.univ.erase s).card : ℝ) + 1) := by ring
  rw [halg, hcard_er]
  calc C_R ^ 2 * ((Finset.univ.erase s).card : ℝ) * (Fintype.card S : ℝ)
      ≤ C_R ^ 2 * (Fintype.card S : ℝ) * (Fintype.card S : ℝ) := by gcongr
    _ = C_R ^ 2 * (Fintype.card S : ℝ) ^ 2 := by ring

private lemma norm_graphonUniCLM_apply_le {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) (z : GraphonStateL2 S) :
    ‖graphonUniCLM rUni z‖ ≤ C_R * (Fintype.card S : ℝ) ^ 2 * ‖z‖ := by
  have hC : 0 ≤ C_R := hR.1
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  have hcoord : ∀ s : S, ‖graphonUniCLM rUni z s‖ ^ 2 ≤
      C_R ^ 2 * (Fintype.card S : ℝ) ^ 2 * ‖z‖ ^ 2 := fun s ↦ by
    rw [graphonUniCLM_coord]
    have hterm : ∀ s' : S,
        ‖mulBoundedCLM (fun u ↦ continuumUniMatrix rUni u s s') (z s')‖ ≤
        (if s' = s then ((Finset.univ.erase s).card : ℝ) * C_R else C_R) * ‖z s'‖ := fun s' ↦
      norm_mulBoundedCLM_apply_le (isBoundedMeasurable1D_continuumUniMatrix hR s s')
        (by split_ifs <;> positivity) (fun u hu ↦ abs_continuumUniMatrix_le hR hu s s') (z s')
    calc ‖∑ s' : S, mulBoundedCLM (fun u ↦ continuumUniMatrix rUni u s s') (z s')‖ ^ 2
        ≤ (∑ s' : S, (if s' = s then ((Finset.univ.erase s).card : ℝ) * C_R else C_R) *
            ‖z s'‖) ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
              (Finset.sum_le_sum fun s' _ ↦ hterm s') 2)
      _ ≤ (∑ s' : S, (if s' = s then ((Finset.univ.erase s).card : ℝ) * C_R else C_R) ^ 2) *
            (∑ s' : S, ‖z s'‖ ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ ≤ C_R ^ 2 * (Fintype.card S : ℝ) ^ 2 * ‖z‖ ^ 2 := by
          rw [← PiLp.norm_sq_eq_of_L2]
          exact mul_le_mul_of_nonneg_right (sum_sq_matrix_bound hC s) (sq_nonneg _)
  have hpow : (Fintype.card S : ℝ) ^ 3 ≤ (Fintype.card S : ℝ) ^ 4 := by
    rcases Nat.eq_zero_or_pos (Fintype.card S) with h0 | hpos
    · simp [h0]
    · have hc1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hpos
      have hc3 : (0 : ℝ) ≤ (Fintype.card S : ℝ) ^ 3 := by positivity
      nlinarith
  calc ∑ s : S, ‖graphonUniCLM rUni z s‖ ^ 2
      ≤ ∑ _s : S, (C_R ^ 2 * (Fintype.card S : ℝ) ^ 2 * ‖z‖ ^ 2) :=
        Finset.sum_le_sum fun s _ ↦ hcoord s
    _ = C_R ^ 2 * (Fintype.card S : ℝ) ^ 3 * ‖z‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ (C_R * (Fintype.card S : ℝ) ^ 2 * ‖z‖) ^ 2 := by
        have hnn : 0 ≤ C_R ^ 2 * ‖z‖ ^ 2 := by positivity
        nlinarith

private lemma norm_graphonPairBilin_apply_le {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    (z y : GraphonStateL2 S) :
    ‖graphonPairBilin rPair G z y‖ ≤ C_R * (Fintype.card S : ℝ) ^ 2 * ‖z‖ * ‖y‖ := by
  have hC : 0 ≤ C_R := hR.1
  have hGb := hG.isBoundedKernelOnIoc
  have hG1 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, |G u v| ≤ 1 := fun u hu v hv ↦ by
    have hmem := ((isWeightGraphon_def G).mp hG).2 u hu v hv
    exact abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
  have hsum_y : (∑ sl : S, ‖y sl‖) ^ 2 ≤ (Fintype.card S : ℝ) * ‖y‖ ^ 2 := by
    calc (∑ sl : S, ‖y sl‖) ^ 2 = (∑ sl : S, ‖y sl‖ * 1) ^ 2 := by simp_rw [mul_one]
      _ ≤ (∑ sl : S, ‖y sl‖ ^ 2) * (∑ _sl : S, (1 : ℝ) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun sl ↦ ‖y sl‖) (fun _ ↦ 1)
      _ = (Fintype.card S : ℝ) * ‖y‖ ^ 2 := by simp [PiLp.norm_sq_eq_of_L2, mul_comm]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  have hcoord : ∀ s : S, ‖graphonPairBilin rPair G z y s‖ ^ 2 ≤
      C_R ^ 2 * (Fintype.card S : ℝ) ^ 3 * ‖z‖ ^ 2 * ‖y‖ ^ 2 := fun s ↦ by
    rw [graphonPairBilin_coord]
    have hterm : ∀ s' : S, ‖∑ sl : S, quadKernelBilin
        (fun u v ↦ continuumPairMatrix rPair u v s s' sl * G u v) (z s') (y sl)‖ ≤
        ((if s' = s then ((Finset.univ.erase s).card : ℝ) * C_R else C_R) *
          ∑ sl : S, ‖y sl‖) * ‖z s'‖ := fun s' ↦ by
      set M_s : ℝ := if s' = s then ((Finset.univ.erase s).card : ℝ) * C_R else C_R
      have hMs : 0 ≤ M_s := by dsimp [M_s]; split_ifs <;> positivity
      calc ‖∑ sl : S, quadKernelBilin
            (fun u v ↦ continuumPairMatrix rPair u v s s' sl * G u v) (z s') (y sl)‖
          ≤ ∑ sl : S, M_s * ‖z s'‖ * ‖y sl‖ := (norm_sum_le _ _).trans <| Finset.sum_le_sum
            fun sl _ ↦ norm_quadKernelBilin_apply_le
              (isBoundedKernelOnIoc_continuumPairMatrix_mul hR hGb s s' sl) hMs
              (fun u hu v hv ↦ by
                rw [abs_mul]; exact (mul_le_mul (abs_continuumPairMatrix_le hR hu hv s s' sl)
                  (hG1 u hu v hv) (abs_nonneg _) hMs).trans_eq (mul_one M_s)) (z s') (y sl)
        _ = (M_s * ∑ sl : S, ‖y sl‖) * ‖z s'‖ := by rw [← Finset.mul_sum]; ring
    calc ‖∑ s' : S, ∑ sl : S, quadKernelBilin
          (fun u v ↦ continuumPairMatrix rPair u v s s' sl * G u v) (z s') (y sl)‖ ^ 2
        ≤ (∑ s' : S, ((if s' = s then ((Finset.univ.erase s).card : ℝ) * C_R else C_R) *
            ∑ sl : S, ‖y sl‖) ^ 2) * (∑ s' : S, ‖z s'‖ ^ 2) :=
          ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
              (Finset.sum_le_sum fun s' _ ↦ hterm s') 2)).trans
            (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
      _ = (∑ s' : S, (if s' = s then ((Finset.univ.erase s).card : ℝ) * C_R else C_R) ^ 2) *
            (∑ sl : S, ‖y sl‖) ^ 2 * ‖z‖ ^ 2 := by
          simp_rw [mul_pow]; rw [← Finset.sum_mul, ← PiLp.norm_sq_eq_of_L2]
      _ ≤ (C_R ^ 2 * (Fintype.card S : ℝ) ^ 2) * ((Fintype.card S : ℝ) * ‖y‖ ^ 2) * ‖z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (sum_sq_matrix_bound hC s) hsum_y (sq_nonneg _) (by positivity))
            (sq_nonneg _)
      _ = C_R ^ 2 * (Fintype.card S : ℝ) ^ 3 * ‖z‖ ^ 2 * ‖y‖ ^ 2 := by ring
  calc ∑ s : S, ‖graphonPairBilin rPair G z y s‖ ^ 2
      ≤ ∑ _s : S, (C_R ^ 2 * (Fintype.card S : ℝ) ^ 3 * ‖z‖ ^ 2 * ‖y‖ ^ 2) :=
        Finset.sum_le_sum fun s _ ↦ hcoord s
    _ = (C_R * (Fintype.card S : ℝ) ^ 2 * ‖z‖ * ‖y‖) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private lemma norm_graphonPairBilin_right_opNorm_le {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    {x : GraphonStateL2 S} (hx : ∀ s : S, ∀ᵐ u ∂unitIocMeasure, |x s u| ≤ 1)
    (z : GraphonStateL2 S) :
    ‖graphonPairBilin rPair G x z‖ ≤
      2 * C_R * (Fintype.card S : ℝ) ^ 3 * kernelL2OpNorm G * ‖z‖ := by
  have hC : 0 ≤ C_R := hR.1
  have hGb := hG.isBoundedKernelOnIoc
  have hG_nn : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ G u v :=
    fun u hu v hv ↦ (((isWeightGraphon_def G).mp hG).2 u hu v hv).1
  have hcard : ∀ s : S, ((Finset.univ.erase s).card : ℝ) ≤ (Fintype.card S : ℝ) := fun _ ↦ by
    exact_mod_cast Finset.card_le_univ _
  refine (norm_graphonStateL2_le_sum _).trans ?_
  have hcoord : ∀ s : S, ‖graphonPairBilin rPair G x z s‖ ≤
      2 * C_R * (Fintype.card S : ℝ) ^ 2 * kernelL2OpNorm G * ‖z‖ := fun s ↦ by
    rw [graphonPairBilin_coord]
    have hterm : ∀ s' sl : S,
        ‖quadKernelBilin (fun u v ↦ continuumPairMatrix rPair u v s s' sl * G u v)
          (x s') (z sl)‖ ≤
        (if s' = s then C_R * (Fintype.card S : ℝ) else C_R) * kernelL2OpNorm G * ‖z‖ :=
      fun s' sl ↦ by
        set M_s : ℝ := if s' = s then C_R * (Fintype.card S : ℝ) else C_R
        have hMs : 0 ≤ M_s := by dsimp [M_s]; split_ifs <;> positivity
        have hK := isBoundedKernelOnIoc_continuumPairMatrix_mul hR hGb s s' sl
        have hop : kernelL2OpNorm (fun u v ↦ continuumPairMatrix rPair u v s s' sl * G u v) ≤
            M_s * kernelL2OpNorm G :=
          kernelL2OpNorm_le_mul_of_nonneg hK hGb hG_nn hMs fun u hu v hv ↦ by
            rw [abs_mul, abs_of_nonneg (hG_nn u hu v hv)]
            refine mul_le_mul_of_nonneg_right ((abs_continuumPairMatrix_le hR hu hv s s' sl).trans
              ?_) (hG_nn u hu v hv)
            dsimp [M_s]; split_ifs
            · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hcard s) hC
            · exact le_rfl
        calc ‖quadKernelBilin (fun u v ↦ continuumPairMatrix rPair u v s s' sl * G u v)
              (x s') (z sl)‖
            ≤ 1 * kernelL2OpNorm (fun u v ↦ continuumPairMatrix rPair u v s s' sl * G u v) *
                ‖z sl‖ :=
              norm_quadKernelBilin_apply_le_of_ae_abs hK zero_le_one (hx s') (z sl)
          _ ≤ 1 * (M_s * kernelL2OpNorm G) * ‖z‖ :=
              mul_le_mul (by linarith) (norm_coord_le_norm_graphonStateL2 z sl) (norm_nonneg _)
                (mul_nonneg zero_le_one (mul_nonneg hMs (kernelL2OpNorm_nonneg G)))
          _ = M_s * kernelL2OpNorm G * ‖z‖ := by ring
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
    have hdiag : ‖∑ sl : S, quadKernelBilin
        (fun u v ↦ continuumPairMatrix rPair u v s s sl * G u v) (x s) (z sl)‖ ≤
        C_R * (Fintype.card S : ℝ) ^ 2 * kernelL2OpNorm G * ‖z‖ :=
      (norm_sum_le _ _).trans <|
        (Finset.sum_le_card_nsmul _ _ (C_R * (Fintype.card S : ℝ) * kernelL2OpNorm G * ‖z‖)
          fun sl _ ↦ by simpa only [↓reduceIte] using hterm s sl).trans
          (by rw [Finset.card_univ, nsmul_eq_mul]; ring_nf; exact le_rfl)
    have hoff : ∑ s' ∈ Finset.univ.erase s, ‖∑ sl : S, quadKernelBilin
        (fun u v ↦ continuumPairMatrix rPair u v s s' sl * G u v) (x s') (z sl)‖ ≤
        C_R * (Fintype.card S : ℝ) ^ 2 * kernelL2OpNorm G * ‖z‖ := by
      refine (Finset.sum_le_card_nsmul _ _ (C_R * (Fintype.card S : ℝ) * kernelL2OpNorm G * ‖z‖)
        fun s' hs' ↦ ?_).trans ?_
      · exact (norm_sum_le _ _).trans <|
          (Finset.sum_le_card_nsmul _ _ (C_R * kernelL2OpNorm G * ‖z‖) fun sl _ ↦ by
            simpa only [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hs')] using
              hterm s' sl).trans (by rw [Finset.card_univ, nsmul_eq_mul]; ring_nf; exact le_rfl)
      · rw [nsmul_eq_mul]
        have hnn : 0 ≤ C_R * (Fintype.card S : ℝ) * kernelL2OpNorm G * ‖z‖ := by
          have := kernelL2OpNorm_nonneg G; positivity
        nlinarith [hcard s]
    linarith
  calc ∑ s : S, ‖graphonPairBilin rPair G x z s‖
      ≤ ∑ _s : S, (2 * C_R * (Fintype.card S : ℝ) ^ 2 * kernelL2OpNorm G * ‖z‖) :=
        Finset.sum_le_sum fun s _ ↦ hcoord s
    _ = 2 * C_R * (Fintype.card S : ℝ) ^ 3 * kernelL2OpNorm G * ‖z‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Lipschitz constant `2 (C_R |S|² + 2 C_R |S|³ ‖|G‖|)` for the graphon mean-field drift on the
unit ball with a.e. bounded states. -/
def driftLipschitzConst (S : Type*) [Fintype S] (C_R : ℝ) (G : ℝ → ℝ → ℝ) : ℝ :=
  2 * (C_R * (Fintype.card S : ℝ) ^ 2 + 2 * C_R * (Fintype.card S : ℝ) ^ 3 * kernelL2OpNorm G)

/-- Definitional equality for `driftLipschitzConst`. -/
lemma driftLipschitzConst_def (S : Type*) [Fintype S] (C_R : ℝ) (G : ℝ → ℝ → ℝ) :
    driftLipschitzConst S C_R G =
      2 * (C_R * (Fintype.card S : ℝ) ^ 2 +
        2 * C_R * (Fintype.card S : ℝ) ^ 3 * kernelL2OpNorm G) := by rfl

/-- Local `L²` Lipschitz continuity of `graphonDrift` with respect to `kernelL2OpNorm G`. -/
theorem drift_lipschitz {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    {x y : GraphonStateL2 S} (hy : ‖y‖ ≤ 1)
    (hx : ∀ s : S, ∀ᵐ u ∂unitIocMeasure, |x s u| ≤ 1) :
    ‖graphonDrift rUni rPair G x - graphonDrift rUni rPair G y‖ ≤
      2 * (C_R * (Fintype.card S : ℝ) ^ 2 +
        2 * C_R * (Fintype.card S : ℝ) ^ 3 * kernelL2OpNorm G) * ‖x - y‖ := by
  have hC : 0 ≤ C_R := hR.1
  have hsplit : graphonDrift rUni rPair G x - graphonDrift rUni rPair G y =
      graphonUniCLM rUni (x - y) + graphonPairBilin rPair G x (x - y) +
        graphonPairBilin rPair G (x - y) y := by
    simp only [graphonDrift_apply, map_sub, FunLike.coe_sub, Pi.sub_apply]; abel
  rw [hsplit]
  have h1 := norm_graphonUniCLM_apply_le hR (x - y)
  have h2 := norm_graphonPairBilin_right_opNorm_le hR hG hx (x - y)
  have h3 : ‖graphonPairBilin rPair G (x - y) y‖ ≤ C_R * (Fintype.card S : ℝ) ^ 2 * ‖x - y‖ :=
    (norm_graphonPairBilin_apply_le hR hG (x - y) y).trans
      ((mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq (mul_one _))
  have htri : ‖graphonUniCLM rUni (x - y) + graphonPairBilin rPair G x (x - y) +
      graphonPairBilin rPair G (x - y) y‖ ≤
      ‖graphonUniCLM rUni (x - y)‖ + ‖graphonPairBilin rPair G x (x - y)‖ +
        ‖graphonPairBilin rPair G (x - y) y‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hextra : 0 ≤ 2 * C_R * (Fintype.card S : ℝ) ^ 3 * kernelL2OpNorm G * ‖x - y‖ := by
    have := kernelL2OpNorm_nonneg G; positivity
  linarith

/-- Continuous linear Fréchet derivative operator `D_x F^G(x)` of `graphonDrift` at `x`. -/
def graphonDriftDerivCLM {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    (x : GraphonStateL2 S) : GraphonStateL2 S →L[ℝ] GraphonStateL2 S :=
  graphonUniCLM rUni + (graphonPairBilin rPair G).flip x + graphonPairBilin rPair G x

/-- Definitional equality for `graphonDriftDerivCLM`. -/
lemma graphonDriftDerivCLM_def {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    (x : GraphonStateL2 S) :
    graphonDriftDerivCLM rUni rPair G x =
      graphonUniCLM rUni + (graphonPairBilin rPair G).flip x + graphonPairBilin rPair G x := by rfl

/-- Action of `graphonDriftDerivCLM` on a direction `h : GraphonStateL2 S`. -/
@[simp, grind =]
lemma graphonDriftDerivCLM_apply {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    (x h : GraphonStateL2 S) :
    graphonDriftDerivCLM rUni rPair G x h =
      graphonUniCLM rUni h + graphonPairBilin rPair G h x + graphonPairBilin rPair G x h := by rfl

/-- `graphonDrift` is infinitely smooth (`C^∞`, and `ContDiff ℝ n` for all `n`) on the entire
Hilbert space `GraphonStateL2 S`. -/
theorem contDiff_graphonDrift {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (graphonDrift rUni rPair G) :=
  (graphonUniCLM rUni).contDiff.add
    (((graphonPairBilin rPair G).isBoundedBilinearMap.contDiff).comp
      (contDiff_id.prodMk contDiff_id))

/-- Exact Fréchet derivative of `graphonDrift` at any `x : GraphonStateL2 S`. -/
theorem hasFDerivAt_graphonDrift {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    (x : GraphonStateL2 S) :
    HasFDerivAt (graphonDrift rUni rPair G) (graphonDriftDerivCLM rUni rPair G x) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set B := graphonPairBilin rPair G
  have hB1 : 0 < ‖B‖ + 1 := by positivity
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds x (div_pos hc hB1)) fun y hy ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hrem : graphonDrift rUni rPair G y - graphonDrift rUni rPair G x -
      graphonDriftDerivCLM rUni rPair G x (y - x) = B (y - x) (y - x) := by
    simp only [graphonDrift_apply, graphonDriftDerivCLM_apply, map_sub, FunLike.coe_sub,
      Pi.sub_apply]; abel
  rw [hrem]
  calc ‖B (y - x) (y - x)‖ ≤ ‖B‖ * ‖y - x‖ * ‖y - x‖ := B.le_opNorm₂ _ _
    _ ≤ (‖B‖ + 1) * ‖y - x‖ * ‖y - x‖ := by gcongr; linarith
    _ ≤ (‖B‖ + 1) * (c / (‖B‖ + 1)) * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy.le hB1.le) (norm_nonneg _)
    _ = c * ‖y - x‖ := by rw [mul_div_cancel₀ c hB1.ne']

/-- The Fréchet derivative `fderiv ℝ (graphonDrift rUni rPair G) x` equals
`graphonDriftDerivCLM rUni rPair G x`. -/
@[simp, grind =]
theorem fderiv_graphonDrift {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    (x : GraphonStateL2 S) :
    fderiv ℝ (graphonDrift rUni rPair G) x = graphonDriftDerivCLM rUni rPair G x :=
  (hasFDerivAt_graphonDrift rUni rPair G x).fderiv

/-- Almost everywhere pointwise directional derivative formula for `graphonDrift`. -/
theorem coeFn_graphonDriftDerivCLM {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) {G : ℝ → ℝ → ℝ} (hG : IsBoundedKernelOnIoc G)
    (x h : GraphonStateL2 S) (s : S) :
    (graphonDriftDerivCLM rUni rPair G x h s : ℝ → ℝ) =ᵐ[unitIocMeasure]
      fun u ↦ ∑ s' : S, continuumUniMatrix rUni u s s' * h s' u +
        ∑ s' : S, h s' u * ∫ v,
          (∑ sl : S, continuumPairMatrix rPair u v s s' sl * G u v * x sl v) ∂unitIocMeasure +
        ∑ s' : S, x s' u * ∫ v,
          (∑ sl : S, continuumPairMatrix rPair u v s s' sl * G u v * h sl v) ∂unitIocMeasure := by
  have hadd : graphonDriftDerivCLM rUni rPair G x h s =
      (graphonUniCLM rUni h s + graphonPairBilin rPair G h x s) +
        graphonPairBilin rPair G x h s := by simp [graphonDriftDerivCLM_apply]
  rw [hadd]
  filter_upwards [Lp.coeFn_add (graphonUniCLM rUni h s + graphonPairBilin rPair G h x s)
      (graphonPairBilin rPair G x h s),
    Lp.coeFn_add (graphonUniCLM rUni h s) (graphonPairBilin rPair G h x s),
    coeFn_graphonUniCLM hR h s, coeFn_graphonPairBilin hR hG h x s,
    coeFn_graphonPairBilin hR hG x h s] with u ha1 ha2 hu hp1 hp2
  rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hu, hp1, hp2]

/-- Global Lipschitz continuity of the Fréchet derivative of `graphonDrift` on
`GraphonStateL2 S`. -/
theorem norm_fderiv_graphonDrift_sub_le_opNorm {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    (x y : GraphonStateL2 S) :
    ‖fderiv ℝ (graphonDrift rUni rPair G) x - fderiv ℝ (graphonDrift rUni rPair G) y‖ ≤
      2 * ‖graphonPairBilin rPair G‖ * ‖x - y‖ := by
  rw [fderiv_graphonDrift, fderiv_graphonDrift]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) (norm_nonneg _)) fun h ↦ ?_
  have hdiff : (graphonDriftDerivCLM rUni rPair G x - graphonDriftDerivCLM rUni rPair G y) h =
      graphonPairBilin rPair G h (x - y) + graphonPairBilin rPair G (x - y) h := by
    simp only [FunLike.coe_sub, Pi.sub_apply, graphonDriftDerivCLM_apply, map_sub]; abel
  rw [hdiff]
  have hb1 := (graphonPairBilin rPair G).le_opNorm₂ h (x - y)
  have hb2 := (graphonPairBilin rPair G).le_opNorm₂ (x - y) h
  linarith [norm_add_le (graphonPairBilin rPair G h (x - y)) (graphonPairBilin rPair G (x - y) h)]

/-- Explicit Lipschitz bound on `fderiv ℝ (graphonDrift rUni rPair G)` under `IsBoundedRates` and
`IsWeightGraphon`. -/
theorem norm_fderiv_graphonDrift_sub_le {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    (x y : GraphonStateL2 S) :
    ‖fderiv ℝ (graphonDrift rUni rPair G) x - fderiv ℝ (graphonDrift rUni rPair G) y‖ ≤
      2 * C_R * (Fintype.card S : ℝ) ^ 2 * ‖x - y‖ := by
  have hC : 0 ≤ C_R := hR.1
  have hop : ‖graphonPairBilin rPair G‖ ≤ C_R * (Fintype.card S : ℝ) ^ 2 :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
        simpa only [mul_assoc] using norm_graphonPairBilin_apply_le hR hG u v
  refine (norm_fderiv_graphonDrift_sub_le_opNorm rUni rPair G x y).trans ?_
  calc 2 * ‖graphonPairBilin rPair G‖ * ‖x - y‖
      ≤ 2 * (C_R * (Fintype.card S : ℝ) ^ 2) * ‖x - y‖ := by gcongr
    _ = 2 * C_R * (Fintype.card S : ℝ) ^ 2 * ‖x - y‖ := by ring

end Papers.arxiv_2405_08623
