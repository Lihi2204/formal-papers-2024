module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Stettner, "Stability of long run
   functionals with respect to stationary Markov controls", arXiv:2412.00587,
   https://arxiv.org/abs/2412.00587. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Papers.arxiv_2412_00587.Defs

import Mathlib.MeasureTheory.Measure.MeasuredSets
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Total-Variation Integral Bounds, Doob's Uniform Ergodicity, and Kernel Convergence

Formalizes the total-variation integral approximation bounds (Proposition 1), Doob's uniform
ergodicity theorem for uniformly contractive Markov kernels and controlled chains `(UE)`,
measurability of kernel total-variation distance on countably generated Borel spaces, and
multi-step total-variation stability under `(m1)` (Proposition 2) from Lukasz Stettner,
*Stability of long run functionals with respect to stationary Markov controls* (`arXiv:2412.00587`).

## Main declarations

* `Papers.arxiv_2412_00587.abs_integral_sub_integral_le_bin`,
  `Papers.arxiv_2412_00587.abs_integral_sub_integral_le_of_mem_Icc`,
  `Papers.arxiv_2412_00587.abs_integral_sub_integral_le`: finite-bin discretization and sharp
  total-variation bounds for differences of expectations of bounded measurable functions.
* `Papers.arxiv_2412_00587.tendsto_integral_of_tendsto_tvDist`,
  `Papers.arxiv_2412_00587.tendsto_iSup_abs_integral_sub_integral`: Proposition 1 and its
  uniform-in-parameter extension.
* `Papers.arxiv_2412_00587.invariantMeasureOfSubLe`,
  `Papers.arxiv_2412_00587.invariantMeasureUE`: existence, uniqueness, and geometric mixing rate
  of the stationary probability measure under Doob's uniform contraction condition and `(UE)`.
* `Papers.arxiv_2412_00587.measurable_tvDist_kernel`,
  `Papers.arxiv_2412_00587.tendsto_iter_controlledKernel_tvDist`: measurability of rowwise
  total-variation distance and multi-step total-variation convergence (Proposition 2).

## Source correspondence

`main.tex` (`arXiv:2412.00587`):
* Section 1 (lines 97–103, `eq0`): `invariantMeasureOfSubLe`, `invariantMeasureUE`,
  `abs_iter_controlledKernel_sub_invariantMeasureUE_le`, `unique_invariantMeasureUE`.
* Section 2 (lines 171–189, `Proposition 1`): `abs_integral_sub_integral_le_bin`,
  `abs_integral_sub_integral_le_of_mem_Icc`, `tendsto_integral_of_tendsto_tvDist`,
  `tendsto_iSup_abs_integral_sub_integral`.
* Section 2 (lines 194–219, `Proposition 2`): `measurable_tvDist_kernel`,
  `tendsto_iter_controlledKernel_tvDist`, `tendsto_iter_controlledKernel_iSup_abs`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_00587

/-! ### Total-Variation Bounds for Integrals and Proposition 1 -/

section IntegralTVBounds

variable {E : Type*} [MeasurableSpace E]

/-- Total-variation distance between two probability measures equals twice the supremum of
`|μ.real B - ν.real B|` over measurable sets `B`. -/
theorem tvDist_eq_two_mul_iSup_abs_probReal (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist μ ν = 2 * ⨆ B : {B : Set E // MeasurableSet B}, |μ.real B.1 - ν.real B.1| := by
  have huniv : μ univ = ν univ := by simp
  have heq : etvDist μ ν = 2 * ⨆ (A : Set E) (_ : MeasurableSet A), (μ A - ν A) :=
    etvDist_eq_two_mul_iSup_sub huniv
  have htr : tvDist μ ν = 2 * (⨆ (A : Set E) (_ : MeasurableSet A), (μ A - ν A)).toReal := by
    have h := congrArg ENNReal.toReal heq
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← tvDist] at h
  rw [htr]
  congr 1
  have hle_top : ∀ B : {B : Set E // MeasurableSet B}, μ B.1 - ν B.1 ≠ ∞ := fun B ↦
    ne_top_of_le_ne_top (measure_ne_top μ B.1) tsub_le_self
  have h1 : (⨆ (A : Set E) (_ : MeasurableSet A), (μ A - ν A)).toReal =
      ⨆ B : {B : Set E // MeasurableSet B}, (μ B.1 - ν B.1).toReal := by
    rw [iSup_subtype']
    exact ENNReal.toReal_iSup hle_top
  rw [h1]
  have hbdd_sub : BddAbove (Set.range fun B : {B : Set E // MeasurableSet B} ↦
      (μ B.1 - ν B.1).toReal) := ⟨1, by
    rintro _ ⟨B', rfl⟩
    exact (ENNReal.toReal_mono (measure_ne_top μ B'.1) tsub_le_self).trans measureReal_le_one⟩
  have hbdd_abs : BddAbove (Set.range fun B : {B : Set E // MeasurableSet B} ↦
      |μ.real B.1 - ν.real B.1|) := ⟨1, by
    rintro _ ⟨B', rfl⟩
    exact abs_sub_le_iff.mpr
      ⟨by linarith [measureReal_le_one (μ := μ) (s := B'.1),
            measureReal_nonneg (μ := ν) (s := B'.1)],
       by linarith [measureReal_le_one (μ := ν) (s := B'.1),
            measureReal_nonneg (μ := μ) (s := B'.1)]⟩⟩
  have hsub_nonneg : 0 ≤ ⨆ B : {B : Set E // MeasurableSet B}, (μ B.1 - ν B.1).toReal :=
    le_ciSup_of_le hbdd_sub ⟨∅, MeasurableSet.empty⟩ (by simp)
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun B ↦ ?_
    have hsub : (μ B.1 - ν B.1).toReal ≤ |μ.real B.1 - ν.real B.1| := by
      by_cases hle : ν B.1 ≤ μ B.1
      · rw [ENNReal.toReal_sub_of_le hle (measure_ne_top μ B.1)]
        exact le_abs_self _
      · have hzero : μ B.1 - ν B.1 = 0 := tsub_eq_zero_of_le (le_of_not_ge hle)
        rw [hzero, ENNReal.toReal_zero]
        exact abs_nonneg _
    exact hsub.trans (le_ciSup hbdd_abs B)
  · refine ciSup_le fun B ↦ ?_
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hc : μ.real B.1ᶜ - ν.real B.1ᶜ = ν.real B.1 - μ.real B.1 := by
        rw [measureReal_compl B.2, measureReal_compl B.2, probReal_univ, probReal_univ]; ring
      rw [neg_le, neg_sub, ← hc]
      by_cases hle : ν B.1ᶜ ≤ μ B.1ᶜ
      · rw [Measure.real, Measure.real, ← ENNReal.toReal_sub_of_le hle (measure_ne_top μ B.1ᶜ)]
        exact le_ciSup hbdd_sub ⟨B.1ᶜ, B.2.compl⟩
      · have hneg : μ.real B.1ᶜ - ν.real B.1ᶜ ≤ 0 :=
          sub_nonpos.mpr (ENNReal.toReal_mono (measure_ne_top ν B.1ᶜ) (le_of_not_ge hle))
        exact hneg.trans hsub_nonneg
    · by_cases hle : ν B.1 ≤ μ B.1
      · rw [Measure.real, Measure.real, ← ENNReal.toReal_sub_of_le hle (measure_ne_top μ B.1)]
        exact le_ciSup hbdd_sub B
      · have hneg : μ.real B.1 - ν.real B.1 ≤ 0 :=
          sub_nonpos.mpr (ENNReal.toReal_mono (measure_ne_top ν B.1) (le_of_not_ge hle))
        exact hneg.trans hsub_nonneg

private lemma abs_probReal_sub_le_half_tvDist (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {B : Set E} (hB : MeasurableSet B) :
    |μ.real B - ν.real B| ≤ tvDist μ ν / 2 := by
  rw [tvDist_eq_two_mul_iSup_abs_probReal μ ν]
  have hbdd : BddAbove (Set.range fun A : {A : Set E // MeasurableSet A} ↦
      |μ.real A.1 - ν.real A.1|) := ⟨1, by
    rintro _ ⟨A, rfl⟩
    exact abs_sub_le_iff.mpr
      ⟨by linarith [measureReal_le_one (μ := μ) (s := A.1),
            measureReal_nonneg (μ := ν) (s := A.1)],
       by linarith [measureReal_le_one (μ := ν) (s := A.1),
            measureReal_nonneg (μ := μ) (s := A.1)]⟩⟩
  have hle := le_ciSup (f := fun A : {A : Set E // MeasurableSet A} ↦
    |μ.real A.1 - ν.real A.1|) hbdd ⟨B, hB⟩
  linarith

private def unitBin (g : E → ℝ) (N : ℕ) (m : Fin N) : Set E :=
  if m.1 + 1 < N then
    {x | (m.1 : ℝ) / (N : ℝ) ≤ g x ∧ g x < ((m.1 + 1 : ℕ) : ℝ) / (N : ℝ)}
  else
    {x | (m.1 : ℝ) / (N : ℝ) ≤ g x ∧ g x ≤ 1}

private lemma measurableSet_unitBin {g : E → ℝ} (hg : Measurable g) (N : ℕ) (m : Fin N) :
    MeasurableSet (unitBin g N m) := by
  unfold unitBin
  split_ifs
  · exact (measurableSet_le measurable_const hg).inter (measurableSet_lt hg measurable_const)
  · exact (measurableSet_le measurable_const hg).inter (measurableSet_le hg measurable_const)

private lemma pairwise_disjoint_unitBin (g : E → ℝ) (N : ℕ) :
    Pairwise (Function.onFun Disjoint (unitBin g N)) := by
  intro i j hij
  wlog hlt : i.1 < j.1
  · exact (this g N hij.symm
      (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hij.symm))).symm
  change Disjoint (unitBin g N i) (unitBin g N j)
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hi_lt_N : i.1 + 1 < N := Nat.lt_of_le_of_lt hlt j.2
  have hxi' : (i.1 : ℝ) / (N : ℝ) ≤ g x ∧ g x < ((i.1 + 1 : ℕ) : ℝ) / (N : ℝ) := by
    simpa [unitBin, hi_lt_N] using hxi
  have hxj' : (j.1 : ℝ) / (N : ℝ) ≤ g x := by
    unfold unitBin at hxj
    split_ifs at hxj <;> exact hxj.1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) j.2)
  have hle : ((i.1 + 1 : ℕ) : ℝ) / (N : ℝ) ≤ (j.1 : ℝ) / (N : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hlt) hNpos.le
  linarith [hxi'.2, hxj', hle]

omit [MeasurableSpace E] in
private lemma iUnion_unitBin {g : E → ℝ} (hg01 : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1)
    {N : ℕ} (hN : 1 ≤ N) :
    (⋃ m : Fin N, unitBin g N m) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  obtain ⟨hx0, hx1⟩ := hg01 x
  by_cases hlt1 : g x < 1
  · set k : ℕ := ⌊(N : ℝ) * g x⌋₊
    have hk_lt : k < N := by
      rw [Nat.floor_lt (mul_nonneg hNpos.le hx0)]
      nlinarith
    refine ⟨⟨k, hk_lt⟩, ?_⟩
    by_cases hk1 : k + 1 < N
    · simp only [unitBin, hk1, ↓reduceIte, mem_ofPred_eq]
      refine ⟨(div_le_iff₀ hNpos).mpr ?_, (lt_div_iff₀ hNpos).mpr ?_⟩
      · rw [mul_comm]
        exact Nat.floor_le (mul_nonneg hNpos.le hx0)
      · push_cast
        rw [mul_comm]
        exact Nat.lt_floor_add_one ((N : ℝ) * g x)
    · simp only [unitBin, hk1, ↓reduceIte, mem_ofPred_eq]
      refine ⟨(div_le_iff₀ hNpos).mpr ?_, hx1⟩
      rw [mul_comm]
      exact Nat.floor_le (mul_nonneg hNpos.le hx0)
  · have hxeq1 : g x = 1 := le_antisymm hx1 (not_lt.mp hlt1)
    have hN1 : N - 1 < N := Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) Nat.zero_lt_one
    have hnot : ¬ ((N - 1) + 1 < N) := by omega
    refine ⟨⟨N - 1, hN1⟩, ?_⟩
    simp only [unitBin, hnot, ↓reduceIte, mem_ofPred_eq, hxeq1, le_refl, and_true]
    exact div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.sub_le N 1)) hNpos.le

omit [MeasurableSpace E] in
private lemma mem_unitBin_bounds {g : E → ℝ} {N : ℕ} (hN : 1 ≤ N) {m : Fin N} {x : E}
    (hx : x ∈ unitBin g N m) :
    (m.1 : ℝ) / (N : ℝ) ≤ g x ∧ g x ≤ (m.1 : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  unfold unitBin at hx
  split_ifs at hx with hlt
  · refine ⟨hx.1, ?_⟩
    have hcast : ((m.1 + 1 : ℕ) : ℝ) / (N : ℝ) = (m.1 : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
      push_cast; ring
    linarith [hx.2, hcast]
  · refine ⟨hx.1, ?_⟩
    have hm_eq : m.1 + 1 = N := by omega
    have hcast : (1 : ℝ) = (m.1 : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
      have h1 : (m.1 : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hm_eq
      rw [← add_div, h1]
      exact (div_self hNpos.ne').symm
    linarith [hx.2, hcast]

private lemma bin_approx_unit {g : E → ℝ} (hg : Measurable g)
    (hg01 : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    0 ≤ (∫ x, g x ∂μ) - ∑ m : Fin N, ((m.1 : ℝ) / (N : ℝ)) * μ.real (unitBin g N m) ∧
      (∫ x, g x ∂μ) - ∑ m : Fin N, ((m.1 : ℝ) / (N : ℝ)) * μ.real (unitBin g N m) ≤
        1 / (N : ℝ) := by
  have hint : Integrable g μ :=
    Integrable.of_bound hg.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hg01 x).1], (hg01 x).2⟩)
  have hdecomp : ∫ x, g x ∂μ = ∑ m : Fin N, ∫ x in unitBin g N m, g x ∂μ := by
    have huniv : ∫ x, g x ∂μ = ∫ x in ⋃ m : Fin N, unitBin g N m, g x ∂μ := by
      rw [iUnion_unitBin hg01 hN, Measure.restrict_univ]
    rw [huniv]
    exact integral_iUnion_fintype (fun m ↦ measurableSet_unitBin hg N m)
      (pairwise_disjoint_unitBin g N) (fun _ ↦ hint.integrableOn)
  have hsum_prob : ∑ m : Fin N, μ.real (unitBin g N m) = 1 := by
    have h1 := measureReal_iUnion_fintype (μ := μ) (pairwise_disjoint_unitBin g N)
      (fun m ↦ measurableSet_unitBin hg N m)
    rw [iUnion_unitBin hg01 hN, probReal_univ] at h1
    exact h1.symm
  have hlow : ∑ m : Fin N, ((m.1 : ℝ) / (N : ℝ)) * μ.real (unitBin g N m) ≤ ∫ x, g x ∂μ := by
    rw [hdecomp]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hconst : ∫ _ in unitBin g N m, ((m.1 : ℝ) / (N : ℝ)) ∂μ =
        ((m.1 : ℝ) / (N : ℝ)) * μ.real (unitBin g N m) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    exact setIntegral_mono_on integrableOn_const hint.integrableOn
      (measurableSet_unitBin hg N m) fun x hx ↦ (mem_unitBin_bounds hN hx).1
  have hhigh : ∫ x, g x ∂μ ≤
      ∑ m : Fin N, ((m.1 : ℝ) / (N : ℝ)) * μ.real (unitBin g N m) + 1 / (N : ℝ) := by
    rw [hdecomp]
    have h1 : ∑ m : Fin N, ((m.1 : ℝ) / (N : ℝ)) * μ.real (unitBin g N m) + 1 / (N : ℝ) =
        ∑ m : Fin N, ((m.1 : ℝ) / (N : ℝ) + 1 / (N : ℝ)) * μ.real (unitBin g N m) := by
      simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_prob, mul_one]
    rw [h1]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hconst : ∫ _ in unitBin g N m, ((m.1 : ℝ) / (N : ℝ) + 1 / (N : ℝ)) ∂μ =
        ((m.1 : ℝ) / (N : ℝ) + 1 / (N : ℝ)) * μ.real (unitBin g N m) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    exact setIntegral_mono_on hint.integrableOn integrableOn_const
      (measurableSet_unitBin hg N m) fun x hx ↦ (mem_unitBin_bounds hN hx).2
  exact ⟨sub_nonneg.mpr hlow, sub_le_iff_le_add'.mpr hhigh⟩

private lemma sum_abs_unitBin_probReal_sub_le {g : E → ℝ} (hg : Measurable g)
    (hg01 : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    (μ₁ μ₂ : Measure E) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    ∑ m : Fin N, |μ₁.real (unitBin g N m) - μ₂.real (unitBin g N m)| ≤ tvDist μ₁ μ₂ := by
  classical
  have hsum_prob : ∀ (μ : Measure E) [IsProbabilityMeasure μ],
      ∑ m : Fin N, μ.real (unitBin g N m) = 1 := fun μ _ ↦ by
    have h1 := measureReal_iUnion_fintype (μ := μ) (pairwise_disjoint_unitBin g N)
      (fun m ↦ measurableSet_unitBin hg N m)
    rw [iUnion_unitBin hg01 hN, probReal_univ] at h1
    exact h1.symm
  let Ppos : Finset (Fin N) :=
    Finset.univ.filter fun m ↦ μ₂.real (unitBin g N m) ≤ μ₁.real (unitBin g N m)
  let Pneg : Finset (Fin N) :=
    Finset.univ.filter fun m ↦ ¬ μ₂.real (unitBin g N m) ≤ μ₁.real (unitBin g N m)
  let Bpos : Set E := ⋃ m ∈ Ppos, unitBin g N m
  have hBpos_meas : MeasurableSet Bpos :=
    Finset.measurableSet_biUnion Ppos fun m _ ↦ measurableSet_unitBin hg N m
  have hBpos_μ : ∀ (μ : Measure E) [IsProbabilityMeasure μ],
      μ.real Bpos = ∑ m ∈ Ppos, μ.real (unitBin g N m) := fun μ _ ↦
    measureReal_biUnion_finset (μ := μ) ((pairwise_disjoint_unitBin g N).set_pairwise _)
      (fun m _ ↦ measurableSet_unitBin hg N m)
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun m : Fin N ↦ μ₂.real (unitBin g N m) ≤ μ₁.real (unitBin g N m))
    (fun m ↦ |μ₁.real (unitBin g N m) - μ₂.real (unitBin g N m)|)).symm
  have h1 : ∑ m ∈ Ppos, |μ₁.real (unitBin g N m) - μ₂.real (unitBin g N m)| =
      μ₁.real Bpos - μ₂.real Bpos := by
    have hcongr : ∑ m ∈ Ppos, |μ₁.real (unitBin g N m) - μ₂.real (unitBin g N m)| =
        ∑ m ∈ Ppos, (μ₁.real (unitBin g N m) - μ₂.real (unitBin g N m)) :=
      Finset.sum_congr rfl fun m hm ↦ abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hm).2)
    rw [hcongr, Finset.sum_sub_distrib, hBpos_μ μ₁, hBpos_μ μ₂]
  have h2 : ∑ m ∈ Pneg, |μ₁.real (unitBin g N m) - μ₂.real (unitBin g N m)| =
      μ₁.real Bpos - μ₂.real Bpos := by
    have hcongr : ∑ m ∈ Pneg, |μ₁.real (unitBin g N m) - μ₂.real (unitBin g N m)| =
        ∑ m ∈ Pneg, (μ₂.real (unitBin g N m) - μ₁.real (unitBin g N m)) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' := not_le.mp (Finset.mem_filter.mp hm).2
      rw [abs_of_neg (sub_neg.mpr hm'), neg_sub]
    have hpart_μ : ∀ (μ : Measure E) [IsProbabilityMeasure μ],
        (∑ m ∈ Ppos, μ.real (unitBin g N m)) + (∑ m ∈ Pneg, μ.real (unitBin g N m)) = 1 :=
      fun μ _ ↦ by
        rw [Finset.sum_filter_add_sum_filter_not]
        exact hsum_prob μ
    rw [hcongr, Finset.sum_sub_distrib]
    linarith [hpart_μ μ₁, hpart_μ μ₂, hBpos_μ μ₁, hBpos_μ μ₂]
  have hsum_eq : ∑ m : Fin N, |μ₁.real (unitBin g N m) - μ₂.real (unitBin g N m)| =
      2 * (μ₁.real Bpos - μ₂.real Bpos) := by
    rw [hsplit]
    change (∑ m ∈ Ppos, _) + (∑ m ∈ Pneg, _) = _
    linarith
  rw [hsum_eq]
  have hhalf := abs_probReal_sub_le_half_tvDist μ₁ μ₂ hBpos_meas
  linarith [le_abs_self (μ₁.real Bpos - μ₂.real Bpos)]

/-- **Bin-discretization total-variation integral bound** (`main.tex` line 183): for probability
measures `μ₁, μ₂` on `E`, a measurable function `f : E → ℝ` taking values in `[a, b]` (`a ≤ b`),
and any `1 ≤ N`,
`|∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂| ≤ (b - a) * (2 / N + ((N - 1) / 2) * (tvDist μ₁ μ₂ / 2))`. -/
theorem abs_integral_sub_integral_le_bin (μ₁ μ₂ : Measure E)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : E → ℝ} (hf : Measurable f) {a b : ℝ} (hab : a ≤ b)
    (hfab : ∀ x, f x ∈ Set.Icc a b) {N : ℕ} (hN : 1 ≤ N) :
    |∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂| ≤
      (b - a) * (2 / (N : ℝ) + ((N : ℝ) - 1) / 2 * (tvDist μ₁ μ₂ / 2)) := by
  by_cases heq : a = b
  · subst heq
    have hf_const : f = fun _ ↦ a := funext fun x ↦ le_antisymm (hfab x).2 (hfab x).1
    simp [hf_const]
  have hba : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab heq)
  let g : E → ℝ := fun x ↦ (f x - a) / (b - a)
  have hg : Measurable g := (hf.sub measurable_const).div_const (b - a)
  have hg01 : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨div_nonneg (sub_nonneg.mpr (hfab x).1) hba.le,
     (div_le_one hba).mpr (sub_le_sub_right (hfab x).2 a)⟩
  have hscale : ∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂ = (b - a) * (∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂) := by
    have h1 : ∀ x, f x = a + (b - a) * g x := fun x ↦ by
      simp only [g]; field_simp [hba.ne']; ring
    have hint_g : ∀ (μ : Measure E) [IsProbabilityMeasure μ], Integrable g μ := fun μ _ ↦
      Integrable.of_bound hg.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [(hg01 x).1], (hg01 x).2⟩)
    have hInt : ∀ (μ : Measure E) [IsProbabilityMeasure μ],
        ∫ x, f x ∂μ = a + (b - a) * ∫ x, g x ∂μ := fun μ _ ↦ by
      simp_rw [h1]
      rw [integral_add (integrable_const a) ((hint_g μ).const_mul (b - a)),
        integral_const, probReal_univ, one_smul, integral_const_mul]
    rw [hInt μ₁, hInt μ₂]
    ring
  rw [hscale, abs_mul, abs_of_pos hba]
  gcongr
  let S1 := ∑ m : Fin N, ((m.1 : ℝ) / (N : ℝ)) * μ₁.real (unitBin g N m)
  let S2 := ∑ m : Fin N, ((m.1 : ℝ) / (N : ℝ)) * μ₂.real (unitBin g N m)
  have hb1 : 0 ≤ (∫ x, g x ∂μ₁) - S1 ∧ (∫ x, g x ∂μ₁) - S1 ≤ 1 / (N : ℝ) :=
    bin_approx_unit hg hg01 hN μ₁
  have hb2 : 0 ≤ (∫ x, g x ∂μ₂) - S2 ∧ (∫ x, g x ∂μ₂) - S2 ≤ 1 / (N : ℝ) :=
    bin_approx_unit hg hg01 hN μ₂
  have hsum_coeff : ∑ m : Fin N, ((m.1 : ℝ) / (N : ℝ)) = ((N : ℝ) - 1) / 2 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    have hsum_nat : (∑ m : Fin N, m.1) * 2 = N * (N - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i)]
      exact Finset.sum_range_id_mul_two N
    have hsum_real : (∑ m : Fin N, (m.1 : ℝ)) * 2 = (N : ℝ) * ((N : ℝ) - 1) := by
      calc
        (∑ m : Fin N, (m.1 : ℝ)) * 2 = (((∑ m : Fin N, m.1) * 2 : ℕ) : ℝ) := by push_cast; rfl
        _ = ((N * (N - 1) : ℕ) : ℝ) := by exact_mod_cast hsum_nat
        _ = (N : ℝ) * ((N : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub hN, Nat.cast_one]
    rw [← Finset.sum_div]
    calc
      (∑ m : Fin N, (m.1 : ℝ)) / (N : ℝ) = ((∑ m : Fin N, (m.1 : ℝ)) * 2) / (2 * (N : ℝ)) := by
        field_simp [hNpos.ne']
      _ = ((N : ℝ) * ((N : ℝ) - 1)) / (2 * (N : ℝ)) := by rw [hsum_real]
      _ = ((N : ℝ) - 1) / 2 := by field_simp [hNpos.ne']
  have hS_bound : |S1 - S2| ≤ ((N : ℝ) - 1) / 2 * (tvDist μ₁ μ₂ / 2) := by
    have hdiff : S1 - S2 = ∑ m : Fin N, ((m.1 : ℝ) / (N : ℝ)) *
        (μ₁.real (unitBin g N m) - μ₂.real (unitBin g N m)) := by
      simp only [S1, S2, ← Finset.sum_sub_distrib, mul_sub]
    rw [hdiff]
    calc
      |∑ m : Fin N, ((m.1 : ℝ) / (N : ℝ)) * (μ₁.real (unitBin g N m) - μ₂.real (unitBin g N m))|
        ≤ ∑ m : Fin N, |((m.1 : ℝ) / (N : ℝ)) *
            (μ₁.real (unitBin g N m) - μ₂.real (unitBin g N m))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m : Fin N, ((m.1 : ℝ) / (N : ℝ)) *
            |μ₁.real (unitBin g N m) - μ₂.real (unitBin g N m)| := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      _ ≤ ∑ m : Fin N, ((m.1 : ℝ) / (N : ℝ)) * (tvDist μ₁ μ₂ / 2) := by
          refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_
            (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          exact abs_probReal_sub_le_half_tvDist μ₁ μ₂ (measurableSet_unitBin hg N m)
      _ = (∑ m : Fin N, ((m.1 : ℝ) / (N : ℝ))) * (tvDist μ₁ μ₂ / 2) := by rw [← Finset.sum_mul]
      _ = ((N : ℝ) - 1) / 2 * (tvDist μ₁ μ₂ / 2) := by rw [hsum_coeff]
  have htri : |∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂| ≤
      |((∫ x, g x ∂μ₁) - S1) - ((∫ x, g x ∂μ₂) - S2)| + |S1 - S2| := by
    have hrewrite : ∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂ =
        (((∫ x, g x ∂μ₁) - S1) - ((∫ x, g x ∂μ₂) - S2)) + (S1 - S2) := by ring
    rw [hrewrite]
    exact abs_add_le _ _
  have h2N : (2 : ℝ) / (N : ℝ) = 1 / (N : ℝ) + 1 / (N : ℝ) := by ring
  have hrem : |((∫ x, g x ∂μ₁) - S1) - ((∫ x, g x ∂μ₂) - S2)| ≤ 2 / (N : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2, h2N]
  linarith

/-- **Sharp total-variation bound for integrals on `[a, b]`**: for probability measures `μ₁, μ₂` on
`E` and a measurable function `f : E → ℝ` taking values in `[a, b]` (`a ≤ b`),
`|∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂| ≤ (b - a) * (tvDist μ₁ μ₂ / 2)`. -/
theorem abs_integral_sub_integral_le_of_mem_Icc (μ₁ μ₂ : Measure E)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : E → ℝ} (hf : Measurable f) {a b : ℝ} (hab : a ≤ b)
    (hfab : ∀ x, f x ∈ Set.Icc a b) :
    |∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂| ≤ (b - a) * (tvDist μ₁ μ₂ / 2) := by
  by_cases heq : a = b
  · subst heq
    have hf_const : f = fun _ ↦ a := funext fun x ↦ le_antisymm (hfab x).2 (hfab x).1
    simp [hf_const]
  have hba : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab heq)
  let g : E → ℝ := fun x ↦ (f x - a) / (b - a)
  have hg : Measurable g := (hf.sub measurable_const).div_const (b - a)
  have hg01 : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨div_nonneg (sub_nonneg.mpr (hfab x).1) hba.le,
     (div_le_one hba).mpr (sub_le_sub_right (hfab x).2 a)⟩
  have hscale : ∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂ = (b - a) * (∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂) := by
    have h1 : ∀ x, f x = a + (b - a) * g x := fun x ↦ by
      simp only [g]; field_simp [hba.ne']; ring
    have hint_g : ∀ (μ : Measure E) [IsProbabilityMeasure μ], Integrable g μ := fun μ _ ↦
      Integrable.of_bound hg.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [(hg01 x).1], (hg01 x).2⟩)
    have hInt : ∀ (μ : Measure E) [IsProbabilityMeasure μ],
        ∫ x, f x ∂μ = a + (b - a) * ∫ x, g x ∂μ := fun μ _ ↦ by
      simp_rw [h1]
      rw [integral_add (integrable_const a) ((hint_g μ).const_mul (b - a)),
        integral_const, probReal_univ, one_smul, integral_const_mul]
    rw [hInt μ₁, hInt μ₂]
    ring
  rw [hscale, abs_mul, abs_of_pos hba]
  gcongr
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / ε)
  have hN : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0, Nat.cast_zero] at hN_gt
    linarith [div_pos zero_lt_one hε]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have h1N_lt : 1 / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hNpos]
    have h2 := (div_lt_iff₀ hε).mp hN_gt
    linarith
  let M1 := ∑ m : Fin N, ((m.1 : ℝ) / (N : ℝ) - 1 / 2) * μ₁.real (unitBin g N m)
  let M2 := ∑ m : Fin N, ((m.1 : ℝ) / (N : ℝ) - 1 / 2) * μ₂.real (unitBin g N m)
  have hb1 : 0 ≤ (∫ x, g x ∂μ₁) - (M1 + 1 / 2) ∧
      (∫ x, g x ∂μ₁) - (M1 + 1 / 2) ≤ 1 / (N : ℝ) := by
    have hsum_prob : ∑ m : Fin N, μ₁.real (unitBin g N m) = 1 := by
      have h1 := measureReal_iUnion_fintype (μ := μ₁) (pairwise_disjoint_unitBin g N)
        (fun m ↦ measurableSet_unitBin hg N m)
      rw [iUnion_unitBin hg01 hN, probReal_univ] at h1
      exact h1.symm
    have hM1 : M1 + 1 / 2 = ∑ m : Fin N, ((m.1 : ℝ) / (N : ℝ)) * μ₁.real (unitBin g N m) := by
      simp only [M1, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_prob, mul_one,
        sub_add_cancel]
    rw [hM1]
    exact bin_approx_unit hg hg01 hN μ₁
  have hb2 : 0 ≤ (∫ x, g x ∂μ₂) - (M2 + 1 / 2) ∧
      (∫ x, g x ∂μ₂) - (M2 + 1 / 2) ≤ 1 / (N : ℝ) := by
    have hsum_prob : ∑ m : Fin N, μ₂.real (unitBin g N m) = 1 := by
      have h1 := measureReal_iUnion_fintype (μ := μ₂) (pairwise_disjoint_unitBin g N)
        (fun m ↦ measurableSet_unitBin hg N m)
      rw [iUnion_unitBin hg01 hN, probReal_univ] at h1
      exact h1.symm
    have hM2 : M2 + 1 / 2 = ∑ m : Fin N, ((m.1 : ℝ) / (N : ℝ)) * μ₂.real (unitBin g N m) := by
      simp only [M2, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_prob, mul_one,
        sub_add_cancel]
    rw [hM2]
    exact bin_approx_unit hg hg01 hN μ₂
  have hM_bound : |M1 - M2| ≤ tvDist μ₁ μ₂ / 2 := by
    have hdiff : M1 - M2 = ∑ m : Fin N, ((m.1 : ℝ) / (N : ℝ) - 1 / 2) *
        (μ₁.real (unitBin g N m) - μ₂.real (unitBin g N m)) := by
      simp only [M1, M2, ← Finset.sum_sub_distrib, mul_sub]
    rw [hdiff]
    calc
      |∑ m : Fin N, ((m.1 : ℝ) / (N : ℝ) - 1 / 2) *
          (μ₁.real (unitBin g N m) - μ₂.real (unitBin g N m))|
        ≤ ∑ m : Fin N, |((m.1 : ℝ) / (N : ℝ) - 1 / 2) *
            (μ₁.real (unitBin g N m) - μ₂.real (unitBin g N m))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m : Fin N, (1 / 2) * |μ₁.real (unitBin g N m) - μ₂.real (unitBin g N m)| := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [abs_le]
          refine ⟨?_, ?_⟩
          · linarith [div_nonneg (Nat.cast_nonneg m.1) hNpos.le]
          · have hm_le : (m.1 : ℝ) / (N : ℝ) ≤ 1 :=
              div_le_one_of_le₀ (Nat.cast_le.mpr (le_of_lt m.2)) hNpos.le
            linarith
      _ = (1 / 2) * ∑ m : Fin N, |μ₁.real (unitBin g N m) - μ₂.real (unitBin g N m)| := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / 2) * tvDist μ₁ μ₂ := by
          gcongr
          exact sum_abs_unitBin_probReal_sub_le hg hg01 hN μ₁ μ₂
      _ = tvDist μ₁ μ₂ / 2 := by ring
  have htri : |∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂| ≤
      |((∫ x, g x ∂μ₁) - (M1 + 1 / 2)) - ((∫ x, g x ∂μ₂) - (M2 + 1 / 2))| + |M1 - M2| := by
    have hrewrite : ∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂ =
        (((∫ x, g x ∂μ₁) - (M1 + 1 / 2)) - ((∫ x, g x ∂μ₂) - (M2 + 1 / 2))) + (M1 - M2) := by ring
    rw [hrewrite]
    exact abs_add_le _ _
  have hrem : |((∫ x, g x ∂μ₁) - (M1 + 1 / 2)) - ((∫ x, g x ∂μ₂) - (M2 + 1 / 2))| ≤
      1 / (N : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]
  linarith

/-- Total-variation bound for integrals of uniformly bounded measurable functions `|f x| ≤ C`. -/
theorem abs_integral_sub_integral_le (μ₁ μ₂ : Measure E)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂| ≤ 2 * C * (tvDist μ₁ μ₂ / 2) := by
  have ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ₁
  have hC0 : 0 ≤ C := (abs_nonneg (f x₀)).trans (hC x₀)
  have hle := abs_integral_sub_integral_le_of_mem_Icc μ₁ μ₂ hf (a := -C) (b := C) (by linarith)
    fun x ↦ abs_le.mp (hC x)
  have h2C : C - -C = 2 * C := by ring
  rwa [h2C] at hle

/-- **Proposition 1** (`main.tex` lines 171–189): if `μ_n → μ` in total variation and `f_n` is a
uniformly bounded sequence of measurable functions converging pointwise to `f`, then
`∫ f_n dμ_n → ∫ f dμ`. -/
theorem tendsto_integral_of_tendsto_tvDist
    (μ_n : ℕ → Measure E) [∀ n, IsProbabilityMeasure (μ_n n)]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : Tendsto (fun n ↦ tvDist (μ_n n) μ / 2) atTop (𝓝 0))
    (f_n : ℕ → E → ℝ) (f : E → ℝ) (C : ℝ)
    (hf_meas : ∀ n, Measurable (f_n n)) (hf_bdd : ∀ n x, |f_n n x| ≤ C)
    (hf_tendsto : ∀ x, Tendsto (fun n ↦ f_n n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ ∫ x, f_n n x ∂(μ_n n)) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hf_lim_meas : Measurable f :=
    measurable_of_tendsto_metrizable hf_meas (tendsto_pi_nhds.mpr hf_tendsto)
  have hdom : Tendsto (fun n ↦ ∫ x, f_n n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun n ↦ (hf_meas n).aestronglyMeasurable) (integrable_const C)
      (fun n ↦ Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hf_bdd n x)
      (Eventually.of_forall hf_tendsto)
  have htv_term : Tendsto (fun n ↦ ∫ x, f_n n x ∂(μ_n n) - ∫ x, f_n n x ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hμ.const_mul (2 * C))
    rw [Real.norm_eq_abs]
    exact abs_integral_sub_integral_le (μ_n n) μ (hf_meas n) (hf_bdd n)
  simpa using htv_term.add hdom

/-- Uniform-in-parameter total-variation integral convergence (`main.tex` lines 209–219). -/
theorem tendsto_iSup_abs_integral_sub_integral {ι : Type*}
    (μ_n : ℕ → Measure E) [∀ n, IsProbabilityMeasure (μ_n n)]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : Tendsto (fun n ↦ tvDist (μ_n n) μ / 2) atTop (𝓝 0))
    (f_n : ℕ → ι → E → ℝ) (f : ι → E → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hf_meas : ∀ n i, Measurable (f_n n i))
    (hf_mem : ∀ n i y, f_n n i y ∈ Set.Icc a b)
    (hf_lim_mem : ∀ i y, f i y ∈ Set.Icc a b)
    (hg_meas : ∀ n, Measurable (fun y ↦ ⨆ i : ι, |f_n n i y - f i y|))
    (hf_unif : ∀ y, Tendsto (fun n ↦ ⨆ i : ι, |f_n n i y - f i y|) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ⨆ i : ι, |∫ y, f_n n i y ∂(μ_n n) - ∫ y, f i y ∂μ|) atTop (𝓝 0) := by
  by_cases hι : IsEmpty ι
  · simp
  rw [not_isEmpty_iff] at hι
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hbdd_diff : ∀ n y, BddAbove (Set.range fun i : ι ↦ |f_n n i y - f i y|) := by
    intro n y
    refine ⟨b - a, ?_⟩
    rintro _ ⟨i, rfl⟩
    rw [abs_le]
    constructor <;> linarith [(hf_mem n i y).1, (hf_mem n i y).2, (hf_lim_mem i y).1,
      (hf_lim_mem i y).2]
  have hsup_nonneg : ∀ n y, 0 ≤ ⨆ i : ι, |f_n n i y - f i y| := fun n y ↦
    le_ciSup_of_le (hbdd_diff n y) (Classical.arbitrary ι) (abs_nonneg _)
  have hf_lim_meas : ∀ i : ι, Measurable (f i) := by
    intro i
    refine measurable_of_tendsto_metrizable (fun n ↦ hf_meas n i) (tendsto_pi_nhds.mpr fun y ↦ ?_)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hf_unif y)
    rw [Real.norm_eq_abs]
    exact le_ciSup (hbdd_diff n y) i
  have hdom : Tendsto (fun n ↦ ∫ y, (⨆ i : ι, |f_n n i y - f i y|) ∂μ) atTop (𝓝 0) := by
    have h0 : (∫ _ : E, (0 : ℝ) ∂μ) = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ b - a)
      (fun n ↦ (hg_meas n).aestronglyMeasurable) (integrable_const (b - a))
      (fun n ↦ Eventually.of_forall fun y ↦ ?_)
      (Eventually.of_forall hf_unif)
    rw [Real.norm_eq_abs, abs_of_nonneg (hsup_nonneg n y)]
    exact ciSup_le fun i ↦ abs_le.mpr
      ⟨by linarith [(hf_mem n i y).1, (hf_lim_mem i y).2],
       by linarith [(hf_mem n i y).2, (hf_lim_mem i y).1]⟩
  have hmaj : Tendsto (fun n ↦ (b - a) * (tvDist (μ_n n) μ / 2) +
      ∫ y, (⨆ i : ι, |f_n n i y - f i y|) ∂μ) atTop (𝓝 0) := by
    simpa using (hμ.const_mul (b - a)).add hdom
  refine squeeze_zero (fun n ↦ Real.iSup_nonneg fun i ↦ abs_nonneg _) (fun n ↦ ?_) hmaj
  refine ciSup_le fun i ↦ ?_
  have hint_fn : Integrable (f_n n i) μ :=
    Integrable.of_bound (hf_meas n i).aestronglyMeasurable (max |a| |b|)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]
        exact abs_le_max_abs_abs (hf_mem n i y).1 (hf_mem n i y).2)
  have hint_f : Integrable (f i) μ :=
    Integrable.of_bound (hf_lim_meas i).aestronglyMeasurable (max |a| |b|)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]
        exact abs_le_max_abs_abs (hf_lim_mem i y).1 (hf_lim_mem i y).2)
  have hint_g : Integrable (fun y ↦ ⨆ j : ι, |f_n n j y - f j y|) μ :=
    Integrable.of_bound (hg_meas n).aestronglyMeasurable (b - a)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hsup_nonneg n y)]
        exact ciSup_le fun j ↦ abs_le.mpr
          ⟨by linarith [(hf_mem n j y).1, (hf_lim_mem j y).2],
           by linarith [(hf_mem n j y).2, (hf_lim_mem j y).1]⟩)
  have h1 := abs_integral_sub_integral_le_of_mem_Icc (μ_n n) μ (hf_meas n i) hab (hf_mem n i)
  have h2 : |∫ y, f_n n i y ∂μ - ∫ y, f i y ∂μ| ≤
      ∫ y, (⨆ j : ι, |f_n n j y - f j y|) ∂μ := by
    rw [← integral_sub hint_fn hint_f]
    exact abs_integral_le_integral_abs.trans
      (integral_mono (hint_fn.sub hint_f).abs hint_g fun y ↦ le_ciSup (hbdd_diff n y) i)
  have htri : |∫ y, f_n n i y ∂(μ_n n) - ∫ y, f i y ∂μ| ≤
      |∫ y, f_n n i y ∂(μ_n n) - ∫ y, f_n n i y ∂μ| +
        |∫ y, f_n n i y ∂μ - ∫ y, f i y ∂μ| := by
    have hrew : ∫ y, f_n n i y ∂(μ_n n) - ∫ y, f i y ∂μ =
        (∫ y, f_n n i y ∂(μ_n n) - ∫ y, f_n n i y ∂μ) +
          (∫ y, f_n n i y ∂μ - ∫ y, f i y ∂μ) := by ring
    rw [hrew]
    exact abs_add_le _ _
  linarith

end IntegralTVBounds

/-! ### Doob's Uniform Ergodicity Theorem (`eq0`) -/

section UniformErgodicity

variable {E U : Type*} [MeasurableSpace E]

/-- Under Doob's uniform contraction bound `(κ x).real B - (κ x').real B ≤ Δ`, the Dobrushin
ergodic coefficient satisfies `dobrushinCoeff κ ≤ Δ`. -/
theorem dobrushinCoeff_le_of_sub_le (κ : Kernel E E) [IsMarkovKernel κ] {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hκ : ∀ (x x' : E) ⦃B : Set E⦄, MeasurableSet B → (κ x).real B - (κ x').real B ≤ Δ) :
    dobrushinCoeff κ ≤ Δ := by
  refine (dobrushinCoeff_le_iff hΔ0).mpr fun x x' ↦ ?_
  have hetv : etvDist (κ x) (κ x') ≤ 2 * ENNReal.ofReal Δ := by
    rw [etvDist_eq_two_mul_iSup_sub (by simp)]
    gcongr
    refine iSup_le fun B ↦ iSup_le fun hB ↦ ?_
    by_cases hle : κ x' B ≤ κ x B
    · have hsub : κ x B - κ x' B = ENNReal.ofReal ((κ x).real B - (κ x').real B) := by
        rw [Measure.real, Measure.real,
          ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (measure_ne_top (κ x) B),
          ENNReal.ofReal_toReal (measure_ne_top (κ x') B)]
      rw [hsub]
      exact ENNReal.ofReal_le_ofReal (hκ x x' hB)
    · rw [tsub_eq_zero_of_le (le_of_not_ge hle)]
      exact zero_le
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hΔ0, ← tvDist] at htr

private lemma tvDist_pow_apply_add_le (κ : Kernel E E) [IsMarkovKernel κ] (x : E) (n k : ℕ) :
    tvDist ((κ ^ n : Kernel E E) x) ((κ ^ (n + k) : Kernel E E) x) ≤
      2 * dobrushinCoeff κ ^ n := by
  have hx : (κ ^ n : Kernel E E) x = (κ ^ n : Kernel E E) ∘ₘ Measure.dirac x :=
    (Measure.dirac_bind (κ ^ n : Kernel E E).measurable x).symm
  have hxk : (κ ^ (n + k) : Kernel E E) x =
      (κ ^ n : Kernel E E) ∘ₘ ((κ ^ k : Kernel E E) x) := by
    rw [Kernel.pow_add, Kernel.comp_apply]
  rw [hx, hxk]
  have hle := tvDist_pow_comp_le κ
    (μ := Measure.dirac x) (μ' := (κ ^ k : Kernel E E) x) (by simp) n
  have htv2 : tvDist (Measure.dirac x) ((κ ^ k : Kernel E E) x) ≤ 2 :=
    tvDist_le_add.trans_eq (by norm_num [Measure.real, measure_univ])
  calc
    tvDist ((κ ^ n : Kernel E E) ∘ₘ Measure.dirac x)
        ((κ ^ n : Kernel E E) ∘ₘ ((κ ^ k : Kernel E E) x))
      ≤ dobrushinCoeff κ ^ n * tvDist (Measure.dirac x) ((κ ^ k : Kernel E E) x) := hle
    _ ≤ dobrushinCoeff κ ^ n * 2 :=
        mul_le_mul_of_nonneg_left htv2 (pow_nonneg (dobrushinCoeff_nonneg κ) n)
    _ = 2 * dobrushinCoeff κ ^ n := mul_comm _ _

private lemma tendsto_doobLimProb [Nonempty E] (κ : Kernel E E) [IsMarkovKernel κ]
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hκ : ∀ (x x' : E) ⦃B : Set E⦄, MeasurableSet B → (κ x).real B - (κ x').real B ≤ Δ)
    {B : Set E} (hB : MeasurableSet B) :
    Tendsto (fun n : ℕ ↦ ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real B)
      atTop (𝓝 (limUnder atTop
        (fun n : ℕ ↦ ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real B))) := by
  have hdob : dobrushinCoeff κ ≤ Δ := dobrushinCoeff_le_of_sub_le κ hΔ0 hκ
  have hcauchy : CauchySeq
      (fun n : ℕ ↦ ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real B) := by
    refine cauchySeq_of_le_geometric Δ 2 hΔ1 fun n ↦ ?_
    rw [Real.dist_eq]
    have h1 := abs_measureReal_sub_le_tvDist
      (μ := (κ ^ n : Kernel E E) (Classical.arbitrary E))
      (ν := (κ ^ (n + 1) : Kernel E E) (Classical.arbitrary E)) hB
    have h2 := tvDist_pow_apply_add_le κ (Classical.arbitrary E) n 1
    have hpow : dobrushinCoeff κ ^ n ≤ Δ ^ n :=
      pow_le_pow_left₀ (dobrushinCoeff_nonneg κ) hdob n
    linarith
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcauchy
  rwa [hl.limUnder_eq]

private lemma doobLimProb_nonneg [Nonempty E] (κ : Kernel E E) [IsMarkovKernel κ]
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hκ : ∀ (x x' : E) ⦃B : Set E⦄, MeasurableSet B → (κ x).real B - (κ x').real B ≤ Δ)
    {B : Set E} (hB : MeasurableSet B) :
    0 ≤ limUnder atTop (fun n : ℕ ↦ ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real B) :=
  ge_of_tendsto' (tendsto_doobLimProb κ hΔ0 hΔ1 hκ hB) fun _ ↦ measureReal_nonneg

private lemma doobLimProb_union [Nonempty E] (κ : Kernel E E) [IsMarkovKernel κ]
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hκ : ∀ (x x' : E) ⦃B : Set E⦄, MeasurableSet B → (κ x).real B - (κ x').real B ≤ Δ)
    {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B) (hdisj : Disjoint A B) :
    limUnder atTop (fun n : ℕ ↦ ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real (A ∪ B)) =
      limUnder atTop (fun n : ℕ ↦ ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real A) +
        limUnder atTop (fun n : ℕ ↦ ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real B) := by
  have h1 := tendsto_doobLimProb κ hΔ0 hΔ1 hκ (hA.union hB)
  have h2 := (tendsto_doobLimProb κ hΔ0 hΔ1 hκ hA).add (tendsto_doobLimProb κ hΔ0 hΔ1 hκ hB)
  have heq : (fun n : ℕ ↦ ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real (A ∪ B)) =
      fun n : ℕ ↦ ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real A +
        ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real B :=
    funext fun _ ↦ measureReal_union hdisj hB
  have hlim_eq : limUnder atTop
      (fun n : ℕ ↦ ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real (A ∪ B)) =
      limUnder atTop (fun n : ℕ ↦ ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real A +
        ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real B) :=
    congrArg (limUnder atTop) heq
  rw [hlim_eq]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private lemma doobLimProb_iUnion_finset [Nonempty E] (κ : Kernel E E) [IsMarkovKernel κ]
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hκ : ∀ (x x' : E) ⦃B : Set E⦄, MeasurableSet B → (κ x).real B - (κ x').real B ≤ Δ)
    {f : ℕ → Set E} (hf : ∀ i, MeasurableSet (f i))
    (hdisj : Pairwise (Function.onFun Disjoint f)) (k : ℕ) :
    limUnder atTop (fun n : ℕ ↦
      ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real (⋃ i ∈ Finset.range k, f i)) =
      ∑ i ∈ Finset.range k,
        limUnder atTop (fun n : ℕ ↦ ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real (f i)) := by
  induction k with
  | zero => simp [tendsto_const_nhds.limUnder_eq]
  | succ k ih =>
    have hunion_eq : (⋃ i ∈ Finset.range (k + 1), f i) =
        f k ∪ (⋃ i ∈ Finset.range k, f i) := by
      ext x
      simp only [Finset.mem_range, mem_iUnion, mem_union]
      constructor
      · rintro ⟨i, hi, hxi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact Or.inr ⟨i, hlt, hxi⟩
        · exact Or.inl hxi
      · rintro (hxk | ⟨i, hi, hxi⟩)
        · exact ⟨k, Nat.lt_succ_self k, hxk⟩
        · exact ⟨i, Nat.lt_succ_of_lt hi, hxi⟩
    rw [hunion_eq, Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self,
      doobLimProb_union κ hΔ0 hΔ1 hκ (hf k)
        (Finset.measurableSet_biUnion _ fun i _ ↦ hf i) ?_, ih]
    rw [Set.disjoint_iUnion_right]
    intro i
    rw [Set.disjoint_iUnion_right]
    intro hi
    exact hdisj (ne_of_gt (Finset.mem_range.mp hi))

private lemma tendsto_doobLimProb_iInter [Nonempty E] (κ : Kernel E E) [IsMarkovKernel κ]
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hκ : ∀ (x x' : E) ⦃B : Set E⦄, MeasurableSet B → (κ x).real B - (κ x').real B ≤ Δ)
    {A : ℕ → Set E} (hA : ∀ k, MeasurableSet (A k)) (hmono : Antitone A)
    (hempty : (⋂ k, A k) = ∅) :
    Tendsto (fun k ↦ limUnder atTop
      (fun n : ℕ ↦ ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real (A k))) atTop (𝓝 0) := by
  have hdob : dobrushinCoeff κ ≤ Δ := dobrushinCoeff_le_of_sub_le κ hΔ0 hκ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 4)) hΔ1
  have hN_tendsto : Tendsto
      (fun k ↦ ((κ ^ N : Kernel E E) (Classical.arbitrary E)).real (A k)) atTop (𝓝 0) := by
    have h0 : ((κ ^ N : Kernel E E) (Classical.arbitrary E)).real (⋂ k, A k) = 0 := by
      simp [hempty]
    rw [← h0]
    have henn : Tendsto (fun k ↦ ((κ ^ N : Kernel E E) (Classical.arbitrary E)) (A k))
        atTop (𝓝 (((κ ^ N : Kernel E E) (Classical.arbitrary E)) (⋂ k, A k))) :=
      tendsto_measure_iInter_atTop (fun k ↦ (hA k).nullMeasurableSet) hmono
        ⟨0, measure_ne_top _ _⟩
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp henn
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hN_tendsto) (ε / 2) (div_pos hε zero_lt_two)
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (doobLimProb_nonneg κ hΔ0 hΔ1 hκ (hA k))]
  have hN_lt : ((κ ^ N : Kernel E E) (Classical.arbitrary E)).real (A k) < ε / 2 := by
    have h1 := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h1
    exact h1
  have hunif : ∀ m ≥ N, ((κ ^ m : Kernel E E) (Classical.arbitrary E)).real (A k) ≤
      ((κ ^ N : Kernel E E) (Classical.arbitrary E)).real (A k) + 2 * Δ ^ N := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h1 := abs_measureReal_sub_le_tvDist
      (μ := (κ ^ N : Kernel E E) (Classical.arbitrary E))
      (ν := (κ ^ (N + d) : Kernel E E) (Classical.arbitrary E)) (hA k)
    have h2 := tvDist_pow_apply_add_le κ (Classical.arbitrary E) N d
    have hpow : dobrushinCoeff κ ^ N ≤ Δ ^ N :=
      pow_le_pow_left₀ (dobrushinCoeff_nonneg κ) hdob N
    have habs := (abs_sub_le_iff.mp h1).2
    linarith
  have hlim_le : limUnder atTop
      (fun n : ℕ ↦ ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real (A k)) ≤
      ((κ ^ N : Kernel E E) (Classical.arbitrary E)).real (A k) + 2 * Δ ^ N :=
    le_of_tendsto (tendsto_doobLimProb κ hΔ0 hΔ1 hκ (hA k))
      (eventually_ge_atTop N |>.mono fun m hm ↦ hunif m hm)
  linarith

private lemma doobLimProb_hasSum [Nonempty E] (κ : Kernel E E) [IsMarkovKernel κ]
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hκ : ∀ (x x' : E) ⦃B : Set E⦄, MeasurableSet B → (κ x).real B - (κ x').real B ≤ Δ)
    {f : ℕ → Set E} (hf : ∀ i, MeasurableSet (f i))
    (hdisj : Pairwise (Function.onFun Disjoint f)) :
    HasSum (fun i ↦ ENNReal.ofReal (limUnder atTop
      (fun n : ℕ ↦ ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real (f i))))
      (ENNReal.ofReal (limUnder atTop
        (fun n : ℕ ↦ ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real (⋃ i, f i)))) := by
  refine (ENNReal.hasSum_iff_tendsto_nat _).mpr ?_
  have htail : Tendsto (fun k : ℕ ↦ limUnder atTop
      (fun n : ℕ ↦ ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real (⋃ i, f (i + k))))
      atTop (𝓝 0) := by
    refine tendsto_doobLimProb_iInter κ hΔ0 hΔ1 hκ
      (fun k ↦ MeasurableSet.iUnion fun i ↦ hf (i + k))
      (fun a b hab x hx ↦ ?_) ?_
    · simp only [mem_iUnion] at hx ⊢
      obtain ⟨i, hi⟩ := hx
      exact ⟨i + (b - a), by convert hi using 2; omega⟩
    · ext x
      simp only [mem_iInter, mem_iUnion, mem_empty_iff_false, iff_false, not_forall, not_exists]
      by_cases hx : ∃ i, x ∈ f i
      · obtain ⟨i, hi⟩ := hx
        refine ⟨i + 1, fun j hj ↦ ?_⟩
        have hne : j + (i + 1) ≠ i := by omega
        exact Set.disjoint_left.mp (hdisj hne) hj hi
      · push Not at hx
        exact ⟨0, fun j ↦ hx j⟩
  have hpart : ∀ k : ℕ, ∑ i ∈ Finset.range k, limUnder atTop
        (fun n : ℕ ↦ ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real (f i)) =
      limUnder atTop
        (fun n : ℕ ↦ ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real (⋃ i, f i)) -
      limUnder atTop
        (fun n : ℕ ↦ ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real (⋃ i, f (i + k))) := by
    intro k
    have hunion : (⋃ i, f i) = (⋃ i ∈ Finset.range k, f i) ∪ (⋃ i, f (i + k)) := by
      ext x
      simp only [mem_iUnion, Finset.mem_range, mem_union]
      constructor
      · rintro ⟨i, hi⟩
        by_cases hik : i < k
        · exact Or.inl ⟨i, hik, hi⟩
        · exact Or.inr ⟨i - k, by convert hi using 2; omega⟩
      · rintro (⟨i, _, hi⟩ | ⟨i, hi⟩)
        · exact ⟨i, hi⟩
        · exact ⟨i + k, hi⟩
    have hdisj' : Disjoint (⋃ i ∈ Finset.range k, f i) (⋃ i, f (i + k)) := by
      rw [Set.disjoint_iUnion_left]
      intro i
      rw [Set.disjoint_iUnion_left]
      intro hi
      rw [Set.disjoint_iUnion_right]
      intro j
      exact hdisj (by have := Finset.mem_range.mp hi; omega)
    have hadd := doobLimProb_union κ hΔ0 hΔ1 hκ
      (Finset.measurableSet_biUnion _ fun i _ ↦ hf i)
      (MeasurableSet.iUnion fun i ↦ hf (i + k)) hdisj'
    rw [← hunion] at hadd
    rw [← doobLimProb_iUnion_finset κ hΔ0 hΔ1 hκ hf hdisj k]
    linarith
  have hreal_tendsto : Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range k, limUnder atTop
      (fun n : ℕ ↦ ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real (f i)))
      atTop (𝓝 (limUnder atTop
        (fun n : ℕ ↦ ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real (⋃ i, f i)))) := by
    simp_rw [hpart]
    simpa using tendsto_const_nhds.sub htail
  have henn : Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range k, ENNReal.ofReal (limUnder atTop
      (fun n : ℕ ↦ ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real (f i))))
      atTop (𝓝 (ENNReal.ofReal (limUnder atTop
        (fun n : ℕ ↦ ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real (⋃ i, f i))))) := by
    have hcongr : ∀ k : ℕ, ∑ i ∈ Finset.range k, ENNReal.ofReal (limUnder atTop
          (fun n : ℕ ↦ ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real (f i))) =
        ENNReal.ofReal (∑ i ∈ Finset.range k, limUnder atTop
          (fun n : ℕ ↦ ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real (f i))) := fun k ↦
      (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ doobLimProb_nonneg κ hΔ0 hΔ1 hκ (hf i)).symm
    simp_rw [hcongr]
    exact ENNReal.tendsto_ofReal hreal_tendsto
  exact henn

/-- Unique stationary probability measure `π` of a Markov kernel `κ : Kernel E E` satisfying Doob's
uniform contraction bound `(κ x).real B - (κ x').real B ≤ Δ < 1` (`main.tex` lines 99–103). -/
def invariantMeasureOfSubLe [Nonempty E] (κ : Kernel E E) [IsMarkovKernel κ]
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hκ : ∀ (x x' : E) ⦃B : Set E⦄, MeasurableSet B → (κ x).real B - (κ x').real B ≤ Δ) :
    Measure E :=
  Measure.ofMeasurable
    (fun B _ ↦ ENNReal.ofReal (limUnder atTop
      (fun n : ℕ ↦ ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real B)))
    (by simp [tendsto_const_nhds.limUnder_eq])
    (fun _ hf hdisj ↦ (doobLimProb_hasSum κ hΔ0 hΔ1 hκ hf hdisj).tsum_eq.symm)

theorem invariantMeasureOfSubLe_real [Nonempty E] (κ : Kernel E E) [IsMarkovKernel κ]
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hκ : ∀ (x x' : E) ⦃B : Set E⦄, MeasurableSet B → (κ x).real B - (κ x').real B ≤ Δ)
    {B : Set E} (hB : MeasurableSet B) :
    (invariantMeasureOfSubLe κ hΔ0 hΔ1 hκ).real B =
      limUnder atTop (fun n : ℕ ↦ ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real B) := by
  rw [Measure.real, invariantMeasureOfSubLe, Measure.ofMeasurable_apply B hB,
    ENNReal.toReal_ofReal (doobLimProb_nonneg κ hΔ0 hΔ1 hκ hB)]

instance isProbabilityMeasure_invariantMeasureOfSubLe [Nonempty E] (κ : Kernel E E)
    [IsMarkovKernel κ] {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hκ : ∀ (x x' : E) ⦃B : Set E⦄, MeasurableSet B → (κ x).real B - (κ x').real B ≤ Δ) :
    IsProbabilityMeasure (invariantMeasureOfSubLe κ hΔ0 hΔ1 hκ) where
  measure_univ := by
    rw [invariantMeasureOfSubLe, Measure.ofMeasurable_apply Set.univ MeasurableSet.univ]
    simp [tendsto_const_nhds.limUnder_eq]

theorem invariant_invariantMeasureOfSubLe [Nonempty E] (κ : Kernel E E) [IsMarkovKernel κ]
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hκ : ∀ (x x' : E) ⦃B : Set E⦄, MeasurableSet B → (κ x).real B - (κ x').real B ≤ Δ) :
    κ.Invariant (invariantMeasureOfSubLe κ hΔ0 hΔ1 hκ) := by
  set π := invariantMeasureOfSubLe κ hΔ0 hΔ1 hκ
  have hdob : dobrushinCoeff κ ≤ Δ := dobrushinCoeff_le_of_sub_le κ hΔ0 hκ
  have hconv0 : Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n : Kernel E E) (Classical.arbitrary E)) π)
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ 4 * Δ ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hΔ0 hΔ1).const_mul 4
    refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_) hpow
    have hle1 : tvDist ((κ ^ n : Kernel E E) (Classical.arbitrary E)) π ≤ 4 * Δ ^ n := by
      rw [tvDist_eq_two_mul_iSup_abs_probReal]
      have h4 : 4 * Δ ^ n = 2 * (2 * Δ ^ n) := by ring
      rw [h4]
      gcongr
      refine ciSup_le fun B ↦ ?_
      rw [invariantMeasureOfSubLe_real κ hΔ0 hΔ1 hκ B.2]
      have ht_abs := (tendsto_const_nhds
        (x := ((κ ^ n : Kernel E E) (Classical.arbitrary E)).real B.1).sub
        (tendsto_doobLimProb κ hΔ0 hΔ1 hκ B.2)).abs
      refine le_of_tendsto ht_abs ?_
      filter_upwards [eventually_ge_atTop n] with m hm
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      have h1 := abs_measureReal_sub_le_tvDist
        (μ := (κ ^ n : Kernel E E) (Classical.arbitrary E))
        (ν := (κ ^ (n + d) : Kernel E E) (Classical.arbitrary E)) B.2
      have h2 := tvDist_pow_apply_add_le κ (Classical.arbitrary E) n d
      have hpow' : dobrushinCoeff κ ^ n ≤ Δ ^ n :=
        pow_le_pow_left₀ (dobrushinCoeff_nonneg κ) hdob n
      linarith
    exact hle1
  have hconv1 : Tendsto (fun n : ℕ ↦ tvDist (κ ∘ₘ π) π) atTop (𝓝 0) := by
    have hmaj : Tendsto (fun n : ℕ ↦
        tvDist ((κ ^ n : Kernel E E) (Classical.arbitrary E)) π +
          tvDist ((κ ^ (n + 1) : Kernel E E) (Classical.arbitrary E)) π) atTop (𝓝 0) := by
      simpa using hconv0.add (hconv0.comp (tendsto_add_atTop_nat 1))
    refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_) hmaj
    have hstep : κ ∘ₘ ((κ ^ n : Kernel E E) (Classical.arbitrary E)) =
        (κ ^ (n + 1) : Kernel E E) (Classical.arbitrary E) := by
      rw [show n + 1 = 1 + n by omega, Kernel.pow_add, pow_one, Kernel.comp_apply]
    have htri := tvDist_triangle (κ ∘ₘ π)
      ((κ ^ (n + 1) : Kernel E E) (Classical.arbitrary E)) π
    have hcontr : tvDist (κ ∘ₘ π) ((κ ^ (n + 1) : Kernel E E) (Classical.arbitrary E)) ≤
        tvDist ((κ ^ n : Kernel E E) (Classical.arbitrary E)) π := by
      rw [← hstep, tvDist_comm]
      exact tvDist_comp_le κ (by simp)
    linarith
  have hzero : tvDist (κ ∘ₘ π) π = 0 := tendsto_nhds_unique tendsto_const_nhds hconv1
  exact tvDist_eq_zero_iff.mp hzero

/-- Total-variation geometric convergence rate `tvDist ((κ ^ n) x) π ≤ 2 * Δ ^ n`. -/
theorem tvDist_pow_invariantMeasureOfSubLe_le [Nonempty E] (κ : Kernel E E) [IsMarkovKernel κ]
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hκ : ∀ (x x' : E) ⦃B : Set E⦄, MeasurableSet B → (κ x).real B - (κ x').real B ≤ Δ)
    (x : E) (n : ℕ) :
    tvDist ((κ ^ n : Kernel E E) x) (invariantMeasureOfSubLe κ hΔ0 hΔ1 hκ) ≤ 2 * Δ ^ n := by
  set π := invariantMeasureOfSubLe κ hΔ0 hΔ1 hκ
  have hinv : κ.Invariant π := invariant_invariantMeasureOfSubLe κ hΔ0 hΔ1 hκ
  have hx : (κ ^ n : Kernel E E) x = (κ ^ n : Kernel E E) ∘ₘ Measure.dirac x :=
    (Measure.dirac_bind (κ ^ n : Kernel E E).measurable x).symm
  have hπ_pow : (κ ^ n : Kernel E E) ∘ₘ π = π := hinv.pow_comp n
  rw [hx, ← hπ_pow]
  have hle := tvDist_pow_comp_le κ (μ := Measure.dirac x) (μ' := π) (by simp) n
  have htv2 : tvDist (Measure.dirac x) π ≤ 2 :=
    tvDist_le_add.trans_eq (by norm_num [Measure.real, measure_univ])
  have hdob : dobrushinCoeff κ ≤ Δ := dobrushinCoeff_le_of_sub_le κ hΔ0 hκ
  have hpow : dobrushinCoeff κ ^ n ≤ Δ ^ n :=
    pow_le_pow_left₀ (dobrushinCoeff_nonneg κ) hdob n
  calc
    tvDist ((κ ^ n : Kernel E E) ∘ₘ Measure.dirac x) ((κ ^ n : Kernel E E) ∘ₘ π)
      ≤ dobrushinCoeff κ ^ n * tvDist (Measure.dirac x) π := hle
    _ ≤ Δ ^ n * 2 := mul_le_mul hpow htv2 tvDist_nonneg (pow_nonneg hΔ0 n)
    _ = 2 * Δ ^ n := mul_comm _ _

/-- **Doob's Uniform Ergodicity Bound** (`main.tex` line 101, `eq0`): for every `x : E`, `n : ℕ`,
and measurable `B`, `|((κ ^ n) x).real B - π.real B| ≤ Δ ^ n`. -/
theorem abs_pow_sub_invariantMeasureOfSubLe_le [Nonempty E] (κ : Kernel E E) [IsMarkovKernel κ]
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hκ : ∀ (x x' : E) ⦃B : Set E⦄, MeasurableSet B → (κ x).real B - (κ x').real B ≤ Δ)
    (x : E) (n : ℕ) {B : Set E} (hB : MeasurableSet B) :
    |((κ ^ n : Kernel E E) x).real B - (invariantMeasureOfSubLe κ hΔ0 hΔ1 hκ).real B| ≤
      Δ ^ n := by
  have h1 := tvDist_pow_invariantMeasureOfSubLe_le κ hΔ0 hΔ1 hκ x n
  rw [tvDist_eq_two_mul_iSup_abs_probReal] at h1
  let S := ⨆ A : {A : Set E // MeasurableSet A},
    |((κ ^ n : Kernel E E) x).real A.1 - (invariantMeasureOfSubLe κ hΔ0 hΔ1 hκ).real A.1|
  have hbdd : BddAbove (Set.range fun A : {A : Set E // MeasurableSet A} ↦
      |((κ ^ n : Kernel E E) x).real A.1 - (invariantMeasureOfSubLe κ hΔ0 hΔ1 hκ).real A.1|) :=
    ⟨1, fun _ ⟨A, hA⟩ ↦ hA ▸ abs_sub_le_iff.mpr
      ⟨by linarith [measureReal_le_one (μ := (κ ^ n : Kernel E E) x) (s := A.1),
          measureReal_nonneg (μ := invariantMeasureOfSubLe κ hΔ0 hΔ1 hκ) (s := A.1)],
       by linarith [measureReal_le_one (μ := invariantMeasureOfSubLe κ hΔ0 hΔ1 hκ) (s := A.1),
          measureReal_nonneg (μ := (κ ^ n : Kernel E E) x) (s := A.1)]⟩⟩
  let bSub : {A : Set E // MeasurableSet A} := ⟨B, hB⟩
  have hle_S : |((κ ^ n : Kernel E E) x).real B -
      (invariantMeasureOfSubLe κ hΔ0 hΔ1 hκ).real B| ≤ S :=
    le_ciSup (f := fun A : {A : Set E // MeasurableSet A} ↦
      |((κ ^ n : Kernel E E) x).real A.1 - (invariantMeasureOfSubLe κ hΔ0 hΔ1 hκ).real A.1|)
      hbdd bSub
  have hS : 2 * S ≤ 2 * Δ ^ n := by simpa only [S] using h1
  linarith

/-- Uniqueness of the invariant probability measure under Doob's uniform contraction bound. -/
theorem unique_invariantMeasureOfSubLe [Nonempty E] (κ : Kernel E E) [IsMarkovKernel κ]
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1)
    (hκ : ∀ (x x' : E) ⦃B : Set E⦄, MeasurableSet B → (κ x).real B - (κ x').real B ≤ Δ)
    {π' : Measure E} [IsProbabilityMeasure π'] (hπ' : κ.Invariant π') :
    π' = invariantMeasureOfSubLe κ hΔ0 hΔ1 hκ := by
  set π := invariantMeasureOfSubLe κ hΔ0 hΔ1 hκ
  have hinv : κ.Invariant π := invariant_invariantMeasureOfSubLe κ hΔ0 hΔ1 hκ
  have hdob : dobrushinCoeff κ ≤ Δ := dobrushinCoeff_le_of_sub_le κ hΔ0 hκ
  have hconv : Tendsto (fun _ : ℕ ↦ tvDist π' π) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ 2 * Δ ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hΔ0 hΔ1).const_mul 2
    refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_) hpow
    rw [← hπ'.pow_comp n, ← hinv.pow_comp n]
    have hle := tvDist_pow_comp_le κ (μ := π') (μ' := π) (by simp) n
    have htv2 : tvDist π' π ≤ 2 :=
      tvDist_le_add.trans_eq (by norm_num [Measure.real, measure_univ])
    have hpow' : dobrushinCoeff κ ^ n ≤ Δ ^ n :=
      pow_le_pow_left₀ (dobrushinCoeff_nonneg κ) hdob n
    calc
      tvDist ((κ ^ n : Kernel E E) ∘ₘ π') ((κ ^ n : Kernel E E) ∘ₘ π)
        ≤ dobrushinCoeff κ ^ n * tvDist π' π := hle
      _ ≤ Δ ^ n * 2 := mul_le_mul hpow' htv2 tvDist_nonneg (pow_nonneg hΔ0 n)
      _ = 2 * Δ ^ n := mul_comm _ _
  exact tvDist_eq_zero_iff.mp (tendsto_nhds_unique tendsto_const_nhds hconv)

section ControlledUE

variable [MeasurableSpace U] [Nonempty E]

omit [Nonempty E] in
private lemma controlledKernel_sub_le_of_UE {P : Kernel (E × U) E} {Δ : ℝ}
    (hUE : UniformErgodicKernel P Δ) (u : E → U) (hu : Measurable u)
    (x x' : E) ⦃B : Set E⦄ (hB : MeasurableSet B) :
    (controlledKernel P u hu x).real B - (controlledKernel P u hu x').real B ≤ Δ := by
  simpa using (uniformErgodicKernel_iff.mp hUE).2.2 x x' (u x) (u x') hB

/-- Unique stationary probability measure `π^u` of `controlledKernel P u hu` under `(UE)`
(`main.tex` lines 99–103). -/
def invariantMeasureUE (P : Kernel (E × U) E) [IsMarkovKernel P]
    (u : E → U) (hu : Measurable u) {Δ : ℝ} (hUE : UniformErgodicKernel P Δ) : Measure E :=
  invariantMeasureOfSubLe (controlledKernel P u hu)
    (uniformErgodicKernel_iff.mp hUE).1 (uniformErgodicKernel_iff.mp hUE).2.1
    (controlledKernel_sub_le_of_UE hUE u hu)

instance isProbabilityMeasure_invariantMeasureUE (P : Kernel (E × U) E) [IsMarkovKernel P]
    (u : E → U) (hu : Measurable u) {Δ : ℝ} (hUE : UniformErgodicKernel P Δ) :
    IsProbabilityMeasure (invariantMeasureUE P u hu hUE) :=
  isProbabilityMeasure_invariantMeasureOfSubLe _
    (uniformErgodicKernel_iff.mp hUE).1 (uniformErgodicKernel_iff.mp hUE).2.1 _

theorem invariant_invariantMeasureUE (P : Kernel (E × U) E) [IsMarkovKernel P]
    (u : E → U) (hu : Measurable u) {Δ : ℝ} (hUE : UniformErgodicKernel P Δ) :
    (controlledKernel P u hu).Invariant (invariantMeasureUE P u hu hUE) :=
  invariant_invariantMeasureOfSubLe _
    (uniformErgodicKernel_iff.mp hUE).1 (uniformErgodicKernel_iff.mp hUE).2.1 _

theorem tvDist_iter_controlledKernel_invariantMeasureUE_le (P : Kernel (E × U) E) [IsMarkovKernel P]
    (u : E → U) (hu : Measurable u) {Δ : ℝ} (hUE : UniformErgodicKernel P Δ)
    (x : E) (n : ℕ) :
    tvDist ((controlledKernel P u hu ^ n : Kernel E E) x) (invariantMeasureUE P u hu hUE) ≤
      2 * Δ ^ n :=
  tvDist_pow_invariantMeasureOfSubLe_le _
    (uniformErgodicKernel_iff.mp hUE).1 (uniformErgodicKernel_iff.mp hUE).2.1 _ x n

/-- Equation `(eq0)` (`main.tex` line 101): `|((P^u)^n)(x, B) - π^u(B)| ≤ Δ^n` for all `x ∈ E`,
`n : ℕ`, and `B ∈ ℰ`. -/
theorem abs_iter_controlledKernel_sub_invariantMeasureUE_le (P : Kernel (E × U) E)
    [IsMarkovKernel P] (u : E → U) (hu : Measurable u) {Δ : ℝ} (hUE : UniformErgodicKernel P Δ)
    (x : E) (n : ℕ) {B : Set E} (hB : MeasurableSet B) :
    |((controlledKernel P u hu ^ n : Kernel E E) x).real B -
      (invariantMeasureUE P u hu hUE).real B| ≤ Δ ^ n :=
  abs_pow_sub_invariantMeasureOfSubLe_le _
    (uniformErgodicKernel_iff.mp hUE).1 (uniformErgodicKernel_iff.mp hUE).2.1 _ x n hB

theorem unique_invariantMeasureUE (P : Kernel (E × U) E) [IsMarkovKernel P]
    (u : E → U) (hu : Measurable u) {Δ : ℝ} (hUE : UniformErgodicKernel P Δ)
    {π' : Measure E} [IsProbabilityMeasure π'] (hπ' : (controlledKernel P u hu).Invariant π') :
    π' = invariantMeasureUE P u hu hUE :=
  unique_invariantMeasureOfSubLe _
    (uniformErgodicKernel_iff.mp hUE).1 (uniformErgodicKernel_iff.mp hUE).2.1 _ hπ'

end ControlledUE

end UniformErgodicity

/-! ### Measurability of Kernel Total Variation and Proposition 2 -/

section KernelTVConvergence

private def cgAlg (E : Type*) [MeasurableSpace E] [MeasurableSpace.CountablyGenerated E] :
    Set (Set E) :=
  ⋃ n : ℕ, {s : Set E |
    MeasurableSet[MeasurableSpace.generateFrom (MeasurableSpace.countablePartition E n)] s}

private lemma countable_cgAlg (E : Type*) [MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] :
    (cgAlg E).Countable := by
  classical
  refine Set.countable_iUnion fun n ↦ ?_
  have hsub : {s : Set E |
      MeasurableSet[MeasurableSpace.generateFrom (MeasurableSpace.countablePartition E n)] s} ⊆
      Set.range (fun S : Finset (MeasurableSpace.countablePartition E n) ↦
        ⋃₀ (S.image Subtype.val : Set (Set E))) := by
    intro s hs
    change MeasurableSet[MeasurableSpace.generateFrom (MeasurableSpace.countablePartition E n)] s
      at hs
    rw [MeasurableSpace.measurableSet_generateFrom_countablePartition_iff] at hs
    obtain ⟨S, hS_sub, rfl⟩ := hs
    refine ⟨S.subtype (· ∈ MeasurableSpace.countablePartition E n), ?_⟩
    ext A
    simp only [Finset.coe_image, Finset.mem_coe, Finset.mem_subtype, Set.mem_image,
      Set.mem_sUnion, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨B, ⟨_, hB⟩, hAB⟩ ↦ ⟨B, hB, hAB⟩,
      fun ⟨B, hB, hAB⟩ ↦ ⟨B, ⟨hS_sub hB, hB⟩, hAB⟩⟩
  exact (Set.countable_range _).mono hsub

private lemma measurableSet_cgAlg {E : Type*} [MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] {s : Set E}
    (hs : s ∈ cgAlg E) : MeasurableSet s := by
  rw [cgAlg, Set.mem_iUnion] at hs
  obtain ⟨n, hn⟩ := hs
  exact MeasurableSpace.generateFrom_countablePartition_le E n s hn

private lemma isSetRing_cgAlg (E : Type*) [MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] :
    IsSetRing (cgAlg E) where
  empty_mem := Set.mem_iUnion.mpr ⟨0, @MeasurableSet.empty E
    (MeasurableSpace.generateFrom (MeasurableSpace.countablePartition E 0))⟩
  union_mem := fun {s t} hs ht ↦ by
    rw [cgAlg, Set.mem_iUnion] at hs ht
    obtain ⟨n₁, hn₁⟩ := hs
    obtain ⟨n₂, hn₂⟩ := ht
    have hmono : Monotone (fun n ↦ MeasurableSpace.generateFrom
        (MeasurableSpace.countablePartition E n)) :=
      monotone_nat_of_le_succ (MeasurableSpace.generateFrom_countablePartition_le_succ E)
    refine Set.mem_iUnion.mpr ⟨max n₁ n₂, ?_⟩
    exact (hmono (le_max_left n₁ n₂) _ hn₁).union (hmono (le_max_right n₁ n₂) _ hn₂)
  sdiff_mem := fun {s t} hs ht ↦ by
    rw [cgAlg, Set.mem_iUnion] at hs ht
    obtain ⟨n₁, hn₁⟩ := hs
    obtain ⟨n₂, hn₂⟩ := ht
    have hmono : Monotone (fun n ↦ MeasurableSpace.generateFrom
        (MeasurableSpace.countablePartition E n)) :=
      monotone_nat_of_le_succ (MeasurableSpace.generateFrom_countablePartition_le_succ E)
    refine Set.mem_iUnion.mpr ⟨max n₁ n₂, ?_⟩
    exact (hmono (le_max_left n₁ n₂) _ hn₁).diff (hmono (le_max_right n₁ n₂) _ hn₂)

private lemma generateFrom_cgAlg (E : Type*) [m : MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] :
    m = MeasurableSpace.generateFrom (cgAlg E) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun s hs ↦ measurableSet_cgAlg hs)
  conv_lhs => rw [← MeasurableSpace.generateFrom_iUnion_countablePartition E]
  refine MeasurableSpace.generateFrom_le fun s hs ↦ ?_
  rw [Set.mem_iUnion] at hs
  obtain ⟨n, hn⟩ := hs
  apply MeasurableSpace.measurableSet_generateFrom
  rw [cgAlg, Set.mem_iUnion]
  exact ⟨n, MeasurableSpace.measurableSet_generateFrom hn⟩

variable {E U : Type*} [MeasurableSpace E]

private lemma etvDist_eq_two_mul_iSup_cgAlg [MeasurableSpace.CountablyGenerated E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (huniv : μ univ = ν univ) :
    etvDist μ ν = 2 * ⨆ s : cgAlg E, (μ s.1 - ν s.1) := by
  classical
  rw [etvDist_eq_two_mul_iSup_sub huniv]
  congr 1
  refine le_antisymm ?_ ?_
  · refine iSup_le fun A ↦ iSup_le fun hA ↦ ?_
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hhalf : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) :=
      ENNReal.ofReal_pos.mpr (div_pos (NNReal.coe_pos.mpr hε) zero_lt_two)
    have huniv_cg : Set.univ ∈ cgAlg E :=
      Set.mem_iUnion.mpr ⟨0, @MeasurableSet.univ E
        (MeasurableSpace.generateFrom (MeasurableSpace.countablePartition E 0))⟩
    obtain ⟨t, ht_mem, ht_lt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      (μ := μ + ν) (isSetRing_cgAlg E)
      ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr huniv_cg, by simp⟩
      (generateFrom_cgAlg E) hA hhalf
    have hμ_symm : μ (symmDiff A t) ≤ ENNReal.ofReal (ε / 2) := by
      rw [symmDiff_comm]
      exact (le_add_right le_rfl).trans ht_lt.le
    have hν_symm : ν (symmDiff t A) ≤ ENNReal.ofReal (ε / 2) :=
      (le_add_left le_rfl).trans ht_lt.le
    have hsub_at : A ⊆ t ∪ symmDiff A t := fun x hx ↦
      if hxt : x ∈ t then Or.inl hxt else Or.inr (Set.mem_symmDiff.mpr (Or.inl ⟨hx, hxt⟩))
    have hsub_ta : t ⊆ A ∪ symmDiff t A := fun x hx ↦
      if hxa : x ∈ A then Or.inl hxa else Or.inr (Set.mem_symmDiff.mpr (Or.inl ⟨hx, hxa⟩))
    have h1 : μ A ≤ μ t + ENNReal.ofReal (ε / 2) :=
      (measure_mono hsub_at).trans ((measure_union_le t _).trans (by gcongr))
    have h2 : ν t ≤ ν A + ENNReal.ofReal (ε / 2) :=
      (measure_mono hsub_ta).trans ((measure_union_le A _).trans (by gcongr))
    have hassoc : (μ t - ν t) + (ν A + ENNReal.ofReal (ε / 2)) + ENNReal.ofReal (ε / 2) =
        ν A + ((μ t - ν t) + (ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2))) := by
      simp only [add_assoc, add_left_comm, add_comm]
    have hdiff : μ A - ν A ≤ (μ t - ν t) + (ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2)) := by
      calc
        μ A - ν A ≤ (μ t + ENNReal.ofReal (ε / 2)) - ν A := tsub_le_tsub_right h1 _
        _ ≤ ((μ t - ν t) + ν t + ENNReal.ofReal (ε / 2)) - ν A := by
            gcongr; exact le_tsub_add
        _ ≤ ((μ t - ν t) + (ν A + ENNReal.ofReal (ε / 2)) + ENNReal.ofReal (ε / 2)) - ν A := by
            gcongr
        _ = (μ t - ν t) + (ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2)) := by
            rw [hassoc]
            exact ENNReal.add_sub_cancel_left (measure_ne_top ν A)
    have hε_eq : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = (ε : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_add (div_nonneg (NNReal.coe_nonneg ε) zero_le_two)
        (div_nonneg (NNReal.coe_nonneg ε) zero_le_two), add_halves, ENNReal.ofReal_coe_nnreal]
    rw [hε_eq] at hdiff
    exact hdiff.trans (add_le_add_left (le_iSup (fun s : cgAlg E ↦ μ s.1 - ν s.1) ⟨t, ht_mem⟩) _)
  · refine iSup_le fun s ↦ ?_
    exact le_iSup₂ (f := fun (A : Set E) (_ : MeasurableSet A) ↦ μ A - ν A)
      s.1 (measurableSet_cgAlg s.2)

/-- On any countably generated measurable space (in particular, any second-countable Borel space),
the extended total-variation distance `y ↦ etvDist (κ₁ y) (κ₂ y)` between two Markov kernels is
measurable. -/
theorem measurable_etvDist_kernel [MeasurableSpace.CountablyGenerated E]
    (κ₁ κ₂ : Kernel E E) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    Measurable (fun y : E ↦ etvDist (κ₁ y) (κ₂ y)) := by
  have : Countable (cgAlg E) := (countable_cgAlg E).to_subtype
  have heq : (fun y : E ↦ etvDist (κ₁ y) (κ₂ y)) =
      fun y : E ↦ 2 * ⨆ s : cgAlg E, (κ₁ y s.1 - κ₂ y s.1) :=
    funext fun y ↦ etvDist_eq_two_mul_iSup_cgAlg (κ₁ y) (κ₂ y) (by simp)
  rw [heq]
  refine Measurable.const_mul (Measurable.iSup fun s ↦ ?_) 2
  exact (κ₁.measurable_coe (measurableSet_cgAlg s.2)).sub
    (κ₂.measurable_coe (measurableSet_cgAlg s.2))

/-- On any countably generated measurable space (in particular, any second-countable Borel space),
the real total-variation distance `y ↦ tvDist (κ₁ y) (κ₂ y)` between two Markov kernels is
measurable. -/
theorem measurable_tvDist_kernel [MeasurableSpace.CountablyGenerated E]
    (κ₁ κ₂ : Kernel E E) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    Measurable (fun y : E ↦ tvDist (κ₁ y) (κ₂ y)) :=
  (measurable_etvDist_kernel κ₁ κ₂).ennreal_toReal

/-- Specialization of `measurable_tvDist_kernel` to second-countable Borel spaces (`main.tex` lines
95 and 209–213). -/
theorem measurable_tvDist_kernel_of_secondCountable [TopologicalSpace E]
    [SecondCountableTopology E] [BorelSpace E]
    (κ₁ κ₂ : Kernel E E) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    Measurable (fun y : E ↦ tvDist (κ₁ y) (κ₂ y)) :=
  measurable_tvDist_kernel κ₁ κ₂

private lemma pow_kernel_real_succ (κ : Kernel E E) [IsMarkovKernel κ]
    (x : E) (k : ℕ) {B : Set E} (hB : MeasurableSet B) :
    ((κ ^ (k + 1) : Kernel E E) x).real B =
      ∫ y, ((κ ^ k : Kernel E E) y).real B ∂(κ x) := by
  have hpow : ((κ ^ (k + 1) : Kernel E E) x) B = ∫⁻ y, (κ ^ k : Kernel E E) y B ∂(κ x) := by
    rw [Kernel.pow_add, pow_one, Kernel.comp_apply]
    exact Measure.bind_apply hB (κ ^ k : Kernel E E).aemeasurable
  rw [Measure.real, hpow]
  have hint_eq : ∫⁻ y, (κ ^ k : Kernel E E) y B ∂(κ x) =
      ∫⁻ y, ENNReal.ofReal (((κ ^ k : Kernel E E) y).real B) ∂(κ x) := by
    refine lintegral_congr fun y ↦ ?_
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ B)]
  rw [hint_eq]
  have hmeas : Measurable (fun y : E ↦ ((κ ^ k : Kernel E E) y).real B) :=
    ((κ ^ k : Kernel E E).measurable_coe hB).ennreal_toReal
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    hmeas.aestronglyMeasurable]

/-- **Proposition 2** (`main.tex` lines 194–219): if
`P^{u_n(x)}(x, ·) → P^{u(x)}(x, ·)` in total variation for every `x ∈ E`, then for every `k : ℕ`
and `x ∈ E`, the `k`-step transition kernels converge in total variation:
`tvDist ((P^{u_n})^k x) ((P^u)^k x) / 2 → 0` as `n → ∞`. -/
theorem tendsto_iter_controlledKernel_tvDist [MeasurableSpace.CountablyGenerated E]
    [MeasurableSpace U] (P : Kernel (E × U) E) [IsMarkovKernel P]
    (u_n : ℕ → E → U) (hu_n : ∀ n, Measurable (u_n n)) (u : E → U) (hu : Measurable u)
    (hconv : ControlKernelConverges P u_n hu_n u hu) (k : ℕ) (x : E) :
    Tendsto
      (fun n ↦ tvDist ((controlledKernel P (u_n n) (hu_n n) ^ k : Kernel E E) x)
        ((controlledKernel P u hu ^ k : Kernel E E) x) / 2)
      atTop (𝓝 0) := by
  induction k generalizing x with
  | zero =>
    simp [Kernel.one_def]
  | succ k ih =>
    let ι := {B : Set E // MeasurableSet B}
    let f_n : ℕ → ι → E → ℝ := fun n B y ↦
      ((controlledKernel P (u_n n) (hu_n n) ^ k : Kernel E E) y).real B.1
    let f : ι → E → ℝ := fun B y ↦
      ((controlledKernel P u hu ^ k : Kernel E E) y).real B.1
    have hsup_eq : ∀ n y, (⨆ B : ι, |f_n n B y - f B y|) =
        tvDist ((controlledKernel P (u_n n) (hu_n n) ^ k : Kernel E E) y)
          ((controlledKernel P u hu ^ k : Kernel E E) y) / 2 := by
      intro n y
      rw [tvDist_eq_two_mul_iSup_abs_probReal]
      ring
    have hstep := tendsto_iSup_abs_integral_sub_integral
      (fun n ↦ controlledKernel P (u_n n) (hu_n n) x)
      (controlledKernel P u hu x) ((controlKernelConverges_iff.mp hconv) x)
      f_n f (a := 0) (b := 1) zero_le_one
      (fun n B ↦ ((controlledKernel P (u_n n) (hu_n n) ^ k : Kernel E E).measurable_coe
        B.2).ennreal_toReal)
      (fun _ _ _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
      (fun _ _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
      (fun n ↦ by
        have heq : (fun y ↦ ⨆ B : ι, |f_n n B y - f B y|) =
            fun y ↦ tvDist ((controlledKernel P (u_n n) (hu_n n) ^ k : Kernel E E) y)
              ((controlledKernel P u hu ^ k : Kernel E E) y) / 2 :=
          funext (hsup_eq n)
        rw [heq]
        exact (measurable_tvDist_kernel _ _).div_const 2)
      (fun y ↦ by
        have heq : (fun n ↦ ⨆ B : ι, |f_n n B y - f B y|) =
            fun n ↦ tvDist ((controlledKernel P (u_n n) (hu_n n) ^ k : Kernel E E) y)
              ((controlledKernel P u hu ^ k : Kernel E E) y) / 2 :=
          funext (fun n ↦ hsup_eq n y)
        rw [heq]
        exact ih y)
    have hgoal_eq : (fun n ↦ ⨆ B : ι, |∫ y, f_n n B y ∂(controlledKernel P (u_n n) (hu_n n) x) -
          ∫ y, f B y ∂(controlledKernel P u hu x)|) =
        fun n ↦ tvDist ((controlledKernel P (u_n n) (hu_n n) ^ (k + 1) : Kernel E E) x)
          ((controlledKernel P u hu ^ (k + 1) : Kernel E E) x) / 2 := by
      ext n
      rw [tvDist_eq_two_mul_iSup_abs_probReal]
      have hcongr : (⨆ B : ι, |∫ y, f_n n B y ∂(controlledKernel P (u_n n) (hu_n n) x) -
            ∫ y, f B y ∂(controlledKernel P u hu x)|) =
          ⨆ B : ι, |((controlledKernel P (u_n n) (hu_n n) ^ (k + 1) : Kernel E E) x).real B.1 -
            ((controlledKernel P u hu ^ (k + 1) : Kernel E E) x).real B.1| := by
        refine iSup_congr fun B ↦ ?_
        rw [pow_kernel_real_succ _ x k B.2, pow_kernel_real_succ _ x k B.2]
      rw [hcongr]
      ring
    rwa [hgoal_eq] at hstep

/-- Supremum-over-events form `(gm)` (`main.tex` line 200) of Proposition 2:
`⨆ (B : Set E) (_ : MeasurableSet B), |((P^{u_n})^k)(x, B) - ((P^u)^k)(x, B)| → 0`. -/
theorem tendsto_iter_controlledKernel_iSup_abs [MeasurableSpace.CountablyGenerated E]
    [MeasurableSpace U] (P : Kernel (E × U) E) [IsMarkovKernel P]
    (u_n : ℕ → E → U) (hu_n : ∀ n, Measurable (u_n n)) (u : E → U) (hu : Measurable u)
    (hconv : ControlKernelConverges P u_n hu_n u hu) (k : ℕ) (x : E) :
    Tendsto
      (fun n ↦ ⨆ (B : Set E) (_ : MeasurableSet B),
        |((controlledKernel P (u_n n) (hu_n n) ^ k : Kernel E E) x).real B -
          ((controlledKernel P u hu ^ k : Kernel E E) x).real B|)
      atTop (𝓝 0) := by
  have heq : (fun n ↦ ⨆ (B : Set E) (_ : MeasurableSet B),
        |((controlledKernel P (u_n n) (hu_n n) ^ k : Kernel E E) x).real B -
          ((controlledKernel P u hu ^ k : Kernel E E) x).real B|) =
      fun n ↦ tvDist ((controlledKernel P (u_n n) (hu_n n) ^ k : Kernel E E) x)
        ((controlledKernel P u hu ^ k : Kernel E E) x) / 2 := by
    ext n
    rw [tvDist_eq_two_mul_iSup_abs_probReal, mul_div_cancel_left₀ _ two_ne_zero]
    let μ₁ := (controlledKernel P (u_n n) (hu_n n) ^ k : Kernel E E) x
    let μ₂ := (controlledKernel P u hu ^ k : Kernel E E) x
    have hpt : ∀ B : Set E, |μ₁.real B - μ₂.real B| ≤ 1 := fun B ↦ abs_sub_le_iff.mpr
      ⟨by linarith [measureReal_le_one (μ := μ₁) (s := B), measureReal_nonneg (μ := μ₂) (s := B)],
       by linarith [measureReal_le_one (μ := μ₂) (s := B), measureReal_nonneg (μ := μ₁) (s := B)]⟩
    have hbdd₁ : BddAbove (Set.range fun A : {A : Set E // MeasurableSet A} ↦
        |μ₁.real A.1 - μ₂.real A.1|) := ⟨1, fun _ ⟨A, hA⟩ ↦ hA ▸ hpt A.1⟩
    have hbdd₂ : ∀ B : Set E, BddAbove (Set.range fun (_ : MeasurableSet B) ↦
        |μ₁.real B - μ₂.real B|) := fun B ↦ ⟨1, fun _ ⟨_, h⟩ ↦ h ▸ hpt B⟩
    have hbdd₃ : BddAbove (Set.range fun B : Set E ↦
        ⨆ (_ : MeasurableSet B), |μ₁.real B - μ₂.real B|) := by
      refine ⟨1, fun _ ⟨B, hB⟩ ↦ hB ▸ ?_⟩
      dsimp only
      by_cases hBm : MeasurableSet B
      · have : Nonempty (MeasurableSet B) := ⟨hBm⟩
        exact ciSup_le fun _ ↦ hpt B
      · have : IsEmpty (MeasurableSet B) := ⟨hBm⟩
        rw [Real.iSup_of_isEmpty]
        exact zero_le_one
    exact le_antisymm
      (ciSup_le fun B ↦ by
        by_cases hB : MeasurableSet B
        · have : Nonempty (MeasurableSet B) := ⟨hB⟩
          exact ciSup_le fun _ ↦ le_ciSup (f := fun A : {A : Set E // MeasurableSet A} ↦
            |μ₁.real A.1 - μ₂.real A.1|) hbdd₁ ⟨B, hB⟩
        · have : IsEmpty (MeasurableSet B) := ⟨hB⟩
          rw [Real.iSup_of_isEmpty]
          exact Real.iSup_nonneg fun A ↦ abs_nonneg _)
      (ciSup_le fun A ↦ by
        have : Nonempty (MeasurableSet A.1) := ⟨A.2⟩
        exact (le_ciSup (f := fun _ : MeasurableSet A.1 ↦
          |μ₁.real A.1 - μ₂.real A.1|) (hbdd₂ A.1) A.2).trans
          (le_ciSup (f := fun B : Set E ↦
            ⨆ (_ : MeasurableSet B), |μ₁.real B - μ₂.real B|) hbdd₃ A.1))
  rw [heq]
  exact tendsto_iter_controlledKernel_tvDist P u_n hu_n u hu hconv k x

end KernelTVConvergence

end Papers.arxiv_2412_00587
