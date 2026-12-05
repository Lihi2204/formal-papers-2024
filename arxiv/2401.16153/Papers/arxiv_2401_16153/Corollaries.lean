module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigori Karagulyan, "On the best constants
   in Khintchine type inequalities for martingales", arXiv:2401.16153,
   https://arxiv.org/abs/2401.16153, DOI: https://doi.org/10.1090/proc/17420. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16153.Defs
public import Papers.arxiv_2401_16153.HaarRademacher
public import Papers.arxiv_2401_16153.Theorem1
public import Papers.arxiv_2401_16153.Theorem2
public import Papers.arxiv_2401_16153.CLTAndExamples
public import PaperLib.Probability.EmpiricalProcess.ExpPowerOrlicz

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Main Theorems and Corollaries (Theorems 1.1–1.2 and Corollaries 1.1–1.4)

This file combines the dyadic reduction (`Theorem1`), the Haar-to-Rademacher reduction
(`Theorem2`), and the Central Limit Theorem and even-moment estimates (`CLTAndExamples`) to
establish all main results of the paper:

1. **Theorem 1.1**: `A_{p,n} = A_{p,n}(Haar)` for `p ≥ 1` (and in particular `p > 2`).
2. **Theorem 1.2**: `A_{p,n} = A_{p,n}(Haar) = A_{p,n}(Rademacher) = ‖n^{-1/2} ∑ r_k‖_p` for
   `p ≥ 3`.
3. **Corollary 1.1**: Sharp finite-`n` Khintchine-type inequality for discrete martingales for
   `p ≥ 3`, with equality for normalized Rademacher sums.
4. **Monotonicity & Asymptotic Bound**: `rademacherUnitNorm p` is monotone in `n` for `p ≥ 3`,
   bounded by the Gaussian constant `khintchineGaussianConst p`, yielding the asymptotic bound
   for general and dyadic martingales.
5. **Corollary 1.2**: Sharp Haar series Khintchine inequality including `h_1 ≡ 1` for `p ≥ 3`,
   proved via dyadic symmetrization on `[0, 1)`.
6. **Corollary 1.3**: Sharp sub-Gaussian exponential moment bound
   `E[exp(t (∑ d_k / ‖S_CWW(d)‖_∞)^2)] ≤ 1 / √(1 - 2t)` for `0 < t < 1 / 2`.
7. **Corollary 1.4**: Sharp `ψ_2`-Orlicz norm bound
   `‖∑ d_k‖_{ψ_2} ≤ √(8 / 3) ‖S_CWW(d)‖_∞`.

All results use only standard Lean axioms.

References: Karagulyan, *On the best constants in Khintchine type inequalities for martingales*,
arXiv:2401.16153, Sections 1.4 and 4.
-/

namespace Papers.arxiv_2401_16153

universe u

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators Nat

public section

/-! ### 1. Theorem 1.1 and Theorem 1.2 -/

private lemma squareFnSup_nonneg {X : Type u} [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    (d : DiscreteMDSystem μ n) : 0 ≤ d.squareFnSup := by
  rw [DiscreteMDSystem.squareFnSup_def]
  exact ENNReal.toReal_nonneg

private lemma bddAbove_haar_ratios_of_pos {p : ℝ} (hp : 0 < p) (n : ℕ) :
    BddAbove {r : ℝ | ∃ a : ℕ → ℝ,
      (haarMDSystem n a).Nontrivial ∧ r = (haarMDSystem n a).ratio p} :=
  ⟨(n : ℝ), by rintro r ⟨a, ha, rfl⟩; exact (haarMDSystem n a).ratio_le_length ha hp⟩

private lemma integrable_finset_sum_cor {X : Type u} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)))

private lemma integral_finset_sum_cor {X : Type u} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    have h1 := hf a (Finset.mem_cons_self a s)
    have h2 := integrable_finset_sum_cor s (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
    simp only [Finset.sum_cons]
    rw [integral_add h1 h2, ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))]

private lemma tendsto_finset_sum_cor {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp only [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)))

/-- **Theorem 1.1** (generalized to `p ≥ 1`): for all `p ≥ 1` and `n : ℕ`, the best Khintchine
constant over all discrete martingale-difference systems equals the best constant over Haar
systems: `A_{p,n} = A_{p,n}(Haar)`. -/
theorem theorem1_A_const_eq_A_haar {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    A_const.{u} p n = A_haar p n := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  refine le_antisymm ?_ (A_haar_le_A_const.{u} hp0 n)
  rw [A_const_eq_A_dyadic.{u} hp n, A_const_prop_def, A_haar_def]
  set Sdyad : Set ℝ := {r : ℝ | ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X)
    (_ : IsProbabilityMeasure μ) (d : DiscreteMDSystem μ n),
    d.filt.IsDyadic ∧ d.Nontrivial ∧ r = d.ratio p}
  set Shaar : Set ℝ := {r : ℝ | ∃ a : ℕ → ℝ,
    (haarMDSystem n a).Nontrivial ∧ r = (haarMDSystem n a).ratio p}
  by_cases hne : Sdyad.Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨_, _, _, _, d, hdyad, hnt, rfl⟩
    obtain ⟨a, _, _, hnt_iff, hratio⟩ := exists_haarMDSystem_of_isDyadic d hdyad
    rw [← hratio p hp0]
    exact le_csSup (bddAbove_haar_ratios_of_pos hp0 n) ⟨a, hnt_iff.mpr hnt, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    by_cases hne' : Shaar.Nonempty
    · rcases hne' with ⟨r, a, hnt, rfl⟩
      exact ((haarMDSystem n a).ratio_nonneg p).trans
        (le_csSup (bddAbove_haar_ratios_of_pos hp0 n) ⟨a, hnt, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne', Real.sSup_empty]

/-- **Theorem 1.1**: for any `p > 2` and `n : ℕ`, `A_{p,n} = A_{p,n}(Haar)`. -/
theorem theorem1 {p : ℝ} (hp : 2 < p) (n : ℕ) :
    A_const.{u} p n = A_haar p n :=
  theorem1_A_const_eq_A_haar.{u} (by linarith) n

/-- **Theorem 1.2**: for any `p ≥ 3` and `n : ℕ`, all four Khintchine constants coincide:
`A_{p,n} = A_{p,n}(Haar) = A_{p,n}(Rademacher) = ‖n^{-1/2} ∑_{k=1}^n r_k‖_p`. -/
theorem theorem2_best_constants {p : ℝ} (hp : 3 ≤ p) (n : ℕ) :
    A_const.{u} p n = A_haar p n ∧
      A_haar p n = A_rademacher p n ∧
      A_rademacher p n = rademacherUnitNorm p n :=
  ⟨theorem1_A_const_eq_A_haar.{u} (by linarith) n,
    (A_haar_eq_rademacherUnitNorm hp n).trans (A_rademacher_eq_rademacherUnitNorm hp n).symm,
    A_rademacher_eq_rademacherUnitNorm hp n⟩

/-! ### 2. Corollary 1.1 (Finite-`n` Khintchine Inequality and Sharpness) -/

/-- **Corollary 1.1 (upper bound)**: for `p ≥ 3` and any discrete martingale-difference system `d`
of length `n` with finite `‖S_CWW(d)‖_∞`,
`‖∑_{k=1}^n d_k‖_p ≤ ‖n^{-1/2} ∑_{k=1}^n r_k‖_p · ‖S_CWW(d)‖_∞`. -/
theorem corollary1_khintchine_bound {X : Type u} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {p : ℝ} (hp : 3 ≤ p) {n : ℕ} (d : DiscreteMDSystem μ n)
    (hfin : d.eSquareFnSup ≠ ∞) :
    d.lpNorm p ≤ rademacherUnitNorm p n * d.squareFnSup := by
  by_cases h0 : d.eSquareFnSup = 0
  · have hlp0 : d.lpNorm p = 0 := by
      rw [DiscreteMDSystem.lpNorm_def,
        eLpNorm_congr_ae (d.sumDiff_ae_eq_zero_of_eSquareFnSup_eq_zero h0), eLpNorm_zero]
      simp
    have hsq0 : d.squareFnSup = 0 := by
      rw [DiscreteMDSystem.squareFnSup_def, h0]; simp
    rw [hlp0, hsq0, mul_zero]
  · have hnt : d.Nontrivial := d.nontrivial_iff.mpr ⟨pos_iff_ne_zero.mpr h0, hfin⟩
    have hconst : A_const.{u} p n = rademacherUnitNorm p n := by
      obtain ⟨h1, h2, h3⟩ := theorem2_best_constants.{u} hp n
      exact h1.trans (h2.trans h3)
    have hratio : d.ratio p ≤ rademacherUnitNorm p n :=
      hconst ▸ ratio_le_A_const hnt (by linarith)
    rw [DiscreteMDSystem.ratio_def, div_le_iff₀ hnt.squareFnSup_pos] at hratio
    exact hratio

private lemma unitRademacherMDSystem_squareFnSup {n : ℕ} (hn : 0 < n) :
    (rademacherMDSystem n (fun _ : Fin n ↦ (Real.sqrt n)⁻¹)).squareFnSup = 1 := by
  rw [rademacherMDSystem_squareFnSup]
  have hsum : ∑ _k : Fin n, ((Real.sqrt n)⁻¹) ^ 2 = 1 := by
    simp only [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
  rw [hsum, Real.sqrt_one]

private lemma unitRademacherMDSystem_lpNorm {p : ℝ} (n : ℕ) :
    (rademacherMDSystem n (fun _ : Fin n ↦ (Real.sqrt n)⁻¹)).lpNorm p = rademacherUnitNorm p n := by
  rw [DiscreteMDSystem.lpNorm_def, rademacherUnitNorm_def]
  congr 2
  funext x
  simp only [DiscreteMDSystem.sumDiff_apply, rademacherMDSystem_diff, Finset.mul_sum]

/-- **Corollary 1.1 (sharpness)**: equality holds in the finite-`n` Khintchine bound for the
normalized Rademacher martingale-difference system `d_k = r_k / √n`. -/
theorem corollary1_sharp {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 0 < n) :
    let d := rademacherMDSystem n (fun _ : Fin n ↦ (Real.sqrt n)⁻¹)
    d.lpNorm p = rademacherUnitNorm p n * d.squareFnSup := by
  intro d
  have hsq : d.squareFnSup = 1 := unitRademacherMDSystem_squareFnSup hn
  rw [hsq, mul_one, rademacherMDSystem_lpNorm_eq_cube hp, rademacherUnitNorm_eq_cube hp,
    BooleanFunction.integral_uniformCubeMeasure_eq_sum, Fintype.card_fin, smul_eq_mul, inv_pow]
  congr 2
  refine Finset.sum_congr (Finset.ext fun _ ↦ by simp) (fun ε _ ↦ ?_)
  congr 2
  rw [MeasureTheory.rademacherSum_def, Finset.mul_sum]

/-! ### 3. Monotonicity and Asymptotic Khintchine Bounds -/

/-- For `p ≥ 3`, the normalized Rademacher `L^p` norm `‖n^{-1/2} ∑_{k=1}^n r_k‖_p` is monotone
increasing in `n`. -/
theorem rademacherUnitNorm_mono {p : ℝ} (hp : 3 ≤ p) : Monotone (rademacherUnitNorm p) := by
  refine monotone_nat_of_le_succ (fun n ↦ ?_)
  obtain ⟨h1, h2, h3⟩ := theorem2_best_constants.{0} hp n
  obtain ⟨h1', h2', h3'⟩ := theorem2_best_constants.{0} hp (n + 1)
  rw [← h3, ← h2, ← h1, ← h3', ← h2', ← h1']
  exact A_const_le_succ.{0} (by linarith) n

/-- For `p ≥ 3` and every `n : ℕ`, `‖n^{-1/2} ∑_{k=1}^n r_k‖_p ≤ khintchineGaussianConst p`. -/
theorem rademacherUnitNorm_le_khintchineGaussianConst {p : ℝ} (hp : 3 ≤ p) (n : ℕ) :
    rademacherUnitNorm p n ≤ khintchineGaussianConst p :=
  (rademacherUnitNorm_mono hp).ge_of_tendsto (tendsto_rademacherUnitNorm (by linarith)) n

/-- Asymptotic Khintchine-type inequality for general discrete martingale-difference systems:
for `p ≥ 3`, `‖∑_{k=1}^n d_k‖_p ≤ √2 (Γ((p + 1) / 2) / √π)^{1/p} · ‖S_CWW(d)‖_∞`. -/
theorem asymptotic_khintchine_bound {X : Type u} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {p : ℝ} (hp : 3 ≤ p) {n : ℕ} (d : DiscreteMDSystem μ n)
    (hfin : d.eSquareFnSup ≠ ∞) :
    d.lpNorm p ≤ khintchineGaussianConst p * d.squareFnSup :=
  (corollary1_khintchine_bound hp d hfin).trans
    (mul_le_mul_of_nonneg_right (rademacherUnitNorm_le_khintchineGaussianConst hp n)
      (squareFnSup_nonneg d))

/-- Asymptotic Khintchine-type inequality for dyadic martingale-difference systems with the
classical square function `S(d)` replacing `S_CWW(d)`. -/
theorem dyadic_asymptotic_khintchine_bound {X : Type u} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {p : ℝ} (hp : 3 ≤ p) {n : ℕ} (d : DiscreteMDSystem μ n)
    (hdyad : d.filt.IsDyadic) (hfin : d.eSquareFnSup ≠ ∞) :
    d.lpNorm p ≤ khintchineGaussianConst p * (eLpNorm d.classicalSquareFn ∞ μ).toReal := by
  have hmeas : Measurable d.classicalSquareFn := by
    have hfun : d.classicalSquareFn = fun x ↦ Real.sqrt (∑ k : Fin n, (d.diff k x) ^ 2) :=
      funext d.classicalSquareFn_def
    rw [hfun]
    exact Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum _ (fun k _ ↦ (d.measurable_diff k).pow_const 2))
  have heq_fn : (fun x : X ↦ ‖d.classicalSquareFn x‖ₑ) = d.eCwwSquareFn := by
    funext x
    rw [Real.eNorm_eq_ofReal (by rw [d.classicalSquareFn_def]; exact Real.sqrt_nonneg _),
      DiscreteMDSystem.eCwwSquareFn_def, DiscreteMDSystem.classicalSquareFn_def, Real.sqrt_eq_rpow]
    have hterm : ∀ k : Fin n, (d.eStepMax k x) ^ 2 = ENNReal.ofReal (d.diff k x ^ 2) := fun k ↦ by
      rw [d.eStepMax_eq_abs_diff_of_dyadic hdyad k x, sq, ← ENNReal.ofReal_mul (abs_nonneg _),
        abs_mul_abs_self, sq]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ sq_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg (fun k _ ↦ sq_nonneg _)) (by norm_num)]
  have hsup_eq : d.squareFnSup = (eLpNorm d.classicalSquareFn ∞ μ).toReal := by
    rw [DiscreteMDSystem.squareFnSup_def, DiscreteMDSystem.eSquareFnSup_def,
      eLpNorm_exponent_top hmeas.aestronglyMeasurable, eLpNormEssSup, heq_fn]
  rw [← hsup_eq]
  exact asymptotic_khintchine_bound hp d hfin

/-! ### 4. Corollary 1.2 (Haar Series Khintchine Inequality Including `h_1`) -/

/-- The doubling map `x ↦ (2x) mod 1` on `UnitIco`. -/
private noncomputable def doublingMap (x : UnitIco) : UnitIco :=
  if h : x.1 < 1 / 2 then
    ⟨2 * x.1, by linarith [x.2.1], by linarith⟩
  else
    ⟨2 * x.1 - 1, by linarith, by linarith [x.2.2]⟩

private lemma doublingMap_val_of_lt {x : UnitIco} (hx : x.1 < 1 / 2) :
    (doublingMap x).1 = 2 * x.1 := by
  simp only [doublingMap, hx, ↓reduceDIte]

private lemma doublingMap_val_of_not_lt {x : UnitIco} (hx : ¬ x.1 < 1 / 2) :
    (doublingMap x).1 = 2 * x.1 - 1 := by
  simp only [doublingMap, hx, ↓reduceDIte]

private lemma measurable_doublingMap : Measurable doublingMap := by
  have hval : Measurable (fun x : UnitIco ↦ (doublingMap x).1) := by
    have hfun : (fun x : UnitIco ↦ (doublingMap x).1) =
        fun x : UnitIco ↦ if x.1 < 1 / 2 then 2 * x.1 else 2 * x.1 - 1 := by
      funext x
      by_cases hx : x.1 < 1 / 2
      · rw [doublingMap_val_of_lt hx]; simp only [hx, ↓reduceIte]
      · rw [doublingMap_val_of_not_lt hx]; simp only [hx, ↓reduceIte]
    rw [hfun]
    exact Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
      (measurable_const.mul measurable_subtype_coe)
      ((measurable_const.mul measurable_subtype_coe).sub measurable_const)
  exact hval.subtype_mk

private lemma measurePreserving_doublingMap :
    MeasurePreserving doublingMap unitIcoMeasure unitIcoMeasure := by
  refine ⟨measurable_doublingMap, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_doublingMap hs,
    unitIcoMeasure_apply (hs.preimage measurable_doublingMap), unitIcoMeasure_apply hs]
  set A : Set ℝ := Subtype.val '' s
  have hA_meas : MeasurableSet A := measurableEmbedding_unitIco_val.measurableSet_image.mpr hs
  have hA_sub : A ⊆ Set.Ico (0 : ℝ) 1 := by rintro _ ⟨x, _, rfl⟩; exact x.2
  set L : Set ℝ := (fun t : ℝ ↦ 2 * t) ⁻¹' A
  set R : Set ℝ := (fun t : ℝ ↦ 2 * t - 1) ⁻¹' A
  have hR_meas : MeasurableSet R := hA_meas.preimage ((measurable_const.mul measurable_id).sub
    measurable_const)
  have hLR_disj : Disjoint L R := by
    rw [Set.disjoint_left]
    intro t htL htR
    have h1 := hA_sub htL
    have h2 := hA_sub htR
    linarith [h1.2, h2.1]
  have himg : Subtype.val '' (doublingMap ⁻¹' s) = L ∪ R := by
    ext t
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_union, L, R]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hlt : x.1 < 1 / 2
      · exact Or.inl ⟨doublingMap x, hx, doublingMap_val_of_lt hlt⟩
      · exact Or.inr ⟨doublingMap x, hx, doublingMap_val_of_not_lt hlt⟩
    · rintro (⟨y, hys, hyt⟩ | ⟨y, hys, hyt⟩)
      · have ht0 : 0 ≤ t := by linarith [y.2.1]
        have ht12 : t < 1 / 2 := by linarith [y.2.2]
        refine ⟨⟨t, ht0, by linarith⟩, ?_, rfl⟩
        have hEq : doublingMap ⟨t, ht0, by linarith⟩ = y :=
          Subtype.ext ((doublingMap_val_of_lt ht12).trans hyt.symm)
        rwa [hEq]
      · have ht12 : 1 / 2 ≤ t := by linarith [y.2.1]
        have ht1 : t < 1 := by linarith [y.2.2]
        refine ⟨⟨t, by linarith, ht1⟩, ?_, rfl⟩
        have hEq : doublingMap ⟨t, by linarith, ht1⟩ = y :=
          Subtype.ext ((doublingMap_val_of_not_lt (not_lt.mpr ht12)).trans hyt.symm)
        rwa [hEq]
  have hinv2 : ENNReal.ofReal |(2 : ℝ)⁻¹| = (2 : ℝ≥0∞)⁻¹ := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  have hvolL : volume L = (2 : ℝ≥0∞)⁻¹ * volume A := by
    dsimp only [L]
    rw [Real.volume_preimage_mul_left (by norm_num : (2 : ℝ) ≠ 0), hinv2]
  have hvolR : volume R = (2 : ℝ≥0∞)⁻¹ * volume A := by
    have hReq : R = (fun t : ℝ ↦ 2 * t) ⁻¹' ((fun u : ℝ ↦ (-1 : ℝ) + u) ⁻¹' A) := by
      ext t
      simp only [Set.mem_preimage, R]
      rw [show (-1 : ℝ) + 2 * t = 2 * t - 1 by ring]
    rw [hReq, Real.volume_preimage_mul_left (by norm_num : (2 : ℝ) ≠ 0), hinv2,
      measure_preimage_add volume (-1 : ℝ) A]
  rw [himg, measure_union hLR_disj hR_meas, hvolL, hvolR, ← add_mul, ENNReal.inv_two_add_inv_two,
    one_mul]

private lemma haarFun_left_half {r j : ℕ} (hj : j < 2 ^ r) (x : UnitIco) :
    haarFun (2 ^ (r + 1) + j + 1) x.1 = haarFun (2 ^ r + j + 1) (2 * x.1) := by
  have hj' : j < 2 ^ (r + 1) := lt_trans hj (by rw [pow_succ]; omega)
  rw [haarFun_two_pow_add hj', haarFun_two_pow_add hj]
  have hiff : ∀ m : ℕ, x.1 ∈ dyadicIco (r + 2) m ↔ 2 * x.1 ∈ dyadicIco (r + 1) m := fun m ↦ by
    simp only [mem_dyadicIco]
    have hpow : (2 : ℝ) ^ (r + 2) = 2 * (2 : ℝ) ^ (r + 1) := by rw [pow_succ]; ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (r + 1) := by positivity
    rw [hpow]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor
    · rw [div_le_iff₀ hpos]; rw [div_le_iff₀ (by positivity)] at h1; linarith
    · rw [lt_div_iff₀ hpos]; rw [lt_div_iff₀ (by positivity)] at h2; linarith
    · rw [div_le_iff₀ (by positivity)]; rw [div_le_iff₀ hpos] at h1; linarith
    · rw [lt_div_iff₀ (by positivity)]; rw [lt_div_iff₀ hpos] at h2; linarith
  have h1 : (dyadicIco (r + 2) (2 * j)).indicator (fun _ ↦ (1 : ℝ)) x.1 =
      (dyadicIco (r + 1) (2 * j)).indicator (fun _ ↦ (1 : ℝ)) (2 * x.1) := by
    by_cases h : x.1 ∈ dyadicIco (r + 2) (2 * j)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hiff _).mp h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hiff _).mpr h)]
  have h2 : (dyadicIco (r + 2) (2 * j + 1)).indicator (fun _ ↦ (1 : ℝ)) x.1 =
      (dyadicIco (r + 1) (2 * j + 1)).indicator (fun _ ↦ (1 : ℝ)) (2 * x.1) := by
    by_cases h : x.1 ∈ dyadicIco (r + 2) (2 * j + 1)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hiff _).mp h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hiff _).mpr h)]
  rw [h1, h2]

private lemma haarFun_left_half_vanish {r j : ℕ} (hj : j < 2 ^ r) {x : UnitIco}
    (hx : 1 / 2 ≤ x.1) : haarFun (2 ^ (r + 1) + j + 1) x.1 = 0 := by
  have hj' : j < 2 ^ (r + 1) := lt_trans hj (by rw [pow_succ]; omega)
  refine haarFun_eq_zero_of_notMem hj' (fun hmem ↦ ?_)
  rw [mem_dyadicIco] at hmem
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (r + 1) := by positivity
  have hle : ((j : ℝ) + 1) / (2 : ℝ) ^ (r + 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2), pow_succ]
    have hj1 : (j : ℝ) + 1 ≤ (2 : ℝ) ^ r := by exact_mod_cast hj
    linarith
  linarith [hmem.2]

private lemma haarFun_right_half {r j : ℕ} (hj : j < 2 ^ r) (x : UnitIco) :
    haarFun (2 ^ (r + 1) + (2 ^ r + j) + 1) x.1 = haarFun (2 ^ r + j + 1) (2 * x.1 - 1) := by
  have hj' : 2 ^ r + j < 2 ^ (r + 1) := by rw [pow_succ]; omega
  rw [haarFun_two_pow_add hj', haarFun_two_pow_add hj]
  have hiff : ∀ m : ℕ,
      x.1 ∈ dyadicIco (r + 2) (2 ^ (r + 1) + m) ↔ 2 * x.1 - 1 ∈ dyadicIco (r + 1) m := fun m ↦ by
    simp only [mem_dyadicIco]
    have hpow : (2 : ℝ) ^ (r + 2) = 2 * (2 : ℝ) ^ (r + 1) := by rw [pow_succ]; ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (r + 1) := by positivity
    push_cast
    rw [hpow]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor
    · rw [div_le_iff₀ hpos]; rw [div_le_iff₀ (by positivity)] at h1; linarith
    · rw [lt_div_iff₀ hpos]; rw [lt_div_iff₀ (by positivity)] at h2; linarith
    · rw [div_le_iff₀ (by positivity)]; rw [div_le_iff₀ hpos] at h1; linarith
    · rw [lt_div_iff₀ (by positivity)]; rw [lt_div_iff₀ hpos] at h2; linarith
  have he1 : 2 * (2 ^ r + j) = 2 ^ (r + 1) + 2 * j := by rw [pow_succ]; ring
  rw [he1, add_assoc (2 ^ (r + 1)) (2 * j) 1]
  have h1 : (dyadicIco (r + 2) (2 ^ (r + 1) + 2 * j)).indicator (fun _ ↦ (1 : ℝ)) x.1 =
      (dyadicIco (r + 1) (2 * j)).indicator (fun _ ↦ (1 : ℝ)) (2 * x.1 - 1) := by
    by_cases h : x.1 ∈ dyadicIco (r + 2) (2 ^ (r + 1) + 2 * j)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hiff _).mp h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hiff _).mpr h)]
  have h2 : (dyadicIco (r + 2) (2 ^ (r + 1) + (2 * j + 1))).indicator (fun _ ↦ (1 : ℝ)) x.1 =
      (dyadicIco (r + 1) (2 * j + 1)).indicator (fun _ ↦ (1 : ℝ)) (2 * x.1 - 1) := by
    by_cases h : x.1 ∈ dyadicIco (r + 2) (2 ^ (r + 1) + (2 * j + 1))
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hiff _).mp h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hiff _).mpr h)]
  rw [h1, h2]

private lemma haarFun_right_half_vanish {r j : ℕ} (hj : j < 2 ^ r) {x : UnitIco}
    (hx : x.1 < 1 / 2) : haarFun (2 ^ (r + 1) + (2 ^ r + j) + 1) x.1 = 0 := by
  have hj' : 2 ^ r + j < 2 ^ (r + 1) := by rw [pow_succ]; omega
  refine haarFun_eq_zero_of_notMem hj' (fun hmem ↦ ?_)
  rw [mem_dyadicIco] at hmem
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (r + 1) := by positivity
  have hge : 1 / 2 ≤ ((2 ^ r + j : ℕ) : ℝ) / (2 : ℝ) ^ (r + 1) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hpos, pow_succ]
    push_cast
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  linarith [hmem.1]

private lemma nat_log_two_pow_add_cor {k j : ℕ} (hj : j < 2 ^ k) :
    Nat.log 2 (2 ^ k + j) = k := by
  rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by positivity⟩)]
  exact ⟨Nat.le_add_right _ _, by rw [pow_succ]; omega⟩

/-- **Corollary 1.2**: for `p ≥ 3`, every finite Haar series (including the constant function
`h_1 ≡ 1`) satisfies the sharp asymptotic Khintchine inequality
`‖∑_{k=1}^n a_k h_k‖_p ≤ √2 (Γ((p + 1) / 2) / √π)^{1/p} · ‖(∑_{k=1}^n a_k^2 h_k^2)^{1/2}‖_∞`. -/
theorem corollary2_haar_inequality {p : ℝ} (hp : 3 ≤ p) (n : ℕ) (a : ℕ → ℝ) :
    (eLpNorm (fun x : UnitIco ↦ ∑ k ∈ Finset.Icc 1 n, a k * haarFun k x.1)
      (ENNReal.ofReal p) unitIcoMeasure).toReal ≤
    khintchineGaussianConst p *
      (eLpNorm (fun x : UnitIco ↦ Real.sqrt (∑ k ∈ Finset.Icc 1 n, (a k * haarFun k x.1) ^ 2))
        ∞ unitIcoMeasure).toReal := by
  let a' : ℕ → ℝ := fun k ↦ if k ≤ n then a k else 0
  let b : ℕ → ℝ := fun m ↦
    if m = 2 then a' 1
    else if 3 ≤ m then
      let l := Nat.log 2 (m - 1)
      let j := m - 1 - 2 ^ l
      if j < 2 ^ (l - 1) then a' (2 ^ (l - 1) + j + 1)
      else -a' (2 ^ (l - 1) + (j - 2 ^ (l - 1)) + 1)
    else 0
  let d := haarMDSystem (n + 1) b
  let d' := haarMDSystem n a'
  have hb2 : b 2 = a' 1 := by simp [b]
  have hb_left : ∀ {r j : ℕ}, j < 2 ^ r → b (2 ^ (r + 1) + j + 1) = a' (2 ^ r + j + 1) := by
    intro r j hj
    have hj' : j < 2 ^ (r + 1) := lt_trans hj (by rw [pow_succ]; omega)
    have hge3 : 3 ≤ 2 ^ (r + 1) + j + 1 := by
      have : 2 ≤ 2 ^ (r + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := r); omega
      omega
    have hne2 : 2 ^ (r + 1) + j + 1 ≠ 2 := by omega
    have hlog : Nat.log 2 (2 ^ (r + 1) + j) = r + 1 := nat_log_two_pow_add_cor hj'
    dsimp only [b]
    simp only [hne2, hge3, ↓reduceIte, Nat.add_sub_cancel, hlog, Nat.add_sub_cancel_left, hj]
  have hb_right : ∀ {r j : ℕ}, j < 2 ^ r →
      b (2 ^ (r + 1) + (2 ^ r + j) + 1) = -a' (2 ^ r + j + 1) := by
    intro r j hj
    have hj' : 2 ^ r + j < 2 ^ (r + 1) := by rw [pow_succ]; omega
    have hge3 : 3 ≤ 2 ^ (r + 1) + (2 ^ r + j) + 1 := by
      have : 2 ≤ 2 ^ (r + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := r); omega
      omega
    have hne2 : 2 ^ (r + 1) + (2 ^ r + j) + 1 ≠ 2 := by omega
    have hlog : Nat.log 2 (2 ^ (r + 1) + (2 ^ r + j)) = r + 1 := nat_log_two_pow_add_cor hj'
    have hnotlt : ¬ (2 ^ r + j < 2 ^ r) := by omega
    dsimp only [b]
    simp only [hne2, hge3, ↓reduceIte, Nat.add_sub_cancel, hlog, Nat.add_sub_cancel_left, hnotlt]
  have hdiff0 : ∀ x : UnitIco, d.diff 0 x = if x.1 < 1 / 2 then a' 1 else -a' 1 := fun x ↦ by
    simp only [d, haarMDSystem_diff, Fin.val_zero, pow_zero, Finset.range_one, Finset.sum_singleton,
      add_zero, show (1 : ℕ) + 1 = 2 from rfl, hb2]
    by_cases hx : x.1 < 1 / 2
    · have hmem : x.1 ∈ dyadicIco 1 0 := by rw [mem_dyadicIco]; norm_num; exact ⟨x.2.1, hx⟩
      have hh : haarFun 2 x.1 = 1 := haarFun_eq_one_of_mem_left (k := 0) (j := 0) (by norm_num) hmem
      rw [hh, mul_one]; simp only [hx, ↓reduceIte]
    · have hmem : x.1 ∈ dyadicIco 1 1 := by
        rw [mem_dyadicIco]; norm_num; exact ⟨not_lt.mp hx, x.2.2⟩
      have hh : haarFun 2 x.1 = -1 :=
        haarFun_eq_neg_one_of_mem_right (k := 0) (j := 0) (by norm_num) hmem
      rw [hh, mul_neg_one]; simp only [hx, ↓reduceIte]
  have hdiff_succ : ∀ (r : Fin n) (x : UnitIco),
      d.diff r.succ x = if x.1 < 1 / 2 then d'.diff r (doublingMap x)
        else -d'.diff r (doublingMap x) := fun r x ↦ by
    simp only [d, d', haarMDSystem_diff, Fin.val_succ]
    have hrange : Finset.range (2 ^ (r.1 + 1)) = Finset.range (2 ^ r.1 + 2 ^ r.1) := by
      rw [pow_succ]; ring_nf
    rw [hrange, Finset.sum_range_add]
    by_cases hx : x.1 < 1 / 2
    · have h1 : ∑ j ∈ Finset.range (2 ^ r.1),
          b (2 ^ (r.1 + 1) + j + 1) * haarFun (2 ^ (r.1 + 1) + j + 1) x.1 =
        ∑ j ∈ Finset.range (2 ^ r.1),
          a' (2 ^ r.1 + j + 1) * haarFun (2 ^ r.1 + j + 1) (doublingMap x).1 := by
        refine Finset.sum_congr rfl (fun j hj ↦ ?_)
        have hj' := Finset.mem_range.mp hj
        rw [hb_left hj', haarFun_left_half hj' x, doublingMap_val_of_lt hx]
      have h2 : ∑ j ∈ Finset.range (2 ^ r.1),
          b (2 ^ (r.1 + 1) + (2 ^ r.1 + j) + 1) *
            haarFun (2 ^ (r.1 + 1) + (2 ^ r.1 + j) + 1) x.1 = 0 :=
        Finset.sum_eq_zero (fun j hj ↦ by
          rw [haarFun_right_half_vanish (Finset.mem_range.mp hj) hx, mul_zero])
      rw [h1, h2, add_zero]; simp only [hx, ↓reduceIte]
    · have hx' : 1 / 2 ≤ x.1 := not_lt.mp hx
      have h1 : ∑ j ∈ Finset.range (2 ^ r.1),
          b (2 ^ (r.1 + 1) + j + 1) * haarFun (2 ^ (r.1 + 1) + j + 1) x.1 = 0 :=
        Finset.sum_eq_zero (fun j hj ↦ by
          rw [haarFun_left_half_vanish (Finset.mem_range.mp hj) hx', mul_zero])
      have h2 : ∑ j ∈ Finset.range (2 ^ r.1),
          b (2 ^ (r.1 + 1) + (2 ^ r.1 + j) + 1) *
            haarFun (2 ^ (r.1 + 1) + (2 ^ r.1 + j) + 1) x.1 =
        -∑ j ∈ Finset.range (2 ^ r.1),
          a' (2 ^ r.1 + j + 1) * haarFun (2 ^ r.1 + j + 1) (doublingMap x).1 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun j hj ↦ ?_)
        have hj' := Finset.mem_range.mp hj
        rw [hb_right hj', haarFun_right_half hj' x, neg_mul, doublingMap_val_of_not_lt hx]
      rw [h1, h2, zero_add]; simp only [hx, ↓reduceIte]
  let F : UnitIco → ℝ := fun y ↦ ∑ k ∈ Finset.Icc 1 n, a k * haarFun k y.1
  let G : UnitIco → ℝ := fun y ↦ Real.sqrt (∑ k ∈ Finset.Icc 1 n, (a k * haarFun k y.1) ^ 2)
  have hF_eq : ∀ y : UnitIco, F y = a' 1 + d'.sumDiff y := fun y ↦ by
    rw [haarMDSystem_sumDiff]
    have hle : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
    have h1 : F y = ∑ k ∈ Finset.Icc 1 (2 ^ n), a' k * haarFun k y.1 := by
      calc F y = ∑ k ∈ Finset.Icc 1 n, a' k * haarFun k y.1 :=
            Finset.sum_congr rfl (fun k hk ↦ by simp [a', (Finset.mem_Icc.mp hk).2])
        _ = ∑ k ∈ Finset.Icc 1 (2 ^ n), a' k * haarFun k y.1 := by
            refine Finset.sum_subset (Finset.Icc_subset_Icc_right hle) (fun k hk hkn ↦ ?_)
            have hgt : ¬ k ≤ n := fun h ↦ hkn (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, h⟩)
            simp [a', hgt]
    have hsplit : Finset.Icc 1 (2 ^ n) = insert 1 (Finset.Icc 2 (2 ^ n)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      have := Nat.one_le_two_pow (n := n)
      omega
    rw [h1, hsplit, Finset.sum_insert (by simp), haarFun_one, mul_one]
  have hG_sq : ∀ y : UnitIco, (G y) ^ 2 = (a' 1) ^ 2 + (d'.cwwSquareFn y) ^ 2 := fun y ↦ by
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)), haarMDSystem_cwwSquareFn_sq]
    have hle : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
    have h1 : ∑ k ∈ Finset.Icc 1 n, (a k * haarFun k y.1) ^ 2 =
        ∑ k ∈ Finset.Icc 1 (2 ^ n), (a' k * haarFun k y.1) ^ 2 := by
      calc ∑ k ∈ Finset.Icc 1 n, (a k * haarFun k y.1) ^ 2
          = ∑ k ∈ Finset.Icc 1 n, (a' k * haarFun k y.1) ^ 2 :=
            Finset.sum_congr rfl (fun k hk ↦ by simp [a', (Finset.mem_Icc.mp hk).2])
        _ = ∑ k ∈ Finset.Icc 1 (2 ^ n), (a' k * haarFun k y.1) ^ 2 := by
            refine Finset.sum_subset (Finset.Icc_subset_Icc_right hle) (fun k hk hkn ↦ ?_)
            have hgt : ¬ k ≤ n := fun h ↦ hkn (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, h⟩)
            simp [a', hgt]
    have hsplit : Finset.Icc 1 (2 ^ n) = insert 1 (Finset.Icc 2 (2 ^ n)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      have := Nat.one_le_two_pow (n := n)
      omega
    rw [h1, hsplit, Finset.sum_insert (by simp), haarFun_one, mul_one]
  have hsum_abs : ∀ x : UnitIco, |d.sumDiff x| = |F (doublingMap x)| := fun x ↦ by
    rw [DiscreteMDSystem.sumDiff_apply, Fin.sum_univ_succ, hdiff0, hF_eq]
    by_cases hx : x.1 < 1 / 2
    · simp only [hx, ↓reduceIte, hdiff_succ, DiscreteMDSystem.sumDiff_apply]
    · simp only [hx, ↓reduceIte, hdiff_succ, Finset.sum_neg_distrib]
      rw [show -a' 1 + -∑ i : Fin n, d'.diff i (doublingMap x) =
          -(a' 1 + d'.sumDiff (doublingMap x)) by rw [DiscreteMDSystem.sumDiff_apply]; ring,
        abs_neg]
  have hcww_eq : ∀ x : UnitIco, d.eCwwSquareFn x = ‖G (doublingMap x)‖ₑ := fun x ↦ by
    have hd_dyad : d.filt.IsDyadic := by
      dsimp only [d]; rw [haarMDSystem_filt]; exact dyadicPartitionFiltration_isDyadic (n + 1)
    have hd'_dyad : d'.filt.IsDyadic := by
      dsimp only [d']; rw [haarMDSystem_filt]; exact dyadicPartitionFiltration_isDyadic n
    have hsq_eq : ∑ k : Fin (n + 1), (d.diff k x) ^ 2 = (G (doublingMap x)) ^ 2 := by
      rw [Fin.sum_univ_succ, hdiff0, hG_sq,
        d'.cwwSquareFn_eq_classicalSquareFn_of_dyadic hd'_dyad,
        DiscreteMDSystem.classicalSquareFn_def,
        Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))]
      by_cases hx : x.1 < 1 / 2
      · simp only [hx, ↓reduceIte, hdiff_succ]
      · simp only [hx, ↓reduceIte, hdiff_succ, neg_sq]
    rw [DiscreteMDSystem.eCwwSquareFn_def, Real.eNorm_eq_ofReal (Real.sqrt_nonneg _)]
    have hterm : ∀ k : Fin (n + 1), (d.eStepMax k x) ^ 2 = ENNReal.ofReal (d.diff k x ^ 2) :=
      fun k ↦ by
        rw [d.eStepMax_eq_abs_diff_of_dyadic hd_dyad k x, sq, ← ENNReal.ofReal_mul (abs_nonneg _),
          abs_mul_abs_self, sq]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ sq_nonneg _), hsq_eq,
      ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (Real.sqrt_nonneg _)]
  have hF_meas : Measurable F :=
    Finset.measurable_sum _ (fun k _ ↦ measurable_const.mul
      ((measurable_haarFun k).comp measurable_subtype_coe))
  have hG_meas : Measurable G :=
    Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum _ (fun k _ ↦ (measurable_const.mul
        ((measurable_haarFun k).comp measurable_subtype_coe)).pow_const 2))
  have hlp_eq : d.lpNorm p = (eLpNorm F (ENNReal.ofReal p) unitIcoMeasure).toReal := by
    rw [DiscreteMDSystem.lpNorm_def]
    congr 1
    have hcongr : eLpNorm d.sumDiff (ENNReal.ofReal p) unitIcoMeasure =
        eLpNorm (F ∘ doublingMap) (ENNReal.ofReal p) unitIcoMeasure := by
      refine eLpNorm_congr_norm_ae d.measurable_sumDiff.aestronglyMeasurable
        (hF_meas.comp measurable_doublingMap).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun x ↦ ?_))
      simpa only [Real.norm_eq_abs, Function.comp_apply] using hsum_abs x
    rw [hcongr, eLpNorm_comp_measurePreserving hF_meas.aestronglyMeasurable
      measurePreserving_doublingMap]
  have heSup_eq : d.eSquareFnSup = eLpNorm G ∞ unitIcoMeasure := by
    rw [DiscreteMDSystem.eSquareFnSup_def,
      show d.eCwwSquareFn = fun x ↦ ‖(G ∘ doublingMap) x‖ₑ from funext hcww_eq,
      show essSup (fun x ↦ ‖(G ∘ doublingMap) x‖ₑ) unitIcoMeasure =
        eLpNormEssSup (G ∘ doublingMap) unitIcoMeasure from rfl,
      ← eLpNorm_exponent_top (hG_meas.comp measurable_doublingMap).aestronglyMeasurable,
      eLpNorm_comp_measurePreserving hG_meas.aestronglyMeasurable measurePreserving_doublingMap]
  have hfin : d.eSquareFnSup ≠ ∞ := by
    rw [heSup_eq, eLpNorm_exponent_top hG_meas.aestronglyMeasurable]
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (eLpNormEssSup_le_of_ae_bound (C := Real.sqrt (∑ k ∈ Finset.Icc 1 n, (a k) ^ 2))
        (Filter.Eventually.of_forall (fun y ↦ ?_)))
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum (fun k _ ↦ ?_))
    rw [mul_pow]
    have h1 : haarFun k y.1 ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_haarFun_le_one k y.1, abs_nonneg (haarFun k y.1)]
    nlinarith [sq_nonneg (a k)]
  have hbound := asymptotic_khintchine_bound hp d hfin
  rwa [hlp_eq, DiscreteMDSystem.squareFnSup_def, heSup_eq] at hbound

/-! ### 5. Corollary 1.3 (Sharp Sub-Gaussian Exponential Moment Bound) -/

private lemma integral_diff_mul_diff_eq_zero {X : Type u} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {n : ℕ} (d : DiscreteMDSystem μ n) (hfin : d.eSquareFnSup ≠ ∞)
    {i j : Fin n} (hij : i.1 < j.1) :
    ∫ x, d.diff i x * d.diff j x ∂μ = 0 := by
  have hint : Integrable (fun x ↦ d.diff i x * d.diff j x) μ := by
    refine Integrable.of_bound
      ((d.measurable_diff i).mul (d.measurable_diff j)).aestronglyMeasurable
      (d.squareFnSup * d.squareFnSup) ?_
    filter_upwards [d.abs_diff_le_squareFnSup_ae hfin i,
      d.abs_diff_le_squareFnSup_ae hfin j] with x hi hj
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hi hj (abs_nonneg _) (squareFnSup_nonneg d)
  let D := ↥(d.filt.atoms j.castSucc)
  have hD_cnt : Countable D := (d.filt.countable j.castSucc).to_subtype
  have huniv : (Set.univ : Set X) = ⋃ V : D, V.1 := by
    rw [← d.filt.sUnion_eq_univ j.castSucc, Set.sUnion_eq_iUnion]
  rw [← setIntegral_univ, huniv,
    integral_iUnion (s := fun V : D ↦ V.1) (fun V ↦ d.filt.measurable j.castSucc V.1 V.2)
      (fun V₁ V₂ hne ↦ d.filt.pairwiseDisjoint j.castSucc V₁.2 V₂.2 (Subtype.coe_ne_coe.mpr hne))
      hint.integrableOn]
  have hterm : ∀ V : D, ∫ x in V.1, d.diff i x * d.diff j x ∂μ = 0 := fun V ↦ by
    rcases d.filt.nonempty j.castSucc V.1 V.2 with ⟨x₀, hx₀⟩
    have hsub : V.1 ⊆ d.filt.atomAt i.succ x₀ := by
      have h1 := d.filt.atomAt_mono (show i.succ ≤ j.castSucc from Nat.succ_le_of_lt hij) x₀
      rwa [d.filt.atomAt_eq_of_mem j.castSucc V.2 hx₀] at h1
    rcases d.const_on_atom i _ (d.filt.atomAt_mem i.succ x₀) with ⟨c, hc⟩
    rw [setIntegral_congr_fun (d.filt.measurable j.castSucc V.1 V.2)
        (fun x hx ↦ by rw [hc x (hsub hx)]),
      integral_const_mul, d.integral_zero j V.1 V.2, mul_zero]
  simp [hterm]

private lemma integral_sumDiff_sq_le {X : Type u} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {n : ℕ} (d : DiscreteMDSystem μ n) (hfin : d.eSquareFnSup ≠ ∞) :
    ∫ x, (d.sumDiff x) ^ 2 ∂μ ≤ d.squareFnSup ^ 2 := by
  have hint_prod : ∀ i j : Fin n, Integrable (fun x ↦ d.diff i x * d.diff j x) μ := fun i j ↦ by
    refine Integrable.of_bound
      ((d.measurable_diff i).mul (d.measurable_diff j)).aestronglyMeasurable
      (d.squareFnSup * d.squareFnSup) ?_
    filter_upwards [d.abs_diff_le_squareFnSup_ae hfin i,
      d.abs_diff_le_squareFnSup_ae hfin j] with x hi hj
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hi hj (abs_nonneg _) (squareFnSup_nonneg d)
  have hexpand : (fun x : X ↦ (d.sumDiff x) ^ 2) =
      fun x ↦ ∑ i : Fin n, ∑ j : Fin n, d.diff i x * d.diff j x := by
    funext x
    rw [DiscreteMDSystem.sumDiff_apply, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ ↦ Finset.mul_sum _ _ _)
  rw [hexpand,
    integral_finset_sum_cor _ (fun i _ ↦ integrable_finset_sum_cor _ (fun j _ ↦ hint_prod i j))]
  have hdiag : ∀ i : Fin n,
      ∫ x, (∑ j : Fin n, d.diff i x * d.diff j x) ∂μ = ∫ x, (d.diff i x) ^ 2 ∂μ := fun i ↦ by
    rw [integral_finset_sum_cor _ (fun j _ ↦ hint_prod i j), Finset.sum_eq_single i]
    · simp only [sq]
    · intro j _ hji
      rcases lt_or_gt_of_ne (fun h ↦ hji (Fin.ext h)) with hlt | hgt
      · have hcomm : (fun x ↦ d.diff i x * d.diff j x) = fun x ↦ d.diff j x * d.diff i x :=
          funext (fun x ↦ mul_comm _ _)
        rw [hcomm]
        exact integral_diff_mul_diff_eq_zero d hfin hlt
      · exact integral_diff_mul_diff_eq_zero d hfin hgt
    · intro h; exact absurd (Finset.mem_univ i) h
  simp_rw [hdiag]
  rw [← integral_finset_sum_cor _ (fun i _ ↦ by simpa only [sq] using hint_prod i i)]
  have hle_ae : ∀ᵐ x ∂μ, ∑ i : Fin n, (d.diff i x) ^ 2 ≤ d.squareFnSup ^ 2 := by
    filter_upwards [d.classicalSquareFn_le_cwwSquareFn_ae,
      ae_le_essSup (f := d.eCwwSquareFn) (μ := μ)] with x h1 h2
    have h3 : ENNReal.ofReal (d.classicalSquareFn x) ≤ ENNReal.ofReal d.squareFnSup := by
      rw [DiscreteMDSystem.squareFnSup_def, ENNReal.ofReal_toReal hfin,
        DiscreteMDSystem.eSquareFnSup_def]
      exact h1.trans h2
    have h4 : d.classicalSquareFn x ≤ d.squareFnSup :=
      (ENNReal.ofReal_le_ofReal_iff (squareFnSup_nonneg d)).mp h3
    have hsq := mul_self_le_mul_self (by rw [d.classicalSquareFn_def]; exact Real.sqrt_nonneg _) h4
    rw [← sq, ← sq, d.classicalSquareFn_def,
      Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))] at hsq
    exact hsq
  calc ∫ x, (∑ i : Fin n, (d.diff i x) ^ 2) ∂μ
      ≤ ∫ _x : X, d.squareFnSup ^ 2 ∂μ :=
        integral_mono_ae
          (integrable_finset_sum_cor _ (fun i _ ↦ by simpa only [sq] using hint_prod i i))
          (integrable_const _) hle_ae
    _ = d.squareFnSup ^ 2 := by simp

private lemma integral_pow_two_mul_eq_lpNorm_pow {X : Type u} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {n : ℕ} (d : DiscreteMDSystem μ n) (hfin : d.eSquareFnSup ≠ ∞)
    {k : ℕ} (hk : 0 < k) :
    ∫ x, (d.sumDiff x) ^ (2 * k) ∂μ = (d.lpNorm (2 * (k : ℝ))) ^ (2 * k) := by
  have hp : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have hp0 : ENNReal.ofReal (2 * (k : ℝ)) ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal (2 * (k : ℝ)) ≠ ∞ := ENNReal.ofReal_ne_top
  have hint : Integrable (fun x ↦ (d.sumDiff x) ^ (2 * k)) μ := by
    refine Integrable.of_bound (d.measurable_sumDiff.pow_const (2 * k)).aestronglyMeasurable
      (((n : ℝ) * d.squareFnSup) ^ (2 * k)) ?_
    filter_upwards [d.abs_sumDiff_le_mul_squareFnSup_ae hfin] with x hx
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx (2 * k)
  have hpow_eq : ∀ x : X, (d.sumDiff x) ^ (2 * k) = |d.sumDiff x| ^ (2 * (k : ℝ)) := fun x ↦ by
    rw [show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast,
      pow_mul, pow_mul, sq_abs]
  have hnn : ∀ x : X, 0 ≤ (d.sumDiff x) ^ (2 * k) := fun x ↦ by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
  have hlint : ∫⁻ x, ‖d.sumDiff x‖ₑ ^ (2 * (k : ℝ)) ∂μ =
      ENNReal.ofReal (∫ x, (d.sumDiff x) ^ (2 * k) ∂μ) := by
    have hfun : (fun x : X ↦ ‖d.sumDiff x‖ₑ ^ (2 * (k : ℝ))) =
        fun x ↦ ENNReal.ofReal ((d.sumDiff x) ^ (2 * k)) := by
      funext x
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le, hpow_eq]
    rw [hfun]
    exact (ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)).symm
  rw [DiscreteMDSystem.lpNorm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop d.measurable_sumDiff.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, hlint,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hnn) (one_div_nonneg.mpr hp.le),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg hnn) _),
    ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg hnn),
    Nat.cast_mul, Nat.cast_ofNat, one_div_mul_cancel hp.ne', Real.rpow_one]

/-- **Corollary 1.3 (upper bound)**: for any nontrivial discrete martingale-difference system `d`
and `0 < t < 1 / 2`,
`E[exp(t (∑_{k=1}^n d_k / ‖S_CWW(d)‖_∞)^2)] ≤ 1 / √(1 - 2t)`. -/
theorem corollary3_subgaussian_bound {X : Type u} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {n : ℕ} (d : DiscreteMDSystem μ n) (hnt : d.Nontrivial)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    ∫ x, Real.exp (t * (d.sumDiff x / d.squareFnSup) ^ 2) ∂μ ≤ 1 / Real.sqrt (1 - 2 * t) := by
  have hfin : d.eSquareFnSup ≠ ∞ := (d.nontrivial_iff.mp hnt).2
  let f : X → ℝ := fun x ↦ d.sumDiff x / d.squareFnSup
  have hs_pos : 0 < d.squareFnSup := hnt.squareFnSup_pos
  have hf_meas : Measurable f := d.measurable_sumDiff.div_const _
  have hf_bound : ∀ᵐ x ∂μ, |f x| ≤ (n : ℝ) := by
    filter_upwards [d.abs_sumDiff_le_mul_squareFnSup_ae hfin] with x hx
    dsimp only [f]
    rw [abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos]
    exact hx
  let F : ℕ → X → ℝ := fun k x ↦ (t ^ k / (Nat.factorial k : ℝ)) * (f x) ^ (2 * k)
  have hF_nn : ∀ k x, 0 ≤ F k x := fun k x ↦ by
    dsimp only [F]
    refine mul_nonneg (div_nonneg (pow_nonneg ht0.le k) (Nat.cast_nonneg _)) ?_
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
  have hF_bound : ∀ k, ∀ᵐ x ∂μ, ‖F k x‖ ≤ (t * (n : ℝ) ^ 2) ^ k / (Nat.factorial k : ℝ) := by
    intro k
    filter_upwards [hf_bound] with x hx
    rw [Real.norm_of_nonneg (hF_nn k x)]
    dsimp only [F]
    rw [mul_pow, ← pow_mul, mul_div_right_comm]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (pow_nonneg ht0.le k) (Nat.cast_nonneg _))
    rw [pow_mul, pow_mul, ← sq_abs]
    exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) hx 2) k
  have hF_int : ∀ k, Integrable (F k) μ := fun k ↦
    Integrable.of_bound
      (measurable_const.mul (hf_meas.pow_const (2 * k))).aestronglyMeasurable
      ((t * (n : ℝ) ^ 2) ^ k / (Nat.factorial k : ℝ)) (hF_bound k)
  have hF_summable : Summable (fun k ↦ ∫ x, ‖F k x‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg (fun _ ↦ norm_nonneg _)) (fun k ↦ ?_)
      (Real.summable_pow_div_factorial (t * (n : ℝ) ^ 2))
    calc ∫ x, ‖F k x‖ ∂μ
        ≤ ∫ _x : X, (t * (n : ℝ) ^ 2) ^ k / (Nat.factorial k : ℝ) ∂μ :=
          integral_mono_ae (hF_int k).norm (integrable_const _) (hF_bound k)
      _ = (t * (n : ℝ) ^ 2) ^ k / (Nat.factorial k : ℝ) := by simp
  have hF_hasSum : ∀ x : X, HasSum (fun k ↦ F k x) (Real.exp (t * (f x) ^ 2)) := fun x ↦ by
    have h := NormedSpace.expSeries_div_hasSum_exp (t * (f x) ^ 2)
    rw [← Real.exp_eq_exp_ℝ] at h
    refine h.congr_fun (fun k ↦ ?_)
    dsimp only [F]
    rw [mul_pow, pow_mul, div_mul_eq_mul_div]
  have hint_hasSum : HasSum (fun k ↦ ∫ x, F k x ∂μ) (∫ x, Real.exp (t * (f x) ^ 2) ∂μ) := by
    have h := hasSum_integral_of_summable_integral_norm hF_int hF_summable
    have htsum : (fun x : X ↦ ∑' k, F k x) = fun x ↦ Real.exp (t * (f x) ^ 2) :=
      funext (fun x ↦ (hF_hasSum x).tsum_eq)
    rwa [htsum] at h
  have hmoment : ∀ k : ℕ,
      ∫ x, (f x) ^ (2 * k) ∂μ ≤
        (Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) := by
    intro k
    match k with
    | 0 => simp
    | 1 =>
      have hfn : (fun x : X ↦ (f x) ^ (2 * 1)) = fun x ↦ (d.sumDiff x) ^ 2 / d.squareFnSup ^ 2 := by
        funext x; simp [f, div_pow]
      rw [hfn, integral_div, div_le_iff₀ (sq_pos_of_pos hs_pos)]
      simpa using integral_sumDiff_sq_le d hfin
    | k' + 2 =>
      set m := k' + 2
      have hm_pos : 0 < m := by omega
      have hp3 : (3 : ℝ) ≤ 2 * (m : ℝ) := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
        linarith
      have hfn : (fun x : X ↦ (f x) ^ (2 * m)) =
          fun x ↦ (d.sumDiff x) ^ (2 * m) / d.squareFnSup ^ (2 * m) := by
        funext x; simp [f, div_pow]
      rw [hfn, integral_div, integral_pow_two_mul_eq_lpNorm_pow d hfin hm_pos, ← div_pow]
      have hle1 : d.lpNorm (2 * (m : ℝ)) / d.squareFnSup ≤ rademacherUnitNorm (2 * (m : ℝ)) n := by
        rw [div_le_iff₀ hs_pos]
        exact corollary1_khintchine_bound hp3 d hfin
      calc (d.lpNorm (2 * (m : ℝ)) / d.squareFnSup) ^ (2 * m)
          ≤ (rademacherUnitNorm (2 * (m : ℝ)) n) ^ (2 * m) :=
            pow_le_pow_left₀ (div_nonneg (d.lpNorm_nonneg _) hs_pos.le) hle1 (2 * m)
        _ ≤ (Nat.factorial (2 * m) : ℝ) / ((2 : ℝ) ^ m * (Nat.factorial m : ℝ)) :=
            rademacherUnitNorm_pow_two_mul_le m n
  have hterm_le : ∀ k : ℕ,
      ∫ x, F k x ∂μ ≤
        (Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2) * t ^ k := by
    intro k
    dsimp only [F]
    rw [integral_const_mul]
    calc (t ^ k / (Nat.factorial k : ℝ)) * ∫ x, (f x) ^ (2 * k) ∂μ
        ≤ (t ^ k / (Nat.factorial k : ℝ)) *
            ((Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ))) :=
          mul_le_mul_of_nonneg_left (hmoment k)
            (div_nonneg (pow_nonneg ht0.le k) (Nat.cast_nonneg _))
      _ = (Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2) * t ^ k := by
          ring
  exact le_of_tendsto_of_tendsto hint_hasSum.tendsto_sum_nat
    (hasSum_centralBinom_div_two_pow ht0.le ht1).tendsto_sum_nat
    (Filter.Eventually.of_forall (fun N ↦ Finset.sum_le_sum (fun k _ ↦ hterm_le k)))

/-- **Corollary 1.3 (sharpness)**: the constant `1 / √(1 - 2t)` is optimal even when restricted to
dyadic / normalized Rademacher martingale-difference systems. -/
theorem corollary3_sharp {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) {C : ℝ}
    (hC : C < 1 / Real.sqrt (1 - 2 * t)) :
    ∃ (n : ℕ) (_ : 0 < n),
      let d := rademacherMDSystem n (fun _ : Fin n ↦ (Real.sqrt n)⁻¹)
      d.Nontrivial ∧ d.filt.IsDyadic ∧
        C < ∫ x, Real.exp (t * (d.sumDiff x / d.squareFnSup) ^ 2) ∂unitIcoMeasure := by
  have hlim_sum := (hasSum_centralBinom_div_two_pow ht0.le ht1).tendsto_sum_nat
  have hev_M : ∀ᶠ M in atTop,
      C < ∑ k ∈ Finset.range M,
        (Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2) * t ^ k :=
    hlim_sum.eventually (Ioi_mem_nhds hC)
  rcases hev_M.exists with ⟨M, hM⟩
  have hlim_n :
      Tendsto
        (fun n : ℕ ↦ ∑ k ∈ Finset.range M,
          (t ^ k / (Nat.factorial k : ℝ)) * (rademacherUnitNorm (2 * (k : ℝ)) n) ^ (2 * k))
        atTop
        (𝓝 (∑ k ∈ Finset.range M,
          (t ^ k / (Nat.factorial k : ℝ)) *
            ((Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ))))) :=
    tendsto_finset_sum_cor _ (fun k _ ↦ (tendsto_rademacherUnitNorm_pow_two_mul k).const_mul _)
  have hlim_eq :
      ∑ k ∈ Finset.range M,
        (t ^ k / (Nat.factorial k : ℝ)) *
          ((Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ))) =
      ∑ k ∈ Finset.range M,
        (Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2) * t ^ k :=
    Finset.sum_congr rfl (fun k _ ↦ by ring)
  rw [hlim_eq] at hlim_n
  have hev_n : ∀ᶠ n : ℕ in atTop,
      C < ∑ k ∈ Finset.range M,
        (t ^ k / (Nat.factorial k : ℝ)) * (rademacherUnitNorm (2 * (k : ℝ)) n) ^ (2 * k) :=
    hlim_n.eventually (Ioi_mem_nhds hM)
  rcases (hev_n.and (eventually_ge_atTop 1)).exists with ⟨n, hnC, hn1⟩
  have hn : 0 < n := Nat.pos_of_ne_zero (by omega)
  refine ⟨n, hn, ?_⟩
  intro d
  have hsq : d.squareFnSup = 1 := unitRademacherMDSystem_squareFnSup hn
  have hfin : d.eSquareFnSup ≠ ∞ := by
    dsimp only [d]; rw [rademacherMDSystem_eSquareFnSup]; exact ENNReal.ofReal_ne_top
  have hnt_d : d.Nontrivial := by
    refine d.nontrivial_iff.mpr ⟨?_, hfin⟩
    by_contra h0
    have h0' : d.eSquareFnSup = 0 := le_antisymm (not_lt.mp h0) zero_le
    have : d.squareFnSup = 0 := by rw [DiscreteMDSystem.squareFnSup_def, h0']; simp
    linarith
  have hdyad_d : d.filt.IsDyadic := by
    dsimp only [d]; rw [rademacherMDSystem_filt]; exact dyadicPartitionFiltration_isDyadic n
  refine ⟨hnt_d, hdyad_d, ?_⟩
  have hterm_eq : ∀ k : ℕ,
      (t ^ k / (Nat.factorial k : ℝ)) * (rademacherUnitNorm (2 * (k : ℝ)) n) ^ (2 * k) =
        ∫ x, (t * (d.sumDiff x / d.squareFnSup) ^ 2) ^ k / (Nat.factorial k : ℝ) ∂unitIcoMeasure :=
    fun k ↦ by
      simp_rw [hsq, div_one]
      have hfn : (fun x : UnitIco ↦ (t * (d.sumDiff x) ^ 2) ^ k / (Nat.factorial k : ℝ)) =
          fun x ↦ (t ^ k / (Nat.factorial k : ℝ)) * (d.sumDiff x) ^ (2 * k) := by
        funext x; rw [mul_pow, ← pow_mul, mul_div_right_comm]
      rw [hfn, integral_const_mul]
      congr 1
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · rw [integral_pow_two_mul_eq_lpNorm_pow d hfin hk, unitRademacherMDSystem_lpNorm]
  have hint_term : ∀ k : ℕ,
      Integrable (fun x : UnitIco ↦
        (t * (d.sumDiff x / d.squareFnSup) ^ 2) ^ k / (Nat.factorial k : ℝ)) unitIcoMeasure :=
    fun k ↦ by
      have hm_term : Measurable (fun x : UnitIco ↦
          (t * (d.sumDiff x / d.squareFnSup) ^ 2) ^ k / (Nat.factorial k : ℝ)) :=
        ((measurable_const.mul ((d.measurable_sumDiff.div_const _).pow_const 2)).pow_const
          k).div_const _
      refine Integrable.of_bound hm_term.aestronglyMeasurable
        ((t * (n : ℝ) ^ 2) ^ k / (Nat.factorial k : ℝ)) ?_
      filter_upwards [d.abs_sumDiff_le_mul_squareFnSup_ae hfin] with x hx
      rw [hsq, div_one]
      rw [hsq, mul_one] at hx
      rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg (mul_nonneg ht0.le (sq_nonneg _)) k)
        (Nat.cast_nonneg _))]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      refine pow_le_pow_left₀ (mul_nonneg ht0.le (sq_nonneg _)) ?_ k
      refine mul_le_mul_of_nonneg_left ?_ ht0.le
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hint_exp :
      Integrable (fun x : UnitIco ↦ Real.exp (t * (d.sumDiff x / d.squareFnSup) ^ 2))
        unitIcoMeasure := by
    have hm_exp : Measurable (fun x : UnitIco ↦
        Real.exp (t * (d.sumDiff x / d.squareFnSup) ^ 2)) :=
      Real.continuous_exp.measurable.comp
        (measurable_const.mul ((d.measurable_sumDiff.div_const _).pow_const 2))
    refine Integrable.of_bound hm_exp.aestronglyMeasurable (Real.exp (t * (n : ℝ) ^ 2)) ?_
    filter_upwards [d.abs_sumDiff_le_mul_squareFnSup_ae hfin] with x hx
    rw [hsq, div_one]
    rw [hsq, mul_one] at hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ ht0.le)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  calc C < ∑ k ∈ Finset.range M,
            (t ^ k / (Nat.factorial k : ℝ)) * (rademacherUnitNorm (2 * (k : ℝ)) n) ^ (2 * k) := hnC
    _ = ∑ k ∈ Finset.range M,
          ∫ x, (t * (d.sumDiff x / d.squareFnSup) ^ 2) ^ k / (Nat.factorial k : ℝ)
            ∂unitIcoMeasure :=
        Finset.sum_congr rfl (fun k _ ↦ hterm_eq k)
    _ = ∫ x, (∑ k ∈ Finset.range M,
          (t * (d.sumDiff x / d.squareFnSup) ^ 2) ^ k / (Nat.factorial k : ℝ)) ∂unitIcoMeasure :=
        (integral_finset_sum_cor _ (fun k _ ↦ hint_term k)).symm
    _ ≤ ∫ x, Real.exp (t * (d.sumDiff x / d.squareFnSup) ^ 2) ∂unitIcoMeasure :=
        integral_mono (integrable_finset_sum_cor _ (fun k _ ↦ hint_term k)) hint_exp
          (fun x ↦ Real.sum_le_exp_of_nonneg (mul_nonneg ht0.le (sq_nonneg _)) M)

/-! ### 6. Corollary 1.4 (Sharp `ψ_2`-Orlicz Norm Bound) -/

private lemma eLuxemburgNorm_expPowerYoung_two_le {X : Type u} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {n : ℕ} (d : DiscreteMDSystem μ n) (hfin : d.eSquareFnSup ≠ ∞) :
    MeasureTheory.eLuxemburgNorm (ProbabilityTheory.expPowerYoung 2) d.sumDiff μ ≤
      ENNReal.ofReal (Real.sqrt (8 / 3) * d.squareFnSup) := by
  have hY : MeasureTheory.IsYoungFunction (ProbabilityTheory.expPowerYoung 2) :=
    ProbabilityTheory.isYoungFunction_expPowerYoung (by norm_num)
  by_cases h0 : d.eSquareFnSup = 0
  · have hzero : MeasureTheory.eLuxemburgNorm (ProbabilityTheory.expPowerYoung 2) d.sumDiff μ = 0 :=
      (MeasureTheory.eLuxemburgNorm_eq_zero_iff_ae_eq_zero hY
        d.measurable_sumDiff.aestronglyMeasurable).mpr
        (d.sumDiff_ae_eq_zero_of_eSquareFnSup_eq_zero h0)
    rw [hzero]
    exact zero_le
  · have hnt : d.Nontrivial := d.nontrivial_iff.mpr ⟨pos_iff_ne_zero.mpr h0, hfin⟩
    have hs_pos : 0 < d.squareFnSup := hnt.squareFnSup_pos
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (8 / 3) := Real.sqrt_pos.mpr (by norm_num)
    let u : ℝ≥0 := ⟨Real.sqrt (8 / 3) * d.squareFnSup, mul_nonneg hsqrt_pos.le hs_pos.le⟩
    have hu_pos : 0 < u := by
      change (0 : ℝ) < Real.sqrt (8 / 3) * d.squareFnSup
      exact mul_pos hsqrt_pos hs_pos
    have hcoe : ENNReal.ofReal (Real.sqrt (8 / 3) * d.squareFnSup) = (u : ℝ≥0∞) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (mul_nonneg hsqrt_pos.le hs_pos.le)]
      rfl
    rw [hcoe, MeasureTheory.eLuxemburgNorm_le_coe_iff hY d.measurable_sumDiff.aestronglyMeasurable
      hu_pos]
    have harg : ∀ x : X,
        ProbabilityTheory.expPowerYoung 2 (‖d.sumDiff x‖₊ / u) =
          ENNReal.ofReal (Real.exp ((3 / 8 : ℝ) * (d.sumDiff x / d.squareFnSup) ^ 2) - 1) := by
      intro x
      rw [ProbabilityTheory.expPowerYoung_apply]
      congr 3
      rw [NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow, sq_abs]
      change (d.sumDiff x) ^ 2 / (Real.sqrt (8 / 3) * d.squareFnSup) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8 / 3), div_pow]
      have hsne : d.squareFnSup ≠ 0 := hs_pos.ne'
      field_simp [hsne]
    simp_rw [harg]
    have hint_exp :
        Integrable (fun x : X ↦ Real.exp ((3 / 8 : ℝ) * (d.sumDiff x / d.squareFnSup) ^ 2)) μ := by
      have hm_exp : Measurable (fun x : X ↦
          Real.exp ((3 / 8 : ℝ) * (d.sumDiff x / d.squareFnSup) ^ 2)) :=
        Real.continuous_exp.measurable.comp
          (measurable_const.mul ((d.measurable_sumDiff.div_const _).pow_const 2))
      refine Integrable.of_bound hm_exp.aestronglyMeasurable
        (Real.exp ((3 / 8 : ℝ) * (n : ℝ) ^ 2)) ?_
      filter_upwards [d.abs_sumDiff_le_mul_squareFnSup_ae hfin] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      rw [div_pow, ← sq_abs, div_le_iff₀ (sq_pos_of_pos hs_pos), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hint_sub :
        Integrable (fun x : X ↦ Real.exp ((3 / 8 : ℝ) * (d.sumDiff x / d.squareFnSup) ^ 2) - 1) μ :=
      hint_exp.sub (integrable_const 1)
    have hnn : ∀ x : X, 0 ≤ Real.exp ((3 / 8 : ℝ) * (d.sumDiff x / d.squareFnSup) ^ 2) - 1 :=
      fun x ↦ sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (by norm_num) (sq_nonneg _)))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sub (Filter.Eventually.of_forall hnn),
      ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_sub hint_exp (integrable_const 1), integral_const, probReal_univ, one_smul]
    have hsub := corollary3_subgaussian_bound d hnt (t := 3 / 8) (by norm_num) (by norm_num)
    have hrhs : 1 / Real.sqrt (1 - 2 * (3 / 8 : ℝ)) = 2 := by
      rw [show 1 - 2 * (3 / 8 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    linarith

/-- **Corollary 1.4 (upper bound)**: for any discrete martingale-difference system `d` with
`‖S_CWW(d)‖_∞ < ∞`, the `ψ_2`-Orlicz Luxemburg norm satisfies
`‖∑_{k=1}^n d_k‖_{ψ_2} ≤ √(8 / 3) · ‖S_CWW(d)‖_∞`. -/
theorem corollary4_orlicz_bound {X : Type u} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {n : ℕ} (d : DiscreteMDSystem μ n) (hfin : d.eSquareFnSup ≠ ∞) :
    ProbabilityTheory.orliczPsiNorm 2 d.sumDiff μ ≤ Real.sqrt (8 / 3) * d.squareFnSup := by
  rw [ProbabilityTheory.orliczPsiNorm_def]
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLuxemburgNorm_expPowerYoung_two_le d hfin)
  rwa [ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (squareFnSup_nonneg d))] at hle

/-- **Corollary 1.4 (sharpness)**: the constant `√(8 / 3)` in the `ψ_2`-Orlicz norm bound is
optimal even over dyadic / normalized Rademacher martingale-difference systems. -/
theorem corollary4_sharp {C : ℝ} (hC : C < Real.sqrt (8 / 3)) :
    ∃ (n : ℕ) (_ : 0 < n),
      let d := rademacherMDSystem n (fun _ : Fin n ↦ (Real.sqrt n)⁻¹)
      d.Nontrivial ∧ d.filt.IsDyadic ∧
        C * d.squareFnSup < ProbabilityTheory.orliczPsiNorm 2 d.sumDiff unitIcoMeasure := by
  have hsqrt2_lt : Real.sqrt 2 < Real.sqrt (8 / 3) :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hmax_lt : max C (Real.sqrt 2) < Real.sqrt (8 / 3) := max_lt hC hsqrt2_lt
  let uR : ℝ := (max C (Real.sqrt 2) + Real.sqrt (8 / 3)) / 2
  have huR_gt_C : C < uR := by dsimp only [uR]; linarith [le_max_left C (Real.sqrt 2)]
  have huR_gt_s2 : Real.sqrt 2 < uR := by dsimp only [uR]; linarith [le_max_right C (Real.sqrt 2)]
  have huR_lt : uR < Real.sqrt (8 / 3) := by dsimp only [uR]; linarith
  have huR_pos : 0 < uR := lt_trans (Real.sqrt_pos.mpr (by norm_num)) huR_gt_s2
  let u : ℝ≥0 := ⟨uR, huR_pos.le⟩
  have hu_pos : 0 < u := huR_pos
  have hu_sq_gt : 2 < uR ^ 2 := by
    have h := mul_self_lt_mul_self (Real.sqrt_nonneg 2) huR_gt_s2
    rwa [Real.mul_self_sqrt (by norm_num), ← sq] at h
  have hu_sq_lt : uR ^ 2 < 8 / 3 := by
    have h := mul_self_lt_mul_self huR_pos.le huR_lt
    rwa [Real.mul_self_sqrt (by norm_num), ← sq] at h
  let t : ℝ := 1 / uR ^ 2
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hu_sq_gt
  have ht_gt : 3 / 8 < t := by
    dsimp only [t]
    rw [show (3 / 8 : ℝ) = 1 / (8 / 3) by norm_num]
    exact one_div_lt_one_div_of_lt (sq_pos_of_pos huR_pos) hu_sq_lt
  have h2_lt : 2 < 1 / Real.sqrt (1 - 2 * t) := by
    have hpos_sub : 0 < 1 - 2 * t := by linarith
    have hsqrt_lt : Real.sqrt (1 - 2 * t) < 1 / 2 := by
      have h1 : 1 - 2 * t < (1 / 2 : ℝ) ^ 2 := by linarith
      calc Real.sqrt (1 - 2 * t) < Real.sqrt ((1 / 2 : ℝ) ^ 2) := Real.sqrt_lt_sqrt hpos_sub.le h1
        _ = 1 / 2 := Real.sqrt_sq (by norm_num)
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr hpos_sub)]
    linarith
  obtain ⟨n, hn, hnt_d, hdyad_d, hsharp⟩ := corollary3_sharp ht0 ht1 h2_lt
  refine ⟨n, hn, ?_⟩
  intro d
  refine ⟨hnt_d, hdyad_d, ?_⟩
  have hsq : d.squareFnSup = 1 := unitRademacherMDSystem_squareFnSup hn
  have hfin : d.eSquareFnSup ≠ ∞ := by
    dsimp only [d]; rw [rademacherMDSystem_eSquareFnSup]; exact ENNReal.ofReal_ne_top
  have hY : MeasureTheory.IsYoungFunction (ProbabilityTheory.expPowerYoung 2) :=
    ProbabilityTheory.isYoungFunction_expPowerYoung (by norm_num)
  have harg : ∀ x : UnitIco,
      ProbabilityTheory.expPowerYoung 2 (‖d.sumDiff x‖₊ / u) =
        ENNReal.ofReal (Real.exp (t * (d.sumDiff x / d.squareFnSup) ^ 2) - 1) := by
    intro x
    rw [ProbabilityTheory.expPowerYoung_apply, hsq, div_one]
    congr 3
    rw [NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow, sq_abs]
    change (d.sumDiff x) ^ 2 / uR ^ 2 = (1 / uR ^ 2) * (d.sumDiff x) ^ 2
    ring
  have hint_exp :
      Integrable (fun x : UnitIco ↦ Real.exp (t * (d.sumDiff x / d.squareFnSup) ^ 2))
        unitIcoMeasure := by
    have hm_exp : Measurable (fun x : UnitIco ↦
        Real.exp (t * (d.sumDiff x / d.squareFnSup) ^ 2)) :=
      Real.continuous_exp.measurable.comp
        (measurable_const.mul ((d.measurable_sumDiff.div_const _).pow_const 2))
    refine Integrable.of_bound hm_exp.aestronglyMeasurable (Real.exp (t * (n : ℝ) ^ 2)) ?_
    filter_upwards [d.abs_sumDiff_le_mul_squareFnSup_ae hfin] with x hx
    rw [hsq, div_one]
    rw [hsq, mul_one] at hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ ht0.le)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hint_sub :
      Integrable (fun x : UnitIco ↦ Real.exp (t * (d.sumDiff x / d.squareFnSup) ^ 2) - 1)
        unitIcoMeasure :=
    hint_exp.sub (integrable_const 1)
  have hnn : ∀ x : UnitIco, 0 ≤ Real.exp (t * (d.sumDiff x / d.squareFnSup) ^ 2) - 1 :=
    fun x ↦ sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ht0.le (sq_nonneg _)))
  have hlint_gt :
      (1 : ℝ≥0∞) <
        ∫⁻ x, ProbabilityTheory.expPowerYoung 2 (‖d.sumDiff x‖₊ / u) ∂unitIcoMeasure := by
    simp_rw [harg]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sub (Filter.Eventually.of_forall hnn),
      ← ENNReal.ofReal_one]
    refine (ENNReal.ofReal_lt_ofReal_iff ?_).mpr ?_
    · rw [integral_sub hint_exp (integrable_const 1), integral_const, probReal_univ, one_smul]
      linarith
    · rw [integral_sub hint_exp (integrable_const 1), integral_const, probReal_univ, one_smul]
      linarith
  have hlt_eLux :
      (u : ℝ≥0∞) < MeasureTheory.eLuxemburgNorm (ProbabilityTheory.expPowerYoung 2) d.sumDiff
        unitIcoMeasure := by
    by_contra hle
    push Not at hle
    have hmod := (MeasureTheory.eLuxemburgNorm_le_coe_iff hY
      d.measurable_sumDiff.aestronglyMeasurable hu_pos).mp hle
    exact not_lt_of_ge hmod hlint_gt
  have hfin_eLux :
      MeasureTheory.eLuxemburgNorm (ProbabilityTheory.expPowerYoung 2) d.sumDiff unitIcoMeasure ≠
        ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eLuxemburgNorm_expPowerYoung_two_le d hfin)
  have hu_lt_orlicz : uR < ProbabilityTheory.orliczPsiNorm 2 d.sumDiff unitIcoMeasure := by
    rw [ProbabilityTheory.orliczPsiNorm_def]
    have h := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hfin_eLux).mpr hlt_eLux
    rwa [ENNReal.coe_toReal] at h
  rw [hsq, mul_one]
  exact lt_trans huR_gt_C hu_lt_orlicz

/-! ### 7. Unrestricted Constants `A_p`, `A_p(Haar)`, and `A_p(Rademacher)` (Section 1.3) -/

/-- The unrestricted best constant `A_p` taken over all non-trivial discrete MD-systems of
arbitrary finite length `n` on probability spaces in universe `u` (Section 1.3). -/
noncomputable def A_global (p : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (n : ℕ) (X : Type u) (_ : MeasurableSpace X) (μ : Measure X)
    (_ : IsProbabilityMeasure μ) (d : DiscreteMDSystem μ n),
    d.Nontrivial ∧ r = d.ratio p}

/-- Unfolding lemma for `A_global`. -/
lemma A_global_def (p : ℝ) :
    A_global.{u} p =
      sSup {r : ℝ | ∃ (n : ℕ) (X : Type u) (_ : MeasurableSpace X) (μ : Measure X)
        (_ : IsProbabilityMeasure μ) (d : DiscreteMDSystem μ n),
        d.Nontrivial ∧ r = d.ratio p} := by rfl

/-- The unrestricted Haar constant `A_p(Haar)` over all finite lengths `n`. -/
noncomputable def A_global_haar (p : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (n : ℕ) (a : ℕ → ℝ),
    (haarMDSystem n a).Nontrivial ∧ r = (haarMDSystem n a).ratio p}

/-- Unfolding lemma for `A_global_haar`. -/
lemma A_global_haar_def (p : ℝ) :
    A_global_haar p =
      sSup {r : ℝ | ∃ (n : ℕ) (a : ℕ → ℝ),
        (haarMDSystem n a).Nontrivial ∧ r = (haarMDSystem n a).ratio p} := by rfl

/-- The unrestricted Rademacher constant `A_p(Rademacher)` over all finite lengths `n`. -/
noncomputable def A_global_rademacher (p : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (n : ℕ) (a : Fin n → ℝ),
    (rademacherMDSystem n a).Nontrivial ∧ r = (rademacherMDSystem n a).ratio p}

/-- Unfolding lemma for `A_global_rademacher`. -/
lemma A_global_rademacher_def (p : ℝ) :
    A_global_rademacher p =
      sSup {r : ℝ | ∃ (n : ℕ) (a : Fin n → ℝ),
        (rademacherMDSystem n a).Nontrivial ∧ r = (rademacherMDSystem n a).ratio p} := by rfl

/-- For `p ≥ 3`, the unrestricted constants `A_p`, `A_p(Haar)`, and `A_p(Rademacher)` all equal
the sharp Khintchine Gaussian constant `2^{1/2} (Γ((p + 1) / 2) / √π)^{1/p}` (Section 1.3). -/
theorem A_global_eq_khintchineGaussianConst {p : ℝ} (hp : 3 ≤ p) :
    A_global.{u} p = khintchineGaussianConst p ∧
      A_global_haar p = khintchineGaussianConst p ∧
      A_global_rademacher p = khintchineGaussianConst p := by
  have hp0 : 0 < p := by linarith
  have hbdd_global :
      BddAbove {r : ℝ | ∃ (n : ℕ) (X : Type u) (_ : MeasurableSpace X) (μ : Measure X)
        (_ : IsProbabilityMeasure μ) (d : DiscreteMDSystem μ n),
        d.Nontrivial ∧ r = d.ratio p} := by
    refine ⟨khintchineGaussianConst p, ?_⟩
    rintro r ⟨n, X, _, μ, _, d, hd, rfl⟩
    rw [DiscreteMDSystem.ratio_def, div_le_iff₀ hd.squareFnSup_pos]
    exact asymptotic_khintchine_bound hp d (d.nontrivial_iff.mp hd).2
  have hbdd_haar :
      BddAbove {r : ℝ | ∃ (n : ℕ) (a : ℕ → ℝ),
        (haarMDSystem n a).Nontrivial ∧ r = (haarMDSystem n a).ratio p} := by
    refine ⟨khintchineGaussianConst p, ?_⟩
    rintro r ⟨n, a, ha, rfl⟩
    rw [DiscreteMDSystem.ratio_def, div_le_iff₀ ha.squareFnSup_pos]
    exact asymptotic_khintchine_bound hp (haarMDSystem n a)
      ((haarMDSystem n a).nontrivial_iff.mp ha).2
  have hbdd_rad :
      BddAbove {r : ℝ | ∃ (n : ℕ) (a : Fin n → ℝ),
        (rademacherMDSystem n a).Nontrivial ∧ r = (rademacherMDSystem n a).ratio p} := by
    refine ⟨khintchineGaussianConst p, ?_⟩
    rintro r ⟨n, a, ha, rfl⟩
    rw [DiscreteMDSystem.ratio_def, div_le_iff₀ ha.squareFnSup_pos]
    exact asymptotic_khintchine_bound hp (rademacherMDSystem n a)
      ((rademacherMDSystem n a).nontrivial_iff.mp ha).2
  have hne_rad :
      {r : ℝ | ∃ (n : ℕ) (a : Fin n → ℝ),
        (rademacherMDSystem n a).Nontrivial ∧ r = (rademacherMDSystem n a).ratio p}.Nonempty := by
    let d := rademacherMDSystem 1 (fun _ : Fin 1 ↦ (Real.sqrt (1 : ℕ))⁻¹)
    have hsq : d.squareFnSup = 1 := unitRademacherMDSystem_squareFnSup (by omega)
    have hfin : d.eSquareFnSup ≠ ∞ := by
      dsimp only [d]; rw [rademacherMDSystem_eSquareFnSup]; exact ENNReal.ofReal_ne_top
    have hnt : d.Nontrivial := by
      refine d.nontrivial_iff.mpr ⟨?_, hfin⟩
      by_contra h0
      have h0' : d.eSquareFnSup = 0 := le_antisymm (not_lt.mp h0) zero_le
      have : d.squareFnSup = 0 := by rw [DiscreteMDSystem.squareFnSup_def, h0']; simp
      linarith
    exact ⟨d.ratio p, 1, (fun _ ↦ (Real.sqrt (1 : ℕ))⁻¹), hnt, rfl⟩
  have hrad_ge : ∀ n : ℕ, 0 < n → rademacherUnitNorm p n ≤ A_global_rademacher p := by
    intro n hn
    rw [A_global_rademacher_def]
    let d := rademacherMDSystem n (fun _ : Fin n ↦ (Real.sqrt n)⁻¹)
    have hsq : d.squareFnSup = 1 := unitRademacherMDSystem_squareFnSup hn
    have hfin : d.eSquareFnSup ≠ ∞ := by
      dsimp only [d]; rw [rademacherMDSystem_eSquareFnSup]; exact ENNReal.ofReal_ne_top
    have hnt : d.Nontrivial := by
      refine d.nontrivial_iff.mpr ⟨?_, hfin⟩
      by_contra h0
      have h0' : d.eSquareFnSup = 0 := le_antisymm (not_lt.mp h0) zero_le
      have : d.squareFnSup = 0 := by rw [DiscreteMDSystem.squareFnSup_def, h0']; simp
      linarith
    have hrat : d.ratio p = rademacherUnitNorm p n := by
      rw [DiscreteMDSystem.ratio_def, hsq, div_one]
      exact unitRademacherMDSystem_lpNorm n
    rw [← hrat]
    exact le_csSup hbdd_rad ⟨n, (fun _ ↦ (Real.sqrt n)⁻¹), hnt, rfl⟩
  have hK_le_rad : khintchineGaussianConst p ≤ A_global_rademacher p :=
    le_of_tendsto (tendsto_rademacherUnitNorm hp0)
      (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ hrad_ge n (Nat.pos_of_ne_zero (by omega))⟩)
  have hrad_le_K : A_global_rademacher p ≤ khintchineGaussianConst p := by
    rw [A_global_rademacher_def]
    refine csSup_le hne_rad ?_
    rintro r ⟨n, a, ha, rfl⟩
    rw [DiscreteMDSystem.ratio_def, div_le_iff₀ ha.squareFnSup_pos]
    exact asymptotic_khintchine_bound hp (rademacherMDSystem n a)
      ((rademacherMDSystem n a).nontrivial_iff.mp ha).2
  have hrad_eq : A_global_rademacher p = khintchineGaussianConst p :=
    le_antisymm hrad_le_K hK_le_rad
  have hrad_le_haar : A_global_rademacher p ≤ A_global_haar p := by
    rw [A_global_rademacher_def, A_global_haar_def]
    refine csSup_le_csSup hbdd_haar hne_rad ?_
    rintro r ⟨n, a, ha, rfl⟩
    refine ⟨n, (fun m ↦ if h : 2 ≤ m ∧ Nat.log 2 (m - 1) < n
      then a ⟨Nat.log 2 (m - 1), h.2⟩ else 0), ?_, ?_⟩
    · rwa [← rademacherMDSystem_eq_haarMDSystem n a]
    · rw [← rademacherMDSystem_eq_haarMDSystem n a]
  have hhaar_le_K : A_global_haar p ≤ khintchineGaussianConst p := by
    rw [A_global_haar_def]
    have hne_haar : {r : ℝ | ∃ (n : ℕ) (a : ℕ → ℝ),
        (haarMDSystem n a).Nontrivial ∧ r = (haarMDSystem n a).ratio p}.Nonempty := by
      rcases hne_rad with ⟨r, n, a, ha, rfl⟩
      refine ⟨(rademacherMDSystem n a).ratio p, n,
        (fun m ↦ if h : 2 ≤ m ∧ Nat.log 2 (m - 1) < n
          then a ⟨Nat.log 2 (m - 1), h.2⟩ else 0), ?_, ?_⟩
      · rwa [← rademacherMDSystem_eq_haarMDSystem n a]
      · rw [← rademacherMDSystem_eq_haarMDSystem n a]
    refine csSup_le hne_haar ?_
    rintro r ⟨n, a, ha, rfl⟩
    rw [DiscreteMDSystem.ratio_def, div_le_iff₀ ha.squareFnSup_pos]
    exact asymptotic_khintchine_bound hp (haarMDSystem n a)
      ((haarMDSystem n a).nontrivial_iff.mp ha).2
  have hhaar_eq : A_global_haar p = khintchineGaussianConst p :=
    le_antisymm hhaar_le_K (hrad_eq ▸ hrad_le_haar)
  have hA_le_global : ∀ n : ℕ, A_const.{u} p n ≤ A_global.{u} p := by
    intro n
    rw [A_const_def, A_global_def]
    by_cases hne : {r : ℝ | ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X)
        (_ : IsProbabilityMeasure μ) (d : DiscreteMDSystem μ n),
        d.Nontrivial ∧ r = d.ratio p}.Nonempty
    · refine csSup_le_csSup hbdd_global hne ?_
      rintro r ⟨X, mX, μ, hμ, d, hd, rfl⟩
      exact ⟨n, X, mX, μ, hμ, d, hd, rfl⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      have hne_g : {r : ℝ | ∃ (m : ℕ) (X : Type u) (_ : MeasurableSpace X) (μ : Measure X)
          (_ : IsProbabilityMeasure μ) (d : DiscreteMDSystem μ m),
          d.Nontrivial ∧ r = d.ratio p}.Nonempty := by
        have h1 : rademacherUnitNorm p 1 ≤ A_const.{u} p 1 :=
          (rademacherUnitNorm_le_A_rademacher hp0 1).trans
            ((A_rademacher_le_A_haar hp0 1).trans (A_haar_le_A_const.{u} hp0 1))
        have hpos1 : 0 < rademacherUnitNorm p 1 := by
          rw [rademacherUnitNorm_eq_cube hp0 1]
          have hval : ∀ ω : Fin 1 → Bool, |MeasureTheory.rademacherSum 1 ω| ^ p = 1 := by
            intro ω
            rw [MeasureTheory.rademacherSum_def]
            cases h : ω 0 <;> simp [h]
          simp_rw [hval]
          simp
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hsub : {r : ℝ | ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X)
            (_ : IsProbabilityMeasure μ) (d : DiscreteMDSystem μ 1),
            d.Nontrivial ∧ r = d.ratio p} = ∅ := by
          ext r; simp only [Set.mem_empty_iff_false, iff_false]
          rintro ⟨X, mX, μ, hμ, d, hd, rfl⟩
          have : d.ratio p ∈ (∅ : Set ℝ) := hempty ▸ ⟨1, X, mX, μ, hμ, d, hd, rfl⟩
          exact this
        rw [A_const_def, hsub, Real.sSup_empty] at h1
        linarith
      rcases hne_g with ⟨r, hr⟩
      have hr0 : 0 ≤ r := by
        rcases hr with ⟨_, _, _, _, _, d, _, rfl⟩
        exact d.ratio_nonneg p
      exact le_trans hr0 (le_csSup hbdd_global hr)
  have hK_le_global : khintchineGaussianConst p ≤ A_global.{u} p := by
    have htend : Tendsto (fun n : ℕ ↦ A_const.{u} p n) atTop (𝓝 (khintchineGaussianConst p)) := by
      have heq : (fun n : ℕ ↦ A_const.{u} p n) = rademacherUnitNorm p := by
        funext n
        rcases theorem2_best_constants.{u} hp n with ⟨h1, h2, h3⟩
        exact h1.trans (h2.trans h3)
      rw [heq]
      exact tendsto_rademacherUnitNorm hp0
    exact le_of_tendsto htend (Filter.Eventually.of_forall hA_le_global)
  have hglobal_le_K : A_global.{u} p ≤ khintchineGaussianConst p := by
    rw [A_global_def]
    by_cases hne : {r : ℝ | ∃ (n : ℕ) (X : Type u) (_ : MeasurableSpace X) (μ : Measure X)
        (_ : IsProbabilityMeasure μ) (d : DiscreteMDSystem μ n),
        d.Nontrivial ∧ r = d.ratio p}.Nonempty
    · refine csSup_le hne ?_
      rintro r ⟨n, X, _, μ, _, d, hd, rfl⟩
      rw [DiscreteMDSystem.ratio_def, div_le_iff₀ hd.squareFnSup_pos]
      exact asymptotic_khintchine_bound hp d (d.nontrivial_iff.mp hd).2
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact ge_of_tendsto (tendsto_rademacherUnitNorm hp0)
        (Filter.Eventually.of_forall (fun n ↦ by
          rw [rademacherUnitNorm_def]; exact ENNReal.toReal_nonneg))
  exact ⟨le_antisymm hglobal_le_K hK_le_global, hhaar_eq, hrad_eq⟩

/-- For `p ≥ 3`, `A_{p,n} → A_p` as `n → ∞` (Section 1.3). -/
theorem tendsto_A_const_A_global {p : ℝ} (hp : 3 ≤ p) :
    Tendsto (fun n : ℕ ↦ A_const.{u} p n) atTop (𝓝 (A_global.{u} p)) := by
  have heq : (fun n : ℕ ↦ A_const.{u} p n) = rademacherUnitNorm p := by
    funext n
    rcases theorem2_best_constants.{u} hp n with ⟨h1, h2, h3⟩
    exact h1.trans (h2.trans h3)
  rw [heq, (A_global_eq_khintchineGaussianConst.{u} hp).1]
  exact tendsto_rademacherUnitNorm (by linarith)

/-- For `p ≥ 3`, `A_p = ⨆ n, A_{p,n}` (Section 1.3). -/
theorem A_global_eq_iSup {p : ℝ} (hp : 3 ≤ p) :
    A_global.{u} p = ⨆ n : ℕ, A_const.{u} p n := by
  have hmono : Monotone (fun n : ℕ ↦ A_const.{u} p n) :=
    monotone_nat_of_le_succ (fun n ↦ A_const_le_succ.{u} (by linarith) n)
  have hbdd : BddAbove (Set.range (fun n : ℕ ↦ A_const.{u} p n)) := by
    refine ⟨khintchineGaussianConst p, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rcases theorem2_best_constants.{u} hp n with ⟨h1, h2, h3⟩
    rw [h1, h2, h3]
    exact rademacherUnitNorm_le_khintchineGaussianConst hp n
  exact tendsto_nhds_unique (tendsto_A_const_A_global.{u} hp) (tendsto_atTop_ciSup hmono hbdd)

end

end Papers.arxiv_2401_16153
