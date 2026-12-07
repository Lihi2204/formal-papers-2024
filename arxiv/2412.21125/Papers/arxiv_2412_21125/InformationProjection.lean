module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico, "Optimal e-value testing
   for properly constrained hypotheses", arXiv:2412.21125, https://arxiv.org/abs/2412.21125.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2412_21125.SimplexPolytope

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.EReal.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Papers.arxiv_2412_21125.FiniteDomain
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Log-Utility Maximization, Reverse Information Projection, and Finite Loose Optimality

This module formalizes Appendix C (`app:loose`) of Eugenio Clerico, *Optimal e-value testing for
properly constrained hypotheses* (`arXiv:2412.21125v3`), under standard Lean axioms:

- Expected extended logarithmic utility `expectELog` and existence and `supp Q`-uniqueness of
  log-optimal e-variables (`lemma_logE`, `lemma:logE`).
- Reverse information projection ratio `klMinimizerRatio`, general KL-projection duality on
  finite domains (`lemma_gru`, `lemma:gru`), global minimizer uniqueness under full support
  (`lemma_gru_unique_of_fullSupport`), and a 1D non-uniqueness counterexample when
  `supp Q ⊊ X` (`lemma_gru_minimizer_nonunique_counterexample`).
- Inclusion `looseDualEClass Φ' Φ'' ⊆ eVars X H` (`looseDualEClass_subset_eVars`) and finite
  loose dual optimality (`lemma_loosefin`, `lemma:loosefin`) via affine Farkas duality.

## Main declarations

- `Papers.«arxiv-2412.21125».expectELog`, `Papers.«arxiv-2412.21125».lemma_logE`
- `Papers.«arxiv-2412.21125».klMinimizerRatio`, `Papers.«arxiv-2412.21125».lemma_gru`,
  `Papers.«arxiv-2412.21125».lemma_gru_unique_of_fullSupport`,
  `Papers.«arxiv-2412.21125».lemma_gru_minimizer_nonunique_counterexample`
- `Papers.«arxiv-2412.21125».looseDualEClass_subset_eVars`,
  `Papers.«arxiv-2412.21125».lemma_loosefin`

## Source correspondence

- Appendix C (`app:loose`, `main.tex:858–886`): `expectELog`, `lemma_logE` (`lemma:logE`),
  `klMinimizerRatio`, `lemma_gru` / `lemma_gru_unique_of_fullSupport` (`lemma:gru`),
  `looseDualEClass_subset_eVars`, `lemma_loosefin` (`lemma:loosefin`).

## Formalization Notes

- In `lemma:gru` (`main.tex:865–868`, `arXiv:2412.21125v3`), for a general `Q ∈ 𝒫_X` whose
  support is a proper subset of `X`, the minimiser `P_Q ∈ H` of `P ↦ KL(Q | P)` need not be
  globally unique on `X`: `KL(Q | P)` depends on `P({x})` only for `x ∈ supp Q` once
  `supp Q ⊆ supp P`. This is witnessed on a three-point subset of `ℝ¹` by
  `lemma_gru_minimizer_nonunique_counterexample` (see `README.md#formalization-notes`).
  Theorem `lemma_gru` proves the sharp general form for arbitrary `Q ∈ 𝒫_X` (existence of a
  minimiser, `supp Q ⊆ supp P_Q`, uniqueness of `P_Q({x})` on `supp Q` and hence global
  uniqueness of `klMinimizerRatio X Q P_Q`, e-variable membership, log-utility optimality, and
  ratio coincidence on `supp Q`), and `lemma_gru_unique_of_fullSupport` proves global uniqueness
  of `P_Q` when `supp Q = X`.
-/

public section

namespace Papers.arxiv_2412_21125

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Prob (n : ℕ) := ProbabilityMeasure (EuclideanSpace ℝ (Fin n))

private lemma isFiniteMeasure_subMeasure {n : ℕ} {X : Set (Euc n)}
    (hX : IsClosed X) (P : Prob n) : IsFiniteMeasure (subMeasure X P) :=
  ⟨by rw [subMeasure_apply hX P MeasurableSet.univ]; exact measure_lt_top _ _⟩

private lemma euc_sum_apply {ι : Type*} {d : ℕ} (s : Finset ι)
    (g : ι → Euc d) (i : Fin d) : (∑ a ∈ s, g a) i = ∑ a ∈ s, g a i :=
  map_sum ((LinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toLinearMap) g s

/-! ### Expected extended logarithmic utility and reverse information projection (Appendix C) -/

/-- Expected extended logarithmic utility `∑_{x ∈ X, Q({x}) > 0} Q({x}) elog (E x)` valued in
`[-∞, +∞]`. -/
noncomputable def expectELog {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (Q : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) (E : X → ℝ) : EReal :=
  ∑' x : X,
    if (Q : Measure (EuclideanSpace ℝ (Fin n))) {(x : EuclideanSpace ℝ (Fin n))} = 0 then 0
    else (((Q : Measure (EuclideanSpace ℝ (Fin n))).real {(x : EuclideanSpace ℝ (Fin n))} : ℝ) :
      EReal) * elog (E x)

theorem expectELog_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (Q : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) (E : X → ℝ) :
    expectELog X Q E =
      ∑' x : X,
        if (Q : Measure (EuclideanSpace ℝ (Fin n))) {(x : EuclideanSpace ℝ (Fin n))} = 0 then 0
        else (((Q : Measure (EuclideanSpace ℝ (Fin n))).real
          {(x : EuclideanSpace ℝ (Fin n))} : ℝ) : EReal) * elog (E x) := by rfl

/-- On a finite domain `X`, `expectELog X Q E` equals the finite sum over `X`. -/
theorem expectELog_eq_sum {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} [Fintype X]
    (Q : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) (E : X → ℝ) :
    expectELog X Q E =
      ∑ x : X,
        if (Q : Measure (EuclideanSpace ℝ (Fin n))) {(x : EuclideanSpace ℝ (Fin n))} = 0 then 0
        else (((Q : Measure (EuclideanSpace ℝ (Fin n))).real
          {(x : EuclideanSpace ℝ (Fin n))} : ℝ) : EReal) * elog (E x) :=
  tsum_fintype _

private lemma finset_sum_ereal_eq_bot_iff {ι : Type*} (s : Finset ι) (f : ι → EReal) :
    ∑ i ∈ s, f i = ⊥ ↔ ∃ i ∈ s, f i = ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, EReal.add_eq_bot_iff, ih]; simp

private lemma expectELog_ne_bot_iff {n : ℕ} {X : Set (Euc n)} [Finite X]
    {Q : Prob n} (hQ : Q ∈ probSpace X) (E : X → ℝ) :
    expectELog X Q E ≠ ⊥ ↔ ∀ x : X, x.1 ∈ (Q : Measure (Euc n)).support → 0 < E x := by
  cases nonempty_fintype X
  rw [expectELog_eq_sum, ne_eq, finset_sum_ereal_eq_bot_iff, not_exists]
  refine forall_congr' fun x ↦ ?_
  simp only [Finset.mem_univ, true_and]
  by_cases h0 : (Q : Measure (Euc n)) {x.1} = 0
  · have hns : x.1 ∉ (Q : Measure (Euc n)).support := fun hs ↦
      ((mem_support_iff_measure_singleton_pos hQ x).mp hs).ne' h0
    simp [h0, hns]
  · have hs : x.1 ∈ (Q : Measure (Euc n)).support :=
      (mem_support_iff_measure_singleton_pos hQ x).mpr (pos_iff_ne_zero.mpr h0)
    have hq_pos : 0 < (Q : Measure (Euc n)).real {x.1} :=
      ENNReal.toReal_pos h0 (measure_ne_top _ _)
    rw [ite_eq_right h0]
    by_cases hEx : E x ≤ 0
    · rw [elog_of_nonpos hEx, EReal.coe_mul_bot_of_pos hq_pos]
      exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd (h hs) (not_lt.mpr hEx)⟩
    · have hp : 0 < E x := not_le.mp hEx
      rw [elog_of_pos hp, ← EReal.coe_mul]
      exact ⟨fun _ _ ↦ hp, fun _ ↦ EReal.coe_ne_bot _⟩

/-- When `E` is strictly positive on `supp Q` on a finite domain `X`, `expectELog X Q E` is the
coercion to `EReal` of `∑ x : X, Q({x}) * Real.log (E x)`. -/
theorem expectELog_eq_coe_of_pos_on_support {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    [Fintype X] {Q : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hQ : Q ∈ probSpace X)
    {E : X → ℝ}
    (hpos : ∀ x : X, (x : EuclideanSpace ℝ (Fin n)) ∈
      (Q : Measure (EuclideanSpace ℝ (Fin n))).support → 0 < E x) :
    expectELog X Q E =
      ((∑ x : X, (Q : Measure (EuclideanSpace ℝ (Fin n))).real
        {(x : EuclideanSpace ℝ (Fin n))} * Real.log (E x) : ℝ) : EReal) := by
  rw [expectELog_eq_sum, EReal.coe_finsetSum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h0 : (Q : Measure (Euc n)) {x.1} = 0
  · simp [h0, Measure.real]
  · have hs := (mem_support_iff_measure_singleton_pos hQ x).mpr (pos_iff_ne_zero.mpr h0)
    rw [ite_eq_right h0, elog_of_pos (hpos x hs), ← EReal.coe_mul]

private lemma continuousOn_sum_real {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {t : Set α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun a ↦ ∑ i ∈ s, f i a) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_sum_real {ι α : Type*} (s : Finset ι) {l : Filter α}
    {f : ι → α → ℝ} {c : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma expectELog_maximizer_eq_on_support {n : ℕ} {X : Set (Euc n)} (hX : IsClosed X)
    [Finite X] {H : Set (Prob n)} (hH : H ⊆ probSpace X) {Q : Prob n} (hQ : Q ∈ probSpace X)
    {E₁ E₂ : X → ℝ}
    (hE₁ : E₁ ∈ {E ∈ eVars X H | ∀ E' ∈ eVars X H, expectELog X Q E' ≤ expectELog X Q E})
    (hE₂ : E₂ ∈ {E ∈ eVars X H | ∀ E' ∈ eVars X H, expectELog X Q E' ≤ expectELog X Q E})
    (x : X) (hx : x.1 ∈ (Q : Measure (Euc n)).support) : E₁ x = E₂ x := by
  cases nonempty_fintype X
  have h1_mem := const_one_mem_eVars hX hH
  have h1_val : expectELog X Q (fun _ : X ↦ (1 : ℝ)) = 0 := by
    rw [expectELog_eq_coe_of_pos_on_support hQ fun _ _ ↦ zero_lt_one]; simp
  have hE₁_nn : 0 ≤ expectELog X Q E₁ := h1_val ▸ hE₁.2 _ h1_mem
  have hE₂_nn : 0 ≤ expectELog X Q E₂ := h1_val ▸ hE₂.2 _ h1_mem
  have hpos₁ := (expectELog_ne_bot_iff hQ E₁).mp fun hb ↦
    not_le_of_gt EReal.bot_lt_zero (hb ▸ hE₁_nn)
  have hpos₂ := (expectELog_ne_bot_iff hQ E₂).mp fun hb ↦
    not_le_of_gt EReal.bot_lt_zero (hb ▸ hE₂_nn)
  by_contra hne
  let Em : X → ℝ := fun y ↦ (1 / 2 : ℝ) * E₁ y + (1 / 2 : ℝ) * E₂ y
  have hEm_mem : Em ∈ eVars X H := by
    obtain ⟨hnn₁, hle₁⟩ := (mem_eVars_iff_expectReal_le_one hX).mp hE₁.1
    obtain ⟨hnn₂, hle₂⟩ := (mem_eVars_iff_expectReal_le_one hX).mp hE₂.1
    refine (mem_eVars_iff_expectReal_le_one hX).mpr
      ⟨fun y ↦ by dsimp [Em]; linarith [hnn₁ y, hnn₂ y], fun P hPH ↦ ?_⟩
    have _ : IsFiniteMeasure (subMeasure X P) := isFiniteMeasure_subMeasure hX P
    have hlin : expectReal X P Em =
        (1 / 2 : ℝ) * expectReal X P E₁ + (1 / 2 : ℝ) * expectReal X P E₂ := by
      simp only [expectReal_apply, integral_fintype Integrable.of_finite, Em, smul_eq_mul,
        mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      exact congr_arg₂ (· + ·) (Finset.sum_congr rfl fun y _ ↦ by ring)
        (Finset.sum_congr rfl fun y _ ↦ by ring)
    linarith [hle₁ P hPH, hle₂ P hPH]
  have hpos_m : ∀ y : X, y.1 ∈ (Q : Measure (Euc n)).support → 0 < Em y := fun y hy ↦ by
    dsimp [Em]; linarith [hpos₁ y hy, hpos₂ y hy]
  let q : X → ℝ := fun y ↦ (Q : Measure (Euc n)).real {y.1}
  have hqx_pos : 0 < q x :=
    ENNReal.toReal_pos ((mem_support_iff_measure_singleton_pos hQ x).mp hx).ne' (measure_ne_top _ _)
  have hstrict_x : q x * ((1 / 2 : ℝ) * Real.log (E₁ x) + (1 / 2 : ℝ) * Real.log (E₂ x)) <
      q x * Real.log (Em x) := by
    refine mul_lt_mul_of_pos_left ?_ hqx_pos
    have hsc := strictConcaveOn_log_Ioi.2 (hpos₁ x hx) (hpos₂ x hx) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simpa only [Em, smul_eq_mul] using hsc
  have hle_all : ∀ y : X,
      q y * ((1 / 2 : ℝ) * Real.log (E₁ y) + (1 / 2 : ℝ) * Real.log (E₂ y)) ≤
        q y * Real.log (Em y) := fun y ↦ by
    by_cases hy0 : (Q : Measure (Euc n)) {y.1} = 0
    · simp [q, hy0, Measure.real]
    · have hys := (mem_support_iff_measure_singleton_pos hQ y).mpr (pos_iff_ne_zero.mpr hy0)
      refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
      have hc := strictConcaveOn_log_Ioi.concaveOn.2 (hpos₁ y hys) (hpos₂ y hys)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa only [Em, smul_eq_mul] using hc
  let F : (X → ℝ) → ℝ := fun E ↦ ∑ y : X, q y * Real.log (E y)
  have hsum_lt : (1 / 2 : ℝ) * F E₁ + (1 / 2 : ℝ) * F E₂ < F Em := by
    have hrew : (1 / 2 : ℝ) * F E₁ + (1 / 2 : ℝ) * F E₂ =
        ∑ y : X, q y * ((1 / 2 : ℝ) * Real.log (E₁ y) + (1 / 2 : ℝ) * Real.log (E₂ y)) := by
      simp only [F, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    exact hrew ▸ Finset.sum_lt_sum (fun y _ ↦ hle_all y) ⟨x, Finset.mem_univ x, hstrict_x⟩
  have hle₁ : F Em ≤ F E₁ := by
    have h := hE₁.2 Em hEm_mem
    rwa [expectELog_eq_coe_of_pos_on_support hQ hpos_m,
      expectELog_eq_coe_of_pos_on_support hQ hpos₁, EReal.coe_le_coe_iff] at h
  have hle₂ : F Em ≤ F E₂ := by
    have h := hE₂.2 Em hEm_mem
    rwa [expectELog_eq_coe_of_pos_on_support hQ hpos_m,
      expectELog_eq_coe_of_pos_on_support hQ hpos₂, EReal.coe_le_coe_iff] at h
  linarith

/-- Likelihood ratio `E_Q(x) = Q({x}) / P({x})` on `supp Q` and `0` outside `supp Q`
(`main.tex:866`). -/
noncomputable def klMinimizerRatio {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (Q P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) : X → ℝ :=
  fun x ↦
    @ite ℝ ((x : EuclideanSpace ℝ (Fin n)) ∈ (Q : Measure (EuclideanSpace ℝ (Fin n))).support)
      (Classical.propDecidable _)
      ((Q : Measure (EuclideanSpace ℝ (Fin n))).real {(x : EuclideanSpace ℝ (Fin n))} /
        (P : Measure (EuclideanSpace ℝ (Fin n))).real {(x : EuclideanSpace ℝ (Fin n))})
      0

theorem klMinimizerRatio_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (Q P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    klMinimizerRatio X Q P = fun x : X ↦
      @ite ℝ ((x : EuclideanSpace ℝ (Fin n)) ∈ (Q : Measure (EuclideanSpace ℝ (Fin n))).support)
        (Classical.propDecidable _)
        ((Q : Measure (EuclideanSpace ℝ (Fin n))).real {(x : EuclideanSpace ℝ (Fin n))} /
          (P : Measure (EuclideanSpace ℝ (Fin n))).real {(x : EuclideanSpace ℝ (Fin n))})
        0 := by rfl

@[simp]
theorem klMinimizerRatio_apply {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (Q P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) (x : X) :
    klMinimizerRatio X Q P x =
      @ite ℝ ((x : EuclideanSpace ℝ (Fin n)) ∈ (Q : Measure (EuclideanSpace ℝ (Fin n))).support)
        (Classical.propDecidable _)
        ((Q : Measure (EuclideanSpace ℝ (Fin n))).real {(x : EuclideanSpace ℝ (Fin n))} /
          (P : Measure (EuclideanSpace ℝ (Fin n))).real {(x : EuclideanSpace ℝ (Fin n))})
        0 := by rfl

private lemma ac_subMeasure_iff_support_subset {n : ℕ} {X : Set (Euc n)} (hX : IsClosed X)
    [Finite X] {Q P : Prob n} (hQ : Q ∈ probSpace X) (hP : P ∈ probSpace X) :
    subMeasure X Q ≪ subMeasure X P ↔
      (Q : Measure (Euc n)).support ⊆ (P : Measure (Euc n)).support := by
  cases nonempty_fintype X
  refine ⟨fun hac z hz ↦ ?_, fun hsub s hs ↦ ?_⟩
  · let x : X := ⟨z, mem_probSpace_iff.mp hQ hz⟩
    have hQ_pos := (mem_support_iff_measure_singleton_pos hQ x).mp hz
    have hP_ne : subMeasure X P {x} ≠ 0 := fun h0 ↦
      hQ_pos.ne' (subMeasure_singleton hX Q x ▸ hac h0)
    rw [subMeasure_singleton hX P x] at hP_ne
    exact (mem_support_iff_measure_singleton_pos hP x).mpr (pos_iff_ne_zero.mpr hP_ne)
  · rw [← lintegral_indicator_one s.toFinite.measurableSet, lintegral_fintype]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hxs : x ∈ s
    · have hP0 : (P : Measure (Euc n)) {x.1} = 0 :=
        subMeasure_singleton hX P x ▸ measure_mono_null (singleton_subset_iff.mpr hxs) hs
      have hnsP : x.1 ∉ (P : Measure (Euc n)).support := fun hp ↦
        ((mem_support_iff_measure_singleton_pos hP x).mp hp).ne' hP0
      have hQ0 : (Q : Measure (Euc n)) {x.1} = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt fun hq ↦
        hnsP (hsub ((mem_support_iff_measure_singleton_pos hQ x).mpr hq)))
      simp [subMeasure_singleton hX Q x, hQ0]
    · simp [hxs]

private lemma support_subset_iff_probToSimplex_pos {n d : ℕ} {X : Set (Euc n)} (e : X ≃ Fin d)
    {Q P : Prob n} (hQ : Q ∈ probSpace X) (hP : P ∈ probSpace X) :
    (Q : Measure (Euc n)).support ⊆ (P : Measure (Euc n)).support ↔
      ∀ i : Fin d, (e.symm i).1 ∈ (Q : Measure (Euc n)).support → 0 < probToSimplex e P i := by
  have _ : Finite X := Finite.of_equiv (Fin d) e.symm
  refine ⟨fun hsub i hi ↦ ?_, fun hpos z hz ↦ ?_⟩
  · have hp := (mem_support_iff_measure_singleton_pos hP (e.symm i)).mp (hsub hi)
    rw [probToSimplex_apply]; exact ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  · let x : X := ⟨z, mem_probSpace_iff.mp hQ hz⟩
    have hp := hpos (e x) (by simpa [e.symm_apply_apply] using hz)
    rw [probToSimplex_apply, e.symm_apply_apply] at hp
    exact (mem_support_iff_measure_singleton_pos hP x).mpr
      (pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hp)

private lemma klDiv_subMeasure_eq_of_support_subset {n : ℕ} {X : Set (Euc n)} (hX : IsClosed X)
    [Fintype X] {Q P : Prob n} (hQ : Q ∈ probSpace X) (hP : P ∈ probSpace X)
    (hsub : (Q : Measure (Euc n)).support ⊆ (P : Measure (Euc n)).support) :
    InformationTheory.klDiv (subMeasure X Q) (subMeasure X P) =
      ENNReal.ofReal (∑ x : X, (Q : Measure (Euc n)).real {x.1} *
        Real.log ((Q : Measure (Euc n)).real {x.1} / (P : Measure (Euc n)).real {x.1})) ∧
    0 ≤ ∑ x : X, (Q : Measure (Euc n)).real {x.1} *
        Real.log ((Q : Measure (Euc n)).real {x.1} / (P : Measure (Euc n)).real {x.1}) := by
  let μQ := subMeasure X Q
  let μP := subMeasure X P
  have _ : IsProbabilityMeasure μQ := isProbabilityMeasure_subMeasure hX hQ
  have _ : IsProbabilityMeasure μP := isProbabilityMeasure_subMeasure hX hP
  have hac : μQ ≪ μP := (ac_subMeasure_iff_support_subset hX hQ hP).mpr hsub
  have hint : Integrable (llr μQ μP) μQ := Integrable.of_finite
  have hsum_eq : ∫ x, llr μQ μP x ∂μQ =
      ∑ x : X, (Q : Measure (Euc n)).real {x.1} *
        Real.log ((Q : Measure (Euc n)).real {x.1} / (P : Measure (Euc n)).real {x.1}) := by
    rw [integral_fintype hint]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hq_eq : μQ.real {x} = (Q : Measure (Euc n)).real {x.1} := by
      simp [μQ, Measure.real, subMeasure_singleton hX Q x]
    rw [smul_eq_mul, hq_eq]
    by_cases hq0 : (Q : Measure (Euc n)) {x.1} = 0
    · simp [hq0, Measure.real]
    · have hxQ := (mem_support_iff_measure_singleton_pos hQ x).mpr (pos_iff_ne_zero.mpr hq0)
      have hp_pos := (mem_support_iff_measure_singleton_pos hP x).mp (hsub hxQ)
      have hμP_ne0 : μP {x} ≠ 0 := by rw [subMeasure_singleton hX P x]; exact hp_pos.ne'
      rw [llr_def]; dsimp only
      rw [Measure.rnDeriv_eq_measure_singleton_div hμP_ne0 (measure_ne_top _ _),
        subMeasure_singleton hX Q x, subMeasure_singleton hX P x, ENNReal.toReal_div]
      rfl
  have hnn := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hac hint
  rw [probReal_univ, probReal_univ, add_sub_cancel_right, hsum_eq] at hnn
  refine ⟨?_, hnn⟩
  rw [InformationTheory.klDiv_of_ac_of_integrable hac hint, probReal_univ, probReal_univ,
    add_sub_cancel_right, hsum_eq]

/-- **Lemma 27** (`lemma:gru`, `main.tex:865–868`, general sharp form for arbitrary `Q ∈ 𝒫_X`):
For a properly loosely constrained hypothesis `H` on a closed finite domain `X` and any
`Q ∈ probSpace X`:
1. `P ↦ klDiv (subMeasure X Q) (subMeasure X P)` attains a finite minimum over `P ∈ H`;
2. Every minimiser `P_Q ∈ H` satisfies `supp Q ⊆ supp P_Q`, agrees with every other minimiser on
   `supp Q` (so `klMinimizerRatio X Q P_Q` is independent of the choice of minimiser), yields an
   e-variable `klMinimizerRatio X Q P_Q ∈ eVars X H` that maximises `expectELog X Q` over
   `eVars X H`, and coincides on `supp Q` with any `E ∈ eVars X H` represented as
   `Q({x}) / P({x})` on `supp Q` for some `P ∈ H` with `supp Q ⊆ supp P`. -/
theorem lemma_gru {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X) [Finite X]
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    (hH : IsProperlyLooselyConstrained X H)
    {Q : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hQ : Q ∈ probSpace X) :
    (∃ P_Q ∈ H,
      InformationTheory.klDiv (subMeasure X Q) (subMeasure X P_Q) < ⊤ ∧
      ∀ P ∈ H, InformationTheory.klDiv (subMeasure X Q) (subMeasure X P_Q) ≤
        InformationTheory.klDiv (subMeasure X Q) (subMeasure X P)) ∧
    ∀ P_Q ∈ H,
      (∀ P ∈ H, InformationTheory.klDiv (subMeasure X Q) (subMeasure X P_Q) ≤
        InformationTheory.klDiv (subMeasure X Q) (subMeasure X P)) →
      (Q : Measure (EuclideanSpace ℝ (Fin n))).support ⊆
        (P_Q : Measure (EuclideanSpace ℝ (Fin n))).support ∧
      (∀ P' ∈ H,
        (∀ P ∈ H, InformationTheory.klDiv (subMeasure X Q) (subMeasure X P') ≤
          InformationTheory.klDiv (subMeasure X Q) (subMeasure X P)) →
        (∀ x : X, (x : EuclideanSpace ℝ (Fin n)) ∈
          (Q : Measure (EuclideanSpace ℝ (Fin n))).support →
            (P' : Measure (EuclideanSpace ℝ (Fin n))) {(x : EuclideanSpace ℝ (Fin n))} =
              (P_Q : Measure (EuclideanSpace ℝ (Fin n))) {(x : EuclideanSpace ℝ (Fin n))}) ∧
        klMinimizerRatio X Q P' = klMinimizerRatio X Q P_Q) ∧
      klMinimizerRatio X Q P_Q ∈ eVars X H ∧
      (∀ E' ∈ eVars X H, expectELog X Q E' ≤ expectELog X Q (klMinimizerRatio X Q P_Q)) ∧
      (∀ E ∈ eVars X H, ∀ P ∈ H,
        (Q : Measure (EuclideanSpace ℝ (Fin n))).support ⊆
          (P : Measure (EuclideanSpace ℝ (Fin n))).support →
        (∀ x : X, (x : EuclideanSpace ℝ (Fin n)) ∈
          (Q : Measure (EuclideanSpace ℝ (Fin n))).support →
            E x = (Q : Measure (EuclideanSpace ℝ (Fin n))).real {(x : EuclideanSpace ℝ (Fin n))} /
              (P : Measure (EuclideanSpace ℝ (Fin n))).real {(x : EuclideanSpace ℝ (Fin n))}) →
        ∀ x : X, (x : EuclideanSpace ℝ (Fin n)) ∈
          (Q : Measure (EuclideanSpace ℝ (Fin n))).support →
            E x = klMinimizerRatio X Q P_Q x) := by
  classical
  cases nonempty_fintype X
  let d := Fintype.card X
  let e : X ≃ Fin d := Fintype.equivFin X
  obtain ⟨m', m'', Φ', Φ'', hΦ⟩ := isProperlyLooselyConstrained_iff.mp hH
  obtain ⟨hHyp, -⟩ := isProperLooseConstraintPair_iff.mp hΦ
  obtain ⟨_, hH_sub⟩ := isHypothesis_iff.mp hHyp
  obtain ⟨κ, f, c, hpoly⟩ :=
    exists_polyhedron_of_isLooseConstraintPair hX e hΦ.isLooseConstraintPair
  obtain ⟨P₀, hP₀H, hP₀_supp⟩ := exists_fullSupport_of_isProperLooseConstraintPair hX hΦ
  have hQ_sub_P₀ : (Q : Measure (Euc n)).support ⊆ (P₀ : Measure (Euc n)).support :=
    hP₀_supp.symm ▸ mem_probSpace_iff.mp hQ
  let q : X → ℝ := fun x ↦ (Q : Measure (Euc n)).real {x.1}
  have hq_nn : ∀ x : X, 0 ≤ q x := fun _ ↦ measureReal_nonneg
  have hq_pos : ∀ x : X, x.1 ∈ (Q : Measure (Euc n)).support → 0 < q x := fun x hx ↦
    ENNReal.toReal_pos ((mem_support_iff_measure_singleton_pos hQ x).mp hx).ne' (measure_ne_top _ _)
  have hq_eq0 : ∀ x : X, x.1 ∉ (Q : Measure (Euc n)).support → q x = 0 := fun x hx ↦ by
    have h0 : (Q : Measure (Euc n)) {x.1} = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt fun hp ↦
      hx ((mem_support_iff_measure_singleton_pos hQ x).mpr hp))
    simp [q, h0, Measure.real]
  have hq_sum : ∑ x : X, q x = 1 := by
    have _ : IsProbabilityMeasure (subMeasure X Q) := isProbabilityMeasure_subMeasure hX hQ
    have h1 : expectReal X Q (fun _ ↦ (1 : ℝ)) = 1 := by simp [expectReal_apply]
    rw [expectReal_eq_sum_probToSimplex e] at h1
    rw [← e.symm.sum_comp]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h1
    simp [q, probToSimplex_apply, Measure.real]
  let klVec : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    ∑ i : Fin d, q (e.symm i) * Real.log (q (e.symm i) / v i)
  have hklVec_P : ∀ P ∈ H, (Q : Measure (Euc n)).support ⊆ (P : Measure (Euc n)).support →
      InformationTheory.klDiv (subMeasure X Q) (subMeasure X P) =
        ENNReal.ofReal (klVec (probToSimplex e P)) ∧ 0 ≤ klVec (probToSimplex e P) := by
    intro P hPH hsub
    obtain ⟨heq, hnn⟩ := klDiv_subMeasure_eq_of_support_subset hX hQ (hH_sub hPH) hsub
    have hsum : (∑ x : X, q x * Real.log (q x / (P : Measure (Euc n)).real {x.1})) =
        klVec (probToSimplex e P) := by
      rw [← e.symm.sum_comp]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [probToSimplex_apply, Measure.real]
    exact ⟨heq.trans (congr_arg ENNReal.ofReal hsum), hsum ▸ hnn⟩
  let L₀ : ℝ := klVec (probToSimplex e P₀)
  let HQ : ℝ := ∑ i : Fin d, q (e.symm i) * Real.log (q (e.symm i))
  let lbv : Fin d → ℝ := fun i ↦
    if (e.symm i).1 ∈ (Q : Measure (Euc n)).support then
      min (probToSimplex e P₀ i) (Real.exp ((HQ - L₀) / q (e.symm i)))
    else 0
  let Kv : Set (EuclideanSpace ℝ (Fin d)) :=
    TauCeti.polyhedron f c ∩ ⋂ i : Fin d, {v | lbv i ≤ v i}
  have hP₀_Kv : probToSimplex e P₀ ∈ Kv := ⟨hpoly ▸ mem_image_of_mem _ hP₀H,
    mem_iInter.mpr fun i ↦ by
      dsimp [lbv]
      split_ifs
      · exact min_le_left _ _
      · rw [probToSimplex_apply]; exact ENNReal.toReal_nonneg⟩
  have hpoly_comp : IsCompact (TauCeti.polyhedron f c) := by
    refine (isCompact_stdSimplexEuc d).of_isClosed_subset (isClosed_polyhedron f c) ?_
    rw [← hpoly]; rintro _ ⟨P, hPH, rfl⟩
    exact (probToSimplex_mem_intrinsicInterior_iff e (hH_sub hPH)).1
  have hKv_comp : IsCompact Kv :=
    hpoly_comp.of_isClosed_subset ((isClosed_polyhedron f c).inter
      (isClosed_iInter fun i ↦ isClosed_le continuous_const
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i))) inter_subset_left
  have hP₀_pos := (support_subset_iff_probToSimplex_pos e hQ (hH_sub hP₀H)).mp hQ_sub_P₀
  have hpos_Kv : ∀ v ∈ Kv, ∀ i : Fin d,
      (e.symm i).1 ∈ (Q : Measure (Euc n)).support → 0 < v i := by
    intro v hv i hi
    have hlb : 0 < lbv i := by
      simp only [lbv, hi, ↓reduceIte, lt_min_iff]
      exact ⟨hP₀_pos i hi, Real.exp_pos _⟩
    exact hlb.trans_le (mem_iInter.mp hv.2 i)
  have hkl_cont : ContinuousOn klVec Kv := by
    refine continuousOn_sum_real _ fun i _ ↦ ?_
    by_cases hi : (e.symm i).1 ∈ (Q : Measure (Euc n)).support
    · have hci : ContinuousOn (fun v : Euc d ↦ v i) Kv :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).continuousOn
      exact continuousOn_const.mul ((continuousOn_const.div hci fun v hv ↦
        (hpos_Kv v hv i hi).ne').log fun v hv ↦
          (div_pos (hq_pos (e.symm i) hi) (hpos_Kv v hv i hi)).ne')
    · simp [hq_eq0 (e.symm i) hi, continuousOn_const]
  obtain ⟨vQ, hvQ_Kv, hvQ_min⟩ := hKv_comp.exists_isMinOn ⟨_, hP₀_Kv⟩ hkl_cont
  obtain ⟨PQ₀, hPQ₀H, hvQ_eq⟩ := hpoly ▸ hvQ_Kv.1
  have hPQ₀_min : ∀ P ∈ H, InformationTheory.klDiv (subMeasure X Q) (subMeasure X PQ₀) ≤
      InformationTheory.klDiv (subMeasure X Q) (subMeasure X P) := by
    have hPQ₀_supp : (Q : Measure (Euc n)).support ⊆ (PQ₀ : Measure (Euc n)).support :=
      (support_subset_iff_probToSimplex_pos e hQ (hH_sub hPQ₀H)).mpr fun i hi ↦
        hvQ_eq.symm ▸ hpos_Kv vQ hvQ_Kv i hi
    obtain ⟨hkl_PQ₀, _⟩ := hklVec_P PQ₀ hPQ₀H hPQ₀_supp
    intro P hPH
    by_cases hsub : (Q : Measure (Euc n)).support ⊆ (P : Measure (Euc n)).support
    · obtain ⟨hkl_P, _⟩ := hklVec_P P hPH hsub
      rw [hkl_PQ₀, hkl_P, hvQ_eq]
      by_cases hle : klVec (probToSimplex e P) ≤ L₀
      · refine ENNReal.ofReal_le_ofReal (hvQ_min ⟨hpoly ▸ mem_image_of_mem _ hPH,
          mem_iInter.mpr fun i ↦ ?_⟩)
        obtain ⟨hnn_v, hsum_v⟩ := mem_stdSimplexEuc_iff.mp
          (probToSimplex_mem_intrinsicInterior_iff e (hH_sub hPH)).1
        have hP_pos := (support_subset_iff_probToSimplex_pos e hQ (hH_sub hPH)).mp hsub
        dsimp [lbv]
        split_ifs with hi
        · refine min_le_of_right_le ?_
          have hvi_pos := hP_pos i hi
          have hterm : ∀ j : Fin d,
              q (e.symm j) * Real.log (q (e.symm j)) +
                (if j = i then -(q (e.symm i) * Real.log (probToSimplex e P i)) else 0) ≤
              q (e.symm j) * Real.log (q (e.symm j) / probToSimplex e P j) := fun j ↦ by
            by_cases hji : j = i
            · subst hji; simp only [↓reduceIte]
              rw [Real.log_div (hq_pos (e.symm j) hi).ne' hvi_pos.ne']
              ring_nf; exact le_rfl
            · simp only [hji, ↓reduceIte, add_zero]
              by_cases hj : (e.symm j).1 ∈ (Q : Measure (Euc n)).support
              · have hvj_pos := hP_pos j hj
                have hvj_le1 : probToSimplex e P j ≤ 1 :=
                  hsum_v ▸ Finset.single_le_sum (fun r _ ↦ hnn_v r) (Finset.mem_univ j)
                refine mul_le_mul_of_nonneg_left (Real.log_le_log (hq_pos (e.symm j) hj) ?_)
                  (hq_nn (e.symm j))
                exact (le_div_iff₀ hvj_pos).mpr (by nlinarith [hq_pos (e.symm j) hj, hvj_le1])
              · simp [hq_eq0 (e.symm j) hj]
          have hsum_ge : HQ - q (e.symm i) * Real.log (probToSimplex e P i) ≤
              klVec (probToSimplex e P) := by
            have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
            rw [Finset.sum_add_distrib] at hs
            simpa [HQ, klVec, sub_eq_add_neg] using hs
          have hlog : (HQ - L₀) / q (e.symm i) ≤ Real.log (probToSimplex e P i) :=
            (div_le_iff₀ (hq_pos (e.symm i) hi)).mpr (by linarith)
          exact Real.exp_log hvi_pos ▸ Real.exp_le_exp.mpr hlog
        · exact hnn_v i
      · exact (ENNReal.ofReal_le_ofReal (hvQ_min hP₀_Kv)).trans
          (ENNReal.ofReal_le_ofReal (le_of_lt (not_le.mp hle)))
    · rw [InformationTheory.klDiv_of_not_ac fun hac ↦
        hsub ((ac_subMeasure_iff_support_subset hX hQ (hH_sub hPH)).mp hac)]
      exact le_top
  have hP₀_fin : InformationTheory.klDiv (subMeasure X Q) (subMeasure X P₀) < ⊤ := by
    rw [(hklVec_P P₀ hP₀H hQ_sub_P₀).1]; exact ENNReal.ofReal_lt_top
  refine ⟨⟨PQ₀, hPQ₀H, (hPQ₀_min P₀ hP₀H).trans_lt hP₀_fin, hPQ₀_min⟩, ?_⟩
  intro P_Q hPQ_H hPQ_min
  have hPQ_supp_of_min : ∀ P' ∈ H,
      (∀ P ∈ H, InformationTheory.klDiv (subMeasure X Q) (subMeasure X P') ≤
        InformationTheory.klDiv (subMeasure X Q) (subMeasure X P)) →
      (Q : Measure (Euc n)).support ⊆ (P' : Measure (Euc n)).support := by
    intro P' hP'H hP'_min
    have hlt : InformationTheory.klDiv (subMeasure X Q) (subMeasure X P') < ⊤ :=
      (hP'_min P₀ hP₀H).trans_lt hP₀_fin
    by_contra hnsub
    rw [InformationTheory.klDiv_of_not_ac fun hac ↦
      hnsub ((ac_subMeasure_iff_support_subset hX hQ (hH_sub hP'H)).mp hac)] at hlt
    exact lt_irrefl ⊤ hlt
  have hPQ_supp := hPQ_supp_of_min P_Q hPQ_H hPQ_min
  obtain ⟨hkl_PQ, hnn_PQ⟩ := hklVec_P P_Q hPQ_H hPQ_supp
  have huniq_supp : ∀ P' ∈ H,
      (∀ P ∈ H, InformationTheory.klDiv (subMeasure X Q) (subMeasure X P') ≤
        InformationTheory.klDiv (subMeasure X Q) (subMeasure X P)) →
      (∀ x : X, x.1 ∈ (Q : Measure (Euc n)).support →
        (P' : Measure (Euc n)) {x.1} = (P_Q : Measure (Euc n)) {x.1}) ∧
      klMinimizerRatio X Q P' = klMinimizerRatio X Q P_Q := by
    intro P' hP'H hP'_min
    have hP'_supp := hPQ_supp_of_min P' hP'H hP'_min
    obtain ⟨hkl_P', hnn_P'⟩ := hklVec_P P' hP'H hP'_supp
    have heq_kl : klVec (probToSimplex e P') = klVec (probToSimplex e P_Q) :=
      le_antisymm ((ENNReal.ofReal_le_ofReal_iff hnn_PQ).mp (hkl_PQ ▸ hkl_P' ▸ hP'_min P_Q hPQ_H))
        ((ENNReal.ofReal_le_ofReal_iff hnn_P').mp (hkl_PQ ▸ hkl_P' ▸ hPQ_min P' hP'H))
    have hpt : ∀ x : X, x.1 ∈ (Q : Measure (Euc n)).support →
        (P' : Measure (Euc n)) {x.1} = (P_Q : Measure (Euc n)) {x.1} := by
      intro x hx
      let v₁ := probToSimplex e P'
      let v₂ := probToSimplex e P_Q
      suffices hv_eq : v₁ (e x) = v₂ (e x) by
        refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
        simpa [v₁, v₂, probToSimplex_apply, e.symm_apply_apply] using hv_eq
      by_contra hne
      let vm : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂
      have hvm_poly : vm ∈ TauCeti.polyhedron f c :=
        TauCeti.convex_polyhedron (hpoly ▸ mem_image_of_mem _ hP'H)
          (hpoly ▸ mem_image_of_mem _ hPQ_H) (by norm_num) (by norm_num) (by norm_num)
      obtain ⟨Pm, hPmH, hPm_eq⟩ := hpoly ▸ hvm_poly
      have hv1_pos := (support_subset_iff_probToSimplex_pos e hQ (hH_sub hP'H)).mp hP'_supp
      have hv2_pos := (support_subset_iff_probToSimplex_pos e hQ (hH_sub hPQ_H)).mp hPQ_supp
      have hPm_supp : (Q : Measure (Euc n)).support ⊆ (Pm : Measure (Euc n)).support :=
        (support_subset_iff_probToSimplex_pos e hQ (hH_sub hPmH)).mpr fun i hi ↦ by
          rw [hPm_eq]
          change 0 < (1 / 2 : ℝ) * v₁ i + (1 / 2 : ℝ) * v₂ i
          linarith [hv1_pos i hi, hv2_pos i hi]
      obtain ⟨hkl_Pm, hnn_Pm⟩ := hklVec_P Pm hPmH hPm_supp
      have hterm_le : ∀ i : Fin d,
          q (e.symm i) * Real.log (q (e.symm i) / vm i) ≤
            (1 / 2 : ℝ) * (q (e.symm i) * Real.log (q (e.symm i) / v₁ i)) +
              (1 / 2 : ℝ) * (q (e.symm i) * Real.log (q (e.symm i) / v₂ i)) := fun i ↦ by
        by_cases hi : (e.symm i).1 ∈ (Q : Measure (Euc n)).support
        · have hqi := hq_pos (e.symm i) hi
          have h1i : 0 < v₁ i := hv1_pos i hi
          have h2i : 0 < v₂ i := hv2_pos i hi
          have hmi : 0 < vm i := by change 0 < (1 / 2 : ℝ) * v₁ i + (1 / 2 : ℝ) * v₂ i; linarith
          have hconc : (1 / 2 : ℝ) * Real.log (v₁ i) + (1 / 2 : ℝ) * Real.log (v₂ i) ≤
              Real.log (vm i) := by
            have hc := strictConcaveOn_log_Ioi.concaveOn.2 h1i h2i
              (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
            simpa only [vm, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hc
          rw [Real.log_div hqi.ne' hmi.ne', Real.log_div hqi.ne' h1i.ne',
            Real.log_div hqi.ne' h2i.ne']
          nlinarith
        · simp [hq_eq0 (e.symm i) hi]
      have hstrict_i :
          q (e.symm (e x)) * Real.log (q (e.symm (e x)) / vm (e x)) <
            (1 / 2 : ℝ) * (q (e.symm (e x)) * Real.log (q (e.symm (e x)) / v₁ (e x))) +
              (1 / 2 : ℝ) * (q (e.symm (e x)) * Real.log (q (e.symm (e x)) / v₂ (e x))) := by
        have hix : (e.symm (e x)).1 ∈ (Q : Measure (Euc n)).support := by
          simpa [e.symm_apply_apply] using hx
        have hqi := hq_pos (e.symm (e x)) hix
        have h1i : 0 < v₁ (e x) := hv1_pos (e x) hix
        have h2i : 0 < v₂ (e x) := hv2_pos (e x) hix
        have hmi : 0 < vm (e x) := by
          change 0 < (1 / 2 : ℝ) * v₁ (e x) + (1 / 2 : ℝ) * v₂ (e x); linarith
        have hsc : (1 / 2 : ℝ) * Real.log (v₁ (e x)) + (1 / 2 : ℝ) * Real.log (v₂ (e x)) <
            Real.log (vm (e x)) := by
          have hs := strictConcaveOn_log_Ioi.2 h1i h2i hne
            (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
          simpa only [vm, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hs
        rw [Real.log_div hqi.ne' hmi.ne', Real.log_div hqi.ne' h1i.ne',
          Real.log_div hqi.ne' h2i.ne']
        nlinarith
      have hlt_kl : klVec vm < (1 / 2 : ℝ) * klVec v₁ + (1 / 2 : ℝ) * klVec v₂ := by
        have hsum_lt := Finset.sum_lt_sum (fun i _ ↦ hterm_le i)
          ⟨e x, Finset.mem_univ (e x), hstrict_i⟩
        simpa only [klVec, Finset.sum_add_distrib, ← Finset.mul_sum] using hsum_lt
      have hmin_le := hPQ_min Pm hPmH
      rw [hkl_PQ, hkl_Pm] at hmin_le
      have hge := (ENNReal.ofReal_le_ofReal_iff hnn_Pm).mp hmin_le
      rw [hPm_eq] at hge
      linarith [heq_kl]
    refine ⟨hpt, funext fun x ↦ ?_⟩
    rw [klMinimizerRatio_apply, klMinimizerRatio_apply]
    split_ifs with hx
    · simp [Measure.real, hpt x hx]
    · rfl
  let EQ := klMinimizerRatio X Q P_Q
  have hEQ_pos : ∀ x : X, x.1 ∈ (Q : Measure (Euc n)).support → 0 < EQ x := fun x hx ↦ by
    have hp := (mem_support_iff_measure_singleton_pos (hH_sub hPQ_H) x).mp (hPQ_supp hx)
    dsimp only [EQ]; rw [klMinimizerRatio_apply, ite_eq_left hx]
    exact div_pos (hq_pos x hx) (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _))
  have hEQ_mem : EQ ∈ eVars X H := by
    refine (mem_eVars_iff_expectReal_le_one hX).mpr ⟨fun x ↦ ?_, fun P hPH ↦ ?_⟩
    · by_cases hx : x.1 ∈ (Q : Measure (Euc n)).support
      · exact (hEQ_pos x hx).le
      · dsimp only [EQ]; rw [klMinimizerRatio_apply, ite_eq_right hx]
    · let v₀ := probToSimplex e P_Q
      let v := probToSimplex e P
      have hv₀_pos := (support_subset_iff_probToSimplex_pos e hQ (hH_sub hPQ_H)).mp hPQ_supp
      let g : ℝ → ℝ := fun t ↦ ∑ i : Fin d,
        if (e.symm i).1 ∈ (Q : Measure (Euc n)).support then
          q (e.symm i) * ((v₀ i - v i) / ((1 - t) * v₀ i + t * v i))
        else 0
      have hg_tendsto : Tendsto g (𝓝 0) (𝓝 (g 0)) := by
        refine tendsto_sum_real _ fun i _ ↦ ?_
        by_cases hi : (e.symm i).1 ∈ (Q : Measure (Euc n)).support
        · simp only [hi, ↓reduceIte]
          have hden : ContinuousAt (fun t : ℝ ↦ (1 - t) * v₀ i + t * v i) 0 := by fun_prop
          have hv0_pos_i : 0 < v₀ i := hv₀_pos i hi
          have hne0 : (1 - (0 : ℝ)) * v₀ i + 0 * v i ≠ 0 := by linarith
          exact (continuousAt_const.mul (continuousAt_const.div hden hne0)).tendsto
        · simp only [hi, ↓reduceIte]; exact tendsto_const_nhds
      have hg_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ g t := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        let vt : EuclideanSpace ℝ (Fin d) := (1 - t) • v₀ + t • v
        have hvt_poly : vt ∈ TauCeti.polyhedron f c :=
          TauCeti.convex_polyhedron (hpoly ▸ mem_image_of_mem _ hPQ_H)
            (hpoly ▸ mem_image_of_mem _ hPH) (by linarith [ht.2]) ht.1.le (by ring)
        obtain ⟨P_t, hPtH, hPt_eq⟩ := hpoly ▸ hvt_poly
        obtain ⟨hnn_v, -⟩ := mem_stdSimplexEuc_iff.mp
          (probToSimplex_mem_intrinsicInterior_iff e (hH_sub hPH)).1
        have hvt_pos : ∀ i : Fin d, (e.symm i).1 ∈ (Q : Measure (Euc n)).support → 0 < vt i :=
          fun i hi ↦ add_pos_of_pos_of_nonneg (mul_pos (by linarith [ht.2]) (hv₀_pos i hi))
            (mul_nonneg ht.1.le (hnn_v i))
        have hPt_supp : (Q : Measure (Euc n)).support ⊆ (P_t : Measure (Euc n)).support :=
          (support_subset_iff_probToSimplex_pos e hQ (hH_sub hPtH)).mpr fun i hi ↦
            hPt_eq.symm ▸ hvt_pos i hi
        obtain ⟨hkl_Pt, hnn_Pt⟩ := hklVec_P P_t hPtH hPt_supp
        have hkl_le : klVec v₀ ≤ klVec vt := by
          have hm := hPQ_min P_t hPtH
          rw [hkl_PQ, hkl_Pt] at hm
          have hge := (ENNReal.ofReal_le_ofReal_iff hnn_Pt).mp hm
          rwa [hPt_eq] at hge
        have hdiff_nn : 0 ≤ ∑ i : Fin d,
            (q (e.symm i) * Real.log (q (e.symm i) / vt i) -
              q (e.symm i) * Real.log (q (e.symm i) / v₀ i)) := by
          rw [Finset.sum_sub_distrib]; linarith
        have hterm_ub : ∀ i : Fin d,
            q (e.symm i) * Real.log (q (e.symm i) / vt i) -
              q (e.symm i) * Real.log (q (e.symm i) / v₀ i) ≤
            t * (if (e.symm i).1 ∈ (Q : Measure (Euc n)).support then
              q (e.symm i) * ((v₀ i - v i) / ((1 - t) * v₀ i + t * v i)) else 0) := fun i ↦ by
          by_cases hi : (e.symm i).1 ∈ (Q : Measure (Euc n)).support
          · simp only [hi, ↓reduceIte]
            have hqi := hq_pos (e.symm i) hi
            have hv0i := hv₀_pos i hi
            have hvti := hvt_pos i hi
            have hlog_eq : Real.log (q (e.symm i) / vt i) - Real.log (q (e.symm i) / v₀ i) =
                Real.log (v₀ i / vt i) := by
              rw [Real.log_div hqi.ne' hvti.ne', Real.log_div hqi.ne' hv0i.ne',
                Real.log_div hv0i.ne' hvti.ne']
              ring
            have hvt_def : vt i = (1 - t) * v₀ i + t * v i := rfl
            have hub := Real.log_le_sub_one_of_pos (div_pos hv0i hvti)
            have halg : v₀ i / vt i - 1 = t * ((v₀ i - v i) / ((1 - t) * v₀ i + t * v i)) := by
              rw [← hvt_def]
              have hne : vt i ≠ 0 := hvti.ne'
              field_simp [hne]; rw [hvt_def]; ring
            have hmul := mul_le_mul_of_nonneg_left (hlog_eq.trans_le (hub.trans_eq halg)) hqi.le
            linarith
          · simp [hi, hq_eq0 (e.symm i) hi]
        have htg : 0 ≤ t * g t := by
          refine hdiff_nn.trans ((Finset.sum_le_sum fun i _ ↦ hterm_ub i).trans_eq ?_)
          rw [Finset.mul_sum]
        exact nonneg_of_mul_nonneg_right htg ht.1
      have hg0_nn : 0 ≤ g 0 :=
        ge_of_tendsto (hg_tendsto.mono_left nhdsWithin_le_nhds) hg_ev
      have hg0_eq : g 0 = 1 - expectReal X P EQ := by
        rw [expectReal_eq_sum_probToSimplex e, ← hq_sum, ← e.symm.sum_comp,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : (e.symm i).1 ∈ (Q : Measure (Euc n)).support
        · have hv0i : 0 < v₀ i := hv₀_pos i hi
          simp only [hi, ↓reduceIte, sub_zero, one_mul, zero_mul, add_zero]
          dsimp only [EQ, q]
          rw [klMinimizerRatio_apply, ite_eq_left hi]
          have h1 : v₀ i = (P_Q : Measure (Euc n)).real {(e.symm i).1} := by
            simp [v₀, probToSimplex_apply, Measure.real]
          have h2 : v i = probToSimplex e P i := rfl
          rw [← h1, ← h2]
          field_simp [hv0i.ne']
        · dsimp only [EQ]; rw [klMinimizerRatio_apply, ite_eq_right hi]
          simp [hi, hq_eq0 (e.symm i) hi]
      linarith
  have hEQ_opt : ∀ E' ∈ eVars X H, expectELog X Q E' ≤ expectELog X Q EQ := by
    intro E' hE'
    by_cases hbot : expectELog X Q E' = ⊥
    · rw [hbot]; exact bot_le
    · have hpos' := (expectELog_ne_bot_iff hQ E').mp hbot
      rw [expectELog_eq_coe_of_pos_on_support hQ hpos',
        expectELog_eq_coe_of_pos_on_support hQ hEQ_pos, EReal.coe_le_coe_iff]
      obtain ⟨hnn', hle'⟩ := (mem_eVars_iff_expectReal_le_one hX).mp hE'
      have hterm : ∀ x : X, q x * Real.log (E' x) - q x * Real.log (EQ x) ≤
          (P_Q : Measure (Euc n)).real {x.1} * E' x - q x := fun x ↦ by
        by_cases hx : x.1 ∈ (Q : Measure (Euc n)).support
        · have hqx := hq_pos x hx
          have hEQx := hEQ_pos x hx
          have hE'x := hpos' x hx
          have hp_pos := (mem_support_iff_measure_singleton_pos (hH_sub hPQ_H) x).mp (hPQ_supp hx)
          have hpx : 0 < (P_Q : Measure (Euc n)).real {x.1} :=
            ENNReal.toReal_pos hp_pos.ne' (measure_ne_top _ _)
          have hlog : Real.log (E' x) - Real.log (EQ x) ≤ E' x / EQ x - 1 := by
            rw [← Real.log_div hE'x.ne' hEQx.ne']
            exact Real.log_le_sub_one_of_pos (div_pos hE'x hEQx)
          have hmul := mul_le_mul_of_nonneg_left hlog hqx.le
          have hratio : q x * (E' x / EQ x - 1) =
              (P_Q : Measure (Euc n)).real {x.1} * E' x - q x := by
            dsimp only [EQ]; rw [klMinimizerRatio_apply, ite_eq_left hx]
            change q x * (E' x / (q x / (P_Q : Measure (Euc n)).real {x.1}) - 1) = _
            field_simp [hqx.ne', hpx.ne']
          linarith
        · simp only [hq_eq0 x hx, zero_mul, sub_zero]
          exact mul_nonneg measureReal_nonneg (hnn' x)
      have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hterm x
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hq_sum] at hsum
      have hexp_PQ :
          (∑ x : X, (P_Q : Measure (Euc n)).real {x.1} * E' x) = expectReal X P_Q E' := by
        rw [expectReal_eq_sum_probToSimplex e, ← e.symm.sum_comp]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [probToSimplex_apply, Measure.real]
      linarith [hle' P_Q hPQ_H, hexp_PQ]
  refine ⟨hPQ_supp, huniq_supp, hEQ_mem, hEQ_opt, fun E hE P hPH hP_supp hE_eq x hx ↦ ?_⟩
  have hE_pos : ∀ y : X, y.1 ∈ (Q : Measure (Euc n)).support → 0 < E y := fun y hy ↦ by
    rw [hE_eq y hy]
    have hp := (mem_support_iff_measure_singleton_pos (hH_sub hPH) y).mp (hP_supp hy)
    exact div_pos (hq_pos y hy) (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _))
  obtain ⟨hkl_P, hnn_P⟩ := hklVec_P P hPH hP_supp
  have hkl_le_P : klVec (probToSimplex e P_Q) ≤ klVec (probToSimplex e P) := by
    have hm := hPQ_min P hPH
    rw [hkl_PQ, hkl_P] at hm
    exact (ENNReal.ofReal_le_ofReal_iff hnn_P).mp hm
  have hELog_EQ : expectELog X Q EQ = ((klVec (probToSimplex e P_Q) : ℝ) : EReal) := by
    rw [expectELog_eq_coe_of_pos_on_support hQ hEQ_pos]
    congr 1; rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : (e.symm i).1 ∈ (Q : Measure (Euc n)).support
    · dsimp only [EQ, q]; rw [klMinimizerRatio_apply, ite_eq_left hi]
      simp [probToSimplex_apply, Measure.real]
    · have h0 := hq_eq0 (e.symm i) hi
      dsimp only [q] at h0 ⊢; rw [h0]; simp
  have hELog_E : expectELog X Q E = ((klVec (probToSimplex e P) : ℝ) : EReal) := by
    rw [expectELog_eq_coe_of_pos_on_support hQ hE_pos]
    congr 1; rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : (e.symm i).1 ∈ (Q : Measure (Euc n)).support
    · dsimp only [q]; rw [hE_eq (e.symm i) hi]
      simp [probToSimplex_apply, Measure.real]
    · have h0 := hq_eq0 (e.symm i) hi
      dsimp only [q] at h0 ⊢; rw [h0]; simp
  have hEQ_le_E : expectELog X Q EQ ≤ expectELog X Q E := by
    rw [hELog_EQ, hELog_E, EReal.coe_le_coe_iff]; exact hkl_le_P
  exact expectELog_maximizer_eq_on_support hX hH_sub hQ
    ⟨hE, fun E' hE' ↦ (hEQ_opt E' hE').trans hEQ_le_E⟩ ⟨hEQ_mem, hEQ_opt⟩ x hx

/-- **Lemma 26** (`lemma:logE`, `main.tex:858–863`): For a properly loosely constrained
hypothesis `H` on a closed finite domain `X` and any `Q ∈ probSpace X`, the set of e-variables in
`eVars X H` maximising `expectELog X Q` is non-empty, and all its elements agree on `supp Q`. -/
theorem lemma_logE {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X) [Finite X]
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    (hH : IsProperlyLooselyConstrained X H)
    {Q : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hQ : Q ∈ probSpace X) :
    {E ∈ eVars X H | ∀ E' ∈ eVars X H, expectELog X Q E' ≤ expectELog X Q E}.Nonempty ∧
    ∀ E₁ ∈ {E ∈ eVars X H | ∀ E' ∈ eVars X H, expectELog X Q E' ≤ expectELog X Q E},
      ∀ E₂ ∈ {E ∈ eVars X H | ∀ E' ∈ eVars X H, expectELog X Q E' ≤ expectELog X Q E},
        ∀ x : X, (x : EuclideanSpace ℝ (Fin n)) ∈
          (Q : Measure (EuclideanSpace ℝ (Fin n))).support → E₁ x = E₂ x := by
  obtain ⟨m', m'', Φ', Φ'', hΦ⟩ := isProperlyLooselyConstrained_iff.mp hH
  have hH_sub := (isHypothesis_iff.mp (isProperLooseConstraintPair_iff.mp hΦ).1).2
  obtain ⟨⟨P_Q, hPQ_H, _, hPQ_min⟩, hall⟩ := lemma_gru hX hH hQ
  obtain ⟨_, _, hEQ_mem, hEQ_opt, _⟩ := hall P_Q hPQ_H hPQ_min
  exact ⟨⟨klMinimizerRatio X Q P_Q, hEQ_mem, hEQ_opt⟩,
    fun _ hE₁ _ hE₂ x hx ↦ expectELog_maximizer_eq_on_support hX hH_sub hQ hE₁ hE₂ x hx⟩

/-- **Lemma 27 (full-support uniqueness)** (`lemma:gru`, `main.tex:865–868`): When `supp Q = X`,
the reverse information projection `P_Q ∈ H` minimising `klDiv (subMeasure X Q) (subMeasure X P)`
over `P ∈ H` is globally unique. -/
theorem lemma_gru_unique_of_fullSupport {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsClosed X) [Finite X]
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    (hH : IsProperlyLooselyConstrained X H)
    {Q : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hQ : Q ∈ probSpace X)
    (hQ_supp : (Q : Measure (EuclideanSpace ℝ (Fin n))).support = X) :
    ∃! P_Q, P_Q ∈ H ∧
      ∀ P ∈ H, InformationTheory.klDiv (subMeasure X Q) (subMeasure X P_Q) ≤
        InformationTheory.klDiv (subMeasure X Q) (subMeasure X P) := by
  cases nonempty_fintype X
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  obtain ⟨m', m'', Φ', Φ'', hΦ⟩ := isProperlyLooselyConstrained_iff.mp hH
  have hH_sub := (isHypothesis_iff.mp (isProperLooseConstraintPair_iff.mp hΦ).1).2
  obtain ⟨⟨P_Q, hPQ_H, _, hPQ_min⟩, hall⟩ := lemma_gru hX hH hQ
  refine ⟨P_Q, ⟨hPQ_H, hPQ_min⟩, fun P' ⟨hP'H, hP'_min⟩ ↦ ?_⟩
  have hpt := ((hall P_Q hPQ_H hPQ_min).2.1 P' hP'H hP'_min).1
  refine probToSimplex_injOn e (hH_sub hP'H) (hH_sub hPQ_H) ?_
  ext i
  have hi : (e.symm i).1 ∈ (Q : Measure (Euc n)).support := hQ_supp ▸ (e.symm i).2
  simp [probToSimplex_apply, hpt (e.symm i) hi]

/-- **Counterexample to global minimiser uniqueness in `lemma:gru` when `supp Q ⊊ X`**
(`main.tex:865–868`, `arXiv:2412.21125v3`; see `README.md#formalization-notes`):
On the three-point domain `X = {-1, 0, 1} ⊆ ℝ¹` with tight constraint `Φ'(x) = 2x² - 1` and
slack constraint `Φ''(x) = x`, `H` is properly loosely constrained, `Q = δ₀ ∈ 𝒫_X` has
`supp Q = {0} ⊊ X`, and two distinct fully supported measures `P₁, P₂ ∈ H` both minimise
`P ↦ InformationTheory.klDiv (subMeasure X Q) (subMeasure X P)` over `P ∈ H`. -/
theorem lemma_gru_minimizer_nonunique_counterexample :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1))) (_ : IsClosed X) (_ : Finite X)
      (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))))
      (Φ' Φ'' : X → EuclideanSpace ℝ (Fin 1))
      (Q P₁ P₂ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))),
      IsProperLooseConstraintPair X H Φ' Φ'' ∧
      IsProperlyLooselyConstrained X H ∧
      Q ∈ probSpace X ∧
      (Q : Measure (EuclideanSpace ℝ (Fin 1))).support ⊂ X ∧
      P₁ ∈ H ∧ P₂ ∈ H ∧ P₁ ≠ P₂ ∧
      (P₁ : Measure (EuclideanSpace ℝ (Fin 1))).support = X ∧
      (P₂ : Measure (EuclideanSpace ℝ (Fin 1))).support = X ∧
      (∀ P ∈ H, InformationTheory.klDiv (subMeasure X Q) (subMeasure X P₁) ≤
        InformationTheory.klDiv (subMeasure X Q) (subMeasure X P)) ∧
      (∀ P ∈ H, InformationTheory.klDiv (subMeasure X Q) (subMeasure X P₂) ≤
        InformationTheory.klDiv (subMeasure X Q) (subMeasure X P)) := by
  let pt : ℝ → Euc 1 := fun r ↦ WithLp.toLp 2 fun _ ↦ r
  let X : Set (Euc 1) := {pt (-1), pt 0, pt 1}
  let g : Fin 3 → X := ![⟨pt (-1), by simp [X]⟩, ⟨pt 0, by simp [X]⟩, ⟨pt 1, by simp [X]⟩]
  have hg_bij : Function.Bijective g := by
    refine ⟨fun i j hij ↦ ?_, ?_⟩
    · have h0 := congr_arg (fun x : X ↦ x.1 0) hij
      fin_cases i <;> fin_cases j <;> first | rfl | norm_num [g, pt] at h0
    · rintro ⟨z, hz⟩
      simp only [X, mem_insert_iff, mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  let e : X ≃ Fin 3 := (Equiv.ofBijective g hg_bij).symm
  have he_symm : ∀ i : Fin 3, e.symm i = g i := fun _ ↦ rfl
  have _ : Finite X := Finite.of_equiv (Fin 3) e.symm
  have _ : Fintype X := Fintype.ofEquiv (Fin 3) e.symm
  have hX : IsClosed X := X.toFinite.isClosed
  let Φ' : X → Euc 1 := fun x ↦ pt (2 * (x.1 0) ^ 2 - 1)
  let Φ'' : X → Euc 1 := fun x ↦ pt (x.1 0)
  let H : Set (Prob 1) := {P ∈ probPhi X Φ' ∩ probPhi X Φ'' |
    expectVec X P Φ' = 0 ∧ ∀ j : Fin 1, 0 ≤ expectVec X P Φ'' j}
  have hH_eq : H = {P ∈ probSpace X |
      expectVec X P Φ' = 0 ∧ ∀ j : Fin 1, 0 ≤ expectVec X P Φ'' j} := by
    dsimp only [H]
    rw [probPhi_eq_probSpace_of_finite hX Φ', probPhi_eq_probSpace_of_finite hX Φ'', inter_self]
  let v₁ : Euc 3 := WithLp.toLp 2 ![1 / 4, 1 / 2, 1 / 4]
  let v₂ : Euc 3 := WithLp.toLp 2 ![1 / 8, 1 / 2, 3 / 8]
  have hv₁ : v₁ ∈ stdSimplexEuc 3 := mem_stdSimplexEuc_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [v₁], by rw [Fin.sum_univ_three]; norm_num [v₁]⟩
  have hv₂ : v₂ ∈ stdSimplexEuc 3 := mem_stdSimplexEuc_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [v₂], by rw [Fin.sum_univ_three]; norm_num [v₂]⟩
  let P₁ := simplexToProb e ⟨v₁, hv₁⟩
  let P₂ := simplexToProb e ⟨v₂, hv₂⟩
  have hP_mem_H : ∀ (v : Euc 3) (hv : v ∈ stdSimplexEuc 3),
      v 0 - v 1 + v 2 = 0 → -v 0 + v 2 ≥ 0 → simplexToProb e ⟨v, hv⟩ ∈ H := by
    intro v hv hc1 hc2
    rw [hH_eq]
    refine ⟨simplexToProb_mem_probSpace e ⟨v, hv⟩, ?_, fun j ↦ ?_⟩
    · ext k; fin_cases k
      rw [expectVec_eq_sum_probToSimplex e, probToSimplex_simplexToProb, euc_sum_apply,
        Fin.sum_univ_three]
      simp only [he_symm, g, Φ', pt, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith
    · fin_cases j
      rw [expectVec_eq_sum_probToSimplex e, probToSimplex_simplexToProb, euc_sum_apply,
        Fin.sum_univ_three]
      simp only [he_symm, g, Φ'', pt, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      linarith
  have hP₁H : P₁ ∈ H := hP_mem_H v₁ hv₁ (by norm_num [v₁]) (by norm_num [v₁])
  have hP₂H : P₂ ∈ H := hP_mem_H v₂ hv₂ (by norm_num [v₂]) (by norm_num [v₂])
  have hP₁_ne_P₂ : P₁ ≠ P₂ := fun h ↦ by
    have hv := congr_arg (fun P ↦ probToSimplex e P 0) h
    rw [probToSimplex_simplexToProb, probToSimplex_simplexToProb] at hv
    norm_num [v₁, v₂] at hv
  have hsupp_full : ∀ (v : Euc 3) (hv : v ∈ stdSimplexEuc 3), (∀ i, 0 < v i) →
      (simplexToProb e ⟨v, hv⟩ : Measure (Euc 1)).support = X := fun v hv hpos ↦ by
    have hpX := simplexToProb_mem_probSpace e ⟨v, hv⟩
    have hint : probToSimplex e (simplexToProb e ⟨v, hv⟩) ∈
        intrinsicInterior ℝ (stdSimplexEuc 3) := by
      rw [probToSimplex_simplexToProb, lemma_relintsupp]; exact ⟨hv, hpos⟩
    exact ((probToSimplex_mem_intrinsicInterior_iff e hpX).2.mp hint).2
  have hP₁_supp : (P₁ : Measure (Euc 1)).support = X :=
    hsupp_full v₁ hv₁ fun i ↦ by fin_cases i <;> norm_num [v₁]
  have hP₂_supp : (P₂ : Measure (Euc 1)).support = X :=
    hsupp_full v₂ hv₂ fun i ↦ by fin_cases i <;> norm_num [v₂]
  have hHyp : IsHypothesis X H := isHypothesis_iff.mpr ⟨⟨P₁, hP₁H⟩, fun P hPH ↦ (hH_eq ▸ hPH).1⟩
  have h0_relint : (0 : Euc (1 + 1)) ∈
      intrinsicInterior ℝ (convexHull ℝ (range (pairConstraint Φ' Φ''))) := by
    apply interior_subset_intrinsicInterior
    rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4)) ?_
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    have hu0 : |u (Fin.castAdd 1 0)| < 1 / 4 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u (Fin.castAdd 1 0)).trans_lt hu
    have hu1 : |u (Fin.natAdd 1 0)| < 1 / 4 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u (Fin.natAdd 1 0)).trans_lt hu
    rw [abs_lt] at hu0 hu1
    let u₀ := u (Fin.castAdd 1 0)
    let u₁ := u (Fin.natAdd 1 0)
    let w : Fin 3 → ℝ := ![(1 + u₀ - 2 * u₁) / 4, (1 - u₀) / 2, (1 + u₀ + 2 * u₁) / 4]
    have hw_nn : ∀ i : Fin 3, 0 ≤ w i := fun i ↦ by
      fin_cases i <;> dsimp [w] <;> linarith [hu0.1, hu0.2, hu1.1, hu1.2]
    have hw_sum : ∑ i : Fin 3, w i = 1 := by
      rw [Fin.sum_univ_three]; simp [w]; ring
    have hcm : (Finset.univ : Finset (Fin 3)).centerMass w
        (fun i ↦ pairConstraint Φ' Φ'' (g i)) = u := by
      rw [Finset.centerMass, hw_sum, inv_one, one_smul, Fin.sum_univ_three]
      ext r
      refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) r <;> fin_cases k
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pairConstraint_castAdd]
        dsimp [w, g, Φ', pt, u₀, u₁]
        ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pairConstraint_natAdd]
        dsimp [w, g, Φ'', pt, u₀, u₁]
        ring
    rw [← hcm]
    exact (convex_convexHull ℝ _).centerMass_mem (fun i _ ↦ hw_nn i) (hw_sum.symm ▸ zero_lt_one)
      fun i _ ↦ subset_convexHull ℝ _ (mem_range_self (g i))
  have hPropPair : IsProperLooseConstraintPair X H Φ' Φ'' :=
    isProperLooseConstraintPair_iff.mpr
      ⟨hHyp, continuous_of_discreteTopology, continuous_of_discreteTopology, h0_relint, rfl⟩
  let Q : Prob 1 := diracProb (pt 0)
  have hQ_supp : (Q : Measure (Euc 1)).support = {pt 0} := support_diracProb (pt 0)
  have hQ_prob : Q ∈ probSpace X := by
    rw [mem_probSpace_iff, hQ_supp, singleton_subset_iff]; simp [X]
  have hQ_ssub : (Q : Measure (Euc 1)).support ⊂ X := by
    rw [hQ_supp]
    refine ⟨singleton_subset_iff.mpr (by simp [X]), fun hsub ↦ ?_⟩
    have h1 := mem_singleton_iff.mp (hsub (by simp [X] : pt 1 ∈ X))
    have hval := congr_arg (fun z : Euc 1 ↦ z 0) h1
    norm_num [pt] at hval
  have hkl_H : ∀ P ∈ H,
      InformationTheory.klDiv (subMeasure X Q) (subMeasure X P) =
        ENNReal.ofReal (Real.log 2) := by
    intro P hPH
    rw [hH_eq] at hPH
    rcases hPH with ⟨hPX, hP', -⟩
    obtain ⟨hnn_p, hsum_p⟩ := mem_stdSimplexEuc_iff.mp
      (probToSimplex_mem_intrinsicInterior_iff e hPX).1
    rw [Fin.sum_univ_three] at hsum_p
    have hc1 : probToSimplex e P 0 - probToSimplex e P 1 + probToSimplex e P 2 = 0 := by
      have hv := congr_arg (fun u : Euc 1 ↦ u 0) hP'
      rw [expectVec_eq_sum_probToSimplex e, euc_sum_apply, Fin.sum_univ_three] at hv
      simp only [he_symm, g, Φ', pt, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hv
      linarith
    have hp1 : probToSimplex e P 1 = 1 / 2 := by linarith
    have hsub_supp : (Q : Measure (Euc 1)).support ⊆ (P : Measure (Euc 1)).support := by
      rw [hQ_supp, singleton_subset_iff]
      have hpos1 : 0 < probToSimplex e P 1 := by linarith
      rw [probToSimplex_apply, he_symm] at hpos1
      exact (mem_support_iff_measure_singleton_pos hPX (g 1)).mpr
        (pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hpos1)
    obtain ⟨heq_kl, -⟩ := klDiv_subMeasure_eq_of_support_subset hX hQ_prob hPX hsub_supp
    rw [heq_kl]
    congr 1
    rw [← e.symm.sum_comp, Fin.sum_univ_three]
    have hq0 : (Q : Measure (Euc 1)).real {(e.symm 0).1} = 0 := by
      have hne : pt (-1) ≠ pt 0 := fun h ↦ by have := congr_arg (· 0) h; norm_num [pt] at this
      simp [Q, he_symm, g, Measure.real, coe_diracProb, Measure.dirac_apply' _
        (measurableSet_singleton _),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne.symm)]
    have hq1 : (Q : Measure (Euc 1)).real {(e.symm 1).1} = 1 := by
      simp [Q, he_symm, g, Measure.real, coe_diracProb]
    have hq2 : (Q : Measure (Euc 1)).real {(e.symm 2).1} = 0 := by
      have hne : pt 1 ≠ pt 0 := fun h ↦ by have := congr_arg (· 0) h; norm_num [pt] at this
      simp [Q, he_symm, g, Measure.real, coe_diracProb, Measure.dirac_apply' _
        (measurableSet_singleton _),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne.symm)]
    have hp1' : (P : Measure (Euc 1)).real {(e.symm 1).1} = 1 / 2 := by
      simpa [probToSimplex_apply, Measure.real] using hp1
    rw [hq0, hq1, hq2, hp1']
    norm_num
  refine ⟨X, hX, inferInstance, H, Φ', Φ'', Q, P₁, P₂, hPropPair,
    isProperlyLooselyConstrained_iff.mpr ⟨1, 1, Φ', Φ'', hPropPair⟩,
    hQ_prob, hQ_ssub, hP₁H, hP₂H, hP₁_ne_P₂, hP₁_supp, hP₂_supp,
    fun P hPH ↦ by rw [hkl_H P₁ hP₁H, hkl_H P hPH],
    fun P hPH ↦ by rw [hkl_H P₂ hP₂H, hkl_H P hPH]⟩

/-! ### Loose dual e-class and finite loose optimality `lemma:loosefin` (Appendix C) -/

/-- Every candidate in `looseDualEClass Φ' Φ''` is a valid e-variable for `H` when `(Φ', Φ'')` is
a loose constraint pair on a closed domain `X` (`main.tex:885`). -/
theorem looseDualEClass_subset_eVars {n m' m'' : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsClosed X) {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ' : X → EuclideanSpace ℝ (Fin m')} {Φ'' : X → EuclideanSpace ℝ (Fin m'')}
    (hΦ : IsLooseConstraintPair X H Φ' Φ'') :
    looseDualEClass Φ' Φ'' ⊆ eVars X H := by
  intro E hE
  obtain ⟨p, hp, rfl⟩ := mem_looseDualEClass_iff.mp hE
  obtain ⟨hp2, hnn⟩ := mem_looseLambda_iff.mp hp
  obtain ⟨_, hΦ'_cont, hΦ''_cont, _, hH_eq⟩ := isLooseConstraintPair_iff.mp hΦ
  have hmeas : Measurable (looseDualEVar Φ' Φ'' p) := by
    rw [looseDualEVar_def]; fun_prop
  refine mem_eVars_iff.mpr (isEVariable_iff.mpr ⟨hmeas, hnn, fun P hPH ↦ ?_⟩)
  rw [hH_eq] at hPH
  rcases hPH with ⟨⟨hPΦ', hPΦ''⟩, hP', hP''⟩
  have hPX : P ∈ probSpace X := probPhi_subset_probSpace X Φ' hPΦ'
  let μ := subMeasure X P
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_subMeasure hX hPX
  have hint' : Integrable Φ' μ := ((mem_probPhi_iff_integrable hΦ'_cont.measurable).mp hPΦ').2
  have hint'' : Integrable Φ'' μ := ((mem_probPhi_iff_integrable hΦ''_cont.measurable).mp hPΦ'').2
  have hint1 : Integrable (fun x : X ↦ (innerSL ℝ p.1) (Φ' x)) μ :=
    (innerSL ℝ p.1).integrable_comp hint'
  have hint2 : Integrable (fun x : X ↦ (innerSL ℝ p.2) (Φ'' x)) μ :=
    (innerSL ℝ p.2).integrable_comp hint''
  have hint1' : Integrable (fun x : X ↦ (1 : ℝ) - (innerSL ℝ p.1) (Φ' x)) μ :=
    (integrable_const 1).sub hint1
  have hf_eq : looseDualEVar Φ' Φ'' p =
      fun x : X ↦ (1 : ℝ) - (innerSL ℝ p.1) (Φ' x) - (innerSL ℝ p.2) (Φ'' x) := by
    ext x; simp [looseDualEVar_apply]
  have hint_f : Integrable (looseDualEVar Φ' Φ'' p) μ := hf_eq ▸ hint1'.sub hint2
  rw [expectENN_apply, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_f (ae_of_all _ hnn)]
  refine ENNReal.ofReal_le_one.mpr ?_
  rw [hf_eq, integral_sub hint1' hint2, integral_sub (integrable_const 1) hint1,
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    (innerSL ℝ p.1).integral_comp_comm hint', (innerSL ℝ p.2).integral_comp_comm hint'',
    ← expectVec_apply X P Φ', ← expectVec_apply X P Φ'',
    innerSL_apply_apply, innerSL_apply_apply, hP', inner_zero_right, sub_zero]
  have hinner_nn : 0 ≤ inner ℝ p.2 (expectVec X P Φ'') := by
    rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hP'' j) (hp2 j)
  linarith

/-- **Lemma 28** (`lemma:loosefin`, `main.tex:870–878`): On a closed finite domain `X`, if
`(Φ', Φ'')` is a proper loose constraint pair for `H`, then every maximal e-variable
`E ∈ maxEVars X H` belongs to `looseDualEClass Φ' Φ''`. -/
theorem lemma_loosefin {n m' m'' : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    [Finite X] {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ' : X → EuclideanSpace ℝ (Fin m')} {Φ'' : X → EuclideanSpace ℝ (Fin m'')}
    (hΦ : IsProperLooseConstraintPair X H Φ' Φ'')
    {E : X → ℝ} (hE : E ∈ maxEVars X H) :
    E ∈ looseDualEClass Φ' Φ'' := by
  classical
  cases nonempty_fintype X
  let d := Fintype.card X
  let e : X ≃ Fin d := Fintype.equivFin X
  obtain ⟨hHyp, _, _, _, hH_eq⟩ := isProperLooseConstraintPair_iff.mp hΦ
  rw [probPhi_eq_probSpace_of_finite hX Φ', probPhi_eq_probSpace_of_finite hX Φ'',
    inter_self] at hH_eq
  obtain ⟨κ, f, c_poly, hpoly⟩ := exists_polyhedron_of_isLooseConstraintPair hX e
    hΦ.isLooseConstraintPair
  have hfull := exists_fullSupport_of_isProperLooseConstraintPair hX hΦ
  obtain ⟨Phat, hPhatH, _, _, _⟩ :=
    exists_fullSupport_expect_eq_one_of_maximal hX e hHyp hpoly hfull hE
  obtain ⟨hE_mem, hE_max⟩ := isMaximalEVar_iff.mp (mem_maxEVars_iff.mp hE)
  obtain ⟨hE_nn, hE_le⟩ := (mem_eVars_iff_expectReal_le_one hX).mp hE_mem
  let Row := Fin d ⊕ Bool ⊕ (Fin m' × Bool) ⊕ Fin m''
  let A : Matrix Row (Fin d) ℝ := Matrix.of fun row r ↦
    match row with
    | Sum.inl i => if r = i then -1 else 0
    | Sum.inr (Sum.inl true) => 1
    | Sum.inr (Sum.inl false) => -1
    | Sum.inr (Sum.inr (Sum.inl (k, true))) => Φ' (e.symm r) k
    | Sum.inr (Sum.inr (Sum.inl (k, false))) => -(Φ' (e.symm r) k)
    | Sum.inr (Sum.inr (Sum.inr j)) => -(Φ'' (e.symm r) j)
  let b : Row → ℝ := fun row ↦
    match row with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl true) => 1
    | Sum.inr (Sum.inl false) => -1
    | Sum.inr (Sum.inr _) => 0
  let c : Fin d → ℝ := fun r ↦ E (e.symm r)
  have hne : ∃ w : Fin d → ℝ, A *ᵥ w ≤ b := by
    refine ⟨fun r ↦ probToSimplex e Phat r, ?_⟩
    have hPH := hH_eq ▸ hPhatH
    rcases hPH with ⟨hPX, hP', hP''⟩
    obtain ⟨hnn, hsum⟩ := mem_stdSimplexEuc_iff.mp
      (probToSimplex_mem_intrinsicInterior_iff e hPX).1
    rintro (i | b_fl | ⟨⟨k, b_fl⟩ | j⟩)
    · simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, neg_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      linarith [hnn i]
    · cases b_fl <;> (simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul,
        neg_mul, Finset.sum_neg_distrib]; linarith)
    · have hk : ∑ r : Fin d, Φ' (e.symm r) k * probToSimplex e Phat r = 0 := by
        have hv := congr_arg (· k) hP'
        rw [expectVec_eq_sum_probToSimplex e, euc_sum_apply] at hv
        simpa [PiLp.smul_apply, mul_comm] using hv
      cases b_fl <;> (simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul,
        Finset.sum_neg_distrib]; linarith)
    · have hj : 0 ≤ ∑ r : Fin d, Φ'' (e.symm r) j * probToSimplex e Phat r := by
        have hv := hP'' j
        rw [expectVec_eq_sum_probToSimplex e, euc_sum_apply] at hv
        simpa [PiLp.smul_apply, mul_comm] using hv
      simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul,
        Finset.sum_neg_distrib]
      linarith
  have hprimal : ∀ w : Fin d → ℝ, A *ᵥ w ≤ b → c ⬝ᵥ w ≤ 1 := by
    intro w hw
    have hw_nn : ∀ i : Fin d, 0 ≤ w i := fun i ↦ by
      have hi := hw (Sum.inl i)
      simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, neg_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi
      linarith
    have hw_le1 : ∑ r : Fin d, w r ≤ 1 := by
      have h := hw (Sum.inr (Sum.inl true))
      simpa [A, b, Matrix.mulVec, dotProduct] using h
    have hw_ge1 : 1 ≤ ∑ r : Fin d, w r := by
      have h := hw (Sum.inr (Sum.inl false))
      simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul, one_mul,
        Finset.sum_neg_distrib] at h
      linarith
    let v : Euc d := WithLp.toLp 2 w
    have hv_simp : v ∈ stdSimplexEuc d :=
      mem_stdSimplexEuc_iff.mpr ⟨hw_nn, le_antisymm hw_le1 hw_ge1⟩
    let P := simplexToProb e ⟨v, hv_simp⟩
    have hPH : P ∈ H := by
      rw [hH_eq]
      refine ⟨simplexToProb_mem_probSpace e ⟨v, hv_simp⟩, ?_, fun j ↦ ?_⟩
      · ext k
        rw [expectVec_eq_sum_probToSimplex e, probToSimplex_simplexToProb, euc_sum_apply]
        simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
        have h1 := hw (Sum.inr (Sum.inr (Sum.inl (k, true))))
        have h2 := hw (Sum.inr (Sum.inr (Sum.inl (k, false))))
        simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul,
          Finset.sum_neg_distrib] at h1 h2
        have hcomm : (∑ i : Fin d, v i * Φ' (e.symm i) k) =
            ∑ i : Fin d, Φ' (e.symm i) k * w i :=
          Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        linarith
      · rw [expectVec_eq_sum_probToSimplex e, probToSimplex_simplexToProb, euc_sum_apply]
        simp only [PiLp.smul_apply, smul_eq_mul]
        have hj := hw (Sum.inr (Sum.inr (Sum.inr j)))
        simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul,
          Finset.sum_neg_distrib] at hj
        have hcomm : (∑ i : Fin d, v i * Φ'' (e.symm i) j) =
            ∑ i : Fin d, Φ'' (e.symm i) j * w i :=
          Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        linarith
    have hexp := hE_le P hPH
    rw [expectReal_eq_sum_probToSimplex e, probToSimplex_simplexToProb] at hexp
    have hdot : c ⬝ᵥ w = ∑ i : Fin d, v i * E (e.symm i) :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    linarith
  obtain ⟨u, hu_nn, hAtu, hub⟩ := (Matrix.farkas_affine hne c 1).mp hprimal
  let lam1 : Euc m' := WithLp.toLp 2 fun k ↦
    u (Sum.inr (Sum.inr (Sum.inl (k, false)))) - u (Sum.inr (Sum.inr (Sum.inl (k, true))))
  let lam2 : Euc m'' := WithLp.toLp 2 fun j ↦ u (Sum.inr (Sum.inr (Sum.inr j)))
  have hub_eval : u (Sum.inr (Sum.inl true)) - u (Sum.inr (Sum.inl false)) ≤ 1 := by
    have hsum : u ⬝ᵥ b = u (Sum.inr (Sum.inl true)) - u (Sum.inr (Sum.inl false)) := by
      simp [dotProduct, Row, b, Fintype.sum_sum_type]
      ring
    linarith
  have hdom : ∀ x : X, E x ≤ looseDualEVar Φ' Φ'' (lam1, lam2) x := fun x ↦ by
    let r := e x
    have hxr : e.symm r = x := e.symm_apply_apply x
    have hr := congr_fun hAtu r
    simp only [c, hxr, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Row,
      Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_prod_type, A, Matrix.of_apply,
      ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hr
    rw [looseDualEVar_apply, PiLp.inner_apply, PiLp.inner_apply]
    simp only [lam1, lam2, RCLike.inner_apply, conj_trivial]
    have h1 : (∑ k : Fin m', Φ' x k *
        (u (Sum.inr (Sum.inr (Sum.inl (k, false)))) -
          u (Sum.inr (Sum.inr (Sum.inl (k, true)))))) =
        -(∑ k : Fin m', (Φ' x k * u (Sum.inr (Sum.inr (Sum.inl (k, true)))) +
          -(Φ' x k * u (Sum.inr (Sum.inr (Sum.inl (k, false))))))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 : (∑ j : Fin m'', Φ'' x j * u (Sum.inr (Sum.inr (Sum.inr j)))) =
        -(∑ j : Fin m'', -(Φ'' x j * u (Sum.inr (Sum.inr (Sum.inr j))))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hu_r : 0 ≤ u (Sum.inl r) := hu_nn (Sum.inl r)
    linarith
  have hlam_mem : (lam1, lam2) ∈ looseLambda Φ' Φ'' :=
    mem_looseLambda_iff.mpr ⟨fun j ↦ hu_nn _, fun x ↦ (hE_nn x).trans (hdom x)⟩
  let E' := looseDualEVar Φ' Φ'' (lam1, lam2)
  have hE'_class : E' ∈ looseDualEClass Φ' Φ'' :=
    mem_looseDualEClass_iff.mpr ⟨(lam1, lam2), hlam_mem, rfl⟩
  have hE'_eVar : E' ∈ eVars X H :=
    looseDualEClass_subset_eVars hX hΦ.isLooseConstraintPair hE'_class
  have hE_eq : E' = E := by
    by_contra hne_E
    exact hE_max ⟨E', hE'_eVar, lt_of_le_of_ne hdom (Ne.symm hne_E)⟩
  exact hE_eq ▸ hE'_class

end Papers.arxiv_2412_21125
