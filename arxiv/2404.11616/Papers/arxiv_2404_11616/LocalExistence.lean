module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdul Awal Hadi Ahmed, Bipan Hazarika, "On
   Abstract Nonlinear Integro-Dynamic Equations in Time Scale", arXiv:2404.11616 (v1),
   https://arxiv.org/abs/2404.11616. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11616.Defs

import PaperLib.Analysis.FixedPoint.Karakostas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local Existence and Uniqueness of Mild Solutions for `arXiv:2404.11616v1`

Formalizes Section 3 (`\label{thm-3.1}` and preceding lemma) of `arXiv:2404.11616v1`:

1. **`lemma_mild_iff_integral`** (`main.tex`, lines 323–332): equivalence between mild solutions of
   the nonlinear integro-dynamic IVP `(3.1)–(3.2)` and the linear mild solution equation with
   composite forcing.
2. **`thm_3_1_sharp`** and **`thm_3_1_sharp_of_isF0BoundedOn`** (`main.tex`, lines 354–454): local
   existence and uniqueness of mild solutions on `[s₀, S]_𝕋` via Krasnosel'skii's fixed-point
   theorem (with sharp ball radius `M (‖y₀‖ + M_F (S - s₀)) / (1 - γ)`) and Wong–Yeh–Hong
   time-scale Gronwall uniqueness.
3. **`thm_3_1_radius_counterexample`**: explicit counterexample showing that the literal ball
   radius `k = 2 M (‖y₀‖ + M_F)` from `main.tex:364` fails both cross-sum invariance and
   solution containment under `(H1)–(H4)` and `M_F < ∞`.

## Source correspondence

* `main.tex` (`Lemma` at line 323 and `\label{thm-3.1}` at lines
  354–454).
-/

public section

namespace Papers.arxiv_2404_11616

open Filter MeasureTheory Metric Set TauCeti.Semigroups TimeScale
open scoped Topology

/-! ### 1. Equivalence of Mild Solutions with the Integral Equation (`main.tex:323–332`) -/

/-- **Equivalence with the $\Delta$-integral equation** (`main.tex`, lines 323–332): `y` is a mild
solution of the nonlinear integro-dynamic IVP `(3.1)–(3.2)` on `[s₀, S]_𝕋` if and only if it is a
linear mild solution (`defn-2.4`) with forcing
`f(t) = F(t, y(t), ∫_{s₀}^t H(t, τ, y(τ)) Δτ)`. -/
theorem lemma_mild_iff_integral {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : TimeScaleSemigroup 𝕋 Y) (F : ℝ → Y → Y → Y) (H : ℝ → ℝ → Y → Y)
    {s₀ S : ℝ} (hne : (𝕋.Icc s₀ S).Nonempty) (y₀ : Y)
    (y : BoundedRdContinuous (𝕋.restrictIcc s₀ S hne) Y) :
    IsMildSolutionOnInterval T F H hne y₀ y ↔
      IsLinearMildSolutionOnInterval T
        (fun t ↦ F t ((𝕋.restrictIcc s₀ S hne).extendZero y t)
          (∫ τ in 𝕋.Ico s₀ t,
            H t τ ((𝕋.restrictIcc s₀ S hne).extendZero y τ) ∂𝕋.deltaMeasure))
        hne y₀ y := by
  rw [isMildSolutionOnInterval_iff, isLinearMildSolutionOnInterval_iff]

/-! ### 2. Semigroup Continuity and Nullity of Right-Dense Atoms -/

section SemigroupAndMeasure

/-- An exponentially stable `TimeScaleSemigroup` has strongly continuous orbits `s ↦ T s y` on
all of `𝕋 ∩ [0, ∞)` (both left and right). -/
theorem TimeScaleSemigroup.continuousOn_of_hasExpStability {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : TimeScaleSemigroup 𝕋 Y} {M α : ℝ}
    (hT : T.HasExpStability M α) (y : Y) :
    ContinuousOn (fun s ↦ T s y) ((𝕋 : Set ℝ) ∩ Set.Ici 0) := by
  have hT' := hasExpStability_iff.mp hT
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hT'.1
  intro h₀ hh₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have h0 := Metric.continuousWithinAt_iff.mp (T.continuousWithinAt_zero y) (ε / M)
    (div_pos hε hM)
  rw [T.map_zero_apply] at h0
  obtain ⟨δ, hδ, h0_bd⟩ := h0
  refine ⟨δ, hδ, fun h hh hdist ↦ ?_⟩
  rcases lt_trichotomy h h₀ with hlt | rfl | hgt
  · have hsub_mem : h₀ - h ∈ 𝕋 := (isSemigroupTimeScale_iff.mp T.isSemigroup) hh₀.1 hh.1 hlt
    have hsub_nn : 0 ≤ h₀ - h := sub_nonneg.mpr hlt.le
    have hadd_eq : h + (h₀ - h) = h₀ := add_sub_cancel h h₀
    have heq : T h₀ y - T h y = T h (T (h₀ - h) y - y) := by
      calc T h₀ y - T h y = T (h + (h₀ - h)) y - T h y := by rw [hadd_eq]
        _ = T h (T (h₀ - h) y) - T h y := by
            rw [T.map_add_apply hh.1 hh.2 hsub_mem hsub_nn (hadd_eq.symm ▸ hh₀.1)]
        _ = T h (T (h₀ - h) y - y) := (T h).map_sub _ _ |>.symm
    have hsub_dist : dist (h₀ - h) 0 < δ := by
      simpa [Real.dist_eq, abs_sub_comm] using hdist
    have hsmall : ‖T (h₀ - h) y - y‖ < ε / M := by
      simpa [dist_eq_norm] using h0_bd ⟨hsub_mem, hsub_nn⟩ hsub_dist
    have hnorm : ‖T h‖ ≤ M := T.norm_le_of_hasExpStability hT hh.1 hh.2
    rw [dist_comm, dist_eq_norm, heq]
    calc ‖T h (T (h₀ - h) y - y)‖ ≤ ‖T h‖ * ‖T (h₀ - h) y - y‖ := (T h).le_opNorm _
      _ ≤ M * ‖T (h₀ - h) y - y‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hsmall hM
      _ = ε := mul_div_cancel₀ ε hM.ne'
  · simpa using hε
  · have hsub_mem : h - h₀ ∈ 𝕋 := (isSemigroupTimeScale_iff.mp T.isSemigroup) hh.1 hh₀.1 hgt
    have hsub_nn : 0 ≤ h - h₀ := sub_nonneg.mpr hgt.le
    have hadd_eq : h₀ + (h - h₀) = h := add_sub_cancel h₀ h
    have heq : T h y - T h₀ y = T h₀ (T (h - h₀) y - y) := by
      calc T h y - T h₀ y = T (h₀ + (h - h₀)) y - T h₀ y := by rw [hadd_eq]
        _ = T h₀ (T (h - h₀) y) - T h₀ y := by
            rw [T.map_add_apply hh₀.1 hh₀.2 hsub_mem hsub_nn (hadd_eq.symm ▸ hh.1)]
        _ = T h₀ (T (h - h₀) y - y) := (T h₀).map_sub _ _ |>.symm
    have hsub_dist : dist (h - h₀) 0 < δ := by
      simpa [Real.dist_eq] using hdist
    have hsmall : ‖T (h - h₀) y - y‖ < ε / M := by
      simpa [dist_eq_norm] using h0_bd ⟨hsub_mem, hsub_nn⟩ hsub_dist
    have hnorm : ‖T h₀‖ ≤ M := T.norm_le_of_hasExpStability hT hh₀.1 hh₀.2
    rw [dist_eq_norm, heq]
    calc ‖T h₀ (T (h - h₀) y - y)‖ ≤ ‖T h₀‖ * ‖T (h - h₀) y - y‖ := (T h₀).le_opNorm _
      _ ≤ M * ‖T (h - h₀) y - y‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hsmall hM
      _ = ε := mul_div_cancel₀ ε hM.ne'

private lemma sub_mem_nonneg_of_le {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (T : TimeScaleSemigroup 𝕋 Y) {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋)
    (hba : b ≤ a) : a - b ∈ (𝕋 : Set ℝ) ∩ Set.Ici 0 := by
  refine ⟨?_, sub_nonneg.mpr hba⟩
  rcases eq_or_lt_of_le hba with rfl | hlt
  · simpa using T.zero_mem
  · exact (isSemigroupTimeScale_iff.mp T.isSemigroup) ha hb hlt

private lemma continuousOn_semigroup_orbit {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {T : TimeScaleSemigroup 𝕋 Y} {M α s₀ S : ℝ}
    (hT : T.HasExpStability M α) (hs₀ : s₀ ∈ 𝕋) (y₀ : Y) :
    ContinuousOn (fun s ↦ T (s - s₀) y₀) (𝕋.Icc s₀ S) := by
  refine (T.continuousOn_of_hasExpStability hT y₀).comp
    (continuous_id.sub continuous_const).continuousOn fun s hs ↦ ?_
  have hs' := mem_Icc.mp hs
  exact sub_mem_nonneg_of_le T hs'.2.2 hs₀ hs'.1

private lemma deltaMeasure_singleton_eq_zero_of_isRightDense {𝕋 : TimeScale} {t : ℝ}
    (ht : 𝕋.IsRightDense t) : 𝕋.deltaMeasure {t} = 0 := by
  rw [deltaMeasure_def, add_apply, Measure.restrict_apply (measurableSet_singleton t),
    Measure.sum_apply_of_countable]
  have hvol : volume ({t} ∩ (𝕋 : Set ℝ)) = 0 :=
    measure_mono_null Set.inter_subset_left Real.volume_singleton
  have hsum : (∑' u : 𝕋.rightScatteredSet,
      (ENNReal.ofReal (𝕋.mu u.1) • Measure.dirac u.1) {t}) = 0 := by
    rw [tsum_eq_zero_iff]
    intro u
    have hne : t ≠ u.1 := fun heq ↦ by
      have hlt := (isRightScattered_iff.mp u.2).2
      rw [← heq, ht.sigma_eq] at hlt; exact lt_irrefl t hlt
    simp [hne]
  rw [hvol, hsum, zero_add]

end SemigroupAndMeasure

/-! ### 3. Strong Measurability Helpers Without Separability -/

section MeasurabilityHelpers

private lemma stronglyMeasurable_indicator_countable {Y : Type*} [NormedAddCommGroup Y]
    {D : Set ℝ} (hD : D.Countable) (f : ℝ → Y) : StronglyMeasurable (Set.indicator D f) := by
  classical
  by_cases hne : D.Nonempty
  · obtain ⟨φ, hφ⟩ := hD.exists_surjective hne
    let gs : ℕ → SimpleFunc ℝ Y := Nat.rec (SimpleFunc.const ℝ 0) fun n prev ↦
      SimpleFunc.piecewise {(φ n : ℝ)} (measurableSet_singleton _)
        (SimpleFunc.const ℝ (f (φ n))) prev
    have hgs_succ : ∀ n : ℕ, gs (n + 1) = SimpleFunc.piecewise {(φ n : ℝ)}
        (measurableSet_singleton _) (SimpleFunc.const ℝ (f (φ n))) (gs n) := fun _ ↦ rfl
    have hgs_out : ∀ x ∉ D, ∀ n : ℕ, gs n x = 0 := fun x hx n ↦ by
      induction n with
      | zero => rfl
      | succ k ih =>
        rw [hgs_succ, SimpleFunc.piecewise_apply]
        simp [show x ≠ (φ k : ℝ) from fun h ↦ hx (h ▸ (φ k).2), ih]
    have hgs_in : ∀ x ∈ D, ∃ N : ℕ, ∀ n ≥ N, gs n x = f x := by
      intro x hx
      obtain ⟨N, hN⟩ := hφ ⟨x, hx⟩
      refine ⟨N + 1, fun n hn ↦ Nat.le_induction ?_ (fun m _ ih ↦ ?_) n hn⟩
      · rw [hgs_succ, SimpleFunc.piecewise_apply]; simp [congrArg Subtype.val hN]
      · rw [hgs_succ, SimpleFunc.piecewise_apply]
        split_ifs with heq
        · exact congrArg f (Eq.symm heq)
        · exact ih
    refine ⟨gs, fun x ↦ ?_⟩
    by_cases hx : x ∈ D
    · obtain ⟨N, hN⟩ := hgs_in x hx
      rw [Set.indicator_of_mem hx]
      exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ (hN n hn).symm⟩)
    · rw [Set.indicator_of_notMem hx]
      exact tendsto_const_nhds.congr fun n ↦ (hgs_out x hx n).symm
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.indicator_empty]; exact stronglyMeasurable_const

private lemma stronglyMeasurable_indicator_comp_simple {V Y : Type*} [TopologicalSpace V]
    [NormedAddCommGroup Y] {A : Set ℝ} {φ : ℝ → V → Y} {u : ℝ → V}
    (hφ_cont : ∀ t ∈ A, Continuous (φ t))
    (hφ_sm : ∀ v : V, StronglyMeasurable (A.indicator (fun t ↦ φ t v)))
    (hu_sm : StronglyMeasurable u) : StronglyMeasurable (A.indicator (fun t ↦ φ t (u t))) := by
  classical
  let gs : ℕ → SimpleFunc ℝ V := hu_sm.approx
  have hF_sm : ∀ n : ℕ, StronglyMeasurable (A.indicator (fun t ↦ φ t (gs n t))) := by
    intro n
    have heq : A.indicator (fun t ↦ φ t (gs n t)) =
        ∑ v ∈ (gs n).range, ((gs n) ⁻¹' {v}).indicator (A.indicator (fun t ↦ φ t v)) := by
      ext t; rw [Finset.sum_apply]
      have hsingle :
          (∑ v ∈ (gs n).range, ((gs n) ⁻¹' {v}).indicator (A.indicator (fun t ↦ φ t v)) t) =
            ((gs n) ⁻¹' {gs n t}).indicator (A.indicator (fun u ↦ φ u (gs n t))) t := by
        refine Finset.sum_eq_single (gs n t) (fun v _ hv ↦ ?_) (fun hnot ↦ ?_)
        · simp [Set.mem_preimage, Set.mem_singleton_iff, hv.symm]
        · exact absurd (SimpleFunc.mem_range.mpr ⟨t, rfl⟩) hnot
      rw [hsingle]; symm; exact Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton _)) _
    rw [heq]
    exact Finset.stronglyMeasurable_sum _ fun v _ ↦
      (hφ_sm v).indicator ((gs n).measurableSet_fiber v)
  refine stronglyMeasurable_of_tendsto atTop hF_sm (tendsto_pi_nhds.mpr fun t ↦ ?_)
  by_cases ht : t ∈ A
  · simp only [Set.indicator_of_mem ht]
    exact ((hφ_cont t ht).continuousAt.tendsto).comp (hu_sm.tendsto_approx t)
  · simp only [Set.indicator_of_notMem ht]; exact tendsto_const_nhds

private lemma restrictIcc_Icc_eq {𝕋 : TimeScale} {s₀ S : ℝ} (hne : (𝕋.Icc s₀ S).Nonempty) :
    (𝕋.restrictIcc s₀ S hne).Icc s₀ S = 𝕋.Icc s₀ S := by
  ext t; simp only [mem_Icc, mem_restrictIcc]; tauto

private lemma stronglyMeasurable_extendZero {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    {s₀ S : ℝ} (hs₀ : s₀ ∈ 𝕋) (hS : S ∈ 𝕋) (hs₀S : s₀ ≤ S)
    (y : BoundedRdContinuous (𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)) Y) :
    StronglyMeasurable ((𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)).extendZero y) := by
  let 𝕊 := 𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)
  have heq : 𝕊.extendZero y = Set.indicator (𝕊.Icc s₀ S) (𝕊.extendZero y) := by
    ext t; by_cases ht : t ∈ 𝕊.Icc s₀ S
    · rw [Set.indicator_of_mem ht]
    · have hnot : t ∉ 𝕊 := fun h ↦ ht (mem_Icc.mpr ⟨((mem_restrictIcc).mp h).1,
        ((mem_restrictIcc).mp h).2.1, h⟩)
      rw [Set.indicator_of_notMem ht, extendZero_of_notMem _ _ hnot]
  rw [heq]
  exact y.isRdContinuous.stronglyMeasurable_indicator_Icc
    ((mem_restrictIcc).mpr ⟨le_rfl, hs₀S, hs₀⟩) ((mem_restrictIcc).mpr ⟨hs₀S, le_rfl, hS⟩)

end MeasurabilityHelpers

/-! ### 4. Integrability, Bounds, and `rd`-Continuity of Inner and Outer Terms -/

section InnerAndOuter

private noncomputable def innerKernel (𝕋 : TimeScale) {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (H : ℝ → ℝ → Y → Y) (s₀ : ℝ) (y_ext : ℝ → Y) (t : ℝ) : Y :=
  ∫ τ in 𝕋.Ico s₀ t, H t τ (y_ext τ) ∂𝕋.deltaMeasure

private lemma stronglyMeasurable_indicator_H_comp {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] {H : ℝ → ℝ → Y → Y} {L_H : ℝ → ℝ} (hH : HasH2 𝕋 H L_H) {s₀ S t : ℝ}
    (hs₀ : s₀ ∈ 𝕋) (hS : S ∈ 𝕋) (hs₀S : s₀ ≤ S) (ht : t ∈ 𝕋.Icc s₀ S)
    (y : BoundedRdContinuous (𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)) Y) :
    StronglyMeasurable (Set.indicator (𝕋.Icc s₀ S) (fun τ ↦
      H t τ ((𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)).extendZero y τ))) := by
  have htT : t ∈ 𝕋 := (mem_Icc.mp ht).2.2
  have hH_rd := isRdContinuous2_3_iff.mp (hasH2_iff.mp hH).1
  refine stronglyMeasurable_indicator_comp_simple (fun τ hτ ↦ hH_rd.1 t htT τ (mem_Icc.mp hτ).2.2)
    (fun v ↦ ((isRdContinuous2_iff.mp (hH_rd.2 v)).1 t htT).stronglyMeasurable_indicator_Icc
      hs₀ hS)
    (stronglyMeasurable_extendZero hs₀ hS hs₀S y)

private lemma exists_bound_H_comp {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    {H : ℝ → ℝ → Y → Y} {L_H : ℝ → ℝ} (hH : HasH2 𝕋 H L_H) {s₀ S : ℝ} (hs₀ : s₀ ∈ 𝕋)
    (hS : S ∈ 𝕋) (hs₀S : s₀ ≤ S) :
    ∃ CH : ℝ, 0 ≤ CH ∧ ∀ (y : BoundedRdContinuous
        (𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)) Y),
      ∀ t ∈ 𝕋.Icc s₀ S, ∀ τ ∈ 𝕋.Icc s₀ S,
        ‖H t τ ((𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)).extendZero y τ)‖ ≤
          CH + supOnIcc 𝕋 L_H s₀ S * ‖y‖ := by
  have hH' := hasH2_iff.mp hH
  obtain ⟨C₀, hC₀⟩ := (isRdContinuous2_iff.mp ((isRdContinuous2_3_iff.mp hH'.1).2 0)).2.2 hs₀ hS
  refine ⟨max C₀ 0, le_max_right _ _, fun y t ht τ hτ ↦ ?_⟩
  let 𝕊 := 𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)
  have hτS : τ ∈ 𝕊 := (mem_restrictIcc).mpr (mem_Icc.mp hτ)
  have h1 : ‖H t τ (𝕊.extendZero y τ) - H t τ 0‖ ≤
      L_H τ * ‖𝕊.extendZero y τ - 0‖ := hH'.2.2.2 t (mem_Icc.mp ht).2.2 τ (mem_Icc.mp hτ).2.2 _ 0
  have hy_norm : ‖𝕊.extendZero y τ‖ ≤ ‖y‖ := by
    rw [extendZero_of_mem _ _ hτS]; exact y.norm_apply_le_norm ⟨τ, hτS⟩
  have hLH_le : L_H τ ≤ supOnIcc 𝕋 L_H s₀ S :=
    le_supOnIcc hH'.2.1.isRdContinuous hs₀ hS hτ
  calc ‖H t τ (𝕊.extendZero y τ)‖
      = ‖(H t τ (𝕊.extendZero y τ) - H t τ 0) + H t τ 0‖ := by simp
    _ ≤ ‖H t τ (𝕊.extendZero y τ) - H t τ 0‖ + ‖H t τ 0‖ := norm_add_le _ _
    _ ≤ L_H τ * ‖𝕊.extendZero y τ‖ + C₀ := by simpa using add_le_add h1 (hC₀ t ht τ hτ)
    _ ≤ supOnIcc 𝕋 L_H s₀ S * ‖y‖ + max C₀ 0 := add_le_add
        (mul_le_mul hLH_le hy_norm (norm_nonneg _)
          ((hH'.2.2.1 τ (mem_Icc.mp hτ).2.2).trans hLH_le)) (le_max_left _ _)
    _ = max C₀ 0 + supOnIcc 𝕋 L_H s₀ S * ‖y‖ := add_comm _ _

private lemma integrableOn_H_comp {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    {H : ℝ → ℝ → Y → Y} {L_H : ℝ → ℝ} (hH : HasH2 𝕋 H L_H) {s₀ S t : ℝ} (hs₀ : s₀ ∈ 𝕋)
    (hS : S ∈ 𝕋) (hs₀S : s₀ ≤ S) (ht : t ∈ 𝕋.Icc s₀ S)
    (y : BoundedRdContinuous (𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)) Y) :
    IntegrableOn
      (fun τ ↦ H t τ ((𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)).extendZero y τ))
      (𝕋.Ico s₀ t) 𝕋.deltaMeasure := by
  have htT : t ∈ 𝕋 := (mem_Icc.mp ht).2.2
  have htS : t ≤ S := (mem_Icc.mp ht).2.1
  have hfin : IsFiniteMeasure (𝕋.deltaMeasure.restrict (𝕋.Ico s₀ t)) :=
    isFiniteMeasure_deltaMeasure_restrict_Ico hs₀ htT
  have hae : AEStronglyMeasurable
      (fun τ ↦ H t τ ((𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)).extendZero y τ))
      (𝕋.deltaMeasure.restrict (𝕋.Ico s₀ t)) := by
    refine (stronglyMeasurable_indicator_H_comp hH hs₀ hS hs₀S ht y).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem (𝕋.measurableSet_Ico s₀ t)] with τ hτ
    have hτ' := mem_Ico.mp hτ
    exact Set.indicator_of_mem (mem_Icc.mpr ⟨hτ'.1, hτ'.2.1.le.trans htS, hτ'.2.2⟩) _
  obtain ⟨CH, -, hCH⟩ := exists_bound_H_comp hH hs₀ hS hs₀S
  refine Integrable.of_bound hae (CH + supOnIcc 𝕋 L_H s₀ S * ‖y‖) ?_
  filter_upwards [ae_restrict_mem (𝕋.measurableSet_Ico s₀ t)] with τ hτ
  have hτ' := mem_Ico.mp hτ
  exact hCH y t ht τ (mem_Icc.mpr ⟨hτ'.1, hτ'.2.1.le.trans htS, hτ'.2.2⟩)

private lemma isRdContinuous_innerKernel {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {H : ℝ → ℝ → Y → Y} {L_H : ℝ → ℝ} (hH : HasH2 𝕋 H L_H) {s₀ S : ℝ}
    (hs₀ : s₀ ∈ 𝕋) (hS : S ∈ 𝕋) (hs₀S : s₀ ≤ S)
    (y : BoundedRdContinuous (𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)) Y) :
    (𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)).IsRdContinuous
      (innerKernel 𝕋 H s₀
        ((𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)).extendZero y)) := by
  classical
  let 𝕊 := 𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)
  let y_ext := 𝕊.extendZero y
  let μ : Measure ℝ := 𝕋.deltaMeasure.restrict (𝕋.Ico s₀ S)
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_deltaMeasure_restrict_Ico hs₀ hS
  obtain ⟨CH, -, hCH⟩ := exists_bound_H_comp hH hs₀ hS hs₀S
  let B : ℝ := CH + supOnIcc 𝕋 L_H s₀ S * ‖y‖
  have hB_int : Integrable (fun _ : ℝ ↦ B) μ := integrable_const B
  have hrewrite : ∀ t ∈ 𝕋.Icc s₀ S, innerKernel 𝕋 H s₀ y_ext t =
      ∫ τ, Set.indicator (𝕋.Ico s₀ t) (fun τ ↦ H t τ (y_ext τ)) τ ∂μ := by
    intro t ht
    have hinter : 𝕋.Ico s₀ S ∩ 𝕋.Ico s₀ t = 𝕋.Ico s₀ t := Set.inter_eq_right.mpr fun _ h ↦
      let h' := mem_Ico.mp h; mem_Ico.mpr ⟨h'.1, h'.2.1.trans_le (mem_Icc.mp ht).2.1, h'.2.2⟩
    rw [innerKernel]; symm; dsimp only [μ]
    rw [setIntegral_indicator (𝕋.measurableSet_Ico s₀ t), hinter]
  have hF_meas : ∀ t ∈ 𝕋.Icc s₀ S,
      AEStronglyMeasurable (Set.indicator (𝕋.Ico s₀ t) (fun τ ↦ H t τ (y_ext τ))) μ := by
    intro t ht
    have heq : Set.indicator (𝕋.Ico s₀ t) (fun τ ↦ H t τ (y_ext τ)) = Set.indicator (𝕋.Ico s₀ t)
        (Set.indicator (𝕋.Icc s₀ S) (fun τ ↦ H t τ (y_ext τ))) := by
      ext τ; by_cases hτ : τ ∈ 𝕋.Ico s₀ t
      · have hτ' := mem_Ico.mp hτ
        simp [hτ, mem_Icc.mpr ⟨hτ'.1, hτ'.2.1.le.trans (mem_Icc.mp ht).2.1, hτ'.2.2⟩]
      · simp [hτ]
    rw [heq]
    exact ((stronglyMeasurable_indicator_H_comp hH hs₀ hS hs₀S ht y).indicator
      (𝕋.measurableSet_Ico s₀ t)).aestronglyMeasurable
  have hF_bd : ∀ t ∈ 𝕋.Icc s₀ S, ∀ᵐ τ ∂μ,
      ‖Set.indicator (𝕋.Ico s₀ t) (fun τ ↦ H t τ (y_ext τ)) τ‖ ≤ B := by
    intro t ht
    filter_upwards [ae_restrict_mem (𝕋.measurableSet_Ico s₀ S)] with τ hτ
    by_cases hτt : τ ∈ 𝕋.Ico s₀ t
    · rw [Set.indicator_of_mem hτt]
      have hτ' := mem_Ico.mp hτ
      exact hCH y t ht τ (mem_Icc.mpr ⟨hτ'.1, hτ'.2.1.le, hτ'.2.2⟩)
    · rw [Set.indicator_of_notMem hτt, norm_zero]
      have hs₀_Icc : s₀ ∈ 𝕋.Icc s₀ S := mem_Icc.mpr ⟨le_rfl, hs₀S, hs₀⟩
      exact (norm_nonneg _).trans (hCH y s₀ hs₀_Icc s₀ hs₀_Icc)
  have hH_rd := isRdContinuous2_3_iff.mp (hasH2_iff.mp hH).1
  refine ⟨fun t₀ ht₀ ↦ ?_, fun t₀ ht₀ ↦ ?_⟩
  · obtain ⟨ht₀_rd, ht₀_lo, ht₀_hi⟩ := isRightDense_of_restrictIcc ht₀
    have ht₀_Icc : t₀ ∈ 𝕋.Icc s₀ S :=
      TimeScale.mem_Icc.mpr ⟨ht₀_lo, ht₀_hi.le, (isRightDense_iff.mp ht₀_rd).1⟩
    rw [ContinuousWithinAt]
    have hcongr : Tendsto (fun t ↦ ∫ τ, Set.indicator (𝕋.Ico s₀ t) (fun τ ↦ H t τ (y_ext τ)) τ ∂μ)
        (nhdsWithin t₀ (𝕊 : Set ℝ)) (𝓝 (innerKernel 𝕋 H s₀ y_ext t₀)) := by
      rw [hrewrite t₀ ht₀_Icc]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
        (eventually_nhdsWithin_of_forall fun t ht ↦
          hF_meas t (TimeScale.mem_Icc.mpr (mem_restrictIcc.mp ht)))
        (eventually_nhdsWithin_of_forall fun t ht ↦
          hF_bd t (TimeScale.mem_Icc.mpr (mem_restrictIcc.mp ht))) hB_int ?_
      have hne_t₀ : ∀ᵐ τ ∂μ, τ ≠ t₀ := by
        rw [ae_iff, show {τ : ℝ | ¬ τ ≠ t₀} = {t₀} by ext; simp]
        exact le_zero_iff.mp ((Measure.restrict_apply_le _ _).trans_eq
          (deltaMeasure_singleton_eq_zero_of_isRightDense ht₀_rd))
      filter_upwards [ae_restrict_mem (𝕋.measurableSet_Ico s₀ S), hne_t₀] with τ hτ hτ_ne
      have hτ' := mem_Ico.mp hτ
      rcases lt_or_gt_of_ne hτ_ne with hlt | hgt
      · have hev : ∀ᶠ t in nhdsWithin t₀ (𝕊 : Set ℝ), τ ∈ 𝕋.Ico s₀ t := by
          refine Filter.mem_of_superset (Filter.inter_mem
            (nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ (sub_pos.mpr hlt)))
            self_mem_nhdsWithin) fun t ⟨ht_ball, _⟩ ↦ ?_
          rw [Metric.mem_ball, Real.dist_eq] at ht_ball
          exact mem_Ico.mpr ⟨hτ'.1, by linarith [(abs_lt.mp ht_ball).1], hτ'.2.2⟩
        have hlimH : Tendsto (fun t ↦ H t τ (y_ext τ)) (nhdsWithin t₀ (𝕊 : Set ℝ))
            (𝓝 (H t₀ τ (y_ext τ))) :=
          (((isRdContinuous2_iff.mp (hH_rd.2 (y_ext τ))).2.1 τ hτ'.2.2).1 t₀ ht₀_rd).mono
            fun _ ht ↦ (mem_restrictIcc.mp ht).2.2
        rw [Set.indicator_of_mem (mem_Ico.mpr ⟨hτ'.1, hlt, hτ'.2.2⟩)]
        exact hlimH.congr' (hev.mono fun t ht ↦ (Set.indicator_of_mem ht _).symm)
      · have hev : ∀ᶠ t in nhdsWithin t₀ (𝕊 : Set ℝ), τ ∉ 𝕋.Ico s₀ t := by
          refine Filter.mem_of_superset
            (nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ (sub_pos.mpr hgt))) fun t ht_ball hmem ↦ ?_
          rw [Metric.mem_ball, Real.dist_eq] at ht_ball
          linarith [(abs_lt.mp ht_ball).2, (mem_Ico.mp hmem).2.1]
        rw [Set.indicator_of_notMem (fun hmem ↦ not_lt_of_ge hgt.le (mem_Ico.mp hmem).2.1)]
        exact tendsto_const_nhds.congr' (hev.mono fun t ht ↦ (Set.indicator_of_notMem ht _).symm)
    exact hcongr.congr' (eventually_nhdsWithin_of_forall fun t ht ↦
      (hrewrite t (TimeScale.mem_Icc.mpr (mem_restrictIcc.mp ht))).symm)
  · obtain ⟨ht₀_ld, ht₀_lo, ht₀_hi⟩ := isLeftDense_of_restrictIcc ht₀
    have hleft_ex : ∀ τ ∈ 𝕋.Ico s₀ t₀, ∃ l : Y, Tendsto (fun t ↦ H t τ (y_ext τ))
        (nhdsWithin t₀ ((𝕋 : Set ℝ) ∩ Set.Iio t₀)) (𝓝 l) := fun τ hτ ↦
      ((isRdContinuous2_iff.mp (hH_rd.2 (y_ext τ))).2.1 τ (mem_Ico.mp hτ).2.2).2 t₀ ht₀_ld
    let Hleft : ℝ → Y := fun τ ↦
      if h : τ ∈ 𝕋.Ico s₀ t₀ then Classical.choose (hleft_ex τ h) else 0
    refine ⟨∫ τ, Hleft τ ∂μ, ?_⟩
    have hcongr : Tendsto
        (fun t ↦ ∫ τ, Set.indicator (𝕋.Ico s₀ t) (fun τ ↦ H t τ (y_ext τ)) τ ∂μ)
        (nhdsWithin t₀ ((𝕊 : Set ℝ) ∩ Set.Iio t₀)) (𝓝 (∫ τ, Hleft τ ∂μ)) := by
      have hsub_fil : nhdsWithin t₀ ((𝕊 : Set ℝ) ∩ Set.Iio t₀) ≤ nhdsWithin t₀ (𝕊 : Set ℝ) :=
        nhdsWithin_mono t₀ Set.inter_subset_left
      have hsub_T : nhdsWithin t₀ ((𝕊 : Set ℝ) ∩ Set.Iio t₀) ≤
          nhdsWithin t₀ ((𝕋 : Set ℝ) ∩ Set.Iio t₀) :=
        nhdsWithin_mono t₀ fun _ hx ↦ ⟨(mem_restrictIcc.mp hx.1).2.2, hx.2⟩
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
        (hsub_fil (eventually_nhdsWithin_of_forall fun t ht ↦
          hF_meas t (TimeScale.mem_Icc.mpr (mem_restrictIcc.mp ht))))
        (hsub_fil (eventually_nhdsWithin_of_forall fun t ht ↦
          hF_bd t (TimeScale.mem_Icc.mpr (mem_restrictIcc.mp ht)))) hB_int ?_
      filter_upwards [ae_restrict_mem (𝕋.measurableSet_Ico s₀ S)] with τ hτ
      have hτ' := mem_Ico.mp hτ
      by_cases hlt : τ < t₀
      · have hτ0 : τ ∈ 𝕋.Ico s₀ t₀ := mem_Ico.mpr ⟨hτ'.1, hlt, hτ'.2.2⟩
        have hev : ∀ᶠ t in nhdsWithin t₀ ((𝕊 : Set ℝ) ∩ Set.Iio t₀), τ ∈ 𝕋.Ico s₀ t := by
          refine Filter.mem_of_superset (Filter.inter_mem
            (nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ (sub_pos.mpr hlt)))
            self_mem_nhdsWithin) fun t ⟨ht_ball, _⟩ ↦ ?_
          rw [Metric.mem_ball, Real.dist_eq] at ht_ball
          exact mem_Ico.mpr ⟨hτ'.1, by linarith [(abs_lt.mp ht_ball).1], hτ'.2.2⟩
        have hlimH : Tendsto (fun t ↦ H t τ (y_ext τ))
            (nhdsWithin t₀ ((𝕊 : Set ℝ) ∩ Set.Iio t₀)) (𝓝 (Hleft τ)) := by
          simp only [Hleft, hτ0, ↓reduceDIte]
          exact (Classical.choose_spec (hleft_ex τ hτ0)).mono_left hsub_T
        exact hlimH.congr' (hev.mono fun t ht ↦ (Set.indicator_of_mem ht _).symm)
      · have hnot0 : τ ∉ 𝕋.Ico s₀ t₀ := fun hmem ↦ hlt (mem_Ico.mp hmem).2.1
        simp only [Hleft, hnot0, ↓reduceDIte]
        have hev : ∀ᶠ t in nhdsWithin t₀ ((𝕊 : Set ℝ) ∩ Set.Iio t₀), τ ∉ 𝕋.Ico s₀ t :=
          Filter.mem_of_superset self_mem_nhdsWithin fun _ ht hmem ↦
            hlt ((mem_Ico.mp hmem).2.1.trans ht.2)
        exact tendsto_const_nhds.congr' (hev.mono fun t ht ↦ (Set.indicator_of_notMem ht _).symm)
    exact hcongr.congr' (nhdsWithin_mono t₀ Set.inter_subset_left
      (eventually_nhdsWithin_of_forall fun t ht ↦
        (hrewrite t (TimeScale.mem_Icc.mpr (mem_restrictIcc.mp ht))).symm))

private lemma isRdContinuous_outerF {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {F : ℝ → Y → Y → Y} {H : ℝ → ℝ → Y → Y} {L_F L_H : ℝ → ℝ}
    (hH1 : HasH1 𝕋 F L_F) (hH2 : HasH2 𝕋 H L_H) {s₀ S : ℝ} (hs₀ : s₀ ∈ 𝕋) (hS : S ∈ 𝕋)
    (hs₀S : s₀ ≤ S)
    (y : BoundedRdContinuous (𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)) Y) :
    (𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)).IsRdContinuous
      (fun t ↦ F t ((𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)).extendZero y t)
        (innerKernel 𝕋 H s₀
          ((𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)).extendZero y) t)) := by
  let hne := nonempty_Icc_of_le hs₀ hs₀S
  let 𝕊 := 𝕋.restrictIcc s₀ S hne
  have hH1' := hasH1_iff.mp hH1
  have hF_rd := isRdContinuous3_iff.mp hH1'.1
  have hz_rd := isRdContinuous_innerKernel hH2 hs₀ hS hs₀S y
  have hy_rd := y.isRdContinuous
  have hpair_rd :
      𝕊.IsRdContinuous (fun t ↦ (𝕊.extendZero y t, innerKernel 𝕋 H s₀ (𝕊.extendZero y) t)) :=
    ⟨fun t ht ↦ (hy_rd.1 t ht).prodMk (hz_rd.1 t ht), fun t ht ↦ by
      obtain ⟨ly, hly⟩ := hy_rd.2 t ht
      obtain ⟨lz, hlz⟩ := hz_rd.2 t ht
      exact ⟨(ly, lz), hly.prodMk_nhds hlz⟩⟩
  let C : ℝ := max (2 * supOnIcc 𝕋 L_F s₀ S) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine IsRdContinuous.comp_lipschitz (F := fun t (p : Y × Y) ↦ F t p.1 p.2)
    (L := fun t ↦ 2 * L_F t) (fun p ↦ (hF_rd.2 p.1 p.2).restrictIcc hne)
    (fun s hs p q ↦ ?_) (fun t ht ↦ ⟨C, hC_pos, 1, zero_lt_one, fun s hs _ ↦ ?_⟩) hpair_rd
  · have hsT : s ∈ 𝕋 := ((mem_restrictIcc).mp hs).2.2
    have h1 : ‖p.1 - q.1‖ ≤ dist p q := by
      rw [Prod.dist_eq, ← dist_eq_norm]; exact le_max_left _ _
    have h2 : ‖p.2 - q.2‖ ≤ dist p q := by
      rw [Prod.dist_eq, ← dist_eq_norm]; exact le_max_right _ _
    rw [dist_eq_norm]
    calc ‖F s p.1 p.2 - F s q.1 q.2‖
        ≤ L_F s * (‖p.1 - q.1‖ + ‖p.2 - q.2‖) := hH1'.2.2.2 s hsT p.1 q.1 p.2 q.2
      _ ≤ L_F s * (dist p q + dist p q) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (hH1'.2.2.1 s hsT)
      _ = (2 * L_F s) * dist p q := by ring
  · have hle : L_F s ≤ supOnIcc 𝕋 L_F s₀ S :=
      le_supOnIcc hH1'.2.1.isRdContinuous hs₀ hS (TimeScale.mem_Icc.mpr (mem_restrictIcc.mp hs))
    exact (mul_le_mul_of_nonneg_left hle (by norm_num)).trans (le_max_left _ _)

end InnerAndOuter

/-! ### 5. Semigroup Convolution Measurability, Integrability, and Continuity -/

section SemigroupConvolution

private lemma stronglyMeasurable_indicator_semigroup_comp {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : TimeScaleSemigroup 𝕋 Y} {M α : ℝ}
    (hT : T.HasExpStability M α) {s₀ S s : ℝ} (hs₀ : s₀ ∈ 𝕋) (hs : s ∈ 𝕋.Icc s₀ S) {g : ℝ → Y}
    (hg_sm : StronglyMeasurable (Set.indicator (𝕋.Icc s₀ S) g)) :
    StronglyMeasurable (Set.indicator (𝕋.Ico s₀ s) (fun t ↦ T (s - 𝕋.sigma t) (g t))) := by
  have hs' := mem_Icc.mp hs
  let 𝕊s := 𝕋.restrictIcc s₀ s (nonempty_Icc_of_le hs₀ hs'.1)
  have hg_sm_s : StronglyMeasurable (Set.indicator (𝕋.Icc s₀ s) g) := by
    have heq : Set.indicator (𝕋.Icc s₀ s) g =
        Set.indicator (𝕋.Icc s₀ s) (Set.indicator (𝕋.Icc s₀ S) g) := by
      ext t; by_cases ht : t ∈ 𝕋.Icc s₀ s
      · have ht' := mem_Icc.mp ht
        simp [ht, mem_Icc.mpr ⟨ht'.1, ht'.2.1.trans hs'.2.1, ht'.2.2⟩]
      · simp [ht]
    rw [heq]; exact hg_sm.indicator (𝕋.measurableSet_Icc s₀ s)
  have hdense_sm : StronglyMeasurable
      (Set.indicator (𝕋.Icc s₀ s) (fun t ↦ T (s - t) (g t))) := by
    have heq : Set.indicator (𝕋.Icc s₀ s) (fun t ↦ T (s - t) (g t)) =
        Set.indicator (𝕋.Icc s₀ s) (fun t ↦ T (s - t) (Set.indicator (𝕋.Icc s₀ s) g t)) := by
      ext t; by_cases ht : t ∈ 𝕋.Icc s₀ s <;> simp [ht]
    rw [heq]
    refine stronglyMeasurable_indicator_comp_simple (fun t _ ↦ (T (s - t)).continuous)
      (fun v ↦ ?_) hg_sm_s
    have hcont : ContinuousOn (fun t ↦ T (s - t) v) (𝕋.Icc s₀ s) := by
      refine (T.continuousOn_of_hasExpStability hT v).comp
        (continuous_const.sub continuous_id).continuousOn fun t ht ↦ ?_
      have ht' := mem_Icc.mp ht
      exact sub_mem_nonneg_of_le T hs'.2.2 ht'.2.2 ht'.2.1
    have hrd : 𝕊s.IsRdContinuous (fun t ↦ T (s - t) v) :=
      continuousOn_isRdContinuous (by simpa only [𝕊s, restrictIcc_def] using hcont)
    simpa only [𝕊s, restrictIcc_Icc_eq] using hrd.stronglyMeasurable_indicator_Icc
      ((mem_restrictIcc).mpr ⟨le_rfl, hs'.1, hs₀⟩) ((mem_restrictIcc).mpr ⟨hs'.1, le_rfl, hs'.2.2⟩)
  let D : Set ℝ := 𝕋.Ico s₀ s ∩ 𝕋.rightScatteredSet
  have hD_cnt : D.Countable := 𝕋.countable_rightScatteredSet.mono Set.inter_subset_right
  have hD_sm : StronglyMeasurable (Set.indicator D (fun t ↦ T (s - 𝕋.sigma t) (g t))) :=
    stronglyMeasurable_indicator_countable hD_cnt _
  have hdiff_sm : StronglyMeasurable
      (Set.indicator (𝕋.Ico s₀ s \ D)
        (Set.indicator (𝕋.Icc s₀ s) (fun t ↦ T (s - t) (g t)))) :=
    hdense_sm.indicator ((𝕋.measurableSet_Ico s₀ s).diff hD_cnt.measurableSet)
  have hsum_eq : Set.indicator (𝕋.Ico s₀ s) (fun t ↦ T (s - 𝕋.sigma t) (g t)) =
      Set.indicator (𝕋.Ico s₀ s \ D) (Set.indicator (𝕋.Icc s₀ s) (fun t ↦ T (s - t) (g t))) +
      Set.indicator D (fun t ↦ T (s - 𝕋.sigma t) (g t)) := by
    ext t; simp only [Pi.add_apply]
    by_cases ht_Ico : t ∈ 𝕋.Ico s₀ s
    · by_cases htD : t ∈ D
      · simp [ht_Ico, htD]
      · have ht' := mem_Ico.mp ht_Ico
        have hsig : 𝕋.sigma t = t := le_antisymm (not_lt.mp fun hlt ↦
          htD ⟨ht_Ico, isRightScattered_iff.mpr ⟨ht'.2.2, hlt⟩⟩) (𝕋.le_sigma t)
        simp [ht_Ico, htD, mem_Icc.mpr ⟨ht'.1, ht'.2.1.le, ht'.2.2⟩, hsig]
    · simp [ht_Ico, show t ∉ D from fun h ↦ ht_Ico h.1]
  rw [hsum_eq]; exact hdiff_sm.add hD_sm

private lemma integrableOn_semigroup_comp {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {T : TimeScaleSemigroup 𝕋 Y} {M α : ℝ} (hT : T.HasExpStability M α)
    {s₀ S s : ℝ} (hs₀ : s₀ ∈ 𝕋) (hs : s ∈ 𝕋.Icc s₀ S) {g : ℝ → Y}
    (hg_sm : StronglyMeasurable (Set.indicator (𝕋.Icc s₀ S) g))
    {Cg : ℝ} (hg_bdd : ∀ t ∈ 𝕋.Icc s₀ S, ‖g t‖ ≤ Cg) :
    IntegrableOn (fun t ↦ T (s - 𝕋.sigma t) (g t)) (𝕋.Ico s₀ s) 𝕋.deltaMeasure := by
  have hT' := TimeScaleSemigroup.hasExpStability_iff.mp hT
  have hs' := mem_Icc.mp hs
  have hfin : IsFiniteMeasure (𝕋.deltaMeasure.restrict (𝕋.Ico s₀ s)) :=
    isFiniteMeasure_deltaMeasure_restrict_Ico hs₀ hs'.2.2
  have hae : AEStronglyMeasurable (fun t ↦ T (s - 𝕋.sigma t) (g t))
      (𝕋.deltaMeasure.restrict (𝕋.Ico s₀ s)) := by
    refine (stronglyMeasurable_indicator_semigroup_comp hT hs₀ hs hg_sm).aestronglyMeasurable.congr
      ?_
    filter_upwards [ae_restrict_mem (𝕋.measurableSet_Ico s₀ s)] with t ht
    exact Set.indicator_of_mem ht _
  refine Integrable.of_bound hae (M * Cg) ?_
  filter_upwards [ae_restrict_mem (𝕋.measurableSet_Ico s₀ s)] with t ht
  have ht' := mem_Ico.mp ht
  have hsub := sub_mem_nonneg_of_le T hs'.2.2 (sigma_mem ht'.2.2) (sigma_le_of_mem_Ico hs'.2.2 ht)
  exact ((T _).le_opNorm _).trans (mul_le_mul (T.norm_le_of_hasExpStability hT hsub.1 hsub.2)
    (hg_bdd t (mem_Icc.mpr ⟨ht'.1, ht'.2.1.le.trans hs'.2.1, ht'.2.2⟩))
    (norm_nonneg _) (le_trans zero_le_one hT'.1))

private lemma continuousOn_semigroup_convolution {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : TimeScaleSemigroup 𝕋 Y} {M α : ℝ}
    (hT : T.HasExpStability M α) {s₀ S : ℝ} (hs₀ : s₀ ∈ 𝕋) (hS : S ∈ 𝕋) {g : ℝ → Y}
    (hg_sm : StronglyMeasurable (Set.indicator (𝕋.Icc s₀ S) g)) {Cg : ℝ} (hCg_nn : 0 ≤ Cg)
    (hg_bdd : ∀ t ∈ 𝕋.Icc s₀ S, ‖g t‖ ≤ Cg) :
    ContinuousOn
      (fun s ↦ ∫ t in 𝕋.Ico s₀ s, T (s - 𝕋.sigma t) (g t) ∂𝕋.deltaMeasure) (𝕋.Icc s₀ S) := by
  have hT' := TimeScaleSemigroup.hasExpStability_iff.mp hT
  let μ : Measure ℝ := 𝕋.deltaMeasure.restrict (𝕋.Ico s₀ S)
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_deltaMeasure_restrict_Ico hs₀ hS
  have hB_int : Integrable (fun _ : ℝ ↦ M * Cg) μ := integrable_const (M * Cg)
  have hrewrite : ∀ s ∈ 𝕋.Icc s₀ S,
      (∫ t in 𝕋.Ico s₀ s, T (s - 𝕋.sigma t) (g t) ∂𝕋.deltaMeasure) =
        ∫ t, Set.indicator (𝕋.Ico s₀ s) (fun t ↦ T (s - 𝕋.sigma t) (g t)) t ∂μ := by
    intro s hs
    have hinter : 𝕋.Ico s₀ S ∩ 𝕋.Ico s₀ s = 𝕋.Ico s₀ s := Set.inter_eq_right.mpr fun _ h ↦
      let h' := mem_Ico.mp h; mem_Ico.mpr ⟨h'.1, h'.2.1.trans_le (mem_Icc.mp hs).2.1, h'.2.2⟩
    symm; dsimp only [μ]; rw [setIntegral_indicator (𝕋.measurableSet_Ico s₀ s), hinter]
  intro s₁ hs₁
  rw [ContinuousWithinAt, hrewrite s₁ hs₁]
  have hlim_int : Tendsto
      (fun s ↦ ∫ t, Set.indicator (𝕋.Ico s₀ s) (fun t ↦ T (s - 𝕋.sigma t) (g t)) t ∂μ)
      (nhdsWithin s₁ (𝕋.Icc s₀ S))
      (𝓝 (∫ t, Set.indicator (𝕋.Ico s₀ s₁) (fun t ↦ T (s₁ - 𝕋.sigma t) (g t)) t ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M * Cg)
      (eventually_nhdsWithin_of_forall fun s hs ↦
        (stronglyMeasurable_indicator_semigroup_comp hT hs₀ hs hg_sm).aestronglyMeasurable)
      (eventually_nhdsWithin_of_forall fun s hs ↦ ?_) hB_int ?_
    · filter_upwards [ae_restrict_mem (𝕋.measurableSet_Ico s₀ S)] with t ht
      by_cases hts : t ∈ 𝕋.Ico s₀ s
      · rw [Set.indicator_of_mem hts]
        have hs' := mem_Icc.mp hs; have ht' := mem_Ico.mp hts
        have hsub := sub_mem_nonneg_of_le T hs'.2.2 (sigma_mem ht'.2.2)
          (sigma_le_of_mem_Ico hs'.2.2 hts)
        exact ((T _).le_opNorm _).trans (mul_le_mul (T.norm_le_of_hasExpStability hT hsub.1 hsub.2)
          (hg_bdd t (mem_Icc.mpr ⟨ht'.1, ht'.2.1.le.trans hs'.2.1, ht'.2.2⟩))
          (norm_nonneg _) (le_trans zero_le_one hT'.1))
      · rw [Set.indicator_of_notMem hts, norm_zero]
        exact mul_nonneg (le_trans zero_le_one hT'.1) hCg_nn
    · have hne_or_rs : ∀ᵐ t ∂μ, t ≠ s₁ ∨ ¬ 𝕋.IsRightDense s₁ := by
        by_cases hrd : 𝕋.IsRightDense s₁
        · rw [ae_iff, show {t : ℝ | ¬ (t ≠ s₁ ∨ ¬ 𝕋.IsRightDense s₁)} = {s₁} by
            ext t; exact ⟨fun h ↦ Classical.byContradiction fun hne ↦ h (Or.inl hne),
              fun h ho ↦ ho.elim (· h) (· hrd)⟩]
          exact le_zero_iff.mp ((Measure.restrict_apply_le _ _).trans_eq
            (deltaMeasure_singleton_eq_zero_of_isRightDense hrd))
        · exact Filter.Eventually.of_forall fun _ ↦ Or.inr hrd
      filter_upwards [ae_restrict_mem (𝕋.measurableSet_Ico s₀ S), hne_or_rs] with t ht hcase
      have ht' := mem_Ico.mp ht
      have hs₁' := mem_Icc.mp hs₁
      rcases lt_trichotomy t s₁ with hlt | heq | hgt
      · have hsig_le : 𝕋.sigma t ≤ s₁ := sigma_le_of_mem_of_lt hs₁'.2.2 hlt
        have hev_mem : ∀ᶠ s in nhdsWithin s₁ (𝕋.Icc s₀ S),
            t ∈ 𝕋.Ico s₀ s ∧ 𝕋.sigma t ≤ s := by
          rcases eq_or_lt_of_le hsig_le with hsig_eq | hsig_lt
          · refine Filter.mem_of_superset (Filter.inter_mem
              (nhdsWithin_le_nhds (Metric.ball_mem_nhds s₁ (sub_pos.mpr hlt)))
              self_mem_nhdsWithin) fun s ⟨hs_ball, hs_Icc⟩ ↦ ?_
            rw [Metric.mem_ball, Real.dist_eq] at hs_ball
            have hts : t < s := by linarith [(abs_lt.mp hs_ball).1]
            have hs₁_le : s₁ ≤ s := by
              by_contra! hss₁
              exact 𝕋.notMem_of_lt_lt_sigma hts (hsig_eq ▸ hss₁) (mem_Icc.mp hs_Icc).2.2
            exact ⟨mem_Ico.mpr ⟨ht'.1, hts, ht'.2.2⟩, hsig_eq ▸ hs₁_le⟩
          · refine Filter.mem_of_superset (Filter.inter_mem
              (nhdsWithin_le_nhds (Metric.ball_mem_nhds s₁ (sub_pos.mpr hsig_lt)))
              self_mem_nhdsWithin) fun s ⟨hs_ball, _⟩ ↦ ?_
            rw [Metric.mem_ball, Real.dist_eq] at hs_ball
            have hsig_lt_s : 𝕋.sigma t < s := by linarith [(abs_lt.mp hs_ball).1]
            exact ⟨mem_Ico.mpr ⟨ht'.1, (𝕋.le_sigma t).trans_lt hsig_lt_s, ht'.2.2⟩, hsig_lt_s.le⟩
        have hlimT : Tendsto (fun s ↦ T (s - 𝕋.sigma t) (g t))
            (nhdsWithin s₁ (𝕋.Icc s₀ S)) (𝓝 (T (s₁ - 𝕋.sigma t) (g t))) := by
          have hsub_map : Tendsto (fun s ↦ s - 𝕋.sigma t) (nhdsWithin s₁ (𝕋.Icc s₀ S))
              (nhdsWithin (s₁ - 𝕋.sigma t) ((𝕋 : Set ℝ) ∩ Set.Ici 0)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨(continuous_id.sub continuous_const).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds, ?_⟩
            filter_upwards [hev_mem, self_mem_nhdsWithin] with s hs hs_Icc
            exact sub_mem_nonneg_of_le T (mem_Icc.mp hs_Icc).2.2 (sigma_mem ht'.2.2) hs.2
          exact ((T.continuousOn_of_hasExpStability hT (g t)).continuousWithinAt
            (sub_mem_nonneg_of_le T hs₁'.2.2 (sigma_mem ht'.2.2) hsig_le)).tendsto.comp
            hsub_map
        rw [Set.indicator_of_mem (mem_Ico.mpr ⟨ht'.1, hlt, ht'.2.2⟩)]
        exact hlimT.congr' (hev_mem.mono fun s hs ↦ (Set.indicator_of_mem hs.1 _).symm)
      · have hnot_rd : ¬ 𝕋.IsRightDense t := hcase.elim (fun hne ↦ absurd heq hne) (heq ▸ ·)
        have hev : ∀ᶠ s in nhdsWithin s₁ (𝕋.Icc s₀ S), t ∉ 𝕋.Ico s₀ s := by
          by_cases hex : ∃ u ∈ 𝕋, t < u
          · have hlt_sig : t < 𝕋.sigma t := lt_of_le_of_ne (𝕋.le_sigma t) fun hsig ↦
              hnot_rd (isRightDense_iff.mpr ⟨ht'.2.2, hex, hsig.symm⟩)
            refine Filter.mem_of_superset (Filter.inter_mem
              (nhdsWithin_le_nhds (Metric.ball_mem_nhds s₁ (sub_pos.mpr hlt_sig)))
              self_mem_nhdsWithin) fun s ⟨hs_ball, hs_Icc⟩ hmem ↦ ?_
            rw [Metric.mem_ball, Real.dist_eq, ← heq] at hs_ball
            exact 𝕋.notMem_of_lt_lt_sigma (mem_Ico.mp hmem).2.1
              (by linarith [(abs_lt.mp hs_ball).2]) (mem_Icc.mp hs_Icc).2.2
          · exact Filter.mem_of_superset self_mem_nhdsWithin fun s hs_Icc hmem ↦
              hex ⟨s, (mem_Icc.mp hs_Icc).2.2, (mem_Ico.mp hmem).2.1⟩
        rw [heq, Set.indicator_of_notMem (fun hmem ↦ lt_irrefl s₁ (mem_Ico.mp hmem).2.1)]
        exact tendsto_const_nhds.congr'
          (hev.mono fun s hs ↦ (Set.indicator_of_notMem (heq ▸ hs) _).symm)
      · have hev : ∀ᶠ s in nhdsWithin s₁ (𝕋.Icc s₀ S), t ∉ 𝕋.Ico s₀ s := by
          refine Filter.mem_of_superset
            (nhdsWithin_le_nhds (Metric.ball_mem_nhds s₁ (sub_pos.mpr hgt))) fun s hs_ball hmem ↦ ?_
          rw [Metric.mem_ball, Real.dist_eq] at hs_ball
          linarith [(abs_lt.mp hs_ball).2, (mem_Ico.mp hmem).2.1]
        rw [Set.indicator_of_notMem (fun hmem ↦ not_lt_of_ge hgt.le (mem_Ico.mp hmem).2.1)]
        exact tendsto_const_nhds.congr' (hev.mono fun s hs ↦ (Set.indicator_of_notMem hs _).symm)
  exact hlim_int.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (hrewrite s hs).symm)

end SemigroupConvolution

/-! ### 6. Local Existence, Uniqueness, and Sharp Radius Counterexample -/

section LocalExistenceAndUniqueness

private noncomputable def mildOrbitElem {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {T : TimeScaleSemigroup 𝕋 Y} {M α : ℝ} (hT : T.HasExpStability M α)
    {s₀ S : ℝ} (hs₀ : s₀ ∈ 𝕋) (hs₀S : s₀ ≤ S) (y₀ : Y) :
    BoundedRdContinuous (𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)) Y := by
  let 𝕊 := 𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)
  refine ⟨fun s ↦ T (s.1 - s₀) y₀, ?_, ?_⟩
  · have hcont : ContinuousOn (fun s ↦ T (s - s₀) y₀) (𝕊 : Set ℝ) := by
      simpa only [𝕊, restrictIcc_def] using continuousOn_semigroup_orbit hT hs₀ y₀
    refine (continuousOn_isRdContinuous hcont).congr_carrier fun s hs ↦ ?_
    rw [extendZero_of_mem _ _ hs]
  · refine ⟨M * ‖y₀‖, fun s ↦ ((T _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (T.norm_sub_le_of_hasExpStability hT (mem_restrictIcc.mp s.2).2.2
        hs₀ (mem_restrictIcc.mp s.2).1) (norm_nonneg _))⟩

private lemma mildOrbitElem_apply {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {T : TimeScaleSemigroup 𝕋 Y} {M α : ℝ} (hT : T.HasExpStability M α)
    {s₀ S : ℝ} (hs₀ : s₀ ∈ 𝕋) (hs₀S : s₀ ≤ S) (y₀ : Y)
    (s : 𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)) :
    mildOrbitElem hT hs₀ hs₀S y₀ s = T (s.1 - s₀) y₀ := rfl

private lemma norm_mildOrbitElem_le {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {T : TimeScaleSemigroup 𝕋 Y} {M α : ℝ} (hT : T.HasExpStability M α)
    {s₀ S : ℝ} (hs₀ : s₀ ∈ 𝕋) (hs₀S : s₀ ≤ S) (y₀ : Y) :
    ‖mildOrbitElem hT hs₀ hs₀S y₀‖ ≤ M * ‖y₀‖ := by
  refine BoundedRdContinuous.norm_le_of_forall_apply_le fun s ↦ ?_
  rw [mildOrbitElem_apply]
  exact ((T _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (T.norm_sub_le_of_hasExpStability hT (mem_restrictIcc.mp s.2).2.2
      hs₀ (mem_restrictIcc.mp s.2).1) (norm_nonneg _))

private lemma stronglyMeasurable_indicator_outerF {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : ℝ → Y → Y → Y} {H : ℝ → ℝ → Y → Y}
    {L_F L_H : ℝ → ℝ} (hH1 : HasH1 𝕋 F L_F) (hH2 : HasH2 𝕋 H L_H) {s₀ S : ℝ} (hs₀ : s₀ ∈ 𝕋)
    (hS : S ∈ 𝕋) (hs₀S : s₀ ≤ S)
    (y : BoundedRdContinuous (𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)) Y) :
    StronglyMeasurable (Set.indicator (𝕋.Icc s₀ S) (fun t ↦
      F t ((𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)).extendZero y t)
        (innerKernel 𝕋 H s₀
          ((𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)).extendZero y) t))) := by
  let 𝕊 := 𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)
  simpa only [𝕊, restrictIcc_Icc_eq] using
    (isRdContinuous_outerF hH1 hH2 hs₀ hS hs₀S y).stronglyMeasurable_indicator_Icc
      ((mem_restrictIcc).mpr ⟨le_rfl, hs₀S, hs₀⟩) ((mem_restrictIcc).mpr ⟨hs₀S, le_rfl, hS⟩)

private lemma exists_bound_outerF {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {F : ℝ → Y → Y → Y} {H : ℝ → ℝ → Y → Y} {L_F L_H : ℝ → ℝ}
    (hH1 : HasH1 𝕋 F L_F) (hH2 : HasH2 𝕋 H L_H) {s₀ S : ℝ} (hs₀ : s₀ ∈ 𝕋) (hS : S ∈ 𝕋)
    (hs₀S : s₀ ≤ S)
    (y : BoundedRdContinuous (𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)) Y) :
    ∃ C : ℝ, ∀ t ∈ 𝕋.Icc s₀ S,
      ‖F t ((𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)).extendZero y t)
        (innerKernel 𝕋 H s₀
          ((𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)).extendZero y) t)‖ ≤ C := by
  let 𝕊 := 𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)
  obtain ⟨C, hC⟩ := (isRdContinuous_outerF hH1 hH2 hs₀ hS hs₀S y).exists_bound_on_Icc
    ((mem_restrictIcc).mpr ⟨le_rfl, hs₀S, hs₀⟩) ((mem_restrictIcc).mpr ⟨hs₀S, le_rfl, hS⟩)
  exact ⟨C, fun t ht ↦ hC t (by simpa only [𝕊, restrictIcc_Icc_eq] using ht)⟩

private noncomputable def mildIntegralOp {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {T : TimeScaleSemigroup 𝕋 Y} {M α : ℝ} (hT : T.HasExpStability M α)
    {F : ℝ → Y → Y → Y} {H : ℝ → ℝ → Y → Y} {L_F L_H : ℝ → ℝ} (hH1 : HasH1 𝕋 F L_F)
    (hH2 : HasH2 𝕋 H L_H) {s₀ S : ℝ} (hs₀ : s₀ ∈ 𝕋) (hS : S ∈ 𝕋) (hs₀S : s₀ ≤ S)
    (y : BoundedRdContinuous (𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)) Y) :
    BoundedRdContinuous (𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)) Y := by
  let 𝕊 := 𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)
  let g : ℝ → Y := fun t ↦ F t (𝕊.extendZero y t) (innerKernel 𝕋 H s₀ (𝕊.extendZero y) t)
  have hsm := stronglyMeasurable_indicator_outerF hH1 hH2 hs₀ hS hs₀S y
  have hex := exists_bound_outerF hH1 hH2 hs₀ hS hs₀S y
  let Cg : ℝ := max (Classical.choose hex) 0
  have hCg_nn : 0 ≤ Cg := le_max_right _ _
  have hCg_bd : ∀ t ∈ 𝕋.Icc s₀ S, ‖g t‖ ≤ Cg := fun t ht ↦
    (Classical.choose_spec hex t ht).trans (le_max_left _ _)
  let w : ℝ → Y := fun s ↦ ∫ t in 𝕋.Ico s₀ s, T (s - 𝕋.sigma t) (g t) ∂𝕋.deltaMeasure
  refine ⟨fun s ↦ w s.1, ?_, ?_⟩
  · have hcont : ContinuousOn w (𝕊 : Set ℝ) := by
      simpa only [𝕊, restrictIcc_def] using
        continuousOn_semigroup_convolution hT hs₀ hS hsm hCg_nn hCg_bd
    refine (continuousOn_isRdContinuous hcont).congr_carrier fun s hs ↦ ?_
    rw [extendZero_of_mem _ _ hs]
  · have hM_nn : 0 ≤ M := le_trans zero_le_one (TimeScaleSemigroup.hasExpStability_iff.mp hT).1
    refine ⟨M * Cg * (S - s₀), fun s ↦ ?_⟩
    have hs' := mem_restrictIcc.mp s.2
    have hbd_int : ∀ t ∈ 𝕋.Ico s₀ s.1, ‖T (s.1 - 𝕋.sigma t) (g t)‖ ≤ M * Cg := fun t ht ↦ by
      have ht' := mem_Ico.mp ht
      have hsub := sub_mem_nonneg_of_le T hs'.2.2 (sigma_mem ht'.2.2)
        (sigma_le_of_mem_Ico hs'.2.2 ht)
      exact ((T _).le_opNorm _).trans (mul_le_mul (T.norm_le_of_hasExpStability hT hsub.1 hsub.2)
        (hCg_bd t (TimeScale.mem_Icc.mpr ⟨ht'.1, ht'.2.1.le.trans hs'.2.1, ht'.2.2⟩))
        (norm_nonneg _) hM_nn)
    exact (norm_integral_deltaMeasure_Ico_le_of_le hs₀ hs'.2.2 hs'.1 hbd_int).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hs'.2.1 s₀) (mul_nonneg hM_nn hCg_nn))

private lemma mildIntegralOp_apply {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {T : TimeScaleSemigroup 𝕋 Y} {M α : ℝ} (hT : T.HasExpStability M α)
    {F : ℝ → Y → Y → Y} {H : ℝ → ℝ → Y → Y} {L_F L_H : ℝ → ℝ} (hH1 : HasH1 𝕋 F L_F)
    (hH2 : HasH2 𝕋 H L_H) {s₀ S : ℝ} (hs₀ : s₀ ∈ 𝕋) (hS : S ∈ 𝕋) (hs₀S : s₀ ≤ S)
    (y : BoundedRdContinuous (𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)) Y)
    (s : 𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)) :
    mildIntegralOp hT hH1 hH2 hs₀ hS hs₀S y s =
      ∫ t in 𝕋.Ico s₀ s.1, T (s.1 - 𝕋.sigma t)
        (F t ((𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)).extendZero y t)
          (innerKernel 𝕋 H s₀
            ((𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)).extendZero y) t))
        ∂𝕋.deltaMeasure := rfl

private lemma isMildSolution_iff_fixedPoint {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {T : TimeScaleSemigroup 𝕋 Y} {M α : ℝ} (hT : T.HasExpStability M α)
    {F : ℝ → Y → Y → Y} {H : ℝ → ℝ → Y → Y} {L_F L_H : ℝ → ℝ} (hH1 : HasH1 𝕋 F L_F)
    (hH2 : HasH2 𝕋 H L_H) {s₀ S : ℝ} (hs₀ : s₀ ∈ 𝕋) (hS : S ∈ 𝕋) (hs₀S : s₀ ≤ S) (y₀ : Y)
    (y : BoundedRdContinuous (𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)) Y) :
    IsMildSolutionOnInterval T F H (nonempty_Icc_of_le hs₀ hs₀S) y₀ y ↔
      mildIntegralOp hT hH1 hH2 hs₀ hS hs₀S y + mildOrbitElem hT hs₀ hs₀S y₀ = y := by
  let 𝕊 := 𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)
  rw [isMildSolutionOnInterval_iff]
  constructor
  · intro hy; ext s
    have hys := hy s.1 (TimeScale.mem_Icc.mpr (mem_restrictIcc.mp s.2))
    rw [extendZero_of_mem _ _ s.2] at hys
    rw [BoundedRdContinuous.add_apply, mildIntegralOp_apply, mildOrbitElem_apply, add_comm]
    exact hys.symm
  · intro hfix s hs
    have hs_mem : s ∈ 𝕊 := (mem_restrictIcc).mpr (TimeScale.mem_Icc.mp hs)
    have hpt := congrFun (congrArg DFunLike.coe hfix) ⟨s, hs_mem⟩
    rw [BoundedRdContinuous.add_apply, mildIntegralOp_apply, mildOrbitElem_apply] at hpt
    rw [extendZero_of_mem _ _ hs_mem, add_comm]; exact hpt.symm

private lemma norm_mildIntegralOp_sub_le {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {T : TimeScaleSemigroup 𝕋 Y} {M α : ℝ} (hT : T.HasExpStability M α)
    {F : ℝ → Y → Y → Y} {H : ℝ → ℝ → Y → Y} {L_F L_H : ℝ → ℝ} (hH1 : HasH1 𝕋 F L_F)
    (hH2 : HasH2 𝕋 H L_H) {s₀ S : ℝ} (hs₀ : s₀ ∈ 𝕋) (hS : S ∈ 𝕋) (hs₀S : s₀ ≤ S)
    (y₁ y₂ : BoundedRdContinuous (𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)) Y) :
    ‖mildIntegralOp hT hH1 hH2 hs₀ hS hs₀S y₁ - mildIntegralOp hT hH1 hH2 hs₀ hS hs₀S y₂‖ ≤
      (M * (S - s₀) * supOnIcc 𝕋 L_F s₀ S * (1 + supOnIcc 𝕋 L_H s₀ S * (S - s₀))) *
        ‖y₁ - y₂‖ := by
  let 𝕊 := 𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)
  have hH1' := hasH1_iff.mp hH1
  have hH2' := hasH2_iff.mp hH2
  have hM_nn : 0 ≤ M := le_trans zero_le_one (TimeScaleSemigroup.hasExpStability_iff.mp hT).1
  have hs₀_Icc : s₀ ∈ 𝕋.Icc s₀ S := TimeScale.mem_Icc.mpr ⟨le_rfl, hs₀S, hs₀⟩
  have hLF_nn : 0 ≤ supOnIcc 𝕋 L_F s₀ S :=
    (hH1'.2.2.1 s₀ hs₀).trans (le_supOnIcc hH1'.2.1.isRdContinuous hs₀ hS hs₀_Icc)
  have hLH_nn : 0 ≤ supOnIcc 𝕋 L_H s₀ S :=
    (hH2'.2.2.1 s₀ hs₀).trans (le_supOnIcc hH2'.2.1.isRdContinuous hs₀ hS hs₀_Icc)
  refine BoundedRdContinuous.norm_le_of_forall_apply_le fun s ↦ ?_
  rw [BoundedRdContinuous.sub_apply, mildIntegralOp_apply, mildIntegralOp_apply]
  have hs_Icc : s.1 ∈ 𝕋.Icc s₀ S := TimeScale.mem_Icc.mpr (mem_restrictIcc.mp s.2)
  have hs' := TimeScale.mem_Icc.mp hs_Icc
  obtain ⟨C₁, hC₁⟩ := exists_bound_outerF hH1 hH2 hs₀ hS hs₀S y₁
  obtain ⟨C₂, hC₂⟩ := exists_bound_outerF hH1 hH2 hs₀ hS hs₀S y₂
  have hint1 := integrableOn_semigroup_comp hT hs₀ hs_Icc
    (stronglyMeasurable_indicator_outerF hH1 hH2 hs₀ hS hs₀S y₁) hC₁
  have hint2 := integrableOn_semigroup_comp hT hs₀ hs_Icc
    (stronglyMeasurable_indicator_outerF hH1 hH2 hs₀ hS hs₀S y₂) hC₂
  rw [← integral_sub hint1 hint2]
  let K : ℝ := M * supOnIcc 𝕋 L_F s₀ S * (1 + supOnIcc 𝕋 L_H s₀ S * (S - s₀)) * ‖y₁ - y₂‖
  have hK_bd : ∀ t ∈ 𝕋.Ico s₀ s.1,
      ‖T (s.1 - 𝕋.sigma t) (F t (𝕊.extendZero y₁ t) (innerKernel 𝕋 H s₀ (𝕊.extendZero y₁) t)) -
        T (s.1 - 𝕋.sigma t) (F t (𝕊.extendZero y₂ t) (innerKernel 𝕋 H s₀ (𝕊.extendZero y₂) t))‖
      ≤ K := fun t ht ↦ by
    have ht' := mem_Ico.mp ht
    have ht_Icc : t ∈ 𝕋.Icc s₀ S :=
      TimeScale.mem_Icc.mpr ⟨ht'.1, ht'.2.1.le.trans hs'.2.1, ht'.2.2⟩
    have ht_mem : t ∈ 𝕊 := (mem_restrictIcc).mpr (TimeScale.mem_Icc.mp ht_Icc)
    have hsub := sub_mem_nonneg_of_le T hs'.2.2 (sigma_mem ht'.2.2)
      (sigma_le_of_mem_Ico hs'.2.2 ht)
    have hy_pt : ‖𝕊.extendZero y₁ t - 𝕊.extendZero y₂ t‖ ≤ ‖y₁ - y₂‖ := by
      rw [extendZero_of_mem _ _ ht_mem, extendZero_of_mem _ _ ht_mem,
        ← BoundedRdContinuous.dist_eq_norm']
      exact BoundedRdContinuous.norm_apply_sub_le_dist y₁ y₂ ⟨t, ht_mem⟩
    have hker_pt :
        ‖innerKernel 𝕋 H s₀ (𝕊.extendZero y₁) t - innerKernel 𝕋 H s₀ (𝕊.extendZero y₂) t‖ ≤
          supOnIcc 𝕋 L_H s₀ S * (S - s₀) * ‖y₁ - y₂‖ := by
      have hi1 := integrableOn_H_comp hH2 hs₀ hS hs₀S ht_Icc y₁
      have hi2 := integrableOn_H_comp hH2 hs₀ hS hs₀S ht_Icc y₂
      rw [innerKernel, innerKernel, ← integral_sub hi1 hi2]
      have htau_bd : ∀ τ ∈ 𝕋.Ico s₀ t,
          ‖H t τ (𝕊.extendZero y₁ τ) - H t τ (𝕊.extendZero y₂ τ)‖ ≤
            supOnIcc 𝕋 L_H s₀ S * ‖y₁ - y₂‖ := fun τ hτ ↦ by
        have hτ' := mem_Ico.mp hτ
        have hτ_Icc : τ ∈ 𝕋.Icc s₀ S :=
          TimeScale.mem_Icc.mpr ⟨hτ'.1, hτ'.2.1.le.trans (ht'.2.1.le.trans hs'.2.1), hτ'.2.2⟩
        have hτ_mem : τ ∈ 𝕊 := (mem_restrictIcc).mpr (TimeScale.mem_Icc.mp hτ_Icc)
        have hτ_pt : ‖𝕊.extendZero y₁ τ - 𝕊.extendZero y₂ τ‖ ≤ ‖y₁ - y₂‖ := by
          rw [extendZero_of_mem _ _ hτ_mem, extendZero_of_mem _ _ hτ_mem,
            ← BoundedRdContinuous.dist_eq_norm']
          exact BoundedRdContinuous.norm_apply_sub_le_dist y₁ y₂ ⟨τ, hτ_mem⟩
        exact (hH2'.2.2.2 t ht'.2.2 τ hτ'.2.2 _ _).trans
          (mul_le_mul (le_supOnIcc hH2'.2.1.isRdContinuous hs₀ hS hτ_Icc) hτ_pt
            (norm_nonneg _) hLH_nn)
      exact (norm_integral_deltaMeasure_Ico_le_of_le hs₀ ht'.2.2 ht'.1 htau_bd).trans <| by
        calc supOnIcc 𝕋 L_H s₀ S * ‖y₁ - y₂‖ * (t - s₀)
            ≤ supOnIcc 𝕋 L_H s₀ S * ‖y₁ - y₂‖ * (S - s₀) := mul_le_mul_of_nonneg_left
              (sub_le_sub_right (ht'.2.1.le.trans hs'.2.1) s₀) (mul_nonneg hLH_nn (norm_nonneg _))
          _ = supOnIcc 𝕋 L_H s₀ S * (S - s₀) * ‖y₁ - y₂‖ := by ring
    have hF_bd : ‖F t (𝕊.extendZero y₁ t) (innerKernel 𝕋 H s₀ (𝕊.extendZero y₁) t) -
        F t (𝕊.extendZero y₂ t) (innerKernel 𝕋 H s₀ (𝕊.extendZero y₂) t)‖ ≤
        supOnIcc 𝕋 L_F s₀ S * (1 + supOnIcc 𝕋 L_H s₀ S * (S - s₀)) * ‖y₁ - y₂‖ := by
      have harg : ‖𝕊.extendZero y₁ t - 𝕊.extendZero y₂ t‖ +
          ‖innerKernel 𝕋 H s₀ (𝕊.extendZero y₁) t - innerKernel 𝕋 H s₀ (𝕊.extendZero y₂) t‖ ≤
          (1 + supOnIcc 𝕋 L_H s₀ S * (S - s₀)) * ‖y₁ - y₂‖ := by linarith [add_le_add hy_pt hker_pt]
      calc _ ≤ L_F t * _ := hH1'.2.2.2 t ht'.2.2 _ _ _ _
        _ ≤ supOnIcc 𝕋 L_F s₀ S * ((1 + supOnIcc 𝕋 L_H s₀ S * (S - s₀)) * ‖y₁ - y₂‖) :=
            mul_le_mul (le_supOnIcc hH1'.2.1.isRdContinuous hs₀ hS ht_Icc) harg
              (add_nonneg (norm_nonneg _) (norm_nonneg _)) hLF_nn
        _ = _ := by ring
    rw [← (T (s.1 - 𝕋.sigma t)).map_sub]
    calc ‖T (s.1 - 𝕋.sigma t) _‖ ≤ ‖T (s.1 - 𝕋.sigma t)‖ * ‖_‖ := (T _).le_opNorm _
      _ ≤ M * (supOnIcc 𝕋 L_F s₀ S * (1 + supOnIcc 𝕋 L_H s₀ S * (S - s₀)) * ‖y₁ - y₂‖) :=
          mul_le_mul (T.norm_le_of_hasExpStability hT hsub.1 hsub.2) hF_bd (norm_nonneg _) hM_nn
      _ = K := by ring
  have hS_nn : 0 ≤ S - s₀ := sub_nonneg.mpr hs₀S
  have hK_nn : 0 ≤ K := by positivity
  calc ‖∫ t in 𝕋.Ico s₀ s.1, _ ∂𝕋.deltaMeasure‖
      ≤ K * (s.1 - s₀) := norm_integral_deltaMeasure_Ico_le_of_le hs₀ hs'.2.2 hs'.1 hK_bd
    _ ≤ K * (S - s₀) := mul_le_mul_of_nonneg_left (sub_le_sub_right hs'.2.1 s₀) hK_nn
    _ = (M * (S - s₀) * supOnIcc 𝕋 L_F s₀ S * (1 + supOnIcc 𝕋 L_H s₀ S * (S - s₀))) *
          ‖y₁ - y₂‖ := by ring

private lemma extendZero_zero_eq {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y] :
    𝕋.extendZero (0 : BoundedRdContinuous 𝕋 Y) = (0 : ℝ → Y) := by
  ext t; by_cases ht : t ∈ 𝕋 <;> simp [ht]

private lemma norm_mildIntegralOp_zero_le {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {T : TimeScaleSemigroup 𝕋 Y} {M α : ℝ} (hT : T.HasExpStability M α)
    {F : ℝ → Y → Y → Y} {H : ℝ → ℝ → Y → Y} {L_F L_H : ℝ → ℝ} (hH1 : HasH1 𝕋 F L_F)
    (hH2 : HasH2 𝕋 H L_H) {s₀ S : ℝ} (hs₀ : s₀ ∈ 𝕋) (hS : S ∈ 𝕋) (hs₀S : s₀ ≤ S) {C_F0 : ℝ}
    (hC_nn : 0 ≤ C_F0) (hC_bd : ∀ t ∈ 𝕋.Icc s₀ S, ‖F t 0 (innerKernel 𝕋 H s₀ 0 t)‖ ≤ C_F0) :
    ‖mildIntegralOp hT hH1 hH2 hs₀ hS hs₀S (0 : BoundedRdContinuous _ Y)‖ ≤
      M * C_F0 * (S - s₀) := by
  have hM_nn : 0 ≤ M := le_trans zero_le_one (TimeScaleSemigroup.hasExpStability_iff.mp hT).1
  refine BoundedRdContinuous.norm_le_of_forall_apply_le fun s ↦ ?_
  rw [mildIntegralOp_apply, extendZero_zero_eq]
  have hs' := mem_restrictIcc.mp s.2
  have hbd : ∀ t ∈ 𝕋.Ico s₀ s.1,
      ‖T (s.1 - 𝕋.sigma t) (F t 0 (innerKernel 𝕋 H s₀ 0 t))‖ ≤ M * C_F0 := fun t ht ↦ by
    have ht' := mem_Ico.mp ht
    have hsub := sub_mem_nonneg_of_le T hs'.2.2 (sigma_mem ht'.2.2)
      (sigma_le_of_mem_Ico hs'.2.2 ht)
    exact ((T _).le_opNorm _).trans (mul_le_mul (T.norm_le_of_hasExpStability hT hsub.1 hsub.2)
      (hC_bd t (TimeScale.mem_Icc.mpr ⟨ht'.1, ht'.2.1.le.trans hs'.2.1, ht'.2.2⟩))
      (norm_nonneg _) hM_nn)
  exact (norm_integral_deltaMeasure_Ico_le_of_le hs₀ hs'.2.2 hs'.1 hbd).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hs'.2.1 s₀) (mul_nonneg hM_nn hC_nn))

private lemma exists_mildSolution_closedBall_of_bound {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {T : TimeScaleSemigroup 𝕋 Y}
    {M α : ℝ} (hT : T.HasExpStability M α) {F : ℝ → Y → Y → Y} {H : ℝ → ℝ → Y → Y}
    {L_F L_H : ℝ → ℝ} (hH1 : HasH1 𝕋 F L_F) (hH2 : HasH2 𝕋 H L_H) {s₀ S : ℝ} (hs₀ : s₀ ∈ 𝕋)
    (hS : S ∈ 𝕋) (hs₀S : s₀ ≤ S) (hH4 : HasH4 𝕋 M s₀ S L_F L_H) (y₀ : Y) {C_F0 k : ℝ}
    (hC_nn : 0 ≤ C_F0) (hC_bd : ∀ t ∈ 𝕋.Icc s₀ S, ‖F t 0 (innerKernel 𝕋 H s₀ 0 t)‖ ≤ C_F0)
    (hk : M * (‖y₀‖ + C_F0 * (S - s₀)) /
      (1 - M * (S - s₀) * supOnIcc 𝕋 L_F s₀ S * (1 + supOnIcc 𝕋 L_H s₀ S * (S - s₀))) ≤ k) :
    ∃ y ∈ Metric.closedBall
        (0 : BoundedRdContinuous (𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)) Y) k,
      IsMildSolutionOnInterval T F H (nonempty_Icc_of_le hs₀ hs₀S) y₀ y := by
  let 𝕊 := 𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)
  let γ : ℝ := M * (S - s₀) * supOnIcc 𝕋 L_F s₀ S * (1 + supOnIcc 𝕋 L_H s₀ S * (S - s₀))
  have hγ_lt : γ < 1 := hasH4_iff.mp hH4
  have h1mγ_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt
  have hM_nn : 0 ≤ M := le_trans zero_le_one (TimeScaleSemigroup.hasExpStability_iff.mp hT).1
  have hS_nn : 0 ≤ S - s₀ := sub_nonneg.mpr hs₀S
  have hk_nn : 0 ≤ k := le_trans (div_nonneg (mul_nonneg hM_nn (add_nonneg (norm_nonneg _)
    (mul_nonneg hC_nn hS_nn))) h1mγ_pos.le) hk
  let A : BoundedRdContinuous 𝕊 Y → BoundedRdContinuous 𝕊 Y :=
    mildIntegralOp hT hH1 hH2 hs₀ hS hs₀S
  let w₁ : BoundedRdContinuous 𝕊 Y := mildOrbitElem hT hs₀ hs₀S y₀
  let B : BoundedRdContinuous 𝕊 Y → BoundedRdContinuous 𝕊 Y := fun _ ↦ w₁
  have hA_contr : ∃ γ' < 1, ∀ ⦃x₁⦄, x₁ ∈ Metric.closedBall (0 : BoundedRdContinuous 𝕊 Y) k →
      ∀ ⦃x₂⦄, x₂ ∈ Metric.closedBall (0 : BoundedRdContinuous 𝕊 Y) k →
      ‖A x₁ - A x₂‖ ≤ γ' * ‖x₁ - x₂‖ :=
    ⟨γ, hγ_lt, fun x₁ _ x₂ _ ↦ norm_mildIntegralOp_sub_le hT hH1 hH2 hs₀ hS hs₀S x₁ x₂⟩
  have hB_comp : IsCompact (closure (B '' Metric.closedBall (0 : BoundedRdContinuous 𝕊 Y) k)) :=
    isCompact_singleton.of_isClosed_subset isClosed_closure
      (closure_minimal (by rintro _ ⟨_, _, rfl⟩; exact Set.mem_singleton w₁) isClosed_singleton)
  have hAB_maps : ∀ ⦃x⦄, x ∈ Metric.closedBall (0 : BoundedRdContinuous 𝕊 Y) k →
      ∀ ⦃y⦄, y ∈ Metric.closedBall (0 : BoundedRdContinuous 𝕊 Y) k →
      A x + B y ∈ Metric.closedBall (0 : BoundedRdContinuous 𝕊 Y) k := by
    intro x hx _ _
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    have hx0 : ‖A x - A 0‖ ≤ γ * ‖x‖ := by
      simpa using norm_mildIntegralOp_sub_le hT hH1 hH2 hs₀ hS hs₀S x 0
    have h0 : ‖A 0‖ ≤ M * C_F0 * (S - s₀) :=
      norm_mildIntegralOp_zero_le hT hH1 hH2 hs₀ hS hs₀S hC_nn hC_bd
    have h1 : ‖w₁‖ ≤ M * ‖y₀‖ := norm_mildOrbitElem_le hT hs₀ hs₀S y₀
    have hγ_nn : 0 ≤ γ := by
      have hH1' := hasH1_iff.mp hH1
      have hH2' := hasH2_iff.mp hH2
      have hs₀_Icc : s₀ ∈ 𝕋.Icc s₀ S := TimeScale.mem_Icc.mpr ⟨le_rfl, hs₀S, hs₀⟩
      have hLF_nn : 0 ≤ supOnIcc 𝕋 L_F s₀ S :=
        (hH1'.2.2.1 s₀ hs₀).trans (le_supOnIcc hH1'.2.1.isRdContinuous hs₀ hS hs₀_Icc)
      have hLH_nn : 0 ≤ supOnIcc 𝕋 L_H s₀ S :=
        (hH2'.2.2.1 s₀ hs₀).trans (le_supOnIcc hH2'.2.1.isRdContinuous hs₀ hS hs₀_Icc)
      positivity
    have hk_mul : M * (‖y₀‖ + C_F0 * (S - s₀)) ≤ k * (1 - γ) := (div_le_iff₀ h1mγ_pos).mp hk
    calc ‖A x + w₁‖ = ‖(A x - A 0) + (A 0 + w₁)‖ := by congr 1; abel
      _ ≤ ‖A x - A 0‖ + (‖A 0‖ + ‖w₁‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ γ * ‖x‖ + (M * C_F0 * (S - s₀) + M * ‖y₀‖) := add_le_add hx0 (add_le_add h0 h1)
      _ ≤ γ * k + M * (‖y₀‖ + C_F0 * (S - s₀)) := by
          linarith [mul_le_mul_of_nonneg_left hx hγ_nn]
      _ ≤ γ * k + k * (1 - γ) := add_le_add le_rfl hk_mul
      _ = k := by ring
  obtain ⟨z, hz_ball, hz_fix⟩ := FixedPoint.krasnoselskiiSumFixedPoint_closedBall hk_nn
    hA_contr continuousOn_const hB_comp hAB_maps
  exact ⟨z, hz_ball, (isMildSolution_iff_fixedPoint hT hH1 hH2 hs₀ hS hs₀S y₀ z).mpr hz_fix⟩

private lemma mildSolution_unique {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {T : TimeScaleSemigroup 𝕋 Y} {M α : ℝ} (hT : T.HasExpStability M α)
    {F : ℝ → Y → Y → Y} {H : ℝ → ℝ → Y → Y} {L_F L_H : ℝ → ℝ} (hH1 : HasH1 𝕋 F L_F)
    (hH2 : HasH2 𝕋 H L_H) {s₀ S : ℝ} (hs₀ : s₀ ∈ 𝕋) (hS : S ∈ 𝕋) (hs₀S : s₀ ≤ S) (y₀ : Y)
    {y₁ y₂ : BoundedRdContinuous (𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)) Y}
    (hy₁ : IsMildSolutionOnInterval T F H (nonempty_Icc_of_le hs₀ hs₀S) y₀ y₁)
    (hy₂ : IsMildSolutionOnInterval T F H (nonempty_Icc_of_le hs₀ hs₀S) y₀ y₂) :
    y₁ = y₂ := by
  let 𝕊 := 𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)
  have hH1' := hasH1_iff.mp hH1
  have hH2' := hasH2_iff.mp hH2
  have hM_nn : 0 ≤ M := le_trans zero_le_one (TimeScaleSemigroup.hasExpStability_iff.mp hT).1
  let g₁ : ℝ → Y := fun t ↦ F t (𝕊.extendZero y₁ t) (innerKernel 𝕋 H s₀ (𝕊.extendZero y₁) t)
  let g₂ : ℝ → Y := fun t ↦ F t (𝕊.extendZero y₂ t) (innerKernel 𝕋 H s₀ (𝕊.extendZero y₂) t)
  obtain ⟨C₁, hC₁⟩ := exists_bound_outerF hH1 hH2 hs₀ hS hs₀S y₁
  obtain ⟨C₂, hC₂⟩ := exists_bound_outerF hH1 hH2 hs₀ hS hs₀S y₂
  have hsm1 := stronglyMeasurable_indicator_outerF hH1 hH2 hs₀ hS hs₀S y₁
  have hsm2 := stronglyMeasurable_indicator_outerF hH1 hH2 hs₀ hS hs₀S y₂
  have hcont1 := continuousOn_semigroup_convolution hT hs₀ hS hsm1 (le_max_right C₁ 0)
    fun t ht ↦ (hC₁ t ht).trans (le_max_left _ _)
  have hcont2 := continuousOn_semigroup_convolution hT hs₀ hS hsm2 (le_max_right C₂ 0)
    fun t ht ↦ (hC₂ t ht).trans (le_max_left _ _)
  let φ : ℝ → ℝ := fun t ↦
    ‖(∫ u in 𝕋.Ico s₀ t, T (t - 𝕋.sigma u) (g₁ u) ∂𝕋.deltaMeasure) -
      ∫ u in 𝕋.Ico s₀ t, T (t - 𝕋.sigma u) (g₂ u) ∂𝕋.deltaMeasure‖
  let d : ℝ → ℝ := fun t ↦ φ (max s₀ (min t S))
  have hclamp_mem : ∀ t ∈ (𝕋 : Set ℝ), max s₀ (min t S) ∈ 𝕋.Icc s₀ S := fun t ht ↦ by
    rcases le_total t s₀ with h1 | h1
    · rw [min_eq_left (h1.trans hs₀S), max_eq_left h1]
      exact TimeScale.mem_Icc.mpr ⟨le_rfl, hs₀S, hs₀⟩
    · rcases le_total t S with h2 | h2
      · rw [min_eq_left h2, max_eq_right h1]; exact TimeScale.mem_Icc.mpr ⟨h1, h2, ht⟩
      · rw [min_eq_right h2, max_eq_right hs₀S]; exact TimeScale.mem_Icc.mpr ⟨hs₀S, le_rfl, hS⟩
  have hd_rd : 𝕋.IsRdContinuous d := continuousOn_isRdContinuous
    ((continuous_norm.comp_continuousOn (hcont1.sub hcont2)).comp
      (continuous_const.max (continuous_id.min continuous_const)).continuousOn hclamp_mem)
  have hLH_rd : 𝕋.IsRdContinuous L_H := hH2'.2.1.isRdContinuous
  have hMLF_rd : 𝕋.IsRdContinuous (fun u ↦ M * L_F u) := hH1'.2.1.isRdContinuous.const_smul M
  have hd_eq : ∀ t ∈ 𝕋.Icc s₀ S, d t = ‖𝕊.extendZero y₁ t - 𝕊.extendZero y₂ t‖ := by
    intro t ht
    have ht' := TimeScale.mem_Icc.mp ht
    have h1 := (isMildSolutionOnInterval_iff.mp hy₁) t ht
    have h2 := (isMildSolutionOnInterval_iff.mp hy₂) t ht
    dsimp only [d, φ, g₁, g₂, innerKernel]
    rw [min_eq_left ht'.2.1, max_eq_right ht'.1, h1, h2, add_sub_add_left_eq_sub]
  have hd_nn : ∀ t ∈ 𝕋.Icc s₀ S, 0 ≤ d t := fun t ht ↦ by rw [hd_eq t ht]; exact norm_nonneg _
  have hineq : ∀ t ∈ 𝕋.Icc s₀ S, d t ≤ 0 + 𝕋.deltaIntegral s₀ t
      (fun u ↦ (M * L_F u) * (d u + 𝕋.deltaIntegral s₀ u (fun τ ↦ L_H τ * d τ))) := by
    intro t ht
    rw [zero_add, hd_eq t ht]
    have ht' := TimeScale.mem_Icc.mp ht
    rw [(isMildSolutionOnInterval_iff.mp hy₁) t ht, (isMildSolutionOnInterval_iff.mp hy₂) t ht,
      add_sub_add_left_eq_sub]
    change ‖(∫ u in 𝕋.Ico s₀ t, T (t - 𝕋.sigma u) (g₁ u) ∂𝕋.deltaMeasure) -
        ∫ u in 𝕋.Ico s₀ t, T (t - 𝕋.sigma u) (g₂ u) ∂𝕋.deltaMeasure‖ ≤ _
    have hi1 := integrableOn_semigroup_comp hT hs₀ ht hsm1 hC₁
    have hi2 := integrableOn_semigroup_comp hT hs₀ ht hsm2 hC₂
    rw [← integral_sub hi1 hi2]
    refine (MeasureTheory.norm_integral_le_integral_norm
      (fun u ↦ T (t - 𝕋.sigma u) (g₁ u) - T (t - 𝕋.sigma u) (g₂ u))
      (μ := 𝕋.deltaMeasure.restrict (𝕋.Ico s₀ t))).trans ?_
    rw [← deltaIntegral_def]
    let K_int : ℝ → ℝ := fun u ↦ 𝕋.signedDeltaIntegral s₀ u (fun τ ↦ L_H τ * d τ)
    have hK_rd : 𝕋.IsRdContinuous K_int := continuousOn_isRdContinuous fun u hu ↦
      (hLH_rd.mul hd_rd).continuousWithinAt_signedDeltaIntegral hs₀ hu
    have hRHS_int : IntegrableOn
        (fun u ↦ (M * L_F u) * (d u + 𝕋.deltaIntegral s₀ u (fun τ ↦ L_H τ * d τ)))
        (𝕋.Ico s₀ t) 𝕋.deltaMeasure := by
      refine ((hMLF_rd.mul (hd_rd.add hK_rd)).integrableOn_deltaMeasure_Ico hs₀
        ht'.2.2).congr_fun (fun u hu ↦ ?_) (𝕋.measurableSet_Ico s₀ t)
      dsimp only [K_int]; rw [signedDeltaIntegral_of_le (mem_Ico.mp hu).1, deltaIntegral_def]
    refine deltaIntegral_mono (hi1.sub hi2).norm hRHS_int fun u hu ↦ ?_
    have hu' := mem_Ico.mp hu
    have hu_Icc : u ∈ 𝕋.Icc s₀ S :=
      TimeScale.mem_Icc.mpr ⟨hu'.1, hu'.2.1.le.trans ht'.2.1, hu'.2.2⟩
    have hsub := sub_mem_nonneg_of_le T ht'.2.2 (sigma_mem hu'.2.2)
      (sigma_le_of_mem_Ico ht'.2.2 hu)
    have hker_le : ‖innerKernel 𝕋 H s₀ (𝕊.extendZero y₁) u -
        innerKernel 𝕋 H s₀ (𝕊.extendZero y₂) u‖ ≤
        𝕋.deltaIntegral s₀ u (fun τ ↦ L_H τ * d τ) := by
      have hk1 := integrableOn_H_comp hH2 hs₀ hS hs₀S hu_Icc y₁
      have hk2 := integrableOn_H_comp hH2 hs₀ hS hs₀S hu_Icc y₂
      rw [innerKernel, innerKernel, ← integral_sub hk1 hk2]
      refine (MeasureTheory.norm_integral_le_integral_norm
        (fun τ ↦ H u τ (𝕊.extendZero y₁ τ) - H u τ (𝕊.extendZero y₂ τ))
        (μ := 𝕋.deltaMeasure.restrict (𝕋.Ico s₀ u))).trans ?_
      rw [← deltaIntegral_def]
      refine deltaIntegral_mono (hk1.sub hk2).norm
        ((hLH_rd.mul hd_rd).integrableOn_deltaMeasure_Ico hs₀ hu'.2.2) fun τ hτ ↦ ?_
      have hτ' := mem_Ico.mp hτ
      have hτ_Icc : τ ∈ 𝕋.Icc s₀ S :=
        TimeScale.mem_Icc.mpr ⟨hτ'.1, hτ'.2.1.le.trans (hu'.2.1.le.trans ht'.2.1), hτ'.2.2⟩
      calc ‖H u τ (𝕊.extendZero y₁ τ) - H u τ (𝕊.extendZero y₂ τ)‖
          ≤ L_H τ * ‖𝕊.extendZero y₁ τ - 𝕊.extendZero y₂ τ‖ := hH2'.2.2.2 u hu'.2.2 τ hτ'.2.2 _ _
        _ = L_H τ * d τ := by rw [hd_eq τ hτ_Icc]
    have hF_lip := hH1'.2.2.2 u hu'.2.2 (𝕊.extendZero y₁ u) (𝕊.extendZero y₂ u)
      (innerKernel 𝕋 H s₀ (𝕊.extendZero y₁) u) (innerKernel 𝕋 H s₀ (𝕊.extendZero y₂) u)
    rw [← (T (t - 𝕋.sigma u)).map_sub]
    calc ‖T (t - 𝕋.sigma u) (g₁ u - g₂ u)‖
        ≤ ‖T (t - 𝕋.sigma u)‖ * ‖g₁ u - g₂ u‖ := (T _).le_opNorm _
      _ ≤ M * (L_F u * (‖𝕊.extendZero y₁ u - 𝕊.extendZero y₂ u‖ +
            ‖innerKernel 𝕋 H s₀ (𝕊.extendZero y₁) u -
              innerKernel 𝕋 H s₀ (𝕊.extendZero y₂) u‖)) :=
          mul_le_mul (T.norm_le_of_hasExpStability hT hsub.1 hsub.2) hF_lip (norm_nonneg _) hM_nn
      _ ≤ M * (L_F u * (d u + 𝕋.deltaIntegral s₀ u (fun τ ↦ L_H τ * d τ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
            (hH1'.2.2.1 u hu'.2.2)) hM_nn
          rw [hd_eq u hu_Icc]; exact add_le_add le_rfl hker_le
      _ = (M * L_F u) * (d u + 𝕋.deltaIntegral s₀ u (fun τ ↦ L_H τ * d τ)) := by ring
  have hzero := gronwall_timeScale_eq_zero hs₀ hS hs₀S hd_rd hLH_rd hMLF_rd hd_nn
    (fun _ _ ↦ le_rfl) (fun _ _ _ _ _ ↦ le_rfl)
    (fun t ht ↦ hH2'.2.2.1 t (mem_Ico.mp ht).2.2)
    (fun t ht ↦ mul_nonneg hM_nn (hH1'.2.2.1 t (mem_Ico.mp ht).2.2)) hineq rfl
  ext s
  have hd0 := hzero s.1 (TimeScale.mem_Icc.mpr (mem_restrictIcc.mp s.2))
  rw [hd_eq s.1 (TimeScale.mem_Icc.mpr (mem_restrictIcc.mp s.2)), extendZero_of_mem _ _ s.2,
    extendZero_of_mem _ _ s.2, norm_sub_eq_zero_iff] at hd0
  exact hd0

/-- **Local existence and uniqueness of mild solutions (sharp form)**: under hypotheses `(H1)–(H4)`,
the nonlinear integro-dynamic initial value problem has a unique mild solution `y ∈ BC_rd([s₀, S]_𝕋,
Y)`. Unlike the literal ball radius stated in `main.tex`, existence holds on `[s₀, S]_𝕋` without
assuming a global `sup {‖F(s, 0, z)‖} < ∞` bound, because `t ↦ F(t, 0, ∫_{s₀}^t H(t, τ, 0) Δτ)`
is already `rd`-continuous and hence bounded on `[s₀, S]_𝕋`. -/
theorem thm_3_1_sharp {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {T : TimeScaleSemigroup 𝕋 Y} {M α : ℝ} (hT : T.HasExpStability M α)
    {F : ℝ → Y → Y → Y} {H : ℝ → ℝ → Y → Y} {L_F L_H : ℝ → ℝ} (hH1 : HasH1 𝕋 F L_F)
    (hH2 : HasH2 𝕋 H L_H) {s₀ S : ℝ} (hs₀ : s₀ ∈ 𝕋) (hS : S ∈ 𝕋) (hs₀S : s₀ ≤ S)
    (hH4 : HasH4 𝕋 M s₀ S L_F L_H) (y₀ : Y) :
    ∃! y : BoundedRdContinuous (𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)) Y,
      IsMildSolutionOnInterval T F H (nonempty_Icc_of_le hs₀ hs₀S) y₀ y := by
  let 𝕊 := 𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)
  have hs₀_mem : s₀ ∈ 𝕊 := (mem_restrictIcc).mpr ⟨le_rfl, hs₀S, hs₀⟩
  have hS_mem : S ∈ 𝕊 := (mem_restrictIcc).mpr ⟨hs₀S, le_rfl, hS⟩
  have hrd0 : 𝕊.IsRdContinuous (fun t ↦ F t 0 (innerKernel 𝕋 H s₀ 0 t)) := by
    simpa only [extendZero_zero_eq, Pi.zero_apply] using
      isRdContinuous_outerF hH1 hH2 hs₀ hS hs₀S 0
  obtain ⟨C0, hC0⟩ := hrd0.exists_bound_on_Icc hs₀_mem hS_mem
  have hC0_bd : ∀ t ∈ 𝕋.Icc s₀ S, ‖F t 0 (innerKernel 𝕋 H s₀ 0 t)‖ ≤ max C0 0 := fun t ht ↦
    (hC0 t (by simpa only [𝕊, restrictIcc_Icc_eq] using ht)).trans (le_max_left _ _)
  obtain ⟨y, -, hy⟩ := exists_mildSolution_closedBall_of_bound hT hH1 hH2 hs₀ hS hs₀S hH4 y₀
    (le_max_right _ _) hC0_bd le_rfl
  exact ⟨y, hy, fun y' hy' ↦ mildSolution_unique hT hH1 hH2 hs₀ hS hs₀S y₀ hy' hy⟩

/-- **Local existence and uniqueness inside the sharp `M_F`-ball**: when `F(·, 0, ·)` is bounded on
`𝕋.Icc s₀ S` (`IsF0BoundedOn`), the unique mild solution lies in `closedBall 0 k` for every `k` at
least the sharp Krasnosel'skii radius `M (‖y₀‖ + supF0On (𝕋.Icc s₀ S) F * (S - s₀)) / (1 - γ)`. -/
theorem thm_3_1_sharp_of_isF0BoundedOn {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {T : TimeScaleSemigroup 𝕋 Y} {M α : ℝ}
    (hT : T.HasExpStability M α) {F : ℝ → Y → Y → Y} {H : ℝ → ℝ → Y → Y} {L_F L_H : ℝ → ℝ}
    (hH1 : HasH1 𝕋 F L_F) (hH2 : HasH2 𝕋 H L_H) {s₀ S : ℝ} (hs₀ : s₀ ∈ 𝕋) (hS : S ∈ 𝕋)
    (hs₀S : s₀ ≤ S) (hH4 : HasH4 𝕋 M s₀ S L_F L_H) (hbdd : IsF0BoundedOn (𝕋.Icc s₀ S) F)
    (y₀ : Y) {k : ℝ}
    (hk : M * (‖y₀‖ + supF0On (𝕋.Icc s₀ S) F * (S - s₀)) /
      (1 - M * (S - s₀) * supOnIcc 𝕋 L_F s₀ S * (1 + supOnIcc 𝕋 L_H s₀ S * (S - s₀))) ≤ k) :
    ∃! y : BoundedRdContinuous (𝕋.restrictIcc s₀ S (nonempty_Icc_of_le hs₀ hs₀S)) Y,
      y ∈ Metric.closedBall 0 k ∧
        IsMildSolutionOnInterval T F H (nonempty_Icc_of_le hs₀ hs₀S) y₀ y := by
  have hC_nn : 0 ≤ supF0On (𝕋.Icc s₀ S) F :=
    supF0On_nonneg (nonempty_Icc_of_le hs₀ hs₀S) F
  have hC_bd : ∀ t ∈ 𝕋.Icc s₀ S,
      ‖F t 0 (innerKernel 𝕋 H s₀ 0 t)‖ ≤ supF0On (𝕋.Icc s₀ S) F :=
    fun t ht ↦ norm_F0_le_supF0On hbdd ht _
  obtain ⟨y, hy_ball, hy_sol⟩ := exists_mildSolution_closedBall_of_bound hT hH1 hH2 hs₀ hS hs₀S
    hH4 y₀ hC_nn hC_bd hk
  exact ⟨y, ⟨hy_ball, hy_sol⟩, fun y' hy' ↦
    mildSolution_unique hT hH1 hH2 hs₀ hS hs₀S y₀ hy'.2 hy_sol⟩

/-- **Counterexample to the literal ball radius `k = 2 M (‖y₀‖ + M_F)`**: on `𝕋 = TimeScale.real`
with `Y = ℝ`, `T(t) = e^{-(3 / 8) t}`, `F(t, x, z) = 1 + (3 / 8) x`, `H = 0`, `s₀ = 0`, `S = 5 / 2`,
and `y₀ = 0`, hypotheses `(H1)–(H4)` and `M_F = 1 < ∞` all hold (with contraction constant
`γ = 15 / 16 < 1`). Yet for the literal radius `k_lit = 2 M (‖y₀‖ + M_F) = 2`, the Krasnosel'skii
operator maps `y ≡ 2 ∈ closedBall 0 k_lit` outside `closedBall 0 k_lit`, and the unique mild
solution `y(s) = s` leaves `closedBall 0 k_lit`, whereas the sharp radius `k_sharp = 40` contains
it. -/
theorem thm_3_1_radius_counterexample :
    ∃ (T : TimeScaleSemigroup TimeScale.real ℝ) (M α : ℝ)
      (F : ℝ → ℝ → ℝ → ℝ) (H : ℝ → ℝ → ℝ → ℝ) (L_F L_H : ℝ → ℝ)
      (s₀ S y₀ : ℝ) (hs₀ : s₀ ∈ TimeScale.real) (hs₀S : s₀ ≤ S),
      S ∈ TimeScale.real ∧
      T.HasExpStability M α ∧
      HasH1 TimeScale.real F L_F ∧
      HasH2 TimeScale.real H L_H ∧
      HasH4 TimeScale.real M s₀ S L_F L_H ∧
      IsF0BoundedOn (TimeScale.real.Icc s₀ S) F ∧
      (let hne := nonempty_Icc_of_le hs₀ hs₀S
       let 𝕊 := TimeScale.real.restrictIcc s₀ S hne
       let k_lit := 2 * M * (‖y₀‖ + supF0On (TimeScale.real.Icc s₀ S) F)
       let γ := M * (S - s₀) * supOnIcc TimeScale.real L_F s₀ S *
         (1 + supOnIcc TimeScale.real L_H s₀ S * (S - s₀))
       let k_sharp := M * (‖y₀‖ + supF0On (TimeScale.real.Icc s₀ S) F * (S - s₀)) / (1 - γ)
       (∃ y ∈ Metric.closedBall (0 : BoundedRdContinuous 𝕊 ℝ) k_lit,
         k_lit < ‖T (S - s₀) y₀ + ∫ t in TimeScale.real.Ico s₀ S,
           T (S - TimeScale.real.sigma t) (F t (𝕊.extendZero y t)
             (∫ τ in TimeScale.real.Ico s₀ t, H t τ (𝕊.extendZero y τ)
               ∂TimeScale.real.deltaMeasure))
           ∂TimeScale.real.deltaMeasure‖) ∧
       (∀ y ∈ Metric.closedBall (0 : BoundedRdContinuous 𝕊 ℝ) k_lit,
         ¬ IsMildSolutionOnInterval T F H hne y₀ y) ∧
       (∃! y : BoundedRdContinuous 𝕊 ℝ,
         y ∈ Metric.closedBall 0 k_sharp ∧ IsMildSolutionOnInterval T F H hne y₀ y)) := by
  let T : TimeScaleSemigroup TimeScale.real ℝ :=
    TimeScaleSemigroup.expShiftRealSemigroup ℝ (3 / 8)
  let M : ℝ := 1
  let α : ℝ := 3 / 8
  let F : ℝ → ℝ → ℝ → ℝ := fun _ x _ ↦ 1 + (3 / 8 : ℝ) * x
  let H : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
  let L_F : ℝ → ℝ := fun _ ↦ 3 / 8
  let L_H : ℝ → ℝ := fun _ ↦ 0
  let s₀ : ℝ := 0
  let S : ℝ := 5 / 2
  let y₀ : ℝ := 0
  have hs₀ : s₀ ∈ TimeScale.real := mem_real 0
  have hS : S ∈ TimeScale.real := mem_real (5 / 2)
  have hs₀S : s₀ ≤ S := by norm_num
  have hT : T.HasExpStability M α :=
    TimeScaleSemigroup.expShiftRealSemigroup_hasExpStability ℝ (by norm_num)
  have hH1 : HasH1 TimeScale.real F L_F := by
    rw [hasH1_iff]
    refine ⟨?_, TimeScale.isPosRegressive_const_nonneg TimeScale.real (by norm_num),
      fun _ _ ↦ by norm_num, fun s _ x₁ x₂ y₁ y₂ ↦ ?_⟩
    · rw [isRdContinuous3_iff]
      refine ⟨fun _ _ ↦ by fun_prop, fun x y ↦ continuousOn_isRdContinuous continuousOn_const⟩
    · rw [show F s x₁ y₁ - F s x₂ y₂ = (3 / 8 : ℝ) * (x₁ - x₂) by simp only [F]; ring,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num)
  have hH2 : HasH2 TimeScale.real H L_H := by
    rw [hasH2_iff]
    refine ⟨?_, TimeScale.isPosRegressive_const_nonneg TimeScale.real le_rfl,
      fun _ _ ↦ le_rfl, fun _ _ _ _ _ _ ↦ by simp [H, L_H]⟩
    rw [isRdContinuous2_3_iff]
    refine ⟨fun _ _ _ _ ↦ continuous_const,
      fun _ ↦ continuous_isRdContinuous2 TimeScale.real continuous_const⟩
  have hLF_sup : supOnIcc TimeScale.real L_F s₀ S = 3 / 8 := by
    have himg : L_F '' TimeScale.real.Icc s₀ S = {3 / 8} := by
      ext r
      simp only [Set.mem_image, TimeScale.mem_Icc, mem_real, and_true, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨0, ⟨le_rfl, hs₀S⟩, hr.symm⟩⟩
    rw [supOnIcc_def, himg, csSup_singleton]
  have hLH_sup : supOnIcc TimeScale.real L_H s₀ S = 0 := by
    have himg : L_H '' TimeScale.real.Icc s₀ S = {0} := by
      ext r
      simp only [Set.mem_image, TimeScale.mem_Icc, mem_real, and_true, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨0, ⟨le_rfl, hs₀S⟩, hr.symm⟩⟩
    rw [supOnIcc_def, himg, csSup_singleton]
  have hH4 : HasH4 TimeScale.real M s₀ S L_F L_H := by
    rw [hasH4_iff, hLF_sup, hLH_sup]; norm_num [M, s₀, S]
  have hbdd : IsF0BoundedOn (TimeScale.real.Icc s₀ S) F := by
    rw [isF0BoundedOn_iff]; exact ⟨1, by rintro _ ⟨s, _, z, rfl⟩; simp [F]⟩
  have hsupF0 : supF0On (TimeScale.real.Icc s₀ S) F = 1 := by
    rw [supF0On_def]
    have hset : {r : ℝ | ∃ s ∈ TimeScale.real.Icc s₀ S, ∃ z : ℝ, r = ‖F s 0 z‖} = {1} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨?_, fun hr ↦ ⟨0, TimeScale.mem_Icc.mpr ⟨le_rfl, hs₀S, hs₀⟩, 0, by simp [F, hr]⟩⟩
      rintro ⟨s, _, z, rfl⟩; simp [F]
    rw [hset, csSup_singleton]
  have hk_lit : 2 * M * (‖y₀‖ + supF0On (TimeScale.real.Icc s₀ S) F) = 2 := by
    rw [hsupF0]; norm_num [M, y₀]
  have hk_sharp :
      M * (‖y₀‖ + supF0On (TimeScale.real.Icc s₀ S) F * (S - s₀)) /
        (1 - M * (S - s₀) * supOnIcc TimeScale.real L_F s₀ S *
          (1 + supOnIcc TimeScale.real L_H s₀ S * (S - s₀))) = 40 := by
    rw [hsupF0, hLF_sup, hLH_sup]; norm_num [M, y₀, s₀, S]
  let hne := nonempty_Icc_of_le hs₀ hs₀S
  let 𝕊 := TimeScale.real.restrictIcc s₀ S hne
  refine ⟨T, M, α, F, H, L_F, L_H, s₀, S, y₀, hs₀, hs₀S, hS, hT, hH1, hH2, hH4, hbdd, ?_, ?_, ?_⟩
  · rw [hk_lit]
    let y_const : BoundedRdContinuous 𝕊 ℝ :=
      ⟨fun _ ↦ 2,
        (by
          have hc : ContinuousOn (fun _ : ℝ ↦ (2 : ℝ)) (𝕊 : Set ℝ) := continuousOn_const
          refine (continuousOn_isRdContinuous hc).congr_carrier fun t ht ↦ ?_
          rw [extendZero_of_mem _ _ ht]),
        ⟨2, fun _ ↦ by norm_num⟩⟩
    have hy_ball : y_const ∈ Metric.closedBall (0 : BoundedRdContinuous 𝕊 ℝ) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact BoundedRdContinuous.norm_le_of_forall_apply_le fun _ ↦ by
        change ‖(2 : ℝ)‖ ≤ 2; norm_num
    refine ⟨y_const, hy_ball, ?_⟩
    have hIco_eq : TimeScale.real.Ico s₀ S = Set.Ico s₀ S := by
      rw [TimeScale.Ico_def]; ext x; simp
    have hval_eval : (T (S - s₀) y₀ + ∫ t in TimeScale.real.Ico s₀ S,
        T (S - TimeScale.real.sigma t) (F t (𝕊.extendZero y_const t)
          (∫ τ in TimeScale.real.Ico s₀ t, H t τ (𝕊.extendZero y_const τ)
            ∂TimeScale.real.deltaMeasure)) ∂TimeScale.real.deltaMeasure) =
        (14 / 3 : ℝ) * (1 - Real.exp (-(15 / 16 : ℝ))) := by
      rw [show T (S - s₀) y₀ = 0 by simp [y₀], zero_add, TimeScale.deltaMeasure_real, hIco_eq]
      have hcongr : Set.EqOn
          (fun t ↦ T (S - TimeScale.real.sigma t) (F t (𝕊.extendZero y_const t)
            (∫ τ in TimeScale.real.Ico s₀ t, H t τ (𝕊.extendZero y_const τ) ∂volume)))
          (fun t ↦ (7 / 4 : ℝ) * Real.exp ((3 / 8 : ℝ) * (t - 5 / 2))) (Set.Ico s₀ S) := by
        intro t ht; dsimp only
        have ht_mem : t ∈ 𝕊 := (mem_restrictIcc).mpr ⟨ht.1, ht.2.le, mem_real t⟩
        have hy_val : y_const ⟨t, ht_mem⟩ = 2 := rfl
        have hH0 : (∫ τ in TimeScale.real.Ico s₀ t, H t τ (𝕊.extendZero y_const τ) ∂volume) =
            0 := by simp [H]
        rw [TimeScale.real_sigma, extendZero_of_mem _ _ ht_mem, hy_val, hH0,
          show T (S - t) = TimeScaleSemigroup.expShiftRealSemigroup ℝ (3 / 8) (S - t) from rfl,
          TimeScaleSemigroup.expShiftRealSemigroup_apply_of_nonneg ℝ (3 / 8)
            (sub_nonneg.mpr ht.2.le)]
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, F]
        rw [show Real.exp (-((3 / 8 : ℝ) * (S - t))) =
          Real.exp ((3 / 8 : ℝ) * (t - 5 / 2)) by congr 1; simp only [S]; ring]
        ring
      let Φ : ℝ → ℝ := fun t ↦ (14 / 3 : ℝ) * Real.exp ((3 / 8 : ℝ) * (t - 5 / 2))
      have hderiv : ∀ t ∈ Set.uIcc s₀ S,
          HasDerivAt Φ ((7 / 4 : ℝ) * Real.exp ((3 / 8 : ℝ) * (t - 5 / 2))) t := fun t _ ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ (3 / 8 : ℝ) * (x - 5 / 2)) (3 / 8 : ℝ) t :=
          (((hasDerivAt_id t).sub_const (5 / 2 : ℝ)).const_mul (3 / 8 : ℝ)).congr_deriv (by ring)
        exact (((Real.hasDerivAt_exp _).comp t hlin).const_mul (14 / 3 : ℝ)).congr_deriv (by ring)
      have hint : IntervalIntegrable
          (fun t ↦ (7 / 4 : ℝ) * Real.exp ((3 / 8 : ℝ) * (t - 5 / 2))) volume s₀ S :=
        (by fun_prop : Continuous fun t ↦
          (7 / 4 : ℝ) * Real.exp ((3 / 8 : ℝ) * (t - 5 / 2))).intervalIntegrable s₀ S
      rw [setIntegral_congr_fun measurableSet_Ico hcongr,
        MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs₀S,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp only [Φ, s₀, S]; norm_num [Real.exp_zero]; ring
    rw [hval_eval]
    have h1 : (15 / 16 : ℝ) + 1 ≤ Real.exp (15 / 16 : ℝ) := Real.add_one_le_exp (15 / 16 : ℝ)
    have hexp_le : Real.exp (-(15 / 16 : ℝ)) ≤ 16 / 31 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    exact (by linarith : (2 : ℝ) < (14 / 3 : ℝ) * (1 - Real.exp (-(15 / 16 : ℝ)))).trans_le
      (le_abs_self _)
  · intro y hy_ball hy_sol
    let y_sol : BoundedRdContinuous 𝕊 ℝ :=
      ⟨fun s ↦ s.1,
        (by
          have hc : ContinuousOn (fun t : ℝ ↦ t) (𝕊 : Set ℝ) := continuousOn_id
          refine (continuousOn_isRdContinuous hc).congr_carrier fun t ht ↦ ?_
          rw [extendZero_of_mem _ _ ht]),
        ⟨5 / 2, fun s ↦ by
          have hs' := mem_restrictIcc.mp s.2
          rw [Real.norm_eq_abs, abs_of_nonneg hs'.1]; exact hs'.2.1⟩⟩
    have hy_sol_mild : IsMildSolutionOnInterval T F H hne y₀ y_sol := by
      rw [isMildSolutionOnInterval_iff]
      intro s hs
      have hs' := TimeScale.mem_Icc.mp hs
      have hs_mem : s ∈ 𝕊 := (mem_restrictIcc).mpr hs'
      rw [extendZero_of_mem _ _ hs_mem, show T (s - s₀) y₀ = 0 by simp [y₀], zero_add,
        TimeScale.deltaMeasure_real]
      have hIco_s : TimeScale.real.Ico s₀ s = Set.Ico s₀ s := by
        rw [TimeScale.Ico_def]; ext x; simp
      have hcongr : Set.EqOn
          (fun t ↦ T (s - TimeScale.real.sigma t) (F t (𝕊.extendZero y_sol t)
            (∫ τ in TimeScale.real.Ico s₀ t, H t τ (𝕊.extendZero y_sol τ) ∂volume)))
          (fun t ↦ Real.exp ((3 / 8 : ℝ) * (t - s)) * (1 + (3 / 8 : ℝ) * t)) (Set.Ico s₀ s) := by
        intro t ht; dsimp only
        have ht_mem : t ∈ 𝕊 := (mem_restrictIcc).mpr ⟨ht.1, ht.2.le.trans hs'.2.1, mem_real t⟩
        have hy_val : y_sol ⟨t, ht_mem⟩ = t := rfl
        have hH0 : (∫ τ in TimeScale.real.Ico s₀ t, H t τ (𝕊.extendZero y_sol τ) ∂volume) =
            0 := by simp [H]
        rw [TimeScale.real_sigma, extendZero_of_mem _ _ ht_mem, hy_val, hH0,
          show T (s - t) = TimeScaleSemigroup.expShiftRealSemigroup ℝ (3 / 8) (s - t) from rfl,
          TimeScaleSemigroup.expShiftRealSemigroup_apply_of_nonneg ℝ (3 / 8)
            (sub_nonneg.mpr ht.2.le)]
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, F]
        rw [show Real.exp (-((3 / 8 : ℝ) * (s - t))) = Real.exp ((3 / 8 : ℝ) * (t - s)) by
          congr 1; ring]
      let Φ : ℝ → ℝ := fun t ↦ t * Real.exp ((3 / 8 : ℝ) * (t - s))
      have hderiv : ∀ t ∈ Set.uIcc s₀ s,
          HasDerivAt Φ (Real.exp ((3 / 8 : ℝ) * (t - s)) * (1 + (3 / 8 : ℝ) * t)) t := fun t _ ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ (3 / 8 : ℝ) * (x - s)) (3 / 8 : ℝ) t :=
          (((hasDerivAt_id t).sub_const s).const_mul (3 / 8 : ℝ)).congr_deriv (by ring)
        exact ((hasDerivAt_id t).mul ((Real.hasDerivAt_exp _).comp t hlin)).congr_deriv
          (by dsimp; ring)
      have hint : IntervalIntegrable
          (fun t ↦ Real.exp ((3 / 8 : ℝ) * (t - s)) * (1 + (3 / 8 : ℝ) * t)) volume s₀ s :=
        (by fun_prop : Continuous fun t ↦
          Real.exp ((3 / 8 : ℝ) * (t - s)) * (1 + (3 / 8 : ℝ) * t)).intervalIntegrable s₀ s
      rw [hIco_s, setIntegral_congr_fun measurableSet_Ico hcongr,
        MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs'.1,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      change s = _
      simp only [Φ, s₀]
      norm_num
    have hy_eq : y = y_sol := mildSolution_unique hT hH1 hH2 hs₀ hS hs₀S y₀ hy_sol hy_sol_mild
    rw [Metric.mem_closedBall, dist_zero_right, hy_eq, hk_lit] at hy_ball
    have hS_mem : S ∈ 𝕊 := (mem_restrictIcc).mpr ⟨hs₀S, le_rfl, hS⟩
    have hnorm_S := (BoundedRdContinuous.norm_apply_le_norm y_sol ⟨S, hS_mem⟩).trans hy_ball
    change ‖S‖ ≤ 2 at hnorm_S
    rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num [S])] at hnorm_S
    norm_num [S] at hnorm_S
  · rw [hk_sharp]
    exact thm_3_1_sharp_of_isF0BoundedOn hT hH1 hH2 hs₀ hS hs₀S hH4 hbdd y₀ (by rw [hk_sharp])

end LocalExistenceAndUniqueness

end Papers.arxiv_2404_11616
