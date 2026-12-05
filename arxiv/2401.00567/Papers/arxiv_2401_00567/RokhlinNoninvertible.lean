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

public import Papers.arxiv_2401_00567.Defs
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import PaperLib.Dynamics.Ergodic.RokhlinAlpern.Basic

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.MeasuredSets
import PaperLib.Dynamics.Ergodic.BilateralExtension

/-!
# Non-Invertible Rokhlin Towers, Rokhlin Series, and A.E. Divergence (`arXiv:2401.00567`, §2)

Formalizes the non-invertible Rokhlin tower lemma via Rokhlin's bilateral natural extension, the
generic Rokhlin series machinery `rokhlinSeries`, and the Section 2 a.e.-divergence results for
general ergodic aperiodic measure-preserving systems on standard Borel probability spaces.

## Main declarations

- `exists_noninvertible_rokhlin_tower`: non-invertible Rokhlin tower lemma for ergodic aperiodic
  measure-preserving transformations on standard Borel probability spaces.
- `rokhlinTerm`, `rokhlinSeries`, `rokhlin_tower_sequence`, `rokhlinSeries_ae_gt`: Rokhlin tower
  series construction and quantitative a.e. hitting bounds.
- `exists_integrable_rpow_limsup_infinite`: $0 \le h \in L^1(\mu)$ with
  $\limsup_{n \to \infty} n^{-r} h(\theta^n x) = \infty$ a.e. for all $0 < r < 1$.
- `exists_coboundary_cesaroAvg_not_ae_convergent`: coboundary $f \in (I - T)L^r(\mu)$ whose
  Cesàro averages fail to converge a.e.

## Source correspondence

`arXiv:2401.00567`, Section 2:
- `exists_noninvertible_rokhlin_tower`: non-invertible Rokhlin lemma (Avila–Candela 2016 /
  Halmos–Shepp).
- `exists_integrable_rpow_limsup_infinite`: `Proposition \ref{conze2}`.
- `exists_coboundary_cesaroAvg_not_ae_convergent`: `Proposition \ref{No-ae}`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology symmDiff

namespace Papers.arxiv_2401_00567

section SharedHelpers

/-- If `u n` frequently exceeds every finite `M : ℝ≥0`, then `limsup u = ⊤`. -/
theorem limsup_eq_top_of_frequently_gt {u : ℕ → ℝ≥0∞}
    (h : ∀ M : ℝ≥0, ∃ᶠ n in atTop, (M : ℝ≥0∞) < u n) : Filter.limsup u atTop = ⊤ := by
  by_contra hne
  obtain ⟨M, hM⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_top_iff_ne_top.mpr hne)
  obtain ⟨_, hgt1, hgt2⟩ :=
    ((h M).and_eventually (Filter.eventually_lt_of_limsup_lt hM.1)).exists
  exact hgt1.not_ge hgt2.le

/-- If every `u n < ⊤` and `⨆ n, u n = ⊤`, then `limsup u = ⊤`. -/
theorem limsup_eq_top_of_iSup_eq_top {u : ℕ → ℝ≥0∞}
    (hfin : ∀ n, u n < ⊤) (hsup : ⨆ n : ℕ, u n = ⊤) : Filter.limsup u atTop = ⊤ := by
  refine limsup_eq_top_of_frequently_gt fun M ↦ Filter.frequently_atTop.mpr fun N ↦ ?_
  by_contra! hall
  have hfinS : (Finset.range (N + 1)).sup u < ⊤ :=
    (Finset.sup_lt_iff ENNReal.coe_lt_top).mpr fun n _ ↦ hfin n
  have hle : ⨆ n : ℕ, u n ≤ max ((Finset.range (N + 1)).sup u) (M : ℝ≥0∞) := by
    refine iSup_le fun n ↦ ?_
    by_cases hnN : n ≤ N
    · exact (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hnN))).trans (le_max_left _ _)
    · exact (hall n (by omega)).trans (le_max_right _ _)
  rw [hsup] at hle; exact not_lt_of_ge hle (max_lt hfinS ENNReal.coe_lt_top)

/-- Linearity of pointwise Cesàro averages with respect to subtraction. -/
theorem cesaroAvg_sub {X : Type*} (θ : X → X) (n : ℕ) (g₁ g₂ : X → ℝ) (x : X) :
    cesaroAvg θ n (g₁ - g₂) x = cesaroAvg θ n g₁ x - cesaroAvg θ n g₂ x := by
  simp only [cesaroAvg_apply, koopman_iterate_apply, Pi.sub_apply, Finset.sum_sub_distrib,
    smul_eq_mul, mul_sub]

/-- Summability of `((n + 1 : ℝ) ^ (-2 : ℝ))`. -/
theorem summable_inv_sq_succ : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ (-2 : ℝ))) := by
  refine ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).comp_injective
    Nat.succ_injective).congr fun n ↦ ?_
  simp [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ))]

/-- Bound `∑' n : ℕ, ((n + 1 : ℝ) ^ (-2 : ℝ)) ≤ 2`. -/
theorem tsum_inv_sq_succ_le_two : ∑' n : ℕ, ((n + 1 : ℝ) ^ (-2 : ℝ)) ≤ 2 := by
  have htele : HasSum (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ - ((n + 2 : ℝ)⁻¹))) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun n ↦ sub_nonneg.mpr
      (inv_anti₀ (by positivity) (by linarith))]
    have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n + 1 : ℝ)⁻¹ - ((n + 2 : ℝ)⁻¹)) =
        1 - ((N + 1 : ℝ)⁻¹) := fun N ↦ by
      have h1 := Finset.sum_range_sub' (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹)) N
      rw [show (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹) - (((k + 1 : ℕ) : ℝ) + 1)⁻¹) =
        fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹ - ((k + 2 : ℝ)⁻¹)) by ext k; push_cast; ring] at h1
      simpa using h1
    simp_rw [hsum]
    simpa using (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)) :
      Tendsto (fun N : ℕ ↦ (1 : ℝ) - ((N + 1 : ℝ)⁻¹)) atTop (nhds (1 - 0)))
  have hdom : Summable (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else ((n : ℝ)⁻¹ - ((n + 1 : ℝ)⁻¹))) := by
    rw [← summable_nat_add_iff 1]
    exact htele.summable.congr fun n ↦ by
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
  have hle : ∀ n : ℕ, ((n + 1 : ℝ) ^ (-2 : ℝ)) ≤
      if n = 0 then (1 : ℝ) else ((n : ℝ)⁻¹ - ((n + 1 : ℝ)⁻¹)) := fun n ↦ by
    cases n with
    | zero => norm_num
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring, Real.rpow_neg hm2.le,
        show ((m : ℝ) + 2) ^ (2 : ℝ) = ((m : ℝ) + 2) * ((m : ℝ) + 2) by norm_cast; ring,
        inv_sub_inv hm1.ne' hm2.ne', show ((m : ℝ) + 2) - ((m : ℝ) + 1) = 1 by ring, one_div]
      exact inv_anti₀ (by positivity) (by nlinarith)
  calc ∑' n : ℕ, ((n + 1 : ℝ) ^ (-2 : ℝ))
      ≤ ∑' n : ℕ, (if n = 0 then (1 : ℝ) else ((n : ℝ)⁻¹ - ((n + 1 : ℝ)⁻¹))) :=
        summable_inv_sq_succ.tsum_le_tsum hle hdom
    _ = 1 + ∑' n : ℕ, ((n + 1 : ℝ)⁻¹ - ((n + 2 : ℝ)⁻¹)) := by
        rw [hdom.tsum_eq_zero_add]; simp only [↓reduceIte, Nat.succ_ne_zero, Nat.cast_add,
          Nat.cast_one]
        rw [show (fun b : ℕ ↦ ((b : ℝ) + 1)⁻¹ - ((b : ℝ) + 1 + 1)⁻¹) =
          fun b : ℕ ↦ ((b + 1 : ℝ)⁻¹ - ((b + 2 : ℝ)⁻¹)) by ext b; ring]
    _ = 2 := by rw [htele.tsum_eq]; norm_num

/-- Monotone-convergence integrability for a series of nonnegative integrable functions. -/
theorem integrable_tsum_of_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} (hf_meas : ∀ n, Measurable (f n))
    (hf_nn : ∀ n x, 0 ≤ f n x) (hf_int : ∀ n, Integrable (f n) μ)
    (hsum : Summable (fun n ↦ ∫ x, f n x ∂μ)) :
    Integrable (fun x ↦ ∑' n : ℕ, f n x) μ ∧
      ∀ᵐ x ∂μ, (∑' n : ℕ, ENNReal.ofReal (f n x)) < ⊤ := by
  have hsum_lint : ∫⁻ x, (∑' n : ℕ, ENNReal.ofReal (f n x)) ∂μ < ⊤ := by
    rw [lintegral_tsum fun n ↦ (hf_meas n).ennreal_ofReal.aemeasurable]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hf_int _) (ae_of_all _ (hf_nn _))]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg (hf_nn n)) hsum]
    exact ENNReal.ofReal_lt_top
  have hae_fin := ae_lt_top (Measurable.tsum fun n ↦ (hf_meas n).ennreal_ofReal) hsum_lint.ne
  refine ⟨(integrable_toReal_of_lintegral_ne_top
    (Measurable.tsum fun n ↦ (hf_meas n).ennreal_ofReal).aemeasurable hsum_lint.ne).congr ?_,
    hae_fin⟩
  filter_upwards [hae_fin] with x _
  rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
  exact tsum_congr fun n ↦ ENNReal.toReal_ofReal (hf_nn n x)

/-- Exponential growth `exp t * t ^ (-2 : ℝ) → ∞` as `t → ∞`. -/
theorem tendsto_exp_mul_rpow_neg_two :
    Tendsto (fun t : ℝ ↦ Real.exp t * t ^ (-2 : ℝ)) atTop atTop := by
  have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have hpos : ∀ᶠ t : ℝ in atTop, 0 < t ^ 2 * Real.exp (-t) :=
    (eventually_gt_atTop 0).mono fun t ht ↦ mul_pos (pow_pos ht 2) (Real.exp_pos _)
  refine (Tendsto.inv_tendsto_nhdsGT_zero
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 hpos)).congr'
    ((eventually_gt_atTop 0).mono fun t ht ↦ ?_)
  dsimp only [Pi.inv_apply]
  rw [mul_inv, ← Real.exp_neg, neg_neg, mul_comm, Real.rpow_neg ht.le, Real.rpow_two]

/-- Exponential growth `(n + 1) ^ (-2 : ℝ) * (2 ^ (n + 1)) ^ s → ∞` for `s > 0`. -/
theorem tendsto_two_pow_rpow_sub_inv_sq {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) ^ (-2 : ℝ)) * (((2 ^ (n + 1) : ℕ) : ℝ) ^ s)) atTop atTop := by
  set c : ℝ := s * Real.log 2
  have hc : 0 < c := mul_pos hs (Real.log_pos one_lt_two)
  refine ((tendsto_exp_mul_rpow_neg_two.comp ((tendsto_natCast_atTop_atTop.comp
    (tendsto_add_atTop_nat 1)).atTop_mul_const hc)).const_mul_atTop
    (by positivity : 0 < c ^ (2 : ℝ))).congr' (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Real.mul_rpow (by positivity) hc.le, Real.rpow_neg hc.le,
    Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul zero_le_two,
    Real.rpow_def_of_pos zero_lt_two, Nat.cast_add, Nat.cast_one, Real.rpow_two,
    show Real.log 2 * (((n : ℝ) + 1) * s) = ((n : ℝ) + 1) * c by dsimp only [c]; ring]
  field_simp

end SharedHelpers

section NoninvertibleRokhlin

private def bilateralCylSet {X : Type*} [MeasurableSpace X] (θ : X → X) :
    Set (Set (MeasureTheory.BilateralExtension θ)) :=
  {E | ∃ (m : ℤ) (s : Set X), MeasurableSet s ∧ E = MeasureTheory.bilateralProj θ m ⁻¹' s}

private lemma isSetRing_bilateralCylSet {X : Type*} [MeasurableSpace X] {θ : X → X}
    (hθ : Measurable θ) : IsSetRing (bilateralCylSet θ) where
  empty_mem := ⟨0, ∅, MeasurableSet.empty, rfl⟩
  union_mem := by
    rintro _ _ ⟨m₁, s₁, hs₁, rfl⟩ ⟨m₂, s₂, hs₂, rfl⟩
    let j : ℤ := min m₁ m₂
    refine ⟨j, (θ^[(m₁ - j).toNat] ⁻¹' s₁) ∪ (θ^[(m₂ - j).toNat] ⁻¹' s₂),
      (hθ.iterate _ hs₁).union (hθ.iterate _ hs₂), ?_⟩
    ext x; simp only [Set.mem_union, Set.mem_preimage]
    rw [← MeasureTheory.bilateralProj_eq_iterate_of_le (min_le_left m₁ m₂) x,
      ← MeasureTheory.bilateralProj_eq_iterate_of_le (min_le_right m₁ m₂) x]
  sdiff_mem := by
    rintro _ _ ⟨m₁, s₁, hs₁, rfl⟩ ⟨m₂, s₂, hs₂, rfl⟩
    let j : ℤ := min m₁ m₂
    refine ⟨j, (θ^[(m₁ - j).toNat] ⁻¹' s₁) \ (θ^[(m₂ - j).toNat] ⁻¹' s₂),
      (hθ.iterate _ hs₁).diff (hθ.iterate _ hs₂), ?_⟩
    ext x; simp only [Set.mem_sdiff, Set.mem_preimage]
    rw [← MeasureTheory.bilateralProj_eq_iterate_of_le (min_le_left m₁ m₂) x,
      ← MeasureTheory.bilateralProj_eq_iterate_of_le (min_le_right m₁ m₂) x]

private lemma measurableSpace_bilateralExtension_eq_generateFrom_cyl {X : Type*}
    [MeasurableSpace X] (θ : X → X) :
    (inferInstance : MeasurableSpace (MeasureTheory.BilateralExtension θ)) =
      MeasurableSpace.generateFrom (bilateralCylSet θ) := by
  apply le_antisymm
  · change MeasurableSpace.comap (Subtype.val : MeasureTheory.BilateralExtension θ → ℤ → X)
        (⨆ k : ℤ, MeasurableSpace.comap (fun x : ℤ → X ↦ x k) ‹MeasurableSpace X›) ≤ _
    rw [MeasurableSpace.comap_iSup]; refine iSup_le fun k ↦ ?_
    rw [MeasurableSpace.comap_comp]; rintro E ⟨s, hs, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom ⟨k, s, hs, rfl⟩
  · refine MeasurableSpace.generateFrom_le ?_; rintro E ⟨k, s, hs, rfl⟩
    exact MeasureTheory.measurable_bilateralProj θ k hs

private lemma bilateralShift_iterate_inv_cancel {X : Type*} (θ : X → X) :
    ∀ (n : ℕ) (w : MeasureTheory.BilateralExtension θ),
      (MeasureTheory.bilateralShift θ)^[n] ((MeasureTheory.bilateralShiftInv θ)^[n] w) = w
  | 0, _ => rfl
  | n + 1, w => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
      bilateralShift_iterate_inv_cancel θ n, MeasureTheory.bilateralShift_bilateralShiftInv]

private lemma bilateralShiftInv_iterate_cancel {X : Type*} (θ : X → X) :
    ∀ (n : ℕ) (w : MeasureTheory.BilateralExtension θ),
      (MeasureTheory.bilateralShiftInv θ)^[n] ((MeasureTheory.bilateralShift θ)^[n] w) = w
  | 0, _ => rfl
  | n + 1, w => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
      bilateralShiftInv_iterate_cancel θ n, MeasureTheory.bilateralShiftInv_bilateralShift]

/-- Non-invertible Rokhlin tower lemma: for an ergodic aperiodic measure-preserving transformation
`θ` on a standard Borel probability space `(X, μ)`, any `k ≥ 1`, and any `ε > 0`, there exists a
measurable base `B ⊆ X` whose preimages `θ^{-j} B` (`0 ≤ j < k`) are pairwise disjoint and cover
`X` up to measure `< ε`. -/
theorem exists_noninvertible_rokhlin_tower {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {θ : X → X} {μ : Measure X} [IsProbabilityMeasure μ] (hθ : Ergodic θ μ)
    [hθ_aper : MeasureTheory.IsAperiodic θ μ] {k : ℕ} (hk : 1 ≤ k) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B : Set X, MeasurableSet B ∧
      Pairwise (Disjoint on fun j : Fin k ↦ θ^[j.1] ⁻¹' B) ∧
      μ (Set.univ \ ⋃ j : Fin k, θ^[j.1] ⁻¹' B) < ε := by
  let T := MeasureTheory.bilateralShiftMeasurableEquiv θ
  let ν := MeasureTheory.bilateralExtensionMeasure hθ.toMeasurePreserving
  have hT_mp : MeasurePreserving T ν ν :=
    MeasureTheory.measurePreserving_bilateralShift hθ.toMeasurePreserving
  have hT_aper : MeasureTheory.IsAperiodic (T : _ → _) ν := by
    rw [MeasureTheory.isAperiodic_iff_measure_periodicPts_eq_zero]
    have hsub : Function.periodicPts (T : _ → _) ⊆
        MeasureTheory.bilateralProj θ 0 ⁻¹' Function.periodicPts θ := by
      rintro x ⟨n, hn, hnx⟩; refine ⟨n, hn, ?_⟩
      have hsemi := MeasureTheory.bilateralProj_semiconj_iterate θ 0 n x
      change MeasureTheory.bilateralProj θ 0 ((T : _ → _)^[n] x) =
        θ^[n] (MeasureTheory.bilateralProj θ 0 x) at hsemi
      rw [hnx] at hsemi; exact hsemi.symm
    have hper_meas : MeasurableSet (Function.periodicPts θ) := by
      rw [show Function.periodicPts θ = ⋃ n : ℕ, ⋃ (_ : 1 ≤ n), {x : X | θ^[n] x = x} by
        ext x; simp [Function.mem_periodicPts, Function.IsPeriodicPt, Function.IsFixedPt,
          Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]]
      exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
        measurableSet_eq_fun (hθ.measurable.iterate n) measurable_id
    refine measure_mono_null hsub ?_
    rw [(MeasureTheory.measurePreserving_bilateralProj hθ.toMeasurePreserving 0).measure_preimage
      hper_meas.nullMeasurableSet]
    exact hθ_aper.measure_periodicPts
  let ε₁ : ℝ≥0∞ := min ε 1
  have hε₁_pos : 0 < ε₁ := lt_min hε zero_lt_one
  have hε₁_lt_top : ε₁ < ⊤ := lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top
  obtain ⟨B_ext, hB_ext_meas, hdisj_ext, herr_ext⟩ :=
    MeasureTheory.exists_rokhlin_tower hT_mp hk (ENNReal.half_pos hε₁_pos.ne')
  let C_scale : ℝ≥0∞ := ((k + 2 * k ^ 2 + 1 : ℕ) : ℝ≥0∞)
  let η : ℝ≥0∞ := ε₁ / (2 * C_scale)
  have hη_pos : 0 < η :=
    ENNReal.div_pos hε₁_pos.ne' (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _))
  obtain ⟨C, hC_mem, hC_approx⟩ :=
    MeasureTheory.exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := ν)
      (isSetRing_bilateralCylSet hθ.measurable)
      ⟨{Set.univ}, countable_singleton _, singleton_subset_iff.mpr
        ⟨0, Set.univ, MeasurableSet.univ, rfl⟩, by simp⟩
      (measurableSpace_bilateralExtension_eq_generateFrom_cyl θ) hB_ext_meas hη_pos
  rcases hC_mem with ⟨m, A, hA_meas, rfl⟩
  let m₀ : ℤ := m - (k : ℤ); let A' : Set X := θ ⁻¹' A
  have hA'_meas : MeasurableSet A' := hθ.measurable hA_meas
  let B : Set X := A' \ ⋃ i ∈ Finset.Ico 1 k, θ^[i] ⁻¹' A'
  have hB_meas : MeasurableSet B := hA'_meas.diff
    (Finset.measurableSet_biUnion _ fun i _ ↦ hθ.measurable.iterate i hA'_meas)
  have hB_disj : Pairwise (Disjoint on fun j : Fin k ↦ θ^[j.1] ⁻¹' B) := by
    suffices ∀ {j₁ j₂ : Fin k}, j₁.1 < j₂.1 → Disjoint (θ^[j₁.1] ⁻¹' B) (θ^[j₂.1] ⁻¹' B) by
      intro j₁ j₂ hne; rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
      · exact this hlt
      · exact (hne (Fin.ext heq)).elim
      · exact (this hgt).symm
    refine fun {j₁ j₂} hlt ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have h2 : θ^[j₂.1 - j₁.1] (θ^[j₁.1] x) ∈ A' := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]; exact hx₂.1
    exact hx₁.2 (mem_biUnion (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) h2)
  have hT_img_cyl : ∀ j : Fin k,
      (T : _ → _)^[j.1] '' (MeasureTheory.bilateralProj θ m ⁻¹' A) =
        MeasureTheory.bilateralProj θ m₀ ⁻¹' (θ^[k - 1 - j.1] ⁻¹' A') := by
    intro j; ext y; simp only [Set.mem_image, Set.mem_preimage]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨z, hz, rfl⟩; dsimp only [A', Set.mem_preimage, T] at hz ⊢
      rw [MeasureTheory.bilateralShiftMeasurableEquiv_def, MeasureTheory.bilateralProj_apply,
        MeasureTheory.bilateralShift_iterate_val, Set.mem_preimage,
        ← Function.iterate_succ_apply' θ (k - 1 - j.1),
        MeasureTheory.bilateralExtension_iterate_val]
      rwa [show m₀ + (j.1 : ℤ) + ((k - 1 - j.1 + 1 : ℕ) : ℤ) = m by dsimp only [m₀]; omega]
    · refine ⟨(MeasureTheory.bilateralShiftInv θ)^[j.1] y, ?_, ?_⟩
      · dsimp only [A', Set.mem_preimage] at hy ⊢
        rw [MeasureTheory.bilateralProj_apply, MeasureTheory.bilateralShiftInv_iterate_val,
          ← show m₀ + ((k - 1 - j.1 + 1 : ℕ) : ℤ) = m - (j.1 : ℤ) by dsimp only [m₀]; omega,
          ← MeasureTheory.bilateralExtension_iterate_val, Function.iterate_succ_apply']
        exact hy
      · dsimp only [T]; rw [MeasureTheory.bilateralShiftMeasurableEquiv_def]
        exact bilateralShift_iterate_inv_cancel θ j.1 y
  have hmp0 := MeasureTheory.measurePreserving_bilateralProj hθ.toMeasurePreserving m₀
  have hT_img_mp : ∀ (j : Fin k) (S : Set (MeasureTheory.BilateralExtension θ)),
      MeasurableSet S → ν ((T : _ → _)^[j.1] '' S) = ν S := by
    intro j S hS
    have heq : (T : _ → _)^[j.1] '' S = (MeasureTheory.bilateralShiftInv θ)^[j.1] ⁻¹' S := by
      ext y; refine ⟨?_, fun hy ↦ ⟨_, hy, ?_⟩⟩
      · rintro ⟨z, hz, rfl⟩; dsimp only [T]
        rw [MeasureTheory.bilateralShiftMeasurableEquiv_def]
        simpa only [Set.mem_preimage, bilateralShiftInv_iterate_cancel] using hz
      · dsimp only [T]; rw [MeasureTheory.bilateralShiftMeasurableEquiv_def]
        exact bilateralShift_iterate_inv_cancel θ j.1 y
    rw [heq, ((MeasureTheory.measurePreserving_bilateralShiftInv
      hθ.toMeasurePreserving).iterate j.1).measure_preimage hS.nullMeasurableSet]
  let C₀ := MeasureTheory.bilateralProj θ m ⁻¹' A
  have hC₀_meas : MeasurableSet C₀ := (MeasureTheory.measurable_bilateralProj θ m) hA_meas
  have hpair_le : ∀ {j₁ j₂ : Fin k}, j₁ ≠ j₂ →
      ν (((T : _ → _)^[j₁.1] '' C₀) ∩ ((T : _ → _)^[j₂.1] '' C₀)) ≤ 2 * η := by
    intro j₁ j₂ hne
    have hsub : ((T : _ → _)^[j₁.1] '' C₀) ∩ ((T : _ → _)^[j₂.1] '' C₀) ⊆
        ((T : _ → _)^[j₁.1] '' (C₀ \ B_ext)) ∪ ((T : _ → _)^[j₂.1] '' (C₀ \ B_ext)) := by
      rintro y ⟨⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, heq⟩⟩
      by_cases hz₁B : z₁ ∈ B_ext
      · by_cases hz₂B : z₂ ∈ B_ext
        · exact (Set.disjoint_left.mp (hdisj_ext hne) ⟨z₁, hz₁B, rfl⟩ ⟨z₂, hz₂B, heq⟩).elim
        · exact Or.inr ⟨z₂, ⟨hz₂, hz₂B⟩, heq⟩
      · exact Or.inl ⟨z₁, ⟨hz₁, hz₁B⟩, rfl⟩
    calc ν (((T : _ → _)^[j₁.1] '' C₀) ∩ ((T : _ → _)^[j₂.1] '' C₀))
        ≤ ν ((T : _ → _)^[j₁.1] '' (C₀ \ B_ext)) + ν ((T : _ → _)^[j₂.1] '' (C₀ \ B_ext)) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = 2 * ν (C₀ \ B_ext) := by
          rw [hT_img_mp j₁ _ (hC₀_meas.diff hB_ext_meas),
            hT_img_mp j₂ _ (hC₀_meas.diff hB_ext_meas), two_mul]
      _ ≤ 2 * η := mul_le_mul_right ((measure_mono fun _ h ↦ Or.inl h).trans hC_approx.le) _
  have hA'_diff : μ (A' \ B) ≤ 2 * (k : ℝ≥0∞) * η := by
    rw [show A' \ B = ⋃ i ∈ Finset.Ico 1 k, (A' ∩ θ^[i] ⁻¹' A') by ext x; simp [B]]
    calc μ (⋃ i ∈ Finset.Ico 1 k, (A' ∩ θ^[i] ⁻¹' A'))
        ≤ ∑ i ∈ Finset.Ico 1 k, μ (A' ∩ θ^[i] ⁻¹' A') := measure_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ Finset.Ico 1 k, 2 * η := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_b := Finset.mem_Ico.mp hi
          let j₁ : Fin k := ⟨k - 1, by omega⟩; let j₂ : Fin k := ⟨k - 1 - i, by omega⟩
          rw [← hmp0.measure_preimage
            (hA'_meas.inter (hθ.measurable.iterate i hA'_meas)).nullMeasurableSet,
            show MeasureTheory.bilateralProj θ m₀ ⁻¹' (A' ∩ θ^[i] ⁻¹' A') =
              ((T : _ → _)^[j₁.1] '' C₀) ∩ ((T : _ → _)^[j₂.1] '' C₀) by
              rw [hT_img_cyl j₁, hT_img_cyl j₂, ← Set.preimage_inter,
                show k - 1 - j₁.1 = 0 by dsimp [j₁]; omega,
                show k - 1 - j₂.1 = i by dsimp [j₂]; omega, Function.iterate_zero, Set.preimage_id]]
          exact hpair_le fun h ↦ by have := congrArg Fin.val h; dsimp [j₁, j₂] at this; omega
      _ ≤ (k : ℝ≥0∞) * (2 * η) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
          exact mul_le_mul_left (Nat.cast_le.mpr (by omega)) _
      _ = 2 * (k : ℝ≥0∞) * η := by ring
  have hcov_A' : μ (Set.univ \ ⋃ j : Fin k, θ^[j.1] ⁻¹' A') ≤ ε₁ / 2 + (k : ℝ≥0∞) * η := by
    have hreindex : (⋃ j : Fin k, θ^[j.1] ⁻¹' A') = ⋃ j : Fin k, θ^[k - 1 - j.1] ⁻¹' A' := by
      ext x; simp only [Set.mem_iUnion, Set.mem_preimage]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨⟨k - 1 - j.1, by omega⟩, by
        rwa [show k - 1 - (k - 1 - j.1) = j.1 by omega]⟩,
        fun ⟨j, hj⟩ ↦ ⟨⟨k - 1 - j.1, by omega⟩, hj⟩⟩
    have hpre_cov :
        MeasureTheory.bilateralProj θ m₀ ⁻¹' (Set.univ \ ⋃ j : Fin k, θ^[k - 1 - j.1] ⁻¹' A') =
          Set.univ \ ⋃ j : Fin k, (T : _ → _)^[j.1] '' C₀ := by
      rw [Set.preimage_sdiff, Set.preimage_univ, Set.preimage_iUnion]
      exact congrArg (Set.univ \ ·) (iUnion_congr fun j : Fin k ↦ (hT_img_cyl j).symm)
    rw [hreindex, ← hmp0.measure_preimage (MeasurableSet.univ.diff
      (MeasurableSet.iUnion fun j : Fin k ↦
        hθ.measurable.iterate (k - 1 - j.1) hA'_meas)).nullMeasurableSet, hpre_cov]
    have hsub : (Set.univ \ ⋃ j : Fin k, (T : _ → _)^[j.1] '' C₀) ⊆
        (Set.univ \ ⋃ j : Fin k, (T : _ → _)^[j.1] '' B_ext) ∪
          ⋃ j : Fin k, (T : _ → _)^[j.1] '' (B_ext \ C₀) := by
      rintro y ⟨_, hyC⟩
      by_cases hyB : y ∈ ⋃ j : Fin k, (T : _ → _)^[j.1] '' B_ext
      · rcases Set.mem_iUnion.mp hyB with ⟨j, z, hzB, rfl⟩
        exact Or.inr (Set.mem_iUnion.mpr
          ⟨j, z, ⟨hzB, fun hzC ↦ hyC (Set.mem_iUnion.mpr ⟨j, z, hzC, rfl⟩)⟩, rfl⟩)
      · exact Or.inl ⟨trivial, hyB⟩
    have hBC_le : ν (B_ext \ C₀) ≤ η := by
      rw [symmDiff_comm] at hC_approx; exact (measure_mono fun _ h ↦ Or.inl h).trans hC_approx.le
    calc ν (Set.univ \ ⋃ j : Fin k, (T : _ → _)^[j.1] '' C₀)
        ≤ ν (Set.univ \ ⋃ j : Fin k, (T : _ → _)^[j.1] '' B_ext) +
            ∑ j : Fin k, ν ((T : _ → _)^[j.1] '' (B_ext \ C₀)) :=
          (measure_mono hsub).trans ((measure_union_le _ _).trans
            (add_le_add le_rfl (measure_iUnion_fintype_le _ _)))
      _ ≤ ε₁ / 2 + (k : ℝ≥0∞) * η := by
          simp only [hT_img_mp _ _ (hB_ext_meas.diff hC₀_meas), Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact add_le_add herr_ext.le (mul_le_mul_right hBC_le _)
  refine ⟨B, hB_meas, hB_disj, ?_⟩
  have hsub_B : (Set.univ \ ⋃ j : Fin k, θ^[j.1] ⁻¹' B) ⊆
      (Set.univ \ ⋃ j : Fin k, θ^[j.1] ⁻¹' A') ∪ ⋃ j : Fin k, θ^[j.1] ⁻¹' (A' \ B) := by
    rintro x ⟨_, hxB⟩
    by_cases hxA' : x ∈ ⋃ j : Fin k, θ^[j.1] ⁻¹' A'
    · rcases Set.mem_iUnion.mp hxA' with ⟨j, hj⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨j, hj, fun hjB ↦ hxB (Set.mem_iUnion.mpr ⟨j, hjB⟩)⟩)
    · exact Or.inl ⟨trivial, hxA'⟩
  have htot : μ (Set.univ \ ⋃ j : Fin k, θ^[j.1] ⁻¹' B) ≤
      ε₁ / 2 + ((k : ℝ≥0∞) + 2 * (k : ℝ≥0∞) ^ 2) * η := by
    calc μ (Set.univ \ ⋃ j : Fin k, θ^[j.1] ⁻¹' B)
        ≤ μ (Set.univ \ ⋃ j : Fin k, θ^[j.1] ⁻¹' A') +
            ∑ j : Fin k, μ (θ^[j.1] ⁻¹' (A' \ B)) :=
          (measure_mono hsub_B).trans ((measure_union_le _ _).trans
            (add_le_add le_rfl (measure_iUnion_fintype_le _ _)))
      _ = μ (Set.univ \ ⋃ j : Fin k, θ^[j.1] ⁻¹' A') + (k : ℝ≥0∞) * μ (A' \ B) := by
          simp only [(hθ.toMeasurePreserving.iterate _).measure_preimage
            (hA'_meas.diff hB_meas).nullMeasurableSet, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (ε₁ / 2 + (k : ℝ≥0∞) * η) + (k : ℝ≥0∞) * (2 * (k : ℝ≥0∞) * η) :=
          add_le_add hcov_A' (mul_le_mul_right hA'_diff _)
      _ = ε₁ / 2 + ((k : ℝ≥0∞) + 2 * (k : ℝ≥0∞) ^ 2) * η := by ring
  refine htot.trans_lt ?_
  have hC_ne : C_scale ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC_top : C_scale ≠ ⊤ := ENNReal.natCast_ne_top _
  have hη_ne : η ≠ 0 :=
    (ENNReal.div_pos hε₁_pos.ne' (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hC_top)).ne'
  have hη_top : η ≠ ⊤ := ENNReal.div_ne_top hε₁_lt_top.ne (mul_ne_zero two_ne_zero hC_ne)
  have hpart2 : ((k : ℝ≥0∞) + 2 * (k : ℝ≥0∞) ^ 2) * η < ε₁ / 2 := by
    calc ((k : ℝ≥0∞) + 2 * (k : ℝ≥0∞) ^ 2) * η
        < C_scale * η := ENNReal.mul_lt_mul_left hη_ne hη_top (by dsimp [C_scale]; norm_cast; omega)
      _ = ε₁ / 2 := by
          dsimp only [η]
          rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
            show C_scale * (ε₁ * ((2 : ℝ≥0∞)⁻¹ * C_scale⁻¹)) =
              (C_scale * C_scale⁻¹) * ε₁ * (2 : ℝ≥0∞)⁻¹ by ring,
            ENNReal.mul_inv_cancel hC_ne hC_top, one_mul, ← div_eq_mul_inv]
  calc ε₁ / 2 + ((k : ℝ≥0∞) + 2 * (k : ℝ≥0∞) ^ 2) * η
      < ε₁ / 2 + ε₁ / 2 :=
        ENNReal.add_lt_add_left (ENNReal.div_ne_top hε₁_lt_top.ne two_ne_zero) hpart2
    _ = ε₁ := ENNReal.add_halves ε₁
    _ ≤ ε := min_le_left ε 1

end NoninvertibleRokhlin

section RokhlinSeriesAndConze2

/-- Weighted indicator term at stage `n` of a Rokhlin tower series with exponent `p₀`. -/
noncomputable def rokhlinTerm {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (B : ℕ → Set X) (p₀ : ℝ) (n : ℕ) (x : X) : ℝ :=
  ((n + 1 : ℝ) ^ (-2 : ℝ)) * (μ.real (B n)) ^ (-p₀⁻¹) * (B n).indicator (fun _ ↦ (1 : ℝ)) x

@[simp]
theorem rokhlinTerm_apply {X : Type*} [MeasurableSpace X] (μ : Measure X) (B : ℕ → Set X)
    (p₀ : ℝ) (n : ℕ) (x : X) :
    rokhlinTerm μ B p₀ n x =
      ((n + 1 : ℝ) ^ (-2 : ℝ)) * (μ.real (B n)) ^ (-p₀⁻¹) *
        (B n).indicator (fun _ ↦ (1 : ℝ)) x := by rfl

/-- Sum over `n : ℕ` of the weighted Rokhlin tower indicator terms `rokhlinTerm`. -/
noncomputable def rokhlinSeries {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (B : ℕ → Set X) (p₀ : ℝ) (x : X) : ℝ :=
  ∑' n : ℕ, rokhlinTerm μ B p₀ n x

theorem rokhlinSeries_def {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (B : ℕ → Set X) (p₀ : ℝ) :
    rokhlinSeries μ B p₀ = fun x ↦ ∑' n : ℕ, rokhlinTerm μ B p₀ n x := by rfl

theorem rokhlinSeries_apply {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (B : ℕ → Set X) (p₀ : ℝ) (x : X) :
    rokhlinSeries μ B p₀ x = ∑' n : ℕ, rokhlinTerm μ B p₀ n x := by rfl

/-- Nonnegativity of `rokhlinSeries` everywhere. -/
theorem rokhlinSeries_nonneg {X : Type*} [MeasurableSpace X] (μ : Measure X) (B : ℕ → Set X)
    (p₀ : ℝ) (x : X) : 0 ≤ rokhlinSeries μ B p₀ x := by
  rw [rokhlinSeries_apply]
  exact tsum_nonneg fun _ ↦ mul_nonneg
    (mul_nonneg (by positivity) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)

/-- Lower bound `(3 / 4 : ℝ) ≤ (k : ℝ) * μ.real B` for a Rokhlin tower base with error `< 1/4`. -/
theorem rokhlin_base_measure_lower {X : Type*} [MeasurableSpace X] {θ : X → X}
    {μ : Measure X} [IsProbabilityMeasure μ] (hθ : MeasurePreserving θ μ μ)
    {k : ℕ} (B : Set X) (hB_meas : MeasurableSet B)
    (hdisj : Pairwise (Disjoint on fun j : Fin k ↦ θ^[j.1] ⁻¹' B))
    (herr : μ (Set.univ \ ⋃ j : Fin k, θ^[j.1] ⁻¹' B) < ENNReal.ofReal (1 / 4 : ℝ)) :
    (3 / 4 : ℝ) ≤ (k : ℝ) * μ.real B := by
  have hunion : μ (⋃ j : Fin k, θ^[j.1] ⁻¹' B) = (k : ℝ≥0∞) * μ B := by
    rw [measure_iUnion hdisj fun j ↦ hθ.measurable.iterate j.1 hB_meas]
    simp [(hθ.iterate _).measure_preimage hB_meas.nullMeasurableSet]
  have h1 : (1 : ℝ≥0∞) ≤ (k : ℝ≥0∞) * μ B + ENNReal.ofReal (1 / 4 : ℝ) := by
    calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      _ ≤ μ (⋃ j : Fin k, θ^[j.1] ⁻¹' B) + μ (Set.univ \ ⋃ j : Fin k, θ^[j.1] ⁻¹' B) :=
          (measure_mono fun x _ ↦ by
            by_cases hx : x ∈ ⋃ j : Fin k, θ^[j.1] ⁻¹' B
            · exact Or.inl hx
            · exact Or.inr ⟨trivial, hx⟩).trans (measure_union_le _ _)
      _ ≤ (k : ℝ≥0∞) * μ B + ENNReal.ofReal (1 / 4 : ℝ) := by
          rw [hunion]; exact add_le_add le_rfl herr.le
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top
    (ENNReal.natCast_ne_top k) (measure_ne_top μ B), ENNReal.ofReal_ne_top⟩) h1
  rw [ENNReal.toReal_one, ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top k)
    (measure_ne_top μ B)) ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by norm_num)] at h2
  change 1 ≤ (k : ℝ) * μ.real B + 1 / 4 at h2; linarith

/-- Two-sided measure bounds `0 < μ.real B` and `μ.real B ≤ (k : ℝ)⁻¹` for a Rokhlin tower
base. -/
theorem rokhlin_base_measure_bounds {X : Type*} [MeasurableSpace X] {θ : X → X}
    {μ : Measure X} [IsProbabilityMeasure μ] (hθ : MeasurePreserving θ μ μ)
    {k : ℕ} (hk : 1 ≤ k) {B : Set X} (hB_meas : MeasurableSet B)
    (hdisj : Pairwise (Disjoint on fun j : Fin k ↦ θ^[j.1] ⁻¹' B))
    (herr : μ (Set.univ \ ⋃ j : Fin k, θ^[j.1] ⁻¹' B) < ENNReal.ofReal (1 / 4 : ℝ)) :
    0 < μ.real B ∧ μ.real B ≤ (k : ℝ)⁻¹ := by
  have hle1 : (k : ℝ) * μ.real B ≤ 1 := by
    have hunion : μ (⋃ j : Fin k, θ^[j.1] ⁻¹' B) = (k : ℝ≥0∞) * μ B := by
      rw [measure_iUnion hdisj fun j ↦ hθ.measurable.iterate j.1 hB_meas]
      simp [(hθ.iterate _).measure_preimage hB_meas.nullMeasurableSet]
    have h1 : μ (⋃ j : Fin k, θ^[j.1] ⁻¹' B) ≤ μ Set.univ := measure_mono (subset_univ _)
    rw [hunion, measure_univ] at h1
    simpa [Measure.real, ENNReal.toReal_mul] using ENNReal.toReal_mono ENNReal.one_ne_top h1
  have hge34 := rokhlin_base_measure_lower hθ B hB_meas hdisj herr
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hpos : 0 < μ.real B := by by_contra! hle0; nlinarith
  exact ⟨hpos, by rw [← one_div, le_div_iff₀ hk_pos]; linarith⟩

/-- Extract a sequence of Rokhlin towers of heights `k n ≥ 1` with geometric remainder
`2 ^ (-(n + m : ℤ))` (`m ≥ 2`) and two-sided base measure bounds. -/
theorem rokhlin_tower_sequence {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {θ : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hθ : Ergodic θ μ) [MeasureTheory.IsAperiodic θ μ]
    {k : ℕ → ℕ} (hk : ∀ n, 1 ≤ k n) {m : ℕ} (hm : 2 ≤ m) :
    ∃ B : ℕ → Set X,
      (∀ n, MeasurableSet (B n)) ∧
      (∀ n, Pairwise (Disjoint on fun j : Fin (k n) ↦ θ^[j.1] ⁻¹' B n)) ∧
      (∀ n, μ (Set.univ \ ⋃ j : Fin (k n), θ^[j.1] ⁻¹' B n) <
        ENNReal.ofReal ((2 : ℝ) ^ (-(n + m : ℤ)))) ∧
      (∀ n, 0 < μ.real (B n) ∧ μ.real (B n) ≤ (k n : ℝ)⁻¹) := by
  choose B hB_meas hB_disj hB_err using fun n : ℕ ↦
    exists_noninvertible_rokhlin_tower hθ (hk n)
      (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(n + m : ℤ))))
  refine ⟨B, hB_meas, hB_disj, hB_err, fun n ↦ ?_⟩
  refine rokhlin_base_measure_bounds hθ.toMeasurePreserving (hk n) (hB_meas n) (hB_disj n)
    ((hB_err n).trans_le (ENNReal.ofReal_le_ofReal ?_))
  rw [show -(n + m : ℤ) = -((n + m : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

private lemma rokhlinSeries_one_tsum_of_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {B : ℕ → Set X} (hB_meas : ∀ n, MeasurableSet (B n))
    (hB_pos : ∀ n, 0 < μ.real (B n)) :
    Integrable (rokhlinSeries μ B 1) μ ∧
      ∀ᵐ x ∂μ, (∑' n : ℕ, ENNReal.ofReal (rokhlinTerm μ B 1 n x)) < ⊤ := by
  have hmeas : ∀ n, Measurable (rokhlinTerm μ B 1 n) := fun n ↦
    (measurable_const.indicator (hB_meas n)).const_mul _
  have hnn : ∀ n x, 0 ≤ rokhlinTerm μ B 1 n x := fun _ _ ↦
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hint : ∀ n, Integrable (rokhlinTerm μ B 1 n) μ := fun n ↦
    ((integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator (hB_meas n)).const_mul _
  have hsum : Summable (fun n ↦ ∫ x, rokhlinTerm μ B 1 n x ∂μ) := by
    refine summable_inv_sq_succ.congr fun n ↦ ?_
    dsimp only [rokhlinTerm]
    rw [integral_const_mul, integral_indicator_const _ (hB_meas n), smul_eq_mul, mul_one,
      inv_one, Real.rpow_neg_one, mul_assoc, inv_mul_cancel₀ (hB_pos n).ne', mul_one]
  exact integrable_tsum_of_nonneg hmeas hnn hint hsum

/-- Integrability of `rokhlinSeries μ B 1` on a probability space when each `B n` has positive
measure. -/
theorem rokhlinSeries_one_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {B : ℕ → Set X} (hB_meas : ∀ n, MeasurableSet (B n))
    (hB_pos : ∀ n, 0 < μ.real (B n)) : Integrable (rokhlinSeries μ B 1) μ :=
  (rokhlinSeries_one_tsum_of_nonneg hB_meas hB_pos).1

/-- Almost everywhere summability of `rokhlinTerm μ B 1 n x` when each `B n` has positive
measure. -/
theorem rokhlinSeries_one_summable_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {B : ℕ → Set X} (hB_meas : ∀ n, MeasurableSet (B n))
    (hB_pos : ∀ n, 0 < μ.real (B n)) :
    ∀ᵐ x ∂μ, Summable (fun n ↦ rokhlinTerm μ B 1 n x) := by
  filter_upwards [(rokhlinSeries_one_tsum_of_nonneg hB_meas hB_pos).2] with x hx
  refine (ENNReal.summable_toReal hx.ne).congr fun n ↦ ENNReal.toReal_ofReal ?_
  exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)

/-- Hitting bound for weighted orbits of a Rokhlin tower series. -/
theorem rokhlinSeries_ae_gt {X : Type*} [MeasurableSpace X] {θ : X → X}
    {μ : Measure X} [IsProbabilityMeasure μ] (hθ : MeasurePreserving θ μ μ)
    {k : ℕ → ℕ} (hk : ∀ n, 1 ≤ k n) (hk_top : Tendsto k atTop atTop)
    {B : ℕ → Set X} (hB_pos : ∀ n, 0 < μ.real (B n)) (hB_le : ∀ n, μ.real (B n) ≤ (k n : ℝ)⁻¹)
    (herr : ∀ n, μ (Set.univ \ ⋃ j : Fin (k n), θ^[j.1] ⁻¹' B n) <
      ENNReal.ofReal ((2 : ℝ) ^ (-(n + 2 : ℤ))))
    {p₀ : ℝ} (hp₀ : 0 < p₀) {f : X → ℝ} (hf_ae : f =ᵐ[μ] rokhlinSeries μ B p₀)
    (hsumm_ae : ∀ᵐ y ∂μ, Summable (fun m ↦ rokhlinTerm μ B p₀ m y))
    {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j)
    {M : ℝ} (hM : ∀ᶠ n in atTop, ∀ j ∈ Finset.Ico 1 (k n),
      M < ((n + 1 : ℝ) ^ (-2 : ℝ)) * ((k n : ℝ) ^ p₀⁻¹) * w j) :
    ∀ᵐ x ∂μ, ∃ j ≥ 1, M < w j * f (θ^[j] x) := by
  let N₀ : Set X :=
    {x | ¬ (f x = rokhlinSeries μ B p₀ x ∧ Summable (fun m ↦ rokhlinTerm μ B p₀ m x))}
  rw [ae_iff]; by_contra hne
  have hpos : 0 < μ {x | ¬ ∃ j ≥ 1, M < w j * f (θ^[j] x)} := pos_iff_ne_zero.mpr hne
  have ht_k : Tendsto (fun n : ℕ ↦ ((k n : ℝ≥0∞)⁻¹)) atTop (nhds 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp hk_top
  have ht_2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(n + 2 : ℤ)))) atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]; refine ENNReal.tendsto_ofReal ?_
    rw [show (fun n : ℕ ↦ (2 : ℝ) ^ (-(n + 2 : ℤ))) = fun n : ℕ ↦ ((1 / 2 : ℝ) ^ (n + 2)) by
      ext n
      rw [show -(n + 2 : ℤ) = -((n + 2 : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast, one_div, inv_pow]]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 2)
  obtain ⟨n, hnM, hn_eps⟩ :=
    (hM.and ((ht_2.add ht_k).eventually (Iio_mem_nhds (by simpa using hpos)))).exists
  let Bad : Set X := (Set.univ \ ⋃ j : Fin (k n), θ^[j.1] ⁻¹' B n) ∪ B n ∪
    ⋃ j : Fin (k n), θ^[j.1] ⁻¹' N₀
  have hsub : {x | ¬ ∃ j ≥ 1, M < w j * f (θ^[j] x)} ⊆ Bad := by
    intro x hx; simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hx
    by_cases hx_out : x ∈ Set.univ \ ⋃ j : Fin (k n), θ^[j.1] ⁻¹' B n
    · exact Or.inl (Or.inl hx_out)
    · by_cases hx_B : x ∈ B n
      · exact Or.inl (Or.inr hx_B)
      · by_cases hx_N : x ∈ ⋃ j : Fin (k n), θ^[j.1] ⁻¹' N₀
        · exact Or.inr hx_N
        · exfalso
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (by by_contra h; exact hx_out ⟨trivial, h⟩)
          have hj1 : 1 ≤ j.1 := by
            by_contra! hj0; interval_cases j.1; exact hx_B (by simpa using hj)
          obtain ⟨hfx, hsumm⟩ :
              f (θ^[j.1] x) = rokhlinSeries μ B p₀ (θ^[j.1] x) ∧
                Summable (fun m ↦ rokhlinTerm μ B p₀ m (θ^[j.1] x)) := by
            by_contra hne; exact hx_N (Set.mem_iUnion.mpr ⟨j, hne⟩)
          have hterm_nn : ∀ m y, 0 ≤ rokhlinTerm μ B p₀ m y := fun _ _ ↦
            mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
              (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          have hle_ser : ((n + 1 : ℝ) ^ (-2 : ℝ)) * ((k n : ℝ) ^ p₀⁻¹) ≤
              rokhlinSeries μ B p₀ (θ^[j.1] x) := by
            have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr (by have := hk n; omega)
            have hkr : (k n : ℝ) ^ p₀⁻¹ ≤ (μ.real (B n)) ^ (-p₀⁻¹) := by
              rw [Real.rpow_neg (hB_pos n).le, ← Real.inv_rpow (hB_pos n).le]
              exact Real.rpow_le_rpow (by positivity)
                ((le_inv_comm₀ (hB_pos n) hk_pos).mp (hB_le n)) (by positivity)
            calc ((n + 1 : ℝ) ^ (-2 : ℝ)) * ((k n : ℝ) ^ p₀⁻¹)
                ≤ ((n + 1 : ℝ) ^ (-2 : ℝ)) * (μ.real (B n)) ^ (-p₀⁻¹) := by gcongr
              _ = rokhlinTerm μ B p₀ n (θ^[j.1] x) := by
                  dsimp only [rokhlinTerm]
                  rw [Set.indicator_of_mem (Set.mem_preimage.mp hj), mul_one]
              _ ≤ rokhlinSeries μ B p₀ (θ^[j.1] x) := hsumm.le_tsum n (fun m _ ↦ hterm_nn m _)
          have hlt := hnM j.1 (Finset.mem_Ico.mpr ⟨hj1, j.2⟩)
          have hle2 : ((n + 1 : ℝ) ^ (-2 : ℝ)) * ((k n : ℝ) ^ p₀⁻¹) * w j.1 ≤
              w j.1 * f (θ^[j.1] x) := by
            rw [hfx, mul_comm (w j.1)]; exact mul_le_mul_of_nonneg_right hle_ser (hw_nn j.1)
          linarith [hx j.1 hj1]
  have hlt_self : μ {x | ¬ ∃ j ≥ 1, M < w j * f (θ^[j] x)} <
      μ {x | ¬ ∃ j ≥ 1, M < w j * f (θ^[j] x)} := by
    calc μ {x | ¬ ∃ j ≥ 1, M < w j * f (θ^[j] x)} ≤ μ Bad := measure_mono hsub
      _ ≤ μ (Set.univ \ ⋃ j : Fin (k n), θ^[j.1] ⁻¹' B n) + μ (B n) +
            ∑ j : Fin (k n), μ (θ^[j.1] ⁻¹' N₀) :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _)
            (measure_iUnion_fintype_le _ _))
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(n + 2 : ℤ))) + (k n : ℝ≥0∞)⁻¹ + 0 := by
          have hμB : μ (B n) ≤ (k n : ℝ≥0∞)⁻¹ := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ (B n))]
            have h1 := ENNReal.ofReal_le_ofReal (hB_le n)
            rwa [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (by have := hk n; omega)),
              ENNReal.ofReal_natCast] at h1
          have hN_sum : ∑ j : Fin (k n), μ (θ^[j.1] ⁻¹' N₀) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              refine measure_mono_null (Set.preimage_mono (subset_toMeasurable μ N₀)) ?_
              rw [(hθ.iterate j.1).measure_preimage
                (measurableSet_toMeasurable μ N₀).nullMeasurableSet, measure_toMeasurable,
                ae_iff.mp (hf_ae.and hsumm_ae)]
          exact add_le_add (add_le_add (herr n).le hμB) hN_sum.le
      _ < μ {x | ¬ ∃ j ≥ 1, M < w j * f (θ^[j] x)} := by simpa using hn_eps
  exact hlt_self.false

/-- For an ergodic aperiodic measure-preserving transformation `θ` on a standard Borel probability
space `(X, μ)`, there exists `0 ≤ h ∈ L¹(μ)` such that `limsup_{n → ∞} n^{-r} h(θ^n x) = ∞`
a.e. for every `0 < r < 1`. -/
theorem exists_integrable_rpow_limsup_infinite {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {θ : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hθ : Ergodic θ μ) [hθ_aper : MeasureTheory.IsAperiodic θ μ] :
    ∃ h : X → ℝ,
      (∀ x, 0 ≤ h x) ∧
      Integrable h μ ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        ∀ᵐ x ∂μ, Filter.limsup (fun n : ℕ ↦
          ENNReal.ofReal ((n : ℝ) ^ (-r) * h (θ^[n] x))) atTop = ⊤ := by
  let k : ℕ → ℕ := fun n ↦ 2 ^ (n + 1)
  have hk : ∀ n, 1 ≤ k n := fun _ ↦ Nat.one_le_two_pow
  obtain ⟨B, hB_meas, _, hB_err, hB_bnds⟩ := rokhlin_tower_sequence hθ hk (by omega : 2 ≤ 2)
  let h : X → ℝ := rokhlinSeries μ B 1
  have hh_nn : ∀ x, 0 ≤ h x := rokhlinSeries_nonneg μ B 1
  refine ⟨h, hh_nn, rokhlinSeries_one_integrable hB_meas (fun n ↦ (hB_bnds n).1), fun r hr ↦ ?_⟩
  have hk_top : Tendsto k atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)
  have hae_M : ∀ M : ℕ, ∀ᵐ x ∂μ, ∃ j : ℕ, 1 ≤ j ∧ (M : ℝ) < (j : ℝ) ^ (-r) * h (θ^[j] x) := by
    intro M
    refine rokhlinSeries_ae_gt hθ.toMeasurePreserving hk hk_top (fun n ↦ (hB_bnds n).1)
      (fun n ↦ (hB_bnds n).2) hB_err zero_lt_one EventuallyEq.rfl
      (rokhlinSeries_one_summable_ae hB_meas (fun n ↦ (hB_bnds n).1))
      (fun j ↦ Real.rpow_nonneg (Nat.cast_nonneg j) _) ?_
    filter_upwards
      [(tendsto_two_pow_rpow_sub_inv_sq (sub_pos.mpr hr.2)).eventually_gt_atTop (M : ℝ)]
      with n hn j hj
    have hjb := Finset.mem_Ico.mp hj
    have hkr : (k n : ℝ) ^ (-r) ≤ (j : ℝ) ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hjb.1) (Nat.cast_le.mpr hjb.2.le)
        (neg_nonpos.mpr hr.1.le)
    calc (M : ℝ) < ((n + 1 : ℝ) ^ (-2 : ℝ)) * ((k n : ℝ) ^ (1 - r)) := hn
      _ = ((n + 1 : ℝ) ^ (-2 : ℝ)) * ((k n : ℝ) ^ (1 : ℝ)⁻¹) * ((k n : ℝ) ^ (-r)) := by
          rw [inv_one, Real.rpow_one, Real.rpow_sub (Nat.cast_pos.mpr (hk n)), Real.rpow_one,
            div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg (k n))]; ring
      _ ≤ ((n + 1 : ℝ) ^ (-2 : ℝ)) * ((k n : ℝ) ^ (1 : ℝ)⁻¹) * ((j : ℝ) ^ (-r)) :=
          mul_le_mul_of_nonneg_left hkr (by positivity)
  rw [← ae_all_iff] at hae_M
  filter_upwards [hae_M] with x hx
  refine limsup_eq_top_of_iSup_eq_top (fun _ ↦ ENNReal.ofReal_lt_top) (eq_top_iff.mpr ?_)
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨M, hM⟩ := exists_nat_gt c.toReal
  obtain ⟨j, _, hjM⟩ := hx M
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith [ENNReal.toReal_nonneg (a := c)]
  calc c ≤ ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc.ne).symm.le
    _ < ENNReal.ofReal (M : ℝ) := (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr hM
    _ < ENNReal.ofReal ((j : ℝ) ^ (-r) * h (θ^[j] x)) :=
        (ENNReal.ofReal_lt_ofReal_iff (hM_pos.trans hjM)).mpr hjM
    _ ≤ ⨆ n : ℕ, ENNReal.ofReal ((n : ℝ) ^ (-r) * h (θ^[n] x)) :=
        le_iSup (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (-r) * h (θ^[n] x))) j

/-- For an ergodic aperiodic measure-preserving transformation `θ` on a standard Borel probability
space `(X, μ)` and `0 < r < 1`, there exists a coboundary `f ∈ (I - T)L^r(μ)` whose Cesàro
averages `M_n(T)f` do not converge a.e. -/
theorem exists_coboundary_cesaroAvg_not_ae_convergent {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {θ : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hθ : Ergodic θ μ) [hθ_aper : MeasureTheory.IsAperiodic θ μ]
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ f : X → ℝ, f ∈ coboundarySet θ μ r ∧
      ¬ ∀ᵐ x ∂μ, ∃ y : ℝ, Tendsto (fun n ↦ cesaroAvg θ n f x) atTop (nhds y) := by
  obtain ⟨h, hh_nn, hh_int, hh_lim⟩ := exists_integrable_rpow_limsup_infinite hθ
  let g : X → ℝ := fun x ↦ (h x) ^ r⁻¹
  let f : X → ℝ := g - koopman θ g
  have hg_mem : MemLr μ r g := by
    refine ⟨(Real.continuous_rpow_const (inv_nonneg.mpr hr0.le)).comp_aestronglyMeasurable
      hh_int.aestronglyMeasurable, hh_int.congr (ae_of_all _ fun x ↦ ?_)⟩
    dsimp only [g]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hh_nn x) _),
      ← Real.rpow_mul (hh_nn x), inv_mul_cancel₀ hr0.ne', Real.rpow_one]
  refine ⟨f, ⟨g, hg_mem, ae_of_all _ fun _ ↦ rfl⟩, fun hconv ↦ ?_⟩
  have hfalse : ∀ᵐ _x ∂μ, False := by
    filter_upwards [hh_lim r ⟨hr0, hr1⟩, hconv] with x hx_lim ⟨y, hy⟩
    have havg : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * g (θ^[n] x)) atTop (nhds (-y)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * g x - cesaroAvg θ n f x) atTop (nhds (0 - y)) := by
        simpa using
          ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (g x)).sub hy
      rw [zero_sub] at h0
      refine h0.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      have htel := nsmul_cesaroAvg_sub_koopman θ n g x
      simp only [Nat.ne_of_gt hn, ↓reduceIte, smul_eq_mul, koopman_cesaroAvg,
        koopman_iterate_apply] at htel
      have hces : cesaroAvg θ n f x = cesaroAvg θ n g x - cesaroAvg θ n (koopman θ g) x :=
        cesaroAvg_sub θ n g (koopman θ g) x
      rw [hces]; have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      calc (n : ℝ)⁻¹ * g x - (cesaroAvg θ n g x - cesaroAvg θ n (koopman θ g) x)
          = (n : ℝ)⁻¹ * (g x - (n : ℝ) * (cesaroAvg θ n g x - cesaroAvg θ n (koopman θ g) x)) := by
            field_simp
        _ = (n : ℝ)⁻¹ * g (θ^[n] x) := by rw [htel]; ring
    obtain ⟨N, hN⟩ :=
      (havg.eventually (Metric.ball_mem_nhds (-y) zero_lt_one)).exists_forall_of_atTop
    have hbdd : Filter.limsup (fun n : ℕ ↦
        ENNReal.ofReal ((n : ℝ) ^ (-r) * h (θ^[n] x))) atTop ≤
          ENNReal.ofReal ((|y| + 1) ^ r) := by
      refine Filter.limsup_le_of_le (by isBoundedDefault)
        ((eventually_ge_atTop (max N 1)).mono fun n hn ↦ ENNReal.ofReal_le_ofReal ?_)
      have h1 := Metric.mem_ball.mp (hN n (le_trans (le_max_left _ _) hn))
      rw [Real.dist_eq] at h1
      have habs : (n : ℝ)⁻¹ * g (θ^[n] x) ≤ |y| + 1 := by linarith [(abs_lt.mp h1).2, neg_abs_le y]
      have hpow_eq : (n : ℝ) ^ (-r) * h (θ^[n] x) = ((n : ℝ)⁻¹ * g (θ^[n] x)) ^ r := by
        dsimp only [g]
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (hh_nn _) _),
          ← Real.rpow_mul (hh_nn _), inv_mul_cancel₀ hr0.ne', Real.rpow_one,
          Real.rpow_neg (by positivity), Real.inv_rpow (by positivity)]
      rw [hpow_eq]
      exact Real.rpow_le_rpow
        (mul_nonneg (by positivity) (Real.rpow_nonneg (hh_nn _) _)) habs hr0.le
    rw [hx_lim] at hbdd; simp at hbdd
  exact absurd (ae_iff.mp hfalse) (by simp)

end RokhlinSeriesAndConze2

end Papers.arxiv_2401_00567
