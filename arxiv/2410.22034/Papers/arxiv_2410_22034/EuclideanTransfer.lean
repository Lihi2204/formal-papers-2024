module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Marks, Dino Rossegger, Theodore
   Slaman, "Hausdorff dimension and countable Borel equivalence relations", arXiv:2410.22034,
   https://arxiv.org/abs/2410.22034, DOI: https://doi.org/10.1090/proc/17496. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.BinaryExpansion
public import PaperLib.MeasureTheory.Geometric.GaugeHausdorff
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2410_22034.ComeagerAntichain
public import Papers.arxiv_2410_22034.GaugesAndMeasure

import Mathlib.MeasureTheory.Measure.Regular

/-!
# Euclidean Transfer, Gauge Covering Bounds, and Unit-Cube Corollaries

Section 4 of Marks, Rossegger, and Slaman, *Hausdorff dimension and countable Borel equivalence
relations* (arXiv:2410.22034): right-continuous inverse covering transfer (`prop:gauge_cover`),
Borel isomorphism between Cantor space and `[0, 1]^n` (`prop:cantortounit`), and closed smooth
subsets / antichains of full Hausdorff dimension in `[0, 1]^n` (`cor:unitinterval`).

## Main declarations

- `gaugeRightInv`, `gaugeRightInv_comp_self`, `gaugeRightInv_rpow_inv`,
  `gaugeHausdorffMeasure_image_le_of_cover`, `gaugeHausdorffMeasure_image_le_of_cover_id`
- `unitCube`, `isClosed_unitCube`, `isCompact_unitCube`, `measurableSet_unitCube`,
  `cantorEventuallyConst`, `cantorToUnitInterval`, `unitIntervalToCantor`
- `cantorInterleave`, `cantorToUnitCube`, `unitCubeToCantor`, `borel_equiv_cantor_unitCube`
- `dimH_unitCube`, `exists_closed_antichain_unitCube_of_higherOrder`,
  `exists_closed_smooth_unitCube_of_higherOrder`, `exists_closed_antichain_unitCube_dimH`,
  `exists_closed_smooth_unitCube_dimH`

## Source correspondence & errata

- `main.tex`: Section 4 (`prop:gauge_cover`, `prop:cantortounit`,
  `cor:unitinterval`, and the final quasi-order corollary).
- `Papers/arxiv_2410_22034/Errata.lean`: formalizes the repaired Section 4 statements (`2^n`
  multiplicity and nonempty-set hypothesis in `prop:cantortounit`, `[0, 1]^n` in
  `cor:unitinterval`).
-/

open Filter MeasureTheory PiNat Set TauCeti.Probability Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_22034

open scoped Papers.arxiv_2410_22034

public section

/-! ### Generalized Right-Continuous Inverse and Covering Bound (`prop:gauge_cover`) -/

section GaugeCover

/-- Right-continuous generalized inverse of `h : ℝ → ℝ`, returning `0` on `(-∞, 0]` and
`MeasureTheory.gaugeInv h y` on `(0, ∞)`. -/
@[expose] noncomputable def gaugeRightInv (h : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y ≤ 0 then 0 else MeasureTheory.gaugeInv h y

/-- Definitional unfolding of `gaugeRightInv`. -/
theorem gaugeRightInv_def (h : ℝ → ℝ) (y : ℝ) :
    gaugeRightInv h y = if y ≤ 0 then 0 else MeasureTheory.gaugeInv h y := rfl

/-- `gaugeRightInv h y` is always nonnegative. -/
theorem gaugeRightInv_nonneg (h : ℝ → ℝ) (y : ℝ) : 0 ≤ gaugeRightInv h y := by
  rw [gaugeRightInv_def]; split_ifs; exacts [le_rfl, MeasureTheory.gaugeInv_nonneg h y]

/-- For `y ≤ 0`, `gaugeRightInv h y = 0`. -/
@[simp] theorem gaugeRightInv_of_nonpos (h : ℝ → ℝ) {y : ℝ} (hy : y ≤ 0) :
    gaugeRightInv h y = 0 := by simp [gaugeRightInv_def, hy]

/-- For `0 < y`, `gaugeRightInv h y = MeasureTheory.gaugeInv h y`. -/
theorem gaugeRightInv_of_pos (h : ℝ → ℝ) {y : ℝ} (hy : 0 < y) :
    gaugeRightInv h y = MeasureTheory.gaugeInv h y := by simp [gaugeRightInv_def, not_le.mpr hy]

/-- On `[0, ∞)`, `gaugeRightInv h` is a left inverse to any strictly increasing `h` with
`h 0 = 0`. -/
theorem gaugeRightInv_comp_self {h : ℝ → ℝ} (hh_strict : StrictMonoOn h (Set.Ici 0))
    (hh_zero : h 0 = 0) {t : ℝ} (ht : 0 ≤ t) : gaugeRightInv h (h t) = t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [hh_zero]
  · rw [gaugeRightInv_of_pos h (hh_zero ▸ hh_strict le_rfl ht ht_pos)]
    exact MeasureTheory.gaugeInv_apply_eq (hh_strict.mono fun _ hx ↦ le_of_lt hx) ht_pos

/-- Monotonicity bound: if `h` is strictly increasing on `[0, ∞)` with `h 0 = 0`, `0 ≤ d`,
and `y ≤ h d`, then `gaugeRightInv h y ≤ d`. -/
theorem gaugeRightInv_le_of_le {h : ℝ → ℝ} (hh_strict : StrictMonoOn h (Set.Ici 0))
    (hh_zero : h 0 = 0) {y d : ℝ} (hd : 0 ≤ d) (hyd : y ≤ h d) : gaugeRightInv h y ≤ d := by
  by_cases hy : y ≤ 0
  · rw [gaugeRightInv_of_nonpos h hy]; exact hd
  · have hy_pos : 0 < y := not_le.mp hy
    have hd_pos : 0 < d := by
      by_contra hd0; rw [le_antisymm (not_lt.mp hd0) hd, hh_zero] at hyd; exact hy_pos.not_ge hyd
    rw [gaugeRightInv_of_pos h hy_pos]
    exact (MeasureTheory.gaugeInv_mono (hh_strict.monotoneOn.mono fun _ hx ↦ le_of_lt hx)
      (by linarith : 0 < d + 1) hyd (hh_strict hd (by linarith : (0 : ℝ) ≤ d + 1)
        (lt_add_one d))).trans_eq
      (MeasureTheory.gaugeInv_apply_eq (hh_strict.mono fun _ hx ↦ le_of_lt hx) hd_pos)

/-- On `[0, ∞)`, `gaugeRightInv id y = y`. -/
@[simp] theorem gaugeRightInv_id {y : ℝ} (hy : 0 ≤ y) : gaugeRightInv id y = y :=
  gaugeRightInv_comp_self (fun _ _ _ _ hab ↦ hab) rfl hy

/-- On `[0, ∞)`, `gaugeRightInv (fun t ↦ t ^ (1 / n)) y = y ^ n` for `n > 0`. -/
theorem gaugeRightInv_rpow_inv {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 ≤ y) :
    gaugeRightInv (fun t : ℝ ↦ t ^ (1 / (n : ℝ))) y = y ^ n := by
  rcases hy.eq_or_lt with rfl | hy_pos
  · simp [hn.ne']
  · rw [gaugeRightInv_of_pos _ hy_pos, MeasureTheory.gaugeInv_rpow (by positivity) hy_pos,
      one_div_one_div, Real.rpow_natCast]

/-- Natural power `t ↦ t ^ n` is a gauge function for `n > 0`. -/
theorem isGauge_pow {n : ℕ} (hn : 0 < n) : IsGauge (fun t : ℝ ↦ t ^ n) :=
  ⟨fun _ ha _ _ hab ↦ pow_le_pow_left₀ ha hab n,
    fun _ _ ↦ (continuous_pow n).continuousWithinAt, zero_pow hn.ne', fun _ ht ↦ pow_pos ht n⟩

/-- Precomposition by `t ↦ t ^ n` preserves `IsGauge` for `n > 0`. -/
theorem IsGauge.comp_pow {g : ℝ → ℝ} (hg : IsGauge g) {n : ℕ} (hn : 0 < n) :
    IsGauge (fun t : ℝ ↦ g (t ^ n)) := hg.comp (isGauge_pow hn)

private lemma gaugeWeight_congr_pos {g₁ g₂ : ℝ → ℝ} (h : ∀ t, 0 < t → g₁ t = g₂ t) :
    gaugeWeight g₁ = gaugeWeight g₂ := by
  funext d; rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · rcases eq_or_ne d ⊤ with rfl | hdtop
    · simp
    · rw [gaugeWeight_eq_ofReal _ hd0 hdtop, gaugeWeight_eq_ofReal _ hd0 hdtop,
        h d.toReal (ENNReal.toReal_pos hd0 hdtop)]

private lemma gaugeWeight_comp_gaugeRightInv_id {g : ℝ → ℝ} :
    gaugeWeight (g ∘ gaugeRightInv id) = gaugeWeight g :=
  gaugeWeight_congr_pos fun _ ht ↦ by simp [gaugeRightInv_id ht.le]

/-- Every singleton has `gaugeHausdorffMeasure` zero for any gauge function. -/
@[simp] theorem gaugeHausdorffMeasure_singleton' {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (g : ℝ → ℝ) (x : X) : gaugeHausdorffMeasure g ({x} : Set X) = 0 := by
  rw [← nonpos_iff_eq_zero, gaugeHausdorffMeasure_apply]
  refine iSup₂_le fun r _ ↦ iInf₂_le_of_le (fun _ ↦ {x})
    (subset_iUnion (fun _ : ℕ ↦ ({x} : Set X)) 0) <| iInf_le_of_le (fun _ ↦ ?_) ?_ <;> simp

/-- Every countable set has `gaugeHausdorffMeasure` zero for any gauge function. -/
theorem gaugeHausdorffMeasure_eq_zero_of_countable {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (g : ℝ → ℝ) {S : Set X} (hS : S.Countable) :
    gaugeHausdorffMeasure g S = 0 :=
  let _ : NullSingletonClass (gaugeHausdorffMeasure g : Measure X) :=
    ⟨gaugeHausdorffMeasure_singleton' g⟩
  hS.measure_zero _

/-- Isometries preserve `gaugeHausdorffMeasure` for any gauge function `g` with `IsGauge g`. -/
theorem gaugeHausdorffMeasure_image_isometry {X Y : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {g : ℝ → ℝ} (hg : IsGauge g) {φ : X → Y} (hφ : Isometry φ) (s : Set X) :
    gaugeHausdorffMeasure g (φ '' s) = gaugeHausdorffMeasure g s := by
  have hm : Monotone (gaugeWeight g) := gaugeWeight_mono (hg.monotoneOn.mono fun _ hx ↦ le_of_lt hx)
  rw [gaugeHausdorffMeasure_def, gaugeHausdorffMeasure_def]; simp only [← OuterMeasure.coe_mkMetric]
  exact congrArg (fun μ : OuterMeasure X ↦ μ s)
    (OuterMeasure.isometry_comap_mkMetric (gaugeWeight g) hφ (Or.inl hm))

/-- **Covering transfer (`prop:gauge_cover`)**: if `f : X₁ → X₂` sends every bounded set `A` into
the union of at most `k` sets of extended diameter at most `ENNReal.ofReal (h (Metric.diam A))`,
then `gaugeHausdorffMeasure (g ∘ gaugeRightInv h) (f '' B) ≤ k * gaugeHausdorffMeasure g B`. -/
theorem gaugeHausdorffMeasure_image_le_of_cover
    {X₁ X₂ : Type*} [MetricSpace X₁] [MeasurableSpace X₁] [BorelSpace X₁]
    [MetricSpace X₂] [MeasurableSpace X₂] [BorelSpace X₂]
    {g : ℝ → ℝ} (hg : IsGauge g) {h : ℝ → ℝ}
    (hh_strict : StrictMonoOn h (Set.Ici 0)) (hh_cont : ContinuousOn h (Set.Ici 0))
    (hh_zero : h 0 = 0) {k : ℕ} {f : X₁ → X₂}
    (hf : ∀ A : Set X₁, Bornology.IsBounded A → ∃ V : Fin k → Set X₂, f '' A ⊆ ⋃ j, V j ∧
      ∀ j, Metric.ediam (V j) ≤ ENNReal.ofReal (h (Metric.diam A))) (B : Set X₁) :
    gaugeHausdorffMeasure (g ∘ gaugeRightInv h) (f '' B) ≤
      (k : ℝ≥0∞) * gaugeHausdorffMeasure g B := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rcases B.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
    · simp
    · obtain ⟨V, hV, -⟩ := hf {x₀} Bornology.isBounded_singleton
      obtain ⟨j, _⟩ := mem_iUnion.mp (hV ⟨x₀, rfl, rfl⟩); exact Fin.elim0 j
  · rw [gaugeHausdorffMeasure_apply]; refine iSup₂_le fun r hr ↦ ?_
    have h0 : Filter.Tendsto h (𝓝[>] 0) (𝓝 0) := by
      simpa [hh_zero] using (hh_cont 0 le_rfl).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have htend : Filter.Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (h δ)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h0
    have hmem_gt : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := (hmem_gt.and (htend.eventually (gt_mem_nhds hr))).exists
    have hle_inf :
        ⨅ (s : ℕ → Set X₂) (_ : f '' B ⊆ ⋃ m, s m) (_ : ∀ m, Metric.ediam (s m) ≤ r),
          ∑' m, ⨆ _ : (s m).Nonempty, gaugeWeight (g ∘ gaugeRightInv h) (Metric.ediam (s m)) ≤
        (k : ℝ≥0∞) * ⨅ (t : ℕ → Set X₁) (_ : B ⊆ ⋃ n, t n)
          (_ : ∀ n, Metric.ediam (t n) ≤ ENNReal.ofReal δ),
            ∑' n, ⨆ _ : (t n).Nonempty, gaugeWeight g (Metric.ediam (t n)) := by
      simp_rw [ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.mpr hk_pos.ne') (ENNReal.natCast_ne_top k)]
      refine le_iInf fun t ↦ le_iInf fun hBt ↦ le_iInf fun ht_diam ↦ ?_
      choose V hV_cov hV_diam using fun n ↦ hf (t n)
        (Metric.isBounded_iff_ediam_ne_top.mpr ((ht_diam n).trans_lt ENNReal.ofReal_lt_top).ne)
      let s : ℕ → Set X₂ := fun m ↦ V (m / k) ⟨m % k, Nat.mod_lt m hk_pos⟩
      have hs_cov : f '' B ⊆ ⋃ m, s m := by
        rintro _ ⟨x, hxB, rfl⟩; obtain ⟨n, hxn⟩ := mem_iUnion.mp (hBt hxB)
        obtain ⟨j, hfxj⟩ := mem_iUnion.mp (hV_cov n ⟨x, hxn, rfl⟩)
        exact mem_iUnion.mpr ⟨n * k + j.1, by
          simpa [s, show (n * k + j.1) / k = n by rw [mul_comm n k, Nat.mul_add_div hk_pos,
              Nat.div_eq_of_lt j.2, add_zero],
            show (n * k + j.1) % k = j.1 by rw [mul_comm n k, Nat.mul_add_mod,
              Nat.mod_eq_of_lt j.2]] using hfxj⟩
      have hs_diam : ∀ m, Metric.ediam (s m) ≤ r := fun m ↦
        (hV_diam (m / k) ⟨m % k, Nat.mod_lt m hk_pos⟩).trans ((ENNReal.ofReal_le_ofReal
          (hh_strict.monotoneOn Metric.diam_nonneg hδ_pos.le
            (ENNReal.toReal_le_of_le_ofReal hδ_pos.le (ht_diam (m / k))))).trans hδ_lt.le)
      refine iInf_le_of_le s <| iInf_le_of_le hs_cov <| iInf_le_of_le hs_diam ?_
      let e : ℕ ≃ ℕ × Fin k :=
        { toFun := fun m ↦ (m / k, ⟨m % k, Nat.mod_lt m hk_pos⟩), invFun := fun p ↦ p.1 * k + p.2.1
          left_inv := fun m ↦ by simp only; rw [mul_comm, Nat.div_add_mod]
          right_inv := fun ⟨n, j⟩ ↦ by ext <;> dsimp only <;>
            [rw [mul_comm n k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt j.2, add_zero];
             rw [mul_comm n k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]] }
      have hswap : (∑' m : ℕ, ⨆ _ : (s m).Nonempty,
            gaugeWeight (g ∘ gaugeRightInv h) (Metric.ediam (s m))) =
          ∑' p : ℕ × Fin k, ⨆ _ : (V p.1 p.2).Nonempty,
            gaugeWeight (g ∘ gaugeRightInv h) (Metric.ediam (V p.1 p.2)) :=
        e.tsum_eq (fun p : ℕ × Fin k ↦ ⨆ _ : (V p.1 p.2).Nonempty,
          gaugeWeight (g ∘ gaugeRightInv h) (Metric.ediam (V p.1 p.2)))
      have htsum_eq : (∑' m : ℕ, ⨆ _ : (s m).Nonempty,
            gaugeWeight (g ∘ gaugeRightInv h) (Metric.ediam (s m))) =
          ∑' n : ℕ, ∑ j : Fin k, ⨆ _ : (V n j).Nonempty,
            gaugeWeight (g ∘ gaugeRightInv h) (Metric.ediam (V n j)) := by
        rw [hswap, tsum_prod']; exact tsum_congr fun n ↦ tsum_fintype _
      rw [htsum_eq, ← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun n ↦ ?_
      have hterm : ∀ j : Fin k, (⨆ _ : (V n j).Nonempty,
          gaugeWeight (g ∘ gaugeRightInv h) (Metric.ediam (V n j))) ≤
            ⨆ _ : (t n).Nonempty, gaugeWeight g (Metric.ediam (t n)) := fun j ↦ iSup_le fun _ ↦ by
        rcases (zero_le : (0 : ℝ≥0∞) ≤ Metric.ediam (V n j)).eq_or_lt with hed0 | hed_pos
        · simp [← hed0]
        · have hed_le := hV_diam n j
          have h_pos_h : 0 < h (Metric.diam (t n)) := by
            by_contra hle0; rw [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hle0)] at hed_le
            exact hed_pos.ne' (le_antisymm hed_le zero_le)
          have hd_pos : 0 < Metric.diam (t n) := by
            by_contra hd0; rw [le_antisymm (not_lt.mp hd0) Metric.diam_nonneg, hh_zero] at h_pos_h
            exact lt_irrefl 0 h_pos_h
          have htn_ne : (t n).Nonempty := by
            by_contra hemp; rw [not_nonempty_iff_eq_empty.mp hemp, Metric.diam_empty] at hd_pos
            exact lt_irrefl 0 hd_pos
          rw [iSup_pos htn_ne,
            gaugeWeight_eq_ofReal _ hed_pos.ne' (hed_le.trans_lt ENNReal.ofReal_lt_top).ne,
            gaugeWeight_eq_ofReal _ (fun h0 ↦ hd_pos.ne' (by simp [Metric.diam, h0]))
              ((ht_diam n).trans_lt ENNReal.ofReal_lt_top).ne]
          exact ENNReal.ofReal_le_ofReal (hg.monotoneOn (gaugeRightInv_nonneg h _)
            Metric.diam_nonneg (gaugeRightInv_le_of_le hh_strict hh_zero Metric.diam_nonneg
              (ENNReal.toReal_le_of_le_ofReal h_pos_h.le hed_le)))
      exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    refine hle_inf.trans ?_; gcongr; rw [gaugeHausdorffMeasure_apply]
    exact le_iSup₂_of_le (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ_pos) le_rfl

/-- Identity specialization (`h = id`) of `gaugeHausdorffMeasure_image_le_of_cover`. -/
theorem gaugeHausdorffMeasure_image_le_of_cover_id
    {X₁ X₂ : Type*} [MetricSpace X₁] [MeasurableSpace X₁] [BorelSpace X₁]
    [MetricSpace X₂] [MeasurableSpace X₂] [BorelSpace X₂]
    {g : ℝ → ℝ} (hg : IsGauge g) {k : ℕ} {f : X₁ → X₂}
    (hf : ∀ A : Set X₁, Bornology.IsBounded A → ∃ V : Fin k → Set X₂, f '' A ⊆ ⋃ j, V j ∧
      ∀ j, Metric.ediam (V j) ≤ ENNReal.ofReal (Metric.diam A)) (B : Set X₁) :
    gaugeHausdorffMeasure g (f '' B) ≤ (k : ℝ≥0∞) * gaugeHausdorffMeasure g B := by
  have h := gaugeHausdorffMeasure_image_le_of_cover hg (h := id)
    (fun _ _ _ _ hab ↦ hab) continuous_id.continuousOn rfl hf B
  simpa [gaugeHausdorffMeasure_def, gaugeWeight_comp_gaugeRightInv_id] using h

end GaugeCover

/-! ### Unit Cube and Case `n = 1` Borel Isomorphism (`prop:cantortounit`) -/

section UnitCubeAndDimOne

/-- The unit cube `[0, 1]^n` in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def unitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `unitCube`. -/
theorem unitCube_def (n : ℕ) :
    unitCube n = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1} := rfl

/-- Membership characterization for `unitCube n`. -/
@[simp, grind =] theorem mem_unitCube_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitCube n ↔ ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- `unitCube n` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_unitCube (n : ℕ) : IsClosed (unitCube n) := by
  rw [show unitCube n = ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹'
    Set.Icc (0 : ℝ) 1 by ext; simp]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

/-- `unitCube n` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_unitCube (n : ℕ) : IsCompact (unitCube n) := by
  rw [show unitCube n = WithLp.toLp 2 '' (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) from
    Set.ext fun x ↦ by simp only [mem_unitCube_iff, mem_image, mem_univ_pi]; exact
      ⟨fun hx ↦ ⟨WithLp.ofLp x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy⟩]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

/-- `unitCube n` is Borel measurable in `EuclideanSpace ℝ (Fin n)`. -/
@[measurability] theorem measurableSet_unitCube (n : ℕ) : MeasurableSet (unitCube n) :=
  (isClosed_unitCube n).measurableSet

/-- The set of eventually constant infinite binary sequences in Cantor space `ℕ → Bool`. -/
@[expose] def cantorEventuallyConst : Set (ℕ → Bool) :=
  {α : ℕ → Bool | ∃ m : ℕ, ∀ k ≥ m, α k = α m}

/-- Definitional unfolding of `cantorEventuallyConst`. -/
theorem cantorEventuallyConst_def :
    cantorEventuallyConst = {α : ℕ → Bool | ∃ m : ℕ, ∀ k ≥ m, α k = α m} := rfl

/-- Membership characterization for `cantorEventuallyConst`. -/
@[simp, grind =] theorem mem_cantorEventuallyConst_iff {α : ℕ → Bool} :
    α ∈ cantorEventuallyConst ↔ ∃ m : ℕ, ∀ k ≥ m, α k = α m := Iff.rfl

/-- `cantorEventuallyConst` is countable. -/
theorem countable_cantorEventuallyConst : cantorEventuallyConst.Countable := by
  refine (Set.countable_range
    (fun p : List Bool × Bool ↦ PiNat.prependWord p.1 (fun _ ↦ p.2))).mono fun α ⟨m, hm⟩ ↦ ?_
  refine ⟨(List.ofFn fun i : Fin m ↦ α i, α m), funext fun k ↦ ?_⟩
  dsimp only; rcases lt_or_ge k m with hk | hk
  · rw [PiNat.prependWord_apply_of_lt (by simpa using hk), List.getElem_ofFn]
  · rw [PiNat.prependWord_apply_of_le (by simpa using hk), hm k hk]

private lemma prob_shift_iterate_apply (n k : ℕ) (x : ℕ → Bool) :
    (shift Bool)^[n] x k = x (k + n) := by
  induction n generalizing x with
  | zero => rfl | succ n ih => rw [Function.iterate_succ_apply, ih, shift_apply, Nat.add_assoc]

private lemma notMem_cantorEventuallyConst_exists {α : ℕ → Bool}
    (hα : α ∉ cantorEventuallyConst) (m : ℕ) :
    (∃ k ≥ m, α k = false) ∧ (∃ k ≥ m, α k = true) := by
  obtain ⟨k, hkm, hk⟩ := (by simpa [cantorEventuallyConst] using hα : ∀ n, ∃ k ≥ n, α k ≠ α n) m
  cases hm_val : α m
  · exact ⟨⟨m, le_rfl, hm_val⟩, ⟨k, hkm, Bool.eq_true_of_ne_false (by simpa [hm_val] using hk)⟩⟩
  · exact ⟨⟨k, hkm, Bool.eq_false_iff.mpr (by simpa [hm_val] using hk)⟩, ⟨m, le_rfl, hm_val⟩⟩

private lemma binaryCantorToReal_zero_bit {γ : ℕ → Bool} (b : Bool) (h0 : γ 0 = b) :
    binaryCantorToReal γ = (if b then 2⁻¹ else 0) + binaryCantorToReal (shift Bool γ) / 2 := by
  have hmem : γ ∈ PiNat.wordCylinder [b] := PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ by
    obtain rfl : i = 0 := by simp at hi; omega
    exact h0
  have hd := binaryCantorToReal_of_mem_wordCylinder hmem
  cases b <;> simp [hd, binaryWordToNat_cons, binaryWordToNat_nil]

private lemma list_ofFn_succ_eq (α : ℕ → Bool) (n : ℕ) :
    (List.ofFn fun i : Fin (n + 1) ↦ α i) = (List.ofFn fun i : Fin n ↦ α i) ++ [α n] := by
  rw [List.ofFn_succ', List.concat_eq_append, Fin.val_last]; simp_rw [Fin.val_castSucc]

private lemma binaryCantorToReal_ofFn {α : ℕ → Bool} (n : ℕ) :
    binaryCantorToReal α = (binaryWordToNat (List.ofFn fun i : Fin (n + 1) ↦ α i) : ℝ) /
      (2 : ℝ) ^ (n + 1) + binaryCantorToReal ((shift Bool)^[n + 1] α) / (2 : ℝ) ^ (n + 1) := by
  have h := binaryCantorToReal_of_mem_wordCylinder
    (PiNat.mem_wordCylinder_iff.mpr fun i _ ↦ by rw [List.getElem_ofFn] :
      α ∈ PiNat.wordCylinder (List.ofFn fun i : Fin (n + 1) ↦ α i))
  simpa using h

private lemma binaryCantorToReal_pos_of_eq_true {δ : ℕ → Bool} {n : ℕ} (hn : δ n = true) :
    0 < binaryCantorToReal δ := by
  let w : List Bool := List.ofFn fun i : Fin (n + 1) ↦ δ i
  have hval_pos : 1 ≤ binaryWordToNat w := by
    dsimp [w]; rw [list_ofFn_succ_eq, binaryWordToNat_append_singleton, hn]; simp only [↓reduceIte]
    omega
  rw [binaryCantorToReal_ofFn n]
  linarith [div_nonneg (binaryCantorToReal_mem_Icc ((shift Bool)^[n + 1] δ)).1
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1)),
    div_pos (zero_lt_one.trans_le (by exact_mod_cast hval_pos : (1 : ℝ) ≤ binaryWordToNat w))
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n + 1))]

private lemma binaryCantorToReal_lt_one_of_eq_false' {α : ℕ → Bool} {n : ℕ} (hn : α n = false) :
    binaryCantorToReal α < 1 := by
  let w : List Bool := List.ofFn fun i : Fin (n + 1) ↦ α i
  have hval_lt : binaryWordToNat w < 2 ^ (n + 1) - 1 := by
    have h1 := binaryWordToNat_lt_two_pow (List.ofFn fun i : Fin n ↦ α i)
    rw [List.length_ofFn] at h1
    dsimp [w]; rw [list_ofFn_succ_eq, binaryWordToNat_append_singleton, hn]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, pow_succ']; omega
  have hnat : (binaryWordToNat w : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 1) - 1 := by
    have hcast : ((binaryWordToNat w + 1 : ℕ) : ℝ) ≤ ((2 ^ (n + 1) - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hval_lt
    rwa [Nat.cast_add, Nat.cast_one, Nat.cast_sub (Nat.one_le_pow _ _ (by omega)),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
  rw [binaryCantorToReal_ofFn n]
  have htail := (binaryCantorToReal_mem_Icc ((shift Bool)^[n + 1] α)).2
  have hdiv : (binaryWordToNat w : ℝ) / (2 : ℝ) ^ (n + 1) +
      binaryCantorToReal ((shift Bool)^[n + 1] α) / (2 : ℝ) ^ (n + 1) ≤
        ((2 : ℝ) ^ (n + 1) - 1) / (2 : ℝ) ^ (n + 1) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  exact hdiv.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))

private lemma eq_of_binaryCantorToReal_eq_of_notMem {α β : ℕ → Bool}
    (hα : α ∉ cantorEventuallyConst) (heq : binaryCantorToReal α = binaryCantorToReal β) :
    α = β := by
  by_contra hne; let n := PiNat.firstDiff α β; let w : List Bool := (PiNat.res α n).reverse
  have hdα := binaryCantorToReal_of_mem_wordCylinder
    (by rw [PiNat.wordCylinder_reverse_res]; exact PiNat.self_mem_cylinder α n :
      α ∈ PiNat.wordCylinder (PiNat.res α n).reverse)
  have hdβ := binaryCantorToReal_of_mem_wordCylinder
    (by rw [PiNat.wordCylinder_reverse_res]
        exact fun i hi ↦ (PiNat.apply_eq_of_lt_firstDiff hi).symm :
      β ∈ PiNat.wordCylinder (PiNat.res α n).reverse)
  rw [heq, hdβ, show w.length = n by simp [w]] at hdα
  have hshift : binaryCantorToReal ((shift Bool)^[n] α) =
      binaryCantorToReal ((shift Bool)^[n] β) :=
    (div_left_inj₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n).ne').mp (by linarith)
  have hdiff := PiNat.apply_firstDiff_ne hne
  have hnot := notMem_cantorEventuallyConst_exists hα (n + 1)
  cases hαn : α n
  · rw [hαn] at hdiff; have hβn : β n = true := Bool.eq_true_of_ne_false (Ne.symm hdiff)
    obtain ⟨k, hk_ge, hk⟩ := hnot.1; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk_ge
    have ha0 := binaryCantorToReal_zero_bit false (γ := (shift Bool)^[n] α)
      (by rw [prob_shift_iterate_apply, zero_add, hαn])
    have hb0 := binaryCantorToReal_zero_bit true (γ := (shift Bool)^[n] β)
      (by rw [prob_shift_iterate_apply, zero_add, hβn])
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at ha0 hb0
    have hlt := binaryCantorToReal_lt_one_of_eq_false' (α := shift Bool ((shift Bool)^[n] α))
      (n := j) (by rw [shift_apply, prob_shift_iterate_apply,
        show j + 1 + n = n + 1 + j by omega, hk])
    linarith [(binaryCantorToReal_mem_Icc (shift Bool ((shift Bool)^[n] β))).1]
  · rw [hαn] at hdiff; have hβn : β n = false := Bool.eq_false_iff.mpr (Ne.symm hdiff)
    obtain ⟨k, hk_ge, hk⟩ := hnot.2; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk_ge
    have ha0 := binaryCantorToReal_zero_bit true (γ := (shift Bool)^[n] α)
      (by rw [prob_shift_iterate_apply, zero_add, hαn])
    have hb0 := binaryCantorToReal_zero_bit false (γ := (shift Bool)^[n] β)
      (by rw [prob_shift_iterate_apply, zero_add, hβn])
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at ha0 hb0
    have hpos_a := binaryCantorToReal_pos_of_eq_true (δ := shift Bool ((shift Bool)^[n] α))
      (n := j) (by rw [shift_apply, prob_shift_iterate_apply,
        show j + 1 + n = n + 1 + j by omega, hk])
    linarith [(binaryCantorToReal_mem_Icc (shift Bool ((shift Bool)^[n] β))).2]

private lemma realToCantor_binaryCantorToReal_of_notMem {α : ℕ → Bool}
    (hα : α ∉ cantorEventuallyConst) : realToCantor (binaryCantorToReal α) = α := by
  have hnot := notMem_cantorEventuallyConst_exists hα; obtain ⟨n, _, hn⟩ := (hnot 0).1
  have hmem_Ico : binaryCantorToReal α ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨(binaryCantorToReal_mem_Icc α).1, binaryCantorToReal_lt_one_of_eq_false' hn⟩
  ext m; let wm : List Bool := List.ofFn fun i : Fin (m + 1) ↦ α i
  have hcyl : realToCantor (binaryCantorToReal α) ∈ PiNat.wordCylinder wm := by
    rw [realToCantor_mem_wordCylinder_iff_of_mem_Ico hmem_Ico]
    have hd := binaryCantorToReal_ofFn (α := α) m; rw [List.length_ofFn]; refine ⟨?_, ?_⟩
    · rw [hd]; linarith [div_nonneg (binaryCantorToReal_mem_Icc ((shift Bool)^[m + 1] α)).1
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1))]
    · obtain ⟨k, hkm, hk⟩ := (hnot (m + 1)).1; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkm
      have htail_lt := binaryCantorToReal_lt_one_of_eq_false' (α := (shift Bool)^[m + 1] α)
        (n := j) (by rw [prob_shift_iterate_apply, add_comm]; exact hk)
      rw [hd, add_div]; gcongr
  have hm_eq := PiNat.mem_wordCylinder_iff.mp hcyl m
    (by rw [List.length_ofFn]; exact Nat.lt_succ_self m)
  rwa [List.getElem_ofFn] at hm_eq

private lemma binaryWordToNat_replicate_false_concat_true (m : ℕ) :
    binaryWordToNat (List.replicate m false ++ [true]) = 1 := by
  induction m with
  | zero => simp [binaryWordToNat_cons, binaryWordToNat_nil]
  | succ m ih => rw [List.replicate_succ, List.cons_append, binaryWordToNat_cons]; simp [ih]

private lemma infinite_cantorEventuallyConst : Infinite cantorEventuallyConst :=
  Infinite.of_injective (fun m : ℕ ↦ ⟨fun k ↦ decide (k = m), m + 1, fun k hk ↦ by
    simp [show k ≠ m by omega]⟩) fun m₁ m₂ h ↦ by simpa using congrFun (congrArg Subtype.val h) m₁

private lemma infinite_image_cantorEventuallyConst :
    Infinite (binaryCantorToReal '' cantorEventuallyConst) := by
  let f : ℕ → (binaryCantorToReal '' cantorEventuallyConst) := fun m ↦ ⟨(1 / 2 : ℝ) ^ (m + 1),
    ⟨fun k ↦ decide (k = m), ⟨m + 1, fun k hk ↦ by simp [show k ≠ m by omega]⟩, by
      let w : List Bool := List.replicate m false ++ [true]
      have hw : w.length = m + 1 := by simp [w]
      have hmem : (fun k ↦ decide (k = m)) ∈ PiNat.wordCylinder w :=
        PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ by
          rw [hw] at hi; rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with him | rfl
          · rw [List.getElem_append_left (by simpa using him)]; simp [him.ne]
          · rw [List.getElem_append_right (by simp)]; simp
      have hshift : (shift Bool)^[w.length] (fun k ↦ decide (k = m)) = fun _ ↦ false := by
        ext k; rw [prob_shift_iterate_apply, hw]; simp [show k + (m + 1) ≠ m by omega]
      rw [binaryCantorToReal_of_mem_wordCylinder hmem, hshift, binaryCantorToReal_const_false,
        zero_div, add_zero, hw, binaryWordToNat_replicate_false_concat_true m, Nat.cast_one]
      simp [one_div]⟩⟩
  refine Infinite.of_injective f fun m₁ m₂ h ↦ ?_
  have hpow := (pow_right_strictAnti₀ (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).injective
    (congrArg Subtype.val h : (1 / 2 : ℝ) ^ (m₁ + 1) = (1 / 2 : ℝ) ^ (m₂ + 1))
  omega

private noncomputable def cantorEventuallyConstEquiv :
    cantorEventuallyConst ≃ (binaryCantorToReal '' cantorEventuallyConst) := by
  have := countable_cantorEventuallyConst.to_subtype; have := infinite_cantorEventuallyConst
  have := (countable_cantorEventuallyConst.image binaryCantorToReal).to_subtype
  have := infinite_image_cantorEventuallyConst; exact Classical.choice nonempty_equiv_of_countable

/-- Borel bijection from Cantor space `ℕ → Bool` onto `[0, 1]`, agreeing with
`MeasureTheory.binaryCantorToReal` off `cantorEventuallyConst`. -/
noncomputable def cantorToUnitInterval (α : ℕ → Bool) : ℝ := by
  classical exact if h : α ∈ cantorEventuallyConst
    then (cantorEventuallyConstEquiv ⟨α, h⟩ : ℝ) else binaryCantorToReal α

/-- Borel inverse of `cantorToUnitInterval` on `[0, 1]`. -/
noncomputable def unitIntervalToCantor (x : ℝ) : ℕ → Bool := by
  classical exact if h : x ∈ binaryCantorToReal '' cantorEventuallyConst
    then (cantorEventuallyConstEquiv.symm ⟨x, h⟩ : ℕ → Bool) else realToCantor x

/-- Off `cantorEventuallyConst`, `cantorToUnitInterval` equals `binaryCantorToReal`. -/
theorem cantorToUnitInterval_eq_binaryCantorToReal {α : ℕ → Bool}
    (hα : α ∉ cantorEventuallyConst) : cantorToUnitInterval α = binaryCantorToReal α := by
  classical simp [cantorToUnitInterval, hα]

/-- Off `binaryCantorToReal '' cantorEventuallyConst`, `unitIntervalToCantor` equals
`realToCantor`. -/
theorem unitIntervalToCantor_eq_realToCantor {x : ℝ}
    (hx : x ∉ binaryCantorToReal '' cantorEventuallyConst) :
    unitIntervalToCantor x = realToCantor x := by classical simp [unitIntervalToCantor, hx]

/-- `cantorToUnitInterval` always lands in `Set.Icc (0 : ℝ) 1`. -/
theorem cantorToUnitInterval_mem_Icc (α : ℕ → Bool) :
    cantorToUnitInterval α ∈ Set.Icc (0 : ℝ) 1 := by
  classical by_cases hα : α ∈ cantorEventuallyConst
  · simp only [cantorToUnitInterval, hα, ↓reduceDIte]
    exact (cantorEventuallyConstEquiv ⟨α, hα⟩).2.choose_spec.2 ▸ binaryCantorToReal_mem_Icc _
  · rw [cantorToUnitInterval_eq_binaryCantorToReal hα]; exact binaryCantorToReal_mem_Icc α

private lemma cantorToUnitInterval_mem_nonDyadic {α : ℕ → Bool} (hα : α ∉ cantorEventuallyConst) :
    cantorToUnitInterval α ∈ Set.Icc (0 : ℝ) 1 \ binaryCantorToReal '' cantorEventuallyConst := by
  rw [cantorToUnitInterval_eq_binaryCantorToReal hα]
  exact ⟨binaryCantorToReal_mem_Icc α, fun ⟨β, hβ, heq⟩ ↦
    hα (eq_of_binaryCantorToReal_eq_of_notMem hα heq.symm ▸ hβ)⟩

/-- `unitIntervalToCantor` is a left inverse to `cantorToUnitInterval` on `Set.univ`. -/
theorem leftInvOn_unitIntervalToCantor :
    Set.LeftInvOn unitIntervalToCantor cantorToUnitInterval Set.univ := by
  classical intro α _; by_cases hα : α ∈ cantorEventuallyConst
  · have hmem : cantorToUnitInterval α ∈ binaryCantorToReal '' cantorEventuallyConst := by
      simp only [cantorToUnitInterval, hα, ↓reduceDIte]
      exact (cantorEventuallyConstEquiv ⟨α, hα⟩).2
    simp only [unitIntervalToCantor, hmem, ↓reduceDIte]
    rw [show (⟨cantorToUnitInterval α, hmem⟩ : binaryCantorToReal '' cantorEventuallyConst) =
      cantorEventuallyConstEquiv ⟨α, hα⟩ by ext; simp [cantorToUnitInterval, hα],
      Equiv.symm_apply_apply]
  · have hnmem := (cantorToUnitInterval_mem_nonDyadic hα).2
    rw [cantorToUnitInterval_eq_binaryCantorToReal hα] at hnmem ⊢
    rw [unitIntervalToCantor_eq_realToCantor hnmem]
    exact realToCantor_binaryCantorToReal_of_notMem hα

/-- `unitIntervalToCantor` is a right inverse to `cantorToUnitInterval` on `Set.Icc (0 : ℝ) 1`. -/
theorem rightInvOn_unitIntervalToCantor :
    Set.RightInvOn unitIntervalToCantor cantorToUnitInterval (Set.Icc (0 : ℝ) 1) := by
  classical intro x hx; by_cases hxD : x ∈ binaryCantorToReal '' cantorEventuallyConst
  · have hmem : unitIntervalToCantor x ∈ cantorEventuallyConst := by
      simp only [unitIntervalToCantor, hxD, ↓reduceDIte]
      exact (cantorEventuallyConstEquiv.symm ⟨x, hxD⟩).2
    simp only [cantorToUnitInterval, hmem, ↓reduceDIte]
    rw [show (⟨unitIntervalToCantor x, hmem⟩ : cantorEventuallyConst) =
      cantorEventuallyConstEquiv.symm ⟨x, hxD⟩ by ext1; simp [unitIntervalToCantor, hxD],
      Equiv.apply_symm_apply]
  · rw [unitIntervalToCantor_eq_realToCantor hxD]
    have hnmem : realToCantor x ∉ cantorEventuallyConst := fun hmem ↦
      hxD ⟨realToCantor x, hmem, binaryCantorToReal_realToCantor hx⟩
    rw [cantorToUnitInterval_eq_binaryCantorToReal hnmem]; exact binaryCantorToReal_realToCantor hx

/-- `cantorToUnitInterval` is a bijection from `Set.univ` onto `Set.Icc (0 : ℝ) 1`. -/
theorem bijOn_cantorToUnitInterval :
    Set.BijOn cantorToUnitInterval Set.univ (Set.Icc (0 : ℝ) 1) :=
  ⟨fun α _ ↦ cantorToUnitInterval_mem_Icc α, leftInvOn_unitIntervalToCantor.injOn,
    fun y hy ↦ ⟨unitIntervalToCantor y, mem_univ _, rightInvOn_unitIntervalToCantor hy⟩⟩

/-- `cantorToUnitInterval` is Borel measurable. -/
@[fun_prop] theorem measurable_cantorToUnitInterval : Measurable cantorToUnitInterval := by
  classical intro S hS
  rw [show cantorToUnitInterval ⁻¹' S = (cantorToUnitInterval ⁻¹' S ∩ cantorEventuallyConst) ∪
    (binaryCantorToReal ⁻¹' S ∩ cantorEventuallyConstᶜ) from Set.ext fun α ↦ by
      by_cases hα : α ∈ cantorEventuallyConst <;> simp [hα, cantorToUnitInterval]]
  exact (countable_cantorEventuallyConst.mono inter_subset_right).measurableSet.union
    ((measurable_binaryCantorToReal hS).inter countable_cantorEventuallyConst.measurableSet.compl)

/-- `unitIntervalToCantor` is Borel measurable. -/
@[fun_prop] theorem measurable_unitIntervalToCantor : Measurable unitIntervalToCantor := by
  classical intro S hS
  have hD_cnt : (binaryCantorToReal '' cantorEventuallyConst).Countable :=
    countable_cantorEventuallyConst.image binaryCantorToReal
  rw [show unitIntervalToCantor ⁻¹' S =
    (unitIntervalToCantor ⁻¹' S ∩ (binaryCantorToReal '' cantorEventuallyConst)) ∪
      (realToCantor ⁻¹' S ∩ (binaryCantorToReal '' cantorEventuallyConst)ᶜ) from Set.ext fun x ↦ by
        by_cases hx : x ∈ binaryCantorToReal '' cantorEventuallyConst
        · simp [hx]
        · simp [hx, unitIntervalToCantor_eq_realToCantor hx]]
  exact (hD_cnt.mono inter_subset_right).measurableSet.union
    ((measurable_realToCantor hS).inter hD_cnt.measurableSet.compl)

private def natToBinaryWord : ℕ → ℕ → List Bool
  | 0, _ => [] | k + 1, x => natToBinaryWord k (x / 2) ++ [decide (x % 2 = 1)]

private lemma natToBinaryWord_length (k x : ℕ) : (natToBinaryWord k x).length = k := by
  induction k generalizing x with | zero => rfl | succ k ih => simp [natToBinaryWord, ih]

private lemma binaryWordToNat_natToBinaryWord {k x : ℕ} (hx : x < 2 ^ k) :
    binaryWordToNat (natToBinaryWord k x) = x := by
  induction k generalizing x with
  | zero => have hx0 : x = 0 := (by simpa using hx); simp [hx0, natToBinaryWord]
  | succ k ih =>
    have hx2 : x / 2 < 2 ^ k := by rw [pow_succ'] at hx; omega
    rw [natToBinaryWord, binaryWordToNat_append_singleton, ih hx2]
    rcases Nat.mod_two_eq_zero_or_one x with hm | hm <;> simp [hm] <;> omega

private lemma floor_mul_bounds {x L : ℝ} (hx : 0 ≤ x) (hL : 0 < L) :
    (⌊x / L⌋₊ : ℝ) * L ≤ x ∧ x < ((⌊x / L⌋₊ : ℝ) + 1) * L :=
  ⟨(le_div_iff₀ hL).mp (Nat.floor_le (div_nonneg hx hL.le)),
    (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one (x / L))⟩

private lemma cantor_diam_eq_two_pow_of_not_subsingleton {U : Set (ℕ → Bool)}
    (hU_ns : ¬ U.Subsingleton) : ∃ (x₀ : ℕ → Bool) (m : ℕ), x₀ ∈ U ∧
      Metric.diam U = (1 / 2 : ℝ) ^ m ∧ U ⊆ PiNat.cylinder x₀ m := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ PiNat.firstDiff x y = k
  have hP_ne : ∃ k, P k := let ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.mp hU_ns
    ⟨PiNat.firstDiff x y, x, hx, y, hy, hxy, rfl⟩
  let m := Nat.find hP_ne; obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀, hfd₀⟩ := Nat.find_spec hP_ne
  have hU_bdd : Bornology.IsBounded U :=
    let _ := PiNat.boundedSpace_piNatMetricSpace Bool; Bornology.IsBounded.all U
  have hdiam_eq : Metric.diam U = (1 / 2 : ℝ) ^ m := by
    refine le_antisymm (Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_)
      ((by rw [PiNat.dist_eq_of_ne hxy₀, hfd₀] : (1 / 2 : ℝ) ^ m = dist x₀ y₀) ▸
        Metric.dist_le_diam_of_mem hU_bdd hx₀ hy₀)
    rcases eq_or_ne x y with rfl | hxy
    · simp only [dist_self]; positivity
    · rw [PiNat.dist_eq_of_ne hxy]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.find_min' hP_ne ⟨x, hx, y, hy, hxy, rfl⟩)
  refine ⟨x₀, m, hx₀, hdiam_eq, fun x hx ↦ ?_⟩
  rcases eq_or_ne x x₀ with rfl | hxx₀
  · exact PiNat.self_mem_cylinder x m
  · exact (PiNat.mem_cylinder_iff_le_firstDiff hxx₀ m).mpr
      (Nat.find_min' hP_ne ⟨x, hx, x₀, hx₀, hxx₀, rfl⟩)

private lemma binaryCantorToReal_cover_single (U : Set (ℕ → Bool)) :
    ∃ W : Set ℝ, binaryCantorToReal '' U ⊆ W ∧ Metric.ediam W ≤ ENNReal.ofReal (Metric.diam U) := by
  by_cases hU_sub : U.Subsingleton
  · exact ⟨binaryCantorToReal '' U, Subset.rfl, by
      rw [Metric.ediam_subsingleton (hU_sub.image binaryCantorToReal)]; exact zero_le⟩
  · obtain ⟨x₀, m, _, hdiam, hsub⟩ := cantor_diam_eq_two_pow_of_not_subsingleton hU_sub
    let w : List Bool := (PiNat.res x₀ m).reverse; have hw_len : w.length = m := by simp [w]
    refine ⟨Set.Icc ((binaryWordToNat w : ℝ) / (2 : ℝ) ^ m)
        (((binaryWordToNat w : ℝ) + 1) / (2 : ℝ) ^ m), fun _ ⟨y, hyU, hyz⟩ ↦ ?_, ?_⟩
    · have hyw : y ∈ PiNat.wordCylinder w := by
        rw [show w = (PiNat.res x₀ m).reverse from rfl, PiNat.wordCylinder_reverse_res]
        exact hsub hyU
      have htail := binaryCantorToReal_mem_Icc ((shift Bool)^[w.length] y)
      rw [hw_len] at htail; rw [← hyz, binaryCantorToReal_of_mem_wordCylinder hyw, hw_len]
      exact ⟨by linarith [div_nonneg htail.1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)],
        by rw [add_div]; gcongr; exact htail.2⟩
    · rw [Real.ediam_Icc, show (((binaryWordToNat w : ℝ) + 1) / (2 : ℝ) ^ m) -
        ((binaryWordToNat w : ℝ) / (2 : ℝ) ^ m) = (1 / 2 : ℝ) ^ m by rw [one_div, inv_pow]; ring,
        hdiam]

private abbrev NonDyadicUnit :=
  {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1 \ binaryCantorToReal '' cantorEventuallyConst}

private lemma nonDyadicUnit_mem_Ico (y : NonDyadicUnit) : y.1 ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨y.2.1.1, lt_of_le_of_ne y.2.1.2 fun h1 ↦ y.2.2
    ⟨fun _ ↦ true, ⟨0, fun _ _ ↦ rfl⟩, by rw [binaryCantorToReal_const_true, h1]⟩⟩

private lemma realToCantor_cover_bound (U : Set NonDyadicUnit) (_hU : Bornology.IsBounded U) :
    ∃ V : Fin 4 → Set (ℕ → Bool), (fun y : NonDyadicUnit ↦ realToCantor y.1) '' U ⊆ ⋃ j, V j ∧
      ∀ j, Metric.ediam (V j) ≤ ENNReal.ofReal (Metric.diam U) := by
  classical
  by_cases hU_sub : U.Subsingleton
  · refine ⟨fun _ ↦ (fun y : NonDyadicUnit ↦ realToCantor y.1) '' U,
      fun _ hz ↦ mem_iUnion.mpr ⟨0, hz⟩,
      fun _ ↦ by rw [Metric.ediam_subsingleton (hU_sub.image _)]; exact zero_le⟩
  · obtain ⟨y₁, hy₁, y₂, hy₂, hy_ne⟩ := Set.not_subsingleton_iff.mp hU_sub
    have hU_bdd : Bornology.IsBounded U := Metric.isBounded_iff.mpr ⟨1, fun a _ b _ ↦ by
      change dist a.1 b.1 ≤ 1; rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [a.2.1.1, b.2.1.2], by linarith [a.2.1.2, b.2.1.1]⟩⟩
    have hd_pos : 0 < Metric.diam U :=
      lt_of_lt_of_le (dist_pos.mpr hy_ne) (Metric.dist_le_diam_of_mem hU_bdd hy₁ hy₂)
    have hd_le_one : Metric.diam U ≤ 1 := Metric.diam_le_of_forall_dist_le zero_le_one fun a _ b _ ↦
      by change dist a.1 b.1 ≤ 1; rw [Real.dist_eq, abs_le]
         exact ⟨by linarith [a.2.1.1, b.2.1.2], by linarith [a.2.1.2, b.2.1.1]⟩
    have hex : ∃ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) < Metric.diam U :=
      (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds hd_pos)).exists
    let m := Nat.find hex; have hm_lt : (1 / 2 : ℝ) ^ (m + 1) < Metric.diam U := Nat.find_spec hex
    have hm_le : Metric.diam U ≤ (1 / 2 : ℝ) ^ m := by
      cases hm_eq : m with
      | zero => simpa using hd_le_one
      | succ k => exact not_lt.mp (Nat.find_min hex (by change k < m; omega))
    let L : ℝ := (1 / 2 : ℝ) ^ (m + 1); have hL_pos : 0 < L := by positivity
    let a : ℝ := sInf (Subtype.val '' U)
    have ha_nn : 0 ≤ a := le_csInf ⟨y₁.1, y₁, hy₁, rfl⟩ fun _ ⟨y, _, hyx⟩ ↦ hyx ▸ y.2.1.1
    let p : ℕ := ⌊a / L⌋₊
    let V : Fin 4 → Set (ℕ → Bool) := fun j ↦
      if p + j.1 < 2 ^ (m + 1) then PiNat.wordCylinder (natToBinaryWord (m + 1) (p + j.1)) else ∅
    refine ⟨V, ?_, fun j ↦ ?_⟩
    · rintro _ ⟨y, hyU, rfl⟩; have hy_Ico := nonDyadicUnit_mem_Ico y
      have ha_le : a ≤ y.1 := csInf_le ⟨0, fun _ ⟨w, _, hwx⟩ ↦ hwx ▸ w.2.1.1⟩ ⟨y, hyU, rfl⟩
      have hy_le_a : y.1 ≤ a + Metric.diam U := by
        have hle_all : y.1 - Metric.diam U ≤ a := le_csInf ⟨y₁.1, y₁, hy₁, rfl⟩
          fun z ⟨w, hwU, hwz⟩ ↦ by
            have hdist : dist y.1 w.1 ≤ Metric.diam U := Metric.dist_le_diam_of_mem hU_bdd hyU hwU
            rw [Real.dist_eq, abs_le] at hdist; linarith [hwz]
        linarith
      obtain ⟨hp_le, _⟩ := floor_mul_bounds ha_nn hL_pos
      have hy_ub : y.1 < ((p : ℝ) + 3) * L := by
        have h2L : (1 / 2 : ℝ) ^ m = 2 * L := by dsimp [L]; rw [pow_succ']; ring
        linarith [hm_le]
      let q : ℕ := ⌊y.1 / L⌋₊
      have hp_le_q : p ≤ q := Nat.le_floor ((le_div_iff₀ hL_pos).mpr (hp_le.trans ha_le))
      have hq_lt : q < p + 3 := by
        rw [← @Nat.cast_lt ℝ]
        calc (q : ℝ) ≤ y.1 / L := Nat.floor_le (div_nonneg hy_Ico.1 hL_pos.le)
          _ < ((p : ℝ) + 3) * L / L := div_lt_div_of_pos_right hy_ub hL_pos
          _ = (p + 3 : ℕ) := by push_cast; rw [mul_div_cancel_right₀ _ hL_pos.ne']
      obtain ⟨hqL_le, hy_lt_q1⟩ := floor_mul_bounds hy_Ico.1 hL_pos
      have hq_lt_pow : q < 2 ^ (m + 1) := by
        have h1 : ((2 ^ (m + 1) : ℕ) : ℝ) * L = 1 := by
          dsimp [L]; push_cast; rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
        exact_mod_cast (mul_lt_mul_iff_left₀ hL_pos).mp
          (by linarith [hy_Ico.2] : (q : ℝ) * L < ((2 ^ (m + 1) : ℕ) : ℝ) * L)
      refine mem_iUnion.mpr ⟨⟨q - p, by omega⟩, ?_⟩
      simp only [V, Nat.add_sub_cancel' hp_le_q, hq_lt_pow, ↓reduceIte]
      rw [realToCantor_mem_wordCylinder_iff_of_mem_Ico hy_Ico, natToBinaryWord_length,
        binaryWordToNat_natToBinaryWord hq_lt_pow]
      have hL_eq : ∀ z : ℝ, z / (2 : ℝ) ^ (m + 1) = z * L := fun z ↦ by
        simp [L, div_eq_mul_inv, inv_pow]
      rw [hL_eq, hL_eq]; exact ⟨hqL_le, hy_lt_q1⟩
    · dsimp only [V]; split_ifs
      · rw [cantor_ediam_wordCylinder, natToBinaryWord_length]
        exact (show (2⁻¹ : ℝ≥0∞) ^ (m + 1) = ENNReal.ofReal L by
          dsimp [L]; rw [ENNReal.ofReal_pow (by norm_num), one_div,
            ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]) ▸
          ENNReal.ofReal_le_ofReal hm_lt.le
      · simp

private lemma gaugeHausdorffMeasure_eq_of_subset_diff_null {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (g : ℝ → ℝ) {A B : Set X} (hBA : B ⊆ A)
    (hnull : gaugeHausdorffMeasure g (A \ B) = 0) :
    gaugeHausdorffMeasure g A = gaugeHausdorffMeasure g B := by
  have hsub : A ⊆ B ∪ (A \ B) := fun x hx ↦ by
    by_cases hxB : x ∈ B <;> [exact Or.inl hxB; exact Or.inr ⟨hx, hxB⟩]
  exact le_antisymm ((measure_mono hsub).trans ((measure_union_le B (A \ B)).trans_eq
    (by rw [hnull, add_zero]))) (measure_mono hBA)

/-- Forward measure bound for `cantorToUnitInterval`:
`gaugeHausdorffMeasure g (cantorToUnitInterval '' A) ≤ gaugeHausdorffMeasure g A`. -/
theorem gaugeHausdorffMeasure_cantorToUnitInterval_le {g : ℝ → ℝ} (hg : IsGauge g)
    (A : Set (ℕ → Bool)) :
    gaugeHausdorffMeasure g (cantorToUnitInterval '' A) ≤ gaugeHausdorffMeasure g A := by
  let A₀ := A ∩ cantorEventuallyConstᶜ
  have hdiff_sub : cantorToUnitInterval '' A \ cantorToUnitInterval '' A₀ ⊆
      cantorToUnitInterval '' cantorEventuallyConst := by
    rintro _ ⟨⟨α, hxA, rfl⟩, hnot⟩; by_cases hα : α ∈ cantorEventuallyConst
    · exact ⟨α, hα, rfl⟩
    · exact (hnot ⟨α, ⟨hxA, hα⟩, rfl⟩).elim
  have h_eq_img : gaugeHausdorffMeasure g (cantorToUnitInterval '' A) =
      gaugeHausdorffMeasure g (cantorToUnitInterval '' A₀) :=
    gaugeHausdorffMeasure_eq_of_subset_diff_null g (image_mono inter_subset_left)
      (measure_mono_null hdiff_sub (gaugeHausdorffMeasure_eq_zero_of_countable g
        (countable_cantorEventuallyConst.image cantorToUnitInterval)))
  have himg_eq : cantorToUnitInterval '' A₀ = binaryCantorToReal '' A₀ := Set.ext fun _ ↦
    ⟨fun ⟨α, hα, h⟩ ↦ ⟨α, hα, h ▸ (cantorToUnitInterval_eq_binaryCantorToReal hα.2).symm⟩,
     fun ⟨α, hα, h⟩ ↦ ⟨α, hα, h ▸ cantorToUnitInterval_eq_binaryCantorToReal hα.2⟩⟩
  have hcover := gaugeHausdorffMeasure_image_le_of_cover_id hg (k := 1) (f := binaryCantorToReal)
    (fun U _ ↦ let ⟨W, hUW, hWd⟩ := binaryCantorToReal_cover_single U
      ⟨fun _ ↦ W, fun _ hx ↦ mem_iUnion.mpr ⟨0, hUW hx⟩, fun _ ↦ hWd⟩) A₀
  rw [Nat.cast_one, one_mul] at hcover
  rw [h_eq_img, himg_eq]; exact hcover.trans (measure_mono inter_subset_left)

/-- Reverse measure bound for `cantorToUnitInterval`:
`gaugeHausdorffMeasure g A ≤ 4 * gaugeHausdorffMeasure g (cantorToUnitInterval '' A)`. -/
theorem le_four_mul_gaugeHausdorffMeasure_cantorToUnitInterval {g : ℝ → ℝ} (hg : IsGauge g)
    (A : Set (ℕ → Bool)) :
    gaugeHausdorffMeasure g A ≤ 4 * gaugeHausdorffMeasure g (cantorToUnitInterval '' A) := by
  let A₀ := A ∩ cantorEventuallyConstᶜ
  have h_eq_A : gaugeHausdorffMeasure g A = gaugeHausdorffMeasure g A₀ :=
    gaugeHausdorffMeasure_eq_of_subset_diff_null g inter_subset_left
      (measure_mono_null (fun _ hα ↦ by by_contra hnot; exact hα.2 ⟨hα.1, hnot⟩)
        (gaugeHausdorffMeasure_eq_zero_of_countable g countable_cantorEventuallyConst))
  let S : Set NonDyadicUnit := Subtype.val ⁻¹' (cantorToUnitInterval '' A₀)
  have hS_img : Subtype.val '' S = cantorToUnitInterval '' A₀ := image_preimage_eq_iff.mpr
    fun _ ⟨α, ⟨_, hα⟩, hx⟩ ↦ ⟨⟨cantorToUnitInterval α, cantorToUnitInterval_mem_nonDyadic hα⟩, hx⟩
  have hA₀_sub : A₀ = (fun y : NonDyadicUnit ↦ realToCantor y.1) '' S := by
    ext α; constructor
    · intro hα; refine ⟨⟨cantorToUnitInterval α, cantorToUnitInterval_mem_nonDyadic hα.2⟩,
        ⟨α, hα, rfl⟩, ?_⟩
      dsimp only; rw [cantorToUnitInterval_eq_binaryCantorToReal hα.2]
      exact realToCantor_binaryCantorToReal_of_notMem hα.2
    · rintro ⟨y, ⟨β, hβ, hβy⟩, rfl⟩
      have h_eq : realToCantor y.1 = β := by
        rw [← hβy, cantorToUnitInterval_eq_binaryCantorToReal hβ.2]
        exact realToCantor_binaryCantorToReal_of_notMem hβ.2
      change realToCantor y.1 ∈ A₀; rwa [h_eq]
  have hisom : gaugeHausdorffMeasure g S = gaugeHausdorffMeasure g (cantorToUnitInterval '' A₀) :=
    by rw [← hS_img]; exact (gaugeHausdorffMeasure_image_isometry hg isometry_subtype_coe S).symm
  rw [h_eq_A, hA₀_sub]
  calc gaugeHausdorffMeasure g ((fun y : NonDyadicUnit ↦ realToCantor y.1) '' S)
      ≤ ((4 : ℕ) : ℝ≥0∞) * gaugeHausdorffMeasure g S :=
        gaugeHausdorffMeasure_image_le_of_cover_id hg (k := 4)
          (f := fun y : NonDyadicUnit ↦ realToCantor y.1) realToCantor_cover_bound S
    _ = 4 * gaugeHausdorffMeasure g (cantorToUnitInterval '' A₀) := by rw [hisom]; norm_num
    _ ≤ 4 * gaugeHausdorffMeasure g (cantorToUnitInterval '' A) := by
        gcongr; exact inter_subset_left

end UnitCubeAndDimOne

/-! ### Coordinate Interleaving and Arbitrary Dimension `n ≥ 1` (`prop:cantortounit`) -/

section GeneralDimension

/-- Coordinate-interleaving equivalence `(ℕ → Bool) ≃ (Fin n → (ℕ → Bool))` for `0 < n`,
mapping `x` to `i ↦ (k ↦ x (k * n + i.1))`. -/
@[expose] def cantorInterleave (n : ℕ) (hn : 0 < n) : (ℕ → Bool) ≃ (Fin n → (ℕ → Bool)) where
  toFun x i k := x (k * n + i.1)
  invFun y m := y ⟨m % n, Nat.mod_lt m hn⟩ (m / n)
  left_inv x := by ext m; simp only; rw [Nat.div_add_mod']
  right_inv y := by
    ext i k; simp only
    rw [show (⟨(k * n + i.1) % n, Nat.mod_lt (k * n + i.1) hn⟩ : Fin n) = i from
        Fin.ext (by rw [Fin.val_mk, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.2]),
      show (k * n + i.1) / n = k by
        rw [add_comm (k * n) i.1, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt i.2, zero_add]]

/-- Pointwise evaluation of `cantorInterleave`. -/
@[simp, grind =] theorem cantorInterleave_apply {n : ℕ} (hn : 0 < n) (x : ℕ → Bool) (i : Fin n)
    (k : ℕ) : cantorInterleave n hn x i k = x (k * n + i.1) := rfl

/-- Pointwise evaluation of `(cantorInterleave n hn).symm`. -/
@[simp, grind =] theorem cantorInterleave_symm_apply {n : ℕ} (hn : 0 < n)
    (y : Fin n → (ℕ → Bool)) (m : ℕ) :
    (cantorInterleave n hn).symm y m = y ⟨m % n, Nat.mod_lt m hn⟩ (m / n) := rfl

/-- `cantorInterleave n hn` is continuous. -/
@[fun_prop] theorem continuous_cantorInterleave {n : ℕ} (hn : 0 < n) :
    Continuous (cantorInterleave n hn) :=
  continuous_pi fun i ↦ continuous_pi fun k ↦ continuous_apply (k * n + i.1)

/-- `(cantorInterleave n hn).symm` is continuous. -/
@[fun_prop] theorem continuous_cantorInterleave_symm {n : ℕ} (hn : 0 < n) :
    Continuous (cantorInterleave n hn).symm :=
  continuous_pi fun m ↦
    (continuous_apply (m / n)).comp (continuous_apply (⟨m % n, Nat.mod_lt m hn⟩ : Fin n))

/-- `cantorInterleave n hn` is Borel measurable. -/
@[fun_prop] theorem measurable_cantorInterleave {n : ℕ} (hn : 0 < n) :
    Measurable (cantorInterleave n hn) := (continuous_cantorInterleave hn).measurable

/-- `(cantorInterleave n hn).symm` is Borel measurable. -/
@[fun_prop] theorem measurable_cantorInterleave_symm {n : ℕ} (hn : 0 < n) :
    Measurable (cantorInterleave n hn).symm := (continuous_cantorInterleave_symm hn).measurable

private lemma pos_iff_of_le_mul {a b : ℝ≥0∞} {c : ℕ}
    (h1 : a ≤ b) (h2 : b ≤ (c : ℝ≥0∞) * a) : 0 < a ↔ 0 < b :=
  ⟨fun ha ↦ ha.trans_le h1, fun hb ↦ by
    by_contra hle; rw [nonpos_iff_eq_zero.mp (not_lt.mp hle), mul_zero] at h2; exact hb.not_ge h2⟩

private lemma cantorInterleave_cover_bound {n : ℕ} (hn : 0 < n) (U : Set (ℕ → Bool))
    (_hU : Bornology.IsBounded U) :
    ∃ V : Fin (2 ^ n) → Set (Fin n → (ℕ → Bool)), cantorInterleave n hn '' U ⊆ ⋃ j, V j ∧
      ∀ j, Metric.ediam (V j) ≤ ENNReal.ofReal ((Metric.diam U) ^ (1 / (n : ℝ))) := by
  classical
  let e : Fin (2 ^ n) ≃ (Fin n → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
  by_cases hU_sub : U.Subsingleton
  · refine ⟨fun _ ↦ cantorInterleave n hn '' U,
      fun _ hz ↦ mem_iUnion.mpr ⟨(⟨0, pow_pos zero_lt_two n⟩), hz⟩,
      fun _ ↦ by rw [Metric.ediam_subsingleton (hU_sub.image _)]; exact zero_le⟩
  · obtain ⟨x₀, m, _, hdiam, hsub⟩ := cantor_diam_eq_two_pow_of_not_subsingleton hU_sub
    let q : ℕ := m / n
    let V : Fin (2 ^ n) → Set (Fin n → (ℕ → Bool)) := fun j ↦ Set.pi Set.univ fun i ↦
      PiNat.wordCylinder ((PiNat.res (cantorInterleave n hn x₀ i) q).reverse ++ [e j i])
    refine ⟨V, ?_, fun j ↦ ?_⟩
    · rintro _ ⟨y, hyU, rfl⟩
      let b : Fin n → Bool := fun i ↦ cantorInterleave n hn y i q
      refine mem_iUnion.mpr ⟨e.symm b, fun i _ ↦ PiNat.mem_wordCylinder_iff.mpr fun k hk ↦ ?_⟩
      rw [List.length_append, List.length_reverse, PiNat.res_length, List.length_singleton] at hk
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hk_lt | rfl
      · rw [List.getElem_append_left (by simpa using hk_lt)]
        simp only [PiNat.reverse_res, List.getElem_ofFn, cantorInterleave_apply]
        have hlt_m : k * n + i.1 < m := by
          calc k * n + i.1 < k * n + n := Nat.add_lt_add_left i.2 (k * n)
            _ = (k + 1) * n := by ring
            _ ≤ q * n := Nat.mul_le_mul_right n hk_lt
            _ ≤ m := Nat.div_mul_le_self m n
        exact (hsub hyU) (k * n + i.1) hlt_m
      · rw [List.getElem_append_right (by simp)]; simp [b, e.apply_symm_apply]
    · have hed_le : Metric.ediam (V j) ≤ (2⁻¹ : ℝ≥0∞) ^ (q + 1) :=
        Metric.ediam_pi_le_of_le fun i ↦ by
          rw [cantor_ediam_wordCylinder, List.length_append, List.length_reverse,
            PiNat.res_length, List.length_singleton]
      have hm_lt : m < (q + 1) * n := by
        dsimp only [q]
        linarith [Nat.lt_div_mul_add hn (a := m), show (m / n + 1) * n = m / n * n + n by ring]
      have hm_div : (m : ℝ) / n ≤ (q + 1 : ℕ) :=
        (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hm_lt.le)
      have hpow_le : (1 / 2 : ℝ) ^ (q + 1) ≤ ((1 / 2 : ℝ) ^ m) ^ (1 / (n : ℝ)) := by
        calc (1 / 2 : ℝ) ^ (q + 1) = (1 / 2 : ℝ) ^ ((q + 1 : ℕ) : ℝ) :=
              (Real.rpow_natCast _ _).symm
          _ ≤ (1 / 2 : ℝ) ^ ((m : ℝ) / n) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hm_div
          _ = ((1 / 2 : ℝ) ^ m) ^ (1 / (n : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div]
      refine hed_le.trans ?_; rw [show (2⁻¹ : ℝ≥0∞) ^ (q + 1) =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (q + 1)) by rw [ENNReal.ofReal_pow (by positivity), one_div,
          ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat], hdiam]
      exact ENNReal.ofReal_le_ofReal hpow_le

private lemma cantor_pi_diam_eq_two_pow_of_not_subsingleton {n : ℕ}
    {U : Set (Fin n → (ℕ → Bool))} (hU_ns : ¬ U.Subsingleton) : ∃ q : ℕ, Metric.diam U =
      (1 / 2 : ℝ) ^ q ∧ ∀ y₁ ∈ U, ∀ y₂ ∈ U, ∀ i : Fin n, ∀ k < q, y₁ i k = y₂ i k := by
  classical
  let P : ℕ → Prop :=
    fun k ↦ ∃ y₁ ∈ U, ∃ y₂ ∈ U, ∃ i : Fin n, y₁ i ≠ y₂ i ∧ PiNat.firstDiff (y₁ i) (y₂ i) = k
  have hP_ne : ∃ k, P k := by
    obtain ⟨y₁, hy₁, y₂, hy₂, hy_ne⟩ := Set.not_subsingleton_iff.mp hU_ns
    obtain ⟨i, hi⟩ : ∃ i : Fin n, y₁ i ≠ y₂ i := by
      by_contra hall; push Not at hall; exact hy_ne (funext hall)
    exact ⟨PiNat.firstDiff (y₁ i) (y₂ i), y₁, hy₁, y₂, hy₂, i, hi, rfl⟩
  let q := Nat.find hP_ne; obtain ⟨y₁₀, hy₁₀, y₂₀, hy₂₀, i₀, hi₀, hfd₀⟩ := Nat.find_spec hP_ne
  have hU_bdd : Bornology.IsBounded U := Metric.isBounded_iff.mpr ⟨1, fun a _ b _ ↦
    (dist_pi_le_iff zero_le_one).mpr fun i ↦ by
      rcases eq_or_ne (a i) (b i) with h | h
      · simp [h]
      · rw [PiNat.dist_eq_of_ne h]; exact pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hdiam_eq : Metric.diam U = (1 / 2 : ℝ) ^ q := by
    refine le_antisymm (Metric.diam_le_of_forall_dist_le (by positivity) fun a ha b hb ↦ ?_) ?_
    · refine (dist_pi_le_iff (by positivity)).mpr fun i ↦ ?_
      rcases eq_or_ne (a i) (b i) with h | h
      · simp only [h, dist_self]; positivity
      · rw [PiNat.dist_eq_of_ne h]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Nat.find_min' hP_ne ⟨a, ha, b, hb, i, h, rfl⟩)
    · have h1 : (1 / 2 : ℝ) ^ q = dist (y₁₀ i₀) (y₂₀ i₀) := by rw [PiNat.dist_eq_of_ne hi₀, hfd₀]
      exact (h1 ▸ dist_le_pi_dist y₁₀ y₂₀ i₀).trans (Metric.dist_le_diam_of_mem hU_bdd hy₁₀ hy₂₀)
  refine ⟨q, hdiam_eq, fun y₁ hy₁ y₂ hy₂ i k hk ↦ ?_⟩
  rcases eq_or_ne (y₁ i) (y₂ i) with h | h
  · rw [h]
  · exact PiNat.apply_eq_of_lt_firstDiff
      (hk.trans_le (Nat.find_min' hP_ne ⟨y₁, hy₁, y₂, hy₂, i, h, rfl⟩))

private lemma cantorInterleave_symm_cover_bound {n : ℕ} (hn : 0 < n)
    (U : Set (Fin n → (ℕ → Bool))) (_hU : Bornology.IsBounded U) :
    ∃ V : Fin 1 → Set (ℕ → Bool), (cantorInterleave n hn).symm '' U ⊆ ⋃ j, V j ∧
      ∀ j, Metric.ediam (V j) ≤ ENNReal.ofReal ((Metric.diam U) ^ n) := by
  by_cases hU_sub : U.Subsingleton
  · refine ⟨fun _ ↦ (cantorInterleave n hn).symm '' U, fun _ hz ↦ mem_iUnion.mpr ⟨0, hz⟩,
      fun _ ↦ by rw [Metric.ediam_subsingleton (hU_sub.image _)]; exact zero_le⟩
  · obtain ⟨y₀, hy₀, _⟩ := Set.not_subsingleton_iff.mp hU_sub
    obtain ⟨q, hdiam, hagree⟩ := cantor_pi_diam_eq_two_pow_of_not_subsingleton hU_sub
    refine ⟨fun _ ↦ PiNat.cylinder ((cantorInterleave n hn).symm y₀) (q * n),
      fun _ ⟨y, hyU, hyz⟩ ↦ mem_iUnion.mpr ⟨0, ?_⟩, fun _ ↦ ?_⟩
    · rw [← hyz]; intro m hm; rw [cantorInterleave_symm_apply, cantorInterleave_symm_apply]
      exact hagree y hyU y₀ hy₀ ⟨m % n, Nat.mod_lt m hn⟩ (m / n) ((Nat.div_lt_iff_lt_mul hn).mpr hm)
    · rw [cantor_ediam_cylinder, hdiam, ← pow_mul, ENNReal.ofReal_pow (by positivity),
        one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

private lemma gaugeHausdorffMeasure_cantorInterleave_iff {n : ℕ} (hn : 0 < n)
    {g : ℝ → ℝ} (hg : IsGauge g) (A : Set (ℕ → Bool)) :
    0 < gaugeHausdorffMeasure g A ↔
      0 < gaugeHausdorffMeasure (fun t : ℝ ↦ g (t ^ n)) (cantorInterleave n hn '' A) := by
  have hg_pow : IsGauge (fun t : ℝ ↦ g (t ^ n)) := hg.comp_pow hn
  have h1 : gaugeHausdorffMeasure (fun t : ℝ ↦ g (t ^ n)) (cantorInterleave n hn '' A) ≤
      ((2 ^ n : ℕ) : ℝ≥0∞) * gaugeHausdorffMeasure g A := by
    have hcov := gaugeHausdorffMeasure_image_le_of_cover hg (h := fun t : ℝ ↦ t ^ (1 / (n : ℝ)))
      (fun _ ha _ _ hab ↦ Real.rpow_lt_rpow ha hab (by positivity))
      (Real.continuous_rpow_const (by positivity)).continuousOn (Real.zero_rpow (by positivity))
      (cantorInterleave_cover_bound hn) A
    have hwt : gaugeWeight (g ∘ gaugeRightInv (fun t : ℝ ↦ t ^ (1 / (n : ℝ)))) =
        gaugeWeight (fun t : ℝ ↦ g (t ^ n)) := gaugeWeight_congr_pos fun t ht ↦ by
      simp only [Function.comp_def]; rw [gaugeRightInv_rpow_inv hn ht.le]
    rw [gaugeHausdorffMeasure_def, hwt, ← gaugeHausdorffMeasure_def] at hcov; exact_mod_cast hcov
  have h2 : gaugeHausdorffMeasure g A ≤
      gaugeHausdorffMeasure (fun t : ℝ ↦ g (t ^ n)) (cantorInterleave n hn '' A) := by
    have hcov := gaugeHausdorffMeasure_image_le_of_cover hg_pow (h := fun t : ℝ ↦ t ^ n)
      (fun _ ha _ _ hab ↦ pow_lt_pow_left₀ hab ha hn.ne') (continuous_pow n).continuousOn
      (zero_pow hn.ne') (cantorInterleave_symm_cover_bound hn) (cantorInterleave n hn '' A)
    have hwt : gaugeWeight ((fun t : ℝ ↦ g (t ^ n)) ∘ gaugeRightInv (fun t : ℝ ↦ t ^ n)) =
        gaugeWeight g := gaugeWeight_congr_pos fun t ht ↦ by
      have hpow : (t ^ (1 / (n : ℝ))) ^ n = t := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le,
          one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]
      have hcomp := gaugeRightInv_comp_self (h := fun t : ℝ ↦ t ^ n)
        (fun _ ha _ _ hab ↦ pow_lt_pow_left₀ hab ha hn.ne') (zero_pow hn.ne')
        (Real.rpow_nonneg ht.le (1 / (n : ℝ)))
      dsimp only [Function.comp_def]; rw [hpow] at hcomp; rw [hcomp, hpow]
    rw [show (cantorInterleave n hn).symm '' (cantorInterleave n hn '' A) = A by ext; simp,
      Nat.cast_one, one_mul, gaugeHausdorffMeasure_def, hwt, ← gaugeHausdorffMeasure_def] at hcov
    exact hcov
  exact pos_iff_of_le_mul h2 h1

private noncomputable def cantorToUnitCubePi (n : ℕ) (y : Fin n → (ℕ → Bool)) : Fin n → ℝ :=
  fun i ↦ cantorToUnitInterval (y i)

private lemma cantorToUnitCubePi_good_fwd_cover (n : ℕ) (U : Set (Fin n → (ℕ → Bool)))
    (hU : Bornology.IsBounded U) :
    ∃ V : Fin 1 → Set (Fin n → ℝ), (fun y i ↦ binaryCantorToReal (y i)) '' U ⊆ ⋃ j, V j ∧
      ∀ j, Metric.ediam (V j) ≤ ENNReal.ofReal (Metric.diam U) := by
  choose W hW_cov hW_diam using fun i : Fin n ↦
    binaryCantorToReal_cover_single ((fun y : Fin n → (ℕ → Bool) ↦ y i) '' U)
  refine ⟨fun _ ↦ Set.pi Set.univ W, fun _ ⟨y, hyU, hyz⟩ ↦ mem_iUnion.mpr ⟨0, fun i _ ↦ ?_⟩,
    fun _ ↦ Metric.ediam_pi_le_of_le fun i ↦ (hW_diam i).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · exact hyz ▸ hW_cov i ⟨y i, ⟨y, hyU, rfl⟩, rfl⟩
  · exact by simpa using (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
      simpa using dist_le_pi_dist a b i).diam_image_le U hU

private lemma cantorToUnitCubePi_good_bwd_cover (n : ℕ) (U : Set (Fin n → NonDyadicUnit))
    (hU : Bornology.IsBounded U) :
    ∃ V : Fin (4 ^ n) → Set (Fin n → (ℕ → Bool)),
      (fun x : Fin n → NonDyadicUnit ↦ fun i ↦ realToCantor (x i).1) '' U ⊆ ⋃ j, V j ∧
        ∀ j, Metric.ediam (V j) ≤ ENNReal.ofReal (Metric.diam U) := by
  classical
  let e : Fin (4 ^ n) ≃ (Fin n → Fin 4) := (Fintype.equivFinOfCardEq (by simp)).symm
  have hlip : ∀ i : Fin n, LipschitzWith 1 (fun x : Fin n → NonDyadicUnit ↦ x i) := fun i ↦
    LipschitzWith.of_dist_le_mul fun a b ↦ by simpa using dist_le_pi_dist a b i
  choose V_i hV_cov hV_diam using fun i : Fin n ↦ realToCantor_cover_bound
    ((fun x : Fin n → NonDyadicUnit ↦ x i) '' U) ((hlip i).isBounded_image hU)
  refine ⟨fun j ↦ Set.pi Set.univ fun i ↦ V_i i (e j i), fun _ ⟨x, hxU, hxz⟩ ↦ ?_,
    fun j ↦ Metric.ediam_pi_le_of_le fun i ↦ (hV_diam i _).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · choose σ hσ using fun i : Fin n ↦ mem_iUnion.mp (hV_cov i ⟨x i, ⟨x, hxU, rfl⟩, rfl⟩)
    refine mem_iUnion.mpr ⟨e.symm σ, fun i _ ↦ ?_⟩; rw [← hxz]
    simpa [e.apply_symm_apply] using hσ i
  · simpa using (hlip i).diam_image_le U hU

private lemma insertNth_cantor_image_preimage {n : ℕ} (i : Fin (n + 1)) (c : ℕ → Bool)
    (E : Set (Fin (n + 1) → (ℕ → Bool))) : i.insertNth (α := fun _ ↦ ℕ → Bool) c ''
      (i.insertNth (α := fun _ ↦ ℕ → Bool) c ⁻¹' E) = E ∩ {y | y i = c} := by
  ext y; constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨hu, Fin.insertNth_apply_same (α := fun _ ↦ ℕ → Bool) i c u⟩
  · rintro ⟨hyE, hyi⟩; change y i = c at hyi; refine ⟨fun j ↦ y (i.succAbove j), ?_, ?_⟩
    · rwa [mem_preimage, show i.insertNth (α := fun _ ↦ ℕ → Bool) c (fun j ↦ y (i.succAbove j)) =
        y by ext k; refine i.succAboveCases ?_ ?_ k <;> simp [hyi]]
    · ext k; refine i.succAboveCases ?_ ?_ k <;> simp [hyi]

private lemma cantorToUnitCubePi_comp_insertNth {n : ℕ} (i : Fin (n + 1)) (c : ℕ → Bool)
    (u : Fin n → (ℕ → Bool)) :
    cantorToUnitCubePi (n + 1) (i.insertNth (α := fun _ ↦ ℕ → Bool) c u) =
      i.insertNth (α := fun _ ↦ ℝ) (cantorToUnitInterval c) (cantorToUnitCubePi n u) := by
  ext k; refine i.succAboveCases ?_ ?_ k <;> simp [cantorToUnitCubePi]

private lemma union_biUnion_pos_iff {X : Type*} [MeasurableSpace X] {n : ℕ}
    (μ : Measure X) (S₀ : Set X) (T : Fin (n + 1) → (ℕ → Bool) → Set X) :
    0 < μ (S₀ ∪ ⋃ i, ⋃ c ∈ cantorEventuallyConst, T i c) ↔
      0 < μ S₀ ∨ ∃ i : Fin (n + 1), ∃ c ∈ cantorEventuallyConst, 0 < μ (T i c) := by
  constructor
  · intro hpos; by_contra hnone; push Not at hnone
    have hU : μ (⋃ i : Fin (n + 1), ⋃ c ∈ cantorEventuallyConst, T i c) = 0 :=
      measure_iUnion_null fun i ↦ (measure_biUnion_null_iff countable_cantorEventuallyConst).mpr
        fun c hc ↦ nonpos_iff_eq_zero.mp (hnone.2 i c hc)
    exact hpos.ne' (nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans
      (by rw [nonpos_iff_eq_zero.mp hnone.1, hU, add_zero])))
  · rintro (h | ⟨i, c, hc, h⟩)
    · exact h.trans_le (measure_mono subset_union_left)
    · exact h.trans_le (measure_mono ((subset_biUnion_of_mem (u := T i) hc).trans
        ((subset_iUnion (fun j ↦ ⋃ d ∈ cantorEventuallyConst, T j d) i).trans
          subset_union_right)))

private lemma gaugeHausdorffMeasure_cantorToUnitCubePi_iff {γ : ℝ → ℝ} (hγ : IsGauge γ) :
    ∀ (n : ℕ) (E : Set (Fin n → (ℕ → Bool))),
      0 < gaugeHausdorffMeasure γ E ↔ 0 < gaugeHausdorffMeasure γ (cantorToUnitCubePi n '' E)
  | 0, E => by
    rw [gaugeHausdorffMeasure_eq_zero_of_countable γ (Set.to_countable E),
      gaugeHausdorffMeasure_eq_zero_of_countable γ (Set.to_countable _)]
  | n + 1, E => by
    have ih := gaugeHausdorffMeasure_cantorToUnitCubePi_iff hγ n
    let E_good : Set (Fin (n + 1) → (ℕ → Bool)) :=
      E ∩ {y | ∀ i : Fin (n + 1), y i ∉ cantorEventuallyConst}
    let E_slice : Fin (n + 1) → (ℕ → Bool) → Set (Fin (n + 1) → (ℕ → Bool)) :=
      fun i c ↦ E ∩ {y | y i = c}
    have hE_split : E = E_good ∪ ⋃ i : Fin (n + 1), ⋃ c ∈ cantorEventuallyConst, E_slice i c := by
      ext y; refine ⟨fun hyE ↦ ?_, ?_⟩
      · by_cases hgood : ∀ i : Fin (n + 1), y i ∉ cantorEventuallyConst
        · exact Or.inl ⟨hyE, hgood⟩
        · push Not at hgood; obtain ⟨i, hi⟩ := hgood
          exact Or.inr (mem_iUnion.mpr ⟨i, mem_biUnion hi ⟨hyE, rfl⟩⟩)
      · rintro (⟨hyE, _⟩ | hyU)
        · exact hyE
        · simp only [E_slice, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop] at hyU
          obtain ⟨_, _, _, hyE, _⟩ := hyU; exact hyE
    have hgood_fwd : gaugeHausdorffMeasure γ (cantorToUnitCubePi (n + 1) '' E_good) ≤
        gaugeHausdorffMeasure γ E_good := by
      rw [show cantorToUnitCubePi (n + 1) '' E_good = (fun y i ↦ binaryCantorToReal (y i)) ''
        E_good from Set.ext fun _ ↦ ⟨fun ⟨y, hy, hyz⟩ ↦ ⟨y, hy, hyz ▸ funext fun i ↦
          (cantorToUnitInterval_eq_binaryCantorToReal (hy.2 i)).symm⟩, fun ⟨y, hy, hyz⟩ ↦
          ⟨y, hy, hyz ▸ funext fun i ↦ cantorToUnitInterval_eq_binaryCantorToReal (hy.2 i)⟩⟩]
      simpa using gaugeHausdorffMeasure_image_le_of_cover_id hγ
        (cantorToUnitCubePi_good_fwd_cover (n + 1)) E_good
    have hgood_bwd : gaugeHausdorffMeasure γ E_good ≤ ((4 ^ (n + 1) : ℕ) : ℝ≥0∞) *
        gaugeHausdorffMeasure γ (cantorToUnitCubePi (n + 1) '' E_good) := by
      let coeN : (Fin (n + 1) → NonDyadicUnit) → (Fin (n + 1) → ℝ) := fun x i ↦ (x i).1
      have hisom_coeN : Isometry coeN :=
        Isometry.of_dist_eq fun a b ↦ by simp only [coeN, dist_pi_def]; rfl
      let S : Set (Fin (n + 1) → NonDyadicUnit) := coeN ⁻¹' (cantorToUnitCubePi (n + 1) '' E_good)
      have hS_img : coeN '' S = cantorToUnitCubePi (n + 1) '' E_good :=
        image_preimage_eq_iff.mpr fun _ ⟨y, hy, hyz⟩ ↦
          ⟨fun i ↦ ⟨cantorToUnitInterval (y i), cantorToUnitInterval_mem_nonDyadic (hy.2 i)⟩, hyz⟩
      have hE_eq : E_good = (fun x : Fin (n + 1) → NonDyadicUnit ↦
          fun i ↦ realToCantor (x i).1) '' S := by
        ext y; refine ⟨fun hy ↦ ⟨fun i ↦ ⟨cantorToUnitInterval (y i),
            cantorToUnitInterval_mem_nonDyadic (hy.2 i)⟩, ⟨y, hy, rfl⟩, funext fun i ↦ ?_⟩, ?_⟩
        · dsimp only; rw [cantorToUnitInterval_eq_binaryCantorToReal (hy.2 i)]
          exact realToCantor_binaryCantorToReal_of_notMem (hy.2 i)
        · rintro ⟨x, ⟨z, hz, hzx⟩, rfl⟩
          have hz_eq : (fun i ↦ realToCantor (x i).1) = z := funext fun i ↦ by
            rw [show (x i).1 = cantorToUnitInterval (z i) from (congrFun hzx i).symm,
              cantorToUnitInterval_eq_binaryCantorToReal (hz.2 i)]
            exact realToCantor_binaryCantorToReal_of_notMem (hz.2 i)
          change (fun i ↦ realToCantor (x i).1) ∈ E_good; rwa [hz_eq]
      have hisom : gaugeHausdorffMeasure γ S =
          gaugeHausdorffMeasure γ (cantorToUnitCubePi (n + 1) '' E_good) := by
        rw [← hS_img]; exact (gaugeHausdorffMeasure_image_isometry hγ hisom_coeN S).symm
      conv_lhs => rw [hE_eq]
      exact (gaugeHausdorffMeasure_image_le_of_cover_id hγ
        (cantorToUnitCubePi_good_bwd_cover (n + 1)) S).trans_eq (by rw [hisom])
    have hslice_iff : ∀ (i : Fin (n + 1)) (c : ℕ → Bool),
        0 < gaugeHausdorffMeasure γ (E_slice i c) ↔
          0 < gaugeHausdorffMeasure γ (cantorToUnitCubePi (n + 1) '' E_slice i c) := by
      intro i c; have hpre := insertNth_cantor_image_preimage i c E
      have himg_slice : cantorToUnitCubePi (n + 1) '' E_slice i c =
          i.insertNth (α := fun _ ↦ ℝ) (cantorToUnitInterval c) ''
            (cantorToUnitCubePi n '' (i.insertNth (α := fun _ ↦ ℕ → Bool) c ⁻¹' E)) := by
        dsimp only [E_slice]; rw [← hpre, image_image, image_image]
        congr 1; funext u; exact cantorToUnitCubePi_comp_insertNth i c u
      have h1 : gaugeHausdorffMeasure γ (E_slice i c) =
          gaugeHausdorffMeasure γ (i.insertNth (α := fun _ ↦ ℕ → Bool) c ⁻¹' E) := by
        dsimp only [E_slice]; rw [← hpre]
        exact gaugeHausdorffMeasure_image_isometry hγ (Isometry.of_dist_eq fun u v ↦ by
          rw [Fin.dist_insertNth_insertNth (α := fun _ ↦ ℕ → Bool),
            dist_self, max_eq_right dist_nonneg]) _
      have h2 : gaugeHausdorffMeasure γ (cantorToUnitCubePi (n + 1) '' E_slice i c) =
          gaugeHausdorffMeasure γ
            (cantorToUnitCubePi n '' (i.insertNth (α := fun _ ↦ ℕ → Bool) c ⁻¹' E)) := by
        rw [himg_slice]
        exact gaugeHausdorffMeasure_image_isometry hγ (Isometry.of_dist_eq fun u v ↦ by
          rw [Fin.dist_insertNth_insertNth (α := fun _ ↦ ℝ),
            dist_self, max_eq_right dist_nonneg]) _
      rw [h1, h2]; exact ih (i.insertNth (α := fun _ ↦ ℕ → Bool) c ⁻¹' E)
    have hE_pos := union_biUnion_pos_iff (gaugeHausdorffMeasure γ) E_good E_slice
    have hF_img_eq : cantorToUnitCubePi (n + 1) '' E = (cantorToUnitCubePi (n + 1) '' E_good) ∪
        ⋃ i : Fin (n + 1), ⋃ c ∈ cantorEventuallyConst,
          (cantorToUnitCubePi (n + 1) '' E_slice i c) := by
      conv_lhs => rw [hE_split]
      rw [image_union, image_iUnion]; congr 1; refine iUnion_congr fun i ↦ ?_; rw [image_iUnion₂]
    have hF_pos := union_biUnion_pos_iff (gaugeHausdorffMeasure γ)
      (cantorToUnitCubePi (n + 1) '' E_good) (fun i c ↦ cantorToUnitCubePi (n + 1) '' E_slice i c)
    rw [← hE_split] at hE_pos; rw [← hF_img_eq] at hF_pos
    rw [hE_pos, hF_pos, pos_iff_of_le_mul hgood_fwd hgood_bwd]
    exact or_congr_right (exists_congr fun i ↦ exists_congr fun c ↦
      and_congr_right fun _ ↦ hslice_iff i c)

private lemma ofLp_cover_bound (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (hU : Bornology.IsBounded U) : ∃ V : Fin 1 → Set (Fin n → ℝ), WithLp.ofLp '' U ⊆ ⋃ j, V j ∧
      ∀ j, Metric.ediam (V j) ≤ ENNReal.ofReal (Metric.diam U) := by
  refine ⟨fun _ ↦ WithLp.ofLp '' U, fun _ hx ↦ mem_iUnion.mpr ⟨0, hx⟩, fun _ ↦ ?_⟩
  have hlip : LipschitzWith 1 (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]; exact fun i ↦ by
        simpa [Real.dist_eq, Real.norm_eq_abs, dist_eq_norm] using PiLp.norm_apply_le (a - b) i
  exact (by simpa using hlip.ediam_image_le U : Metric.ediam (WithLp.ofLp '' U) ≤
    Metric.ediam U).trans_eq (ENNReal.ofReal_toReal hU.ediam_ne_top).symm

private lemma toLp_cover_bound (n : ℕ) (U : Set (Fin n → ℝ)) (hU : Bornology.IsBounded U) :
    ∃ V : Fin ((Nat.ceil (Real.sqrt n) + 1) ^ n) → Set (EuclideanSpace ℝ (Fin n)),
      WithLp.toLp 2 '' U ⊆ ⋃ j, V j ∧
        ∀ j, Metric.ediam (V j) ≤ ENNReal.ofReal (Metric.diam U) := by
  classical
  let M : ℕ := Nat.ceil (Real.sqrt n) + 1; have hM_pos : 0 < M := Nat.succ_pos _
  let e : Fin (M ^ n) ≃ (Fin n → Fin M) := (Fintype.equivFinOfCardEq (by simp)).symm
  by_cases hU_sub : U.Subsingleton
  · refine ⟨fun _ ↦ WithLp.toLp 2 '' U, fun _ hz ↦ mem_iUnion.mpr ⟨(⟨0, pow_pos hM_pos n⟩), hz⟩,
      fun _ ↦ by rw [Metric.ediam_subsingleton (hU_sub.image _)]; exact zero_le⟩
  · obtain ⟨x₁, hx₁, x₂, hx₂, hx_ne⟩ := Set.not_subsingleton_iff.mp hU_sub
    let r : ℝ := Metric.diam U
    have hr_pos : 0 < r := (dist_pos.mpr hx_ne).trans_le (Metric.dist_le_diam_of_mem hU hx₁ hx₂)
    let a : Fin n → ℝ := fun i ↦ sInf ((fun x : Fin n → ℝ ↦ x i) '' U)
    have hbdd_below : ∀ i : Fin n, BddBelow ((fun x : Fin n → ℝ ↦ x i) '' U) := fun i ↦
      ((LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ by
        simpa using dist_le_pi_dist u v i).isBounded_image hU).bddBelow
    have hbounds : ∀ x ∈ U, ∀ i : Fin n, a i ≤ x i ∧ x i ≤ a i + r := fun x hx i ↦
      ⟨csInf_le (hbdd_below i) ⟨x, hx, rfl⟩, by
        have hle : x i - r ≤ a i := le_csInf ⟨x₁ i, x₁, hx₁, rfl⟩ fun _ ⟨y, hyU, hyv⟩ ↦ by
          have hdist := (dist_le_pi_dist x y i).trans (Metric.dist_le_diam_of_mem hU hx hyU)
          rw [Real.dist_eq, abs_le] at hdist; linarith [hyv]
        linarith⟩
    let step : ℝ := r / (M : ℝ)
    have hstep_pos : 0 < step := div_pos hr_pos (Nat.cast_pos.mpr hM_pos)
    let box : (Fin n → Fin M) → Set (EuclideanSpace ℝ (Fin n)) := fun σ ↦ WithLp.toLp 2 ''
      Set.pi Set.univ fun i ↦ Set.Icc (a i + (σ i : ℝ) * step) (a i + ((σ i : ℝ) + 1) * step)
    refine ⟨fun j ↦ box (e j), ?_, fun j ↦ ?_⟩
    · rintro _ ⟨x, hxU, rfl⟩
      let σ : Fin n → Fin M := fun i ↦ ⟨min (M - 1) ⌊(x i - a i) / step⌋₊,
        lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM_pos zero_lt_one)⟩
      refine mem_iUnion.mpr ⟨e.symm σ, x, fun i _ ↦ ?_, rfl⟩; rw [e.apply_symm_apply]; dsimp only
      have hdiv_le : (x i - a i) / step ≤ (M : ℝ) := (div_le_iff₀ hstep_pos).mpr
        ((sub_le_iff_le_add'.mpr (hbounds x hxU i).2).trans_eq (by dsimp [step]; field_simp))
      have hσ_le : ((σ i : ℕ) : ℝ) ≤ (x i - a i) / step :=
        (Nat.cast_le.mpr (min_le_right _ _)).trans
          (Nat.floor_le (div_nonneg (sub_nonneg.mpr (hbounds x hxU i).1) hstep_pos.le))
      have hσ_ge : (x i - a i) / step ≤ ((σ i : ℕ) : ℝ) + 1 := by
        by_cases hfl : ⌊(x i - a i) / step⌋₊ < M
        · rw [show (σ i : ℕ) = ⌊(x i - a i) / step⌋₊ from min_eq_right (by omega)]
          exact (Nat.lt_floor_add_one _).le
        · have hM1 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM_pos
          rw [show (σ i : ℕ) = M - 1 from min_eq_left (by omega), hM1]; exact hdiv_le
      exact ⟨by linarith [(le_div_iff₀ hstep_pos).mp hσ_le],
        by linarith [(div_le_iff₀ hstep_pos).mp hσ_ge]⟩
    · refine Metric.ediam_le fun u ⟨x, hx, hxu⟩ v ⟨y, hy, hyv⟩ ↦ ?_
      rw [← hxu, ← hyv, edist_dist]; refine ENNReal.ofReal_le_ofReal ?_; rw [EuclideanSpace.dist_eq]
      have hcoord : ∀ i : Fin n, dist (x i) (y i) ≤ step := fun i ↦ by
        have hxi := hx i (mem_univ i); have hyi := hy i (mem_univ i)
        rw [Real.dist_eq, abs_le]; constructor <;> linarith [hxi.1, hxi.2, hyi.1, hyi.2]
      have hsum : ∑ i : Fin n, dist (WithLp.toLp 2 x i) (WithLp.toLp 2 y i) ^ 2 ≤
          (n : ℝ) * step ^ 2 := (Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ dist_nonneg (hcoord i) 2).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul])
      refine (Real.sqrt_le_sqrt hsum).trans ?_
      rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hstep_pos.le]
      have hM_ge : Real.sqrt n ≤ (M : ℝ) :=
        (Nat.le_ceil (Real.sqrt n)).trans (Nat.cast_le.mpr (Nat.le_succ _))
      calc Real.sqrt n * step ≤ (M : ℝ) * step := mul_le_mul_of_nonneg_right hM_ge hstep_pos.le
        _ = r := by dsimp [step]; field_simp

private lemma gaugeHausdorffMeasure_toLp_iff {γ : ℝ → ℝ} (hγ : IsGauge γ) (n : ℕ)
    (E : Set (Fin n → ℝ)) :
    0 < gaugeHausdorffMeasure γ E ↔ 0 < gaugeHausdorffMeasure γ (WithLp.toLp 2 '' E) := by
  have h1 : gaugeHausdorffMeasure γ E ≤ gaugeHausdorffMeasure γ (WithLp.toLp 2 '' E) := by
    have hcov := gaugeHausdorffMeasure_image_le_of_cover_id hγ (ofLp_cover_bound n)
      (WithLp.toLp 2 '' E)
    rwa [show WithLp.ofLp '' (WithLp.toLp 2 '' E) = E by ext; simp, Nat.cast_one, one_mul] at hcov
  exact pos_iff_of_le_mul h1 (gaugeHausdorffMeasure_image_le_of_cover_id hγ (toLp_cover_bound n) E)

/-- Canonical Borel bijection from Cantor space `ℕ → Bool` onto `unitCube n` in
`EuclideanSpace ℝ (Fin n)` for `0 < n`. -/
@[expose] noncomputable def cantorToUnitCube (n : ℕ) (hn : 0 < n) (x : ℕ → Bool) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ cantorToUnitInterval (cantorInterleave n hn x i))

/-- Borel inverse of `cantorToUnitCube n hn` on `unitCube n`. -/
@[expose] noncomputable def unitCubeToCantor (n : ℕ) (hn : 0 < n)
    (y : EuclideanSpace ℝ (Fin n)) : ℕ → Bool :=
  (cantorInterleave n hn).symm (fun i ↦ unitIntervalToCantor (y i))

/-- Definitional unfolding of `cantorToUnitCube`. -/
theorem cantorToUnitCube_def (n : ℕ) (hn : 0 < n) (x : ℕ → Bool) : cantorToUnitCube n hn x =
    WithLp.toLp 2 (fun i : Fin n ↦ cantorToUnitInterval (cantorInterleave n hn x i)) := rfl

/-- Definitional unfolding of `unitCubeToCantor`. -/
theorem unitCubeToCantor_def (n : ℕ) (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) :
    unitCubeToCantor n hn y =
      (cantorInterleave n hn).symm (fun i ↦ unitIntervalToCantor (y i)) := rfl

/-- `cantorToUnitCube n hn` is Borel measurable. -/
@[fun_prop] theorem measurable_cantorToUnitCube (n : ℕ) (hn : 0 < n) :
    Measurable (cantorToUnitCube n hn) :=
  (PiLp.continuous_toLp 2 _).measurable.comp ((measurable_pi_iff.mpr fun i ↦
    measurable_cantorToUnitInterval.comp (measurable_pi_apply i)).comp
    (measurable_cantorInterleave hn))

/-- `unitCubeToCantor n hn` is Borel measurable. -/
@[fun_prop] theorem measurable_unitCubeToCantor (n : ℕ) (hn : 0 < n) :
    Measurable (unitCubeToCantor n hn) :=
  (measurable_cantorInterleave_symm hn).comp (measurable_pi_iff.mpr fun i ↦
    measurable_unitIntervalToCantor.comp (PiLp.continuous_apply 2 _ i).measurable)

/-- `cantorToUnitCube n hn` maps `ℕ → Bool` bijectively onto `unitCube n`, with left/right inverse
`unitCubeToCantor n hn`. -/
theorem bijOn_cantorToUnitCube (n : ℕ) (hn : 0 < n) :
    Set.BijOn (cantorToUnitCube n hn) Set.univ (unitCube n) ∧
      Set.LeftInvOn (unitCubeToCantor n hn) (cantorToUnitCube n hn) Set.univ ∧
      Set.RightInvOn (unitCubeToCantor n hn) (cantorToUnitCube n hn) (unitCube n) := by
  have hL : Set.LeftInvOn (unitCubeToCantor n hn) (cantorToUnitCube n hn) Set.univ := fun x _ ↦ by
    have hfun : (fun i : Fin n ↦ unitIntervalToCantor (cantorToUnitInterval
        (cantorInterleave n hn x i))) = cantorInterleave n hn x :=
      funext fun i ↦ leftInvOn_unitIntervalToCantor (mem_univ _)
    change (cantorInterleave n hn).symm (fun i : Fin n ↦ unitIntervalToCantor
      (cantorToUnitInterval (cantorInterleave n hn x i))) = x
    rw [hfun, (cantorInterleave n hn).symm_apply_apply]
  have hR : Set.RightInvOn (unitCubeToCantor n hn) (cantorToUnitCube n hn) (unitCube n) :=
    fun y hy ↦ by
      simp only [cantorToUnitCube_def, unitCubeToCantor_def,
        (cantorInterleave n hn).apply_symm_apply]
      ext i; exact rightInvOn_unitIntervalToCantor (mem_unitCube_iff.mp hy i)
  refine ⟨⟨fun x _ ↦ mem_unitCube_iff.mpr fun i ↦ by
      simpa [cantorToUnitCube_def] using cantorToUnitInterval_mem_Icc _,
    hL.injOn, fun y hy ↦ ⟨unitCubeToCantor n hn y, mem_univ _, hR hy⟩⟩, hL, hR⟩

/-- `cantorToUnitCube n hn` preserves Borel measurability of images. -/
theorem measurableSet_image_cantorToUnitCube (n : ℕ) (hn : 0 < n) {S : Set (ℕ → Bool)}
    (hS : MeasurableSet S) : MeasurableSet (cantorToUnitCube n hn '' S) := by
  obtain ⟨hbij, hL, hR⟩ := bijOn_cantorToUnitCube n hn
  rw [show cantorToUnitCube n hn '' S = unitCube n ∩ unitCubeToCantor n hn ⁻¹' S from Set.ext
    fun y ↦ ⟨fun ⟨x, hxS, hxy⟩ ↦ ⟨hxy ▸ hbij.mapsTo (mem_univ x),
        by simpa [← hxy, hL (mem_univ x)] using hxS⟩,
      fun ⟨hy_cube, hyS⟩ ↦ ⟨unitCubeToCantor n hn y, hyS, hR hy_cube⟩⟩]
  exact (measurableSet_unitCube n).inter (hS.preimage (measurable_unitCubeToCantor n hn))

/-- `cantorToUnitCube n hn` preserves positivity of `gaugeHausdorffMeasure` under the power
gauge rescaling `g ↦ (fun t ↦ g (t ^ n))`. -/
theorem gaugeHausdorffMeasure_cantorToUnitCube_pos_iff (n : ℕ) (hn : 0 < n)
    {g : ℝ → ℝ} (hg : IsGauge g) (A : Set (ℕ → Bool)) :
    0 < gaugeHausdorffMeasure g A ↔
      0 < gaugeHausdorffMeasure (fun t : ℝ ↦ g (t ^ n)) (cantorToUnitCube n hn '' A) := by
  have hg_pow : IsGauge (fun t : ℝ ↦ g (t ^ n)) := hg.comp_pow hn
  have himg : cantorToUnitCube n hn '' A =
      WithLp.toLp 2 '' (cantorToUnitCubePi n '' (cantorInterleave n hn '' A)) := by
    ext z; exact ⟨fun ⟨x, hx, hxz⟩ ↦ ⟨cantorToUnitCubePi n (cantorInterleave n hn x),
        ⟨cantorInterleave n hn x, ⟨x, hx, rfl⟩, rfl⟩, hxz⟩,
      fun ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, hxz⟩ ↦ ⟨x, hx, hxz⟩⟩
  rw [himg, ← gaugeHausdorffMeasure_toLp_iff hg_pow n,
    ← gaugeHausdorffMeasure_cantorToUnitCubePi_iff hg_pow n,
    ← gaugeHausdorffMeasure_cantorInterleave_iff hn hg A]

/-- **Borel isomorphism between Cantor space and `[0, 1]^n` (`prop:cantortounit`)**: for every
`n > 0`, there is a Borel bijection `f : (ℕ → Bool) → EuclideanSpace ℝ (Fin n)` onto `unitCube n`
with Borel inverse `inv` such that `f` preserves measurability and satisfies
`0 < gaugeHausdorffMeasure g A ↔ 0 < gaugeHausdorffMeasure (fun t ↦ g (t ^ n)) (f '' A)` for all
`A` and all gauge functions `g`. -/
theorem borel_equiv_cantor_unitCube (n : ℕ) (hn : 0 < n) :
    ∃ f : (ℕ → Bool) → EuclideanSpace ℝ (Fin n),
      Measurable f ∧ Set.BijOn f Set.univ (unitCube n) ∧
      (∃ inv : EuclideanSpace ℝ (Fin n) → (ℕ → Bool),
        Measurable inv ∧ Set.LeftInvOn inv f Set.univ ∧ Set.RightInvOn inv f (unitCube n)) ∧
      (∀ S : Set (ℕ → Bool), MeasurableSet S → MeasurableSet (f '' S)) ∧
      (∀ (A : Set (ℕ → Bool)) {g : ℝ → ℝ}, IsGauge g →
        (0 < gaugeHausdorffMeasure g A ↔
          0 < gaugeHausdorffMeasure (fun t : ℝ ↦ g (t ^ n)) (f '' A))) :=
  let ⟨hbij, hL, hR⟩ := bijOn_cantorToUnitCube n hn
  ⟨cantorToUnitCube n hn, measurable_cantorToUnitCube n hn, hbij,
    ⟨unitCubeToCantor n hn, measurable_unitCubeToCantor n hn, hL, hR⟩,
    fun _ hS ↦ measurableSet_image_cantorToUnitCube n hn hS,
    fun A _ hg ↦ gaugeHausdorffMeasure_cantorToUnitCube_pos_iff n hn hg A⟩

end GeneralDimension

/-! ### Hausdorff Dimension of `[0, 1]^n` and Euclidean Transfer Corollaries (`cor:unitinterval`) -/

section UnitCubeCorollaries

/-- The unit cube `unitCube n` in `EuclideanSpace ℝ (Fin n)` has Hausdorff dimension `n`. -/
theorem dimH_unitCube (n : ℕ) : dimH (unitCube n) = n := by
  let openCube : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i : Fin n, x i ∈ Set.Ioo (0 : ℝ) 1}
  have hopen : IsOpen openCube := by
    rw [show openCube = ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹'
      Set.Ioo (0 : ℝ) 1 by ext; simp [openCube]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
  have hsub : openCube ⊆ unitCube n := fun x hx i ↦
    Set.Ioo_subset_Icc_self (by simpa [openCube] using hx i)
  have hne : (interior (unitCube n)).Nonempty :=
    ⟨WithLp.toLp 2 (fun _ : Fin n ↦ (1 / 2 : ℝ)),
      interior_maximal hsub hopen fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  simpa [finrank_euclideanSpace_fin] using Real.dimH_of_nonempty_interior hne

private lemma exists_treeUniformMeasure_one_antichain {q : Preorder (ℕ → Bool)}
    (hq : IsLocallyCountableBorelPreorder q) {g : ℝ → ℝ} (hg : IsGauge g)
    (hg_ord : HigherOrder g id) :
    ∃ (A : Set ℕ) (y : List Bool → Bool) (C : Set (ℕ → Bool)),
      C ⊆ treeBranches A y ∧ MeasurableSet C ∧ IsQuasiOrderAntichain q C ∧
      treeUniformMeasure A y C = 1 ∧
      ∀ᶠ n : ℕ in atTop,
        (((@Finset.filter ℕ (· ∈ A) (Classical.decPred _) (Finset.range n)).card : ℝ)) ≤
          Real.logb 2 (g ((1 / 2 : ℝ) ^ n) / (1 / 2 : ℝ) ^ n) := by
  obtain ⟨f, hf, hgen⟩ := exists_borel_generators_of_isLocallyCountableBorelPreorder hq
  obtain ⟨A, hA_inf, hA_sparse⟩ := exists_infinite_sparse_set hg hg_ord
  obtain ⟨y, hy⟩ := (dense_of_mem_residual (comeager_good hA_inf f hf)).nonempty
  let C : Set (ℕ → Bool) :=
    {x ∈ treeBranches A y | ∀ i : ℕ, f i x ≠ x → f i x ∉ treeBranches A y}
  have hC_meas : MeasurableSet C := by
    rw [show C = treeBranches A y ∩ ⋂ i : ℕ, ({x : ℕ → Bool | f i x = x} ∪
      (f i ⁻¹' (treeBranches A y)ᶜ)) from Set.ext fun x ↦ by
        simp only [C, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_preimage,
          mem_compl_iff]; refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_; tauto]
    exact (measurableSet_treeBranches A y).inter (MeasurableSet.iInter fun i ↦
      (measurableSet_eq_fun (hf i) measurable_id).union
        (hf i (measurableSet_treeBranches A y).compl))
  have hC_ae : ∀ᵐ x ∂(treeUniformMeasure A y), x ∈ C := by
    have hae_br : ∀ᵐ x ∂(treeUniformMeasure A y), x ∈ treeBranches A y := by
      rw [ae_iff]; exact (prob_compl_eq_zero_iff (measurableSet_treeBranches A y)).mpr
        (treeUniformMeasure_treeBranches A y)
    filter_upwards [hae_br, hy] with x hx1 hx2; exact ⟨hx1, hx2⟩
  refine ⟨A, y, C, fun _ hx ↦ hx.1, hC_meas, fun x₁ hx₁ x₂ hx₂ hle ↦ ?_,
    (prob_compl_eq_zero_iff hC_meas).mp (ae_iff.mp hC_ae), hA_sparse⟩
  by_contra hne; obtain ⟨i, hi⟩ := (hgen x₂ x₁).mp hle
  exact hx₂.2 i (fun heq ↦ hne (hi.symm.trans heq)) (hi ▸ hx₁.1)

/-- Every locally countable Borel quasi-order `q` on `EuclideanSpace ℝ (Fin n)` (`n > 0`) admits a
closed `q`-antichain `B ⊆ unitCube n` with `0 < gaugeHausdorffMeasure g B` for any gauge `g` of
lower order than `t ↦ t ^ n`. -/
theorem exists_closed_antichain_unitCube_of_higherOrder {n : ℕ} (hn : 0 < n)
    {g : ℝ → ℝ} (hg : IsGauge g) (hg_ord : HigherOrder g (fun t : ℝ ↦ t ^ n))
    {q : Preorder (EuclideanSpace ℝ (Fin n))} (hq : IsLocallyCountableBorelPreorder q) :
    ∃ B : Set (EuclideanSpace ℝ (Fin n)), B ⊆ unitCube n ∧ IsClosed B ∧
      IsQuasiOrderAntichain q B ∧ 0 < gaugeHausdorffMeasure g B := by
  obtain ⟨f, hf_meas, hf_bij, _, hf_img, hf_gauge⟩ := borel_equiv_cantor_unitCube n hn
  let g' : ℝ → ℝ := fun t ↦ g (t ^ (1 / (n : ℝ)))
  have hg' : IsGauge g' := hg.comp (isGauge_rpow (by positivity))
  have hg'_ord : HigherOrder g' id := (higherOrder_pow_iff hn).mp hg_ord
  have hf_inj : Function.Injective f := fun x y h ↦ hf_bij.injOn (mem_univ x) (mem_univ y) h
  obtain ⟨A, y, C, -, hC_meas, hC_anti, hμC, hA_sparse⟩ :=
    exists_treeUniformMeasure_one_antichain (hq.comap hf_meas hf_inj) hg' hg'_ord
  let ν : Measure (EuclideanSpace ℝ (Fin n)) := (treeUniformMeasure A y).map f
  have hfC_meas : MeasurableSet (f '' C) := hf_img C hC_meas
  have hpre_C : f ⁻¹' (f '' C) = C := hf_inj.preimage_image C
  have hν_pos : (0 : ℝ≥0∞) < ν (f '' C) := by
    rw [Measure.map_apply hf_meas hfC_meas, hpre_C, hμC]; exact zero_lt_one
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map (treeUniformMeasure A y) f
  obtain ⟨B, hBfC, hB_closed, hνB_pos⟩ :=
    hfC_meas.exists_lt_isClosed_of_ne_top (measure_ne_top ν (f '' C)) hν_pos
  have hg_pow_pos := (hf_gauge (f ⁻¹' B) hg').mp (gaugeHausdorffMeasure_pos_of_sparse hg'
    hA_sparse y (by rwa [← Measure.map_apply hf_meas hB_closed.measurableSet]))
  have himg_eq : f '' (f ⁻¹' B) = B :=
    Set.image_preimage_eq_iff.mpr fun _ hu ↦ let ⟨x, _, hxu⟩ := hBfC hu; hxu ▸ mem_range_self x
  have hwt_eq : gaugeWeight (fun t : ℝ ↦ g' (t ^ n)) = gaugeWeight g := gaugeWeight_congr_pos
    fun t ht ↦ by dsimp [g']; rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]
  rw [himg_eq, gaugeHausdorffMeasure_def, hwt_eq, ← gaugeHausdorffMeasure_def] at hg_pow_pos
  refine ⟨B, hBfC.trans (image_subset_iff.mpr fun x _ ↦ hf_bij.mapsTo (mem_univ x)), hB_closed,
    fun u hu v hv huv ↦ ?_, hg_pow_pos⟩
  obtain ⟨x, hxC, rfl⟩ := hBfC hu; obtain ⟨z, hzC, rfl⟩ := hBfC hv; rw [hC_anti x hxC z hzC huv]

/-- **Unit-cube smoothness (`cor:unitinterval`, gauge form)**: every countable Borel equivalence
relation `E` on `EuclideanSpace ℝ (Fin n)` (`n > 0`) is smooth on a closed set `A ⊆ unitCube n`
with `0 < gaugeHausdorffMeasure g A` for any gauge `g` of lower order than `t ↦ t ^ n`. -/
theorem exists_closed_smooth_unitCube_of_higherOrder {n : ℕ} (hn : 0 < n)
    {g : ℝ → ℝ} (hg : IsGauge g) (hg_ord : HigherOrder g (fun t : ℝ ↦ t ^ n))
    {E : Setoid (EuclideanSpace ℝ (Fin n))} (hE : E.IsCountableBorel) :
    ∃ A : Set (EuclideanSpace ℝ (Fin n)), A ⊆ unitCube n ∧ IsClosed A ∧
      (E.comap (Subtype.val : A → EuclideanSpace ℝ (Fin n))).IsSmooth ∧
      0 < gaugeHausdorffMeasure g A :=
  let ⟨A, h1, h2, h3, h4⟩ := exists_closed_antichain_unitCube_of_higherOrder hn hg hg_ord
    (IsLocallyCountableBorelPreorder.of_isCountableBorel hE)
  ⟨A, h1, h2, h3.isSmooth_subtype, h4⟩

private lemma dimH_eq_nat_of_gaugeHausdorffMeasure_logGauge_pow_pos {n : ℕ} (hn : 0 < n)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB_cube : B ⊆ unitCube n)
    (hB_pos : 0 < gaugeHausdorffMeasure (fun t : ℝ ↦ logGauge (t ^ n)) B) : dimH B = n := by
  refine le_antisymm ((dimH_mono hB_cube).trans_eq (dimH_unitCube n))
    (le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_)
  lift r to ℝ≥0 using (lt_trans hr (ENNReal.natCast_lt_top n)).ne
  have hr_n : (r : ℝ) < n := by exact_mod_cast ENNReal.coe_lt_coe.mp hr
  let s : ℝ≥0 := (r + (n : ℝ≥0)) / 2; have hs_coe : (s : ℝ) = ((r : ℝ) + n) / 2 := by simp [s]
  have hs0 : (0 : ℝ) < s := by
    rw [hs_coe]; have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn; linarith [r.coe_nonneg]
  have hord_div : HigherOrder (fun t : ℝ ↦ t ^ ((s : ℝ) / n)) logGauge :=
    higherOrder_rpow_logGauge ((div_lt_one (Nat.cast_pos.mpr hn)).mpr (by rw [hs_coe]; linarith))
  have hord_s : HigherOrder (fun t : ℝ ↦ t ^ (s : ℝ)) (fun t : ℝ ↦ logGauge (t ^ n)) := by
    refine (hord_div.comp_isGauge (isGauge_pow hn)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); simp only [Function.comp_def]
    rw [← Real.rpow_natCast t n, ← Real.rpow_mul ht.le,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  have hpos_s : 0 < gaugeHausdorffMeasure (fun t : ℝ ↦ t ^ (s : ℝ)) B :=
    gaugeHausdorffMeasure_pos_of_higherOrder (isGauge_rpow hs0) hord_s hB_pos
  rw [gaugeHausdorffMeasure_rpow hs0] at hpos_s
  exact (ENNReal.coe_le_coe.mpr (by rw [← NNReal.coe_le_coe, hs_coe]; linarith)).trans
    (le_dimH_of_hausdorffMeasure_ne_zero hpos_s.ne')

private lemma higherOrder_logGauge_pow {n : ℕ} (hn : 0 < n) :
    HigherOrder (fun t : ℝ ↦ logGauge (t ^ n)) (fun t : ℝ ↦ t ^ n) := by
  rw [higherOrder_pow_iff hn]; refine higherOrder_logGauge_id.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); simp only [id_eq]
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]

/-- Every locally countable Borel quasi-order `q` on `EuclideanSpace ℝ (Fin n)` (`n > 0`) admits a
closed `q`-antichain `B ⊆ unitCube n` of Hausdorff dimension `n`. -/
theorem exists_closed_antichain_unitCube_dimH {n : ℕ} (hn : 0 < n)
    {q : Preorder (EuclideanSpace ℝ (Fin n))} (hq : IsLocallyCountableBorelPreorder q) :
    ∃ B : Set (EuclideanSpace ℝ (Fin n)), B ⊆ unitCube n ∧ IsClosed B ∧
      IsQuasiOrderAntichain q B ∧ dimH B = n :=
  let ⟨B, h1, h2, h3, h4⟩ := exists_closed_antichain_unitCube_of_higherOrder hn
    (isGauge_logGauge.comp_pow hn) (higherOrder_logGauge_pow hn) hq
  ⟨B, h1, h2, h3, dimH_eq_nat_of_gaugeHausdorffMeasure_logGauge_pow_pos hn h1 h4⟩

/-- **Unit-cube smoothness (`cor:unitinterval`, Hausdorff dimension form)**: every countable Borel
equivalence relation `E` on `EuclideanSpace ℝ (Fin n)` (`n > 0`) is smooth on a closed set
`A ⊆ unitCube n` of Hausdorff dimension `n`. -/
theorem exists_closed_smooth_unitCube_dimH {n : ℕ} (hn : 0 < n)
    {E : Setoid (EuclideanSpace ℝ (Fin n))} (hE : E.IsCountableBorel) :
    ∃ A : Set (EuclideanSpace ℝ (Fin n)), A ⊆ unitCube n ∧ IsClosed A ∧
      (E.comap (Subtype.val : A → EuclideanSpace ℝ (Fin n))).IsSmooth ∧ dimH A = n :=
  let ⟨A, h1, h2, h3, h4⟩ := exists_closed_antichain_unitCube_dimH hn
    (IsLocallyCountableBorelPreorder.of_isCountableBorel hE)
  ⟨A, h1, h2, h3.isSmooth_subtype, h4⟩

end UnitCubeCorollaries

end

end Papers.arxiv_2410_22034
