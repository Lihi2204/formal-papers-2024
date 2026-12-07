module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-François Marckert, Ludovic Morin, "The
   Sylvester question in $\mathbb{R}^d$: convex sets with a flat floor", arXiv:2411.08456 (v2),
   https://arxiv.org/abs/2411.08456, DOI: https://doi.org/10.1214/YY-TN. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08456.TwoDimDecompGeom
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Hypograph Parameterization and Argmax Reduction for `Q2D`

This module implements the probabilistic reduction in the proof of Theorem `theo:peigne`
(`arkiv_version.tex:691–711`):

- `measurable_indicator_Icc_of_continuousOn`, `measure_pi_restrict_univ`, and
  `measure_pi_const_smul`: measure-theoretic utilities on product measures.
- `map_hypoParam_eq_volume_restrict`: sampling `(X, V)` with `X ~ G(x) dx` and `V ~ Unif[0, 1]`
  and setting `(X, V * G(X))` yields the uniform distribution on `hypograph G`.
- `Q2D_succ_eq_lintegral_apex`: splitting a.e. by the unique maximizer of `V_i`, applying the
  vertical rescaling `(x, y) ↦ (x, y / V_{i*})`, and integrating out `V_{i*}` reduces
  `Q2D G (k + 1)` to an integral over `t ∈ (0, 1)` with weight `G(t)` of the `k`-point convex
  position probability together with apex `(t, G(t))`.
-/

namespace Papers.arxiv_2411_08456

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators RealInnerProductSpace

public section

/-! ### Reusable helpers for product measures and `Conca` measurability -/

/-- The `[0, 1]`-truncated indicator of a function continuous on `[0, 1]` is globally measurable. -/
theorem measurable_indicator_Icc_of_continuousOn {G : ℝ → ℝ}
    (hcont : ContinuousOn G (Icc (0 : ℝ) 1)) :
    Measurable ((Icc (0 : ℝ) 1).indicator G) := by
  classical
  refine measurable_of_isOpen fun U hU => ?_
  have hpre : (Icc (0 : ℝ) 1).indicator G ⁻¹' U =
      (Icc (0 : ℝ) 1 ∩ G ⁻¹' U) ∪ (if (0 : ℝ) ∈ U then (Icc (0 : ℝ) 1)ᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · simp [hx]
    · by_cases h0 : (0 : ℝ) ∈ U <;> simp [hx, h0]
  rw [hpre]
  have hrel : ∃ V : Set ℝ, IsOpen V ∧ G ⁻¹' U ∩ Icc (0 : ℝ) 1 = V ∩ Icc (0 : ℝ) 1 := by
    have hcont' : Continuous ((Icc (0 : ℝ) 1).domRestrict G) :=
      continuousOn_iff_continuous_domRestrict.mp hcont
    obtain ⟨V, hVo, hVeq⟩ := isOpen_induced_iff.mp (hU.preimage hcont')
    refine ⟨V, hVo, ?_⟩
    ext x
    constructor
    · rintro ⟨hxU, hxI⟩
      have : (⟨x, hxI⟩ : Icc (0 : ℝ) 1) ∈ Subtype.val ⁻¹' V := by
        rw [hVeq]; exact hxU
      exact ⟨this, hxI⟩
    · rintro ⟨hxV, hxI⟩
      have : (⟨x, hxI⟩ : Icc (0 : ℝ) 1) ∈ (Icc (0 : ℝ) 1).domRestrict G ⁻¹' U := by
        rw [← hVeq]; exact hxV
      exact ⟨this, hxI⟩
  obtain ⟨V, hVo, hVeq⟩ := hrel
  have h1 : MeasurableSet (Icc (0 : ℝ) 1 ∩ G ⁻¹' U) := by
    rw [Set.inter_comm, hVeq]
    exact hVo.measurableSet.inter measurableSet_Icc
  have h2 : MeasurableSet (if (0 : ℝ) ∈ U then (Icc (0 : ℝ) 1)ᶜ else ∅) := by
    split_ifs
    · exact measurableSet_Icc.compl
    · exact MeasurableSet.empty
  exact h1.union h2

/-- Product of restricted measures equals the restriction of the product measure to the box. -/
theorem measure_pi_restrict_univ {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (s : ∀ i, Set (α i)) :
    Measure.pi (fun i => (μ i).restrict (s i)) = (Measure.pi μ).restrict (Set.pi Set.univ s) := by
  refine Measure.pi_eq (μ := fun i => (μ i).restrict (s i)) fun t ht => ?_
  have hpi : Set.pi Set.univ t ∩ Set.pi Set.univ s = Set.pi Set.univ (fun i => t i ∩ s i) := by
    ext f; simp [forall_and]
  rw [Measure.restrict_apply (MeasurableSet.univ_pi ht), hpi, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.restrict_apply (ht i)]

/-- Scaling each factor of a finite product measure by `c < ∞` scales the product by `c ^ |ι|`. -/
theorem measure_pi_const_smul {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (c : ℝ≥0∞) (hc : c ≠ ∞) :
    Measure.pi (fun _ : ι => c • μ) = c ^ Fintype.card ι • Measure.pi (fun _ : ι => μ) := by
  have : IsFiniteMeasure (c • μ) :=
    ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ Set.univ)⟩
  refine Measure.pi_eq (μ := fun _ : ι => c • μ) fun s _ => ?_
  simp only [smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]

/-! ### Hypograph parameterization `(x, v) ↦ (x, v * G(x))` -/

private noncomputable def xMeasure (G : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Icc (0 : ℝ) 1)).withDensity
    (fun x => ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator G x))

private noncomputable def vMeasure : Measure ℝ :=
  volume.restrict (Icc (0 : ℝ) 1)

private noncomputable def hypoParam (G : ℝ → ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.1, p.2 * (Icc (0 : ℝ) 1).indicator G p.1]

private theorem isProbabilityMeasure_vMeasure : IsProbabilityMeasure vMeasure := by
  constructor
  simp [vMeasure]

private theorem isProbabilityMeasure_xMeasure {G : ℝ → ℝ} (hG : G ∈ Conca) :
    IsProbabilityMeasure (xMeasure G) := by
  rw [mem_conca_iff] at hG
  rcases hG with ⟨_, hcont, hnonneg, hint⟩
  constructor
  rw [xMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hcongr : ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator G x) =
      ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (G x) :=
    setLIntegral_congr_fun measurableSet_Icc fun x hx => by simp [Set.indicator_of_mem hx]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
    (ae_restrict_of_forall_mem measurableSet_Icc hnonneg),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    hint, ENNReal.ofReal_one]

private theorem measurable_hypoParam {G : ℝ → ℝ} (hG : G ∈ Conca) :
    Measurable (hypoParam G) := by
  rw [mem_conca_iff] at hG
  have hind : Measurable ((Icc (0 : ℝ) 1).indicator G) :=
    measurable_indicator_Icc_of_continuousOn hG.2.1
  have hpair : Measurable (fun p : ℝ × ℝ => (p.1, p.2 * (Icc (0 : ℝ) 1).indicator G p.1)) :=
    measurable_fst.prodMk (measurable_snd.mul (hind.comp measurable_fst))
  have hEq : hypoParam G =
      equivProd2D.symm ∘ fun p : ℝ × ℝ => (p.1, p.2 * (Icc (0 : ℝ) 1).indicator G p.1) := by
    funext p; simp [hypoParam]
  rw [hEq]
  exact equivProd2D.symm.continuous.measurable.comp hpair

private theorem isClosed_hypograph_of_conca {G : ℝ → ℝ} (hG : G ∈ Conca) :
    IsClosed (hypograph G) := by
  have hsub := hypograph_mem_subPrism hG
  rw [mem_subPrism_iff, isSubPrism_def, isFloor_def] at hsub
  exact hsub.1.1.1.isClosed

private theorem map_hypoParam_eq_volume_restrict {G : ℝ → ℝ} (hG : G ∈ Conca) :
    Measure.map (hypoParam G) ((xMeasure G).prod vMeasure) = volume.restrict (hypograph G) := by
  have : IsProbabilityMeasure (xMeasure G) := isProbabilityMeasure_xMeasure hG
  have : IsProbabilityMeasure vMeasure := isProbabilityMeasure_vMeasure
  have hG' := hG; rw [mem_conca_iff] at hG'
  rcases hG' with ⟨_, hcont, hnonneg, _⟩
  have hmeas := measurable_hypoParam hG
  have hind_meas : Measurable (fun x => ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator G x)) :=
    ENNReal.measurable_ofReal.comp (measurable_indicator_Icc_of_continuousOn hcont)
  ext S hS
  have hslice_meas : Measurable (fun x : ℝ => ∫⁻ y : ℝ, (hypoParam G ⁻¹' S).indicator 1 (x, y)
      ∂vMeasure) := by
    have h1 : Measurable (fun p : ℝ × ℝ => (hypoParam G ⁻¹' S).indicator (1 : ℝ × ℝ → ℝ≥0∞) p) :=
      measurable_const.indicator (hmeas hS)
    exact h1.lintegral_prod_right'
  rw [Measure.map_apply hmeas hS, Measure.restrict_apply hS,
    ← lintegral_indicator_one (hmeas hS),
    lintegral_prod (f := (hypoParam G ⁻¹' S).indicator 1)
      (measurable_const.indicator (hmeas hS)).aemeasurable,
    xMeasure, lintegral_withDensity_eq_lintegral_mul _ hind_meas hslice_meas]
  have hLHS : ∀ x ∈ Icc (0 : ℝ) 1,
      ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator G x) *
        ∫⁻ v, (hypoParam G ⁻¹' S).indicator 1 (x, v) ∂vMeasure =
      ∫⁻ y in Icc (0 : ℝ) (G x), S.indicator 1 (WithLp.toLp 2 ![x, y]) := by
    intro x hx
    rw [Set.indicator_of_mem hx]
    have hGx_nn : 0 ≤ G x := hnonneg x hx
    rcases eq_or_lt_of_le hGx_nn with h0 | hpos
    · rw [← h0, ENNReal.ofReal_zero, zero_mul]
      have : volume (Icc (0 : ℝ) 0) = 0 := by simp
      rw [Measure.restrict_eq_zero.mpr this, lintegral_zero_measure]
    · have hmap_mul : Measure.map (fun v : ℝ => v * G x) vMeasure =
          (ENNReal.ofReal (G x))⁻¹ • volume.restrict (Icc (0 : ℝ) (G x)) := by
        ext A hA
        rw [Measure.map_apply (measurable_mul_const _) hA, vMeasure,
          Measure.restrict_apply ((measurable_mul_const _) hA), smul_apply,
          Measure.restrict_apply hA, smul_eq_mul]
        have hpre : (fun v : ℝ => v * G x) ⁻¹' A ∩ Icc (0 : ℝ) 1 =
            (fun v : ℝ => v * G x) ⁻¹' (A ∩ Icc (0 : ℝ) (G x)) := by
          ext v
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
          constructor
          · rintro ⟨hvA, hv0, hv1⟩
            exact ⟨hvA, mul_nonneg hv0 hpos.le, by nlinarith⟩
          · rintro ⟨hvA, hmul0, hmul1⟩
            exact ⟨hvA, nonneg_of_mul_nonneg_left hmul0 hpos, by nlinarith⟩
        rw [hpre, Real.volume_preimage_mul_right hpos.ne',
          abs_of_pos (inv_pos.mpr hpos), ENNReal.ofReal_inv_of_pos hpos]
      have harg : (fun v : ℝ => (hypoParam G ⁻¹' S).indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, v)) =
          fun v => S.indicator 1 (WithLp.toLp 2 ![x, v * G x]) := by
        funext v
        by_cases hv : WithLp.toLp 2 ![x, v * G x] ∈ S
        · have hmem : (x, v) ∈ hypoParam G ⁻¹' S := by
            simpa [hypoParam, Set.indicator_of_mem hx] using hv
          simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hv]
        · have hmem : (x, v) ∉ hypoParam G ⁻¹' S := by
            simpa [hypoParam, Set.indicator_of_mem hx] using hv
          simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hv]
      rw [harg]
      have hf_meas : Measurable (fun y : ℝ => S.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
          (WithLp.toLp 2 ![x, y])) := by
        have hEq : (fun y : ℝ => S.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
            (WithLp.toLp 2 ![x, y])) =
            S.indicator 1 ∘ equivProd2D.symm ∘ fun y : ℝ => (x, y) := by
          funext y; simp
        rw [hEq]
        exact (measurable_const.indicator hS).comp
          (equivProd2D.symm.continuous.measurable.comp (measurable_const.prodMk measurable_id))
      have hint_map := lintegral_map hf_meas (measurable_mul_const (G x)) (μ := vMeasure)
      rw [hmap_mul, lintegral_smul_measure, smul_eq_mul] at hint_map
      rw [← hint_map, ← mul_assoc,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, one_mul]
  simp only [Pi.mul_apply]
  rw [setLIntegral_congr_fun measurableSet_Icc hLHS]
  set T : Set (ℝ × ℝ) := equivProd2D.symm ⁻¹' (S ∩ hypograph G)
  have hD_meas : MeasurableSet (hypograph G) := (isClosed_hypograph_of_conca hG).measurableSet
  have hT_meas : MeasurableSet T :=
    (hS.inter hD_meas).preimage equivProd2D.symm.continuous.measurable
  have hpre_eq : S ∩ hypograph G = equivProd2D ⁻¹' T := by ext p; simp [T]
  rw [hpre_eq, volume_preserving_equivProd2D.measure_preimage hT_meas.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply hT_meas]
  have hRHS : ∀ x : ℝ, volume (Prod.mk x ⁻¹' T) =
      (Icc (0 : ℝ) 1).indicator
        (fun x => ∫⁻ y in Icc (0 : ℝ) (G x), S.indicator 1 (WithLp.toLp 2 ![x, y])) x := by
    intro x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      have hslice : Prod.mk x ⁻¹' T =
          (fun y : ℝ => equivProd2D.symm (x, y)) ⁻¹' S ∩ Icc (0 : ℝ) (G x) := by
        ext y
        simp only [T, Set.mem_preimage, equivProd2D_symm_apply, Set.mem_inter_iff,
          mem_hypograph_iff, Set.mem_Icc, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨fun ⟨hyS, _, hy0, hyG⟩ => ⟨hyS, hy0, hyG⟩,
          fun ⟨hyS, hy0, hyG⟩ => ⟨hyS, hx, hy0, hyG⟩⟩
      have hpreS_meas : MeasurableSet ((fun y : ℝ => equivProd2D.symm (x, y)) ⁻¹' S) :=
        hS.preimage (equivProd2D.symm.continuous.measurable.comp
          (measurable_const.prodMk measurable_id))
      rw [hslice, ← Measure.restrict_apply hpreS_meas, ← lintegral_indicator_one hpreS_meas]
      refine lintegral_congr fun y => ?_
      by_cases hy : WithLp.toLp 2 ![x, y] ∈ S <;> simp [hy]
    · rw [Set.indicator_of_notMem hx]
      have hslice : Prod.mk x ⁻¹' T = ∅ := by
        ext y
        simp only [T, Set.mem_preimage, equivProd2D_symm_apply, Set.mem_inter_iff,
          mem_hypograph_iff, Set.mem_empty_iff_false, iff_false, Matrix.cons_val_zero]
        exact fun h => hx h.2.1
      rw [hslice, measure_empty]
  simp_rw [hRHS]
  rw [lintegral_indicator measurableSet_Icc]

/-! ### Vertical rescaling and argmax reduction -/

private noncomputable def vertScale (r : ℝ) (hr : 0 < r) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toAffineEquiv
    { toFun := fun p => WithLp.toLp 2 ![p 0, p 1 / r]
      invFun := fun q => WithLp.toLp 2 ![q 0, r * q 1]
      left_inv := fun p => by
        ext i; fin_cases i
        · rfl
        · change r * (p 1 / r) = p 1; exact mul_div_cancel₀ _ hr.ne'
      right_inv := fun q => by
        ext i; fin_cases i
        · rfl
        · change (r * q 1) / r = q 1; exact mul_div_cancel_left₀ _ hr.ne'
      map_add' := fun x y => by
        ext i; fin_cases i
        · rfl
        · change (x 1 + y 1) / r = x 1 / r + y 1 / r; ring
      map_smul' := fun c x => by
        ext i; fin_cases i
        · rfl
        · change (c * x 1) / r = c * (x 1 / r); ring }

private theorem inConvexPositionWithFloor_affineEquiv {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (F_emb : Set (EuclideanSpace ℝ (Fin 2))) (u : Fin n → EuclideanSpace ℝ (Fin 2)) :
    InConvexPositionWithFloor (Φ '' F_emb) (fun i => Φ (u i)) ↔
      InConvexPositionWithFloor F_emb u := by
  rw [inConvexPositionWithFloor_def, inConvexPositionWithFloor_def]
  refine forall_congr' fun i => ?_
  have hrange : Set.range (fun j => Φ (u j)) ∪ Φ '' F_emb = Φ '' (Set.range u ∪ F_emb) := by
    ext y; simp [Set.image_union]
  rw [hrange]
  have hch : convexHull ℝ (Φ '' (Set.range u ∪ F_emb)) =
      Φ '' convexHull ℝ (Set.range u ∪ F_emb) :=
    (Φ.toAffineMap.image_convexHull (Set.range u ∪ F_emb)).symm
  rw [hch]
  have hfr : frontier (Φ '' convexHull ℝ (Set.range u ∪ F_emb)) =
      Φ '' frontier (convexHull ℝ (Set.range u ∪ F_emb)) :=
    (Φ.toContinuousAffineEquiv.toHomeomorph.image_frontier _).symm
  rw [hfr, Φ.injective.mem_set_image]

private theorem vertScale_image_floor2D (r : ℝ) (hr : 0 < r) :
    vertScale r hr '' (embedFloor (by decide : 1 ≤ 2) '' floor2D) =
      embedFloor (by decide : 1 ≤ 2) '' floor2D := by
  rw [embedFloor_floor2D_eq_convexHull]
  change (vertScale r hr).toAffineMap '' _ = _
  rw [(vertScale r hr).toAffineMap.image_convexHull, Set.image_pair]
  congr 1
  congr 1
  · ext i; fin_cases i <;> simp [vertScale]
  · congr 1; ext i; fin_cases i <;> simp [vertScale]

/-- Argmax reduction for `Q2D G (k + 1)`: reduces `(k + 1)`-point convex position in `D_G` to an
integral over `t ∈ (0, 1)` with density `G(t)` of the `k`-point event together with apex
`(t, G(t))`. -/
theorem Q2D_succ_eq_lintegral_apex {G : ℝ → ℝ} (hG : G ∈ Conca) (k : ℕ) :
    Q2D G (k + 1) = (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (G t) *
      (Measure.pi (fun _ : Fin k => volume.restrict (hypograph G)))
        {u : Fin k → EuclideanSpace ℝ (Fin 2) |
          InConvexPositionWithFloor (embedFloor (by decide : 1 ≤ 2) '' floor2D)
            (Fin.cons (WithLp.toLp 2 ![t, G t]) u)}).toReal := by
  have : IsProbabilityMeasure (xMeasure G) := isProbabilityMeasure_xMeasure hG
  have : IsProbabilityMeasure vMeasure := isProbabilityMeasure_vMeasure
  set ν : Measure (ℝ × ℝ) := (xMeasure G).prod vMeasure
  have : IsProbabilityMeasure ν := Measure.prod.instIsProbabilityMeasure _ _
  set F2 : Set (EuclideanSpace ℝ (Fin 2)) := embedFloor (by decide : 1 ≤ 2) '' floor2D
  have hF2_comp : IsCompact F2 := by
    rw [show F2 = convexHull ℝ ({WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 0]} : Set _)
      from embedFloor_floor2D_eq_convexHull]
    exact isCompact_convexHull_of_isCompact (isCompact_singleton.union isCompact_singleton)
  have hvol := volume_hypograph_eq_one hG
  have hmeas_p := measurable_hypoParam hG
  have hmap_ν : Measure.map (hypoParam G) ν = uniformMeasureOn (hypograph G) := by
    rw [uniformMeasureOn_of_volume_eq_one hvol]
    exact map_hypoParam_eq_volume_restrict hG
  set E : Set (Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) := {u | InConvexPositionWithFloor F2 u}
  have hE_meas : MeasurableSet E :=
    (isClosed_inConvexPositionWithFloor (by decide : 1 ≤ 2) hF2_comp).measurableSet
  set Φn : (Fin (k + 1) → ℝ × ℝ) → (Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) :=
    fun z i => hypoParam G (z i)
  have hΦn_meas : Measurable Φn := Measurable.of_eval fun i => hmeas_p.comp (measurable_pi_apply i)
  have hmap_pi : Measure.map Φn (Measure.pi (fun _ : Fin (k + 1) => ν)) =
      Measure.pi (fun _ : Fin (k + 1) => uniformMeasureOn (hypograph G)) := by
    have h1 := Measure.pi_map_pi (μ := fun _ : Fin (k + 1) => ν)
      (f := fun _ : Fin (k + 1) => hypoParam G) (fun _ => hmeas_p.aemeasurable)
    rw [h1]; congr 1; funext _; exact hmap_ν
  set μn : Measure (Fin (k + 1) → ℝ × ℝ) := Measure.pi (fun _ : Fin (k + 1) => ν)
  set S : Set (Fin (k + 1) → ℝ × ℝ) := Φn ⁻¹' E
  have hS_meas : MeasurableSet S := hΦn_meas hE_meas
  have hQ_eq : Q2D G (k + 1) = (μn S).toReal := by
    rw [Q2D_def, QFloor_def, Q_def, Measure.real, ← hmap_pi, Measure.map_apply hΦn_meas hE_meas]
  rw [hQ_eq]
  congr 1
  let A : Fin (k + 1) → Set (Fin (k + 1) → ℝ × ℝ) :=
    fun j => {z | ∀ i : Fin (k + 1), i ≠ j → (z i).2 < (z j).2}
  have hA_meas : ∀ j, MeasurableSet (A j) := fun j => by
    have hEq : A j = ⋂ i : Fin (k + 1), ⋂ (_ : i ≠ j),
        {z : Fin (k + 1) → ℝ × ℝ | (z i).2 < (z j).2} := by ext z; simp [A]
    rw [hEq]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
    exact (isOpen_lt (continuous_snd.comp (continuous_apply i))
      (continuous_snd.comp (continuous_apply j))).measurableSet
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro j₁ j₂ hne
    change Disjoint (A j₁) (A j₂)
    rw [Set.disjoint_left]
    intro z h1 h2
    have l1 := h1 j₂ hne.symm
    have l2 := h2 j₁ hne
    linarith
  have htie_zero : ∀ i j : Fin (k + 1), i ≠ j →
      μn {z : Fin (k + 1) → ℝ × ℝ | (z i).2 = (z j).2} = 0 := by
    intro i j hij
    obtain ⟨j', rfl⟩ : ∃ j' : Fin k, i.succAbove j' = j := Fin.exists_succAbove_eq hij.symm
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ × ℝ) i
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) i
    set T : Set ((ℝ × ℝ) × (Fin k → ℝ × ℝ)) := {p | p.1.2 = (p.2 j').2}
    have hT_meas : MeasurableSet T :=
      (isClosed_eq (continuous_snd.comp continuous_fst)
        (continuous_snd.comp ((continuous_apply j').comp continuous_snd))).measurableSet
    have hpre : {z : Fin (k + 1) → ℝ × ℝ | (z i).2 = (z (i.succAbove j')).2} = e ⁻¹' T := by
      ext z; simp [e, T, Fin.removeNth_apply]
    rw [hpre, hmp.measure_preimage hT_meas.nullMeasurableSet, Measure.prod_apply_symm hT_meas]
    have hslice : ∀ z' : Fin k → ℝ × ℝ, ν ((fun x : ℝ × ℝ => (x, z')) ⁻¹' T) = 0 := by
      intro z'
      have hset : (fun x : ℝ × ℝ => (x, z')) ⁻¹' T = Set.univ ×ˢ {(z' j').2} := by
        ext p; simp [T]
      rw [hset, Measure.prod_prod]
      have hv0 : vMeasure {(z' j').2} = 0 := by
        rw [vMeasure, Measure.restrict_apply (measurableSet_singleton _)]
        exact measure_mono_null Set.inter_subset_left (by simp)
      rw [hv0, mul_zero]
    simp [hslice]
  have hcompl_zero : μn (⋃ j : Fin (k + 1), A j)ᶜ = 0 := by
    have hsub : (⋃ j : Fin (k + 1), A j)ᶜ ⊆
        ⋃ i : Fin (k + 1), ⋃ j : Fin (k + 1), ⋃ (_ : i ≠ j), {z | (z i).2 = (z j).2} := by
      intro z hz
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, A, Set.mem_ofPred_eq,
        not_forall, not_lt] at hz
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun i => (z i).2)
        Finset.univ_nonempty
      obtain ⟨i, hij, hge⟩ := hz j₀
      have hle := hj₀ i (Finset.mem_univ i)
      exact Set.mem_iUnion.mpr
        ⟨i, Set.mem_iUnion.mpr ⟨j₀, Set.mem_iUnion.mpr ⟨hij, le_antisymm hle hge⟩⟩⟩
    refine measure_mono_null hsub ?_
    refine measure_iUnion_null fun i => measure_iUnion_null fun j =>
      measure_iUnion_null fun hij => htie_zero i j hij
  have hS_split : μn S = ∑ j : Fin (k + 1), μn (S ∩ A j) := by
    have h1 : μn S = μn (S ∩ ⋃ j : Fin (k + 1), A j) := by
      have hdiff : μn (S \ (S ∩ ⋃ j : Fin (k + 1), A j)) = 0 :=
        measure_mono_null (fun z hz => fun hU => hz.2 ⟨hz.1, hU⟩) hcompl_zero
      exact (measure_eq_measure_of_null_sdiff Set.inter_subset_left hdiff).symm
    rw [h1, Set.inter_iUnion, measure_iUnion
      (fun j₁ j₂ hne => (hA_disj hne).mono Set.inter_subset_right Set.inter_subset_right)
      (fun j => hS_meas.inter (hA_meas j)),
      tsum_fintype]
  have hsymm : ∀ j : Fin (k + 1), μn (S ∩ A j) = μn (S ∩ A 0) := by
    intro j
    let σ : Fin (k + 1) ≃ Fin (k + 1) := Equiv.swap 0 j
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (k + 1) => ℝ × ℝ) σ
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin (k + 1) => ν) σ
    have hpre : e ⁻¹' (S ∩ A j) = S ∩ A 0 := by
      ext z
      have he_apply : ∀ i, e z i = z (σ.symm i) := fun i => by
        change Equiv.piCongrLeft (fun _ : Fin (k + 1) => ℝ × ℝ) σ z i = z (σ.symm i)
        simp [Equiv.piCongrLeft_apply_eq_cast]
      simp only [Set.mem_preimage, Set.mem_inter_iff, S, E, Set.mem_ofPred_eq, Φn, A]
      constructor
      · rintro ⟨hpos, hmax⟩
        refine ⟨?_, ?_⟩
        · rw [inConvexPositionWithFloor_def] at hpos ⊢
          have hrange : Set.range (fun i => hypoParam G (e z i)) =
              Set.range (fun i => hypoParam G (z i)) := by
            ext p; constructor
            · rintro ⟨i, rfl⟩; exact ⟨σ.symm i, by simp [he_apply]⟩
            · rintro ⟨i, rfl⟩; exact ⟨σ i, by simp [he_apply]⟩
          rw [hrange] at hpos
          intro i; simpa [he_apply] using hpos (σ i)
        · intro i hi
          have hne : σ i ≠ j := by
            intro hEq; apply hi; apply σ.injective; simpa [σ] using hEq
          simpa [he_apply, σ] using hmax (σ i) hne
      · rintro ⟨hpos, hmax⟩
        refine ⟨?_, ?_⟩
        · rw [inConvexPositionWithFloor_def] at hpos ⊢
          have hrange : Set.range (fun i => hypoParam G (e z i)) =
              Set.range (fun i => hypoParam G (z i)) := by
            ext p; constructor
            · rintro ⟨i, rfl⟩; exact ⟨σ.symm i, by simp [he_apply]⟩
            · rintro ⟨i, rfl⟩; exact ⟨σ i, by simp [he_apply]⟩
          rw [hrange]
          intro i; simpa [he_apply] using hpos (σ.symm i)
        · intro i hi
          have hne : σ.symm i ≠ 0 := by
            intro hEq; apply hi; have := congrArg σ hEq; simpa [σ] using this
          simpa [he_apply, σ] using hmax (σ.symm i) hne
    rw [← hpre]
    exact (hmp.measure_preimage (hS_meas.inter (hA_meas j)).nullMeasurableSet).symm
  rw [hS_split]
  simp_rw [hsymm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ × ℝ) 0
  have hmp0 := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) 0
  set μk : Measure (Fin k → ℝ × ℝ) := Measure.pi (fun _ : Fin k => ν)
  set T0 : Set ((ℝ × ℝ) × (Fin k → ℝ × ℝ)) := e0.symm ⁻¹' (S ∩ A 0)
  have hT0_meas : MeasurableSet T0 := e0.symm.measurable (hS_meas.inter (hA_meas 0))
  have hpre0 : S ∩ A 0 = e0 ⁻¹' T0 := by ext z; simp [T0]
  rw [hpre0, hmp0.measure_preimage hT0_meas.nullMeasurableSet, Measure.prod_apply hT0_meas]
  have hslice_meas : Measurable (fun z0 : ℝ × ℝ => μk (Prod.mk z0 ⁻¹' T0)) := by
    have hEq : (fun z0 : ℝ × ℝ => μk (Prod.mk z0 ⁻¹' T0)) =
        fun z0 => ∫⁻ z', T0.indicator 1 (z0, z') ∂μk := by
      funext z0
      rw [← lintegral_indicator_one (hT0_meas.preimage measurable_prodMk_left)]
      refine lintegral_congr fun z' => ?_
      by_cases h : (z0, z') ∈ T0 <;> simp [h]
    rw [hEq]
    exact (measurable_const.indicator hT0_meas).lintegral_prod_right'
  have hG' := hG; rw [mem_conca_iff] at hG'
  have hind_meas : Measurable (fun x => ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator G x)) :=
    ENNReal.measurable_ofReal.comp (measurable_indicator_Icc_of_continuousOn hG'.2.1)
  rw [lintegral_prod _ hslice_meas.aemeasurable, xMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hind_meas (hslice_meas.lintegral_prod_right'),
    ← setLIntegral_congr Ioo_ae_eq_Icc,
    ← lintegral_const_mul _ (hind_meas.mul hslice_meas.lintegral_prod_right')]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  simp only [Pi.mul_apply, Set.indicator_of_mem ht_icc]
  have hinner : ∫⁻ r, μk (Prod.mk (t, r) ⁻¹' T0) ∂vMeasure =
      ENNReal.ofReal (1 / ((k : ℝ) + 1)) *
        (Measure.pi (fun _ : Fin k => volume.restrict (hypograph G)))
          {u : Fin k → EuclideanSpace ℝ (Fin 2) |
            InConvexPositionWithFloor F2 (Fin.cons (WithLp.toLp 2 ![t, G t]) u)} := by
    rw [vMeasure, ← setLIntegral_congr Ioo_ae_eq_Icc]
    have hval : ∀ r ∈ Ioo (0 : ℝ) 1,
        μk (Prod.mk (t, r) ⁻¹' T0) =
          (ENNReal.ofReal r) ^ k *
            (Measure.pi (fun _ : Fin k => volume.restrict (hypograph G)))
              {u : Fin k → EuclideanSpace ℝ (Fin 2) |
                InConvexPositionWithFloor F2 (Fin.cons (WithLp.toLp 2 ![t, G t]) u)} := by
      intro r hr
      set scaleSnd : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 / r)
      set scaleK : (Fin k → ℝ × ℝ) → (Fin k → ℝ × ℝ) := fun z' i => scaleSnd (z' i)
      set Et : Set (Fin k → EuclideanSpace ℝ (Fin 2)) :=
        {u | InConvexPositionWithFloor F2 (Fin.cons (WithLp.toLp 2 ![t, G t]) u)}
      have hEt_meas : MeasurableSet Et := by
        have hcont : Continuous (fun u : Fin k → EuclideanSpace ℝ (Fin 2) =>
            (Fin.cons (WithLp.toLp 2 ![t, G t]) u : Fin (k + 1) → EuclideanSpace ℝ (Fin 2))) :=
          continuous_pi fun j => by
            refine Fin.cases ?_ (fun i => ?_) j
            · simpa using (continuous_const : Continuous
                (fun _ : Fin k → EuclideanSpace ℝ (Fin 2) => WithLp.toLp 2 ![t, G t]))
            · simpa using (continuous_apply (A := fun _ : Fin k => EuclideanSpace ℝ (Fin 2)) i)
        exact hE_meas.preimage hcont.measurable
      set Φk : (Fin k → ℝ × ℝ) → (Fin k → EuclideanSpace ℝ (Fin 2)) :=
        fun z' i => hypoParam G (z' i)
      have hΦk_meas : Measurable Φk :=
        Measurable.of_eval fun i => hmeas_p.comp (measurable_pi_apply i)
      have hpre_eq : Prod.mk (t, r) ⁻¹' T0 =
          scaleK ⁻¹' (Φk ⁻¹' Et) ∩ Set.pi Set.univ (fun _ : Fin k => {p : ℝ × ℝ | p.2 < r}) := by
        ext z'
        simp only [T0, Set.mem_preimage, Set.mem_inter_iff, S, E, Set.mem_ofPred_eq, Φn, A,
          Set.mem_pi, Set.mem_univ, true_implies, scaleK, scaleSnd, Φk, Et]
        let f : Fin (k + 1) → ℝ × ℝ := Fin.cons (t, r) z'
        have he0_symm : e0.symm ((t, r), z') = f := by
          ext j <;> simp [e0, f]
        rw [he0_symm]
        have hA0_iff : (∀ i : Fin (k + 1), i ≠ 0 → (f i).2 < (f 0).2) ↔
            ∀ i : Fin k, (z' i).2 < r := by
          constructor
          · intro h i; simpa [f] using h i.succ (Fin.succ_ne_zero i)
          · intro h j hj
            refine Fin.cases (fun h0 => (h0 rfl).elim) (fun i _ => by simpa [f] using h i) j hj
        have hpos_iff : InConvexPositionWithFloor F2 (fun i => hypoParam G (f i)) ↔
            InConvexPositionWithFloor F2
              (Fin.cons (WithLp.toLp 2 ![t, G t])
                (fun i => hypoParam G ((z' i).1, (z' i).2 / r))) := by
          have hsc := inConvexPositionWithFloor_affineEquiv (vertScale r hr.1) F2
            (fun i => hypoParam G (f i))
          rw [vertScale_image_floor2D r hr.1] at hsc
          rw [← hsc]
          have hfun : (fun i : Fin (k + 1) => vertScale r hr.1 (hypoParam G (f i))) =
              Fin.cons (WithLp.toLp 2 ![t, G t])
                (fun i => hypoParam G ((z' i).1, (z' i).2 / r)) := by
            funext j
            refine Fin.cases ?_ (fun i => ?_) j
            · simp only [f, Fin.cons_zero, hypoParam, Set.indicator_of_mem ht_icc]
              ext l; fin_cases l
              · rfl
              · change (r * G t) / r = G t; exact mul_div_cancel_left₀ _ hr.1.ne'
            · simp only [f, Fin.cons_succ, hypoParam]
              ext l; fin_cases l
              · rfl
              · change ((z' i).2 * (Icc (0 : ℝ) 1).indicator G (z' i).1) / r =
                  ((z' i).2 / r) * (Icc (0 : ℝ) 1).indicator G (z' i).1
                ring
          rw [hfun]
        rw [hA0_iff, hpos_iff]
      rw [hpre_eq]
      have hscale_meas : Measurable scaleSnd := measurable_fst.prodMk (measurable_snd.div_const r)
      have hscaleK_meas : Measurable scaleK :=
        Measurable.of_eval fun i => hscale_meas.comp (measurable_pi_apply i)
      rw [← Measure.restrict_apply ((hΦk_meas hEt_meas).preimage hscaleK_meas),
        ← measure_pi_restrict_univ (fun _ : Fin k => ν) (fun _ => {p : ℝ × ℝ | p.2 < r})]
      have hmap_one : Measure.map scaleSnd (ν.restrict {p : ℝ × ℝ | p.2 < r}) =
          ENNReal.ofReal r • ν := by
        have hrestr : ν.restrict {p : ℝ × ℝ | p.2 < r} =
            (xMeasure G).prod (vMeasure.restrict (Iio r)) := by
          have hEq : {p : ℝ × ℝ | p.2 < r} = Set.univ ×ˢ Iio r := by ext p; simp
          rw [hEq, ← Measure.prod_restrict, Measure.restrict_univ]
        rw [hrestr]
        have hv_map : Measure.map (fun v : ℝ => v / r) (vMeasure.restrict (Iio r)) =
            ENNReal.ofReal r • vMeasure := by
          ext B hB
          rw [Measure.map_apply (measurable_div_const r) hB, smul_apply, smul_eq_mul,
            vMeasure, Measure.restrict_restrict measurableSet_Iio,
            Measure.restrict_apply ((measurable_div_const r) hB), Measure.restrict_apply hB]
          have hI : Iio r ∩ Icc (0 : ℝ) 1 = Ico (0 : ℝ) r := by
            ext v; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
            exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.le.trans hr.2.le⟩⟩
          rw [hI]
          have hpreB : (fun v : ℝ => v / r) ⁻¹' B ∩ Ico (0 : ℝ) r =
              (fun v : ℝ => v * r⁻¹) ⁻¹' (B ∩ Ico (0 : ℝ) 1) := by
            ext v
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, div_eq_mul_inv]
            constructor
            · rintro ⟨hvB, hv0, hvr⟩
              exact ⟨hvB, mul_nonneg hv0 (inv_nonneg.mpr hr.1.le),
                (mul_inv_lt_iff₀ hr.1).mpr (by simpa using hvr)⟩
            · rintro ⟨hvB, hv0, hv1⟩
              exact ⟨hvB, nonneg_of_mul_nonneg_left hv0 (inv_pos.mpr hr.1),
                by simpa using (mul_inv_lt_iff₀ hr.1).mp hv1⟩
          rw [hpreB, Real.volume_preimage_mul_right (inv_ne_zero hr.1.ne'), inv_inv,
            abs_of_pos hr.1]
          congr 1
          have hdiff : volume ((B ∩ Icc (0 : ℝ) 1) \ (B ∩ Ico (0 : ℝ) 1)) = 0 := by
            refine measure_mono_null (fun x hx => ?_)
              (show volume ({(1 : ℝ)} : Set ℝ) = 0 by simp)
            simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ico,
              Set.mem_singleton_iff] at hx ⊢
            have : ¬ x < 1 := fun h => hx.2 ⟨hx.1.1, hx.1.2.1, h⟩
            linarith [hx.1.2.2]
          have hsub : B ∩ Ico (0 : ℝ) 1 ⊆ B ∩ Icc (0 : ℝ) 1 :=
            Set.inter_subset_inter_right B Ico_subset_Icc_self
          exact measure_eq_measure_of_null_sdiff hsub hdiff
        have hprod_map := (Measure.map_prod_map (xMeasure G) (vMeasure.restrict (Iio r))
          measurable_id (measurable_div_const r)).symm
        have hfun_eq : Prod.map (id : ℝ → ℝ) (fun v : ℝ => v / r) = scaleSnd := by
          funext ⟨a, b⟩; rfl
        rw [hfun_eq, Measure.map_id, hv_map, Measure.prod_smul_right] at hprod_map
        exact hprod_map
      have hpi_map : Measure.map scaleK (Measure.pi (fun _ : Fin k => ν.restrict {p | p.2 < r})) =
          (ENNReal.ofReal r) ^ k • μk := by
        have h1 := Measure.pi_map_pi (μ := fun _ : Fin k => ν.restrict {p | p.2 < r})
          (f := fun _ : Fin k => scaleSnd) (fun _ => hscale_meas.aemeasurable)
        rw [h1]
        have h2 : (fun _ : Fin k => Measure.map scaleSnd (ν.restrict {p | p.2 < r})) =
            fun _ => ENNReal.ofReal r • ν := by funext _; exact hmap_one
        rw [h2, measure_pi_const_smul ν (ENNReal.ofReal r) ENNReal.ofReal_ne_top]
        simp [μk]
      rw [← Measure.map_apply hscaleK_meas (hΦk_meas hEt_meas), hpi_map, smul_apply, smul_eq_mul]
      congr 1
      have hmap_k : Measure.map Φk μk =
          Measure.pi (fun _ : Fin k => volume.restrict (hypograph G)) := by
        have h1 := Measure.pi_map_pi (μ := fun _ : Fin k => ν)
          (f := fun _ : Fin k => hypoParam G) (fun _ => hmeas_p.aemeasurable)
        rw [h1]; congr 1; funext _; exact map_hypoParam_eq_volume_restrict hG
      rw [← hmap_k, Measure.map_apply hΦk_meas hEt_meas]
    rw [setLIntegral_congr_fun measurableSet_Ioo hval,
      lintegral_mul_const _ (ENNReal.measurable_ofReal.pow_const k)]
    congr 1
    have hpow : ∫⁻ r in Ioo (0 : ℝ) 1, (ENNReal.ofReal r) ^ k =
        ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ k) :=
      setLIntegral_congr_fun measurableSet_Ioo fun r hr => (ENNReal.ofReal_pow hr.1.le k).symm
    rw [hpow, ← ofReal_integral_eq_lintegral_ofReal
      ((continuous_pow k).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => pow_nonneg hr.1.le k),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    simp [one_div]
  rw [hinner]
  set M : ℝ≥0∞ := (Measure.pi (fun _ : Fin k => volume.restrict (hypograph G)))
    {u : Fin k → EuclideanSpace ℝ (Fin 2) |
      InConvexPositionWithFloor F2 (Fin.cons (WithLp.toLp 2 ![t, G t]) u)}
  have hcancel : ((k + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / ((k : ℝ) + 1)) = 1 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [Nat.cast_add, Nat.cast_one,
      show ((k : ℝ≥0∞) + 1) = ENNReal.ofReal ((k : ℝ) + 1) by
        rw [ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one],
      ← ENNReal.ofReal_mul hk_pos.le, mul_one_div_cancel hk_pos.ne', ENNReal.ofReal_one]
  calc ((k + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (G t) * (ENNReal.ofReal (1 / ((k : ℝ) + 1)) * M))
      = (((k + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / ((k : ℝ) + 1))) *
          (ENNReal.ofReal (G t) * M) := by ring
    _ = ENNReal.ofReal (G t) * M := by rw [hcancel, one_mul]

end

end Papers.arxiv_2411_08456
