module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanpeng Gao, Shengda Liu, Yu-Zhe Liu,
   Yucheng Wang, "Normed modules and The Stieltjes integrations of functions defined on
   finite-dimensional algebras", arXiv:2406.00161v1, https://arxiv.org/abs/2406.00161. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00161.RiemannSubobject
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Applications to Lebesgue–Stieltjes, Riemann–Stieltjes, Substitution, and Riemann Integration

Formalizes Section 4 (`sect:app`, `main.tex` lines 1298–1447) of `arXiv:2406.00161v1` inside
`namespace Papers.«arxiv-2406.00161»`:
* **Section 4.1 (`ex:LSint`)**: Stieltjes measure $u_\varphi$ on `[0, 1]`, right-continuous
  generalized inverse $\varpi$, Galois equivalence $\varpi(y) \le b \iff y \le \varphi(b)$, measure
  preservation $\varpi_* \mathrm{Leb}|_{(\varphi(0), \varphi(1)]} = u_\varphi|_{(0, 1]}$,
  `example_4_1_integrableOn_iff`, `example_4_1_lebesgueStieltjes_integral_eq`, and categorical
  pullback `example_4_1_categorical_pullback` (`Eq. (4.1)`).
* **Section 4.2 (`ex:RSint`)**: `example_4_2_telescoping_measure`,
  `example_4_2_hasRiemannStieltjesIntegral`, `example_4_2_riemannStieltjes_eq_lebesgue`, and
  `example_4_2_deriv_substitution`.
* **Section 4.3 (`app:substitution`)**: `section_4_3_substitution_lebesgue`,
  `section_4_3_substitution_categorical`, `section_4_3_partition_transport`,
  `section_4_3_mvt_deriv_iff`, `section_4_3_substitution_riemannStieltjes`, and
  `section_4_3_substitution_deriv` (`Eqs. (4.3)`–`(4.4)`).
* **Section 4.4 (`app:Lint and Rint`)**: `section_4_4_lebesgue_identity`,
  `riemannSubmodule_integral`, and `section_4_4_riemann_coincidence`.
-/

@[expose] public section

namespace Papers.arxiv_2406_00161

open scoped CategoryTheory NNReal ENNReal MeasureTheory BigOperators
open MeasureTheory MeasureTheory.Measure MeasureTheory.SubdivisionMeasureSpace Set NormedSpace

section LebesgueStieltjes

/-- The genuine Lebesgue–Stieltjes Borel measure $u_\varphi$ on `[0, 1]` induced by a monotone
non-decreasing right-continuous function `φ : StieltjesFunction ℝ` (`Example 4.1`). -/
noncomputable def stieltjesUnitCubeMeasure (φ : StieltjesFunction ℝ) :
    Measure (Icc (0 : ℝ) 1) :=
  φ.measure.comap Subtype.val

/-- **Section 4.1 (`Example 4.1`)**: On every half-open subinterval `(a, b] ⊆ [0, 1]` with
`0 ≤ a ≤ b ≤ 1`, `stieltjesUnitCubeMeasure φ` assigns exact Stieltjes mass `φ b - φ a`. -/
theorem stieltjesUnitCubeMeasure_Ioc (φ : StieltjesFunction ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (_hab : a ≤ b) (hb : b ≤ 1) :
    stieltjesUnitCubeMeasure φ ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⁻¹' Ioc a b) =
      ENNReal.ofReal (φ b - φ a) := by
  have hEmb : MeasurableEmbedding (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  rw [stieltjesUnitCubeMeasure, hEmb.comap_apply, Subtype.image_preimage_coe]
  have hinter : Icc (0 : ℝ) 1 ∩ Ioc a b = Ioc a b :=
    inter_eq_right.mpr fun _ ⟨hax, hxb⟩ ↦ ⟨ha.trans hax.le, hxb.trans hb⟩
  rw [hinter, φ.measure_Ioc a b]

/-- **Example 4.1 (`u_φ([0, 1]) = φ(1) - φ(0)`)**: The total Stieltjes measure of `(0, 1]` under
`φ` equals `ENNReal.ofReal (φ 1 - φ 0)`. -/
theorem stieltjesMeasure_Ioc_unit (φ : StieltjesFunction ℝ) :
    φ.measure (Ioc 0 1) = ENNReal.ofReal (φ 1 - φ 0) :=
  φ.measure_Ioc 0 1

/-- Right-continuous generalized inverse $\varpi(y) = \inf \{x \in [0, 1] \mid y \le \varphi(x)\}$
of a monotone right-continuous function `φ : StieltjesFunction ℝ` on `[0, 1]` (`Example 4.1`). -/
noncomputable def stieltjesGenInv (φ : StieltjesFunction ℝ) (y : ℝ) : ℝ :=
  sInf {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ y ≤ φ x}

private theorem stieltjesGenInv_monotone_cap (φ : StieltjesFunction ℝ) :
    Monotone (fun y ↦ stieltjesGenInv φ (min y (φ 1))) := fun _ y₂ hy ↦
  csInf_le_csInf ⟨0, fun _ hx ↦ hx.1.1⟩ ⟨1, ⟨by norm_num, by norm_num⟩, min_le_right y₂ (φ 1)⟩
    fun _ ⟨hx1, hx2⟩ ↦ ⟨hx1, (min_le_min hy le_rfl).trans hx2⟩

/-- Monotonicity of the right-continuous generalized inverse `stieltjesGenInv φ` on
`(φ 0, φ 1]`. -/
theorem stieltjesGenInv_monotone_on (φ : StieltjesFunction ℝ) :
    MonotoneOn (stieltjesGenInv φ) (Ioc (φ 0) (φ 1)) := fun _ hy₁ _ hy₂ hy ↦ by
  simpa only [min_eq_left hy₁.2, min_eq_left hy₂.2] using stieltjesGenInv_monotone_cap φ hy

/-- Bounds `0 ≤ stieltjesGenInv φ y ≤ 1` for every `y ∈ (φ 0, φ 1]`. -/
theorem stieltjesGenInv_mem_Icc (φ : StieltjesFunction ℝ) {y : ℝ} (hy : y ∈ Ioc (φ 0) (φ 1)) :
    stieltjesGenInv φ y ∈ Icc (0 : ℝ) 1 :=
  ⟨le_csInf ⟨1, ⟨by norm_num, by norm_num⟩, hy.2⟩ fun _ hx ↦ hx.1.1,
    csInf_le ⟨0, fun _ hx ↦ hx.1.1⟩ ⟨⟨by norm_num, by norm_num⟩, hy.2⟩⟩

/-- **Fundamental Quantile Galois Equivalence (`Example 4.1`)**:
For monotone right-continuous `φ : StieltjesFunction ℝ`, `y ∈ (φ 0, φ 1]`, and `b ∈ [0, 1]`,
$\varpi(y) \le b \iff y \le \varphi(b)$. -/
theorem stieltjesGenInv_le_iff (φ : StieltjesFunction ℝ) {y : ℝ} (hy : y ∈ Ioc (φ 0) (φ 1))
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    stieltjesGenInv φ y ≤ b ↔ y ≤ φ b := by
  let S : Set ℝ := {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ y ≤ φ x}
  constructor
  · intro hle
    by_contra hlt
    push Not at hlt
    rcases Metric.continuousWithinAt_iff.mp (φ.right_continuous b) ((y - φ b) / 2)
      (by linarith) with ⟨δ, hδ, hdist⟩
    have hne : S.Nonempty := ⟨1, ⟨by norm_num, by norm_num⟩, hy.2⟩
    rcases exists_lt_of_csInf_lt hne (lt_of_le_of_lt hle (lt_add_of_pos_right b hδ)) with
      ⟨x, hxS, hxδ⟩
    rcases le_or_gt x b with hxb | hbx
    · exact absurd (hxS.2.trans (φ.mono hxb)) (not_le.mpr hlt)
    · have hdf : dist (φ x) (φ b) < (y - φ b) / 2 :=
        hdist hbx.le (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hbx)]; linarith)
      rw [Real.dist_eq, abs_lt] at hdf
      have : y ≤ φ x := hxS.2
      linarith
  · exact fun hyb ↦ csInf_le ⟨0, fun _ hx ↦ hx.1.1⟩ ⟨⟨hb0, hb1⟩, hyb⟩

/-- **Strict Positivity of Generalized Inverse (`Example 4.1`)**:
For every `y ∈ (φ 0, φ 1]`, `0 < stieltjesGenInv φ y ≤ 1`. -/
theorem stieltjesGenInv_mem_Ioc (φ : StieltjesFunction ℝ) {y : ℝ} (hy : y ∈ Ioc (φ 0) (φ 1)) :
    stieltjesGenInv φ y ∈ Ioc (0 : ℝ) 1 := by
  refine ⟨?_, (stieltjesGenInv_mem_Icc φ hy).2⟩
  by_contra hle
  push Not at hle
  exact lt_irrefl (φ 0) (hy.1.trans_le ((stieltjesGenInv_le_iff φ hy le_rfl (by norm_num)).mp hle))

/-- **Measure Preservation of the Generalized Inverse (`Example 4.1`)**:
Pushing forward Lebesgue measure restricted to `(φ 0, φ 1]` along `stieltjesGenInv φ` yields
the Stieltjes measure `φ.measure.restrict (Ioc 0 1)`. -/
theorem map_stieltjesGenInv_volume_Ioc (φ : StieltjesFunction ℝ) :
    Measure.map (stieltjesGenInv φ) (volume.restrict (Ioc (φ 0) (φ 1))) =
      φ.measure.restrict (Ioc 0 1) := by
  let g : ℝ → ℝ := fun y ↦ stieltjesGenInv φ (min y (φ 1))
  have hmeas_g : Measurable g := (stieltjesGenInv_monotone_cap φ).measurable
  have hae_eq : (stieltjesGenInv φ) =ᵐ[volume.restrict (Ioc (φ 0) (φ 1))] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    simp only [g, min_eq_left hy.2]
  rw [Measure.map_congr hae_eq]
  let μL : Measure ℝ := Measure.map g (volume.restrict (Ioc (φ 0) (φ 1)))
  let μR : Measure ℝ := φ.measure.restrict (Ioc 0 1)
  have hfinL : IsFiniteMeasure μL := ⟨by
    rw [Measure.map_apply hmeas_g MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hfinR : IsFiniteMeasure μR := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, φ.measure_Ioc 0 1]
    exact ENNReal.ofReal_lt_top⟩
  refine Measure.ext_of_Iic μL μR fun b ↦ ?_
  rw [Measure.map_apply hmeas_g measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage hmeas_g),
    Measure.restrict_apply measurableSet_Iic]
  have hpre_eq : g ⁻¹' Iic b ∩ Ioc (φ 0) (φ 1) =
      stieltjesGenInv φ ⁻¹' Iic b ∩ Ioc (φ 0) (φ 1) := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, g]
    exact ⟨fun ⟨h, hy0, hy1⟩ ↦ ⟨(min_eq_left hy1) ▸ h, hy0, hy1⟩,
      fun ⟨h, hy0, hy1⟩ ↦ ⟨(min_eq_left hy1).symm ▸ h, hy0, hy1⟩⟩
  rw [hpre_eq]
  by_cases hb0 : b ≤ 0
  · have hleft : stieltjesGenInv φ ⁻¹' Iic b ∩ Ioc (φ 0) (φ 1) = ∅ :=
      eq_empty_of_forall_notMem
        fun y ⟨hle, hy⟩ ↦ by linarith [(stieltjesGenInv_mem_Ioc φ hy).1, mem_Iic.mp hle]
    have hright : Iic b ∩ Ioc (0 : ℝ) 1 = ∅ :=
      eq_empty_of_forall_notMem fun x ⟨hxb, hx0, _⟩ ↦ by linarith [mem_Iic.mp hxb]
    rw [hleft, hright, measure_empty, measure_empty]
  · push Not at hb0
    by_cases hb1 : 1 ≤ b
    · have hleft : stieltjesGenInv φ ⁻¹' Iic b ∩ Ioc (φ 0) (φ 1) = Ioc (φ 0) (φ 1) :=
        inter_eq_right.mpr fun y hy ↦ (stieltjesGenInv_mem_Icc φ hy).2.trans hb1
      have hright : Iic b ∩ Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) 1 :=
        inter_eq_right.mpr fun x hx ↦ hx.2.trans hb1
      rw [hleft, hright, Real.volume_Ioc, φ.measure_Ioc 0 1]
    · push Not at hb1
      have hleft : stieltjesGenInv φ ⁻¹' Iic b ∩ Ioc (φ 0) (φ 1) = Ioc (φ 0) (φ b) := by
        ext y
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc]
        exact ⟨fun ⟨hle, hy0, hy1⟩ ↦
            ⟨hy0, (stieltjesGenInv_le_iff φ ⟨hy0, hy1⟩ hb0.le hb1.le).mp hle⟩,
          fun ⟨hy0, hyb⟩ ↦ let hy1 := hyb.trans (φ.mono hb1.le)
            ⟨(stieltjesGenInv_le_iff φ ⟨hy0, hy1⟩ hb0.le hb1.le).mpr hyb, hy0, hy1⟩⟩
      have hright : Iic b ∩ Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) b := by
        ext x
        simp only [mem_inter_iff, mem_Iic, mem_Ioc]
        exact ⟨fun ⟨hxb, hx0, _⟩ ↦ ⟨hx0, hxb⟩, fun ⟨hx0, hxb⟩ ↦ ⟨hxb, hx0, hxb.trans hb1.le⟩⟩
      rw [hleft, hright, Real.volume_Ioc, φ.measure_Ioc 0 b]

private theorem aemeasurable_stieltjesGenInv (φ : StieltjesFunction ℝ) :
    AEMeasurable (stieltjesGenInv φ) (volume.restrict (Ioc (φ 0) (φ 1))) := by
  have hmeas_g : Measurable (fun y ↦ stieltjesGenInv φ (min y (φ 1))) :=
    (stieltjesGenInv_monotone_cap φ).measurable
  refine hmeas_g.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  simp only [min_eq_left hy.2]

/-- **Section 4.1, Example 4.1 (`formula:cat-LSint`) — Lebesgue–Stieltjes Integrability
Equivalence**: `f` is `φ.measure`-integrable on `(0, 1]` iff `f ∘ ϖ` is Lebesgue-integrable on
`(φ 0, φ 1]` (equivalently `IntervalIntegrable` on `[φ 0, φ 1]`). -/
theorem example_4_1_integrableOn_iff (φ : StieltjesFunction ℝ) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (φ.measure.restrict (Ioc 0 1))) :
    (IntegrableOn f (Ioc 0 1) φ.measure ↔
      IntegrableOn (fun y ↦ f (stieltjesGenInv φ y)) (Ioc (φ 0) (φ 1)) volume) ∧
      (IntegrableOn f (Ioc 0 1) φ.measure ↔
        IntervalIntegrable (fun y ↦ f (stieltjesGenInv φ y)) volume (φ 0) (φ 1)) := by
  have hmap := map_stieltjesGenInv_volume_Ioc φ
  have hiff1 : IntegrableOn f (Ioc 0 1) φ.measure ↔
      IntegrableOn (fun y ↦ f (stieltjesGenInv φ y)) (Ioc (φ 0) (φ 1)) volume := by
    have hf' : AEStronglyMeasurable f
        (Measure.map (stieltjesGenInv φ) (volume.restrict (Ioc (φ 0) (φ 1)))) := by
      simpa [hmap] using hf
    have him := (integrable_map_measure hf' (aemeasurable_stieltjesGenInv φ)).symm
    change Integrable (f ∘ stieltjesGenInv φ) (volume.restrict (Ioc (φ 0) (φ 1))) ↔
      Integrable f (Measure.map (stieltjesGenInv φ) (volume.restrict (Ioc (φ 0) (φ 1)))) at him
    rw [hmap] at him
    exact him.symm
  exact ⟨hiff1,
    hiff1.trans (intervalIntegrable_iff_integrableOn_Ioc_of_le (φ.mono (by norm_num))).symm⟩

/-- **Section 4.1, Example 4.1 (`formula:cat-LSint`) — Lebesgue–Stieltjes Substitution**:
$(\mathrm{L\text{-}S})\int_0^1 f(x)\,d\varphi(x) =
\int_{\varphi(0)}^{\varphi(1)} f(\varpi(y))\,dy$. -/
theorem example_4_1_lebesgueStieltjes_integral_eq (φ : StieltjesFunction ℝ) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (φ.measure.restrict (Ioc 0 1))) :
    ∫ x in Ioc 0 1, f x ∂φ.measure =
      ∫ y in φ 0..φ 1, f (stieltjesGenInv φ y) := by
  have hmap := map_stieltjesGenInv_volume_Ioc φ
  have hf' : AEStronglyMeasurable f
      (Measure.map (stieltjesGenInv φ) (volume.restrict (Ioc (φ 0) (φ 1)))) := by
    simpa [hmap] using hf
  have hint_map := integral_map (aemeasurable_stieltjesGenInv φ) hf'
  rw [hmap] at hint_map
  rw [hint_map, intervalIntegral.integral_of_le (φ.mono (by norm_num))]

/-- **Section 4.1, Eq. (4.1) (`formula:cat-LSint`) — Categorical $\widehat{T}$ Pullback Identity**:
For an L-condition Lebesgue subdivision space `I₂` on `[x₀, x₁]` and a strictly increasing
continuous order-isomorphism `κ : [0, 1] ≃o [x₀, x₁]`, `I₁ := I₂.pullbackOrderIso zero_le_one κ`
satisfies $\widehat{T}_1(f) = \widehat{T}_2(f \circ \kappa^{-1})$. -/
theorem example_4_1_categorical_pullback {x₀ x₁ : ℝ} (hx : x₀ < x₁)
    (κ : Icc (0 : ℝ) 1 ≃o Icc x₀ x₁) :
    let I₂ := lConditionSubdivisionSpace x₀ x₁ hx
    let I₁ := I₂.pullbackOrderIso zero_le_one κ
    let κHomeo : Icc (0 : ℝ) 1 ≃ₜ Icc x₀ x₁ :=
      { toEquiv := κ.toEquiv
        continuous_toFun := OrderIso.continuous κ
        continuous_invFun := OrderIso.continuous κ.symm }
    let e : I₁.Cube 1 ≃ᵐ I₂.Cube 1 :=
      (MeasurableEquiv.piCongrRight fun _ : Fin 1 ↦ κHomeo.toMeasurableEquiv :
        I₁.Cube 1 ≃ᵐ I₂.Cube 1)
    ∀ (f : Lp ℝ 1 (I₁.cubeMeasure 1)) (g : Lp ℝ 1 (I₂.cubeMeasure 1)),
      (∀ᵐ y : I₂.Cube 1 ∂(I₂.cubeMeasure 1), g y = f (e.symm y)) →
      categoricalIntegralValue I₁ (AlgHom.id ℝ ℝ) 1 f =
        categoricalIntegralValue I₂ (AlgHom.id ℝ ℝ) 1 g := by
  intro I₂ I₁ κHomeo e f g hg
  let p₁ : I₁.Cube 1 ≃ᵐ Icc I₁.leftEnd I₁.rightEnd :=
    MeasurableEquiv.piUnique fun _ : Fin 1 ↦ Icc I₁.leftEnd I₁.rightEnd
  let p₂ : I₂.Cube 1 ≃ᵐ Icc I₂.leftEnd I₂.rightEnd :=
    MeasurableEquiv.piUnique fun _ : Fin 1 ↦ Icc I₂.leftEnd I₂.rightEnd
  have hpi₁ : MeasurePreserving p₁ (I₁.cubeMeasure 1) I₁.measure :=
    measurePreserving_piUnique fun _ : Fin 1 ↦ I₁.measure
  have hpi₂ : MeasurePreserving p₂ (I₂.cubeMeasure 1) I₂.measure :=
    measurePreserving_piUnique fun _ : Fin 1 ↦ I₂.measure
  have hcomap_cube : I₁.cubeMeasure 1 = Measure.comap e (I₂.cubeMeasure 1) := by
    symm
    refine comap_eq_of_image_eq e.measurableEmbedding fun s hs ↦ ?_
    have himg : p₂ '' (e '' s) = κ '' (p₁ '' s) := by
      ext z
      simp only [mem_image]
      constructor
      · rintro ⟨_, ⟨x, hxs, rfl⟩, rfl⟩
        exact ⟨x 0, ⟨x, hxs, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hxs, rfl⟩, rfl⟩
        exact ⟨e x, ⟨x, hxs, rfl⟩, rfl⟩
    have hm₂ : I₂.cubeMeasure 1 (e '' s) = I₂.measure (p₂ '' (e '' s)) := by
      rw [← hpi₂.measure_preimage
        ((p₂.measurableSet_image.mpr (e.measurableSet_image.mpr hs)).nullMeasurableSet),
        p₂.preimage_image]
    have hm₁ : I₁.cubeMeasure 1 s = I₁.measure (p₁ '' s) := by
      rw [← hpi₁.measure_preimage ((p₁.measurableSet_image.mpr hs).nullMeasurableSet),
        p₁.preimage_image]
    rw [hm₂, himg, hm₁]
    have hκ_eq : I₁.measure = Measure.comap κ I₂.measure :=
      pullbackOrderIso_measure I₂ zero_le_one κ
    rw [hκ_eq]
    have hκ_emb : MeasurableEmbedding (κ : Icc (0 : ℝ) 1 → Icc I₂.leftEnd I₂.rightEnd) :=
      κHomeo.measurableEmbedding
    exact (hκ_emb.comap_apply I₂.measure (p₁ '' s)).symm
  exact corollary_3_6_categorical (AlgHom.id ℝ ℝ) (AlgHom.id ℝ ℝ) I₁ I₂ 1 e hcomap_cube f g hg

end LebesgueStieltjes

section RiemannStieltjesSection

/-- **Section 4.2, Example 4.2 (`main.tex` line 1378)**:
$(\mathrm{R\text{-}S})\int_0^1 1\,d\varphi(x) = \varphi(1) - \varphi(0)$. -/
theorem example_4_2_telescoping_measure (φ : ℝ → ℝ) :
    HasRiemannStieltjesIntegral (fun _ ↦ 1) φ 0 1 (φ 1 - φ 0) := by
  simpa only [one_mul] using hasRiemannStieltjesIntegral_const φ 0 1 1

/-- **Section 4.2, Example 4.2 (`formula:cat-RSint`)**: For monotone right-continuous
`φ : StieltjesFunction ℝ` and `ContinuousOn f (Icc 0 1)`,
$(\mathrm{R\text{-}S})\int_0^1 f\,d\varphi = \int_{\varphi(0)}^{\varphi(1)} f(\varpi(y))\,dy$. -/
theorem example_4_2_hasRiemannStieltjesIntegral (φ : StieltjesFunction ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) :
    HasRiemannStieltjesIntegral f φ 0 1 (∫ y in φ 0..φ 1, f (stieltjesGenInv φ y)) := by
  have hrs := hasRiemannStieltjesIntegral_stieltjesFunction φ zero_le_one hf
  have hmeas : AEStronglyMeasurable f (φ.measure.restrict (Ioc 0 1)) :=
    (hf.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  rwa [example_4_1_lebesgueStieltjes_integral_eq φ hmeas] at hrs

/-- **Section 4.2, Example 4.2 (`formula:cat-RSint` — Lebesgue–Stieltjes Equivalence)**. -/
theorem example_4_2_riemannStieltjes_eq_lebesgue (φ : StieltjesFunction ℝ) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (φ.measure.restrict (Ioc 0 1))) :
    ∫ x in Ioc 0 1, f x ∂φ.measure =
      ∫ y in φ 0..φ 1, f (stieltjesGenInv φ y) :=
  example_4_1_lebesgueStieltjes_integral_eq φ hf

/-- **Section 4.2, Example 4.2 (Smooth Monotone Density Form)**:
$\int_0^1 f(\varphi(x))\varphi'(x)\,dx = \int_{\varphi(0)}^{\varphi(1)} f(y)\,dy$. -/
theorem example_4_2_deriv_substitution {φ φ' : ℝ → ℝ}
    (hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (φ' x) x)
    (hcont : ContinuousOn φ' (uIcc (0 : ℝ) 1))
    {f : ℝ → ℝ} (hf : ContinuousOn f (φ '' uIcc (0 : ℝ) 1)) :
    (∫ x in (0 : ℝ)..1, (f (φ x)) * φ' x) = ∫ y in φ 0..φ 1, f y := by
  simpa [mul_comm] using intervalIntegral.integral_comp_mul_deriv' hderiv hcont hf

end RiemannStieltjesSection

section SubstitutionRules

/-- **Section 4.3 (`Substitution1`, Eq. (4.3)) — Measure-Theoretic Substitution Rule**. -/
theorem section_4_3_substitution_lebesgue (η : StieltjesFunction ℝ) {α β : ℝ}
    (h0 : η 0 = α) (h1 : η 1 = β) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (η.measure.restrict (Ioc 0 1))) :
    ∫ x in Ioc 0 1, f x ∂η.measure =
      ∫ y in α..β, f (stieltjesGenInv η y) := by
  rw [← h0, ← h1]
  exact example_4_1_lebesgueStieltjes_integral_eq η hf

/-- **Section 4.3 (`Substitution1`, Eq. (4.3)) — Categorical Pullback Form**. -/
theorem section_4_3_substitution_categorical {α β : ℝ} (hαβ : α < β)
    (κ : Icc (0 : ℝ) 1 ≃o Icc α β) :
    let I₂ := lConditionSubdivisionSpace α β hαβ
    let I₁ := I₂.pullbackOrderIso zero_le_one κ
    let κHomeo : Icc (0 : ℝ) 1 ≃ₜ Icc α β :=
      { toEquiv := κ.toEquiv
        continuous_toFun := OrderIso.continuous κ
        continuous_invFun := OrderIso.continuous κ.symm }
    let e : I₁.Cube 1 ≃ᵐ I₂.Cube 1 :=
      (MeasurableEquiv.piCongrRight fun _ : Fin 1 ↦ κHomeo.toMeasurableEquiv :
        I₁.Cube 1 ≃ᵐ I₂.Cube 1)
    ∀ (f : Lp ℝ 1 (I₁.cubeMeasure 1)) (g : Lp ℝ 1 (I₂.cubeMeasure 1)),
      (∀ᵐ y : I₂.Cube 1 ∂(I₂.cubeMeasure 1), g y = f (e.symm y)) →
      categoricalIntegralValue I₁ (AlgHom.id ℝ ℝ) 1 f =
        categoricalIntegralValue I₂ (AlgHom.id ℝ ℝ) 1 g :=
  example_4_1_categorical_pullback hαβ κ

private noncomputable def monotoneHomeoIcc {η ϖ : ℝ → ℝ}
    (hcont : ContinuousOn η (Icc (0 : ℝ) 1)) (hstrict : StrictMonoOn η (Icc 0 1))
    (hinv : ∀ x ∈ Icc (0 : ℝ) 1, ϖ (η x) = x) :
    Icc (0 : ℝ) 1 ≃ₜ Icc (η 0) (η 1) :=
  let himg : η '' Icc (0 : ℝ) 1 = Icc (η 0) (η 1) := Subset.antisymm
    (fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨hstrict.monotoneOn ⟨le_rfl, by norm_num⟩ hx hx.1,
      hstrict.monotoneOn hx ⟨by norm_num, le_rfl⟩ hx.2⟩)
    (intermediate_value_Icc (by norm_num) hcont)
  let eqv : Icc (0 : ℝ) 1 ≃ Icc (η 0) (η 1) :=
    { toFun := fun x ↦ ⟨η x.1, by rw [← himg]; exact mem_image_of_mem η x.2⟩
      invFun := fun y ↦ ⟨ϖ y.1, by
        have hy : y.1 ∈ η '' Icc (0 : ℝ) 1 := by rw [himg]; exact y.2
        rcases hy with ⟨x, hx, hxy⟩; rw [← hxy, hinv x hx]; exact hx⟩
      left_inv := fun x ↦ Subtype.ext (hinv x.1 x.2)
      right_inv := fun y ↦ Subtype.ext (by
        have hy : y.1 ∈ η '' Icc (0 : ℝ) 1 := by rw [himg]; exact y.2
        rcases hy with ⟨x, hx, hxy⟩; simp [← hxy, hinv x hx]) }
  have hc : Continuous eqv :=
    Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hcont) _
  hc.homeoOfEquivCompactToT2

private theorem monotoneHomeoIcc_apply {η ϖ : ℝ → ℝ}
    (hcont : ContinuousOn η (Icc (0 : ℝ) 1)) (hstrict : StrictMonoOn η (Icc 0 1))
    (hinv : ∀ x ∈ Icc (0 : ℝ) 1, ϖ (η x) = x) (x : Icc (0 : ℝ) 1) :
    (monotoneHomeoIcc hcont hstrict hinv x : ℝ) = η x.1 := rfl

private theorem monotoneHomeoIcc_symm_apply {η ϖ : ℝ → ℝ}
    (hcont : ContinuousOn η (Icc (0 : ℝ) 1)) (hstrict : StrictMonoOn η (Icc 0 1))
    (hinv : ∀ x ∈ Icc (0 : ℝ) 1, ϖ (η x) = x) (y : Icc (η 0) (η 1)) :
    ((monotoneHomeoIcc hcont hstrict hinv).symm y : ℝ) = ϖ y.1 := rfl

private theorem partitionMesh_lt_of_forall_lt {a b δ : ℝ} (P : TaggedPartition a b) (hδ : 0 < δ)
    (h : ∀ i : Fin P.n, P.pts i.succ - P.pts i.castSucc < δ) : partitionMesh P < δ := by
  by_cases hn : P.n = 0
  · have : (Finset.univ : Finset (Fin P.n)) = ∅ := by ext i; exact Fin.elim0 (hn ▸ i)
    rw [partitionMesh_def, this, Finset.fold_empty]
    exact hδ
  · have hne : (Finset.univ : Finset (Fin P.n)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hn⟩, by simp⟩
    obtain ⟨m, hm⟩ := Finset.exists_max_image Finset.univ
      (fun i ↦ P.pts i.succ - P.pts i.castSucc) hne
    refine (partitionMesh_le_iff P (P.subinterval_nonneg m) ?_).trans_lt (h m)
    exact fun i ↦ hm.2 i (Finset.mem_univ i)

/-- **Section 4.3 (`Eq. (4.4)` — Order-Homeomorphism Partition Transport)**:
For continuous strictly increasing `η` on `[0, 1]` with left inverse `ϖ` and ANY `f : ℝ → ℝ`,
$(\mathrm{R\text{-}S})\int_0^1 f\,d\eta =
(\mathrm{R\text{-}S})\int_{\eta(0)}^{\eta(1)} f \circ \varpi\,dy$. -/
theorem section_4_3_partition_transport {η ϖ : ℝ → ℝ}
    (hcont : ContinuousOn η (Icc (0 : ℝ) 1)) (hstrict : StrictMonoOn η (Icc 0 1))
    (hinv : ∀ x ∈ Icc (0 : ℝ) 1, ϖ (η x) = x) (f : ℝ → ℝ) (val : ℝ) :
    HasRiemannStieltjesIntegral f η 0 1 val ↔
      HasRiemannStieltjesIntegral (fun y ↦ f (ϖ y)) id (η 0) (η 1) val := by
  let h : Icc (0 : ℝ) 1 ≃ₜ Icc (η 0) (η 1) := monotoneHomeoIcc hcont hstrict hinv
  have hmono_symm : ∀ y₁ y₂ : Icc (η 0) (η 1), y₁ ≤ y₂ → h.symm y₁ ≤ h.symm y₂ := by
    intro y₁ y₂ hy
    by_contra hlt
    have hη_lt := hstrict (h.symm y₂).2 (h.symm y₁).2 (lt_of_not_ge hlt)
    rw [← monotoneHomeoIcc_apply hcont hstrict hinv, ← monotoneHomeoIcc_apply hcont hstrict hinv]
      at hη_lt
    change (h (h.symm y₂) : ℝ) < (h (h.symm y₁) : ℝ) at hη_lt
    simp only [Homeomorph.apply_symm_apply] at hη_lt
    exact (not_lt.mpr hy) hη_lt
  have hC1 : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hC2 : CompactSpace (Icc (η 0) (η 1)) := isCompact_iff_compactSpace.mp isCompact_Icc
  have huc_fwd : UniformContinuous h := CompactSpace.uniformContinuous_of_continuous h.continuous
  have huc_bwd : UniformContinuous h.symm :=
    CompactSpace.uniformContinuous_of_continuous h.symm.continuous
  constructor
  · intro hRS ε hε
    obtain ⟨δ₀, hδ₀, hP⟩ := hRS ε hε
    obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuous_iff.mp huc_bwd δ₀ hδ₀
    refine ⟨δ, hδ, fun Q hQ ↦ ?_⟩
    let P : TaggedPartition 0 1 :=
      { n := Q.n
        pts := fun k ↦ (h.symm ⟨Q.pts k, Q.pts_ge_left k, Q.pts_le_right k⟩ : ℝ)
        tags := fun i ↦ (h.symm ⟨Q.tags i, Q.tag_mem_Icc i⟩ : ℝ)
        left_eq := by
          have h0 : h ⟨0, by norm_num, by norm_num⟩ = ⟨η 0, le_rfl,
              hstrict.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)⟩ :=
            Subtype.ext (monotoneHomeoIcc_apply hcont hstrict hinv _)
          simp [Q.left_eq, ← h0]
        right_eq := by
          have h1 : h ⟨1, by norm_num, by norm_num⟩ = ⟨η 1,
              hstrict.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num),
              le_rfl⟩ := Subtype.ext (monotoneHomeoIcc_apply hcont hstrict hinv _)
          simp [Q.right_eq, ← h1]
        pts_mono := fun a b hab ↦ hmono_symm _ _ (Q.pts_mono hab)
        tag_ge := fun i ↦ hmono_symm _ _ (Q.tag_ge i)
        tag_le := fun i ↦ hmono_symm _ _ (Q.tag_le i) }
    have hmeshP : partitionMesh P < δ₀ := partitionMesh_lt_of_forall_lt P hδ₀ fun i ↦ by
      have hdist_Q : dist (⟨Q.pts i.succ, Q.pts_ge_left i.succ, Q.pts_le_right i.succ⟩ :
          Icc (η 0) (η 1))
          ⟨Q.pts i.castSucc, Q.pts_ge_left i.castSucc, Q.pts_le_right i.castSucc⟩ < δ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (Q.subinterval_nonneg i)]
        exact (subinterval_le_partitionMesh Q i).trans_lt hQ
      have hdist_P := hδ_unif hdist_Q
      rwa [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (P.subinterval_nonneg i)] at hdist_P
    have hsum_eq : riemannStieltjesSum Q (fun y ↦ f (ϖ y)) id = riemannStieltjesSum P f η := by
      simp only [riemannStieltjesSum_def, id_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have ht1 : η (P.pts i.succ) = Q.pts i.succ := by
        rw [← monotoneHomeoIcc_apply hcont hstrict hinv]
        exact congrArg Subtype.val
          (h.apply_symm_apply ⟨Q.pts i.succ, Q.pts_ge_left i.succ, Q.pts_le_right i.succ⟩)
      have ht0 : η (P.pts i.castSucc) = Q.pts i.castSucc := by
        rw [← monotoneHomeoIcc_apply hcont hstrict hinv]
        exact congrArg Subtype.val
          (h.apply_symm_apply ⟨Q.pts i.castSucc, Q.pts_ge_left i.castSucc,
            Q.pts_le_right i.castSucc⟩)
      have htag : ϖ (Q.tags i) = P.tags i :=
        (monotoneHomeoIcc_symm_apply hcont hstrict hinv ⟨Q.tags i, Q.tag_mem_Icc i⟩).symm
      rw [ht1, ht0, htag]
    rw [hsum_eq]; exact hP P hmeshP
  · intro hRS ε hε
    obtain ⟨δ₀, hδ₀, hQ⟩ := hRS ε hε
    obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuous_iff.mp huc_fwd δ₀ hδ₀
    refine ⟨δ, hδ, fun P hP ↦ ?_⟩
    let Q : TaggedPartition (η 0) (η 1) :=
      { n := P.n, pts := fun k ↦ η (P.pts k), tags := fun i ↦ η (P.tags i)
        left_eq := by rw [P.left_eq]
        right_eq := by rw [P.right_eq]
        pts_mono := fun a b hab ↦ hstrict.monotoneOn ⟨P.pts_ge_left a, P.pts_le_right a⟩
          ⟨P.pts_ge_left b, P.pts_le_right b⟩ (P.pts_mono hab)
        tag_ge := fun i ↦ hstrict.monotoneOn
          ⟨P.pts_ge_left i.castSucc, P.pts_le_right i.castSucc⟩ (P.tag_mem_Icc i) (P.tag_ge i)
        tag_le := fun i ↦ hstrict.monotoneOn (P.tag_mem_Icc i)
          ⟨P.pts_ge_left i.succ, P.pts_le_right i.succ⟩ (P.tag_le i) }
    have hmeshQ : partitionMesh Q < δ₀ := partitionMesh_lt_of_forall_lt Q hδ₀ fun i ↦ by
      have hdist_P : dist (⟨P.pts i.succ, P.pts_ge_left i.succ, P.pts_le_right i.succ⟩ :
          Icc (0 : ℝ) 1)
          ⟨P.pts i.castSucc, P.pts_ge_left i.castSucc, P.pts_le_right i.castSucc⟩ < δ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (P.subinterval_nonneg i)]
        exact (subinterval_le_partitionMesh P i).trans_lt hP
      have hdist_Q := hδ_unif hdist_P
      rw [Subtype.dist_eq, Real.dist_eq] at hdist_Q
      have hdiff : ((h ⟨P.pts i.succ, P.pts_ge_left i.succ, P.pts_le_right i.succ⟩ : ℝ) -
          (h ⟨P.pts i.castSucc, P.pts_ge_left i.castSucc, P.pts_le_right i.castSucc⟩ : ℝ)) =
          Q.pts i.succ - Q.pts i.castSucc := by
        rw [monotoneHomeoIcc_apply, monotoneHomeoIcc_apply]
      rwa [hdiff, abs_of_nonneg (Q.subinterval_nonneg i)] at hdist_Q
    have hsum_eq : riemannStieltjesSum P f η = riemannStieltjesSum Q (fun y ↦ f (ϖ y)) id := by
      simp only [riemannStieltjesSum_def, id_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hinv (P.tags i) (P.tag_mem_Icc i)]
    rw [hsum_eq]; exact hQ Q hmeshQ

/-- **Section 4.3 (`Eq. (4.4)` — MVT Derivative Equivalence)**:
When `η` has continuous derivative `η'` on `[0, 1]` and `f` is bounded on `[0, 1]`,
$(\mathrm{R\text{-}S})\int_0^1 f\,d\eta = val \iff
(\mathrm{R\text{-}S})\int_0^1 f\eta'\,dx = val$. -/
theorem section_4_3_mvt_deriv_iff {η η' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt η (η' x) x)
    (hcont : ContinuousOn η' (Icc (0 : ℝ) 1))
    {f : ℝ → ℝ} (hbdd : ∃ C : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ C) (val : ℝ) :
    HasRiemannStieltjesIntegral f η 0 1 val ↔
      HasRiemannStieltjesIntegral (fun x ↦ f x * η' x) id 0 1 val := by
  rcases hbdd with ⟨C0, hC0⟩
  let C : ℝ := max C0 1
  have hC : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ C := fun x hx ↦ (hC0 x hx).trans (le_max_left _ _)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have huc : UniformContinuousOn η' (Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont
  have hdiff_bound : ∀ ε' > 0, ∃ δ₁ > 0, ∀ P : TaggedPartition 0 1, partitionMesh P < δ₁ →
      |riemannStieltjesSum P f η - riemannStieltjesSum P (fun x ↦ f x * η' x) id| ≤ C * ε' := by
    intro ε' hε'
    obtain ⟨δ₁, hδ₁, huc_δ⟩ := Metric.uniformContinuousOn_iff.mp huc ε' hε'
    refine ⟨δ₁, hδ₁, fun P hmesh ↦ ?_⟩
    have hterm : ∀ i : Fin P.n, ∃ c : ℝ, c ∈ Icc (P.pts i.castSucc) (P.pts i.succ) ∧
        η (P.pts i.succ) - η (P.pts i.castSucc) = η' c * (P.pts i.succ - P.pts i.castSucc) := by
      intro i
      rcases eq_or_lt_of_le (P.pts_mono (show i.castSucc ≤ i.succ from Nat.le_succ i.1)) with
          heq | hlt
      · refine ⟨P.pts i.castSucc, ⟨le_rfl, heq.le⟩, ?_⟩
        rw [heq, sub_self, sub_self, mul_zero]
      · have hcont_η : ContinuousOn η (Icc (0 : ℝ) 1) :=
          fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
        have hcont_sub : ContinuousOn η (Icc (P.pts i.castSucc) (P.pts i.succ)) :=
          hcont_η.mono fun x hx ↦
            ⟨(P.pts_ge_left i.castSucc).trans hx.1, hx.2.trans (P.pts_le_right i.succ)⟩
        have hdiff_sub : ∀ x ∈ Ioo (P.pts i.castSucc) (P.pts i.succ),
            HasDerivAt η (η' x) x := fun x hx ↦
          hderiv x ⟨(P.pts_ge_left i.castSucc).trans hx.1.le,
            hx.2.le.trans (P.pts_le_right i.succ)⟩
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope η η' hlt hcont_sub hdiff_sub
        refine ⟨c, Ioo_subset_Icc_self hc, ?_⟩
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    choose c hc_mem hc_eq using hterm
    have hsum_diff :
        riemannStieltjesSum P f η - riemannStieltjesSum P (fun x ↦ f x * η' x) id =
          ∑ i : Fin P.n, f (P.tags i) * (η' (c i) - η' (P.tags i)) *
            (P.pts i.succ - P.pts i.castSucc) := by
      simp only [riemannStieltjesSum_def, id_eq, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hc_eq i]; ring
    rw [hsum_diff]
    calc
      |∑ i : Fin P.n, f (P.tags i) * (η' (c i) - η' (P.tags i)) *
          (P.pts i.succ - P.pts i.castSucc)|
          ≤ ∑ i : Fin P.n, |f (P.tags i) * (η' (c i) - η' (P.tags i)) *
              (P.pts i.succ - P.pts i.castSucc)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin P.n, C * ε' * (P.pts i.succ - P.pts i.castSucc) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hc_Icc : c i ∈ Icc (0 : ℝ) 1 :=
            ⟨(P.pts_ge_left i.castSucc).trans (hc_mem i).1,
              (hc_mem i).2.trans (P.pts_le_right i.succ)⟩
          have hdist_c : dist (c i) (P.tags i) < δ₁ := by
            rw [Real.dist_eq]
            have hle_len : |c i - P.tags i| ≤ P.pts i.succ - P.pts i.castSucc :=
              abs_le.mpr ⟨by linarith [(hc_mem i).1, P.tag_le i],
                by linarith [(hc_mem i).2, P.tag_ge i]⟩
            exact hle_len.trans_lt ((subinterval_le_partitionMesh P i).trans_lt hmesh)
          have hη'_dist : |η' (c i) - η' (P.tags i)| < ε' := by
            simpa [Real.dist_eq] using huc_δ (c i) hc_Icc (P.tags i) (P.tag_mem_Icc i) hdist_c
          rw [abs_mul, abs_mul, abs_of_nonneg (P.subinterval_nonneg i)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hC (P.tags i) (P.tag_mem_Icc i)) hη'_dist.le (abs_nonneg _) hC_pos.le)
            (P.subinterval_nonneg i)
      _ = C * ε' := by
          rw [← Finset.mul_sum, fin_sum_sub_succ _ P.pts, P.left_eq, P.right_eq, sub_zero, mul_one]
  constructor
  · intro hRS ε hε
    obtain ⟨δ₁, hδ₁, hbd⟩ := hdiff_bound (ε / (2 * C)) (by positivity)
    obtain ⟨δ₂, hδ₂, hP⟩ := hRS (ε / 2) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun P hmesh ↦ ?_⟩
    have hb := hbd P (hmesh.trans_le (min_le_left _ _))
    have hp := hP P (hmesh.trans_le (min_le_right _ _))
    rw [show C * (ε / (2 * C)) = ε / 2 by field_simp [hC_pos.ne']] at hb
    have htri := abs_add_le (riemannStieltjesSum P (fun x ↦ f x * η' x) id -
      riemannStieltjesSum P f η) (riemannStieltjesSum P f η - val)
    rw [sub_add_sub_cancel, abs_sub_comm (riemannStieltjesSum P (fun x ↦ f x * η' x) id)
      (riemannStieltjesSum P f η)] at htri
    linarith
  · intro hRS ε hε
    obtain ⟨δ₁, hδ₁, hbd⟩ := hdiff_bound (ε / (2 * C)) (by positivity)
    obtain ⟨δ₂, hδ₂, hP⟩ := hRS (ε / 2) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun P hmesh ↦ ?_⟩
    have hb := hbd P (hmesh.trans_le (min_le_left _ _))
    have hp := hP P (hmesh.trans_le (min_le_right _ _))
    rw [show C * (ε / (2 * C)) = ε / 2 by field_simp [hC_pos.ne']] at hb
    have htri := abs_add_le (riemannStieltjesSum P f η -
      riemannStieltjesSum P (fun x ↦ f x * η' x) id)
      (riemannStieltjesSum P (fun x ↦ f x * η' x) id - val)
    rw [sub_add_sub_cancel] at htri
    linarith

private theorem intervalIntegrable_and_eq_of_hasRiemannStieltjesIntegral_id
    {G : ℝ → ℝ} {a b val : ℝ} (hab : a < b)
    (hG : HasRiemannStieltjesIntegral G id a b val) :
    IntervalIntegrable G volume a b ∧ (∫ y in a..b, G y) = val := by
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  let G01 : ℝ → ℝ := fun t ↦ L * G (a + L * t)
  have hG01 : HasRiemannStieltjesIntegral G01 id 0 1 val := by
    intro ε hε
    obtain ⟨δ, hδ, hQ⟩ := hG ε hε
    refine ⟨δ / L, div_pos hδ hL, fun P hmesh ↦ ?_⟩
    let Q : TaggedPartition a b :=
      { n := P.n, pts := fun k ↦ a + L * P.pts k, tags := fun i ↦ a + L * P.tags i
        left_eq := by rw [P.left_eq, mul_zero, add_zero]
        right_eq := by rw [P.right_eq, mul_one]; ring
        pts_mono := fun j k hjk ↦
          add_le_add_right (mul_le_mul_of_nonneg_left (P.pts_mono hjk) hL.le) a
        tag_ge := fun i ↦
          add_le_add_right (mul_le_mul_of_nonneg_left (P.tag_ge i) hL.le) a
        tag_le := fun i ↦
          add_le_add_right (mul_le_mul_of_nonneg_left (P.tag_le i) hL.le) a }
    have hmeshQ : partitionMesh Q < δ := by
      have hQle : partitionMesh Q ≤ L * partitionMesh P :=
        partitionMesh_le_iff Q (mul_nonneg hL.le (partitionMesh_nonneg P)) fun i ↦ by
          rw [show Q.pts i.succ - Q.pts i.castSucc = L * (P.pts i.succ - P.pts i.castSucc) by
            dsimp [Q]; ring]
          exact mul_le_mul_of_nonneg_left (subinterval_le_partitionMesh P i) hL.le
      exact hQle.trans_lt ((lt_div_iff₀' hL).mp hmesh)
    have hsum : riemannStieltjesSum P G01 id = riemannStieltjesSum Q G id := by
      simp only [riemannStieltjesSum_def, id_eq, G01, Q]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]; exact hQ Q hmeshQ
  obtain ⟨hint01, heq01⟩ := intervalIntegrable_and_integral_eq_of_riemannIntegrableOn01 hG01
  have hcomp_int : IntervalIntegrable (fun t ↦ G (L * t + a)) volume 0 1 := by
    rw [show (fun t ↦ G (L * t + a)) = fun t ↦ L⁻¹ * G01 t by
      ext t; simp [G01, add_comm, hL.ne']]
    exact hint01.const_mul L⁻¹
  have hint_ab : IntervalIntegrable G volume a b := by
    have hmul : IntervalIntegrable (fun x ↦ G (x + a)) volume 0 L := by
      have hiff := IntervalIntegrable.comp_mul_left_iff (f := fun x ↦ G (x + a))
        (a := (0 : ℝ)) (b := L) hL.ne'
      simp only [zero_div, div_self hL.ne'] at hiff
      exact hiff.mp hcomp_int
    simpa [L] using (IntervalIntegrable.comp_add_right_iff (f := G)
      (a := (0 : ℝ)) (b := L) (c := a)).mp hmul
  have heq_ab : (∫ y in a..b, G y) = val := by
    have hch := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := (1 : ℝ)) G hL.ne' a
    have heq_sub : (∫ x in (0 : ℝ)..1, G (L * x + a)) = val / L := by
      rw [show (fun x ↦ G (L * x + a)) = fun x ↦ L⁻¹ * G01 x by
          ext x; simp [G01, add_comm, hL.ne'],
        intervalIntegral.integral_const_mul, heq01, inv_mul_eq_div]
    rw [heq_sub, mul_zero, zero_add, mul_one, show L + a = b by dsimp [L]; ring, smul_eq_mul] at hch
    have hmul : L * (val / L) = ∫ x in a..b, G x := by
      calc L * (val / L) = L * (L⁻¹ * ∫ x in a..b, G x) := by rw [hch]
        _ = (L * L⁻¹) * ∫ x in a..b, G x := by ring
        _ = ∫ x in a..b, G x := by rw [mul_inv_cancel₀ hL.ne', one_mul]
    rw [← hmul, mul_div_cancel₀ _ hL.ne']
  exact ⟨hint_ab, heq_ab⟩

/-- **Section 4.3 (`Substitution2`, Eq. (4.4)) — Full-Generality Riemann–Stieltjes Substitution**:
When `η` has continuous derivative `η' > 0` on `[0, 1]` with left inverse `ϖ` and `f` is bounded on
`[0, 1]`, $(\mathrm{R\text{-}S})\int_0^1 f\,d\eta = (\mathrm{R})\int_0^1 f\eta'\,dx =
(\mathrm{R})\int_{\eta(0)}^{\eta(1)} f\circ\varpi\,dy$, and whenever the Riemann–Stieltjes
integral equals `val`, both Lebesgue integrals equal `val`. -/
theorem section_4_3_substitution_riemannStieltjes {η η' ϖ : ℝ → ℝ}
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt η (η' x) x)
    (hcont : ContinuousOn η' (Icc (0 : ℝ) 1))
    (hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < η' x)
    (hinv : ∀ x ∈ Icc (0 : ℝ) 1, ϖ (η x) = x)
    {f : ℝ → ℝ} (hbdd : ∃ C : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ C) (val : ℝ) :
    (HasRiemannStieltjesIntegral f η 0 1 val ↔
        HasRiemannStieltjesIntegral (fun x ↦ f x * η' x) id 0 1 val) ∧
      (HasRiemannStieltjesIntegral f η 0 1 val ↔
        HasRiemannStieltjesIntegral (fun y ↦ f (ϖ y)) id (η 0) (η 1) val) ∧
      (HasRiemannStieltjesIntegral f η 0 1 val →
        (∫ x in (0 : ℝ)..1, f x * η' x) = val ∧
          (∫ y in η 0..η 1, f (ϖ y)) = val) := by
  have hcont_η : ContinuousOn η (Icc (0 : ℝ) 1) :=
    fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  have hstrict : StrictMonoOn η (Icc 0 1) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1) hcont_η
      (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ hpos x (interior_subset hx))
  have hη01 : η 0 < η 1 := hstrict ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  have h1 := section_4_3_mvt_deriv_iff hderiv hcont hbdd val
  have h2 := section_4_3_partition_transport hcont_η hstrict hinv f val
  refine ⟨h1, h2, fun hrs ↦ ?_⟩
  exact ⟨(intervalIntegrable_and_integral_eq_of_riemannIntegrableOn01 (h1.mp hrs)).2,
    (intervalIntegrable_and_eq_of_hasRiemannStieltjesIntegral_id hη01 (h2.mp hrs)).2⟩

/-- **Section 4.3 (`Substitution2`, Eq. (4.4)) — Continuous Specialization**:
For continuous `f` on `[0, 1]` and continuously differentiable `η` with `η' > 0`,
$\int_0^1 f(x)\,\eta'(x)\,dx = \int_{\eta(0)}^{\eta(1)} f(\varpi(y))\,dy$. -/
theorem section_4_3_substitution_deriv {η η' ϖ : ℝ → ℝ}
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt η (η' x) x)
    (hcont : ContinuousOn η' (Icc (0 : ℝ) 1))
    (hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < η' x)
    (hinv : ∀ x ∈ Icc (0 : ℝ) 1, ϖ (η x) = x)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    (∫ x in (0 : ℝ)..1, f x * η' x) = ∫ y in η 0..η 1, f (ϖ y) := by
  have hderiv' : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt η (η' x) x := by
    rw [uIcc_of_le (by norm_num)]; exact hderiv
  have hcont' : ContinuousOn η' (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le (by norm_num)]; exact hcont
  have hcont_η : ContinuousOn η (Icc (0 : ℝ) 1) :=
    fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  have hstrict : StrictMonoOn η (Icc 0 1) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1) hcont_η
      (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ hpos x (interior_subset hx))
  let homeo := monotoneHomeoIcc hcont_η hstrict hinv
  have himg : η '' uIcc (0 : ℝ) 1 = Icc (η 0) (η 1) := by
    rw [uIcc_of_le (by norm_num)]
    exact Subset.antisymm
      (fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨hstrict.monotoneOn ⟨le_rfl, by norm_num⟩ hx hx.1,
        hstrict.monotoneOn hx ⟨by norm_num, le_rfl⟩ hx.2⟩)
      (intermediate_value_Icc (by norm_num) hcont_η)
  have hcomp : ContinuousOn (fun y ↦ f (ϖ y)) (η '' uIcc (0 : ℝ) 1) := by
    rw [himg]
    exact hf.comp (continuousOn_iff_continuous_domRestrict.mpr
      (continuous_subtype_val.comp homeo.symm.continuous)) fun y hy ↦ (homeo.symm ⟨y, hy⟩).2
  have hsub := example_4_2_deriv_substitution hderiv' hcont' hcomp
  rw [← hsub]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le (by norm_num)] at hx
  rw [hinv x hx]

end SubstitutionRules

section LebesgueAndRiemannSpecialCase

/-- **Section 4.4 (`app:Lint and Rint`)**: When `η = id` on `[0, 1]`, `categoricalIntegralValue`
equals $\int_0^1 F(x)\,dx$. -/
theorem section_4_4_lebesgue_identity
    (f : Lp ℝ 1 (unitLebesgueSubdivision.cubeMeasure 1)) (F : ℝ → ℝ)
    (hF : ∀ᵐ y : unitLebesgueSubdivision.Cube 1 ∂(unitLebesgueSubdivision.cubeMeasure 1),
      f y = F (y 0 : ℝ)) :
    categoricalIntegralValue unitLebesgueSubdivision (AlgHom.id ℝ ℝ) 1 f =
      ∫ x in (0 : ℝ)..1, F x :=
  categoricalIntegralValue_lebesgue_eq_intervalIntegral
    (AlgHom.id ℝ ℝ) (by norm_num) (by norm_num) f F hF

/-- **Section 4.4 (`\widehat{T}|_{R([0, 1])}`)**: Restriction of the canonical integral to
`riemannSubmodule` equals $\int_0^1 F(x)\,dx$. -/
theorem riemannSubmodule_integral
    (f : riemannSubmodule) (F : ℝ → ℝ)
    (hF : ∀ᵐ y : unitLebesgueSubdivision.Cube 1 ∂(unitLebesgueSubdivision.cubeMeasure 1),
      (f : Lp ℝ 1 (unitLebesgueSubdivision.cubeMeasure 1)) y = F (y 0 : ℝ)) :
    categoricalIntegralValue unitLebesgueSubdivision (AlgHom.id ℝ ℝ) 1 (f : Lp ℝ 1 _) =
      ∫ x in (0 : ℝ)..1, F x :=
  section_4_4_lebesgue_identity (f : Lp ℝ 1 _) F hF

/-- **Section 4.4 (`app:Lint and Rint`, lines 1444–1446) — Coincidence on `R([0, 1])`**:
For $\eta = \mathrm{id}$ and $f \in R([0, 1])$ represented by `F` with Riemann integral `val`,
`categoricalIntegralValue` (`Eq. (4.3)`), `riemannRestrictedIntegralHom`, and $\int_0^1 F(x)\,dx$
(`Eq. (4.4)`) all equal `val`. -/
theorem section_4_4_riemann_coincidence
    (f : riemannSubmodule) {F : ℝ → ℝ} {val : ℝ}
    (hF : HasRiemannStieltjesIntegral F id 0 1 val)
    (hae : ∀ᵐ y : unitLebesgueSubdivision.Cube 1 ∂(unitLebesgueSubdivision.cubeMeasure 1),
      (f : Lp ℝ 1 (unitLebesgueSubdivision.cubeMeasure 1)) y = F (y 0 : ℝ)) :
    categoricalIntegralValue unitLebesgueSubdivision (AlgHom.id ℝ ℝ) 1 (f : Lp ℝ 1 _) = val ∧
      AugmentedModule.toUnderlying (τ := AlgHom.id ℝ ℝ) (M := ℝ)
        ((riemannRestrictedIntegralHom (AlgHom.id ℝ ℝ)).toContinuousLinearMap
          (AugmentedModule.ofUnderlying (τ := AlgHom.id ℝ ℝ) f)) = val ∧
      (∫ x in (0 : ℝ)..1, F x) = val := by
  have hint : (∫ x in (0 : ℝ)..1, F x) = val :=
    (intervalIntegrable_and_integral_eq_of_riemannIntegrableOn01 hF).2
  refine ⟨(section_4_4_lebesgue_identity (f : Lp ℝ 1 _) F hae).trans hint,
    riemannRestrictedIntegralHom_eq_riemannIntegral (AlgHom.id ℝ ℝ) f hF hae, hint⟩

end LebesgueAndRiemannSpecialCase

end Papers.arxiv_2406_00161
