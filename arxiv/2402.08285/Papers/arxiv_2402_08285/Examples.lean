module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Nagy, Petra Laketa, "Theoretical
   properties of angular halfspace depth", arXiv:2402.08285v1, https://arxiv.org/abs/2402.08285v1,
   DOI: https://doi.org/10.3150/24-bej1756. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08285.Gnomonic
public import Papers.arxiv_2402_08285.Desiderata

/-!
# Concrete Examples and Non-Rigidity Realization

Formalization of Section 3 Example 1 and Appendix A.5 from Stanislav Nagy and Petra Laketa,
*Theoretical properties of angular
halfspace depth* (`arXiv:2402.08285v1`). For dimensional scope counterexamples (`(D₆)` at
`α ≤ min ahD` and `(D₇)` in `d = 1, 2`), see `Papers/arxiv_2402_08285/DimensionalScope.lean`.

## Main declarations

* **Example 1**: `flagExampleAtom`, `flagExampleMeasure`,
  `angularHalfspaceDepth_flagExampleMeasure_atom`, `angularHalfspaceMedian_flagExampleMeasure`,
  `not_forall_mem_closedHemisphere_angularHalfspaceDepth_flagExampleMeasure_eq_zero`,
  `exists_flagHalfspace_flagExampleMeasure_zero`.
* **Appendix A.5**: `fiveAtomMeasure`, `fiveAtomArc`,
  `angularHalfspaceRegion_fiveAtomMeasure_two_fifths`, `not_isSphericalCap_fiveAtomArc`,
  `angularHalfspaceDepth_satisfiesStrongNonRigidity_euclideanFinThree`,
  `angularHalfspaceDepth_satisfiesNonRigidity_euclideanFinThree`,
  `not_angularHalfspaceRegion_subset_iInter_closedHemisphere_fiveAtomMeasure`.

## Source correspondence

* `arxiv.tex`: Section 3 Example 1 (`\label{example: flag}`,
  lines 394–396, 437), Theorem 5, and Appendix A.5
  (`\label{app: example}`, lines 693–720).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2402_08285

private lemma sphere_coe_ne_zero {E : Type*} [NormedAddCommGroup E] (x : Metric.sphere (0 : E) 1) :
    (x : E) ≠ 0 := fun h ↦ by
  have hn := norm_eq_of_mem_sphere x; rw [h, norm_zero] at hn; norm_num at hn
private lemma sphere_inner_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : Metric.sphere (0 : E) 1) : -1 ≤ ⟪(x : E), (y : E)⟫ ∧ ⟪(x : E), (y : E)⟫ ≤ 1 := by
  have h := abs_real_inner_le_norm (x : E) (y : E)
  rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one] at h; exact abs_le.1 h
private lemma sphere_eq_neg_of_inner_eq_neg_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : Metric.sphere (0 : E) 1} (h : ⟪(x : E), (y : E)⟫ = -1) :
    x = -y := Subtype.ext <| by
  rw [coe_neg_sphere]; exact (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (norm_eq_of_mem_sphere x)
    (by rw [norm_neg, norm_eq_of_mem_sphere y])).1 (by rw [inner_neg_right, h]; norm_num)
private lemma mem_closedHemisphere_unitNormalize {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : E} (hv : v ≠ 0) {y : Metric.sphere (0 : E) 1} :
    y ∈ Metric.closedHemisphere (unitNormalize v hv : E) ↔ 0 ≤ ⟪(y : E), v⟫ := by
  rw [Metric.mem_closedHemisphere, coe_unitNormalize, real_inner_smul_right,
    mul_nonneg_iff_of_pos_left (inv_pos.2 (norm_pos_iff.2 hv))]
private lemma notMem_closedHemisphere_unitNormalize {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : E} (hv : v ≠ 0) {y : Metric.sphere (0 : E) 1}
    (hlt : ⟪(y : E), v⟫ < 0) : y ∉ Metric.closedHemisphere (unitNormalize v hv : E) := by
  rw [mem_closedHemisphere_unitNormalize hv, not_le]; exact hlt
private lemma uniformSphereMeasure_open_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : Set (Metric.sphere (0 : E) 1)} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < (TauCeti.Probability.uniformSphereMeasure E).real U := by
  obtain ⟨w, hw⟩ := hne
  have hpos : 0 < TauCeti.Probability.uniformSphereMeasure E U := (Measure.mem_support_iff_forall
    w).1 (by rw [TauCeti.Probability.support_uniformSphereMeasure]; exact Set.mem_univ w) U
      (hU.mem_nhds hw)
  rw [measureReal_def, ENNReal.toReal_pos_iff]; exact ⟨hpos, (measure_ne_top _ _).lt_top⟩

/-! ### 1. Example 1: Flag-Halfspace Minimum Set -/

section FlagExample
/-- The first canonical unit vector `z = e_1` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`,
serving as the equatorial atom in Example 1. -/
noncomputable def flagExampleAtom (d : ℕ) [NeZero d] :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1, by simp⟩
/-- Ambient coercion of `flagExampleAtom d`. -/
theorem coe_flagExampleAtom (d : ℕ) [NeZero d] :
    (flagExampleAtom d : EuclideanSpace ℝ (Fin d)) = EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1 :=
  (rfl)
/-- For `2 ≤ d`, `flagExampleAtom d` lies on the equator `sphereZero d`. -/
theorem flagExampleAtom_mem_sphereZero (d : ℕ) [NeZero d] [Fact (2 ≤ d)] :
    flagExampleAtom d ∈ sphereZero d := by
  have hd : 2 ≤ d := Fact.out
  rw [mem_sphereZero, coe_flagExampleAtom, EuclideanSpace.inner_single_left, map_one, one_mul]
  have hne : (⟨0, NeZero.pos d⟩ : Fin d) ≠ ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  rw [coe_eLast, PiLp.single_apply, ite_eq_right_iff]; exact fun h ↦ absurd h hne
private lemma uniformSphereMeasure_spherePlus_eq_half (d : ℕ) [NeZero d] :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) (spherePlus d) = 2⁻¹ := by
  let E := EuclideanSpace ℝ (Fin d); let μ₀ := TauCeti.Probability.uniformSphereMeasure E
  let f : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    Subtype.map (LinearIsometryEquiv.neg ℝ) fun x hx ↦ by simpa using hx
  have hf_meas : Measurable f := ((LinearIsometryEquiv.neg ℝ).continuous.subtype_map _).measurable
  have hminus_eq : μ₀ (sphereMinus d) = μ₀ (spherePlus d) := by
    have hmap : μ₀.map f = μ₀ := (LinearIsometryEquiv.neg ℝ).map_uniformSphereMeasure
    conv_lhs => rw [← hmap]
    rw [Measure.map_apply hf_meas (measurableSet_sphereMinus d)]
    congr 1; ext x; exact neg_mem_sphereMinus_iff
  have hzero_eq : μ₀ (sphereZero d) = 0 := by
    rw [sphereZero_def]; exact ProbabilityTheory.isSmoothSphereMeasure_uniformSphereMeasure _
  have huniv : μ₀ (spherePlus d) + μ₀ (sphereMinus d) + μ₀ (sphereZero d) = 1 := by
    have h1 := measure_union (disjoint_spherePlus_sphereMinus d) (measurableSet_sphereMinus d)
      (μ := μ₀)
    have h2 := measure_union
      (Disjoint.union_left (disjoint_spherePlus_sphereZero d) (disjoint_sphereMinus_sphereZero d))
      (measurableSet_sphereZero d) (μ := μ₀)
    rw [spherePlus_union_sphereMinus_union_sphereZero, measure_univ, h1] at h2; exact h2.symm
  rw [hminus_eq, hzero_eq, add_zero, ← two_mul] at huniv
  have hmul := congrArg ((2⁻¹ : ℝ≥0∞) * ·) huniv
  rwa [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul, mul_one] at hmul
/-- Equal-weight (`2⁻¹`) mixture of the uniform distribution on `spherePlus d` and the Dirac atom
at `flagExampleAtom d`. -/
noncomputable def flagExampleMeasure (d : ℕ) [NeZero d] :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  let μ₀ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  (2⁻¹ : ℝ≥0∞) • ((2 : ℝ≥0∞) • μ₀.restrict (spherePlus d) + Measure.dirac (flagExampleAtom d))
theorem flagExampleMeasure_def (d : ℕ) [NeZero d] :
    flagExampleMeasure d = (2⁻¹ : ℝ≥0∞) • ((2 : ℝ≥0∞) •
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).restrict
        (spherePlus d) + Measure.dirac (flagExampleAtom d)) := (rfl)
/-- `flagExampleMeasure d` is a probability measure. -/
scoped instance isProbabilityMeasure_flagExampleMeasure (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (flagExampleMeasure d) := ⟨by
  rw [flagExampleMeasure_def, smul_apply, add_apply, smul_apply,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    uniformSphereMeasure_spherePlus_eq_half d, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_add_one_eq_two,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
private lemma flagExampleMeasure_real_apply {d : ℕ} [NeZero d]
    {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hA : MeasurableSet A) :
    (flagExampleMeasure d).real A =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
        (A ∩ spherePlus d) + A.indicator (fun _ ↦ (1 / 2 : ℝ)) (flagExampleAtom d) := by
  rw [measureReal_def, flagExampleMeasure_def, smul_apply, add_apply, smul_apply,
    Measure.restrict_apply hA, Measure.dirac_apply' _ hA, smul_eq_mul, smul_eq_mul, mul_add,
    ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  by_cases hz : flagExampleAtom d ∈ A
  · rw [Set.indicator_of_mem hz, Pi.one_apply, mul_one,
      ENNReal.toReal_add (measure_ne_top _ _) (by simp), Set.indicator_of_mem hz, measureReal_def,
      ENNReal.toReal_inv]; norm_num
  · rw [Set.indicator_of_notMem hz, mul_zero, add_zero, Set.indicator_of_notMem hz, add_zero,
      measureReal_def]
private lemma flagExampleMeasure_real_apply_of_mem {d : ℕ} [NeZero d]
    {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hA : MeasurableSet A)
    (hz : flagExampleAtom d ∈ A) : (flagExampleMeasure d).real A =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
        (A ∩ spherePlus d) + 1 / 2 := by
  rw [flagExampleMeasure_real_apply hA, Set.indicator_of_mem hz]
private lemma flagExampleMeasure_real_apply_of_notMem {d : ℕ} [NeZero d]
    {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hA : MeasurableSet A)
    (hz : flagExampleAtom d ∉ A) : (flagExampleMeasure d).real A =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
        (A ∩ spherePlus d) := by
  rw [flagExampleMeasure_real_apply hA, Set.indicator_of_notMem hz, add_zero]
/-- The equatorial atom `flagExampleAtom d` has angular halfspace depth `1 / 2`. -/
theorem angularHalfspaceDepth_flagExampleMeasure_atom (d : ℕ) [NeZero d] [Fact (2 ≤ d)] :
    ProbabilityTheory.angularHalfspaceDepth (flagExampleMeasure d) (flagExampleAtom d) = 1 / 2 := by
  let E := EuclideanSpace ℝ (Fin d); let z := flagExampleAtom d; refine le_antisymm ?_ ?_
  · have hz_hem : z ∈ Metric.closedHemisphere ((-eLast d : Metric.sphere (0 : E) 1) : E) := by
      rw [Metric.mem_closedHemisphere, coe_neg_sphere, inner_neg_right,
        mem_sphereZero.1 (flagExampleAtom_mem_sphereZero d), neg_zero]
    have hle := ProbabilityTheory.angularHalfspaceDepth_le_measureReal_closedHemisphere
      (flagExampleMeasure d) hz_hem
    rw [flagExampleMeasure_real_apply_of_mem (Metric.isClosed_closedHemisphere _).measurableSet
      hz_hem] at hle
    have hinter : Metric.closedHemisphere ((-eLast d : Metric.sphere (0 : E) 1) : E) ∩
        spherePlus d = ∅ := by
      ext y; simp only [Set.mem_inter_iff, Metric.mem_closedHemisphere, coe_neg_sphere,
        inner_neg_right, mem_spherePlus, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; linarith
    rwa [hinter, measureReal_empty, zero_add] at hle
  · rw [ProbabilityTheory.le_angularHalfspaceDepth_iff]; intro u hu
    rw [flagExampleMeasure_real_apply_of_mem (Metric.isClosed_closedHemisphere _).measurableSet hu]
    linarith [measureReal_nonneg (μ := TauCeti.Probability.uniformSphereMeasure E)
      (s := Metric.closedHemisphere (u : E) ∩ spherePlus d)]
private lemma exists_closedHemisphere_atom_notMem_and_measureReal_lt (d : ℕ) [NeZero d]
    [Fact (2 ≤ d)] {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hx : x ∈ (sphereMinus d ∪ sphereZero d) \ {flagExampleAtom d}) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      x ∈ Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin d)) ∧
      (flagExampleMeasure d).real
        (Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin d))) < ε := by
  classical
  let E := EuclideanSpace ℝ (Fin d); let μ₀ := TauCeti.Probability.uniformSphereMeasure E
  let z := flagExampleAtom d
  let S : ℕ → Set (Metric.sphere (0 : E) 1) := fun n ↦
    {y | 0 < ⟪(y : E), (eLast d : E)⟫} ∩ {y | ⟪(y : E), (eLast d : E)⟫ ≤ 1 / ((n : ℝ) + 1)}
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦
    (isOpen_lt continuous_const (continuous_subtype_val.inner
      continuous_const)).measurableSet.inter (isClosed_le (continuous_subtype_val.inner
      continuous_const) continuous_const).measurableSet
  have hS_inter : (⋂ n : ℕ, S n) = ∅ := Set.eq_empty_iff_forall_notMem.2 fun y hy ↦ by
    have hy0 : 0 < ⟪(y : E), (eLast d : E)⟫ := (Set.mem_iInter.1 hy 0).1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hy0
    have hyn : ⟪(y : E), (eLast d : E)⟫ ≤ 1 / ((n : ℝ) + 1) := (Set.mem_iInter.1 hy n).2
    rw [one_div] at hyn; linarith [show ((n : ℝ) + 1)⁻¹ < ⟪(y : E), (eLast d : E)⟫ by
      simpa [one_div] using hn]
  have htend : Tendsto (fun n ↦ μ₀.real (S n)) atTop (𝓝 0) := by
    rw [← show μ₀.real (⋂ n : ℕ, S n) = 0 by rw [hS_inter, measureReal_empty]]
    exact (ENNReal.tendsto_toReal (measure_ne_top μ₀ _)).comp
      (MeasureTheory.tendsto_measure_iInter_atTop (fun n ↦ (hS_meas n).nullMeasurableSet)
        (fun m n hmn y hy ↦ ⟨hy.1, le_trans hy.2
          (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1) (by gcongr))⟩)
        ⟨0, measure_ne_top μ₀ _⟩)
  obtain ⟨N, hN⟩ := (htend.eventually (Iio_mem_nhds hε)).exists
  have hxz_eq : ⟪(z : E), (eLast d : E)⟫ = 0 := mem_sphereZero.1 (flagExampleAtom_mem_sphereZero d)
  have hfinish : ∀ (v : E) (δ : ℝ), 0 < δ → ⟪(z : E), v⟫ = -δ →
      (∀ hv : v ≠ 0, x ∈ Metric.closedHemisphere (unitNormalize v hv : E) ∧
        Metric.closedHemisphere (unitNormalize v hv : E) ∩ spherePlus d ⊆ S N) →
      ∃ u : Metric.sphere (0 : E) 1, x ∈ Metric.closedHemisphere (u : E) ∧
        (flagExampleMeasure d).real (Metric.closedHemisphere (u : E)) < ε := by
    intro v δ hδ hv_z hprop
    have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, inner_zero_right] at hv_z; linarith
    refine ⟨unitNormalize v hv_ne, (hprop hv_ne).1, ?_⟩
    rw [flagExampleMeasure_real_apply_of_notMem (Metric.isClosed_closedHemisphere _).measurableSet
      (notMem_closedHemisphere_unitNormalize hv_ne (by rw [hv_z]; linarith))]
    exact lt_of_le_of_lt (measureReal_mono (hprop hv_ne).2) hN
  by_cases hxm : x ∈ sphereMinus d ∨ x = -z
  · set b := if h : x ∈ sphereMinus d then
      (-⟪(x : E), (eLast d : E)⟫) / (|⟪(x : E), (z : E)⟫| + 1) else 1
    have hb_pos : 0 < b := by
      dsimp only [b]; split_ifs with h
      · exact div_pos (neg_pos.2 (mem_sphereMinus.1 h)) (by positivity)
      · exact zero_lt_one
    set δ := min (1 / ((N : ℝ) + 1)) b; have hδ_pos : 0 < δ := lt_min (by positivity) hb_pos
    let v : E := -(eLast d : E) - δ • (z : E)
    refine hfinish v δ hδ_pos (by
        simp [v, inner_sub_right, real_inner_smul_right, hxz_eq, norm_eq_of_mem_sphere z])
      fun hv_ne ↦ ⟨?_, ?_⟩
    · rw [mem_closedHemisphere_unitNormalize hv_ne]; rcases hxm with hx_minus | rfl
      · have hδ_le : δ ≤ (-⟪(x : E), (eLast d : E)⟫) / (|⟪(x : E), (z : E)⟫| + 1) :=
          (min_le_right _ _).trans_eq (dite_eq_left_iff.mpr fun h ↦ absurd hx_minus h)
        rw [le_div_iff₀ (by positivity)] at hδ_le
        simp only [v, inner_sub_right, inner_neg_right, real_inner_smul_right]
        nlinarith [le_abs_self ⟪(x : E), (z : E)⟫, hδ_pos.le]
      · rw [coe_neg_sphere, inner_neg_left]
        simp [v, inner_sub_right, real_inner_smul_right, hxz_eq, norm_eq_of_mem_sphere z, hδ_pos.le]
    · intro y ⟨hyu, hyp⟩; refine ⟨mem_spherePlus.1 hyp, ?_⟩
      change ⟪(y : E), (eLast d : E)⟫ ≤ 1 / ((N : ℝ) + 1)
      rw [mem_closedHemisphere_unitNormalize hv_ne] at hyu
      simp only [v, inner_sub_right, inner_neg_right, real_inner_smul_right] at hyu
      nlinarith [(sphere_inner_bounds y z).1, min_le_left (1 / ((N : ℝ) + 1)) b, hδ_pos.le]
  · push Not at hxm; have hx_zero : x ∈ sphereZero d := Or.resolve_left hx.1 hxm.1
    have hxz_lt_one : ⟪(x : E), (z : E)⟫ < 1 :=
      lt_of_le_of_ne (sphere_inner_bounds x z).2 fun heq ↦ hx.2 (Subtype.ext
        ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (norm_eq_of_mem_sphere x)
          (norm_eq_of_mem_sphere z)).1 heq))
    have hxz_gt_neg_one : -1 < ⟪(x : E), (z : E)⟫ :=
      lt_of_le_of_ne (sphere_inner_bounds x z).1 fun heq ↦
        hxm.2 (sphere_eq_neg_of_inner_eq_neg_one heq.symm)
    have hden_pos : 0 < 1 - ⟪(x : E), (z : E)⟫ ^ 2 := by nlinarith
    let w : E := (2 / (1 - ⟪(x : E), (z : E)⟫ ^ 2)) • ((x : E) - ⟪(x : E), (z : E)⟫ • (z : E))
    have hw_z : ⟪(z : E), w⟫ = 0 := by
      simp [w, real_inner_smul_right, inner_sub_right, norm_eq_of_mem_sphere z,
        real_inner_comm (z : E) (x : E)]
    have hw_x : ⟪(x : E), w⟫ = 2 := by
      simp only [w, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere x]; field_simp
    set δ := 1 / (((N : ℝ) + 1) * (‖w‖ + 1)); have hδ_pos : 0 < δ := by positivity
    let v : E := -(eLast d : E) - δ • (z : E) + δ • w
    refine hfinish v δ hδ_pos (by simp [v, inner_add_right, inner_sub_right, real_inner_smul_right,
        hxz_eq, hw_z, norm_eq_of_mem_sphere z]) fun hv_ne ↦ ⟨?_, ?_⟩
    · rw [mem_closedHemisphere_unitNormalize hv_ne]
      simp only [v, inner_add_right, inner_sub_right, inner_neg_right, real_inner_smul_right,
        mem_sphereZero.1 hx_zero, hw_x]; nlinarith
    · intro y ⟨hyu, hyp⟩; refine ⟨mem_spherePlus.1 hyp, ?_⟩
      change ⟪(y : E), (eLast d : E)⟫ ≤ 1 / ((N : ℝ) + 1)
      rw [mem_closedHemisphere_unitNormalize hv_ne] at hyu
      simp only [v, inner_add_right, inner_sub_right, inner_neg_right,
        real_inner_smul_right] at hyu
      have hcs_w : ⟪(y : E), w⟫ ≤ ‖w‖ := by
        have h := abs_real_inner_le_norm (y : E) w
        rw [norm_eq_of_mem_sphere y, one_mul] at h; exact (abs_le.1 h).2
      have hδ_mul : δ * (‖w‖ + 1) = 1 / ((N : ℝ) + 1) := by dsimp only [δ]; field_simp
      nlinarith [(sphere_inner_bounds y z).1]
/-- Every point in `(sphereMinus d ∪ sphereZero d) \ {flagExampleAtom d}` has zero depth. -/
theorem angularHalfspaceDepth_flagExampleMeasure_eq_zero (d : ℕ) [NeZero d] [Fact (2 ≤ d)]
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hx : x ∈ (sphereMinus d ∪ sphereZero d) \ {flagExampleAtom d}) :
    ProbabilityTheory.angularHalfspaceDepth (flagExampleMeasure d) x = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (ProbabilityTheory.angularHalfspaceDepth_nonneg _ _)
  obtain ⟨u, hxu, hlt⟩ := exists_closedHemisphere_atom_notMem_and_measureReal_lt d hx hε
  linarith [ProbabilityTheory.angularHalfspaceDepth_le_measureReal_closedHemisphere
    (flagExampleMeasure d) hxu]
private lemma openHemisphere_inter_spherePlus_nonempty_of_ne_neg_eLast {d : ℕ} [NeZero d]
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hu : u ≠ -eLast d) :
    (Metric.openHemisphere (u : EuclideanSpace ℝ (Fin d)) ∩ spherePlus d).Nonempty := by
  let E := EuclideanSpace ℝ (Fin d)
  have hsum_ne : (u : E) + (eLast d : E) ≠ 0 := fun h0 ↦ hu (Subtype.ext (by
    rw [coe_neg_sphere]; exact eq_neg_of_add_eq_zero_left h0))
  have hsn : 0 < ‖(u : E) + (eLast d : E)‖ := norm_pos_iff.2 hsum_ne
  have hgt : -1 < ⟪(u : E), (eLast d : E)⟫ := lt_of_le_of_ne (sphere_inner_bounds u (eLast d)).1
    fun heq ↦ hu (sphere_eq_neg_of_inner_eq_neg_one heq.symm)
  refine ⟨unitNormalize ((u : E) + (eLast d : E)) hsum_ne, ?_, ?_⟩
  · rw [Metric.mem_openHemisphere, coe_unitNormalize, real_inner_smul_left, inner_add_left,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, real_inner_comm (u : E) (eLast d : E)]
    exact mul_pos (inv_pos.2 hsn) (by linarith)
  · rw [mem_spherePlus, coe_unitNormalize, real_inner_smul_left, inner_add_left,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (eLast d)]
    exact mul_pos (inv_pos.2 hsn) (by linarith)
private lemma lowerSemicontinuous_uniformSphereMeasure_openHemisphere_inter_spherePlus
    (d : ℕ) [NeZero d] :
    LowerSemicontinuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
        (Metric.openHemisphere (u : EuclideanSpace ℝ (Fin d)) ∩ spherePlus d)) := by
  let E := EuclideanSpace ℝ (Fin d); let μ₀ := TauCeti.Probability.uniformSphereMeasure E
  intro u₀ a ha
  let C : ℕ → Set (Metric.sphere (0 : E) 1) :=
    fun n ↦ {y | 1 / ((n : ℝ) + 1) ≤ ⟪(y : E), (u₀ : E)⟫} ∩ spherePlus d
  have hC_mono : Monotone C := fun m n hmn y ⟨hy1, hy2⟩ ↦
    ⟨le_trans (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1) (by gcongr)) hy1,
      hy2⟩
  have hC_union : (⋃ n : ℕ, C n) = Metric.openHemisphere (u₀ : E) ∩ spherePlus d := by
    ext y; refine ⟨fun hy ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · obtain ⟨n, h1, h2⟩ := Set.mem_iUnion.1 hy
      exact ⟨Metric.mem_openHemisphere.2 (lt_of_lt_of_le (by positivity) h1), h2⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (Metric.mem_openHemisphere.1 h1)
      exact Set.mem_iUnion.2 ⟨n, by simpa [one_div] using hn.le, h2⟩
  have htend : Tendsto (fun n ↦ μ₀.real (C n)) atTop
      (𝓝 (μ₀.real (Metric.openHemisphere (u₀ : E) ∩ spherePlus d))) := by
    rw [← hC_union]; exact (ENNReal.tendsto_toReal (measure_ne_top μ₀ _)).comp
      (MeasureTheory.tendsto_measure_iUnion_atTop hC_mono)
  obtain ⟨N, hN⟩ := (htend.eventually (Ioi_mem_nhds ha)).exists
  have hpos : (0 : ℝ) < 1 / (2 * ((N : ℝ) + 1)) := by positivity
  filter_upwards [Metric.ball_mem_nhds u₀ hpos] with u hu
  refine lt_of_lt_of_le hN (measureReal_mono fun y ⟨hy1, hy2⟩ ↦ ⟨Metric.mem_openHemisphere.2 ?_,
    hy2⟩)
  have hy1' : 1 / ((N : ℝ) + 1) ≤ ⟪(y : E), (u₀ : E)⟫ := hy1
  have hdist : ‖(u : E) - (u₀ : E)‖ < 1 / (2 * ((N : ℝ) + 1)) := by
    simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using hu
  have hcs := (abs_le.1 (by
    simpa [norm_eq_of_mem_sphere y] using abs_real_inner_le_norm (y : E) ((u : E) - (u₀ : E)))).1
  have hsub_in : ⟪(y : E), (u : E)⟫ = ⟪(y : E), (u₀ : E)⟫ + ⟪(y : E), (u : E) - (u₀ : E)⟫ := by
    rw [inner_sub_right]; ring
  have hhalf : 2 * (1 / (2 * ((N : ℝ) + 1))) = 1 / ((N : ℝ) + 1) := by field_simp
  linarith
/-- Every point in the open northern hemisphere `spherePlus d` has depth strictly between `0` and
`1 / 2`. -/
theorem angularHalfspaceDepth_flagExampleMeasure_pos_and_lt_half_of_mem_spherePlus
    (d : ℕ) [NeZero d] [Fact (2 ≤ d)]
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hx : x ∈ spherePlus d) :
    0 < ProbabilityTheory.angularHalfspaceDepth (flagExampleMeasure d) x ∧
      ProbabilityTheory.angularHalfspaceDepth (flagExampleMeasure d) x < 1 / 2 := by
  let E := EuclideanSpace ℝ (Fin d); let μ₀ := TauCeti.Probability.uniformSphereMeasure E
  let z := flagExampleAtom d; refine ⟨?_, ?_⟩
  · let K : Set (Metric.sphere (0 : E) 1) := {u | x ∈ Metric.closedHemisphere (u : E)}
    have hK_ne : K.Nonempty := ⟨eLast d, Metric.mem_closedHemisphere.2 (mem_spherePlus.1 hx).le⟩
    have hK_closed : IsClosed K := by
      rw [show K = {u : Metric.sphere (0 : E) 1 | 0 ≤ ⟪(x : E), (u : E)⟫} by
        ext u; exact Metric.mem_closedHemisphere]
      exact isClosed_le continuous_const (continuous_const.inner continuous_subtype_val)
    let f : Metric.sphere (0 : E) 1 → ℝ :=
      fun u ↦ μ₀.real (Metric.openHemisphere (u : E) ∩ spherePlus d)
    obtain ⟨u_min, hu_min_mem, hu_min⟩ := LowerSemicontinuousOn.exists_isMinOn hK_ne
      hK_closed.isCompact ((lowerSemicontinuous_uniformSphereMeasure_openHemisphere_inter_spherePlus
        d).lowerSemicontinuousOn K)
    have hu_ne : u_min ≠ -eLast d := fun heq ↦ by
      have h1 : x ∈ Metric.closedHemisphere ((-eLast d : Metric.sphere (0 : E) 1) : E) :=
        heq ▸ hu_min_mem
      rw [Metric.mem_closedHemisphere, coe_neg_sphere, inner_neg_right] at h1
      linarith [mem_spherePlus.1 hx]
    have hf_pos : 0 < f u_min := uniformSphereMeasure_open_pos
      ((Metric.isOpen_openHemisphere _).inter (isOpen_spherePlus d))
      (openHemisphere_inter_spherePlus_nonempty_of_ne_neg_eLast hu_ne)
    refine lt_of_lt_of_le hf_pos ?_; rw [ProbabilityTheory.le_angularHalfspaceDepth_iff]
    intro u hu; have hle1 : f u_min ≤ f u := isMinOn_iff.1 hu_min u hu
    have hle2 : f u ≤ μ₀.real (Metric.closedHemisphere (u : E) ∩ spherePlus d) :=
      measureReal_mono (Set.inter_subset_inter_left _ fun _ hy ↦
        Metric.mem_closedHemisphere.2 (Metric.mem_openHemisphere.1 hy).le)
    by_cases hzu : z ∈ Metric.closedHemisphere (u : E)
    · rw [flagExampleMeasure_real_apply_of_mem
        (Metric.isClosed_closedHemisphere _).measurableSet hzu]; linarith
    · rw [flagExampleMeasure_real_apply_of_notMem
        (Metric.isClosed_closedHemisphere _).measurableSet hzu]; linarith
  · have hc : 0 < ⟪(x : E), (eLast d : E)⟫ := mem_spherePlus.1 hx
    have hze : ⟪(z : E), (eLast d : E)⟫ = 0 := mem_sphereZero.1 (flagExampleAtom_mem_sphereZero d)
    let v : E := (eLast d : E) - (⟪(x : E), (eLast d : E)⟫ / 2) • (z : E)
    have hv_eLast : ⟪v, (eLast d : E)⟫ = 1 := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere (eLast d), hze, mul_zero, sub_zero, one_pow]
    have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, inner_zero_left] at hv_eLast; norm_num at hv_eLast
    let u := unitNormalize v hv_ne
    have hv_z : ⟪(z : E), v⟫ = -(⟪(x : E), (eLast d : E)⟫ / 2) := by
      rw [inner_sub_right, real_inner_smul_right, hze, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere z, one_pow, mul_one, zero_sub]
    have hu_ne_eLast : u ≠ eLast d := fun heq ↦ by
      have h1 : ⟪(z : E), (u : E)⟫ = 0 := by rw [heq]; exact hze
      rw [coe_unitNormalize, real_inner_smul_right, hv_z] at h1
      have := (mul_eq_zero.1 h1).resolve_left (inv_ne_zero (norm_pos_iff.2 hv_ne).ne'); linarith
    have hx_mem : x ∈ Metric.closedHemisphere (u : E) := by
      rw [mem_closedHemisphere_unitNormalize hv_ne]
      simp only [v, inner_sub_right, real_inner_smul_right]; nlinarith [(sphere_inner_bounds x z).2]
    have hle : ProbabilityTheory.angularHalfspaceDepth (flagExampleMeasure d) x ≤
        μ₀.real (Metric.closedHemisphere (u : E) ∩ spherePlus d) := by
      have h := ProbabilityTheory.angularHalfspaceDepth_le_measureReal_closedHemisphere
        (flagExampleMeasure d) hx_mem
      rwa [flagExampleMeasure_real_apply_of_notMem
        (Metric.isClosed_closedHemisphere _).measurableSet
        (notMem_closedHemisphere_unitNormalize hv_ne (by rw [hv_z]; linarith))] at h
    have hsplit : spherePlus d = (Metric.closedHemisphere (u : E) ∩ spherePlus d) ∪
        (Metric.openHemisphere ((-u : Metric.sphere (0 : E) 1) : E) ∩ spherePlus d) := by
      ext y; simp only [Set.mem_union, Set.mem_inter_iff, Metric.mem_closedHemisphere,
        Metric.mem_openHemisphere, coe_neg_sphere, inner_neg_right]
      exact ⟨fun hy ↦ (le_or_gt 0 ⟪(y : E), (u : E)⟫).elim (fun h ↦ Or.inl ⟨h, hy⟩)
        (fun h ↦ Or.inr ⟨neg_pos.2 h, hy⟩), fun h ↦ h.elim And.right And.right⟩
    have hdisj : Disjoint (Metric.closedHemisphere (u : E) ∩ spherePlus d)
        (Metric.openHemisphere ((-u : Metric.sphere (0 : E) 1) : E) ∩ spherePlus d) :=
      Set.disjoint_left.2 fun y h1 h2 ↦ by
        have ha := Metric.mem_closedHemisphere.1 h1.1
        have hb := Metric.mem_openHemisphere.1 h2.1
        rw [coe_neg_sphere, inner_neg_right] at hb; linarith
    have hsum : μ₀.real (Metric.closedHemisphere (u : E) ∩ spherePlus d) +
        μ₀.real (Metric.openHemisphere ((-u : Metric.sphere (0 : E) 1) : E) ∩ spherePlus d) =
        1 / 2 := by
      rw [← measureReal_union hdisj
        ((Metric.isOpen_openHemisphere _).measurableSet.inter (measurableSet_spherePlus d)),
        ← hsplit, measureReal_def, uniformSphereMeasure_spherePlus_eq_half d]; norm_num
    have hpos : 0 < μ₀.real
        (Metric.openHemisphere ((-u : Metric.sphere (0 : E) 1) : E) ∩ spherePlus d) :=
      uniformSphereMeasure_open_pos ((Metric.isOpen_openHemisphere _).inter (isOpen_spherePlus d))
        (openHemisphere_inter_spherePlus_nonempty_of_ne_neg_eLast
          (fun h ↦ hu_ne_eLast (neg_inj.1 h)))
    linarith
/-- The unique angular halfspace median of `flagExampleMeasure d` is `{flagExampleAtom d}`. -/
theorem angularHalfspaceMedian_flagExampleMeasure (d : ℕ) [NeZero d] [Fact (2 ≤ d)] :
    ProbabilityTheory.angularHalfspaceMedian (flagExampleMeasure d) = {flagExampleAtom d} := by
  let E := EuclideanSpace ℝ (Fin d); let P := flagExampleMeasure d; let z := flagExampleAtom d
  have hlt_half : ∀ y, y ≠ z → ProbabilityTheory.angularHalfspaceDepth P y < 1 / 2 := by
    intro y hyz
    have huniv : y ∈ spherePlus d ∪ sphereMinus d ∪ sphereZero d := by
      rw [spherePlus_union_sphereMinus_union_sphereZero]; exact Set.mem_univ y
    rcases huniv with (hp | hm) | h0
    · exact (angularHalfspaceDepth_flagExampleMeasure_pos_and_lt_half_of_mem_spherePlus d hp).2
    · rw [angularHalfspaceDepth_flagExampleMeasure_eq_zero d ⟨Or.inl hm, hyz⟩]; norm_num
    · rw [angularHalfspaceDepth_flagExampleMeasure_eq_zero d ⟨Or.inr h0, hyz⟩]; norm_num
  have hle_all : ∀ y, ProbabilityTheory.angularHalfspaceDepth P y ≤
      ProbabilityTheory.angularHalfspaceDepth P z := fun y ↦ by
    rw [angularHalfspaceDepth_flagExampleMeasure_atom d]
    by_cases hyz : y = z
    · subst hyz; rw [angularHalfspaceDepth_flagExampleMeasure_atom d]
    · exact (hlt_half y hyz).le
  have hmax : ProbabilityTheory.angularHalfspaceMaxDepth P = 1 / 2 := by
    have : Nonempty (Metric.sphere (0 : E) 1) := ⟨z⟩
    rw [ProbabilityTheory.angularHalfspaceMaxDepth_def,
      ← angularHalfspaceDepth_flagExampleMeasure_atom d]
    exact le_antisymm (ciSup_le hle_all)
      (le_ciSup ⟨1, Set.forall_mem_range.2 (ProbabilityTheory.angularHalfspaceDepth_le_one P)⟩ z)
  ext y; rw [ProbabilityTheory.mem_angularHalfspaceMedian, hmax, Set.mem_singleton_iff]
  exact ⟨fun hy ↦ by by_contra hyz; linarith [hlt_half y hyz],
    fun hy ↦ hy ▸ angularHalfspaceDepth_flagExampleMeasure_atom d⟩
/-- No closed hemisphere has constant zero angular halfspace depth for `flagExampleMeasure d`. -/
theorem not_forall_mem_closedHemisphere_angularHalfspaceDepth_flagExampleMeasure_eq_zero
    (d : ℕ) [NeZero d] [Fact (2 ≤ d)] (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ¬ ∀ x ∈ Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin d)),
      ProbabilityTheory.angularHalfspaceDepth (flagExampleMeasure d) x = 0 := by
  intro hall; let z := flagExampleAtom d
  by_cases hzu : z ∈ Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin d))
  · have h := hall z hzu; rw [angularHalfspaceDepth_flagExampleMeasure_atom d] at h; norm_num at h
  · have hu_ne : u ≠ -eLast d := fun heq ↦ hzu (by
      rw [heq, Metric.mem_closedHemisphere, coe_neg_sphere, inner_neg_right,
        mem_sphereZero.1 (flagExampleAtom_mem_sphereZero d), neg_zero])
    obtain ⟨w, hwu, hwp⟩ := openHemisphere_inter_spherePlus_nonempty_of_ne_neg_eLast hu_ne
    have h := hall w (Metric.mem_closedHemisphere.2 (Metric.mem_openHemisphere.1 hwu).le)
    linarith [(angularHalfspaceDepth_flagExampleMeasure_pos_and_lt_half_of_mem_spherePlus d hwp).1]
/-- Existence of a flag halfspace `F` with zero `flagExampleMeasure d`-mass on which the angular
halfspace depth vanishes identically (`arxiv.tex:437`). -/
theorem exists_flagHalfspace_flagExampleMeasure_zero (d : ℕ) [NeZero d] [Fact (2 ≤ d)] :
    ∃ F : Convex.FlagHalfspace (EuclideanSpace ℝ (Fin d)),
      (flagExampleMeasure d).real {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        (y : EuclideanSpace ℝ (Fin d)) ∈ F.toSet} = 0 ∧
      ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (x : EuclideanSpace ℝ (Fin d)) ∈ F.toSet →
          ProbabilityTheory.angularHalfspaceDepth (flagExampleMeasure d) x = 0 := by
  classical
  let E := EuclideanSpace ℝ (Fin d); let z := flagExampleAtom d; have hd : 2 ≤ d := Fact.out
  have hfin : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  let i₀ : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℝ E) := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  let b : Fin (Module.finrank ℝ E) → E := fun k ↦ if k = i₀ then -(eLast d : E) else -(z : E)
  have hze : ⟪(z : E), (eLast d : E)⟫ = 0 := mem_sphereZero.1 (flagExampleAtom_mem_sphereZero d)
  have h01 : ⟪b i₀, b i₁⟫ = 0 := by
    simp only [b, ↓reduceIte, hi₀₁.symm, inner_neg_left, inner_neg_right, neg_neg]
    rw [real_inner_comm]; exact hze
  have hb_orth : Orthonormal ℝ (({i₀, i₁} : Set (Fin (Module.finrank ℝ E))).domRestrict b) := by
    rw [orthonormal_iff_ite]; intro j₁ j₂; rcases j₁.2 with h1 | h1 <;> rcases j₂.2 with h2 | h2
    · obtain rfl : j₁ = j₂ := Subtype.ext (h1.trans h2.symm)
      simp [b, h1, norm_eq_of_mem_sphere (eLast d)]
    · have hne : j₁ ≠ j₂ := fun h ↦ hi₀₁ (h1.symm.trans ((congrArg Subtype.val h).trans h2))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]; change ⟪b j₁.1, b j₂.1⟫ = 0
      rw [h1, Set.mem_singleton_iff.1 h2]; exact h01
    · have hne : j₁ ≠ j₂ := fun h ↦ hi₀₁ (h2.symm.trans ((congrArg Subtype.val h).symm.trans h1))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]; change ⟪b j₁.1, b j₂.1⟫ = 0
      rw [Set.mem_singleton_iff.1 h1, h2, real_inner_comm]; exact h01
    · obtain rfl : j₁ = j₂ := Subtype.ext (h1.trans h2.symm)
      simp [b, Set.mem_singleton_iff.1 h1, hi₀₁.symm, norm_eq_of_mem_sphere z]
  obtain ⟨basis, hbasis_spec⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (Fintype.card_fin (Module.finrank ℝ E)).symm hb_orth
  have hb₀ : basis i₀ = -(eLast d : E) := by simpa [b] using hbasis_spec i₀ (Set.mem_insert _ _)
  have hb₁ : basis i₁ = -(z : E) := by
    simpa [b, hi₀₁.symm] using hbasis_spec i₁ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let F : Convex.FlagHalfspace E := ⟨basis⟩
  have hF_sub : {y : Metric.sphere (0 : E) 1 | (y : E) ∈ F.toSet} ⊆
      (sphereMinus d ∪ sphereZero d) \ {z} := by
    intro y hy; rcases Convex.FlagHalfspace.mem_toSet.1 hy with hy0 | ⟨k, hk_orth, hk_pos⟩
    · exact absurd hy0 (sphere_coe_ne_zero y)
    · rcases Nat.eq_zero_or_pos k.1 with hk0 | hk0
      · rw [show k = i₀ from Fin.ext hk0, hb₀, inner_neg_right, neg_pos] at hk_pos
        exact ⟨Or.inl (mem_sphereMinus.2 hk_pos), fun hyz ↦ by
          rw [Set.mem_singleton_iff.1 hyz, hze] at hk_pos; exact lt_irrefl 0 hk_pos⟩
      · have heq0 : ⟪(y : E), (eLast d : E)⟫ = 0 := by
          have h := hk_orth i₀ hk0; rwa [hb₀, inner_neg_right, neg_eq_zero] at h
        refine ⟨Or.inr (mem_sphereZero.2 heq0), fun hyz ↦ ?_⟩
        rw [Set.mem_singleton_iff.1 hyz] at hk_orth hk_pos
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk0) with hk1 | hk1
        · rw [show k = i₁ from Fin.ext hk1.symm, hb₁, inner_neg_right,
            real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z] at hk_pos; norm_num at hk_pos
        · have h := hk_orth i₁ hk1
          rw [hb₁, inner_neg_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z] at h
          norm_num at h
  refine ⟨F, ?_, fun x hx ↦ angularHalfspaceDepth_flagExampleMeasure_eq_zero d (hF_sub hx)⟩
  change (flagExampleMeasure d).real (Subtype.val ⁻¹' F.toSet) = 0
  rw [flagExampleMeasure_real_apply_of_notMem
    (F.measurableSet_toSet.preimage continuous_subtype_val.measurable)
    (fun hz ↦ (hF_sub hz).2 rfl),
    show (Subtype.val ⁻¹' F.toSet : Set (Metric.sphere (0 : E) 1)) ∩ spherePlus d = ∅ by
      ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hy hyp; rcases (hF_sub hy).1 with hm | h0
      · exact Set.disjoint_left.1 (disjoint_spherePlus_sphereMinus d) hyp hm
      · exact Set.disjoint_left.1 (disjoint_spherePlus_sphereZero d) hyp h0, measureReal_empty]
end FlagExample

/-! ### 2. Appendix A.5 Five-Atom Example and Non-Rigidity `(D₇)` -/

section FiveAtomExample
/-- First planar atom `y_1 = (-1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def fiveAtomY1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
/-- Second planar atom `y_2 = (0, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def fiveAtomY2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
/-- Third planar atom `y_3 = (1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def fiveAtomY3 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
/-- First southern planar atom `z_1 = (0, -1)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def fiveAtomZ1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
/-- Second southern planar atom `z_2 = (0, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def fiveAtomZ2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
@[simp] theorem fiveAtomY1_zero : fiveAtomY1 0 = -1 := by simp [fiveAtomY1]
@[simp] theorem fiveAtomY1_one : fiveAtomY1 1 = 0 := by simp [fiveAtomY1]
@[simp] theorem fiveAtomY2_zero : fiveAtomY2 0 = 0 := by simp [fiveAtomY2]
@[simp] theorem fiveAtomY2_one : fiveAtomY2 1 = 0 := by simp [fiveAtomY2]
@[simp] theorem fiveAtomY3_zero : fiveAtomY3 0 = 1 := by simp [fiveAtomY3]
@[simp] theorem fiveAtomY3_one : fiveAtomY3 1 = 0 := by simp [fiveAtomY3]
@[simp] theorem fiveAtomZ1_zero : fiveAtomZ1 0 = 0 := by simp [fiveAtomZ1]
@[simp] theorem fiveAtomZ1_one : fiveAtomZ1 1 = -1 := by simp [fiveAtomZ1]
@[simp] theorem fiveAtomZ2_zero : fiveAtomZ2 0 = 0 := by simp [fiveAtomZ2]
@[simp] theorem fiveAtomZ2_one : fiveAtomZ2 1 = 1 := by simp [fiveAtomZ2]
private lemma norm_sq_fiveAtom_planar :
    ‖fiveAtomY1‖ ^ 2 = 1 ∧ ‖fiveAtomY2‖ ^ 2 = 0 ∧ ‖fiveAtomY3‖ ^ 2 = 1 ∧
      ‖fiveAtomZ1‖ ^ 2 = 1 ∧ ‖fiveAtomZ2‖ ^ 2 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp)
private lemma fiveAtom_fin2_inner (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪fiveAtomY1, v⟫ = -v 0 ∧ ⟪fiveAtomY2, v⟫ = 0 ∧ ⟪fiveAtomY3, v⟫ = v 0 ∧
      ⟪fiveAtomZ1, v⟫ = -v 1 ∧ ⟪fiveAtomZ2, v⟫ = v 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [PiLp.inner_apply, Fin.sum_univ_two]; simp)
/-- First spherical atom `x_1 = (-1/√2, 0, 1/√2)`. -/
noncomputable def fiveAtomPt1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  gnomonicPlusInv 3 fiveAtomY1
/-- Second spherical atom `x_2 = (0, 0, 1)`. -/
noncomputable def fiveAtomPt2 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  gnomonicPlusInv 3 fiveAtomY2
/-- Third spherical atom `x_3 = (1/√2, 0, 1/√2)`. -/
noncomputable def fiveAtomPt3 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  gnomonicPlusInv 3 fiveAtomY3
/-- Fourth spherical atom `x_4 = (0, 1/√2, -1/√2)` (`gnomonicMinusInv 3` preimage of `z_1`). -/
noncomputable def fiveAtomPt4 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  gnomonicMinusInv 3 fiveAtomZ1
/-- Fifth spherical atom `x_5 = (0, -1/√2, -1/√2)` (`gnomonicMinusInv 3` preimage of `z_2`). -/
noncomputable def fiveAtomPt5 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  gnomonicMinusInv 3 fiveAtomZ2
private lemma gnomonicPlusInv_fin3_coords (z : EuclideanSpace ℝ (Fin 2)) :
    (gnomonicPlusInv 3 z : EuclideanSpace ℝ (Fin 3)) 0 = z 0 / Real.sqrt (‖z‖ ^ 2 + 1) ∧
      (gnomonicPlusInv 3 z : EuclideanSpace ℝ (Fin 3)) 1 = z 1 / Real.sqrt (‖z‖ ^ 2 + 1) ∧
      (gnomonicPlusInv 3 z : EuclideanSpace ℝ (Fin 3)) 2 = 1 / Real.sqrt (‖z‖ ^ 2 + 1) := by
  simp only [coe_gnomonicPlusInv_apply, PiLp.smul_apply, smul_eq_mul, appendCoord_apply,
    div_eq_inv_mul]; norm_num
private lemma gnomonicMinusInv_fin3_coords (z : EuclideanSpace ℝ (Fin 2)) :
    (gnomonicMinusInv 3 z : EuclideanSpace ℝ (Fin 3)) 0 = -z 0 / Real.sqrt (‖z‖ ^ 2 + 1) ∧
      (gnomonicMinusInv 3 z : EuclideanSpace ℝ (Fin 3)) 1 = -z 1 / Real.sqrt (‖z‖ ^ 2 + 1) ∧
      (gnomonicMinusInv 3 z : EuclideanSpace ℝ (Fin 3)) 2 = -1 / Real.sqrt (‖z‖ ^ 2 + 1) := by
  obtain ⟨h0, h1, h2⟩ := gnomonicPlusInv_fin3_coords z; rw [gnomonicMinusInv_def]
  simp only [coe_neg_sphere, PiLp.neg_apply, h0, h1, h2, neg_div]; exact ⟨trivial, trivial, trivial⟩
theorem coe_fiveAtomPt1_coords :
    (fiveAtomPt1 : EuclideanSpace ℝ (Fin 3)) 0 = -1 / Real.sqrt 2 ∧
      (fiveAtomPt1 : EuclideanSpace ℝ (Fin 3)) 1 = 0 ∧
      (fiveAtomPt1 : EuclideanSpace ℝ (Fin 3)) 2 = 1 / Real.sqrt 2 := by
  simpa [fiveAtomPt1, norm_sq_fiveAtom_planar.1, one_add_one_eq_two] using
    gnomonicPlusInv_fin3_coords fiveAtomY1
theorem coe_fiveAtomPt2_coords :
    (fiveAtomPt2 : EuclideanSpace ℝ (Fin 3)) 0 = 0 ∧
      (fiveAtomPt2 : EuclideanSpace ℝ (Fin 3)) 1 = 0 ∧
      (fiveAtomPt2 : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by
  simpa [fiveAtomPt2, norm_sq_fiveAtom_planar.2.1] using gnomonicPlusInv_fin3_coords fiveAtomY2
theorem coe_fiveAtomPt3_coords :
    (fiveAtomPt3 : EuclideanSpace ℝ (Fin 3)) 0 = 1 / Real.sqrt 2 ∧
      (fiveAtomPt3 : EuclideanSpace ℝ (Fin 3)) 1 = 0 ∧
      (fiveAtomPt3 : EuclideanSpace ℝ (Fin 3)) 2 = 1 / Real.sqrt 2 := by
  simpa [fiveAtomPt3, norm_sq_fiveAtom_planar.2.2.1, one_add_one_eq_two] using
    gnomonicPlusInv_fin3_coords fiveAtomY3
theorem coe_fiveAtomPt4_coords :
    (fiveAtomPt4 : EuclideanSpace ℝ (Fin 3)) 0 = 0 ∧
      (fiveAtomPt4 : EuclideanSpace ℝ (Fin 3)) 1 = 1 / Real.sqrt 2 ∧
      (fiveAtomPt4 : EuclideanSpace ℝ (Fin 3)) 2 = -1 / Real.sqrt 2 := by
  simpa [fiveAtomPt4, norm_sq_fiveAtom_planar.2.2.2.1, one_add_one_eq_two] using
    gnomonicMinusInv_fin3_coords fiveAtomZ1
theorem coe_fiveAtomPt5_coords :
    (fiveAtomPt5 : EuclideanSpace ℝ (Fin 3)) 0 = 0 ∧
      (fiveAtomPt5 : EuclideanSpace ℝ (Fin 3)) 1 = -1 / Real.sqrt 2 ∧
      (fiveAtomPt5 : EuclideanSpace ℝ (Fin 3)) 2 = -1 / Real.sqrt 2 := by
  simpa [fiveAtomPt5, norm_sq_fiveAtom_planar.2.2.2.2, one_add_one_eq_two] using
    gnomonicMinusInv_fin3_coords fiveAtomZ2
private lemma fiveAtom_ambient_sum_zero :
    (fiveAtomPt1 : EuclideanSpace ℝ (Fin 3)) + (fiveAtomPt3 : EuclideanSpace ℝ (Fin 3)) +
      (fiveAtomPt4 : EuclideanSpace ℝ (Fin 3)) + (fiveAtomPt5 : EuclideanSpace ℝ (Fin 3)) = 0 := by
  obtain ⟨h10, h11, h12⟩ := coe_fiveAtomPt1_coords; obtain ⟨h30, h31, h32⟩ := coe_fiveAtomPt3_coords
  obtain ⟨h40, h41, h42⟩ := coe_fiveAtomPt4_coords; obtain ⟨h50, h51, h52⟩ := coe_fiveAtomPt5_coords
  ext i; fin_cases i <;> (simp [h10, h11, h12, h30, h31, h32, h40, h41, h42, h50, h51, h52]; ring)
/-- Uniform probability measure on `fiveAtomPt1`–`fiveAtomPt5`. -/
noncomputable def fiveAtomMeasure : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  (5⁻¹ : ℝ≥0∞) • (Measure.dirac fiveAtomPt1 + Measure.dirac fiveAtomPt2 +
    Measure.dirac fiveAtomPt3 + Measure.dirac fiveAtomPt4 + Measure.dirac fiveAtomPt5)
theorem fiveAtomMeasure_def :
    fiveAtomMeasure = (5⁻¹ : ℝ≥0∞) • (Measure.dirac fiveAtomPt1 + Measure.dirac fiveAtomPt2 +
      Measure.dirac fiveAtomPt3 + Measure.dirac fiveAtomPt4 + Measure.dirac fiveAtomPt5) := (rfl)
/-- `fiveAtomMeasure` is a probability measure. -/
scoped instance isProbabilityMeasure_fiveAtomMeasure : IsProbabilityMeasure fiveAtomMeasure := ⟨by
  rw [fiveAtomMeasure_def, smul_apply, add_apply, add_apply, add_apply, add_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
    Pi.one_apply, smul_eq_mul]
  rw [show (1 : ℝ≥0∞) + 1 + 1 + 1 + 1 = 5 by norm_num,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
private lemma fiveAtomMeasure_real_apply
    {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (hA : MeasurableSet A) :
    fiveAtomMeasure.real A = (1 / 5 : ℝ) *
      (A.indicator (fun _ ↦ (1 : ℝ)) fiveAtomPt1 + A.indicator (fun _ ↦ (1 : ℝ)) fiveAtomPt2 +
        A.indicator (fun _ ↦ (1 : ℝ)) fiveAtomPt3 + A.indicator (fun _ ↦ (1 : ℝ)) fiveAtomPt4 +
        A.indicator (fun _ ↦ (1 : ℝ)) fiveAtomPt5) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hfin : ∀ x : S, A.indicator (1 : S → ℝ≥0∞) x ≠ ⊤ := fun x ↦ by
    by_cases hx : x ∈ A <;> simp [hx]
  have hind : ∀ x : S, (A.indicator (1 : S → ℝ≥0∞) x).toReal = A.indicator (fun _ ↦ (1 : ℝ)) x :=
    fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]
  rw [measureReal_def, fiveAtomMeasure_def, smul_apply, add_apply, add_apply, add_apply,
    add_apply, Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA,
    Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_add (by simp [hfin]) (hfin _),
    ENNReal.toReal_add (by simp [hfin]) (hfin _), ENNReal.toReal_add (by simp [hfin]) (hfin _),
    ENNReal.toReal_add (hfin _) (hfin _), hind, hind, hind, hind, hind]; ring
private lemma fiveAtomMeasure_sphereZero : fiveAtomMeasure (sphereZero 3) = 0 := by
  rw [← measureReal_eq_zero_iff, fiveAtomMeasure_real_apply (measurableSet_sphereZero 3)]
  have hpz : ∀ y, gnomonicPlusInv 3 y ∉ sphereZero 3 := fun y ↦
    Set.disjoint_left.1 (disjoint_spherePlus_sphereZero 3) (gnomonicPlusInv_mem_spherePlus 3 y)
  have hmz : ∀ z, gnomonicMinusInv 3 z ∉ sphereZero 3 := fun z ↦
    Set.disjoint_left.1 (disjoint_sphereMinus_sphereZero 3) (gnomonicMinusInv_mem_sphereMinus 3 z)
  simp [hpz, hmz, fiveAtomPt1, fiveAtomPt2, fiveAtomPt3, fiveAtomPt4, fiveAtomPt5]
private lemma fiveAtomMeasure_real_sphereMinus : fiveAtomMeasure.real (sphereMinus 3) = 2 / 5 := by
  rw [fiveAtomMeasure_real_apply (measurableSet_sphereMinus 3)]
  have hpm : ∀ y, gnomonicPlusInv 3 y ∉ sphereMinus 3 := fun y ↦
    Set.disjoint_left.1 (disjoint_spherePlus_sphereMinus 3) (gnomonicPlusInv_mem_spherePlus 3 y)
  simp only [fiveAtomPt1, fiveAtomPt2, fiveAtomPt3, fiveAtomPt4, fiveAtomPt5,
    Set.indicator_of_notMem (hpm _), Set.indicator_of_mem (gnomonicMinusInv_mem_sphereMinus 3 _)]
  norm_num
private lemma indicator_inter_preimage_eq {α β : Type*} (S : Set α) (f : α → β) (g : β → α)
    (hgS : ∀ y, g y ∈ S) (hfg : ∀ y, f (g y) = y) (B : Set β) (y : β) :
    (S ∩ f ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) (g y) = B.indicator (fun _ ↦ (1 : ℝ)) y := by
  by_cases hy : y ∈ B
  · rw [Set.indicator_of_mem (show g y ∈ S ∩ f ⁻¹' B from ⟨hgS y, by simp [hfg, hy]⟩),
      Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem (fun h ↦ hy (by simpa [hfg] using h.2)), Set.indicator_of_notMem hy]
private lemma gnomonicPosMeasure_fiveAtomMeasure_real_apply
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : MeasurableSet B) :
    (gnomonicPosMeasure 3 fiveAtomMeasure).real B = (1 / 5 : ℝ) *
      (B.indicator (fun _ ↦ (1 : ℝ)) fiveAtomY1 + B.indicator (fun _ ↦ (1 : ℝ)) fiveAtomY2 +
        B.indicator (fun _ ↦ (1 : ℝ)) fiveAtomY3) := by
  rw [gnomonicPosMeasure_real_apply 3 fiveAtomMeasure hB,
    show {y ∈ spherePlus 3 | gnomonic 3 y ∈ B} = spherePlus 3 ∩ gnomonic 3 ⁻¹' B from rfl,
    fiveAtomMeasure_real_apply ((measurableSet_spherePlus 3).inter
      (hB.preimage (measurable_gnomonic 3)))]
  have hmp : ∀ z, gnomonicMinusInv 3 z ∉ spherePlus 3 ∩ gnomonic 3 ⁻¹' B := fun z h ↦
    Set.disjoint_right.1 (disjoint_spherePlus_sphereMinus 3)
      (gnomonicMinusInv_mem_sphereMinus 3 z) h.1
  simp only [fiveAtomPt1, fiveAtomPt2, fiveAtomPt3, fiveAtomPt4, fiveAtomPt5,
    Set.indicator_of_notMem (hmp _), add_zero, indicator_inter_preimage_eq (spherePlus 3)
      (gnomonic 3) (gnomonicPlusInv 3) (gnomonicPlusInv_mem_spherePlus 3)
      (gnomonic_gnomonicPlusInv 3) B]
private lemma gnomonicNegMeasure_fiveAtomMeasure_real_apply
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : MeasurableSet B) :
    (gnomonicNegMeasure 3 fiveAtomMeasure).real B = (1 / 5 : ℝ) *
      (B.indicator (fun _ ↦ (1 : ℝ)) fiveAtomZ1 + B.indicator (fun _ ↦ (1 : ℝ)) fiveAtomZ2) := by
  rw [gnomonicNegMeasure_real_apply 3 fiveAtomMeasure hB,
    show {y ∈ sphereMinus 3 | gnomonic 3 y ∈ B} = sphereMinus 3 ∩ gnomonic 3 ⁻¹' B from rfl,
    fiveAtomMeasure_real_apply ((measurableSet_sphereMinus 3).inter
      (hB.preimage (measurable_gnomonic 3)))]
  have hpm : ∀ y, gnomonicPlusInv 3 y ∉ sphereMinus 3 ∩ gnomonic 3 ⁻¹' B := fun y h ↦
    Set.disjoint_left.1 (disjoint_spherePlus_sphereMinus 3)
      (gnomonicPlusInv_mem_spherePlus 3 y) h.1
  simp only [fiveAtomPt1, fiveAtomPt2, fiveAtomPt3, fiveAtomPt4, fiveAtomPt5,
    Set.indicator_of_notMem (hpm _), zero_add, indicator_inter_preimage_eq (sphereMinus 3)
      (gnomonic 3) (gnomonicMinusInv 3) (gnomonicMinusInv_mem_sphereMinus 3)
      (gnomonic_gnomonicMinusInv 3) B]
private lemma measurableSet_inner_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (v : E) (c : ℝ) :
    MeasurableSet {w : E | c ≤ ⟪w, v⟫} :=
  (isClosed_le continuous_const (continuous_id.inner continuous_const)).measurableSet
private lemma measurableSet_closedHalfspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] (p v : E) :
    MeasurableSet (Metric.closedHalfspace p v) := by
  rw [Metric.closedHalfspace_def]; exact measurableSet_inner_ge v ⟪p, v⟫
/-- The shorter geodesic arc `B` between `fiveAtomPt1` and `fiveAtomPt3`. -/
def fiveAtomArc : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {x | (x : EuclideanSpace ℝ (Fin 3)) 1 = 0 ∧
    |(x : EuclideanSpace ℝ (Fin 3)) 0| ≤ (x : EuclideanSpace ℝ (Fin 3)) 2}
theorem fiveAtomArc_def :
    fiveAtomArc = {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      (x : EuclideanSpace ℝ (Fin 3)) 1 = 0 ∧
        |(x : EuclideanSpace ℝ (Fin 3)) 0| ≤ (x : EuclideanSpace ℝ (Fin 3)) 2} := (rfl)
theorem fiveAtomArc_subset_spherePlus : fiveAtomArc ⊆ spherePlus 3 := by
  intro x hx; rw [mem_spherePlus, inner_eLast_right]; by_contra hle; push Not at hle
  have h2_eq : (x : EuclideanSpace ℝ (Fin 3)) 2 = 0 := le_antisymm hle ((abs_nonneg _).trans hx.2)
  have h0_eq : (x : EuclideanSpace ℝ (Fin 3)) 0 = 0 := abs_nonpos_iff.1 (hx.2.trans_eq h2_eq)
  have hsq : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere x, one_pow]
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three] at hsq; simp [h0_eq, hx.1, h2_eq] at hsq
private lemma mem_fiveAtomArc_iff_gnomonic {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    x ∈ fiveAtomArc ↔ x ∈ spherePlus 3 ∧ (gnomonic 3 x) 1 = 0 ∧ |(gnomonic 3 x) 0| ≤ 1 := by
  let E₃ := EuclideanSpace ℝ (Fin 3); refine ⟨fun hx ↦ ?_, fun ⟨hxp, hy1, hy0⟩ ↦ ?_⟩
  · have hxp := fiveAtomArc_subset_spherePlus hx
    have hc : 0 < (x : E₃) 2 := by simpa [inner_eLast_right] using mem_spherePlus.1 hxp
    simp only [gnomonic_apply, inner_eLast_right, PiLp.smul_apply, smul_eq_mul, dropLastCoord_apply]
    refine ⟨hxp, by change ((x : E₃) 2)⁻¹ * (x : E₃) 1 = 0; rw [hx.1, mul_zero], ?_⟩
    change |((x : E₃) 2)⁻¹ * (x : E₃) 0| ≤ 1
    rw [abs_mul, abs_inv, abs_of_pos hc, inv_mul_le_iff₀ hc, mul_one]; exact hx.2
  · have hc : 0 < (x : E₃) 2 := by simpa [inner_eLast_right] using mem_spherePlus.1 hxp
    simp only [gnomonic_apply, inner_eLast_right, PiLp.smul_apply, smul_eq_mul,
      dropLastCoord_apply] at hy1 hy0
    change ((x : E₃) 2)⁻¹ * (x : E₃) 1 = 0 at hy1; change |((x : E₃) 2)⁻¹ * (x : E₃) 0| ≤ 1 at hy0
    rw [abs_mul, abs_inv, abs_of_pos hc, inv_mul_le_iff₀ hc, mul_one] at hy0
    exact ⟨(mul_eq_zero.1 hy1).resolve_left (inv_ne_zero hc.ne'), hy0⟩
theorem fiveAtomPt1_mem_fiveAtomArc : fiveAtomPt1 ∈ fiveAtomArc :=
  mem_fiveAtomArc_iff_gnomonic.2 ⟨gnomonicPlusInv_mem_spherePlus 3 _, by simp [fiveAtomPt1]⟩
theorem fiveAtomPt2_mem_fiveAtomArc : fiveAtomPt2 ∈ fiveAtomArc :=
  mem_fiveAtomArc_iff_gnomonic.2 ⟨gnomonicPlusInv_mem_spherePlus 3 _, by simp [fiveAtomPt2]⟩
theorem fiveAtomPt3_mem_fiveAtomArc : fiveAtomPt3 ∈ fiveAtomArc :=
  mem_fiveAtomArc_iff_gnomonic.2 ⟨gnomonicPlusInv_mem_spherePlus 3 _, by simp [fiveAtomPt3]⟩
private lemma ind_one_bounds {α : Type*} (s : Set α) (x : α) :
    (0 : ℝ) ≤ s.indicator (fun _ ↦ (1 : ℝ)) x ∧ s.indicator (fun _ ↦ (1 : ℝ)) x ≤ 1 := by
  by_cases h : x ∈ s <;> simp [h]
private lemma fiveAtom_y2_sub_z_ge_neg_one (p : EuclideanSpace ℝ (Fin 2))
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    let Hc := Metric.closedHalfspace p (v : EuclideanSpace ℝ (Fin 2));
    -1 ≤ Hc.indicator (fun _ ↦ (1 : ℝ)) fiveAtomY2 -
      (interior Hc).indicator (fun _ ↦ (1 : ℝ)) fiveAtomZ1 -
      (interior Hc).indicator (fun _ ↦ (1 : ℝ)) fiveAtomZ2 := by
  intro Hc
  obtain ⟨_, hy2_in, _, hz1_in, hz2_in⟩ := fiveAtom_fin2_inner (v : EuclideanSpace ℝ (Fin 2))
  have hy2 := (ind_one_bounds Hc fiveAtomY2).1
  have hz1 := (ind_one_bounds (interior Hc) fiveAtomZ1).2
  have hz2 := (ind_one_bounds (interior Hc) fiveAtomZ2).2
  by_cases h1 : fiveAtomZ1 ∈ interior Hc
  · by_cases h2 : fiveAtomZ2 ∈ interior Hc
    · have m1 := Metric.mem_closedHalfspace.1 (interior_subset h1)
      have m2 := Metric.mem_closedHalfspace.1 (interior_subset h2)
      rw [hz1_in] at m1; rw [hz2_in] at m2
      rw [Set.indicator_of_mem (by rw [Metric.mem_closedHalfspace, hy2_in]; linarith :
        fiveAtomY2 ∈ Hc)]; linarith
    · rw [Set.indicator_of_notMem h2]; linarith
  · rw [Set.indicator_of_notMem h1]; linarith
private lemma fiveAtom_generalizedHalfspace_diff_ge_neg_fifth
    {H : Set (EuclideanSpace ℝ (Fin 2))} (hH : Metric.IsGeneralizedHalfspace H) :
    -1 / 5 ≤ (gnomonicPosMeasure 3 fiveAtomMeasure).real H -
      (gnomonicNegMeasure 3 fiveAtomMeasure).real (interior H) := by
  rcases Metric.isGeneralizedHalfspace_iff.1 hH with rfl | rfl | ⟨p, v, rfl⟩
  · rw [gnomonicPosMeasure_fiveAtomMeasure_real_apply MeasurableSet.empty,
      gnomonicNegMeasure_fiveAtomMeasure_real_apply isOpen_interior.measurableSet,
      interior_empty]; simp; norm_num
  · rw [gnomonicPosMeasure_fiveAtomMeasure_real_apply MeasurableSet.univ,
      gnomonicNegMeasure_fiveAtomMeasure_real_apply isOpen_interior.measurableSet,
      interior_univ]; simp; norm_num
  · let Hc := Metric.closedHalfspace p (v : EuclideanSpace ℝ (Fin 2))
    rw [gnomonicPosMeasure_fiveAtomMeasure_real_apply (measurableSet_closedHalfspace p _),
      gnomonicNegMeasure_fiveAtomMeasure_real_apply isOpen_interior.measurableSet]
    have hy1 := (ind_one_bounds Hc fiveAtomY1).1; have hy3 := (ind_one_bounds Hc fiveAtomY3).1
    have hz := fiveAtom_y2_sub_z_ge_neg_one p v; dsimp only at hz; linarith
private lemma fiveAtom_generalizedHalfspace_diff_nonneg_of_mem_segment
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y 1 = 0 ∧ |y 0| ≤ 1)
    {H : Set (EuclideanSpace ℝ (Fin 2))} (hH : Metric.IsGeneralizedHalfspace H) (hyH : y ∈ H) :
    0 ≤ (gnomonicPosMeasure 3 fiveAtomMeasure).real H -
      (gnomonicNegMeasure 3 fiveAtomMeasure).real (interior H) := by
  rcases Metric.isGeneralizedHalfspace_iff.1 hH with rfl | rfl | ⟨p, v, rfl⟩
  · exact absurd hyH (Set.notMem_empty _)
  · rw [gnomonicPosMeasure_fiveAtomMeasure_real_apply MeasurableSet.univ,
      gnomonicNegMeasure_fiveAtomMeasure_real_apply isOpen_interior.measurableSet,
      interior_univ]; simp
  · let Hc := Metric.closedHalfspace p (v : EuclideanSpace ℝ (Fin 2))
    rw [gnomonicPosMeasure_fiveAtomMeasure_real_apply (measurableSet_closedHalfspace p _),
      gnomonicNegMeasure_fiveAtomMeasure_real_apply isOpen_interior.measurableSet]
    obtain ⟨hy1_in, _, hy3_in, _, _⟩ := fiveAtom_fin2_inner (v : EuclideanSpace ℝ (Fin 2))
    set c := ⟪p, (v : EuclideanSpace ℝ (Fin 2))⟫; set v₀ := (v : EuclideanSpace ℝ (Fin 2)) 0
    have hy_in : c ≤ y 0 * v₀ := by
      have h := Metric.mem_closedHalfspace.1 hyH
      rwa [show ⟪y, (v : EuclideanSpace ℝ (Fin 2))⟫ = y 0 * v₀ by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [hy.1, v₀, mul_comm]] at h
    have hy_bounds := abs_le.1 hy.2
    have hor : fiveAtomY1 ∈ Hc ∨ fiveAtomY3 ∈ Hc := by
      rcases le_or_gt 0 v₀ with hv0 | hv0
      · exact Or.inr (Metric.mem_closedHalfspace.2 (by rw [hy3_in]; nlinarith))
      · exact Or.inl (Metric.mem_closedHalfspace.2 (by rw [hy1_in]; nlinarith))
    have hy1 := (ind_one_bounds Hc fiveAtomY1).1; have hy3 := (ind_one_bounds Hc fiveAtomY3).1
    have h13 : 1 ≤ Hc.indicator (fun _ ↦ (1 : ℝ)) fiveAtomY1 +
        Hc.indicator (fun _ ↦ (1 : ℝ)) fiveAtomY3 := by
      rcases hor with h | h <;> (rw [Set.indicator_of_mem h]; linarith)
    have hz := fiveAtom_y2_sub_z_ge_neg_one p v; dsimp only at hz; linarith
private lemma fiveAtom_lin_diff_eq (a b c : ℝ) :
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b];
    let H : Set (EuclideanSpace ℝ (Fin 2)) := {w | c ≤ ⟪w, v⟫};
    Metric.IsGeneralizedHalfspace H ∧ (∀ w, ⟪w, v⟫ = a * w 0 + b * w 1) ∧
      ({w : EuclideanSpace ℝ (Fin 2) | c < ⟪w, v⟫} ⊆ interior H) := by
  intro v H; refine ⟨Metric.isGeneralizedHalfspace_iff_exists_inner_le.2 ⟨v, c, rfl⟩,
    fun w ↦ by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [v],
    interior_maximal (fun _ hw ↦ (show c < ⟪_, v⟫ from hw).le)
      (isOpen_lt continuous_const (continuous_id.inner continuous_const))⟩
private lemma exists_generalizedHalfspace_fiveAtom_diff_eq_zero
    {y : EuclideanSpace ℝ (Fin 2)} (_ : y 1 = 0 ∧ |y 0| ≤ 1) :
    ∃ H : Set (EuclideanSpace ℝ (Fin 2)), Metric.IsGeneralizedHalfspace H ∧ y ∈ H ∧
      (gnomonicPosMeasure 3 fiveAtomMeasure).real H -
        (gnomonicNegMeasure 3 fiveAtomMeasure).real (interior H) = 0 := by
  have hbuild : ∀ s : ℝ, s = 1 ∨ s = -1 → 0 ≤ s * y 0 →
      ∃ H : Set (EuclideanSpace ℝ (Fin 2)), Metric.IsGeneralizedHalfspace H ∧ y ∈ H ∧
        (gnomonicPosMeasure 3 fiveAtomMeasure).real H -
          (gnomonicNegMeasure 3 fiveAtomMeasure).real (interior H) = 0 := by
    intro s hs hsy; let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s, 0]
    let H : Set (EuclideanSpace ℝ (Fin 2)) := {w | -1 / 2 ≤ ⟪w, v⟫}
    obtain ⟨hgen, hv_in, hopen⟩ := fiveAtom_lin_diff_eq s 0 (-1 / 2)
    have hv' : ∀ w : EuclideanSpace ℝ (Fin 2), ⟪w, v⟫ = s * w 0 := fun w ↦ by simpa using hv_in w
    refine ⟨H, hgen, by dsimp [H]; rw [hv']; linarith, ?_⟩
    rw [gnomonicPosMeasure_fiveAtomMeasure_real_apply (measurableSet_inner_ge v (-1 / 2)),
      gnomonicNegMeasure_fiveAtomMeasure_real_apply isOpen_interior.measurableSet]
    have hy2 : H.indicator (fun _ ↦ (1 : ℝ)) fiveAtomY2 = 1 :=
      Set.indicator_of_mem (by dsimp [H]; rw [hv', fiveAtomY2_zero]; norm_num) _
    have hz1 : (interior H).indicator (fun _ ↦ (1 : ℝ)) fiveAtomZ1 = 1 :=
      Set.indicator_of_mem (hopen (by dsimp [H]; rw [hv', fiveAtomZ1_zero]; norm_num)) _
    have hz2 : (interior H).indicator (fun _ ↦ (1 : ℝ)) fiveAtomZ2 = 1 :=
      Set.indicator_of_mem (hopen (by dsimp [H]; rw [hv', fiveAtomZ2_zero]; norm_num)) _
    rw [hy2, hz1, hz2]; rcases hs with rfl | rfl
    · rw [Set.indicator_of_notMem (by dsimp [H]; rw [hv', fiveAtomY1_zero]; norm_num),
        Set.indicator_of_mem (by dsimp [H]; rw [hv', fiveAtomY3_zero]; norm_num)]; norm_num
    · rw [Set.indicator_of_mem (by dsimp [H]; rw [hv', fiveAtomY1_zero]; norm_num),
        Set.indicator_of_notMem (by dsimp [H]; rw [hv', fiveAtomY3_zero]; norm_num)]; norm_num
  rcases le_or_gt 0 (y 0) with hy0 | hy0
  · exact hbuild 1 (Or.inl rfl) (by linarith)
  · exact hbuild (-1) (Or.inr rfl) (by linarith)
private lemma exists_generalizedHalfspace_fiveAtom_diff_eq_neg_fifth_of_lin
    (a b c : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (hy : c ≤ a * y 0 + b * y 1)
    (hy1 : a * fiveAtomY1 0 + b * fiveAtomY1 1 < c)
    (hy2 : a * fiveAtomY2 0 + b * fiveAtomY2 1 < c)
    (hy3 : a * fiveAtomY3 0 + b * fiveAtomY3 1 < c)
    (hz : (c < a * fiveAtomZ1 0 + b * fiveAtomZ1 1 ∧ a * fiveAtomZ2 0 + b * fiveAtomZ2 1 < c) ∨
      (a * fiveAtomZ1 0 + b * fiveAtomZ1 1 < c ∧ c < a * fiveAtomZ2 0 + b * fiveAtomZ2 1)) :
    ∃ H : Set (EuclideanSpace ℝ (Fin 2)), Metric.IsGeneralizedHalfspace H ∧ y ∈ H ∧
      (gnomonicPosMeasure 3 fiveAtomMeasure).real H -
        (gnomonicNegMeasure 3 fiveAtomMeasure).real (interior H) = -1 / 5 := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
  let H : Set (EuclideanSpace ℝ (Fin 2)) := {w | c ≤ ⟪w, v⟫}
  obtain ⟨hgen, hv_inner, hopen_sub⟩ := fiveAtom_lin_diff_eq a b c
  refine ⟨H, hgen, by dsimp [H]; rw [hv_inner]; exact hy, ?_⟩
  rw [gnomonicPosMeasure_fiveAtomMeasure_real_apply (measurableSet_inner_ge v c),
    gnomonicNegMeasure_fiveAtomMeasure_real_apply isOpen_interior.measurableSet,
    Set.indicator_of_notMem (by dsimp [H]; rw [hv_inner]; linarith),
    Set.indicator_of_notMem (by dsimp [H]; rw [hv_inner]; linarith),
    Set.indicator_of_notMem (by dsimp [H]; rw [hv_inner]; linarith)]
  rcases hz with ⟨hz1_in, hz2_out⟩ | ⟨hz1_out, hz2_in⟩
  · rw [Set.indicator_of_mem (hopen_sub (by dsimp [H]; rw [hv_inner]; exact hz1_in)),
      Set.indicator_of_notMem fun h ↦ by
        have hm : c ≤ ⟪fiveAtomZ2, v⟫ := interior_subset h; rw [hv_inner] at hm; linarith]; norm_num
  · rw [Set.indicator_of_notMem fun h ↦ by
        have hm : c ≤ ⟪fiveAtomZ1, v⟫ := interior_subset h; rw [hv_inner] at hm; linarith,
      Set.indicator_of_mem (hopen_sub (by dsimp [H]; rw [hv_inner]; exact hz2_in))]; norm_num
private lemma exists_generalizedHalfspace_fiveAtom_diff_eq_neg_fifth
    {y : EuclideanSpace ℝ (Fin 2)} (hy : ¬ (y 1 = 0 ∧ |y 0| ≤ 1)) :
    ∃ H : Set (EuclideanSpace ℝ (Fin 2)), Metric.IsGeneralizedHalfspace H ∧ y ∈ H ∧
      (gnomonicPosMeasure 3 fiveAtomMeasure).real H -
        (gnomonicNegMeasure 3 fiveAtomMeasure).real (interior H) = -1 / 5 := by
  by_cases hy1_pos : 0 < y 1
  · have hm_pos : 0 < min (y 1) (1 / 2) := lt_min hy1_pos (by norm_num)
    have hm_lt : min (y 1) (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    exact exists_generalizedHalfspace_fiveAtom_diff_eq_neg_fifth_of_lin 0 1 (min (y 1) (1 / 2)) y
      (by simp) (by simpa using hm_pos) (by simpa using hm_pos) (by simpa using hm_pos)
      (Or.inr ⟨by rw [fiveAtomZ1_zero, fiveAtomZ1_one]; norm_num; linarith, by simpa using hm_lt⟩)
  · push Not at hy1_pos; rcases lt_or_eq_of_le hy1_pos with hy1_neg | hy1_zero
    · have hm_pos : 0 < min (-y 1) (1 / 2) := lt_min (neg_pos.2 hy1_neg) (by norm_num)
      have hm_lt : min (-y 1) (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      exact exists_generalizedHalfspace_fiveAtom_diff_eq_neg_fifth_of_lin 0 (-1)
        (min (-y 1) (1 / 2)) y (by simp) (by simpa using hm_pos) (by simpa using hm_pos)
        (by simpa using hm_pos)
        (Or.inl ⟨by simpa using hm_lt, by rw [fiveAtomZ2_zero, fiveAtomZ2_one]; norm_num; linarith⟩)
    · have h1_lt : 1 < |y 0| := lt_of_not_ge fun hle ↦ hy ⟨hy1_zero, hle⟩
      have hne : y 0 ≠ 0 := fun h ↦ by simp [h] at h1_lt; norm_num at h1_lt
      have ha_lt : 1 / (2 * |y 0|) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hmul : (1 / (2 * y 0)) * y 0 = 1 / 2 := by field_simp
      have hbound : ∀ s ∈ ({-1, 1} : Set ℝ), 1 / (2 * y 0) * s < 1 / 2 := fun s hs ↦ by
        have habs : |1 / (2 * y 0) * s| = 1 / (2 * |y 0|) := by
          rcases hs with rfl | rfl <;> simp [abs_mul]
        exact (le_abs_self _).trans_lt (habs.symm ▸ ha_lt)
      exact exists_generalizedHalfspace_fiveAtom_diff_eq_neg_fifth_of_lin (1 / (2 * y 0)) 1
        (1 / 2) y (by rw [hy1_zero, mul_zero, add_zero, hmul])
        (by rw [fiveAtomY1_zero, fiveAtomY1_one, mul_zero, add_zero]
            exact hbound (-1) (Or.inl rfl)) (by simp)
        (by rw [fiveAtomY3_zero, fiveAtomY3_one, mul_zero, add_zero]
            exact hbound 1 (Or.inr rfl)) (Or.inr ⟨by simp; norm_num, by simp; norm_num⟩)
private lemma fifth_le_angularHalfspaceDepth_fiveAtomMeasure
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    1 / 5 ≤ ProbabilityTheory.angularHalfspaceDepth fiveAtomMeasure x := by
  let E₃ := EuclideanSpace ℝ (Fin 3); rw [ProbabilityTheory.le_angularHalfspaceDepth_iff]; intro u _
  let H := Metric.closedHemisphere (u : E₃)
  rw [fiveAtomMeasure_real_apply (Metric.isClosed_closedHemisphere _).measurableSet]
  have hsum : ⟪(fiveAtomPt1 : E₃), (u : E₃)⟫ + ⟪(fiveAtomPt3 : E₃), (u : E₃)⟫ +
      ⟪(fiveAtomPt4 : E₃), (u : E₃)⟫ + ⟪(fiveAtomPt5 : E₃), (u : E₃)⟫ = 0 := by
    rw [← inner_add_left, ← inner_add_left, ← inner_add_left, fiveAtom_ambient_sum_zero,
      inner_zero_left]
  have h1 := (ind_one_bounds H fiveAtomPt1).1; have h2 := (ind_one_bounds H fiveAtomPt2).1
  have h3 := (ind_one_bounds H fiveAtomPt3).1; have h4 := (ind_one_bounds H fiveAtomPt4).1
  have h5 := (ind_one_bounds H fiveAtomPt5).1
  have hex : fiveAtomPt1 ∈ H ∨ fiveAtomPt3 ∈ H ∨ fiveAtomPt4 ∈ H ∨ fiveAtomPt5 ∈ H := by
    by_contra hnone; push Not at hnone; rcases hnone with ⟨m1, m3, m4, m5⟩
    rw [Metric.mem_closedHemisphere, not_le] at m1 m3 m4 m5; linarith
  rcases hex with m | m | m | m <;> (rw [Set.indicator_of_mem m]; linarith)
private lemma angularHalfspaceDepth_fiveAtomMeasure_le_fifth_of_notMem_spherePlus
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hx : x ∉ spherePlus 3) :
    ProbabilityTheory.angularHalfspaceDepth fiveAtomMeasure x ≤ 1 / 5 := by
  let E₃ := EuclideanSpace ℝ (Fin 3)
  have hx2 : (x : E₃) 2 ≤ 0 := by
    by_contra hgt; push Not at hgt; exact hx (mem_spherePlus.2 (by rwa [inner_eLast_right]))
  have hinv_sqrt : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one (Real.sqrt_pos.2 zero_lt_two)
  obtain ⟨h10, h11, h12⟩ := coe_fiveAtomPt1_coords; obtain ⟨h20, h21, h22⟩ := coe_fiveAtomPt2_coords
  obtain ⟨h30, h31, h32⟩ := coe_fiveAtomPt3_coords; obtain ⟨h40, h41, h42⟩ := coe_fiveAtomPt4_coords
  obtain ⟨h50, h51, h52⟩ := coe_fiveAtomPt5_coords; rw [neg_div] at h10 h42 h51 h52
  have h45 : fiveAtomPt4 ≠ fiveAtomPt5 := fun h ↦ by
    have := congrArg (fun w : Metric.sphere (0 : E₃) 1 ↦ (w : E₃) 1) h
    linarith [h41, h51, hinv_sqrt]
  have hne1 : ∀ p ∈ ({fiveAtomPt1, fiveAtomPt2, fiveAtomPt3} : Finset (Metric.sphere (0 : E₃) 1)),
      ∀ q ∈ ({fiveAtomPt4, fiveAtomPt5} : Finset (Metric.sphere (0 : E₃) 1)), p ≠ q := by
    intro p hp q hq heq; have := congrArg (fun w : Metric.sphere (0 : E₃) 1 ↦ (w : E₃) 1) heq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl <;>
      linarith [h11, h21, h31, h41, h51, hinv_sqrt]
  have hhalf : ∀ (v : E₃) (hv : v ≠ 0) (keep : Metric.sphere (0 : E₃) 1),
      (keep = fiveAtomPt4 ∨ keep = fiveAtomPt5) → 0 ≤ ⟪(x : E₃), v⟫ →
      (∀ y ∈ ({fiveAtomPt1, fiveAtomPt2, fiveAtomPt3, fiveAtomPt4, fiveAtomPt5} :
        Finset (Metric.sphere (0 : E₃) 1)), y ≠ keep → ⟪(y : E₃), v⟫ < 0) →
      ProbabilityTheory.angularHalfspaceDepth fiveAtomMeasure x ≤ 1 / 5 := by
    intro v hv keep hkeep hxv hneg; let H := Metric.closedHemisphere (unitNormalize v hv : E₃)
    have hle := ProbabilityTheory.angularHalfspaceDepth_le_measureReal_closedHemisphere
      fiveAtomMeasure ((mem_closedHemisphere_unitNormalize hv).2 hxv)
    rw [fiveAtomMeasure_real_apply (Metric.isClosed_closedHemisphere _).measurableSet] at hle
    have h0 : ∀ y ∈ ({fiveAtomPt1, fiveAtomPt2, fiveAtomPt3, fiveAtomPt4, fiveAtomPt5} :
        Finset (Metric.sphere (0 : E₃) 1)), y ≠ keep →
        H.indicator (fun _ ↦ (1 : ℝ)) y = 0 := fun y hy hne ↦
      Set.indicator_of_notMem (notMem_closedHemisphere_unitNormalize hv (hneg y hy hne)) _
    rcases hkeep with rfl | rfl
    · have := h0 fiveAtomPt1 (by simp) (hne1 _ (by simp) _ (by simp))
      have := h0 fiveAtomPt2 (by simp) (hne1 _ (by simp) _ (by simp))
      have := h0 fiveAtomPt3 (by simp) (hne1 _ (by simp) _ (by simp))
      have := (ind_one_bounds H fiveAtomPt4).2; have := h0 fiveAtomPt5 (by simp) h45.symm; linarith
    · have := h0 fiveAtomPt1 (by simp) (hne1 _ (by simp) _ (by simp))
      have := h0 fiveAtomPt2 (by simp) (hne1 _ (by simp) _ (by simp))
      have := h0 fiveAtomPt3 (by simp) (hne1 _ (by simp) _ (by simp))
      have := h0 fiveAtomPt4 (by simp) h45; have := (ind_one_bounds H fiveAtomPt5).2; linarith
  let v₁ : E₃ := WithLp.toLp 2 ![1 / 2, 2, -1]; let v₂ : E₃ := WithLp.toLp 2 ![-1 / 2, -2, -1]
  have hv₁ : v₁ ≠ 0 := fun h ↦ by have := congrArg (fun w : E₃ ↦ w 2) h; simp [v₁] at this
  have hv₂ : v₂ ≠ 0 := fun h ↦ by have := congrArg (fun w : E₃ ↦ w 2) h; simp [v₂] at this
  have hin₁ : ∀ w : E₃, ⟪w, v₁⟫ = (1 / 2) * w 0 + 2 * w 1 - w 2 := fun w ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [v₁]; ring
  have hin₂ : ∀ w : E₃, ⟪w, v₂⟫ = -(1 / 2) * w 0 - 2 * w 1 - w 2 := fun w ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [v₂]; ring
  by_cases hcase : 0 ≤ ⟪(x : E₃), v₁⟫
  · refine hhalf v₁ hv₁ fiveAtomPt4 (Or.inl rfl) hcase fun y hy hne ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · rw [hin₁, h10, h11, h12]; linarith
    · rw [hin₁, h20, h21, h22]; norm_num
    · rw [hin₁, h30, h31, h32]; linarith
    · exact absurd rfl hne
    · rw [hin₁, h50, h51, h52]; linarith
  · refine hhalf v₂ hv₂ fiveAtomPt5 (Or.inr rfl) (by rw [hin₁] at hcase; rw [hin₂]; linarith)
      fun y hy hne ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · rw [hin₂, h10, h11, h12]; linarith
    · rw [hin₂, h20, h21, h22]; norm_num
    · rw [hin₂, h30, h31, h32]; linarith
    · rw [hin₂, h40, h41, h42]; linarith
    · exact absurd rfl hne
private lemma fiveAtom_depth_eq_of_gnomonic_ciInf
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hxp : x ∈ spherePlus 3) (c : ℝ)
    (hlower : ∀ H : Set (EuclideanSpace ℝ (Fin 2)),
      Metric.IsGeneralizedHalfspace H → gnomonic 3 x ∈ H →
      c ≤ (gnomonicPosMeasure 3 fiveAtomMeasure).real H -
        (gnomonicNegMeasure 3 fiveAtomMeasure).real (interior H))
    (hex : ∃ H₀ : Set (EuclideanSpace ℝ (Fin 2)),
      Metric.IsGeneralizedHalfspace H₀ ∧ gnomonic 3 x ∈ H₀ ∧
      (gnomonicPosMeasure 3 fiveAtomMeasure).real H₀ -
        (gnomonicNegMeasure 3 fiveAtomMeasure).real (interior H₀) = c) :
    ProbabilityTheory.angularHalfspaceDepth fiveAtomMeasure x = 2 / 5 + c := by
  rw [angularHalfspaceDepth_eq_gnomonic_generalizedHalfspace 3 fiveAtomMeasure
    fiveAtomMeasure_sphereZero hxp, fiveAtomMeasure_real_sphereMinus]
  have : Nonempty {H : Set (EuclideanSpace ℝ (Fin 2)) //
      Metric.IsGeneralizedHalfspace H ∧ gnomonic 3 x ∈ H} :=
    ⟨⟨Set.univ, Metric.isGeneralizedHalfspace_iff.2 (Or.inr (Or.inl rfl)), Set.mem_univ _⟩⟩
  obtain ⟨H₀, hH₀_gen, hyH₀, hH₀_eq⟩ := hex
  rw [show (⨅ H : {H : Set (EuclideanSpace ℝ (Fin 2)) //
      Metric.IsGeneralizedHalfspace H ∧ gnomonic 3 x ∈ H},
      (gnomonicPosMeasure 3 fiveAtomMeasure).real H.1 -
        (gnomonicNegMeasure 3 fiveAtomMeasure).real (interior H.1)) = c from
    le_antisymm ((ciInf_le ⟨-1 / 5, Set.forall_mem_range.2 fun H ↦
      fiveAtom_generalizedHalfspace_diff_ge_neg_fifth H.2.1⟩ ⟨H₀, hH₀_gen, hyH₀⟩).trans_eq hH₀_eq)
      (le_ciInf fun H ↦ hlower H.1 H.2.1 H.2.2)]
/-- Every point on `fiveAtomArc` has angular halfspace depth `2 / 5` under `fiveAtomMeasure`. -/
theorem angularHalfspaceDepth_fiveAtomMeasure_of_mem_arc
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hx : x ∈ fiveAtomArc) :
    ProbabilityTheory.angularHalfspaceDepth fiveAtomMeasure x = 2 / 5 := by
  obtain ⟨hxp, hy⟩ := mem_fiveAtomArc_iff_gnomonic.1 hx
  rw [fiveAtom_depth_eq_of_gnomonic_ciInf hxp 0
    (fun _ hH hyH ↦ fiveAtom_generalizedHalfspace_diff_nonneg_of_mem_segment hy hH hyH)
    (exists_generalizedHalfspace_fiveAtom_diff_eq_zero hy), add_zero]
/-- Every point outside `fiveAtomArc` has angular halfspace depth `1 / 5` under `fiveAtomMeasure`.
-/
theorem angularHalfspaceDepth_fiveAtomMeasure_of_notMem_arc
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hx : x ∉ fiveAtomArc) :
    ProbabilityTheory.angularHalfspaceDepth fiveAtomMeasure x = 1 / 5 := by
  by_cases hxp : x ∈ spherePlus 3
  · have hy : ¬ ((gnomonic 3 x) 1 = 0 ∧ |(gnomonic 3 x) 0| ≤ 1) :=
      fun h ↦ hx (mem_fiveAtomArc_iff_gnomonic.2 ⟨hxp, h⟩)
    rw [fiveAtom_depth_eq_of_gnomonic_ciInf hxp (-1 / 5)
      (fun _ hH _ ↦ fiveAtom_generalizedHalfspace_diff_ge_neg_fifth hH)
      (exists_generalizedHalfspace_fiveAtom_diff_eq_neg_fifth hy)]; norm_num
  · exact le_antisymm (angularHalfspaceDepth_fiveAtomMeasure_le_fifth_of_notMem_spherePlus hxp)
      (fifth_le_angularHalfspaceDepth_fiveAtomMeasure x)
/-- The `2 / 5`-central region of `fiveAtomMeasure` equals the geodesic arc `fiveAtomArc`. -/
theorem angularHalfspaceRegion_fiveAtomMeasure_two_fifths :
    ProbabilityTheory.angularHalfspaceRegion fiveAtomMeasure (2 / 5) = fiveAtomArc := by
  ext x; rw [ProbabilityTheory.mem_angularHalfspaceRegion]; by_cases hx : x ∈ fiveAtomArc
  · simp [hx, angularHalfspaceDepth_fiveAtomMeasure_of_mem_arc hx]
  · simp only [hx, angularHalfspaceDepth_fiveAtomMeasure_of_notMem_arc hx, iff_false, not_le]
    norm_num
private lemma exists_off_arc_of_lt_inner_eLast {a : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hlt : t < a 2) : ∃ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      q ∉ fiveAtomArc ∧ t < ⟪(q : EuclideanSpace ℝ (Fin 3)), a⟫ := by
  let δ := a 2 - t; have hδ : 0 < δ := sub_pos.2 hlt
  let M := |a 1| + |a 2| + 1; have hM : 0 < M := by positivity
  let ε := min (1 / 2) (δ / (2 * M))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ (mul_pos two_pos hM))
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_bound : ε ≤ δ / (2 * M) := min_le_right _ _
  have h1_sub_nn : 0 ≤ 1 - ε ^ 2 := by nlinarith
  let q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨WithLp.toLp 2 ![0, ε, Real.sqrt (1 - ε ^ 2)], by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖(WithLp.toLp 2 ![0, ε, Real.sqrt (1 - ε ^ 2)] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
          1 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp [Real.sq_sqrt h1_sub_nn]
      nlinarith [norm_nonneg
        (WithLp.toLp 2 ![0, ε, Real.sqrt (1 - ε ^ 2)] : EuclideanSpace ℝ (Fin 3))]⟩
  refine ⟨q, fun hq ↦ by have hq1 := hq.1; simp [q] at hq1; linarith, ?_⟩
  have hsqrt_ge : 1 - ε ^ 2 ≤ Real.sqrt (1 - ε ^ 2) := by
    calc 1 - ε ^ 2 = Real.sqrt ((1 - ε ^ 2) ^ 2) := (Real.sqrt_sq h1_sub_nn).symm
      _ ≤ Real.sqrt (1 - ε ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  rw [show ⟪(q : EuclideanSpace ℝ (Fin 3)), a⟫ = ε * a 1 + Real.sqrt (1 - ε ^ 2) * a 2 by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [q, mul_comm]]
  have hmul_bound : ε * M ≤ δ / 2 := by
    rw [le_div_iff₀ (mul_pos two_pos hM)] at hε_le_bound; linarith
  have h1 : ε * (-|a 1|) ≤ ε * a 1 := mul_le_mul_of_nonneg_left (abs_le.1 le_rfl).1 hε_pos.le
  have h2 : a 2 - ε ^ 2 * |a 2| ≤ Real.sqrt (1 - ε ^ 2) * a 2 := by
    by_cases ha2_nn : 0 ≤ a 2
    · rw [abs_of_nonneg ha2_nn]; have := mul_le_mul_of_nonneg_right hsqrt_ge ha2_nn; linarith
    · push Not at ha2_nn
      have hsqrt_le : Real.sqrt (1 - ε ^ 2) ≤ 1 := by
        calc Real.sqrt (1 - ε ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
          _ = 1 := Real.sqrt_one
      nlinarith [mul_le_mul_of_nonpos_right hsqrt_le ha2_nn.le,
        mul_nonneg (sq_nonneg ε) (abs_nonneg (a 2))]
  have h4 : ε ^ 2 * |a 2| ≤ ε * |a 2| := mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
  dsimp only [M, δ] at hmul_bound; linarith
/-- The geodesic arc `fiveAtomArc` is neither a closed nor an open spherical cap. -/
theorem not_isSphericalCap_fiveAtomArc : ¬ IsSphericalCap fiveAtomArc := by
  intro hcap; rcases isSphericalCap_iff.1 hcap with hclosed | ⟨a, t, heq⟩
  · obtain ⟨a, t, heq⟩ := isClosedSphericalCap_iff.1 hclosed
    have hm1 := Metric.mem_closedSphericalCap.1 (heq ▸ fiveAtomPt1_mem_fiveAtomArc)
    have hm2 := Metric.mem_closedSphericalCap.1 (heq ▸ fiveAtomPt2_mem_fiveAtomArc)
    have hm3 := Metric.mem_closedSphericalCap.1 (heq ▸ fiveAtomPt3_mem_fiveAtomArc)
    rw [PiLp.inner_apply, Fin.sum_univ_three] at hm1 hm2 hm3
    obtain ⟨h10, h11, h12⟩ := coe_fiveAtomPt1_coords
    obtain ⟨h20, h21, h22⟩ := coe_fiveAtomPt2_coords
    obtain ⟨h30, h31, h32⟩ := coe_fiveAtomPt3_coords
    simp only [h10, h11, h12, h20, h21, h22, h30, h31, h32, mul_zero, add_zero, zero_add,
      mul_one, RCLike.inner_apply, RCLike.conj_to_real] at hm1 hm2 hm3
    have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
    have hsqrt2_gt_one : 1 < Real.sqrt 2 :=
      (Real.sqrt_one.symm : (1 : ℝ) = Real.sqrt 1).trans_lt
        (Real.sqrt_lt_sqrt zero_le_one one_lt_two)
    have ha2_ge : Real.sqrt 2 * t ≤ a 2 := by
      have hsum : 2 * t ≤ a 2 * (1 / Real.sqrt 2) + a 2 * (1 / Real.sqrt 2) := by
        have : a 0 * (-1 / Real.sqrt 2) + a 0 * (1 / Real.sqrt 2) = 0 := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum hsqrt2.le
      have : Real.sqrt 2 * (a 2 * (1 / Real.sqrt 2) + a 2 * (1 / Real.sqrt 2)) = 2 * a 2 := by
        field_simp; ring
      linarith
    rcases le_or_gt t 0 with ht_le | ht_pos
    · let q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
      have hq_not : q ∉ fiveAtomArc := fun h ↦ by have h1 := h.1; simp [q] at h1
      have hnq_not : -q ∉ fiveAtomArc := fun h ↦ by have h1 := h.1; simp [q, coe_neg_sphere] at h1
      have hsum_q : ⟪(q : EuclideanSpace ℝ (Fin 3)), a⟫ +
          ⟪((-q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
            EuclideanSpace ℝ (Fin 3)), a⟫ = 0 := by simp [coe_neg_sphere]
      rcases le_or_gt t ⟪(q : EuclideanSpace ℝ (Fin 3)), a⟫ with hq_in | hq_out
      · exact hq_not (heq ▸ Metric.mem_closedSphericalCap.2 hq_in)
      · exact hnq_not (heq ▸ Metric.mem_closedSphericalCap.2 (by linarith))
    · obtain ⟨q, hq_not, hq_in⟩ := exists_off_arc_of_lt_inner_eLast (by nlinarith : t < a 2)
      exact hq_not (heq ▸ Metric.mem_closedSphericalCap.2 hq_in.le)
  · have hm2 := Metric.mem_openSphericalCap.1 (heq ▸ fiveAtomPt2_mem_fiveAtomArc)
    rw [PiLp.inner_apply, Fin.sum_univ_three] at hm2
    obtain ⟨h20, h21, h22⟩ := coe_fiveAtomPt2_coords
    simp only [h20, h21, h22, mul_zero, add_zero, zero_add, mul_one, RCLike.inner_apply,
      RCLike.conj_to_real] at hm2
    obtain ⟨q, hq_not, hq_in⟩ := exists_off_arc_of_lt_inner_eLast hm2
    exact hq_not (heq ▸ Metric.mem_openSphericalCap.2 hq_in)
/-- Strong non-rigidity `(D₇)` holds for angular halfspace depth in `d = 3`, witnessed by
`fiveAtomMeasure` at level `α = 2 / 5`. -/
theorem angularHalfspaceDepth_satisfiesStrongNonRigidity_euclideanFinThree :
    SatisfiesStrongNonRigidity
      (ProbabilityTheory.angularHalfspaceDepth (E := EuclideanSpace ℝ (Fin 3))) := by
  rw [satisfiesStrongNonRigidity_iff]
  refine ⟨fiveAtomMeasure, isProbabilityMeasure_fiveAtomMeasure, 2 / 5, by norm_num, ?_⟩
  change ¬ IsSphericalCap (ProbabilityTheory.angularHalfspaceRegion fiveAtomMeasure (2 / 5))
  rw [angularHalfspaceRegion_fiveAtomMeasure_two_fifths]; exact not_isSphericalCap_fiveAtomArc
/-- Closed-cap non-rigidity `(D₇)` holds for angular halfspace depth in `d = 3`. -/
theorem angularHalfspaceDepth_satisfiesNonRigidity_euclideanFinThree :
    SatisfiesNonRigidity
      (ProbabilityTheory.angularHalfspaceDepth (E := EuclideanSpace ℝ (Fin 3))) :=
  angularHalfspaceDepth_satisfiesStrongNonRigidity_euclideanFinThree.satisfiesNonRigidity
/-- For `u = e_1`, the open complementary hemisphere `Metric.openHemisphere (-u)` has
`fiveAtomMeasure`-mass `1 / 5 < 2 / 5`. -/
theorem fiveAtomMeasure_real_openHemisphere_neg_eOne :
    let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    fiveAtomMeasure.real (Metric.openHemisphere (-(u : EuclideanSpace ℝ (Fin 3)))) = 1 / 5 := by
  intro u; rw [fiveAtomMeasure_real_apply (Metric.isOpen_openHemisphere _).measurableSet]
  obtain ⟨h10, _, _⟩ := coe_fiveAtomPt1_coords; obtain ⟨h20, _, _⟩ := coe_fiveAtomPt2_coords
  obtain ⟨h30, _, _⟩ := coe_fiveAtomPt3_coords; obtain ⟨h40, _, _⟩ := coe_fiveAtomPt4_coords
  obtain ⟨h50, _, _⟩ := coe_fiveAtomPt5_coords
  have hinv_sqrt : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one (Real.sqrt_pos.2 zero_lt_two)
  have hmem : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      y ∈ Metric.openHemisphere (-(u : EuclideanSpace ℝ (Fin 3))) ↔
        (y : EuclideanSpace ℝ (Fin 3)) 0 < 0 := fun y ↦ by
    rw [Metric.mem_openHemisphere, inner_neg_right, EuclideanSpace.inner_single_right,
      RCLike.conj_to_real, one_mul, neg_pos]
  rw [Set.indicator_of_mem ((hmem _).2 (by rw [h10, neg_div]; linarith)),
    Set.indicator_of_notMem (by rw [hmem, h20]; norm_num),
    Set.indicator_of_notMem (by rw [hmem, h30, not_lt]; linarith),
    Set.indicator_of_notMem (by rw [hmem, h40]; norm_num),
    Set.indicator_of_notMem (by rw [hmem, h50]; norm_num)]; norm_num
/-- Strict inclusion in Theorem 5: `fiveAtomPt1` lies in
`angularHalfspaceRegion fiveAtomMeasure (2 / 5)` but outside `Metric.closedHemisphere e_1`, whose
open complement has `fiveAtomMeasure`-mass `1 / 5 < 2 / 5`. -/
theorem not_angularHalfspaceRegion_subset_iInter_closedHemisphere_fiveAtomMeasure :
    ¬ (ProbabilityTheory.angularHalfspaceRegion fiveAtomMeasure (2 / 5) ⊆
      ⋂ u ∈ {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        fiveAtomMeasure.real (Metric.openHemisphere (-u : EuclideanSpace ℝ (Fin 3))) < 2 / 5},
        Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin 3))) := by
  intro hsub; let u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hmem_reg :
      fiveAtomPt1 ∈ ProbabilityTheory.angularHalfspaceRegion fiveAtomMeasure (2 / 5) := by
    rw [angularHalfspaceRegion_fiveAtomMeasure_two_fifths]; exact fiveAtomPt1_mem_fiveAtomArc
  have hu₀_lt : fiveAtomMeasure.real
      (Metric.openHemisphere (-(u₀ : EuclideanSpace ℝ (Fin 3)))) < 2 / 5 := by
    rw [fiveAtomMeasure_real_openHemisphere_neg_eOne]; norm_num
  have hmem_hem := Set.mem_iInter₂.1 (hsub hmem_reg) u₀ hu₀_lt
  rw [Metric.mem_closedHemisphere, EuclideanSpace.inner_single_right, RCLike.conj_to_real,
    one_mul, coe_fiveAtomPt1_coords.1, neg_div] at hmem_hem
  linarith [div_pos zero_lt_one (Real.sqrt_pos.2 zero_lt_two)]
end FiveAtomExample
end Papers.arxiv_2402_08285
