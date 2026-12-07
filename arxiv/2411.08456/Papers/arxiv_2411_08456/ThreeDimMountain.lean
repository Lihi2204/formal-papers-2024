module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-François Marckert, Ludovic Morin, "The
   Sylvester question in $\mathbb{R}^d$: convex sets with a flat floor", arXiv:2411.08456 (v2),
   https://arxiv.org/abs/2411.08456. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08456.ThreeDimMountainMeasures

/-!
# Universal Lower Bound for 3D Mountains (Theorem `theo:dfreghrtu`)

This module completes the formalization of Section 4.1 of Marckert and Morin,
*The Sylvester question in $\mathbb{R}^d$: convex sets with a flat floor* (`arXiv:2411.08456v2`,
`arkiv_version.tex:868-951`):

- The colored zone `coloredZone a h` of Figure `calc1`, its weight
  `coloredZoneWeight a h = a^3 * h / (3 * (1 - a))`, and the affine rescaling `rescaleMap a h`
  mapping `g2Measure.restrict (coloredZone a h)` to `coloredZoneWeight a h • g2Measure`.
- Exact chain recursion for `beta2 (n + 1)` by conditioning on the unique minimum-height point.
- Closed-form evaluation `beta2_eq_ySeq : ∀ n, beta2 n = ySeq n`.
- Theorem `theo:dfreghrtu` (`theo_3d_mountain_lower_bound`): for every valid 2D floor `F`, every
  unit mountain `M` with floor `F`, and all `n ≥ 0`, `ySeq n ≤ QFloor _ F M n`.
-/

namespace Papers.arxiv_2411_08456

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators RealInnerProductSpace Pointwise

public section

/-! ### Colored zone, affine rescaling `Φ`, and pushforward of `g2Measure` -/

/-- The colored zone of Figure `calc1` (`arkiv_version.tex:939-940`) determined by the lowest point
`(a, h) ∈ int(Δ_3)`: `{(x, y) : 0 < x, h < y, (1 - a) * y < (1 - x) * h}`. -/
def coloredZone (a h : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ h < p.2 ∧ (1 - a) * p.2 < (1 - p.1) * h}

theorem mem_coloredZone_iff (a h : ℝ) (p : ℝ × ℝ) :
    p ∈ coloredZone a h ↔ 0 < p.1 ∧ h < p.2 ∧ (1 - a) * p.2 < (1 - p.1) * h := by rfl

theorem isOpen_coloredZone (a h : ℝ) : IsOpen (coloredZone a h) := by
  have heq : coloredZone a h =
      {p : ℝ × ℝ | 0 < p.1} ∩ {p : ℝ × ℝ | h < p.2} ∩
        {p : ℝ × ℝ | (1 - a) * p.2 < (1 - p.1) * h} := by
    ext p; simp [mem_coloredZone_iff, and_assoc]
  rw [heq]
  exact ((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const continuous_snd)).inter
    (isOpen_lt (continuous_const.mul continuous_snd)
      ((continuous_const.sub continuous_fst).mul continuous_const))

theorem measurableSet_coloredZone (a h : ℝ) : MeasurableSet (coloredZone a h) :=
  (isOpen_coloredZone a h).measurableSet

/-- The affine rescaling `Φ(x, y) = (x / a, 3 * ((1 - a) / (a * h)) * (y - h))` mapping
`coloredZone a h` bijectively onto `openTriangle` (`arkiv_version.tex:945`). -/
noncomputable def rescaleMap (a h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 / a, 3 * ((1 - a) / (a * h)) * (p.2 - h))

/-- The weight `W(a, h) = a^3 * h / (3 * (1 - a))` of `coloredZone a h` under `g2Measure`
(`arkiv_version.tex:940`). -/
noncomputable def coloredZoneWeight (a h : ℝ) : ℝ :=
  a ^ 3 * h / (3 * (1 - a))

theorem rescaleMap_apply (a h : ℝ) (p : ℝ × ℝ) :
    rescaleMap a h p = (p.1 / a, 3 * ((1 - a) / (a * h)) * (p.2 - h)) := by rfl

theorem coloredZoneWeight_def (a h : ℝ) :
    coloredZoneWeight a h = a ^ 3 * h / (3 * (1 - a)) := by rfl

theorem continuous_rescaleMap (a h : ℝ) : Continuous (rescaleMap a h) :=
  (continuous_fst.div_const a).prodMk
    (continuous_const.mul (continuous_snd.sub continuous_const))

private theorem openTriangle_params {a h : ℝ} (hp : (a, h) ∈ openTriangle) :
    0 < a ∧ a < 1 ∧ 0 < 1 - a ∧ 0 < h ∧ h < 3 * (1 - a) := by
  rw [mem_openTriangle_iff] at hp
  exact ⟨hp.1, by linarith [hp.2.1, hp.2.2], by linarith [hp.2.1, hp.2.2], hp.2.1,
    by linarith [hp.2.2]⟩

theorem mem_coloredZone_iff_rescaleMap_mem_openTriangle {a h : ℝ}
    (hp : (a, h) ∈ openTriangle) (p : ℝ × ℝ) :
    p ∈ coloredZone a h ↔ rescaleMap a h p ∈ openTriangle := by
  obtain ⟨ha0, _, h1a, hh0, _⟩ := openTriangle_params hp
  have hah : 0 < a * h := mul_pos ha0 hh0
  have hc : 0 < 3 * ((1 - a) / (a * h)) := by positivity
  simp only [mem_coloredZone_iff, mem_openTriangle_iff, rescaleMap_apply]
  constructor
  · rintro ⟨hx0, hhy, hline⟩
    refine ⟨div_pos hx0 ha0, mul_pos hc (sub_pos.mpr hhy), ?_⟩
    have h1 : 1 - 3 * ((1 - a) / (a * h)) * (p.2 - h) / 3 = (h - (1 - a) * p.2) / (a * h) := by
      field_simp [ne_of_gt ha0, ne_of_gt hh0]
      ring
    rw [h1, div_lt_div_iff₀ ha0 hah]
    nlinarith
  · rintro ⟨hx0, hy0, htri⟩
    have hx : 0 < p.1 := by
      have := (div_pos_iff_of_pos_right ha0).mp hx0
      exact this
    have hhy : h < p.2 := by
      have : 0 < p.2 - h := (mul_pos_iff_of_pos_left hc).mp hy0
      linarith
    refine ⟨hx, hhy, ?_⟩
    have h1 : 1 - 3 * ((1 - a) / (a * h)) * (p.2 - h) / 3 = (h - (1 - a) * p.2) / (a * h) := by
      field_simp [ne_of_gt ha0, ne_of_gt hh0]
      ring
    rw [h1, div_lt_div_iff₀ ha0 hah] at htri
    nlinarith

theorem coloredZone_subset_openTriangle {a h : ℝ} (hp : (a, h) ∈ openTriangle) :
    coloredZone a h ⊆ openTriangle := by
  obtain ⟨ha0, _, h1a, hh0, hh3⟩ := openTriangle_params hp
  intro p hpz
  rw [mem_coloredZone_iff] at hpz
  rw [mem_openTriangle_iff]
  refine ⟨hpz.1, lt_trans hh0 hpz.2.1, ?_⟩
  have h1 : (1 - a) * p.2 < (1 - p.1) * h := hpz.2.2
  have h2 : (1 - p.1) * h < (1 - p.1) * (3 * (1 - a)) := by
    have h1x : 0 < 1 - p.1 := by
      have : 0 < (1 - a) * p.2 := mul_pos h1a (lt_trans hh0 hpz.2.1)
      have : 0 < (1 - p.1) * h := lt_trans this h1
      exact (mul_pos_iff_of_pos_right hh0).mp this
    exact mul_lt_mul_of_pos_left hh3 h1x
  nlinarith

private theorem lintegral_comp_mul_pos {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : ℝ, f (c * x) ∂volume = ENNReal.ofReal c⁻¹ * ∫⁻ x : ℝ, f x ∂volume := by
  have hmeas : Measurable (fun x : ℝ => c * x) := measurable_const_mul c
  have hmap : Measure.map (fun x : ℝ => c * x) volume = ENNReal.ofReal c⁻¹ • volume := by
    ext s hs
    rw [Measure.map_apply hmeas hs, smul_apply, smul_eq_mul]
    have hpre : (fun x : ℝ => c * x) ⁻¹' s = c⁻¹ • s := by
      ext x
      simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc.ne'),
        inv_inv, smul_eq_mul]
    rw [hpre, Measure.addHaar_smul, Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr hc)]
  rw [← lintegral_map hf hmeas, hmap, lintegral_smul_measure, smul_eq_mul]

/-- Pushforward of `g2Measure.restrict (coloredZone a h)` under `rescaleMap a h` equals
`ENNReal.ofReal (coloredZoneWeight a h) • g2Measure`. -/
theorem map_rescaleMap_g2Measure_restrict_coloredZone {a h : ℝ} (hp : (a, h) ∈ openTriangle) :
    Measure.map (rescaleMap a h) (g2Measure.restrict (coloredZone a h)) =
      ENNReal.ofReal (coloredZoneWeight a h) • g2Measure := by
  obtain ⟨ha0, _, h1a, hh0, _⟩ := openTriangle_params hp
  set c : ℝ := 3 * ((1 - a) / (a * h))
  have hc_pos : 0 < c := by positivity
  have hmeas_res : Measurable (rescaleMap a h) := (continuous_rescaleMap a h).measurable
  ext s hs
  rw [Measure.map_apply hmeas_res hs, Measure.restrict_apply (hmeas_res hs),
    smul_apply, smul_eq_mul, g2Measure_def,
    withDensity_apply _ ((hmeas_res hs).inter (measurableSet_coloredZone a h)),
    withDensity_apply _ hs]
  have hs_open : ∫⁻ q in s, g2Density q ∂volume =
      ∫⁻ q in s ∩ openTriangle, g2Density q ∂volume := by
    have hdiff : ∫⁻ q in s \ openTriangle, g2Density q ∂volume = 0 := by
      have h1 : g2Measure (s \ openTriangle) = 0 :=
        measure_mono_null (fun _ hx => hx.2) g2Measure_compl_openTriangle
      rw [g2Measure_def, withDensity_apply _ (hs.diff measurableSet_openTriangle)] at h1
      exact h1
    have hunion : s = (s ∩ openTriangle) ∪ (s \ openTriangle) := (Set.inter_union_sdiff s _).symm
    conv_lhs => rw [hunion]
    rw [lintegral_union (hs.diff measurableSet_openTriangle)
        (disjoint_sdiff_self_right.mono_left Set.inter_subset_right),
      hdiff, add_zero]
  rw [hs_open, ← lintegral_indicator ((hmeas_res hs).inter (measurableSet_coloredZone a h)),
    ← lintegral_indicator (hs.inter measurableSet_openTriangle)]
  set T : Set (ℝ × ℝ) := s ∩ openTriangle
  have hT_meas : MeasurableSet T := hs.inter measurableSet_openTriangle
  let F : ℝ × ℝ → ℝ≥0∞ := T.indicator (fun q => ENNReal.ofReal (2 * q.1))
  have hF_meas : Measurable F :=
    (ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul measurable_fst)).indicator
      hT_meas
  have hEq_lhs : ∀ p : ℝ × ℝ,
      (rescaleMap a h ⁻¹' s ∩ coloredZone a h).indicator g2Density p =
        ENNReal.ofReal a * F (rescaleMap a h p) := by
    intro p
    have hmem_iff : p ∈ rescaleMap a h ⁻¹' s ∩ coloredZone a h ↔ rescaleMap a h p ∈ T := by
      simp only [Set.mem_inter_iff, Set.mem_preimage, T,
        mem_coloredZone_iff_rescaleMap_mem_openTriangle hp]
    by_cases hmem : rescaleMap a h p ∈ T
    · have hp_in : p ∈ rescaleMap a h ⁻¹' s ∩ coloredZone a h := hmem_iff.mpr hmem
      have hp_tri : p ∈ mountainTriangle :=
        openTriangle_subset_mountainTriangle (coloredZone_subset_openTriangle hp hp_in.2)
      rw [Set.indicator_of_mem hp_in, g2Density_apply, Set.indicator_of_mem hp_tri]
      dsimp only [F]
      rw [Set.indicator_of_mem hmem, rescaleMap_apply, ← ENNReal.ofReal_mul ha0.le]
      congr 1
      field_simp [ne_of_gt ha0]
    · have hp_not : p ∉ rescaleMap a h ⁻¹' s ∩ coloredZone a h := fun h => hmem (hmem_iff.mp h)
      rw [Set.indicator_of_notMem hp_not]
      dsimp only [F]
      rw [Set.indicator_of_notMem hmem, mul_zero]
  have hEq_rhs : ∀ q : ℝ × ℝ, T.indicator g2Density q = F q := by
    intro q
    by_cases hq : q ∈ T
    · rw [Set.indicator_of_mem hq, g2Density_apply,
        Set.indicator_of_mem (openTriangle_subset_mountainTriangle hq.2)]
      dsimp only [F]
      rw [Set.indicator_of_mem hq]
    · rw [Set.indicator_of_notMem hq]
      dsimp only [F]
      rw [Set.indicator_of_notMem hq]
  simp_rw [hEq_lhs, hEq_rhs]
  rw [lintegral_const_mul (ENNReal.ofReal a) (f := fun p => F (rescaleMap a h p))
      (hF_meas.comp hmeas_res),
    Measure.volume_eq_prod,
    lintegral_prod (f := fun p => F (rescaleMap a h p)) (hF_meas.comp hmeas_res).aemeasurable,
    lintegral_prod _ hF_meas.aemeasurable]
  have hinner : ∀ x : ℝ,
      ∫⁻ y : ℝ, F (rescaleMap a h (x, y)) ∂volume =
        ENNReal.ofReal c⁻¹ * ∫⁻ y' : ℝ, F (x / a, y') ∂volume := by
    intro x
    have hfun : (fun y : ℝ => F (rescaleMap a h (x, y))) = fun y => F (x / a, c * (y - h)) := rfl
    rw [hfun, lintegral_sub_right_eq_self (fun y => F (x / a, c * y)) h,
      lintegral_comp_mul_pos hc_pos (f := fun y => F (x / a, y))
        (hF_meas.comp (measurable_const.prodMk measurable_id))]
  simp_rw [hinner]
  rw [lintegral_const_mul (ENNReal.ofReal c⁻¹) (f := fun x => ∫⁻ y' : ℝ, F (x / a, y') ∂volume)
    (Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => F (p.1 / a, p.2))
      (hF_meas.comp ((measurable_fst.div_const a).prodMk measurable_snd)))]
  have houter : ∫⁻ x : ℝ, (∫⁻ y' : ℝ, F (x / a, y') ∂volume) ∂volume =
      ENNReal.ofReal a * ∫⁻ x' : ℝ, (∫⁻ y' : ℝ, F (x', y') ∂volume) ∂volume := by
    have hfun : (fun x : ℝ => ∫⁻ y' : ℝ, F (x / a, y') ∂volume) =
        fun x => ∫⁻ y' : ℝ, F (a⁻¹ * x, y') ∂volume := by
      ext x; simp [div_eq_inv_mul]
    rw [hfun,
      lintegral_comp_mul_pos (inv_pos.mpr ha0) (Measurable.lintegral_prod_right' hF_meas),
      inv_inv]
  rw [houter, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul ha0.le,
    ← ENNReal.ofReal_mul (mul_nonneg ha0.le (inv_nonneg.mpr hc_pos.le))]
  congr 2
  rw [coloredZoneWeight_def]
  dsimp only [c]
  field_simp [ne_of_gt ha0, ne_of_gt h1a, ne_of_gt hh0]

/-! ### Scaling of product measures and chain decomposition -/

private theorem measure_pi_const_smul {α : Type*} [MeasurableSpace α]
    (n : ℕ) (c : ℝ≥0∞) (hc : c ≠ ∞) (μ : Measure α) [IsFiniteMeasure μ] :
    Measure.pi (fun _ : Fin n => c • μ) = (c ^ n) • Measure.pi (fun _ : Fin n => μ) := by
  have : ∀ _ : Fin n, IsFiniteMeasure (c • μ) := fun _ =>
    ⟨by simp [ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ _)]⟩
  apply Measure.pi_eq
  intro s _
  simp only [smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Event that `p : Fin (n + 1) → ℝ × ℝ` forms a valid 2D chain whose unique lowest-height point
is at index `k`. -/
private def IsValid2DChainMinAt {n : ℕ} (k : Fin (n + 1)) (p : Fin (n + 1) → ℝ × ℝ) : Prop :=
  IsValid2DChain p ∧ ∀ j : Fin (n + 1), j ≠ k → (p k).2 < (p j).2

private theorem isOpen_isValid2DChainMinAt {n : ℕ} (k : Fin (n + 1)) :
    IsOpen {p : Fin (n + 1) → ℝ × ℝ | IsValid2DChainMinAt k p} := by
  have heq : {p : Fin (n + 1) → ℝ × ℝ | IsValid2DChainMinAt k p} =
      {p | IsValid2DChain p} ∩
        ⋂ j : Fin (n + 1), ⋂ (_ : j ≠ k), {p | (p k).2 < (p j).2} := by
    ext p; simp [IsValid2DChainMinAt]
  rw [heq]
  exact (isOpen_isValid2DChain (n + 1)).inter
    (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (continuous_snd.comp (continuous_apply k))
        (continuous_snd.comp (continuous_apply j)))

private theorem isValid2DChain_iff_exists_minAt {n : ℕ} (p : Fin (n + 1) → ℝ × ℝ) :
    IsValid2DChain p ↔ ∃ k : Fin (n + 1), IsValid2DChainMinAt k p := by
  constructor
  · intro hp
    rcases (isValid2DChain_def p).mp hp with ⟨σ, h1, h2, h3, h4⟩
    refine ⟨σ 0, hp, fun j hj => ?_⟩
    have hpos : (0 : Fin (n + 1)) < σ.symm j := by
      by_contra hle
      have h0 : σ.symm j = 0 := Fin.ext (Nat.le_zero.mp (not_lt.mp hle))
      exact hj (by simpa [h0] using (σ.apply_symm_apply j).symm)
    simpa [σ.apply_symm_apply j] using h2 hpos
  · rintro ⟨_, hp, _⟩; exact hp

private theorem pairwise_disjoint_isValid2DChainMinAt (n : ℕ) :
    Pairwise (Function.onFun Disjoint fun k : Fin (n + 1) =>
      {p : Fin (n + 1) → ℝ × ℝ | IsValid2DChainMinAt k p}) := by
  intro k₁ k₂ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  have h1 : (p k₁).2 < (p k₂).2 := hp₁.2 k₂ hne.symm
  have h2 : (p k₂).2 < (p k₁).2 := hp₂.2 k₁ hne
  linarith

private theorem isValid2DChain_comp_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (p : Fin n → ℝ × ℝ) :
    IsValid2DChain (p ∘ e) ↔ IsValid2DChain p := by
  simp only [isValid2DChain_def]
  constructor
  · rintro ⟨σ, h1, h2, h3, h4⟩
    exact ⟨σ.trans e, h1, h2, h3, h4⟩
  · rintro ⟨σ, h1, h2, h3, h4⟩
    exact ⟨σ.trans e.symm, by simpa using h1, by simpa using h2, by simpa using h3,
      by simpa using h4⟩

private theorem measure_isValid2DChain_eq_mul_minAt_zero (n : ℕ) :
    (Measure.pi (fun _ : Fin (n + 1) => g2Measure)) {p | IsValid2DChain p} =
      ((n + 1 : ℕ) : ℝ≥0∞) *
        (Measure.pi (fun _ : Fin (n + 1) => g2Measure)) {p | IsValid2DChainMinAt 0 p} := by
  have := isProbabilityMeasure_g2Measure
  have hunion : {p : Fin (n + 1) → ℝ × ℝ | IsValid2DChain p} =
      ⋃ k : Fin (n + 1), {p | IsValid2DChainMinAt k p} := by
    ext p; simp [isValid2DChain_iff_exists_minAt]
  rw [hunion, measure_iUnion (pairwise_disjoint_isValid2DChainMinAt n)
    (fun k => (isOpen_isValid2DChainMinAt k).measurableSet)]
  have hsymm : ∀ k : Fin (n + 1),
      (Measure.pi (fun _ : Fin (n + 1) => g2Measure)) {p | IsValid2DChainMinAt k p} =
        (Measure.pi (fun _ : Fin (n + 1) => g2Measure)) {p | IsValid2DChainMinAt 0 p} := by
    intro k
    let e : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin (n + 1) => g2Measure) e
    let Φ := MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) => ℝ × ℝ) e
    have hpre : Φ ⁻¹' {p | IsValid2DChainMinAt k p} = {p | IsValid2DChainMinAt 0 p} := by
      ext p
      have hΦp : Φ p = p ∘ e.symm := by
        funext i
        have h := Equiv.piCongrLeft_apply (fun _ : Fin (n + 1) => ℝ × ℝ) e p i
        simpa [Φ, MeasurableEquiv.piCongrLeft] using h
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, IsValid2DChainMinAt, hΦp,
        isValid2DChain_comp_perm, Function.comp_apply]
      have hek : e.symm k = 0 := by simp [e]
      rw [hek]
      constructor
      · rintro ⟨hp, hmin⟩
        refine ⟨hp, fun j hj => ?_⟩
        have hne : e j ≠ k := by
          intro heq
          have := congrArg e.symm heq
          rw [Equiv.symm_apply_apply, hek] at this
          exact hj this
        simpa [e] using hmin (e j) hne
      · rintro ⟨hp, hmin⟩
        refine ⟨hp, fun j hj => ?_⟩
        have hne : e.symm j ≠ 0 := by
          intro heq
          have := congrArg e heq
          rw [Equiv.apply_symm_apply] at this
          simp only [e, Equiv.swap_apply_left] at this
          exact hj this
        exact hmin (e.symm j) hne
    rw [← hpre, ← Φ.measurableEmbedding.map_apply, hmp.map_eq]
  simp_rw [hsymm]
  simp

/-- Exact recursive characterization of a valid `(n + 1)`-chain with minimum height at index `0`:
all remaining `n` points lie in `coloredZone p0.1 p0.2` and their rescaled images form a valid
`n`-chain. -/
private theorem isValid2DChainMinAt_zero_iff {n : ℕ} {p0 : ℝ × ℝ}
    (hp0 : p0 ∈ openTriangle) {q : Fin n → ℝ × ℝ} :
    IsValid2DChainMinAt 0 (Fin.cons p0 q) ↔
      (∀ j : Fin n, q j ∈ coloredZone p0.1 p0.2) ∧
        IsValid2DChain (fun j : Fin n => rescaleMap p0.1 p0.2 (q j)) := by
  obtain ⟨ha0, ha1, h1a, hh0, _⟩ := openTriangle_params hp0
  set a₀ := p0.1
  set h₀ := p0.2
  set c : ℝ := 3 * ((1 - a₀) / (a₀ * h₀))
  have hc_pos : 0 < c := by positivity
  simp only [IsValid2DChainMinAt, isValid2DChain_def]
  constructor
  · rintro ⟨⟨σ, hbounds, hHmono, hAanti, hslope⟩, hmin0⟩
    have hσ0 : σ 0 = 0 := by
      by_contra hne
      have h1 : h₀ < ((Fin.cons p0 q : Fin (n + 1) → ℝ × ℝ) (σ 0)).2 := hmin0 (σ 0) hne
      have hpos : (0 : Fin (n + 1)) < σ.symm 0 := by
        by_contra hle
        have h0 : σ.symm 0 = 0 := Fin.ext (Nat.le_zero.mp (not_lt.mp hle))
        exact hne (by simpa [h0] using σ.apply_symm_apply 0)
      have h2 : ((Fin.cons p0 q : Fin (n + 1) → ℝ × ℝ) (σ 0)).2 <
          ((Fin.cons p0 q : Fin (n + 1) → ℝ × ℝ) (σ (σ.symm 0))).2 := hHmono hpos
      rw [σ.apply_symm_apply] at h2
      simp only [Fin.cons_zero] at h2
      linarith
    have hσ_ne0 : ∀ j : Fin n, σ j.succ ≠ 0 := fun j h =>
      Fin.succ_ne_zero j (σ.injective (h.trans hσ0.symm))
    have hσsymm_ne0 : ∀ j : Fin n, σ.symm j.succ ≠ 0 := fun j h => by
      have := congrArg σ h
      rw [σ.apply_symm_apply, hσ0] at this
      exact Fin.succ_ne_zero j this
    let τ : Equiv.Perm (Fin n) :=
      { toFun := fun j => (σ j.succ).pred (hσ_ne0 j)
        invFun := fun j => (σ.symm j.succ).pred (hσsymm_ne0 j)
        left_inv := fun j => by
          apply Fin.succ_injective
          simp [Fin.succ_pred]
        right_inv := fun j => by
          apply Fin.succ_injective
          simp [Fin.succ_pred] }
    have hστ : ∀ j : Fin n, σ j.succ = (τ j).succ := fun j =>
      (Fin.succ_pred (σ j.succ) (hσ_ne0 j)).symm
    have hq_eq : ∀ j : Fin n, (Fin.cons p0 q : Fin (n + 1) → ℝ × ℝ) (σ j.succ) = q (τ j) :=
      fun j => by rw [hστ j, Fin.cons_succ]
    have hzone_sorted : ∀ m : Fin n, q (τ m) ∈ coloredZone a₀ h₀ := by
      have hsecant : ∀ (k : ℕ) (hk : k < n),
          (1 - a₀) * ((q (τ ⟨k, hk⟩)).2 - h₀) < (a₀ - (q (τ ⟨k, hk⟩)).1) * h₀ := by
        intro k
        induction k with
        | zero =>
          intro hk
          have hsl := hslope 0 (by simp; omega)
          have h00 : (0 : Fin (n + 1)).1 = 0 := rfl
          simp only [ite_eq_left h00] at hsl
          have h0eq : (Fin.cons p0 q : Fin (n + 1) → ℝ × ℝ) (σ 0) = p0 := by
            rw [hσ0, Fin.cons_zero]
          have h1eq : (Fin.cons p0 q : Fin (n + 1) → ℝ × ℝ)
              (σ ⟨(0 : Fin (n + 1)).1 + 1, by simp; omega⟩) = q (τ ⟨0, hk⟩) := by
            have : (⟨(0 : Fin (n + 1)).1 + 1, by simp; omega⟩ : Fin (n + 1)) =
                (⟨0, hk⟩ : Fin n).succ := Fin.ext rfl
            rw [this, hq_eq]
          rw [h0eq, h1eq, sub_zero] at hsl
          exact hsl
        | succ k ih =>
          intro hk
          have hk' : k < n := by omega
          have hprev := ih hk'
          have hstep : (1 - a₀) * ((q (τ ⟨k + 1, hk⟩)).2 - (q (τ ⟨k, hk'⟩)).2) <
              ((q (τ ⟨k, hk'⟩)).1 - (q (τ ⟨k + 1, hk⟩)).1) * h₀ := by
            let P : Fin (n + 1) → ℝ × ℝ := fun i => (Fin.cons p0 q : Fin (n + 1) → ℝ × ℝ) (σ i)
            have hsl_all : ∀ (m : ℕ) (hm : m + 1 < n),
                ((P ⟨m, by omega⟩).1 - (P ⟨m + 1, by omega⟩).1) *
                  ((P ⟨m + 2, by omega⟩).2 - (P ⟨m + 1, by omega⟩).2) <
                ((P ⟨m + 1, by omega⟩).1 - (P ⟨m + 2, by omega⟩).1) *
                  ((P ⟨m + 1, by omega⟩).2 - (P ⟨m, by omega⟩).2) := by
              intro m hm
              have hsl := hslope ⟨m + 1, by omega⟩ (by simp; omega)
              have hne : (⟨m + 1, by omega⟩ : Fin (n + 1)).1 ≠ 0 := by simp
              simp only [ite_eq_right hne] at hsl
              simpa [P, show (m + 1) - 1 = m by omega] using hsl
            have hslope_ge : ∀ (m : ℕ) (hm : m < n),
                (1 - a₀) * ((P ⟨m + 1, by omega⟩).2 - (P ⟨m, by omega⟩).2) <
                  ((P ⟨m, by omega⟩).1 - (P ⟨m + 1, by omega⟩).1) * h₀ := by
              intro m
              induction m with
              | zero =>
                intro hm
                have hsl := hslope 0 (by simp; omega)
                have h00 : (0 : Fin (n + 1)).1 = 0 := rfl
                simp only [ite_eq_left h00] at hsl
                have h0eq : P 0 = p0 := by simp [P, hσ0]
                change (1 - a₀) * ((P ⟨1, by omega⟩).2 - (P ⟨0, by omega⟩).2) <
                  ((P ⟨0, by omega⟩).1 - (P ⟨1, by omega⟩).1) * h₀
                rw [show (⟨0, by omega⟩ : Fin (n + 1)) = 0 from Fin.ext rfl, h0eq]
                simpa [P, h0eq, sub_zero] using hsl
              | succ m ihm =>
                intro hm
                have hprev_m := ihm (by omega)
                have hcur := hsl_all m (by omega)
                have hd1 : 0 < (P ⟨m + 1, by omega⟩).2 - (P ⟨m, by omega⟩).2 :=
                  sub_pos.mpr (hHmono (by rw [Fin.lt_def]; simp))
                have hd2 : 0 < (P ⟨m + 2, by omega⟩).2 - (P ⟨m + 1, by omega⟩).2 :=
                  sub_pos.mpr (hHmono (by rw [Fin.lt_def]; simp))
                have h1 : (1 - a₀) / h₀ <
                    ((P ⟨m, by omega⟩).1 - (P ⟨m + 1, by omega⟩).1) /
                      ((P ⟨m + 1, by omega⟩).2 - (P ⟨m, by omega⟩).2) := by
                  rw [div_lt_div_iff₀ hh0 hd1]; exact hprev_m
                have h2 : ((P ⟨m, by omega⟩).1 - (P ⟨m + 1, by omega⟩).1) /
                      ((P ⟨m + 1, by omega⟩).2 - (P ⟨m, by omega⟩).2) <
                    ((P ⟨m + 1, by omega⟩).1 - (P ⟨m + 2, by omega⟩).1) /
                      ((P ⟨m + 2, by omega⟩).2 - (P ⟨m + 1, by omega⟩).2) := by
                  rw [div_lt_div_iff₀ hd1 hd2]; exact hcur
                exact (div_lt_div_iff₀ hh0 hd2).mp (lt_trans h1 h2)
            have hstep' := hslope_ge (k + 1) hk
            have heq1 : P ⟨k + 1, by omega⟩ = q (τ ⟨k, hk'⟩) := by
              have : (⟨k + 1, by omega⟩ : Fin (n + 1)) = (⟨k, hk'⟩ : Fin n).succ := Fin.ext rfl
              change (Fin.cons p0 q : Fin (n + 1) → ℝ × ℝ) (σ ⟨k + 1, by omega⟩) = q (τ ⟨k, hk'⟩)
              rw [this, hq_eq]
            have heq2 : P ⟨k + 2, by omega⟩ = q (τ ⟨k + 1, hk⟩) := by
              have : (⟨k + 2, by omega⟩ : Fin (n + 1)) = (⟨k + 1, hk⟩ : Fin n).succ := Fin.ext rfl
              change (Fin.cons p0 q : Fin (n + 1) → ℝ × ℝ) (σ ⟨k + 2, by omega⟩) = q (τ ⟨k + 1, hk⟩)
              rw [this, hq_eq]
            rw [heq1, heq2] at hstep'
            exact hstep'
          linarith
      intro m
      rw [mem_coloredZone_iff]
      have hb := hbounds m.succ
      rw [hq_eq m] at hb
      have hht : h₀ < (q (τ m)).2 := by
        have := hHmono (Fin.succ_pos m)
        dsimp only at this
        rw [hσ0, Fin.cons_zero, hq_eq m] at this
        exact this
      have hsec := hsecant m.1 m.2
      exact ⟨hb.1, hht, by linarith⟩
    have hzone : ∀ j : Fin n, q j ∈ coloredZone a₀ h₀ := fun j => by
      simpa [τ.apply_symm_apply j] using hzone_sorted (τ.symm j)
    refine ⟨hzone, τ, ?_, ?_, ?_, ?_⟩
    · intro i
      have htri := (mem_coloredZone_iff_rescaleMap_mem_openTriangle hp0 (q (τ i))).mp (hzone (τ i))
      obtain ⟨hx0, hx1, _, hy0, _⟩ := openTriangle_params htri
      exact ⟨hx0, hx1, hy0⟩
    · intro i j hij
      simp only [rescaleMap_apply]
      have hlt := hHmono (Fin.succ_lt_succ_iff.mpr hij)
      dsimp only at hlt
      rw [hq_eq i, hq_eq j] at hlt
      exact mul_lt_mul_of_pos_left (sub_lt_sub_right hlt h₀) hc_pos
    · intro i j hij
      simp only [rescaleMap_apply]
      have hlt := hAanti i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
      rw [hq_eq i, hq_eq j] at hlt
      exact div_lt_div_of_pos_right hlt ha0
    · intro i hi
      have hsl := hslope i.succ (by simp [Fin.val_succ]; omega)
      have hne : i.succ.1 ≠ 0 := by simp
      simp only [ite_eq_right hne] at hsl
      have hfac : 0 < c / a₀ := div_pos hc_pos ha0
      by_cases hi0 : i.1 = 0
      · simp only [ite_eq_left hi0, rescaleMap_apply]
        have hprev_eq : (Fin.cons p0 q : Fin (n + 1) → ℝ × ℝ) (σ ⟨i.succ.1 - 1, by omega⟩) =
            p0 := by
          have : (⟨i.succ.1 - 1, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp [hi0])
          rw [this, hσ0, Fin.cons_zero]
        have hcur_eq : (Fin.cons p0 q : Fin (n + 1) → ℝ × ℝ) (σ i.succ) = q (τ i) := hq_eq i
        have hnxt_eq : (Fin.cons p0 q : Fin (n + 1) → ℝ × ℝ)
            (σ ⟨i.succ.1 + 1, by simp [Fin.val_succ]; omega⟩) = q (τ ⟨i.1 + 1, hi⟩) := by
          have : (⟨i.succ.1 + 1, by simp [Fin.val_succ]; omega⟩ : Fin (n + 1)) =
              (⟨i.1 + 1, hi⟩ : Fin n).succ := Fin.ext (by simp)
          rw [this, hq_eq]
        rw [hprev_eq, hcur_eq, hnxt_eq] at hsl
        have hL : (1 - (q (τ i)).1 / a₀) * (c * ((q (τ ⟨i.1 + 1, hi⟩)).2 - h₀) -
              c * ((q (τ i)).2 - h₀)) =
            (c / a₀) * ((a₀ - (q (τ i)).1) * ((q (τ ⟨i.1 + 1, hi⟩)).2 - (q (τ i)).2)) := by
          field_simp [ne_of_gt ha0]; ring
        have hR : ((q (τ i)).1 / a₀ - (q (τ ⟨i.1 + 1, hi⟩)).1 / a₀) *
              (c * ((q (τ i)).2 - h₀) - 0) =
            (c / a₀) * (((q (τ i)).1 - (q (τ ⟨i.1 + 1, hi⟩)).1) * ((q (τ i)).2 - h₀)) := by
          field_simp [ne_of_gt ha0]; ring
        rw [hL, hR]
        exact mul_lt_mul_of_pos_left hsl hfac
      · simp only [ite_eq_right hi0, rescaleMap_apply]
        have hprev_eq : (Fin.cons p0 q : Fin (n + 1) → ℝ × ℝ) (σ ⟨i.succ.1 - 1, by omega⟩) =
            q (τ ⟨i.1 - 1, by omega⟩) := by
          have : (⟨i.succ.1 - 1, by omega⟩ : Fin (n + 1)) = (⟨i.1 - 1, by omega⟩ : Fin n).succ :=
            Fin.ext (by simp; omega)
          rw [this, hq_eq]
        have hcur_eq : (Fin.cons p0 q : Fin (n + 1) → ℝ × ℝ) (σ i.succ) = q (τ i) := hq_eq i
        have hnxt_eq : (Fin.cons p0 q : Fin (n + 1) → ℝ × ℝ)
            (σ ⟨i.succ.1 + 1, by simp [Fin.val_succ]; omega⟩) = q (τ ⟨i.1 + 1, hi⟩) := by
          have : (⟨i.succ.1 + 1, by simp [Fin.val_succ]; omega⟩ : Fin (n + 1)) =
              (⟨i.1 + 1, hi⟩ : Fin n).succ := Fin.ext (by simp)
          rw [this, hq_eq]
        rw [hprev_eq, hcur_eq, hnxt_eq] at hsl
        have hL : ((q (τ ⟨i.1 - 1, by omega⟩)).1 / a₀ - (q (τ i)).1 / a₀) *
              (c * ((q (τ ⟨i.1 + 1, hi⟩)).2 - h₀) - c * ((q (τ i)).2 - h₀)) =
            (c / a₀) * (((q (τ ⟨i.1 - 1, by omega⟩)).1 - (q (τ i)).1) *
              ((q (τ ⟨i.1 + 1, hi⟩)).2 - (q (τ i)).2)) := by
          field_simp [ne_of_gt ha0]; ring
        have hR : ((q (τ i)).1 / a₀ - (q (τ ⟨i.1 + 1, hi⟩)).1 / a₀) *
              (c * ((q (τ i)).2 - h₀) - c * ((q (τ ⟨i.1 - 1, by omega⟩)).2 - h₀)) =
            (c / a₀) * (((q (τ i)).1 - (q (τ ⟨i.1 + 1, hi⟩)).1) *
              ((q (τ i)).2 - (q (τ ⟨i.1 - 1, by omega⟩)).2)) := by
          field_simp [ne_of_gt ha0]; ring
        rw [hL, hR]
        exact mul_lt_mul_of_pos_left hsl hfac
  · rintro ⟨hzone, τ, hbounds, hHmono, hAanti, hslope⟩
    let σ : Equiv.Perm (Fin (n + 1)) :=
      { toFun := Fin.cases 0 (fun j => (τ j).succ)
        invFun := Fin.cases 0 (fun j => (τ.symm j).succ)
        left_inv := fun i => by cases i using Fin.cases <;> simp
        right_inv := fun i => by cases i using Fin.cases <;> simp }
    have hσ0 : σ 0 = 0 := rfl
    have hσ_succ : ∀ j : Fin n, σ j.succ = (τ j).succ := fun _ => rfl
    have hq_eq : ∀ j : Fin n, (Fin.cons p0 q : Fin (n + 1) → ℝ × ℝ) (σ j.succ) = q (τ j) :=
      fun j => by rw [hσ_succ j, Fin.cons_succ]
    refine ⟨⟨σ, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨ha0, ha1, hh0⟩
      | succ j =>
        rw [hq_eq j]
        obtain ⟨hx0, hx1, _, hy0, _⟩ := openTriangle_params (coloredZone_subset_openTriangle hp0
          (hzone (τ j)))
        exact ⟨hx0, hx1, hy0⟩
    · intro i j hij
      dsimp only
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (lt_irrefl _ hij).elim
        | succ k =>
          rw [hσ0, Fin.cons_zero, hq_eq k]
          exact (hzone (τ k)).2.1
      | succ k₁ =>
        cases j using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ hij).elim
        | succ k₂ =>
          rw [hq_eq k₁, hq_eq k₂]
          have hlt := hHmono (Fin.succ_lt_succ_iff.mp hij)
          simp only [rescaleMap_apply] at hlt
          have := (mul_lt_mul_iff_right₀ hc_pos).mp hlt
          linarith
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (lt_irrefl _ hij).elim
        | succ k =>
          rw [hσ0, Fin.cons_zero, hq_eq k]
          have h1 := (hbounds k).2.1
          simp only [rescaleMap_apply] at h1
          exact (div_lt_one ha0).mp h1
      | succ k₁ =>
        cases j using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ hij).elim
        | succ k₂ =>
          rw [hq_eq k₁, hq_eq k₂]
          have hlt := hAanti k₁ k₂ (Fin.succ_lt_succ_iff.mp hij)
          simp only [rescaleMap_apply] at hlt
          exact (div_lt_div_iff_of_pos_right ha0).mp hlt
    · intro i hi
      cases i using Fin.cases with
      | zero =>
        have h00 : (0 : Fin (n + 1)).1 = 0 := rfl
        simp only [ite_eq_left h00, hσ0, Fin.cons_zero, sub_zero]
        have hnxt : (Fin.cons p0 q : Fin (n + 1) → ℝ × ℝ) (σ ⟨(0 : Fin (n + 1)).1 + 1, hi⟩) =
            q (τ ⟨0, by omega⟩) := by
          have : (⟨(0 : Fin (n + 1)).1 + 1, hi⟩ : Fin (n + 1)) = (⟨0, by omega⟩ : Fin n).succ :=
            Fin.ext rfl
          rw [this, hq_eq]
        rw [hnxt]
        have hz := (hzone (τ ⟨0, by omega⟩)).2.2
        linarith
      | succ k =>
        have hne : k.succ.1 ≠ 0 := by simp
        simp only [ite_eq_right hne]
        have hk_lt : k.1 + 1 < n := by simp at hi; omega
        have hsl := hslope k hk_lt
        have hfac : 0 < c / a₀ := div_pos hc_pos ha0
        have hcur_eq : (Fin.cons p0 q : Fin (n + 1) → ℝ × ℝ) (σ k.succ) = q (τ k) := hq_eq k
        have hnxt_eq : (Fin.cons p0 q : Fin (n + 1) → ℝ × ℝ) (σ ⟨k.succ.1 + 1, hi⟩) =
            q (τ ⟨k.1 + 1, hk_lt⟩) := by
          have : (⟨k.succ.1 + 1, hi⟩ : Fin (n + 1)) = (⟨k.1 + 1, hk_lt⟩ : Fin n).succ :=
            Fin.ext (by simp)
          rw [this, hq_eq]
        rw [hcur_eq, hnxt_eq]
        by_cases hk0 : k.1 = 0
        · simp only [ite_eq_left hk0, rescaleMap_apply] at hsl
          have hprev_eq : (Fin.cons p0 q : Fin (n + 1) → ℝ × ℝ) (σ ⟨k.succ.1 - 1, by omega⟩) =
              p0 := by
            have : (⟨k.succ.1 - 1, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp [hk0])
            rw [this, hσ0, Fin.cons_zero]
          rw [hprev_eq]
          have hL : (1 - (q (τ k)).1 / a₀) * (c * ((q (τ ⟨k.1 + 1, hk_lt⟩)).2 - h₀) -
                c * ((q (τ k)).2 - h₀)) =
              (c / a₀) * ((a₀ - (q (τ k)).1) * ((q (τ ⟨k.1 + 1, hk_lt⟩)).2 - (q (τ k)).2)) := by
            field_simp [ne_of_gt ha0]; ring
          have hR : ((q (τ k)).1 / a₀ - (q (τ ⟨k.1 + 1, hk_lt⟩)).1 / a₀) *
                (c * ((q (τ k)).2 - h₀) - 0) =
              (c / a₀) * (((q (τ k)).1 - (q (τ ⟨k.1 + 1, hk_lt⟩)).1) * ((q (τ k)).2 - h₀)) := by
            field_simp [ne_of_gt ha0]; ring
          rw [hL, hR] at hsl
          exact (mul_lt_mul_iff_right₀ hfac).mp hsl
        · simp only [ite_eq_right hk0, rescaleMap_apply] at hsl
          have hprev_eq : (Fin.cons p0 q : Fin (n + 1) → ℝ × ℝ) (σ ⟨k.succ.1 - 1, by omega⟩) =
              q (τ ⟨k.1 - 1, by omega⟩) := by
            have : (⟨k.succ.1 - 1, by omega⟩ : Fin (n + 1)) =
                (⟨k.1 - 1, by omega⟩ : Fin n).succ := Fin.ext (by simp; omega)
            rw [this, hq_eq]
          rw [hprev_eq]
          have hL : ((q (τ ⟨k.1 - 1, by omega⟩)).1 / a₀ - (q (τ k)).1 / a₀) *
                (c * ((q (τ ⟨k.1 + 1, hk_lt⟩)).2 - h₀) - c * ((q (τ k)).2 - h₀)) =
              (c / a₀) * (((q (τ ⟨k.1 - 1, by omega⟩)).1 - (q (τ k)).1) *
                ((q (τ ⟨k.1 + 1, hk_lt⟩)).2 - (q (τ k)).2)) := by
            field_simp [ne_of_gt ha0]; ring
          have hR : ((q (τ k)).1 / a₀ - (q (τ ⟨k.1 + 1, hk_lt⟩)).1 / a₀) *
                (c * ((q (τ k)).2 - h₀) - c * ((q (τ ⟨k.1 - 1, by omega⟩)).2 - h₀)) =
              (c / a₀) * (((q (τ k)).1 - (q (τ ⟨k.1 + 1, hk_lt⟩)).1) *
                ((q (τ k)).2 - (q (τ ⟨k.1 - 1, by omega⟩)).2)) := by
            field_simp [ne_of_gt ha0]; ring
          rw [hL, hR] at hsl
          exact (mul_lt_mul_iff_right₀ hfac).mp hsl
    · intro j hj
      cases j using Fin.cases with
      | zero => exact (hj rfl).elim
      | succ k =>
        simpa using (hzone k).2.1

/-! ### Exact recursion `beta2 n = ySeq n` and Theorem `theo:dfreghrtu` -/

private theorem lintegral_weight_pow_openTriangle (n : ℕ) :
    ∫⁻ p in openTriangle, ENNReal.ofReal ((coloredZoneWeight p.1 p.2) ^ n) ∂g2Measure =
      ENNReal.ofReal (2 / ((((n + 1 : ℕ) : ℝ) ^ 2) * ((3 * (n + 1) - 1 : ℕ) : ℝ))) := by
  have hmeas_w : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal ((coloredZoneWeight p.1 p.2) ^ n)) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((((measurable_fst.pow_const 3).mul measurable_snd).div
        (measurable_const.mul (measurable_const.sub measurable_fst))).pow_const n)
  rw [g2Measure_def, setLIntegral_withDensity_eq_setLIntegral_mul _ measurable_g2Density hmeas_w
    measurableSet_openTriangle, ← lintegral_indicator measurableSet_openTriangle,
    Measure.volume_eq_prod,
    lintegral_prod _ ((measurable_g2Density.mul hmeas_w).indicator
      measurableSet_openTriangle).aemeasurable]
  have hinner : ∀ x : ℝ,
      ∫⁻ y : ℝ, openTriangle.indicator
          (fun p => g2Density p * ENNReal.ofReal ((coloredZoneWeight p.1 p.2) ^ n)) (x, y) ∂volume =
        (Set.Ioo (0 : ℝ) 1).indicator
          (fun t => ENNReal.ofReal ((6 / ((n + 1 : ℕ) : ℝ)) * (t ^ (3 * n + 1) - t ^ (3 * n + 2))))
          x := by
    intro x
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      have hx0 : 0 < x := hx.1
      have h1x : 0 < 1 - x := by linarith [hx.2]
      have h3x : 0 < 3 * (1 - x) := by linarith
      set C : ℝ := 2 * x * (x ^ 3 / (3 * (1 - x))) ^ n
      have hC_nonneg : 0 ≤ C := by positivity
      have hfun : (fun y : ℝ => openTriangle.indicator
            (fun p => g2Density p * ENNReal.ofReal ((coloredZoneWeight p.1 p.2) ^ n)) (x, y)) =
          (Set.Ioo (0 : ℝ) (3 * (1 - x))).indicator
            (fun y => ENNReal.ofReal (C * y ^ n)) := by
        ext y
        have hmem_iff : (x, y) ∈ openTriangle ↔ y ∈ Set.Ioo (0 : ℝ) (3 * (1 - x)) := by
          simp only [mem_openTriangle_iff, Set.mem_Ioo]
          exact ⟨fun h => ⟨h.2.1, by linarith [h.2.2]⟩, fun h => ⟨hx0, h.1, by linarith [h.2]⟩⟩
        by_cases hy : y ∈ Set.Ioo (0 : ℝ) (3 * (1 - x))
        · have htri : (x, y) ∈ openTriangle := hmem_iff.mpr hy
          rw [Set.indicator_of_mem htri, Set.indicator_of_mem hy, g2Density_apply,
            Set.indicator_of_mem (openTriangle_subset_mountainTriangle htri),
            ← ENNReal.ofReal_mul (by linarith)]
          congr 1
          rw [coloredZoneWeight_def]
          dsimp only [C]
          rw [mul_div_right_comm, mul_pow]
          ring
        · have hnot : (x, y) ∉ openTriangle := fun h => hy (hmem_iff.mp h)
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hy]
      rw [hfun, lintegral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hint : IntegrableOn (fun y : ℝ => C * y ^ n) (Set.Ioc 0 (3 * (1 - x))) volume :=
        (continuous_const.mul (continuous_pow n)).continuousOn.integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => by
            have hy0 : 0 ≤ y := hy.1.le
            positivity),
        ← intervalIntegral.integral_of_le h3x.le, intervalIntegral.integral_const_mul,
        integral_pow]
      congr 1
      dsimp only [C]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h3ne : (3 * (1 - x)) ^ n ≠ 0 := pow_ne_zero n (ne_of_gt h3x)
      rw [div_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, pow_succ (3 * (1 - x)) n, ← pow_mul]
      field_simp [hn1, h3ne]
      push_cast
      ring
    · rw [Set.indicator_of_notMem hx]
      have hfun : (fun y : ℝ => openTriangle.indicator
            (fun p => g2Density p * ENNReal.ofReal ((coloredZoneWeight p.1 p.2) ^ n))
            (x, y)) = fun _ => 0 := by
        ext y
        have hnot : (x, y) ∉ openTriangle := fun h => by
          rw [mem_openTriangle_iff] at h
          exact hx ⟨h.1, by linarith [h.2.1, h.2.2]⟩
        rw [Set.indicator_of_notMem hnot]
      rw [hfun, lintegral_zero]
  refine (lintegral_congr hinner).trans ?_
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hint : IntegrableOn
      (fun t : ℝ => (6 / ((n + 1 : ℕ) : ℝ)) * (t ^ (3 * n + 1) - t ^ (3 * n + 2)))
      (Set.Ioc 0 1) volume :=
    (continuous_const.mul ((continuous_pow (3 * n + 1)).sub (continuous_pow (3 * n + 2))))
      |>.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
        have ht0 : 0 ≤ t := ht.1.le
        have hsub : 0 ≤ t ^ (3 * n + 1) - t ^ (3 * n + 2) := by
          have : t ^ (3 * n + 2) = t ^ (3 * n + 1) * t := pow_succ t (3 * n + 1)
          rw [this]
          have hp : 0 ≤ t ^ (3 * n + 1) := pow_nonneg ht0 _
          nlinarith [ht.2]
        positivity),
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((continuous_pow (3 * n + 1)).intervalIntegrable _ _)
      ((continuous_pow (3 * n + 2)).intervalIntegrable _ _),
    integral_pow, integral_pow]
  congr 1
  have h1 : (3 * (n + 1) - 1 : ℕ) = 3 * n + 2 := by omega
  rw [h1]
  push_cast
  have hne1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hne2 : (3 * (n : ℝ) + 2) ≠ 0 := by positivity
  have hne3 : (3 * (n : ℝ) + 3) ≠ 0 := by positivity
  field_simp [hne1, hne2, hne3]
  ring

/-- Exact closed-form formula for the 2D decreasing-concave-chain probability `beta2 n`
(`arkiv_version.tex:936-948`): `beta2 n = ySeq n` for all `n : ℕ`. -/
theorem beta2_eq_ySeq (n : ℕ) : beta2 n = ySeq n := by
  have := isProbabilityMeasure_g2Measure
  induction n with
  | zero =>
    rw [beta2_def, ySeq_def]
    have huniv : {p : Fin 0 → ℝ × ℝ | IsValid2DChain p} = Set.univ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, isValid2DChain_def]
      exact ⟨Equiv.refl _, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    rw [huniv, Measure.real, measure_univ]
    simp
  | succ n ih =>
    have hrec_y : ySeq (n + 1) =
        (2 / (((n + 1 : ℕ) : ℝ) * ((3 * (n + 1) - 1 : ℕ) : ℝ))) * ySeq n := by
      rw [ySeq_def, ySeq_def]
      have hprod : ∏ j ∈ Finset.Icc 1 (n + 1), (1 / ((3 * j - 1 : ℕ) : ℝ)) =
          (∏ j ∈ Finset.Icc 1 n, (1 / ((3 * j - 1 : ℕ) : ℝ))) *
            (1 / ((3 * (n + 1) - 1 : ℕ) : ℝ)) := by
        rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.prod_insert (by simp)]
        ring
      rw [hprod, pow_succ, Nat.factorial_succ]
      push_cast
      have hne1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hne2 : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hne3 : ((3 * (n + 1) - 1 : ℕ) : ℝ) ≠ 0 := by
        have : 0 < 3 * (n + 1) - 1 := by omega
        exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt this)
      field_simp [hne1, hne2, hne3]
    have hrec_beta :
        (Measure.pi (fun _ : Fin (n + 1) => g2Measure)) {p | IsValid2DChain p} =
          ENNReal.ofReal (2 / (((n + 1 : ℕ) : ℝ) * ((3 * (n + 1) - 1 : ℕ) : ℝ))) *
            (Measure.pi (fun _ : Fin n => g2Measure)) {p | IsValid2DChain p} := by
      rw [measure_isValid2DChain_eq_mul_minAt_zero n]
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ × ℝ) (0 : Fin (n + 1))
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => g2Measure)
        (0 : Fin (n + 1))
      set S : Set ((ℝ × ℝ) × (Fin n → ℝ × ℝ)) :=
        {q | IsValid2DChainMinAt 0 (Fin.cons q.1 q.2)}
      have hpre : {p : Fin (n + 1) → ℝ × ℝ | IsValid2DChainMinAt 0 p} = e ⁻¹' S := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, S]
        have heq : Fin.cons (e p).1 (e p).2 = p := by
          funext i
          cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl
        rw [heq]
      have hS_meas : MeasurableSet S := by
        have hS_pre : S = e.symm ⁻¹' {p | IsValid2DChainMinAt 0 p} := by
          ext q; rw [hpre]; simp
        rw [hS_pre]
        exact e.symm.measurable (isOpen_isValid2DChainMinAt 0).measurableSet
      rw [hpre, ← e.measurableEmbedding.map_apply, hmp.map_eq, Measure.prod_apply hS_meas]
      have hslice : ∀ p0 ∈ openTriangle,
          (Measure.pi (fun _ : Fin n => g2Measure)) (Prod.mk p0 ⁻¹' S) =
            ENNReal.ofReal ((coloredZoneWeight p0.1 p0.2) ^ n) *
              (Measure.pi (fun _ : Fin n => g2Measure)) {r | IsValid2DChain r} := by
        intro p0 hp0
        have hpre_eq : Prod.mk p0 ⁻¹' S =
            Set.pi Set.univ (fun _ : Fin n => coloredZone p0.1 p0.2) ∩
              (fun (q : Fin n → ℝ × ℝ) (j : Fin n) => rescaleMap p0.1 p0.2 (q j)) ⁻¹'
                {r | IsValid2DChain r} := by
          ext q
          simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ_pi]
          exact isValid2DChainMinAt_zero_iff hp0
        rw [hpre_eq]
        set Z := coloredZone p0.1 p0.2
        have hres_pi : Measure.pi (fun _ : Fin n => g2Measure.restrict Z) =
            (Measure.pi (fun _ : Fin n => g2Measure)).restrict
              (Set.pi Set.univ fun _ : Fin n => Z) := by
          have : ∀ _ : Fin n, IsFiniteMeasure (g2Measure.restrict Z) := fun _ => inferInstance
          apply Measure.pi_eq
          intro t ht
          rw [Measure.restrict_apply (MeasurableSet.univ_pi ht), ← Set.pi_inter_distrib,
            Measure.pi_pi]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Measure.restrict_apply (ht i)]
        have hmeas_res : Measurable (rescaleMap p0.1 p0.2) :=
          (continuous_rescaleMap p0.1 p0.2).measurable
        have hmeas_pi : Measurable (fun (q : Fin n → ℝ × ℝ) (j : Fin n) =>
            rescaleMap p0.1 p0.2 (q j)) :=
          measurable_pi_iff.mpr fun j => hmeas_res.comp (measurable_pi_apply j)
        have hmap_pi : Measure.map (fun (q : Fin n → ℝ × ℝ) (j : Fin n) =>
            rescaleMap p0.1 p0.2 (q j)) (Measure.pi (fun _ : Fin n => g2Measure.restrict Z)) =
            Measure.pi (fun _ : Fin n =>
              ENNReal.ofReal (coloredZoneWeight p0.1 p0.2) • g2Measure) := by
          rw [Measure.pi_map_pi (fun _ => hmeas_res.aemeasurable)]
          congr 1; funext _
          exact map_rescaleMap_g2Measure_restrict_coloredZone hp0
        rw [Set.inter_comm, ← Measure.restrict_apply (hmeas_pi (measurableSet_isValid2DChain n)),
          ← hres_pi, ← Measure.map_apply hmeas_pi (measurableSet_isValid2DChain n), hmap_pi,
          measure_pi_const_smul n (ENNReal.ofReal (coloredZoneWeight p0.1 p0.2))
            ENNReal.ofReal_ne_top g2Measure,
          smul_apply, smul_eq_mul]
        obtain ⟨ha0, _, h1a, hh0, _⟩ := openTriangle_params hp0
        have hw0 : 0 ≤ coloredZoneWeight p0.1 p0.2 := by rw [coloredZoneWeight_def]; positivity
        rw [ENNReal.ofReal_pow hw0]
      have hopen_int :
          ∫⁻ p0, (Measure.pi (fun _ : Fin n => g2Measure)) (Prod.mk p0 ⁻¹' S) ∂g2Measure =
          ∫⁻ p0 in openTriangle,
            ENNReal.ofReal ((coloredZoneWeight p0.1 p0.2) ^ n) *
              (Measure.pi (fun _ : Fin n => g2Measure)) {r | IsValid2DChain r} ∂g2Measure := by
        have hcompl : ∫⁻ p0 in openTriangleᶜ,
            (Measure.pi (fun _ : Fin n => g2Measure)) (Prod.mk p0 ⁻¹' S) ∂g2Measure = 0 := by
          rw [Measure.restrict_eq_zero.mpr g2Measure_compl_openTriangle, lintegral_zero_measure]
        have hunion : (Set.univ : Set (ℝ × ℝ)) = openTriangle ∪ openTriangleᶜ :=
          (Set.union_compl_self _).symm
        rw [← setLIntegral_univ, hunion,
          lintegral_union measurableSet_openTriangle.compl disjoint_compl_right, hcompl, add_zero]
        exact setLIntegral_congr_fun measurableSet_openTriangle hslice
      have hmeas_w : Measurable (fun p0 : ℝ × ℝ =>
          ENNReal.ofReal ((coloredZoneWeight p0.1 p0.2) ^ n)) := by
        have hfun : (fun p0 : ℝ × ℝ => ENNReal.ofReal ((coloredZoneWeight p0.1 p0.2) ^ n)) =
            fun p0 => ENNReal.ofReal ((p0.1 ^ 3 * p0.2 / (3 * (1 - p0.1))) ^ n) := by
          funext p0; rw [coloredZoneWeight_def]
        rw [hfun]
        exact ENNReal.continuous_ofReal.measurable.comp
          ((((measurable_fst.pow_const 3).mul measurable_snd).div
            (measurable_const.mul (measurable_const.sub measurable_fst))).pow_const n)
      rw [hopen_int, lintegral_mul_const _ hmeas_w, lintegral_weight_pow_openTriangle n,
        ← mul_assoc]
      congr 1
      rw [← ENNReal.ofReal_natCast (n + 1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      have hne1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : ((3 * (n + 1) - 1 : ℕ) : ℝ) ≠ 0 := by
        have : 0 < 3 * (n + 1) - 1 := by omega
        exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt this)
      field_simp [hne1, hne2]
    rw [beta2_def, Measure.real, hrec_beta, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rw [hrec_y, ← ih, beta2_def, Measure.real]

/-- Theorem `theo:dfreghrtu` (`arkiv_version.tex:870-875`): for `d = 3`, any valid 2D floor `F`,
any unit mountain `M` with floor `F`, and all `n ≥ 0`,
`Q_M(n) ≥ Y_n = (2^n / n!) ∏_{j=1}^n 1 / (3j - 1)`. -/
theorem theo_3d_mountain_lower_bound {F : Set (EuclideanSpace ℝ (Fin 2))}
    (hF : IsValidFloor (d := 3) (by decide) F)
    {M : Set (EuclideanSpace ℝ (Fin 3))}
    (hM : IsUnitMountain (d := 3) (by decide) F M) (n : ℕ) :
    ySeq n ≤ QFloor (d := 3) (by decide) F M n := by
  rw [← beta2_eq_ySeq n]
  exact (lem_relationqes hF hM n).2

end

end Papers.arxiv_2411_08456
