module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Ghatak, Sanjoy Kumar Jhawar, Martin
   Haenggi, "Line-constrained nearest-neighbor distance distributions and two-turn bounds for
   Poisson line Cox processes", arXiv:2411.16441 (v3), https://arxiv.org/abs/2411.16441. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16441.SingleTurn

/-!
# Marked Intersections, Hesse Coordinates, and Gateway Union Length (Section 5.1)

This module formalizes the geometric and point-process foundations of Section 5.1
(`sections/05_two_turn_bounds.tex`) of `arXiv:2411.16441v3`:

1. **Marked Intersection Process and Nearest-Gateway Law (`eq:marked-intersection-intensity`,
   `eq:S-law`, `eq:gateway-angle-density`)**:
   - `markedIntersectionIntensity_eq`, `isPoissonRandomMeasure_markedIntersection`,
     `isPoissonRandomMeasure_absXAxisIntersectionCoord`, `isPlanarPoissonLineProcess_absXAxis_void`,
     and `integral_gatewayAngleDensity`.
2. **Hesse Coordinate Map `toPaperParam`, `hitBox`, and `strictCloserSet`**:
   - Measure-preserving bijection `toPaperParam` between normal-angle parameters $(\theta, r)$ and
     direction-angle Hesse parameters $(\alpha, p)$ (`eq:line-parameterization`), plus intensity
     evaluations `def1PlpIntensity_hitBox` and `def1PlpIntensity_strictCloserSet`.
3. **Gateway Coordinates and Union Length (`eq:gateway-coordinates`–`eq:gateway-support-2`)**:
   - `gatewayQ0`, `gatewayB0`, `gatewayVG`, `gatewayBG`, `gatewayQG`, `gatewayInterval0`,
     `gatewayIntervalG`, `gatewayUnionLength`, volume equivalence
     `gatewayUnionLength_eq_volume_union`, measurability, support, reflection symmetry, and linear
     scaling `gatewayUnionLength_scale_mul`.
-/

public section

namespace Papers.arxiv_2411_16441

open MeasureTheory ProbabilityTheory PaperLib PaperLib.ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology Papers.arxiv_2411_16441

/-! ## Marked Intersection Process and Nearest-Gateway Law -/

local instance instIsProbabilityMeasureIntersectionAngleMeasure :
    IsProbabilityMeasure intersectionAngleMeasure :=
  isProbabilityMeasure_intersectionAngleMeasure

/-- **Marked intersection intensity factorization** (`arXiv:2411.16441v3`, Section 5.1,
eq. `eq:marked-intersection-intensity`):
$\lambda \sin a\,\mathrm{d}x\,\mathrm{d}a =
(2\lambda\,\mathrm{d}x)\bigl(\frac{1}{2}\sin a\,\mathrm{d}a\bigr)$
for every $\lambda \ge 0$. -/
theorem markedIntersectionIntensity_eq {lam : ℝ} (hlam : 0 ≤ lam) :
    (volume : Measure ℝ).prod ((volume.restrict (Ioo 0 π)).withDensity
        fun φ ↦ ENNReal.ofReal lam * ENNReal.ofReal (sin φ)) =
      (ENNReal.ofReal (2 * lam) • (volume : Measure ℝ)).prod intersectionAngleMeasure := by
  have hhalf :
      ((volume.restrict (Ioo (0 : ℝ) π)).withDensity
          fun φ ↦ ENNReal.ofReal lam * ENNReal.ofReal (sin φ)) =
        ENNReal.ofReal (2 * lam) • intersectionAngleMeasure := by
    ext s hs
    rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, intersectionAngleMeasure_apply hs,
      Measure.restrict_restrict hs, ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun (hs.inter measurableSet_Ioo) fun φ hφ ↦ ?_
    have hsin : 0 ≤ sin φ := (sin_pos_of_pos_of_lt_pi hφ.2.1 hφ.2.2).le
    rw [← ENNReal.ofReal_mul hlam, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * lam)]
    congr 1; ring
  rw [hhalf, Measure.prod_smul_right, Measure.prod_smul_left]

/-- Under `IsPlanarPoissonLineProcess P Φ_L lam`, the signed $L_0$-intersections paired with
crossing angles form a Poisson random measure with product intensity
$(2\lambda\,\mathrm{d}x) \otimes \bigl(\frac{1}{2}\sin a\,\mathrm{d}a\bigr)$
(eq. `eq:marked-intersection-intensity`). -/
theorem isPoissonRandomMeasure_markedIntersection {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lam : ℝ}
    (h : IsPlanarPoissonLineProcess P Φ_L lam) :
    TauCeti.Probability.IsPoissonRandomMeasure P
      (fun ω ↦ (Φ_L ω).map (secantMarkMap 0 ∘ carrierToNormalParam))
      ((ENNReal.ofReal (2 * lam) • (volume : Measure ℝ)).prod intersectionAngleMeasure) := by
  rw [← markedIntersectionIntensity_eq h.nonneg]
  exact isPoissonRandomMeasure_xAxisSecant h

/-- Pushing forward `(ENNReal.ofReal (2 * lam) • volume)` by `abs` yields rate `4 * lam`
on `(0, ∞)`. -/
theorem map_abs_two_lam_volume {lam : ℝ} (hlam : 0 ≤ lam) :
    (ENNReal.ofReal (2 * lam) • (volume : Measure ℝ)).map abs =
      ENNReal.ofReal (4 * lam) • (volume : Measure ℝ).restrict (Ioi 0) := by
  ext s hs
  rw [Measure.map_apply continuous_abs.measurable hs, smul_apply, smul_apply,
    Measure.restrict_apply hs, smul_eq_mul, smul_eq_mul]
  have hunion :
      (abs ⁻¹' s : Set ℝ) = (s ∩ Ioi 0) ∪ ((- ·) ⁻¹' (s ∩ Ioi 0)) ∪ (s ∩ {0}) := by
    ext x
    simp only [mem_preimage, mem_union, mem_inter_iff, mem_Ioi, mem_singleton_iff]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [abs_of_neg hx]
      exact ⟨fun h ↦ Or.inl (Or.inr ⟨h, neg_pos.mpr hx⟩),
        fun h ↦ by rcases h with (⟨_, h'⟩ | ⟨h', _⟩) | ⟨_, h'⟩ <;> [linarith; exact h'; linarith]⟩
    · simp
    · rw [abs_of_pos hx]
      exact ⟨fun h ↦ Or.inl (Or.inl ⟨h, hx⟩),
        fun h ↦ by rcases h with (⟨h', _⟩ | ⟨_, h'⟩) | ⟨_, h'⟩ <;> [exact h'; linarith; linarith]⟩
  have hd1 : Disjoint (s ∩ Ioi 0) ((- ·) ⁻¹' (s ∩ Ioi 0)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [mem_Ioi.mp h1.2, mem_Ioi.mp h2.2]
  have hd2 : Disjoint ((s ∩ Ioi 0) ∪ ((- ·) ⁻¹' (s ∩ Ioi 0))) (s ∩ {0}) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ by
      have hx0 : x = 0 := h2.2
      rcases h1 with h1a | h1b
      · linarith [mem_Ioi.mp h1a.2]
      · linarith [mem_Ioi.mp h1b.2]
  have hm_pos : MeasurableSet (s ∩ Ioi 0) := hs.inter measurableSet_Ioi
  have hvol_zero : (volume : Measure ℝ) (s ∩ {0}) = 0 :=
    measure_mono_null inter_subset_right (by simp)
  have hvol_neg : (volume : Measure ℝ) ((- ·) ⁻¹' (s ∩ Ioi 0)) = volume (s ∩ Ioi 0) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage hm_pos.nullMeasurableSet
  rw [hunion, measure_union hd2 (hs.inter (measurableSet_singleton 0)),
    measure_union hd1 (measurable_neg hm_pos), hvol_zero, add_zero, hvol_neg, ← two_mul,
    ← mul_assoc, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 2; ring

/-- The absolute intersection distances $|X_i|$ of a planar PLP on $L_0$ form a homogeneous
Poisson point process on $(0, \infty)$ of rate $4\lambda$ (`arXiv:2411.16441v3`, Section 5.1). -/
theorem isPoissonRandomMeasure_absXAxisIntersectionCoord {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lam : ℝ}
    (h : IsPlanarPoissonLineProcess P Φ_L lam) :
    TauCeti.Probability.IsPoissonRandomMeasure P
      (fun ω ↦ (Φ_L ω).map (fun q ↦ |xAxisIntersectionCoord q.1 q.2|))
      (ENNReal.ofReal (4 * lam) • (volume : Measure ℝ).restrict (Ioi 0)) := by
  have h1 := (isPoissonRandomMeasure_xAxisIntersectionCoord h).map continuous_abs.measurable
  rw [map_abs_two_lam_volume h.nonneg] at h1
  convert h1 using 2 with ω
  rw [Measure.map_map continuous_abs.measurable measurable_xAxisIntersectionCoord]; rfl

/-- **Nearest-gateway distance law** (`arXiv:2411.16441v3`, Section 5.1, eq. `eq:S-law`):
Under `IsPlanarPoissonLineProcess P Φ_L lam`, for every $t \ge 0$,
$\mathbb{P}(S > t) = \exp(-4\lambda t)$. -/
theorem isPlanarPoissonLineProcess_absXAxis_void {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lam t : ℝ}
    (h : IsPlanarPoissonLineProcess P Φ_L lam) (ht : 0 ≤ t) :
    P.real {ω | (Φ_L ω).map (fun q ↦ |xAxisIntersectionCoord q.1 q.2|) (Icc 0 t) = 0} =
      exp (-4 * lam * t) := by
  have hm_abs : Measurable (fun q : ℝ × ℝ ↦ |xAxisIntersectionCoord q.1 q.2|) :=
    continuous_abs.measurable.comp measurable_xAxisIntersectionCoord
  have hpre :
      {ω | (Φ_L ω).map (fun q ↦ |xAxisIntersectionCoord q.1 q.2|) (Icc 0 t) = 0} =
        {ω | (Φ_L ω).map (fun q ↦ xAxisIntersectionCoord q.1 q.2) (Icc (-t) t) = 0} := by
    have hset : (fun q : ℝ × ℝ ↦ |xAxisIntersectionCoord q.1 q.2|) ⁻¹' Icc 0 t =
        (fun q : ℝ × ℝ ↦ xAxisIntersectionCoord q.1 q.2) ⁻¹' Icc (-t) t := by
      ext q; simp only [mem_preimage, mem_Icc, abs_nonneg, true_and, abs_le]
    ext ω; simp only [mem_ofPred_eq]
    rw [Measure.map_apply hm_abs measurableSet_Icc,
      Measure.map_apply measurable_xAxisIntersectionCoord measurableSet_Icc, hset]
  rw [hpre, h.xAxisIntersection_void_symmetric ht]; congr 1; ring

/-- **Gateway direction density** (`arXiv:2411.16441v3`, eq. `eq:gateway-angle-density`):
The direction mark density $f_A(\gamma) = \frac{1}{2}\sin\gamma$ on $(0, \pi)$ integrates to $1$.
-/
theorem integral_gatewayAngleDensity :
    (∫ γ in (0 : ℝ)..π, intersectionAngleDensity γ) = 1 := by
  have hcongr :
      (∫ γ in (0 : ℝ)..π, intersectionAngleDensity γ) = ∫ γ in (0 : ℝ)..π, (1 / 2) * sin γ := by
    rw [intervalIntegral.integral_of_le pi_pos.le, intervalIntegral.integral_of_le pi_pos.le,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact setIntegral_congr_fun measurableSet_Ioo fun γ hγ ↦ intersectionAngleDensity_of_mem hγ
  rw [hcongr, intervalIntegral.integral_const_mul, integral_sin, cos_pi, cos_zero]; norm_num

/-! ## Hesse Parameterization Map `toPaperParam`, `hitBox`, and `strictCloserSet` -/

/-- Measure-preserving bijection converting normal-angle parameters `(θ, r) ∈ [0, π) × ℝ` of
`Geometry.planarLineCarrier θ r` (`z 0 * cos θ + z 1 * sin θ = r`) to the paper's direction-angle
Hesse parameters `(α, p) ∈ [0, π) × ℝ` (`-z 0 * sin α + z 1 * cos α = p`,
eq. `eq:line-parameterization`). -/
noncomputable def toPaperParam (q : ℝ × ℝ) : ℝ × ℝ :=
  if q.1 < π / 2 then (q.1 + π / 2, -q.2) else (q.1 - π / 2, q.2)

theorem toPaperParam_of_lt {q : ℝ × ℝ} (h : q.1 < π / 2) :
    toPaperParam q = (q.1 + π / 2, -q.2) := by
  simp [toPaperParam, h]

theorem toPaperParam_of_ge {q : ℝ × ℝ} (h : π / 2 ≤ q.1) :
    toPaperParam q = (q.1 - π / 2, q.2) := by
  simp [toPaperParam, not_lt.mpr h]

@[fun_prop]
theorem measurable_toPaperParam : Measurable toPaperParam := by
  unfold toPaperParam
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_const)
    ((measurable_fst.add measurable_const).prodMk measurable_snd.neg)
    ((measurable_fst.sub measurable_const).prodMk measurable_snd)

theorem toPaperParam_fst_mem_Ioo {q : ℝ × ℝ} (hq : q.1 ∈ Ico 0 π) (hne : q.1 ≠ π / 2) :
    (toPaperParam q).1 ∈ Ioo 0 π := by
  unfold toPaperParam; split_ifs with h
  · exact ⟨by linarith [hq.1, pi_pos], by linarith⟩
  · have hgt : π / 2 < q.1 := lt_of_le_of_ne (not_lt.mp h) hne.symm
    exact ⟨by linarith, by linarith [hq.2, pi_pos]⟩

theorem toPaperParam_fst_ne {q q' : ℝ × ℝ} (hq : q.1 ∈ Ico 0 π) (hq' : q'.1 ∈ Ico 0 π)
    (hne : q'.1 ≠ q.1) : (toPaperParam q).1 ≠ (toPaperParam q').1 := by
  intro heq; unfold toPaperParam at heq
  split_ifs at heq with h1 h2 h2
  · exact hne (by linarith)
  · linarith [hq.1, hq'.2, pi_pos]
  · linarith [hq.2, hq'.1, pi_pos]
  · exact hne (by linarith)

theorem sin_toPaperParam_fst (q : ℝ × ℝ) :
    sin (toPaperParam q).1 = if q.1 < π / 2 then cos q.1 else -cos q.1 := by
  unfold toPaperParam; split_ifs
  · rw [sin_add, sin_pi_div_two, cos_pi_div_two]; ring
  · rw [sin_sub, sin_pi_div_two, cos_pi_div_two]; ring

theorem cos_toPaperParam_fst (q : ℝ × ℝ) :
    cos (toPaperParam q).1 = if q.1 < π / 2 then -sin q.1 else sin q.1 := by
  unfold toPaperParam; split_ifs
  · rw [cos_add, sin_pi_div_two, cos_pi_div_two]; ring
  · rw [cos_sub, sin_pi_div_two, cos_pi_div_two]; ring

theorem abs_toPaperParam_snd (q : ℝ × ℝ) : |(toPaperParam q).2| = |q.2| := by
  unfold toPaperParam; split_ifs <;> simp

theorem abs_sin_toPaperParam_fst (q : ℝ × ℝ) : |sin (toPaperParam q).1| = |cos q.1| := by
  rw [sin_toPaperParam_fst]; split_ifs <;> simp

theorem mem_planarLineCarrier_iff_toPaperParam (q : ℝ × ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ Geometry.planarLineCarrier q.1 q.2 ↔
      -z 0 * sin (toPaperParam q).1 + z 1 * cos (toPaperParam q).1 = (toPaperParam q).2 := by
  rw [Geometry.mem_planarLineCarrier_iff, sin_toPaperParam_fst, cos_toPaperParam_fst]
  unfold toPaperParam; split_ifs <;> dsimp only <;> constructor <;> intro hz <;> linarith

theorem xAxisIntersectionCoord_eq_toPaperParam (q : ℝ × ℝ) :
    xAxisIntersectionCoord q.1 q.2 = -(toPaperParam q).2 / sin (toPaperParam q).1 := by
  rw [xAxisIntersectionCoord_def, sin_toPaperParam_fst]
  unfold toPaperParam; split_ifs <;> dsimp only <;> [simp; rw [neg_div_neg_eq]]

private theorem map_Ico_add_const (a b c : ℝ) :
    ((volume : Measure ℝ).restrict (Ico a b)).map (fun θ ↦ θ + c) =
      volume.restrict (Ico (a + c) (b + c)) := by
  have hm : Measurable fun θ : ℝ ↦ θ + c := measurable_id.add measurable_const
  ext A hA
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), Measure.restrict_apply hA]
  have hset : (fun θ : ℝ ↦ θ + c) ⁻¹' A ∩ Ico a b =
      (fun θ : ℝ ↦ θ + c) ⁻¹' (A ∩ Ico (a + c) (b + c)) := by
    ext θ; simp only [mem_inter_iff, mem_preimage, mem_Ico]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
  rw [hset]
  exact (measurePreserving_add_right volume c).measure_preimage
    (hA.inter measurableSet_Ico).nullMeasurableSet

/-- `toPaperParam` preserves the PLP intensity measure `def1PlpIntensity lam` on `[0, π) × ℝ`. -/
theorem map_toPaperParam_def1PlpIntensity (lam : ℝ) :
    (def1PlpIntensity lam).map toPaperParam = def1PlpIntensity lam := by
  rw [def1PlpIntensity_def]
  ext S hS
  rw [Measure.map_apply measurable_toPaperParam hS, smul_apply, smul_apply]; congr 1
  have hunion : Ico (0 : ℝ) π = Ico 0 (π / 2) ∪ Ico (π / 2) π :=
    (Ico_union_Ico_eq_Ico (half_pos pi_pos).le (half_lt_self pi_pos).le).symm
  have hdisj : Disjoint (Ico (0 : ℝ) (π / 2)) (Ico (π / 2) π) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  have hsplit (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) :
      ((volume.restrict (Ico (0 : ℝ) π)).prod (volume : Measure ℝ)) A =
        ((volume.restrict (Ico 0 (π / 2))).prod (volume : Measure ℝ)) A +
          ((volume.restrict (Ico (π / 2) π)).prod (volume : Measure ℝ)) A := by
    rw [Measure.prod_apply hA, Measure.prod_apply hA, Measure.prod_apply hA,
      hunion, Measure.restrict_union hdisj measurableSet_Ico, lintegral_add_measure]
  rw [hsplit _ (measurable_toPaperParam hS), hsplit S hS, add_comm]
  congr 1
  · have hm1 : Measurable fun θ : ℝ ↦ θ + (-(π / 2)) := measurable_id.add measurable_const
    have hmap := map_Ico_add_const (π / 2) π (-(π / 2))
    simp only [add_neg_cancel, show π + -(π / 2) = π / 2 by ring] at hmap
    rw [Measure.prod_apply (measurable_toPaperParam hS), Measure.prod_apply hS]
    conv_rhs => rw [← hmap, lintegral_map (measurable_measure_prodMk_left hS) hm1]
    refine setLIntegral_congr_fun measurableSet_Ico fun θ hθ ↦ ?_
    congr 1; ext r; simp [toPaperParam, not_lt.mpr hθ.1, sub_eq_add_neg]
  · have hm1 : Measurable fun θ : ℝ ↦ θ + π / 2 := measurable_id.add measurable_const
    have hmap := map_Ico_add_const 0 (π / 2) (π / 2)
    simp only [zero_add, add_halves] at hmap
    rw [Measure.prod_apply (measurable_toPaperParam hS), Measure.prod_apply hS]
    conv_rhs => rw [← hmap, lintegral_map (measurable_measure_prodMk_left hS) hm1]
    refine setLIntegral_congr_fun measurableSet_Ico fun θ hθ ↦ ?_
    have hpre : Prod.mk θ ⁻¹' (toPaperParam ⁻¹' S) =
        (fun r : ℝ ↦ -r) ⁻¹' (Prod.mk (θ + π / 2) ⁻¹' S) := by ext r; simp [toPaperParam, hθ.2]
    rw [hpre]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
      (measurable_prodMk_left hS).nullMeasurableSet

/-- Negating the signed offset preserves `def1PlpIntensity lam`. -/
theorem map_negSnd_def1PlpIntensity (lam : ℝ) :
    (def1PlpIntensity lam).map (fun q : ℝ × ℝ ↦ (q.1, -q.2)) = def1PlpIntensity lam := by
  rw [def1PlpIntensity_def]
  have hm : Measurable (fun q : ℝ × ℝ ↦ (q.1, -q.2)) :=
    measurable_fst.prodMk measurable_snd.neg
  ext S hS
  rw [Measure.map_apply hm hS, smul_apply, smul_apply]; congr 1
  rw [Measure.prod_apply (hm hS), Measure.prod_apply hS]
  refine lintegral_congr fun θ ↦ ?_
  have hneg_pre : (Prod.mk θ ⁻¹' ((fun q : ℝ × ℝ ↦ (q.1, -q.2)) ⁻¹' S)) =
      (fun r : ℝ ↦ -r) ⁻¹' (Prod.mk θ ⁻¹' S) := by ext r; simp
  rw [hneg_pre]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
    (measurable_prodMk_left hS).nullMeasurableSet

/-- Set of non-horizontal lines in `[0, π) × ℝ` intersecting $L_0$ within `[-t, t]`. -/
def hitBox (t : ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q.1 ∈ Ico 0 π ∧ cos q.1 ≠ 0 ∧ |q.2| ≤ t * |cos q.1|}

@[simp]
theorem mem_hitBox_iff {t : ℝ} {q : ℝ × ℝ} :
    q ∈ hitBox t ↔ q.1 ∈ Ico 0 π ∧ cos q.1 ≠ 0 ∧ |q.2| ≤ t * |cos q.1| := by
  unfold hitBox; rfl

theorem measurableSet_hitBox (t : ℝ) : MeasurableSet (hitBox t) := by
  have h : hitBox t =
      (Prod.fst ⁻¹' Ico (0 : ℝ) π) ∩
        ({q : ℝ × ℝ | cos q.1 = 0}ᶜ ∩ {q : ℝ × ℝ | |q.2| ≤ t * |cos q.1|}) := by
    ext q; simp [hitBox]
  rw [h]
  exact (measurableSet_Ico.preimage measurable_fst).inter
    (((isClosed_eq (by fun_prop) continuous_const).measurableSet.compl).inter
      (isClosed_le (by fun_prop) (by fun_prop)).measurableSet)

theorem hitBox_subset_singleTurnBox {t : ℝ} (ht : 0 ≤ t) : hitBox t ⊆ singleTurnBox t := by
  intro q hq
  rw [mem_hitBox_iff] at hq
  rw [mem_singleTurnBox_iff]
  refine ⟨⟨hq.1.1, hq.1.2.le⟩, abs_le.mp ?_⟩
  exact hq.2.2.trans (by simpa using mul_le_mul_of_nonneg_left (abs_cos_le_one q.1) ht)

/-- Division-free open set of lines intersecting $L_0$ strictly closer to the origin than `q`:
$|x(q')| < |x(q)|$. -/
def strictCloserSet (q : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {q' : ℝ × ℝ | |q'.2| * |cos q.1| < |q.2| * |cos q'.1|}

@[simp]
theorem mem_strictCloserSet_raw_iff {q q' : ℝ × ℝ} :
    q' ∈ strictCloserSet q ↔ |q'.2| * |cos q.1| < |q.2| * |cos q'.1| := by
  unfold strictCloserSet; rfl

theorem isOpen_strictCloserSet (q : ℝ × ℝ) : IsOpen (strictCloserSet q) :=
  isOpen_lt (by fun_prop) (by fun_prop)

theorem measurableSet_strictCloserSet (q : ℝ × ℝ) : MeasurableSet (strictCloserSet q) :=
  (isOpen_strictCloserSet q).measurableSet

theorem notMem_strictCloserSet_self (q : ℝ × ℝ) : q ∉ strictCloserSet q := by
  simp [strictCloserSet]

theorem mem_strictCloserSet_iff {q q' : ℝ × ℝ} (hq : cos q.1 ≠ 0) (hq' : cos q'.1 ≠ 0) :
    q' ∈ strictCloserSet q ↔
      |xAxisIntersectionCoord q'.1 q'.2| < |xAxisIntersectionCoord q.1 q.2| := by
  simp only [strictCloserSet, mem_ofPred_eq, xAxisIntersectionCoord_def, abs_div]
  rw [div_lt_div_iff₀ (abs_pos.mpr hq') (abs_pos.mpr hq)]

/-- Open region of lines intersecting $L_0$ strictly within distance `s` of the origin. -/
def hitOpenBall (s : ℝ) : Set (ℝ × ℝ) :=
  {q' : ℝ × ℝ | |q'.2| < s * |cos q'.1|}

theorem measurableSet_hitOpenBall (s : ℝ) : MeasurableSet (hitOpenBall s) :=
  (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet

theorem strictCloserSet_eq_iUnion_rat {q : ℝ × ℝ} (hq : cos q.1 ≠ 0) :
    strictCloserSet q =
      ⋃ (r : ℚ) (_ : (r : ℝ) < |xAxisIntersectionCoord q.1 q.2|), hitOpenBall (r : ℝ) := by
  have hc : 0 < |cos q.1| := abs_pos.mpr hq
  ext q'; simp only [strictCloserSet, hitOpenBall, mem_ofPred_eq, mem_iUnion, exists_prop]
  constructor
  · intro hlt
    have hc' : 0 < |cos q'.1| := by
      by_contra h0
      have h0' : |cos q'.1| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
      rw [h0', mul_zero] at hlt
      exact not_lt_of_ge (mul_nonneg (abs_nonneg _) hc.le) hlt
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show |q'.2| / |cos q'.1| <
      |xAxisIntersectionCoord q.1 q.2| by
        rw [xAxisIntersectionCoord_def, abs_div, div_lt_div_iff₀ hc' hc]; exact hlt)
    exact ⟨r, hr2, (div_lt_iff₀ hc').mp hr1⟩
  · rintro ⟨r, hr, hq'⟩
    have hc' : 0 < |cos q'.1| := by
      by_contra h0
      have h0' : |cos q'.1| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
      rw [h0', mul_zero] at hq'; exact not_lt_of_ge (abs_nonneg _) hq'
    have h1 : |q'.2| / |cos q'.1| < (r : ℝ) := (div_lt_iff₀ hc').mpr hq'
    rw [xAxisIntersectionCoord_def, abs_div] at hr
    exact (div_lt_div_iff₀ hc' hc).mp (h1.trans hr)

private theorem def1PlpIntensity_abs_le_mul_abs_cos {lam s : ℝ} (hlam : 0 ≤ lam) (hs : 0 ≤ s) :
    def1PlpIntensity lam {q : ℝ × ℝ | |q.2| ≤ s * |cos q.1|} = ENNReal.ofReal (4 * lam * s) := by
  have hm : MeasurableSet {q : ℝ × ℝ | |q.2| ≤ s * |cos q.1|} :=
    (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  rw [def1PlpIntensity_def, smul_apply, smul_eq_mul, Measure.prod_apply hm]
  have hslice : ∀ θ : ℝ,
      (volume : Measure ℝ) (Prod.mk θ ⁻¹' {q : ℝ × ℝ | |q.2| ≤ s * |cos q.1|}) =
        ENNReal.ofReal (2 * s * |cos θ|) := fun θ ↦ by
    have hset : Prod.mk θ ⁻¹' {q : ℝ × ℝ | |q.2| ≤ s * |cos q.1|} =
        Icc (-(s * |cos θ|)) (s * |cos θ|) := by ext r; simp [abs_le]
    rw [hset, Real.volume_Icc]; congr 1; ring
  simp_rw [hslice]
  have hcos_int : (∫⁻ θ in Ico (0 : ℝ) π, ENNReal.ofReal (2 * s * |cos θ|)) =
      ENNReal.ofReal (4 * s) := by
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
        (ae_of_all _ fun _ ↦ by positivity),
      ← intervalIntegral.integral_of_le pi_pos.le, intervalIntegral.integral_const_mul]
    have hsplit : (∫ θ in (0 : ℝ)..π, |cos θ|) =
        (∫ θ in (0 : ℝ)..(π / 2), |cos θ|) + ∫ θ in (π / 2)..π, |cos θ| :=
      (intervalIntegral.integral_add_adjacent_intervals
        (Continuous.intervalIntegrable (by fun_prop) 0 (π / 2))
        (Continuous.intervalIntegrable (by fun_prop) (π / 2) π)).symm
    have h1 : (∫ θ in (0 : ℝ)..(π / 2), |cos θ|) = 1 := by
      have hc : (∫ θ in (0 : ℝ)..(π / 2), |cos θ|) = ∫ θ in (0 : ℝ)..(π / 2), cos θ :=
        intervalIntegral.integral_congr fun θ hθ ↦ by
          rw [uIcc_of_le (half_pos pi_pos).le] at hθ
          exact abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩)
      rw [hc, integral_cos, sin_pi_div_two, sin_zero, sub_zero]
    have h2 : (∫ θ in (π / 2)..π, |cos θ|) = 1 := by
      have hc : (∫ θ in (π / 2)..π, |cos θ|) = ∫ θ in (π / 2)..π, (-cos θ) :=
        intervalIntegral.integral_congr fun θ hθ ↦ by
          rw [uIcc_of_le (half_le_self pi_pos.le)] at hθ
          exact abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2, pi_pos]))
      rw [hc, intervalIntegral.integral_neg, integral_cos, sin_pi, sin_pi_div_two]; norm_num
    rw [hsplit, h1, h2]; congr 1; ring
  rw [hcos_int, ← ENNReal.ofReal_mul hlam]; congr 1; ring

theorem def1PlpIntensity_hitBox {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    def1PlpIntensity lam (hitBox t) = ENNReal.ofReal (4 * lam * t) := by
  have hae1 : ∀ᵐ q ∂def1PlpIntensity lam, q.1 ∈ Ico 0 π := by
    rw [ae_iff, def1PlpIntensity_def]
    refine measure_mono_null (t := (Ico (0 : ℝ) π)ᶜ ×ˢ (univ : Set ℝ))
      (fun q hq ↦ ⟨hq, mem_univ _⟩) ?_
    rw [smul_apply, smul_eq_mul, Measure.prod_prod,
      Measure.restrict_apply measurableSet_Ico.compl, compl_inter_self, measure_empty,
      zero_mul, mul_zero]
  have hae2 : ∀ᵐ q ∂def1PlpIntensity lam, q.1 ≠ π / 2 := by
    rw [ae_iff, def1PlpIntensity_def]
    refine measure_mono_null (t := ({π / 2} : Set ℝ) ×ˢ (univ : Set ℝ))
      (fun q hq ↦ ⟨by simpa using hq, mem_univ _⟩) ?_
    rw [smul_apply, smul_eq_mul, Measure.prod_prod,
      Measure.restrict_apply (measurableSet_singleton _)]
    have h0 : (volume : Measure ℝ) ({π / 2} ∩ Ico 0 π) = 0 :=
      measure_mono_null inter_subset_left (by simp)
    rw [h0, zero_mul, mul_zero]
  have hae : (hitBox t : Set (ℝ × ℝ)) =ᵐ[def1PlpIntensity lam]
      {q : ℝ × ℝ | |q.2| ≤ t * |cos q.1|} := by
    filter_upwards [hae1, hae2] with q hq1 hq2
    have hcos : cos q.1 ≠ 0 := by
      intro hc; rcases cos_eq_zero_iff.mp hc with ⟨k, hk⟩
      have : (-1 : ℝ) < k := by nlinarith [hq1.1, pi_pos]
      have : (k : ℝ) < 1 := by nlinarith [hq1.2, pi_pos]
      have hk0 : k = 0 := by
        have : (-1 : ℤ) < k := by exact_mod_cast ‹(-1 : ℝ) < k›
        have : k < (1 : ℤ) := by exact_mod_cast ‹(k : ℝ) < 1›
        omega
      rw [hk0, Int.cast_zero] at hk; exact hq2 (by linarith)
    rw [mem_hitBox_iff]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hq1, hcos, h⟩⟩
  rw [measure_congr hae, def1PlpIntensity_abs_le_mul_abs_cos hlam ht]

theorem def1PlpIntensity_strictCloserSet {lam : ℝ} (hlam : 0 ≤ lam)
    {q : ℝ × ℝ} (hq : cos q.1 ≠ 0) :
    def1PlpIntensity lam (strictCloserSet q) =
      ENNReal.ofReal (4 * lam * |xAxisIntersectionCoord q.1 q.2|) := by
  let s := |xAxisIntersectionCoord q.1 q.2|
  have hnull_eq : def1PlpIntensity lam {q' : ℝ × ℝ | |q'.2| = s * |cos q'.1|} = 0 := by
    rw [def1PlpIntensity_def, smul_apply, smul_eq_mul,
      Measure.prod_apply (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet]
    have h0 : ∀ θ : ℝ,
        (volume : Measure ℝ) (Prod.mk θ ⁻¹' {q' : ℝ × ℝ | |q'.2| = s * |cos q'.1|}) = 0 := by
      intro θ
      have hsub : Prod.mk θ ⁻¹' {q' : ℝ × ℝ | |q'.2| = s * |cos q'.1|} ⊆
          {s * |cos θ|, -(s * |cos θ|)} := fun r hr ↦ by
        change |r| = s * |cos θ| at hr
        rcases eq_or_eq_neg_of_abs_eq hr with h1 | h1
        · exact Or.inl h1
        · exact Or.inr h1
      exact measure_mono_null hsub (Set.Finite.measure_zero (by simp) volume)
    simp_rw [h0]
    rw [lintegral_zero, mul_zero]
  have hae : (strictCloserSet q : Set (ℝ × ℝ)) =ᵐ[def1PlpIntensity lam]
      {q' : ℝ × ℝ | |q'.2| ≤ s * |cos q'.1|} := by
    have hne_ae : ∀ᵐ q' ∂def1PlpIntensity lam, |q'.2| ≠ s * |cos q'.1| := by
      rw [ae_iff]
      simpa only [Classical.not_not] using hnull_eq
    filter_upwards [hne_ae] with q' hne
    have hlt_iff : q' ∈ strictCloserSet q ↔ |q'.2| < s * |cos q'.1| := by
      rw [mem_strictCloserSet_raw_iff]
      dsimp only [s]
      rw [xAxisIntersectionCoord_def, abs_div, div_mul_eq_mul_div, lt_div_iff₀ (abs_pos.mpr hq)]
    rw [hlt_iff]
    exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle hne⟩
  rw [measure_congr hae, def1PlpIntensity_abs_le_mul_abs_cos hlam (abs_nonneg _)]

/-! ## Gateway Coordinates and Union Length (`eq:gateway-coordinates`–`eq:gateway-support-2`) -/

/-- Line coordinate $q_0(p, \alpha) = -p \cot\alpha$ (`arXiv:2411.16441v3`,
eq. `eq:gateway-coordinates`). -/
noncomputable def gatewayQ0 (p α : ℝ) : ℝ :=
  if sin α = 0 then 0 else -p * cos α / sin α

theorem gatewayQ0_of_sin_ne {p α : ℝ} (h : sin α ≠ 0) :
    gatewayQ0 p α = -p * cos α / sin α := by
  simp [gatewayQ0, h]

theorem gatewayQ0_mul_left (c p α : ℝ) : gatewayQ0 (c * p) α = c * gatewayQ0 p α := by
  unfold gatewayQ0; split_ifs <;> ring

/-- Remaining one-turn budget $b_0(p, \alpha) = [t - |p| / |\sin\alpha|]_+$
(`arXiv:2411.16441v3`, eq. `eq:gateway-coordinates`). -/
noncomputable def gatewayB0 (t p α : ℝ) : ℝ :=
  if sin α = 0 then 0 else max 0 (t - |p| / |sin α|)

theorem gatewayB0_of_sin_ne {t p α : ℝ} (h : sin α ≠ 0) :
    gatewayB0 t p α = max 0 (t - |p| / |sin α|) := by
  simp [gatewayB0, h]

theorem gatewayB0_mul_sign {σ : ℝ} (hσ : |σ| = 1) (t p α : ℝ) :
    gatewayB0 t (σ * p) α = gatewayB0 t p α := by
  unfold gatewayB0; rw [abs_mul, hσ, one_mul]

/-- Distance coordinate $v_{\mathrm{G}}(p, \alpha; s, \gamma) = (p + s\sin\alpha) /
\sin(\gamma - \alpha)$ along the gateway line (`arXiv:2411.16441v3`,
eq. `eq:gateway-coordinates`). -/
noncomputable def gatewayVG (p α s γ : ℝ) : ℝ :=
  if sin (γ - α) = 0 then 0 else (p + s * sin α) / sin (γ - α)

theorem gatewayVG_of_sin_ne {p α s γ : ℝ} (h : sin (γ - α) ≠ 0) :
    gatewayVG p α s γ = (p + s * sin α) / sin (γ - α) := by
  simp [gatewayVG, h]

/-- Remaining gateway-mediated budget $b_{\mathrm{G}}(p, \alpha; s, \gamma) =
[t - s - |v_{\mathrm{G}}|]_+$ (`arXiv:2411.16441v3`, eq. `eq:gateway-coordinates`). -/
noncomputable def gatewayBG (t p α s γ : ℝ) : ℝ :=
  if sin (γ - α) = 0 then 0 else max 0 (t - s - |gatewayVG p α s γ|)

theorem gatewayBG_of_sin_ne {t p α s γ : ℝ} (h : sin (γ - α) ≠ 0) :
    gatewayBG t p α s γ = max 0 (t - s - |gatewayVG p α s γ|) := by
  simp [gatewayBG, h]

/-- Line coordinate $q_{\mathrm{G}}(p, \alpha; s, \gamma) = s\cos\alpha +
v_{\mathrm{G}}\cos(\gamma - \alpha)$ (`arXiv:2411.16441v3`, eq. `eq:gateway-coordinates`). -/
noncomputable def gatewayQG (p α s γ : ℝ) : ℝ :=
  s * cos α + gatewayVG p α s γ * cos (γ - α)

theorem gatewayQG_eq (p α s γ : ℝ) :
    gatewayQG p α s γ = s * cos α + gatewayVG p α s γ * cos (γ - α) := by
  unfold gatewayQG; rfl

/-- One-turn reachable coordinate interval $I_0 = [q_0 - b_0, q_0 + b_0]$
(`arXiv:2411.16441v3`, eq. `eq:gateway-union-length`). -/
noncomputable def gatewayInterval0 (t p α : ℝ) : Set ℝ :=
  Icc (gatewayQ0 p α - gatewayB0 t p α) (gatewayQ0 p α + gatewayB0 t p α)

theorem gatewayInterval0_def (t p α : ℝ) :
    gatewayInterval0 t p α =
      Icc (gatewayQ0 p α - gatewayB0 t p α) (gatewayQ0 p α + gatewayB0 t p α) := by
  unfold gatewayInterval0; rfl

theorem mem_gatewayInterval0_iff {t p α u : ℝ} :
    u ∈ gatewayInterval0 t p α ↔
      gatewayQ0 p α - gatewayB0 t p α ≤ u ∧ u ≤ gatewayQ0 p α + gatewayB0 t p α := by
  unfold gatewayInterval0; exact mem_Icc

/-- Gateway-mediated reachable coordinate interval
$I_{\mathrm{G}} = [q_{\mathrm{G}} - b_{\mathrm{G}}, q_{\mathrm{G}} + b_{\mathrm{G}}]$
(`arXiv:2411.16441v3`, eq. `eq:gateway-union-length`). -/
noncomputable def gatewayIntervalG (t p α s γ : ℝ) : Set ℝ :=
  Icc (gatewayQG p α s γ - gatewayBG t p α s γ) (gatewayQG p α s γ + gatewayBG t p α s γ)

theorem gatewayIntervalG_def (t p α s γ : ℝ) :
    gatewayIntervalG t p α s γ =
      Icc (gatewayQG p α s γ - gatewayBG t p α s γ) (gatewayQG p α s γ + gatewayBG t p α s γ) := by
  unfold gatewayIntervalG; rfl

theorem mem_gatewayIntervalG_iff {t p α s γ u : ℝ} :
    u ∈ gatewayIntervalG t p α s γ ↔
      gatewayQG p α s γ - gatewayBG t p α s γ ≤ u ∧
        u ≤ gatewayQG p α s γ + gatewayBG t p α s γ := by
  unfold gatewayIntervalG; exact mem_Icc

/-- Explicit union length
$\ell_{\mathrm{G}}(t; p, \alpha, s, \gamma) = 2 b_0 + 2 b_{\mathrm{G}} -
[\min(q_0 + b_0, q_{\mathrm{G}} + b_{\mathrm{G}}) -
\max(q_0 - b_0, q_{\mathrm{G}} - b_{\mathrm{G}})]_+$
(`arXiv:2411.16441v3`, eq. `eq:gateway-union-explicit`). -/
noncomputable def gatewayUnionLength (t p α s γ : ℝ) : ℝ :=
  let b0 := gatewayB0 t p α
  let bG := gatewayBG t p α s γ
  let q0 := gatewayQ0 p α
  let qG := gatewayQG p α s γ
  2 * b0 + 2 * bG - max 0 (min (q0 + b0) (qG + bG) - max (q0 - b0) (qG - bG))

theorem gatewayB0_nonneg (t p α : ℝ) : 0 ≤ gatewayB0 t p α := by
  unfold gatewayB0; split_ifs <;> [exact le_rfl; exact le_max_left 0 _]

theorem gatewayBG_nonneg (t p α s γ : ℝ) : 0 ≤ gatewayBG t p α s γ := by
  unfold gatewayBG; split_ifs <;> [exact le_rfl; exact le_max_left 0 _]

theorem gatewayUnionLength_nonneg (t p α s γ : ℝ) : 0 ≤ gatewayUnionLength t p α s γ := by
  unfold gatewayUnionLength; dsimp only
  have hb0 := gatewayB0_nonneg t p α; have hbG := gatewayBG_nonneg t p α s γ
  have h1 := min_le_left (gatewayQ0 p α + gatewayB0 t p α) (gatewayQG p α s γ + gatewayBG t p α s γ)
  have h2 := le_max_left (gatewayQ0 p α - gatewayB0 t p α) (gatewayQG p α s γ - gatewayBG t p α s γ)
  have hmax : max 0 (min (gatewayQ0 p α + gatewayB0 t p α)
      (gatewayQG p α s γ + gatewayBG t p α s γ) -
      max (gatewayQ0 p α - gatewayB0 t p α) (gatewayQG p α s γ - gatewayBG t p α s γ)) ≤
      2 * gatewayB0 t p α := max_le (by linarith) (by linarith)
  linarith

theorem gatewayUnionLength_le_sum (t p α s γ : ℝ) :
    gatewayUnionLength t p α s γ ≤ 2 * gatewayB0 t p α + 2 * gatewayBG t p α s γ := by
  unfold gatewayUnionLength; dsimp only
  linarith [le_max_left (0 : ℝ) (min (gatewayQ0 p α + gatewayB0 t p α)
    (gatewayQG p α s γ + gatewayBG t p α s γ) -
    max (gatewayQ0 p α - gatewayB0 t p α) (gatewayQG p α s γ - gatewayBG t p α s γ))]

/-- **Equivalence of eqs. `eq:gateway-union-length` and `eq:gateway-union-explicit`**:
$\mathrm{length}(I_0 \cup I_{\mathrm{G}}) = \ell_{\mathrm{G}}$. -/
theorem gatewayUnionLength_eq_volume_union (t p α s γ : ℝ) :
    ENNReal.ofReal (gatewayUnionLength t p α s γ) =
      volume (gatewayInterval0 t p α ∪ gatewayIntervalG t p α s γ) := by
  let q0 := gatewayQ0 p α; let b0 := gatewayB0 t p α
  let qG := gatewayQG p α s γ; let bG := gatewayBG t p α s γ
  have hb0 := gatewayB0_nonneg t p α; have hbG := gatewayBG_nonneg t p α s γ
  let I0 : Set ℝ := Icc (q0 - b0) (q0 + b0); let IG : Set ℝ := Icc (qG - bG) (qG + bG)
  have hvol0 : volume I0 = ENNReal.ofReal (2 * b0) := by rw [Real.volume_Icc]; congr 1; ring
  have hvolG : volume IG = ENNReal.ofReal (2 * bG) := by rw [Real.volume_Icc]; congr 1; ring
  have hvol_inter :
      volume (I0 ∩ IG) =
        ENNReal.ofReal (max 0 (min (q0 + b0) (qG + bG) - max (q0 - b0) (qG - bG))) := by
    rw [show I0 ∩ IG = Icc (max (q0 - b0) (qG - bG)) (min (q0 + b0) (qG + bG)) from Icc_inter_Icc,
      Real.volume_Icc]
    by_cases h : 0 ≤ min (q0 + b0) (qG + bG) - max (q0 - b0) (qG - bG)
    · rw [max_eq_right h]
    · have hle := le_of_not_ge h
      rw [max_eq_left hle, ENNReal.ofReal_of_nonpos hle, ENNReal.ofReal_zero]
  have hadd := measure_union_add_inter (μ := (volume : Measure ℝ)) I0
    (measurableSet_Icc (a := qG - bG) (b := qG + bG))
  have hsum_eq :
      ENNReal.ofReal (gatewayUnionLength t p α s γ) + volume (I0 ∩ IG) =
        volume I0 + volume IG := by
    rw [hvol_inter, hvol0, hvolG,
      ← ENNReal.ofReal_add (gatewayUnionLength_nonneg t p α s γ) (le_max_left 0 _),
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; unfold gatewayUnionLength; dsimp only [q0, b0, qG, bG]; ring
  have hfin_inter : volume (I0 ∩ IG) ≠ ∞ := by rw [hvol_inter]; exact ENNReal.ofReal_ne_top
  rw [gatewayInterval0_def, gatewayIntervalG_def]
  exact (ENNReal.add_left_inj hfin_inter).mp (hsum_eq.trans hadd.symm)

@[fun_prop]
theorem measurable_gatewayUnionLength :
    Measurable fun x : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      gatewayUnionLength x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have hm_q0 : Measurable fun x : ℝ × ℝ × ℝ × ℝ × ℝ ↦ gatewayQ0 x.2.1 x.2.2.1 := by
    unfold gatewayQ0
    exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
      measurable_const (by fun_prop)
  have hm_b0 : Measurable fun x : ℝ × ℝ × ℝ × ℝ × ℝ ↦ gatewayB0 x.1 x.2.1 x.2.2.1 := by
    unfold gatewayB0
    exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
      measurable_const (by fun_prop)
  have hm_vG : Measurable fun x : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      gatewayVG x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
    unfold gatewayVG
    exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
      measurable_const (by fun_prop)
  have hm_bG : Measurable fun x : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      gatewayBG x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
    unfold gatewayBG
    exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
      measurable_const (measurable_const.max
        ((by fun_prop : Measurable fun x : ℝ × ℝ × ℝ × ℝ × ℝ ↦ x.1 - x.2.2.2.1).sub
          (continuous_abs.measurable.comp hm_vG)))
  have hm_qG : Measurable fun x : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      gatewayQG x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
    unfold gatewayQG
    exact (by fun_prop : Measurable fun x : ℝ × ℝ × ℝ × ℝ × ℝ ↦ x.2.2.2.1 * cos x.2.2.1).add
      (hm_vG.mul
        (by fun_prop : Measurable fun x : ℝ × ℝ × ℝ × ℝ × ℝ ↦ cos (x.2.2.2.2 - x.2.2.1)))
  unfold gatewayUnionLength; dsimp only
  exact ((hm_b0.const_mul 2).add (hm_bG.const_mul 2)).sub
    (measurable_const.max (((hm_q0.add hm_b0).min (hm_qG.add hm_bG)).sub
      ((hm_q0.sub hm_b0).max (hm_qG.sub hm_bG))))

/-- **Support condition** (`arXiv:2411.16441v3`,
eqs. `eq:gateway-support-1`–`eq:gateway-support-2`):
Outside $|p| \le t|\sin\alpha|$ and $|p + s\sin\alpha| \le (t - s)|\sin(\gamma - \alpha)|$,
$\ell_{\mathrm{G}} = 0$. -/
theorem gatewayUnionLength_eq_zero_of_outside_support {t p α s γ : ℝ}
    (h1 : t * |sin α| < |p|) (h2 : (t - s) * |sin (γ - α)| < |p + s * sin α|) :
    gatewayUnionLength t p α s γ = 0 := by
  have hb0 : gatewayB0 t p α = 0 := by
    unfold gatewayB0; split_ifs with hsin
    · rfl
    · exact max_eq_left (by linarith [(lt_div_iff₀ (abs_pos.mpr hsin)).mpr h1])
  have hbG : gatewayBG t p α s γ = 0 := by
    unfold gatewayBG gatewayVG; split_ifs with hsin
    · rfl
    · rw [abs_div]; exact max_eq_left (by linarith [(lt_div_iff₀ (abs_pos.mpr hsin)).mpr h2])
  have hle := gatewayUnionLength_le_sum t p α s γ; rw [hb0, hbG] at hle
  linarith [gatewayUnionLength_nonneg t p α s γ]

/-- For $0 \le s \le t$ and $|p| > t$, $\ell_{\mathrm{G}}(t; p, \alpha, s, \gamma) = 0$. -/
theorem gatewayUnionLength_eq_zero_of_abs_gt {t p α s γ : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hp : t < |p|) :
    gatewayUnionLength t p α s γ = 0 := by
  have h1 : t * |sin α| < |p| :=
    (mul_le_mul_of_nonneg_left (abs_sin_le_one α) (hs.trans hst)).trans_lt (by simpa using hp)
  have h2 : (t - s) * |sin (γ - α)| < |p + s * sin α| := by
    have htri : |p| - s * |sin α| ≤ |p + s * sin α| := by
      have h := abs_add_le (p + s * sin α) (-(s * sin α))
      simp only [add_neg_cancel_right, abs_neg, abs_mul, abs_of_nonneg hs] at h; linarith
    have hsin1 : s * |sin α| ≤ s := by simpa using mul_le_mul_of_nonneg_left (abs_sin_le_one α) hs
    have hsin2 : (t - s) * |sin (γ - α)| ≤ t - s := by
      simpa using mul_le_mul_of_nonneg_left (abs_sin_le_one (γ - α)) (sub_nonneg.mpr hst)
    linarith
  exact gatewayUnionLength_eq_zero_of_outside_support h1 h2

/-- Symmetry of $\ell_{\mathrm{G}}$ under reflection across $L_0$: $(\alpha, \gamma) \mapsto
(\pi - \alpha, \pi - \gamma)$. -/
theorem gatewayUnionLength_pi_sub (t p α s γ : ℝ) :
    gatewayUnionLength t p (π - α) s (π - γ) = gatewayUnionLength t p α s γ := by
  have hq0 : gatewayQ0 p (π - α) = -gatewayQ0 p α := by
    unfold gatewayQ0; rw [sin_pi_sub, cos_pi_sub]; split_ifs <;> [simp; ring]
  have hb0 : gatewayB0 t p (π - α) = gatewayB0 t p α := by unfold gatewayB0; rw [sin_pi_sub]
  have hdiff : π - γ - (π - α) = -(γ - α) := by ring
  have hvG : gatewayVG p (π - α) s (π - γ) = -gatewayVG p α s γ := by
    unfold gatewayVG; rw [hdiff, sin_neg, sin_pi_sub]
    by_cases h : sin (γ - α) = 0
    · simp [h]
    · simp [h, div_neg]
  have hbG : gatewayBG t p (π - α) s (π - γ) = gatewayBG t p α s γ := by
    unfold gatewayBG; rw [hdiff, sin_neg, hvG, abs_neg]
    by_cases h : sin (γ - α) = 0
    · simp [h]
    · simp [h]
  have hqG : gatewayQG p (π - α) s (π - γ) = -gatewayQG p α s γ := by
    unfold gatewayQG; rw [cos_pi_sub, hdiff, cos_neg, hvG]; ring
  unfold gatewayUnionLength; dsimp only; rw [hq0, hb0, hqG, hbG]
  have hmin (a b : ℝ) : min (-a) (-b) = -max a b := by
    rcases le_total a b with h | h
    · rw [min_eq_right (neg_le_neg h), max_eq_right h]
    · rw [min_eq_left (neg_le_neg h), max_eq_left h]
  have hmax (a b : ℝ) : max (-a) (-b) = -min a b := by
    rcases le_total a b with h | h
    · rw [max_eq_left (neg_le_neg h), min_eq_left h]
    · rw [max_eq_right (neg_le_neg h), min_eq_right h]
  have hm1 : min (-gatewayQ0 p α + gatewayB0 t p α) (-gatewayQG p α s γ + gatewayBG t p α s γ) =
      -max (gatewayQ0 p α - gatewayB0 t p α) (gatewayQG p α s γ - gatewayBG t p α s γ) := by
    rw [← hmin]; congr 1 <;> ring
  have hm2 : max (-gatewayQ0 p α - gatewayB0 t p α) (-gatewayQG p α s γ - gatewayBG t p α s γ) =
      -min (gatewayQ0 p α + gatewayB0 t p α) (gatewayQG p α s γ + gatewayBG t p α s γ) := by
    rw [← hmax]; congr 1 <;> ring
  rw [hm1, hm2]; congr 1; congr 1; ring

/-- Linear scaling of $\ell_{\mathrm{G}}$ by any positive factor $c > 0$ (used in Remark 5.3). -/
theorem gatewayUnionLength_scale_mul {c : ℝ} (hc : 0 < c) (t z α s γ : ℝ) :
    gatewayUnionLength (c * t) (c * z) α (c * s) γ = c * gatewayUnionLength t z α s γ := by
  have hq0 := gatewayQ0_mul_left c z α
  have hb0 : gatewayB0 (c * t) (c * z) α = c * gatewayB0 t z α := by
    unfold gatewayB0; split_ifs with h
    · simp
    · rw [abs_mul, abs_of_pos hc, mul_div_assoc, ← mul_sub, mul_max_of_nonneg _ _ hc.le, mul_zero]
  have hvG : gatewayVG (c * z) α (c * s) γ = c * gatewayVG z α s γ := by
    unfold gatewayVG; split_ifs <;> [simp; rw [mul_assoc, ← mul_add, mul_div_assoc]]
  have hbG : gatewayBG (c * t) (c * z) α (c * s) γ = c * gatewayBG t z α s γ := by
    unfold gatewayBG; split_ifs with h
    · simp
    · rw [hvG, abs_mul, abs_of_pos hc,
        show c * t - c * s - c * |gatewayVG z α s γ| = c * (t - s - |gatewayVG z α s γ|) by ring,
        mul_max_of_nonneg _ _ hc.le, mul_zero]
  have hqG : gatewayQG (c * z) α (c * s) γ = c * gatewayQG z α s γ := by
    unfold gatewayQG; rw [hvG]; ring
  unfold gatewayUnionLength; dsimp only; rw [hq0, hb0, hqG, hbG]
  have hmin : min (c * gatewayQ0 z α + c * gatewayB0 t z α)
      (c * gatewayQG z α s γ + c * gatewayBG t z α s γ) =
      c * min (gatewayQ0 z α + gatewayB0 t z α) (gatewayQG z α s γ + gatewayBG t z α s γ) := by
    rw [← mul_add, ← mul_add, mul_min_of_nonneg _ _ hc.le]
  have hmax : max (c * gatewayQ0 z α - c * gatewayB0 t z α)
      (c * gatewayQG z α s γ - c * gatewayBG t z α s γ) =
      c * max (gatewayQ0 z α - gatewayB0 t z α) (gatewayQG z α s γ - gatewayBG t z α s γ) := by
    rw [← mul_sub, ← mul_sub, mul_max_of_nonneg _ _ hc.le]
  have hmax0 : max (0 : ℝ)
      (c * min (gatewayQ0 z α + gatewayB0 t z α) (gatewayQG z α s γ + gatewayBG t z α s γ) -
        c * max (gatewayQ0 z α - gatewayB0 t z α) (gatewayQG z α s γ - gatewayBG t z α s γ)) =
      c * max 0 (min (gatewayQ0 z α + gatewayB0 t z α) (gatewayQG z α s γ + gatewayBG t z α s γ) -
        max (gatewayQ0 z α - gatewayB0 t z α) (gatewayQG z α s γ - gatewayBG t z α s γ)) := by
    conv_rhs => rw [mul_max_of_nonneg _ _ hc.le, mul_zero, mul_sub]
  rw [hmin, hmax, hmax0]; ring

end Papers.arxiv_2411_16441
