module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Kleer, Johan S. H. van Leeuwaarden,
   Bas Verseveldt, "Distribution-free expectation operators for robust pricing and stocking with
   heavy-tailed demand", arXiv:2409.17962, https://arxiv.org/abs/2409.17962. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17962.MadReduction
public import PaperLib.Probability.Concentration.Cantelli

import TauCeti.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope

/-!
# Conditional Expectations and Tail Bounds (Sections 3.1–3.2)

Formalizes Sections 3.1–3.2 of Kleer, van Leeuwaarden, and Verseveldt (`arXiv:2409.17962`).

## Main declarations

- `Papers.arxiv_2409_17962.isAssPhi_rpow_sub`,
  `Papers.arxiv_2409_17962.isNormalizedPhi_rpow_sub`,
  `Papers.arxiv_2409_17962.integrable_id_rpow_sub`,
  `Papers.arxiv_2409_17962.pos_probReal_Ici_of_lt_mean`,
  `Papers.arxiv_2409_17962.integral_cond_Ici_twoPointLaw`
- `Papers.arxiv_2409_17962.integral_cond_Ici_le`,
  `Papers.arxiv_2409_17962.sSup_integral_cond_Ici_eq`,
  `Papers.arxiv_2409_17962.sSup_integral_cond_Ici_power_eq`,
  `Papers.arxiv_2409_17962.sSup_integral_cond_Ici_variance_eq`,
  `Papers.arxiv_2409_17962.sSup_integral_cond_Ici_mad_eq`,
  `Papers.arxiv_2409_17962.not_bddAbove_integral_cond_Ici_mad_of_ge`
- `Papers.arxiv_2409_17962.probReal_Ici_ge`,
  `Papers.arxiv_2409_17962.sInf_probReal_Ici_eq`,
  `Papers.arxiv_2409_17962.sInf_probReal_Ici_power_eq`,
  `Papers.arxiv_2409_17962.sInf_probReal_Ici_variance_eq`,
  `Papers.arxiv_2409_17962.sInf_probReal_Ici_mad_eq`

## Source correspondence (`FundamentalQuantities.tex`)

- Sec. 3.1 (`L9`, `thm:cond` `L12-54`, `pthpowercondexpec` `L58-68`, Mallows–Richter `L69-74`,
  `thmmaddd` `L76-92`): `integral_cond_Ici_le`, `tendsto_integral_cond_Ici_twoPointLaw`,
  `sSup_integral_cond_Ici_eq`, `tendsto_integral_cond_Ici_twoPointLaw_of_ge_mean`,
  `sSup_integral_cond_Ici_eq_of_ge_mean`, `twoPointDispersion_rpow_eq_iff`,
  `existsUnique_rpow_cond_root`, `twoPointRight_rpow_eq_add`, `integral_cond_Ici_power_le`,
  `sSup_integral_cond_Ici_power_eq`, `integral_cond_Ici_variance_le`,
  `sSup_integral_cond_Ici_variance_eq`, `madTwoPointRight_eq_add_div`, `integral_cond_Ici_mad_le`,
  `tendsto_integral_cond_Ici_mad_twoPointLaw`, `sSup_integral_cond_Ici_mad_eq`,
  `tendsto_integral_cond_Ici_mad_atTop_of_ge`, `not_bddAbove_integral_cond_Ici_mad_of_ge`.
- Sec. 3.2 (`L112`, `thm:tail` `L114-135`, `pthpowertailbound` `L138-151`, Cantelli `L152-155`,
  MAD `L156-163`): `probReal_Ici_ge`, `tendsto_probReal_Ici_twoPointLaw`, `sInf_probReal_Ici_eq`,
  `tendsto_probReal_Ici_twoPointLaw_zero_of_ge_mean`, `sInf_probReal_Ici_eq_zero_of_ge_mean`,
  `probReal_Ici_power_ge`, `sInf_probReal_Ici_power_eq`, `memLp_id_of_mem_varianceAmbiguity`,
  `probReal_Ici_variance_ge`, `sInf_probReal_Ici_variance_eq`,
  `cantelliExtremalMeasure_map_sub_mem_varianceAmbiguity`,
  `cantelliExtremalMeasure_map_sub_real_Ioi`, `probReal_Ici_mad_ge`,
  `tendsto_probReal_Ici_mad_twoPointLaw`, `sInf_probReal_Ici_mad_eq`.

## Formalization Notes

None (`FundamentalQuantities.tex:78` states `0 ≤ d < 2μ`; `thmmaddd` holds for all `0 ≤ d`,
`t < μ - d / 2`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2409_17962

/-! ### Power dispersion conditions and conditional support helpers -/

/-- For `1 < p`, `x ↦ |x - μ| ^ p` satisfies `IsAssPhi μ`. -/
theorem isAssPhi_rpow_sub (μ : ℝ) {p : ℝ} (hp : 1 < p) :
    IsAssPhi μ (fun x ↦ |x - μ| ^ p) := by
  rw [IsAssPhi_def]
  have hsc := TauCeti.strictConvexOn_norm_rpow (E := ℝ) hp
  refine ⟨⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩, fun x hx ↦ ?_, ?_⟩
  · have h := hsc.2 (mem_univ (x - μ)) (mem_univ (y - μ)) (fun h ↦ hxy (by linarith)) ha hb hab
    simp only [Real.norm_eq_abs, smul_eq_mul] at h ⊢
    rwa [show a * (x - μ) + b * (y - μ) = a * x + b * y - μ by linear_combination -μ * hab] at h
  · rcases lt_or_gt_of_ne hx with hlt | hgt
    · refine (((Real.hasDerivAt_rpow_const (x := μ - x) (p := p)
        (Or.inl (sub_pos.mpr hlt).ne')).comp x
        ((hasDerivAt_const x μ).sub (hasDerivAt_id x))).differentiableAt.congr_of_eventuallyEq ?_)
      filter_upwards [Iio_mem_nhds hlt] with y hy
      change |y - μ| ^ p = (μ - y) ^ p; rw [abs_of_neg (sub_neg.mpr hy), neg_sub]
    · refine (((Real.hasDerivAt_rpow_const (x := x - μ) (p := p)
        (Or.inl (sub_pos.mpr hgt).ne')).comp x
        ((hasDerivAt_id x).sub_const μ)).differentiableAt.congr_of_eventuallyEq ?_)
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      change |y - μ| ^ p = (y - μ) ^ p; rw [abs_of_pos (sub_pos.mpr hy)]
  · have hnorm : Tendsto (fun x : ℝ ↦ |x|) (cocompact ℝ) atTop :=
      (tendsto_norm_cocompact_atTop (E := ℝ)).congr fun x ↦ Real.norm_eq_abs x
    refine tendsto_atTop_mono' _ ?_
      (((tendsto_rpow_atTop (sub_pos.mpr hp)).comp hnorm).const_mul_atTop
        (by positivity : 0 < (2 : ℝ) ^ (-p)))
    filter_upwards [hnorm.eventually_ge_atTop (max 1 (2 * |μ|))] with x hx
    have hxpos : 0 < |x| := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hx)
    have hpow : (|x| / 2) ^ p ≤ |x - μ| ^ p := Real.rpow_le_rpow (by positivity)
      (by linarith [abs_sub_abs_le_abs_sub x μ, (le_max_right (1 : ℝ) (2 * |μ|)).trans hx])
      (by linarith)
    have hrew : (2 : ℝ) ^ (-p) * |x| ^ (p - 1) = (|x| / 2) ^ p / |x| := by
      rw [Real.rpow_sub hxpos, Real.rpow_one, Real.div_rpow (abs_nonneg _) zero_le_two,
        Real.rpow_neg zero_le_two]; ring
    rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hrew ▸ div_le_div_of_nonneg_right hpow hxpos.le

/-- For `1 < p`, `x ↦ |x - μ| ^ p` satisfies `IsNormalizedPhi μ`. -/
theorem isNormalizedPhi_rpow_sub (μ : ℝ) {p : ℝ} (hp : 1 < p) :
    IsNormalizedPhi μ (fun x ↦ |x - μ| ^ p) :=
  IsNormalizedPhi_def _ _ ▸ ⟨isAssPhi_rpow_sub μ hp,
    by simp [Real.zero_rpow (by linarith : p ≠ 0)], fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _⟩

/-- On a finite measure, `Integrable (|· - μ| ^ p) P` (`1 ≤ p`) implies `Integrable id P`. -/
theorem integrable_id_rpow_sub {P : Measure ℝ} [IsFiniteMeasure P] (μ : ℝ) {p : ℝ} (hp : 1 ≤ p)
    (hφ : Integrable (fun x : ℝ ↦ |x - μ| ^ p) P) : Integrable id P := by
  refine (((integrable_const (1 : ℝ)).add hφ).add (integrable_const |μ|)).mono'
    measurable_id.aestronglyMeasurable (ae_of_all P fun x ↦ ?_)
  dsimp only [Pi.add_apply, id_eq, Real.norm_eq_abs]
  have h1 : |x - μ| ≤ 1 + |x - μ| ^ p := by
    rcases le_or_gt |x - μ| 1 with hle | hgt
    · exact hle.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
    · exact (Real.rpow_one |x - μ| ▸ Real.rpow_le_rpow_of_exponent_le hgt.le hp).trans
        (le_add_of_nonneg_left zero_le_one)
  linarith [show |x| ≤ |x - μ| + |μ| by simpa only [sub_add_cancel] using abs_add_le (x - μ) μ]

private lemma integral_mem_real_ctb {s : Set ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]
    (hs : Convex ℝ s) (h_ae : ∀ᵐ x ∂P, x ∈ s) (hid : Integrable id P) : (∫ x, x ∂P) ∈ s := by
  have hid' : Integrable (fun x : ℝ ↦ x) P := hid
  set μ := ∫ x, x ∂P; by_contra hμ
  have hsplit : (∀ x ∈ s, x < μ) ∨ (∀ x ∈ s, μ < x) := by
    by_contra h; push Not at h; obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := h
    exact hμ (hs.ordConnected.out hb ha ⟨hb', ha'⟩)
  have hpos : ∀ {f : ℝ → ℝ}, Integrable f P → (∀ᵐ x ∂P, 0 < f x) → 0 < ∫ x, f x ∂P := fun hf h0 ↦
    lt_of_le_of_ne (integral_nonneg_of_ae (h0.mono fun _ h ↦ h.le)) fun h ↦ by
      have h0' := (integral_eq_zero_iff_of_nonneg_ae (h0.mono fun _ h ↦ h.le) hf).mp h.symm
      obtain ⟨x, hx1, hx2⟩ := (h0.and h0').exists; exact hx1.ne' hx2
  rcases hsplit with hlt | hgt
  · linarith [hpos (f := fun x ↦ μ - x) ((integrable_const μ).sub hid')
        (h_ae.mono fun x hx ↦ sub_pos.mpr (hlt x hx)),
      show ∫ x, (μ - x) ∂P = 0 by rw [integral_sub (integrable_const μ) hid', integral_const,
        probReal_univ, smul_eq_mul, one_mul, sub_self]]
  · linarith [hpos (f := fun x ↦ x - μ) (hid'.sub (integrable_const μ))
        (h_ae.mono fun x hx ↦ sub_pos.mpr (hgt x hx)),
      show ∫ x, (x - μ) ∂P = 0 by rw [integral_sub hid' (integrable_const μ), integral_const,
        probReal_univ, smul_eq_mul, one_mul, sub_self]]

private lemma exists_affine_le_of_mem_interior_ctb {s : Set ℝ} {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ConvexOn ℝ s f) (hx₀ : x₀ ∈ interior s) :
    ∃ m : ℝ, ∀ x ∈ s, f x₀ + m * (x - x₀) ≤ f x := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  have hl : x₀ - ε / 2 ∈ s := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have hr : x₀ + ε / 2 ∈ s := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith
  have hx₀s : x₀ ∈ s := interior_subset hx₀
  let S : Set ℝ := (fun y ↦ (f y - f x₀) / (y - x₀)) '' {y ∈ s | y < x₀}
  have hne : S.Nonempty := ⟨_, x₀ - ε / 2, ⟨hl, by linarith⟩, rfl⟩
  have hbdd : BddAbove S := ⟨(f (x₀ + ε / 2) - f x₀) / (x₀ + ε / 2 - x₀), by
    rintro _ ⟨y, ⟨hy, hylt⟩, rfl⟩
    exact hf.secant_mono hx₀s hy hr hylt.ne (by linarith) (by linarith)⟩
  refine ⟨sSup S, fun x hx ↦ ?_⟩
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · have hle : (f x - f x₀) / (x - x₀) ≤ sSup S := le_csSup hbdd ⟨x, ⟨hx, hlt⟩, rfl⟩
    have hneg : x - x₀ < 0 := sub_neg.mpr hlt
    nlinarith [mul_le_mul_of_nonpos_right hle hneg.le, div_mul_cancel₀ (f x - f x₀) hneg.ne]
  · simp
  · have hge : sSup S ≤ (f x - f x₀) / (x - x₀) := csSup_le hne <| by
      rintro _ ⟨y, ⟨hy, hylt⟩, rfl⟩
      exact hf.secant_mono hx₀s hy hx hylt.ne hgt.ne' (hylt.trans hgt).le
    have hpos : 0 < x - x₀ := sub_pos.mpr hgt
    nlinarith [mul_le_mul_of_nonneg_right hge hpos.le, div_mul_cancel₀ (f x - f x₀) hpos.ne']

private lemma map_integral_le_real_ctb {s : Set ℝ} {f : ℝ → ℝ} {P : Measure ℝ}
    [IsProbabilityMeasure P] (hf : ConvexOn ℝ s f) (h_ae : ∀ᵐ x ∂P, x ∈ s)
    (hid : Integrable id P) (hf_int : Integrable f P) : f (∫ x, x ∂P) ≤ ∫ x, f x ∂P := by
  have hid' : Integrable (fun x : ℝ ↦ x) P := hid
  set μ := ∫ x, x ∂P
  by_cases hμi : μ ∈ interior s
  · obtain ⟨m, hm⟩ := exists_affine_le_of_mem_interior_ctb hf hμi
    have hmul : Integrable (fun x ↦ m * (x - μ)) P := (hid'.sub (integrable_const μ)).const_mul m
    have hlin : Integrable (fun x ↦ f μ + m * (x - μ)) P := (integrable_const (f μ)).add hmul
    have hle := integral_mono_ae hlin hf_int (h_ae.mono fun x hx ↦ hm x hx)
    rw [integral_add (integrable_const (f μ)) hmul, integral_const, probReal_univ, smul_eq_mul,
      one_mul, integral_const_mul, integral_sub hid' (integrable_const μ), integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero, add_zero] at hle
    exact hle
  · have hside : (∀ x ∈ s, μ ≤ x) ∨ (∀ x ∈ s, x ≤ μ) := by
      by_contra h; push Not at h; obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := h
      exact hμi (mem_interior.mpr ⟨Ioo a b, fun y hy ↦ hf.1.ordConnected.out ha hb
        ⟨hy.1.le, hy.2.le⟩, isOpen_Ioo, ⟨ha', hb'⟩⟩)
    have hae_eq : (fun x ↦ x) =ᵐ[P] fun _ ↦ μ := by
      rcases hside with hge | hle
      · exact ((integral_eq_zero_iff_of_nonneg_ae (h_ae.mono fun x hx ↦ sub_nonneg.mpr (hge x hx))
          (hid'.sub (integrable_const μ))).mp (by rw [integral_sub hid' (integrable_const μ),
          integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self])).mono
          fun x hx ↦ sub_eq_zero.mp hx
      · exact ((integral_eq_zero_iff_of_nonneg_ae (h_ae.mono fun x hx ↦ sub_nonneg.mpr (hle x hx))
          ((integrable_const μ).sub hid')).mp (by rw [integral_sub (integrable_const μ) hid',
          integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self])).mono
          fun x hx ↦ (sub_eq_zero.mp hx).symm
    rw [integral_congr_ae (hae_eq.mono fun x hx ↦ congrArg f hx), integral_const,
      probReal_univ, smul_eq_mul, one_mul]

private lemma le_map_integral_real_ctb {s : Set ℝ} {f : ℝ → ℝ} {P : Measure ℝ}
    [IsProbabilityMeasure P] (hf : ConcaveOn ℝ s f) (h_ae : ∀ᵐ x ∂P, x ∈ s)
    (hid : Integrable id P) (hf_int : Integrable f P) : ∫ x, f x ∂P ≤ f (∫ x, x ∂P) := by
  have h := map_integral_le_real_ctb hf.neg h_ae hid hf_int.neg
  simpa [integral_neg] using h

/-- Under `∫ x, x ∂P = μ` and `t < μ`, `0 < P.real (Set.Ici t)` and `P (Set.Ici t) ≠ 0`. -/
theorem pos_probReal_Ici_of_lt_mean {P : Measure ℝ} [IsProbabilityMeasure P]
    (hid : Integrable id P) {μ t : ℝ} (hmean : (∫ x, x ∂P) = μ) (htμ : t < μ) :
    0 < P.real (Set.Ici t) ∧ P (Set.Ici t) ≠ 0 := by
  have hne : P (Set.Ici t) ≠ 0 := fun hzero ↦ by
    have hae : ∀ᵐ x ∂P, x ∈ Set.Iio t := by
      rw [ae_iff, show {x : ℝ | x ∉ Set.Iio t} = Set.Ici t by ext x; simp]; exact hzero
    exact not_lt.mpr htμ.le (hmean ▸ integral_mem_real_ctb (convex_Iio t) hae hid)
  exact ⟨by rw [measureReal_def]; exact ENNReal.toReal_pos hne (measure_ne_top P _), hne⟩

private lemma cond_integral_eq' {P : Measure ℝ} {s : Set ℝ} {f : ℝ → ℝ} :
    ∫ x, f x ∂P[|s] = (P.real s)⁻¹ * ∫ x in s, f x ∂P := by
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    measureReal_def]

private lemma integrable_cond' {P : Measure ℝ} {s : Set ℝ} (hs : P s ≠ 0) {f : ℝ → ℝ}
    (hf : Integrable f P) : Integrable f P[|s] := by
  rw [ProbabilityTheory.cond]; exact hf.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hs)

private lemma continuous_of_concaveOn_univ {ψ : ℝ → ℝ} (hconc : ConcaveOn ℝ Set.univ ψ) :
    Continuous ψ := by
  simpa only [Pi.neg_def, neg_neg] using
    (continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ hconc.neg)).neg

private lemma integrable_Ici_cond_of_concave_mono {P : Measure ℝ} [IsProbabilityMeasure P]
    {t : ℝ} (hs : P (Set.Ici t) ≠ 0) (hid : Integrable id P)
    {ψ : ℝ → ℝ} (hconc : ConcaveOn ℝ Set.univ ψ) (hmono : Monotone ψ) :
    Integrable ψ P[|Set.Ici t] := by
  have _ := cond_isProbabilityMeasure hs
  obtain ⟨m, hm⟩ := exists_affine_le_of_mem_interior_ctb hconc.neg (x₀ := t) (by simp)
  have hid' : Integrable (fun x : ℝ ↦ x) P[|Set.Ici t] := integrable_cond' hs hid
  refine ((integrable_const |ψ t|).add (((integrable_const (ψ t)).sub
    ((hid'.sub (integrable_const t)).const_mul m)).abs)).mono'
    (continuous_of_concaveOn_univ hconc).measurable.aestronglyMeasurable ?_
  filter_upwards [ae_cond_mem measurableSet_Ici] with x (hx : t ≤ x)
  have hhi : ψ x ≤ ψ t - m * (x - t) := by
    have := hm x (mem_univ x); simp only [Pi.neg_apply] at this; linarith
  rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply, Pi.sub_apply]
  exact ⟨by linarith [hmono hx, neg_abs_le (ψ t), abs_nonneg (ψ t - m * (x - t))],
    hhi.trans (le_add_of_nonneg_of_le (abs_nonneg _) (le_abs_self _))⟩

private lemma cond_Ici_id_eq_mean_of_Iio_zero {P : Measure ℝ} [IsProbabilityMeasure P]
    (hid : Integrable id P) {μ t : ℝ} (hmean : (∫ x, x ∂P) = μ) (hw1 : P.real (Set.Iio t) = 0) :
    ∫ x, x ∂P[|Set.Ici t] = μ := by
  have hP₁ : P (Set.Iio t) = 0 := (measureReal_eq_zero_iff (measure_ne_top P _)).mp hw1
  have hw2 : P.real (Set.Ici t) = 1 := by
    rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, hw1, sub_zero]
  have hsum : (∫ x in Set.Iio t, x ∂P) + ∫ x in Set.Ici t, x ∂P = ∫ x, x ∂P := by
    rw [← compl_Iio]; exact integral_add_compl measurableSet_Iio hid
  rw [cond_integral_eq', hw2, inv_one, one_mul]
  simp only [Measure.restrict_eq_zero.mpr hP₁, integral_zero_measure, zero_add] at hsum
  exact hsum.trans hmean

private lemma cond_means_dispersion_le {t μ s : ℝ} {φ : ℝ → ℝ} {P : Measure ℝ}
    [IsProbabilityMeasure P] (htμ : t < μ) (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hid : Integrable id P) (hmean : (∫ x, x ∂P) = μ) (hφ_int : Integrable φ P)
    (hφ_s : (∫ x, φ x ∂P) = s) (hw1_pos : 0 < P.real (Set.Iio t))
    (hw2_pos : 0 < P.real (Set.Ici t)) :
    (∫ x, x ∂P[|Set.Iio t]) < t ∧ t ≤ ∫ x, x ∂P[|Set.Ici t] ∧
      (∫ x, x ∂P[|Set.Iio t]) < μ ∧ μ < ∫ x, x ∂P[|Set.Ici t] ∧
      twoPointDispersion μ φ (∫ x, x ∂P[|Set.Iio t]) (∫ x, x ∂P[|Set.Ici t]) ≤ s := by
  have hP₁ : P (Set.Iio t) ≠ 0 := fun h ↦ by simp [measureReal_def, h] at hw1_pos
  have hP₂ : P (Set.Ici t) ≠ 0 := fun h ↦ by simp [measureReal_def, h] at hw2_pos
  have _ := cond_isProbabilityMeasure hP₁; have _ := cond_isProbabilityMeasure hP₂
  set w₁ := P.real (Set.Iio t); set w₂ := P.real (Set.Ici t)
  set v₁ := ∫ x, x ∂P[|Set.Iio t]; set v₂ := ∫ x, x ∂P[|Set.Ici t]
  have hv₁_lt : v₁ < t :=
    integral_mem_real_ctb (convex_Iio t) (ae_cond_mem measurableSet_Iio) (integrable_cond' hP₁ hid)
  have hv₂_ge : t ≤ v₂ :=
    integral_mem_real_ctb (convex_Ici t) (ae_cond_mem measurableSet_Ici) (integrable_cond' hP₂ hid)
  have h₁₂ : v₁ < v₂ := hv₁_lt.trans_le hv₂_ge
  have hw_sum : w₁ + w₂ = 1 := by
    dsimp [w₁, w₂]; rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]; ring
  have h_dec : ∀ f : ℝ → ℝ, Integrable f P →
      ∫ x, f x ∂P = w₁ * (∫ x, f x ∂P[|Set.Iio t]) + w₂ * (∫ x, f x ∂P[|Set.Ici t]) := fun f hf ↦ by
    rw [cond_integral_eq', cond_integral_eq', mul_inv_cancel_left₀ hw1_pos.ne',
      mul_inv_cancel_left₀ hw2_pos.ne', ← compl_Iio, integral_add_compl measurableSet_Iio hf]
  have hv_mean : w₁ * v₁ + w₂ * v₂ = μ := (h_dec id hid).symm.trans hmean
  have hw1_eq : w₁ = twoPointWeight₁ μ v₁ v₂ := by
    rw [twoPointWeight₁_apply, eq_div_iff (sub_ne_zero.mpr h₁₂.ne')]
    linear_combination v₂ * hw_sum - hv_mean
  have hw2_eq : w₂ = twoPointWeight₂ μ v₁ v₂ := by
    rw [twoPointWeight₂_apply, eq_div_iff (sub_ne_zero.mpr h₁₂.ne')]
    linear_combination hv_mean - v₁ * hw_sum
  refine ⟨hv₁_lt, hv₂_ge, hv₁_lt.trans htμ, ?_, ?_⟩
  · nlinarith [show v₂ - μ = w₁ * (v₂ - v₁) by linear_combination hv_mean - v₂ * hw_sum]
  · rw [twoPointDispersion_apply, ← hw1_eq, ← hw2_eq, ← hφ_s, h_dec φ hφ_int]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (map_integral_le_real_ctb hφ_conv (ae_of_all _ fun _ ↦ mem_univ _)
        (integrable_cond' hP₁ hid) (integrable_cond' hP₁ hφ_int)) hw1_pos.le)
      (mul_le_mul_of_nonneg_left (map_integral_le_real_ctb hφ_conv (ae_of_all _ fun _ ↦ mem_univ _)
        (integrable_cond' hP₂ hid) (integrable_cond' hP₂ hφ_int)) hw2_pos.le)

private lemma dirac_mem_meanDispersionAmbiguity (μ : ℝ) {φ : ℝ → ℝ} (hφ0 : φ μ = 0) :
    Measure.dirac μ ∈ meanDispersionAmbiguity μ 0 φ :=
  mem_meanDispersionAmbiguity_iff.mpr ⟨Measure.dirac.isProbabilityMeasure,
    integrable_dirac (by simp), by simp, integrable_dirac (by simp), by simp [hφ0]⟩

private lemma dirac_real_Ici {μ t : ℝ} (htμ : t ≤ μ) : (Measure.dirac μ).real (Set.Ici t) = 1 := by
  simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici, htμ]

private lemma rpow_zero_lt {p s : ℝ} (hp : 1 < p) (hs : 0 < s) (μ : ℝ) :
    (fun x : ℝ ↦ |x - μ| ^ p) μ < s ^ p := by
  simp [Real.zero_rpow (by linarith : p ≠ 0), Real.rpow_pos_of_pos hs]

private lemma sSup_eq_of_le_of_tendsto {S : Set ℝ} {b : ℝ} {l : Filter ℝ} [l.NeBot]
    {f : ℝ → ℝ} (hne : S.Nonempty) (hup : ∀ y ∈ S, y ≤ b)
    (htend : Tendsto f l (𝓝 b)) (hev : ∀ᶠ x in l, f x ∈ S) : sSup S = b :=
  le_antisymm (csSup_le hne hup) (le_of_tendsto htend (hev.mono fun _ hx ↦ le_csSup ⟨b, hup⟩ hx))

private lemma sInf_eq_of_le_of_tendsto {S : Set ℝ} {b : ℝ} {l : Filter ℝ} [l.NeBot]
    {f : ℝ → ℝ} (hne : S.Nonempty) (hlo : ∀ y ∈ S, b ≤ y)
    (htend : Tendsto f l (𝓝 b)) (hev : ∀ᶠ x in l, f x ∈ S) : sInf S = b :=
  le_antisymm (ge_of_tendsto htend (hev.mono fun _ hx ↦ csInf_le ⟨b, hlo⟩ hx)) (le_csInf hne hlo)

/-- Evaluation of `∫ x, ψ x ∂(twoPointLaw μ v₁ v₂)[|Set.Ici t]` (`v₁ < t ≤ v₂`, `v₁ < μ ≤ v₂`). -/
theorem integral_cond_Ici_twoPointLaw {μ v₁ v₂ t : ℝ} (hv₁ : v₁ < μ) (hv₂ : μ ≤ v₂)
    (hvt₁ : v₁ < t) (hvt₂ : t ≤ v₂) (ψ : ℝ → ℝ) :
    ∫ x, ψ x ∂(twoPointLaw μ v₁ v₂)[|Set.Ici t] = ψ v₂ := by
  have h₁₂ : v₁ < v₂ := hv₁.trans_le hv₂
  rw [cond_integral_eq', twoPointLaw_real_Ici hv₁.le hv₂ h₁₂ hvt₁ hvt₂,
    ← integral_indicator measurableSet_Ici, integral_twoPointLaw_real hv₁.le hv₂ h₁₂,
    Set.indicator_of_notMem (not_le.mpr hvt₁), Set.indicator_of_mem hvt₂, mul_zero, zero_add]
  exact inv_mul_cancel_left₀ (twoPointWeight₂_pos hv₁ h₁₂).ne' (ψ v₂)

/-! ### Section 3.1: Conditional expectation (`thm:cond`, `pthpowercondexpec`, `thmmaddd`) -/

/-- **Theorem 3.1 (`thm:cond`, upper bound)**: `E_P[ψ(X) | X ≥ t] ≤ ψ(twoPointRight μ s φ t)`. -/
theorem integral_cond_Ici_le {t μ s : ℝ} {φ ψ : ℝ → ℝ} {P : Measure ℝ}
    (htμ : t < μ) (hφ : IsAssPhi μ φ) (hs : φ μ < s) (hconc : ConcaveOn ℝ Set.univ ψ)
    (hmono : Monotone ψ) (hP : P ∈ meanDispersionAmbiguity μ s φ) :
    ∫ x, ψ x ∂P[|Set.Ici t] ≤ ψ (twoPointRight μ s φ t) := by
  rw [mem_meanDispersionAmbiguity_iff] at hP; rcases hP with ⟨_, hid, hmean, hφ_int, hφ_s⟩
  obtain ⟨hw2_pos, hP₂_ne⟩ := pos_probReal_Ici_of_lt_mean hid hmean htμ
  have _ := cond_isProbabilityMeasure hP₂_ne
  refine (le_map_integral_real_ctb hconc (ae_of_all _ fun _ ↦ mem_univ _)
    (integrable_cond' hP₂_ne hid)
    (integrable_Ici_cond_of_concave_mono hP₂_ne hid hconc hmono)).trans (hmono ?_)
  change ∫ x, x ∂P[|Set.Ici t] ≤ _
  by_cases hw1 : P.real (Set.Iio t) = 0
  · rw [cond_Ici_id_eq_mean_of_Iio_zero hid hmean hw1]; exact (twoPointRight_gt_mu hφ hs htμ).le
  · obtain ⟨hv₁_lt, _, hv₁_mu, hv₂_mu, _⟩ := cond_means_dispersion_le htμ
      (IsAssPhi_def _ _ ▸ hφ).1.convexOn hid hmean hφ_int hφ_s
      (lt_of_le_of_ne measureReal_nonneg (Ne.symm hw1)) hw2_pos
    have hv₂_v₁ : ∫ x, x ∂P[|Set.Ici t] ≤ twoPointRight μ s φ (∫ x, x ∂P[|Set.Iio t]) := by
      by_contra hlt; push Not at hlt
      linarith [twoPointDispersion_strictMonoOn_right (IsAssPhi_def _ _ ▸ hφ).1 hv₁_mu
        (hv₁_mu.trans (twoPointRight_gt_mu hφ hs hv₁_mu)) (hv₁_mu.trans hv₂_mu) hlt,
        twoPointDispersion_twoPointRight hφ hs hv₁_mu]
    exact hv₂_v₁.trans (twoPointRight_strictMonoOn hφ hs hv₁_mu htμ hv₁_lt).le

/-- **Theorem 3.1 (`thm:cond`, attainability)**: `E[ψ(X) | X ≥ t] → ψ(twoPointRight μ s φ t)`. -/
theorem tendsto_integral_cond_Ici_twoPointLaw {t μ s : ℝ} {φ ψ : ℝ → ℝ} (htμ : t < μ)
    (hφ : IsAssPhi μ φ) (hs : φ μ < s) (hconc : ConcaveOn ℝ Set.univ ψ) :
    Tendsto (fun v₁ ↦ ∫ x, ψ x ∂(twoPointLaw μ v₁ (twoPointRight μ s φ v₁))[|Set.Ici t])
      (𝓝[<] t) (𝓝 (ψ (twoPointRight μ s φ t))) := by
  have hcont_v2 := (twoPointRight_continuousOn hφ hs).continuousAt (isOpen_Iio.mem_nhds htμ)
  refine (((continuous_of_concaveOn_univ hconc).continuousAt.comp hcont_v2).tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v₁ (hv₁ : v₁ < t)
  exact (integral_cond_Ici_twoPointLaw (hv₁.trans htμ) (twoPointRight_gt_mu hφ hs
    (hv₁.trans htμ)).le hv₁ (htμ.trans (twoPointRight_gt_mu hφ hs (hv₁.trans htμ))).le ψ).symm

/-- **Theorem 3.1 (`thm:cond`, `sSup`)**: `sSup {E_P[ψ(X) | X ≥ t]} = ψ(twoPointRight μ s φ t)`. -/
theorem sSup_integral_cond_Ici_eq {t μ s : ℝ} {φ ψ : ℝ → ℝ} (htμ : t < μ) (hφ : IsAssPhi μ φ)
    (hs : φ μ < s) (hconc : ConcaveOn ℝ Set.univ ψ) (hmono : Monotone ψ) :
    sSup {∫ x, ψ x ∂P[|Set.Ici t] | P ∈ meanDispersionAmbiguity μ s φ} =
      ψ (twoPointRight μ s φ t) :=
  sSup_eq_of_le_of_tendsto ⟨_, twoPointLaw μ (t - 1) (twoPointRight μ s φ (t - 1)),
    twoPointLaw_twoPointRight_mem hφ hs (by linarith), rfl⟩
    (by rintro _ ⟨P, hP, rfl⟩; exact integral_cond_Ici_le htμ hφ hs hconc hmono hP)
    (tendsto_integral_cond_Ici_twoPointLaw htμ hφ hs hconc)
    (eventually_mem_nhdsWithin.mono fun _ hv₁ ↦
      ⟨_, twoPointLaw_twoPointRight_mem hφ hs (hv₁.trans htμ), rfl⟩)

/-- Boundary remark (`t ≥ μ`): along `v₁ ↑ μ`, `E[ψ(X) | X ≥ t]` shares the limit of `ψ(v₂)`. -/
theorem tendsto_integral_cond_Ici_twoPointLaw_of_ge_mean {t μ s : ℝ} {φ ψ : ℝ → ℝ}
    (ht : μ ≤ t) (hφ : IsAssPhi μ φ) (hs : φ μ < s) {F : Filter ℝ} (hψ : Tendsto ψ atTop F) :
    Tendsto (fun v₁ ↦ ∫ x, ψ x ∂(twoPointLaw μ v₁ (twoPointRight μ s φ v₁))[|Set.Ici t])
      (𝓝[<] μ) F := by
  refine (hψ.comp (tendsto_twoPointRight_nhdsLT hφ hs)).congr' ?_
  filter_upwards [(tendsto_twoPointRight_nhdsLT hφ hs).eventually (eventually_ge_atTop t),
    self_mem_nhdsWithin] with v₁ hv₂ (hv₁ : v₁ < μ)
  exact (integral_cond_Ici_twoPointLaw hv₁ (twoPointRight_gt_mu hφ hs hv₁).le
    (hv₁.trans_le ht) hv₂ ψ).symm

/-- Boundary `sSup` (`t ≥ μ`): if `ψ → L` at `+∞`, `sSup {E_P[ψ(X) | X ≥ t]} = L`. -/
theorem sSup_integral_cond_Ici_eq_of_ge_mean {t μ s L : ℝ} {φ ψ : ℝ → ℝ}
    (ht : μ ≤ t) (hφ : IsAssPhi μ φ) (hs : φ μ < s)
    (hconc : ConcaveOn ℝ Set.univ ψ) (hmono : Monotone ψ) (hψ : Tendsto ψ atTop (𝓝 L)) :
    sSup {∫ x, ψ x ∂P[|Set.Ici t] |
      (P : Measure ℝ) (_ : P ∈ meanDispersionAmbiguity μ s φ) (_ : P (Set.Ici t) ≠ 0)} = L := by
  have hev := (tendsto_twoPointRight_nhdsLT hφ hs).eventually (eventually_ge_atTop t)
  have hPne : ∀ v₁ < μ, t ≤ twoPointRight μ s φ v₁ →
      twoPointLaw μ v₁ (twoPointRight μ s φ v₁) (Set.Ici t) ≠ 0 := fun v₁ hv₁ hv₂ hz ↦ by
    have hgt := twoPointRight_gt_mu hφ hs hv₁
    have hr : (twoPointLaw μ v₁ (twoPointRight μ s φ v₁)).real (Set.Ici t) = 0 := by
      simp [measureReal_def, hz]
    rw [twoPointLaw_real_Ici hv₁.le hgt.le (hv₁.trans hgt) (hv₁.trans_le ht) hv₂] at hr
    exact (twoPointWeight₂_pos hv₁ (hv₁.trans hgt)).ne' hr
  obtain ⟨v₀, hv₀_t, hv₀_lt⟩ := (hev.and self_mem_nhdsWithin).exists
  refine sSup_eq_of_le_of_tendsto ⟨_, twoPointLaw μ v₀ (twoPointRight μ s φ v₀),
    twoPointLaw_twoPointRight_mem hφ hs hv₀_lt, hPne v₀ hv₀_lt hv₀_t, rfl⟩ ?_
    (tendsto_integral_cond_Ici_twoPointLaw_of_ge_mean ht hφ hs hψ)
    (by filter_upwards [hev, self_mem_nhdsWithin] with v₁ hv₂ (hv₁ : v₁ < μ)
        exact ⟨_, twoPointLaw_twoPointRight_mem hφ hs hv₁, hPne v₁ hv₁ hv₂, rfl⟩)
  rintro _ ⟨P, hP, hPne', rfl⟩; rw [mem_meanDispersionAmbiguity_iff] at hP
  have _ := hP.1; have _ := cond_isProbabilityMeasure hPne'
  exact (integral_mono (integrable_Ici_cond_of_concave_mono hPne' hP.2.1 hconc hmono)
    (integrable_const L) (hmono.ge_of_tendsto hψ)).trans_eq
    (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])

/-! ### Corollary (`pthpowercondexpec`) and Mallows–Richter (`p = 2`) -/

/-- Algebraic equivalence (`\eqref{simpeler}`) for `|x - μ| ^ p` at `(t, μ + a)`. -/
theorem twoPointDispersion_rpow_eq_iff {μ s p t a : ℝ} (htμ : t < μ) (ha : 0 < a) :
    twoPointDispersion μ (fun x ↦ |x - μ| ^ p) t (μ + a) = s ^ p ↔
      (μ - t) * a ^ p + ((μ - t) ^ p - s ^ p) * a - (μ - t) * s ^ p = 0 := by
  rw [twoPointDispersion_apply, twoPointWeight₁_apply, twoPointWeight₂_apply,
    abs_of_neg (sub_neg.mpr htμ), neg_sub, show μ + a - μ = a by ring, abs_of_pos ha,
    show a / (μ + a - t) * (μ - t) ^ p + (μ - t) / (μ + a - t) * a ^ p =
      (a * (μ - t) ^ p + (μ - t) * a ^ p) / (μ + a - t) by ring, div_eq_iff (by linarith)]
  constructor <;> intro h <;> linarith

/-- Existence and uniqueness of the positive root `a > 0` to `\eqref{simpeler}`. -/
theorem existsUnique_rpow_cond_root {μ s p t : ℝ} (hp : 1 < p) (hs : 0 < s) (htμ : t < μ) :
    ∃! a : ℝ, 0 < a ∧
      (μ - t) * a ^ p + ((μ - t) ^ p - s ^ p) * a - (μ - t) * s ^ p = 0 := by
  obtain ⟨v₂, ⟨hv₂_gt, hv₂_eq⟩, huniq⟩ :=
    existsUnique_twoPoint_right (isAssPhi_rpow_sub μ hp) (rpow_zero_lt hp hs μ) htμ
  refine ⟨v₂ - μ, ⟨sub_pos.mpr hv₂_gt, ?_⟩, fun a ⟨ha, ha_eq⟩ ↦ ?_⟩
  · rw [← twoPointDispersion_rpow_eq_iff htμ (sub_pos.mpr hv₂_gt)]
    simpa [add_sub_cancel] using hv₂_eq
  · linarith [huniq (μ + a) ⟨by linarith, (twoPointDispersion_rpow_eq_iff htμ ha).mpr ha_eq⟩]

/-- Identification `twoPointRight μ (s ^ p) (fun x ↦ |x - μ| ^ p) t = μ + a`. -/
theorem twoPointRight_rpow_eq_add {μ s p t a : ℝ} (hp : 1 < p) (hs : 0 < s) (htμ : t < μ)
    (ha : 0 < a) (hroot : (μ - t) * a ^ p + ((μ - t) ^ p - s ^ p) * a - (μ - t) * s ^ p = 0) :
    twoPointRight μ (s ^ p) (fun x ↦ |x - μ| ^ p) t = μ + a :=
  twoPointRight_eq_of_eq (isAssPhi_rpow_sub μ hp) (rpow_zero_lt hp hs μ) htμ (by linarith)
    ((twoPointDispersion_rpow_eq_iff htμ ha).mpr hroot)

/-- **Corollary (`pthpowercondexpec`, upper bound)**: `E_P[X | X ≥ t] ≤ μ + a`. -/
theorem integral_cond_Ici_power_le {μ s p t a : ℝ} (hp : 1 < p) (hs : 0 < s) (htμ : t < μ)
    (ha : 0 < a) (hroot : (μ - t) * a ^ p + ((μ - t) ^ p - s ^ p) * a - (μ - t) * s ^ p = 0)
    {P : Measure ℝ} (hP : P ∈ powerAmbiguity μ s p) :
    ∫ x, x ∂P[|Set.Ici t] ≤ μ + a := by
  simpa only [id_eq, twoPointRight_rpow_eq_add hp hs htμ ha hroot] using
    integral_cond_Ici_le htμ (isAssPhi_rpow_sub μ hp) (rpow_zero_lt hp hs μ)
      (concaveOn_id convex_univ) monotone_id (powerAmbiguity_def μ s p ▸ hP)

/-- **Corollary (`pthpowercondexpec`, `sSup`)**: `sSup` over `powerAmbiguity μ s p` is `μ + a`. -/
theorem sSup_integral_cond_Ici_power_eq {μ s p t a : ℝ} (hp : 1 < p) (hs : 0 < s) (htμ : t < μ)
    (ha : 0 < a) (hroot : (μ - t) * a ^ p + ((μ - t) ^ p - s ^ p) * a - (μ - t) * s ^ p = 0) :
    sSup {∫ x, x ∂P[|Set.Ici t] | P ∈ powerAmbiguity μ s p} = μ + a := by
  simpa only [id_eq, powerAmbiguity_def, twoPointRight_rpow_eq_add hp hs htμ ha hroot] using
    sSup_integral_cond_Ici_eq htμ (isAssPhi_rpow_sub μ hp) (rpow_zero_lt hp hs μ)
      (concaveOn_id convex_univ) monotone_id

private lemma variance_rpow_root_eq_zero {μ σ t : ℝ} (htμ : t < μ) :
    (μ - t) * (σ ^ 2 / (μ - t)) ^ (2 : ℝ) + ((μ - t) ^ (2 : ℝ) - σ ^ (2 : ℝ)) *
      (σ ^ 2 / (μ - t)) - (μ - t) * σ ^ (2 : ℝ) = 0 := by
  norm_num; field_simp [(sub_pos.mpr htμ).ne']; ring

/-- **Mallows–Richter bound (`p = 2`, upper bound)**: `E_P[X | X ≥ t] ≤ μ + σ ^ 2 / (μ - t)`. -/
theorem integral_cond_Ici_variance_le {μ σ t : ℝ} (hσ : 0 < σ) (htμ : t < μ)
    {P : Measure ℝ} (hP : P ∈ varianceAmbiguity μ σ) :
    ∫ x, x ∂P[|Set.Ici t] ≤ μ + σ ^ 2 / (μ - t) :=
  integral_cond_Ici_power_le (by norm_num : (1 : ℝ) < 2) hσ htμ
    (div_pos (sq_pos_of_pos hσ) (sub_pos.mpr htμ)) (variance_rpow_root_eq_zero htμ)
    (varianceAmbiguity_eq_powerAmbiguity μ σ ▸ hP)

/-- **Mallows–Richter (`p = 2`, `sSup`)**: `sSup` on `varianceAmbiguity μ σ` is `μ + σ^2/(μ-t)`. -/
theorem sSup_integral_cond_Ici_variance_eq {μ σ t : ℝ} (hσ : 0 < σ) (htμ : t < μ) :
    sSup {∫ x, x ∂P[|Set.Ici t] | P ∈ varianceAmbiguity μ σ} = μ + σ ^ 2 / (μ - t) :=
  varianceAmbiguity_eq_powerAmbiguity μ σ ▸ sSup_integral_cond_Ici_power_eq
    (by norm_num : (1 : ℝ) < 2) hσ htμ (div_pos (sq_pos_of_pos hσ) (sub_pos.mpr htμ))
    (variance_rpow_root_eq_zero htμ)

/-! ### Theorem 3.2 (`thmmaddd`): MAD conditional expectation (`p = 1`) -/

/-- Closed-form identity `madTwoPointRight μ d t = μ + (μ - t) * d / (2 * (μ - t) - d)`. -/
theorem madTwoPointRight_eq_add_div {μ d t : ℝ} (ht : t < μ - d / 2) :
    madTwoPointRight μ d t = μ + (μ - t) * d / (2 * (μ - t) - d) := by
  rw [madTwoPointRight_apply, show 4 * μ - 4 * t - 2 * d = 2 * (2 * (μ - t) - d) by ring]
  field_simp [(by linarith : 2 * (μ - t) - d ≠ 0)]; ring

/-- **Theorem 3.2 (`thmmaddd`, upper)**: `E_P[X | X ≥ t] ≤ μ + (μ - t) * d / (2 * (μ - t) - d)`. -/
theorem integral_cond_Ici_mad_le {μ d t : ℝ} (hd : 0 ≤ d) (ht : t < μ - d / 2)
    {P : Measure ℝ} (hP : P ∈ madAmbiguity μ d) :
    ∫ x, x ∂P[|Set.Ici t] ≤ μ + (μ - t) * d / (2 * (μ - t) - d) := by
  have htμ : t < μ := by linarith
  rw [mem_madAmbiguity_iff] at hP; rcases hP with ⟨_, hid, hmean, habs_int, habs_eq⟩
  obtain ⟨hw2_pos, hP₂_ne⟩ := pos_probReal_Ici_of_lt_mean hid hmean htμ
  rcases hd.eq_or_lt with rfl | hd_pos
  · have _ := cond_isProbabilityMeasure hP₂_ne
    have hae : (fun x : ℝ ↦ x) =ᵐ[P[|Set.Ici t]] fun _ ↦ μ := by
      rw [ProbabilityTheory.cond]
      exact Measure.ae_smul_measure (ae_restrict_of_ae (((integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all P fun _ ↦ abs_nonneg _) habs_int).mp habs_eq).mono fun x hx ↦
        sub_eq_zero.mp (abs_eq_zero.mp hx))) _
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]; simp
  · rw [← madTwoPointRight_eq_add_div ht]
    by_cases hw1 : P.real (Set.Iio t) = 0
    · rw [cond_Ici_id_eq_mean_of_Iio_zero hid hmean hw1]
      exact (madTwoPointRight_gt_mu hd_pos ht).le
    · have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x - μ|) := ⟨convex_univ, fun x _ y _ a b ha hb
        hab ↦ by
        simp only [smul_eq_mul]
        rw [show a * x + b * y - μ = a * (x - μ) + b * (y - μ) by linear_combination μ * hab]
        exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])⟩
      obtain ⟨hv₁_lt, _, hv₁_mu, hv₂_mu, _⟩ := cond_means_dispersion_le htμ hconv hid hmean
        habs_int habs_eq (lt_of_le_of_ne measureReal_nonneg (Ne.symm hw1)) hw2_pos
      have hv₁_mad : ∫ x, x ∂P[|Set.Iio t] < μ - d / 2 := hv₁_lt.trans ht
      have hv₂_v₁ : ∫ x, x ∂P[|Set.Ici t] ≤ madTwoPointRight μ d (∫ x, x ∂P[|Set.Iio t]) := by
        by_contra hlt; push Not at hlt
        linarith [twoPointDispersion_mad_strictMonoOn_right hv₁_mu
          (madTwoPointRight_gt_mu hd_pos hv₁_mad) hv₂_mu hlt,
          twoPointDispersion_mad_madTwoPointRight hd_pos hv₁_mad]
      exact hv₂_v₁.trans ((madTwoPointRight_strictMonoOn hd_pos).monotoneOn hv₁_mad ht hv₁_lt.le)

/-- **Theorem 3.2 (`thmmaddd`, attainability)**: `E[X | X ≥ t] → μ + (μ-t)*d/(2*(μ-t)-d)`. -/
theorem tendsto_integral_cond_Ici_mad_twoPointLaw {μ d t : ℝ} (hd : 0 < d) (ht : t < μ - d / 2) :
    Tendsto (fun v₁ ↦ ∫ x, x ∂(twoPointLaw μ v₁ (madTwoPointRight μ d v₁))[|Set.Ici t])
      (𝓝[<] t) (𝓝 (μ + (μ - t) * d / (2 * (μ - t) - d))) := by
  have hcont : ContinuousAt (madTwoPointRight μ d) t := by
    rw [show madTwoPointRight μ d = fun v₁ ↦ μ + d / 2 + d ^ 2 / (4 * μ - 4 * v₁ - 2 * d) from
      funext (madTwoPointRight_apply μ d)]
    exact continuousAt_const.add (continuousAt_const.div
      ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).sub continuousAt_const)
      (by linarith))
  rw [← madTwoPointRight_eq_add_div ht]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v₁ (hv₁ : v₁ < t)
  exact (integral_cond_Ici_twoPointLaw (by linarith) (madTwoPointRight_gt_mu hd (hv₁.trans ht)).le
    hv₁ (by linarith [madTwoPointRight_gt_mu hd (hv₁.trans ht)]) id).symm

/-- **Theorem 3.2 (`thmmaddd`, `sSup`)**: `sSup` equals `μ + (μ - t) * d / (2 * (μ - t) - d)`. -/
theorem sSup_integral_cond_Ici_mad_eq {μ d t : ℝ} (hd : 0 ≤ d) (ht : t < μ - d / 2) :
    sSup {∫ x, x ∂P[|Set.Ici t] | P ∈ madAmbiguity μ d} =
      μ + (μ - t) * d / (2 * (μ - t) - d) := by
  have h_upper : ∀ y ∈ {∫ x, x ∂P[|Set.Ici t] | P ∈ madAmbiguity μ d},
      y ≤ μ + (μ - t) * d / (2 * (μ - t) - d) :=
    fun _ ⟨P, hP, h⟩ ↦ h ▸ integral_cond_Ici_mad_le hd ht hP
  rcases hd.eq_or_lt with rfl | hd_pos
  · have hdirac : Measure.dirac μ ∈ madAmbiguity μ 0 :=
      madAmbiguity_def μ 0 ▸ dirac_mem_meanDispersionAmbiguity μ (by simp)
    have hval : ∫ x, x ∂(Measure.dirac μ)[|Set.Ici t] = μ := by
      rw [cond_integral_eq', dirac_real_Ici (by linarith), inv_one, one_mul,
        ← integral_indicator measurableSet_Ici, integral_dirac,
        Set.indicator_of_mem (by linarith : t ≤ μ)]
    refine le_antisymm (csSup_le ⟨_, Measure.dirac μ, hdirac, rfl⟩ h_upper) ?_
    rw [mul_zero, zero_div, add_zero]; exact le_csSup ⟨_, h_upper⟩ ⟨Measure.dirac μ, hdirac, hval⟩
  · refine sSup_eq_of_le_of_tendsto ⟨_, twoPointLaw μ (t - 1) (madTwoPointRight μ d (t - 1)),
      twoPointLaw_madTwoPointRight_mem hd_pos (by linarith), rfl⟩ h_upper
      (tendsto_integral_cond_Ici_mad_twoPointLaw hd_pos ht)
      (eventually_mem_nhdsWithin.mono fun _ hv₁ ↦
        ⟨_, twoPointLaw_madTwoPointRight_mem hd_pos (hv₁.trans ht), rfl⟩)

/-- MAD boundary divergence (`μ - d / 2 ≤ t`): `E[X | X ≥ t] → ∞` as `v₁ → (μ - d / 2)⁻`. -/
theorem tendsto_integral_cond_Ici_mad_atTop_of_ge {μ d t : ℝ} (hd : 0 < d) (ht : μ - d / 2 ≤ t) :
    Tendsto (fun v₁ ↦ ∫ x, x ∂(twoPointLaw μ v₁ (madTwoPointRight μ d v₁))[|Set.Ici t])
      (𝓝[<] (μ - d / 2)) atTop := by
  refine (tendsto_madTwoPointRight_nhdsLT (μ := μ) hd).congr' ?_
  filter_upwards [(tendsto_madTwoPointRight_nhdsLT (μ := μ) hd).eventually
    (eventually_ge_atTop t), self_mem_nhdsWithin] with v₁ hv₂ (hv₁ : v₁ < μ - d / 2)
  exact (integral_cond_Ici_twoPointLaw (by linarith) (madTwoPointRight_gt_mu hd hv₁).le
    (hv₁.trans_le ht) hv₂ id).symm

/-- MAD unboundedness (`μ - d / 2 ≤ t`): `{E_P[X | X ≥ t] | P ∈ madAmbiguity μ d}` is unbounded. -/
theorem not_bddAbove_integral_cond_Ici_mad_of_ge {μ d t : ℝ} (hd : 0 < d) (ht : μ - d / 2 ≤ t) :
    ¬ BddAbove {∫ x, x ∂P[|Set.Ici t] | P ∈ madAmbiguity μ d} := by
  rintro ⟨M, hM⟩
  obtain ⟨v₁, hv₁_ge, hv₁_lt⟩ := (((tendsto_integral_cond_Ici_mad_atTop_of_ge hd ht).eventually
    (eventually_ge_atTop (M + 1))).and self_mem_nhdsWithin).exists
  linarith [hM ⟨_, twoPointLaw_madTwoPointRight_mem hd hv₁_lt, rfl⟩]

/-! ### Section 3.2: Tail bounds (`thm:tail`, `pthpowertailbound`, Cantelli, MAD) -/

/-- **Theorem 3.3 (`thm:tail`, lower)**: `(μ - t) / (twoPointRight μ s φ t - t) ≤ P[X ≥ t]`. -/
theorem probReal_Ici_ge {t μ s : ℝ} {φ : ℝ → ℝ} {P : Measure ℝ}
    (htμ : t < μ) (hφ : IsAssPhi μ φ) (hs : φ μ < s)
    (hP : P ∈ meanDispersionAmbiguity μ s φ) :
    (μ - t) / (twoPointRight μ s φ t - t) ≤ P.real (Set.Ici t) := by
  rw [mem_meanDispersionAmbiguity_iff] at hP; rcases hP with ⟨_, hid, hmean, hφ_int, hφ_s⟩
  set v₂ := twoPointRight μ s φ t
  have hv₂_mu : μ < v₂ := twoPointRight_gt_mu hφ hs htμ
  have hdisp : twoPointDispersion μ φ t v₂ = s := twoPointDispersion_twoPointRight hφ hs htμ
  have hφ' := IsAssPhi_def _ _ ▸ hφ
  have hdiff : DifferentiableAt ℝ φ v₂ := hφ'.2.1 v₂ hv₂_mu.ne'
  set m : ℝ := deriv φ v₂; let L : ℝ → ℝ := fun x ↦ φ v₂ + m * (x - v₂)
  have hL_lt : ∀ x, x ≠ v₂ → L x < φ x := fun x hx ↦ by
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have := (div_lt_iff₀ (sub_pos.mpr hlt)).mp (by
        simpa [slope_def_field] using hφ'.1.slope_lt_deriv (mem_univ x) (mem_univ v₂) hlt hdiff)
      dsimp only [L, m]; linarith
    · have := (lt_div_iff₀ (sub_pos.mpr hgt)).mp (by
        simpa [slope_def_field] using hφ'.1.deriv_lt_slope (mem_univ v₂) (mem_univ x) hgt hdiff)
      dsimp only [L, m]; linarith
  have hpt : ∀ x, L x + (φ t - L t) * (Set.Iio t).indicator (fun _ ↦ (1 : ℝ)) x ≤ φ x := fun x ↦ by
    by_cases hx : x < t
    · rw [Set.indicator_of_mem hx, mul_one]
      have hsec := hφ'.1.secant_strict_mono (mem_univ t) (mem_univ x) (mem_univ v₂)
        hx.ne (htμ.trans hv₂_mu).ne' (hx.trans (htμ.trans hv₂_mu))
      rw [← neg_div_neg_eq (φ x - φ t) (x - t), neg_sub, neg_sub] at hsec
      have h2 : (φ v₂ - φ t) / (v₂ - t) < m := by
        simpa only [slope_def_field] using
          hφ'.1.slope_lt_deriv (mem_univ t) (mem_univ v₂) (htμ.trans hv₂_mu) hdiff
      have := (div_lt_iff₀ (sub_pos.mpr hx)).mp (hsec.trans h2); dsimp only [L]; linarith
    · rw [Set.indicator_of_notMem hx, mul_zero, add_zero]
      exact (eq_or_ne x v₂).elim (fun h ↦ h ▸ by simp [L]) fun hne ↦ (hL_lt x hne).le
  have hint_le : (∫ x, L x ∂P) +
      (∫ x, (φ t - L t) * (Set.Iio t).indicator (fun _ ↦ (1 : ℝ)) x ∂P) ≤ s := by
    have hL : Integrable L P :=
      (integrable_const _).add ((hid.sub (integrable_const v₂)).const_mul m)
    have hI : Integrable (fun x ↦ (φ t - L t) * (Set.Iio t).indicator (fun _ ↦ (1 : ℝ)) x) P :=
      ((integrable_const (1 : ℝ)).indicator measurableSet_Iio).const_mul _
    rw [← integral_add hL hI, ← hφ_s]; exact integral_mono (hL.add hI) hφ_int hpt
  have hL_int : ∫ x, L x ∂P = L μ := by
    rw [show L = fun x ↦ m * x + (φ v₂ - m * v₂) from funext fun _ ↦ by dsimp only [L]; ring,
      integral_add ((show Integrable (fun x : ℝ ↦ x) P from hid).const_mul m) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
      (show ∫ x, x ∂P = μ from hmean)]
  rw [hL_int, integral_const_mul, integral_indicator_const (1 : ℝ) measurableSet_Iio,
    smul_eq_mul, mul_one] at hint_le
  have hs_eq : s = L μ + (φ t - L t) * twoPointWeight₁ μ t v₂ := by
    rw [← hdisp, twoPointDispersion_apply, twoPointWeight₁_apply, twoPointWeight₂_apply]
    dsimp only [L]; field_simp [(sub_pos.mpr (htμ.trans hv₂_mu)).ne']; ring
  have h_Iio : P.real (Set.Iio t) ≤ twoPointWeight₁ μ t v₂ :=
    le_of_mul_le_mul_left (by linarith) (sub_pos.mpr (hL_lt t (htμ.trans hv₂_mu).ne))
  have hcomp := one_sub_twoPointWeight₁ (μ := μ) (htμ.trans hv₂_mu).ne
  rw [twoPointWeight₂_apply] at hcomp
  rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]; linarith

/-- **Theorem 3.3 (`thm:tail`, attain)**: `P[X ≥ t] → (μ - t) / (twoPointRight μ s φ t - t)`. -/
theorem tendsto_probReal_Ici_twoPointLaw {t μ s : ℝ} {φ : ℝ → ℝ}
    (htμ : t < μ) (hφ : IsAssPhi μ φ) (hs : φ μ < s) :
    Tendsto (fun v₁ ↦ (twoPointLaw μ v₁ (twoPointRight μ s φ v₁)).real (Set.Ici t))
      (𝓝[<] t) (𝓝 ((μ - t) / (twoPointRight μ s φ t - t))) := by
  have hcont_v2 := (twoPointRight_continuousOn hφ hs).continuousAt (isOpen_Iio.mem_nhds htμ)
  have hden : twoPointRight μ s φ t - t ≠ 0 := by linarith [twoPointRight_gt_mu hφ hs htμ]
  have hlim : Tendsto (fun v₁ ↦ (μ - v₁) / (twoPointRight μ s φ v₁ - v₁)) (𝓝[<] t)
      (𝓝 ((μ - t) / (twoPointRight μ s φ t - t))) :=
    ((continuousAt_const.sub continuousAt_id).div (hcont_v2.sub continuousAt_id)
      hden).tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v₁ (hv₁ : v₁ < t)
  have hv₂_gt := twoPointRight_gt_mu hφ hs (hv₁.trans htμ)
  rw [twoPointLaw_real_Ici (hv₁.trans htμ).le hv₂_gt.le ((hv₁.trans htμ).trans hv₂_gt) hv₁
    (htμ.trans hv₂_gt).le, twoPointWeight₂_apply]

/-- **Theorem 3.3 (`thm:tail`, `sInf`)**: `sInf {P.real (Set.Ici t)} = (μ-t)/(twoPointRight-t)`. -/
theorem sInf_probReal_Ici_eq {t μ s : ℝ} {φ : ℝ → ℝ}
    (htμ : t < μ) (hφ : IsAssPhi μ φ) (hs : φ μ < s) :
    sInf {P.real (Set.Ici t) | P ∈ meanDispersionAmbiguity μ s φ} =
      (μ - t) / (twoPointRight μ s φ t - t) :=
  sInf_eq_of_le_of_tendsto ⟨_, twoPointLaw μ (t - 1) (twoPointRight μ s φ (t - 1)),
    twoPointLaw_twoPointRight_mem hφ hs (by linarith), rfl⟩
    (by rintro _ ⟨P, hP, rfl⟩; exact probReal_Ici_ge htμ hφ hs hP)
    (tendsto_probReal_Ici_twoPointLaw htμ hφ hs)
    (eventually_mem_nhdsWithin.mono fun _ hv₁ ↦
      ⟨_, twoPointLaw_twoPointRight_mem hφ hs (hv₁.trans htμ), rfl⟩)

/-- Tail boundary remark (`t ≥ μ`): `P_{twoPointLaw}.real (Set.Ici t) → 0` as `v₁ → μ⁻`. -/
theorem tendsto_probReal_Ici_twoPointLaw_zero_of_ge_mean {t μ s : ℝ} {φ : ℝ → ℝ}
    (ht : μ ≤ t) (hφ : IsAssPhi μ φ) (hs : φ μ < s) :
    Tendsto (fun v₁ ↦ (twoPointLaw μ v₁ (twoPointRight μ s φ v₁)).real (Set.Ici t))
      (𝓝[<] μ) (𝓝 0) := by
  have hev := (tendsto_twoPointRight_nhdsLT hφ hs).eventually (eventually_ge_atTop t)
  have hnum : Tendsto (fun v₁ : ℝ ↦ μ - v₁) (𝓝[<] μ) (𝓝 (μ - μ)) :=
    (continuousAt_const.sub continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
  rw [sub_self] at hnum
  have hden : Tendsto (fun v₁ : ℝ ↦ twoPointRight μ s φ v₁ - v₁) (𝓝[<] μ) atTop := by
    refine tendsto_atTop_mono' _ ?_ ((tendsto_twoPointRight_nhdsLT hφ hs).atTop_add
      (tendsto_const_nhds (x := -μ)))
    filter_upwards [self_mem_nhdsWithin] with v₁ (hv₁ : v₁ < μ); linarith
  refine (hnum.div_atTop hden).congr' ?_
  filter_upwards [hev, self_mem_nhdsWithin] with v₁ hv₂ (hv₁ : v₁ < μ)
  have hv₂_gt := twoPointRight_gt_mu hφ hs hv₁
  rw [twoPointLaw_real_Ici hv₁.le hv₂_gt.le (hv₁.trans hv₂_gt) (hv₁.trans_le ht) hv₂,
    twoPointWeight₂_apply]

/-- Tail boundary `sInf` (`t ≥ μ`): `sInf {P.real (Set.Ici t)} = 0` on `meanDispersionAmbiguity`. -/
theorem sInf_probReal_Ici_eq_zero_of_ge_mean {t μ s : ℝ} {φ : ℝ → ℝ}
    (ht : μ ≤ t) (hφ : IsAssPhi μ φ) (hs : φ μ < s) :
    sInf {P.real (Set.Ici t) | P ∈ meanDispersionAmbiguity μ s φ} = 0 :=
  sInf_eq_of_le_of_tendsto ⟨_, twoPointLaw μ (μ - 1) (twoPointRight μ s φ (μ - 1)),
    twoPointLaw_twoPointRight_mem hφ hs (by linarith), rfl⟩
    (by rintro _ ⟨P, _, rfl⟩; exact measureReal_nonneg)
    (tendsto_probReal_Ici_twoPointLaw_zero_of_ge_mean ht hφ hs)
    (eventually_mem_nhdsWithin.mono fun _ hv₁ ↦ ⟨_, twoPointLaw_twoPointRight_mem hφ hs hv₁, rfl⟩)

/-- **Corollary (`pthpowertailbound`, lower)**: `(μ - t) / (a + (μ - t)) ≤ P.real (Set.Ici t)`. -/
theorem probReal_Ici_power_ge {μ s p t a : ℝ} (hp : 1 < p) (hs : 0 < s) (htμ : t < μ)
    (ha : 0 < a) (hroot : (μ - t) * a ^ p + ((μ - t) ^ p - s ^ p) * a - (μ - t) * s ^ p = 0)
    {P : Measure ℝ} (hP : P ∈ powerAmbiguity μ s p) :
    (μ - t) / (a + (μ - t)) ≤ P.real (Set.Ici t) := by
  have hge := probReal_Ici_ge htμ (isAssPhi_rpow_sub μ hp) (rpow_zero_lt hp hs μ)
    (powerAmbiguity_def μ s p ▸ hP)
  rwa [twoPointRight_rpow_eq_add hp hs htμ ha hroot, show μ + a - t = a + (μ - t) by ring] at hge

/-- **Corollary (`pthpowertailbound`, `sInf`)**: `sInf` equals `(μ - t) / (a + (μ - t))`. -/
theorem sInf_probReal_Ici_power_eq {μ s p t a : ℝ} (hp : 1 < p) (hs : 0 < s) (htμ : t < μ)
    (ha : 0 < a) (hroot : (μ - t) * a ^ p + ((μ - t) ^ p - s ^ p) * a - (μ - t) * s ^ p = 0) :
    sInf {P.real (Set.Ici t) | P ∈ powerAmbiguity μ s p} = (μ - t) / (a + (μ - t)) := by
  have heq := sInf_probReal_Ici_eq htμ (isAssPhi_rpow_sub μ hp) (rpow_zero_lt hp hs μ)
  simp only [powerAmbiguity_def]
  rwa [twoPointRight_rpow_eq_add hp hs htμ ha hroot, show μ + a - t = a + (μ - t) by ring] at heq

/-- Any `P ∈ varianceAmbiguity μ σ` gives `id ∈ L²(P)` with mean `μ` and variance `σ ^ 2`. -/
theorem memLp_id_of_mem_varianceAmbiguity {μ σ : ℝ} {P : Measure ℝ}
    (hP : P ∈ varianceAmbiguity μ σ) :
    MemLp id 2 P ∧ P[id] = μ ∧ variance id P = σ ^ 2 := by
  rw [mem_varianceAmbiguity_iff] at hP; rcases hP with ⟨_, hid, hmean, hsq_int, hsq_eq⟩
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) P := by
    rw [show (fun x : ℝ ↦ x ^ 2) = fun x ↦ (x - μ) ^ 2 + (2 * μ * x - μ ^ 2) from funext fun _ ↦
      by ring]
    exact hsq_int.add
      (((hid : Integrable (fun x : ℝ ↦ x) P).const_mul (2 * μ)).sub (integrable_const (μ ^ 2)))
  have hvar : variance id P = σ ^ 2 := by
    rw [variance_eq_integral measurable_id.aemeasurable]; simp only [id_eq, hmean, hsq_eq]
  exact ⟨(memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hsq, hmean, hvar⟩

/-- **Cantelli lower tail (`p = 2`)**: `(μ - t)^2 / (σ^2 + (μ - t)^2) ≤ P.real (Set.Ici t)`. -/
theorem probReal_Ici_variance_ge {μ σ t : ℝ} (htμ : t < μ)
    {P : Measure ℝ} (hP : P ∈ varianceAmbiguity μ σ) :
    (μ - t) ^ 2 / (σ ^ 2 + (μ - t) ^ 2) ≤ P.real (Set.Ici t) := by
  have _ := (mem_varianceAmbiguity_iff.mp hP).1
  obtain ⟨hmem, hmean, hvar⟩ := memLp_id_of_mem_varianceAmbiguity hP
  have hcant :=
    ProbabilityTheory.measureReal_integral_add_le_variance_div hmem.neg (sub_pos.mpr htμ)
  have hneg_mean : P[fun x ↦ -x] = -μ := by rw [integral_neg]; exact congrArg Neg.neg hmean
  have hvar_neg : variance (fun x : ℝ ↦ -x) P = σ ^ 2 := by rw [variance_fun_neg]; exact hvar
  have hset : {x : ℝ | P[fun x ↦ -x] + (μ - t) ≤ -x} = {x : ℝ | x ≤ t} := by
    rw [hneg_mean]; ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  change P.real {x : ℝ | P[fun x ↦ -x] + (μ - t) ≤ -x} ≤
      variance (fun x : ℝ ↦ -x) P / (variance (fun x : ℝ ↦ -x) P + (μ - t) ^ 2) at hcant
  rw [hvar_neg, hset] at hcant
  have hIio : P.real (Set.Iio t) ≤ P.real {x : ℝ | x ≤ t} := measureReal_mono fun _ hx ↦ hx.le
  have h1sub : 1 - σ ^ 2 / (σ ^ 2 + (μ - t) ^ 2) = (μ - t) ^ 2 / (σ ^ 2 + (μ - t) ^ 2) := by
    field_simp [(add_pos_of_nonneg_of_pos (sq_nonneg σ) (sq_pos_of_pos (sub_pos.mpr htμ))).ne']
    ring
  rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]; linarith

/-- **Cantelli (`p = 2`, `sInf`)**: `sInf` on `varianceAmbiguity μ σ` is `(μ-t)^2/(σ^2+(μ-t)^2)`. -/
theorem sInf_probReal_Ici_variance_eq {μ σ t : ℝ} (hσ : 0 ≤ σ) (htμ : t < μ) :
    sInf {P.real (Set.Ici t) | P ∈ varianceAmbiguity μ σ} =
      (μ - t) ^ 2 / (σ ^ 2 + (μ - t) ^ 2) := by
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · have hdirac : Measure.dirac μ ∈ varianceAmbiguity μ 0 := by
      rw [varianceAmbiguity_def, zero_pow two_ne_zero]
      exact dirac_mem_meanDispersionAmbiguity μ (by simp)
    have h_lower : ∀ y ∈ {P.real (Set.Ici t) | P ∈ varianceAmbiguity μ 0},
        (μ - t) ^ 2 / ((0 : ℝ) ^ 2 + (μ - t) ^ 2) ≤ y :=
      fun _ ⟨P, hP, h⟩ ↦ h ▸ probReal_Ici_variance_ge htμ hP
    refine le_antisymm ?_ (le_csInf ⟨_, Measure.dirac μ, hdirac, rfl⟩ h_lower)
    rw [show (μ - t) ^ 2 / ((0 : ℝ) ^ 2 + (μ - t) ^ 2) = 1 by simp [(sub_pos.mpr htμ).ne']]
    exact csInf_le ⟨_, h_lower⟩ ⟨Measure.dirac μ, hdirac, dirac_real_Ici htμ.le⟩
  · rw [varianceAmbiguity_eq_powerAmbiguity]
    have heq := sInf_probReal_Ici_power_eq (by norm_num : (1 : ℝ) < 2) hσ_pos htμ
      (div_pos (sq_pos_of_pos hσ_pos) (sub_pos.mpr htμ)) (variance_rpow_root_eq_zero htμ)
    have hden2 : σ ^ 2 + (μ - t) ^ 2 ≠ 0 :=
      (add_pos_of_nonneg_of_pos (sq_nonneg σ) (sq_pos_of_pos (sub_pos.mpr htμ))).ne'
    rw [heq]; field_simp [(sub_pos.mpr htμ).ne', hden2]

/-- Shifting/reflecting `cantelliExtremalMeasure (σ^2) (μ-t)` stays in `varianceAmbiguity μ σ`. -/
theorem cantelliExtremalMeasure_map_sub_mem_varianceAmbiguity {μ σ t : ℝ} (htμ : t < μ) :
    (cantelliExtremalMeasure (σ ^ 2) (μ - t)).map (fun x ↦ μ - x) ∈ varianceAmbiguity μ σ := by
  have hu : 0 < μ - t := sub_pos.mpr htμ; have hv : 0 ≤ σ ^ 2 := sq_nonneg σ
  have hmeas : Measurable (fun x : ℝ ↦ μ - x) := measurable_const.sub measurable_id
  have hasm : AEStronglyMeasurable (fun y : ℝ ↦ (y - μ) ^ 2)
      ((cantelliExtremalMeasure (σ ^ 2) (μ - t)).map (fun x ↦ μ - x)) :=
    ((measurable_id.sub measurable_const).pow_const 2).aestronglyMeasurable
  rw [mem_varianceAmbiguity_iff]
  refine ⟨(Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance,
    (integrable_map_measure measurable_id.aestronglyMeasurable hmeas.aemeasurable).mpr
      (integrable_cantelliExtremalMeasure _ _ _), ?_,
    (integrable_map_measure hasm hmeas.aemeasurable).mpr
      (integrable_cantelliExtremalMeasure _ _ _), ?_⟩
  · change ∫ y, id y ∂(cantelliExtremalMeasure (σ ^ 2) (μ - t)).map (fun x ↦ μ - x) = μ
    rw [integral_map hmeas.aemeasurable measurable_id.aestronglyMeasurable]; simp only [id_eq]
    rw [integral_sub (integrable_const μ) (integrable_cantelliExtremalMeasure _ _ _),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_id_cantelliExtremalMeasure hv hu, sub_zero]
  · have hvar := variance_id_cantelliExtremalMeasure hv hu
    rw [variance_eq_integral measurable_id.aemeasurable] at hvar
    simp only [id_eq, integral_id_cantelliExtremalMeasure hv hu, sub_zero] at hvar
    rw [integral_map hmeas.aemeasurable hasm]
    simpa only [sub_sub_cancel_left, neg_sq] using hvar

/-- The mapped `cantelliExtremalMeasure` attains `(μ - t)^2 / (σ^2 + (μ - t)^2)` on `Set.Ioi t`. -/
theorem cantelliExtremalMeasure_map_sub_real_Ioi {μ σ t : ℝ} (htμ : t < μ) :
    ((cantelliExtremalMeasure (σ ^ 2) (μ - t)).map (fun x ↦ μ - x)).real (Set.Ioi t) =
      (μ - t) ^ 2 / (σ ^ 2 + (μ - t) ^ 2) := by
  have hu : 0 < μ - t := sub_pos.mpr htμ
  have hmeas : Measurable (fun x : ℝ ↦ μ - x) := measurable_const.sub measurable_id
  have hpre : (fun x : ℝ ↦ μ - x) ⁻¹' Set.Ioi t = ({x : ℝ | μ - t ≤ x})ᶜ := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    constructor <;> intro h <;> linarith
  have hset_meas : MeasurableSet {x : ℝ | μ - t ≤ x} := measurableSet_Ici
  rw [measureReal_def, Measure.map_apply hmeas measurableSet_Ioi, hpre, ← measureReal_def,
    probReal_compl_eq_one_sub hset_meas, cantelliExtremalMeasure_real_Ici (sq_nonneg σ) hu]
  field_simp [(add_pos_of_nonneg_of_pos (sq_nonneg σ) (sq_pos_of_pos hu)).ne']; ring

/-- **MAD tail bound (`p = 1`, lower bound)**: `1 - d / (2 * (μ - t)) ≤ P.real (Set.Ici t)`. -/
theorem probReal_Ici_mad_ge {μ d t : ℝ} (hd : 0 ≤ d) (ht : t < μ - d / 2)
    {P : Measure ℝ} (hP : P ∈ madAmbiguity μ d) :
    1 - d / (2 * (μ - t)) ≤ P.real (Set.Ici t) := by
  rw [mem_madAmbiguity_iff] at hP; rcases hP with ⟨_, hid, hmean, habs_int, habs_eq⟩
  have hid' : Integrable (fun x : ℝ ↦ x) P := hid
  have hlin_int : Integrable (fun x : ℝ ↦ x - μ) P := hid'.sub (integrable_const μ)
  have hlin_eq : ∫ x, (x - μ) ∂P = 0 := by
    rw [integral_sub hid' (integrable_const μ), integral_const, probReal_univ, smul_eq_mul,
      one_mul, hmean, sub_self]
  let g : ℝ → ℝ := fun x ↦ max (μ - x) 0
  have hg_eq : g = fun x ↦ (|x - μ| - (x - μ)) / 2 := by
    ext x; rcases le_total x μ with hx | hx
    · simp only [g, abs_of_nonpos (sub_nonpos.mpr hx), neg_sub, max_eq_left (sub_nonneg.mpr hx)]
      ring
    · simp only [g, abs_of_nonneg (sub_nonneg.mpr hx), max_eq_right (sub_nonpos.mpr hx)]; ring
  have hpt : ∀ x : ℝ, (Set.Iio t).indicator (fun _ ↦ μ - t) x ≤ g x := fun x ↦ by
    by_cases hx : x < t
    · rw [Set.indicator_of_mem hx]; exact le_max_of_le_left (by linarith)
    · rw [Set.indicator_of_notMem hx]; exact le_max_right _ _
  have hmarkov : (μ - t) * P.real (Set.Iio t) ≤ d / 2 := by
    calc (μ - t) * P.real (Set.Iio t)
        = ∫ x, (Set.Iio t).indicator (fun _ ↦ μ - t) x ∂P := by
            rw [integral_indicator_const _ measurableSet_Iio, smul_eq_mul, mul_comm]
      _ ≤ ∫ x, g x ∂P := integral_mono ((integrable_const _).indicator measurableSet_Iio)
            (hg_eq ▸ (habs_int.sub hlin_int).div_const 2) hpt
      _ = d / 2 := by
            rw [hg_eq, integral_div, integral_sub habs_int hlin_int, habs_eq, hlin_eq, sub_zero]
  have hIio : P.real (Set.Iio t) ≤ d / (2 * (μ - t)) :=
    (le_div_iff₀ (by linarith : 0 < 2 * (μ - t))).mpr (by linarith)
  rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]; linarith

/-- **MAD tail bound (`p = 1`, attain)**: `P_{twoPointLaw}.real (Set.Ici t) → 1 - d/(2(μ-t))`. -/
theorem tendsto_probReal_Ici_mad_twoPointLaw {μ d t : ℝ} (hd : 0 < d) (ht : t < μ - d / 2) :
    Tendsto (fun v₁ ↦ (twoPointLaw μ v₁ (madTwoPointRight μ d v₁)).real (Set.Ici t))
      (𝓝[<] t) (𝓝 (1 - d / (2 * (μ - t)))) := by
  have htμ : t < μ := by linarith
  have hlim : Tendsto (fun v₁ ↦ 1 - d / (2 * (μ - v₁))) (𝓝[<] t)
      (𝓝 (1 - d / (2 * (μ - t)))) :=
    (continuousAt_const.sub (continuousAt_const.div
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
      (mul_pos two_pos (sub_pos.mpr htμ)).ne')).tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v₁ (hv₁ : v₁ < t)
  have hv₁_mad : v₁ < μ - d / 2 := hv₁.trans ht
  have hv₂_gt : μ < madTwoPointRight μ d v₁ := madTwoPointRight_gt_mu hd hv₁_mad
  rw [twoPointLaw_real_Ici (by linarith) hv₂_gt.le (by linarith) hv₁ (htμ.trans hv₂_gt).le,
    twoPointWeight₂_madTwoPointRight hd hv₁_mad, madTwoPointWeight₂_apply]

/-- **MAD tail (`p = 1`, `sInf`)**: `sInf` on `madAmbiguity μ d` is `1 - d / (2 * (μ - t))`. -/
theorem sInf_probReal_Ici_mad_eq {μ d t : ℝ} (hd : 0 ≤ d) (ht : t < μ - d / 2) :
    sInf {P.real (Set.Ici t) | P ∈ madAmbiguity μ d} = 1 - d / (2 * (μ - t)) := by
  have h_lower : ∀ y ∈ {P.real (Set.Ici t) | P ∈ madAmbiguity μ d},
      1 - d / (2 * (μ - t)) ≤ y :=
    fun _ ⟨P, hP, h⟩ ↦ h ▸ probReal_Ici_mad_ge hd ht hP
  rcases hd.eq_or_lt with rfl | hd_pos
  · have hdirac : Measure.dirac μ ∈ madAmbiguity μ 0 :=
      madAmbiguity_def μ 0 ▸ dirac_mem_meanDispersionAmbiguity μ (by simp)
    refine le_antisymm ?_ (le_csInf ⟨_, Measure.dirac μ, hdirac, rfl⟩ h_lower)
    rw [zero_div, sub_zero]
    exact csInf_le ⟨_, h_lower⟩ ⟨Measure.dirac μ, hdirac, dirac_real_Ici (by linarith)⟩
  · refine sInf_eq_of_le_of_tendsto ⟨_, twoPointLaw μ (t - 1) (madTwoPointRight μ d (t - 1)),
      twoPointLaw_madTwoPointRight_mem hd_pos (by linarith), rfl⟩ h_lower
      (tendsto_probReal_Ici_mad_twoPointLaw hd_pos ht)
      (eventually_mem_nhdsWithin.mono fun _ hv₁ ↦
        ⟨_, twoPointLaw_madTwoPointRight_mem hd_pos (hv₁.trans ht), rfl⟩)

end Papers.arxiv_2409_17962
