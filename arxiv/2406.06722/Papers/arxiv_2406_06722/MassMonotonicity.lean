module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Locke, Dmitry E. Pelinovsky, "On
   smooth and peaked traveling waves in a local model for shallow water waves",
   arXiv:2406.06722, https://arxiv.org/abs/2406.06722. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06722.ExistenceWaves

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.LocalExtr

/-!
# Wave Mass, Complete Elliptic Integral Representation, and Mass Monotonicity (Lemma 7)

Formalizes Remark 9 (`M-Q`, eq. 782), the complete elliptic integral representation and endpoint
limits of the wave mass (eqs. 923–935), and Lemma 7 (`lem-stab-3`, eqs. 796–852) of Spencer Locke
and Dmitry E. Pelinovsky, *On smooth and peaked traveling waves in a local model for shallow water
waves* (`arXiv:2406.06722`).

## Main declarations
- `massIntegral`, `massIntegral_def`, `massIntegral_eq_signed_sqrt`: quadrature mass integral
  $\mathcal{M}(\mathcal{E}, c)$ and its integration-by-parts equivalence (eqs. 813, 924).
- `waveMass`, `waveMass_def`, `waveMomentum`, `waveMomentum_def`, `waveMass_eq_neg_momentum`,
  `waveMass_neg`, `remark_9_momentum_strictMono`: wave mass $\mathcal{M}(c) = -\mathcal{Q}(c) < 0$
  and monotonicity of momentum $\mathcal{Q}(c)$ on $(1, c_*)$ (`mass-monotonicity` eq. 722,
  Remark 9 `\label{M-Q}`, lines 778–789).
- `massIntegral_eq_elliptic`, `waveMass_eq_massIntegral`, `tendsto_waveMass_one`,
  `integral_peakedProfile`, `waveMass_cStar`: elliptic integral formula for
  $\mathcal{M}(\mathcal{E}, c)$, identity $\mathcal{M}(c) = \mathcal{M}(\mathcal{E}(c), c)$, and
  limits $\lim_{c \to 1^+} \mathcal{M}(c) = 0$ and
  $\lim_{c \to c_*^-} \mathcal{M}(c) = -\pi^3 / 24 = \int_{-\pi}^{\pi} \eta_{c_*}(u)\,du$
  (lines 922–935).
- `hasDerivAt_massIntegral_speed`, `hasDerivAt_massIntegral_energy`, `massDerivDet`,
  `massDerivDet_def`, `hasDerivAt_waveMass`, `massDerivDet_neg`, `deriv_waveMass_neg`,
  `lemma_7_mass_monotonicity`, `waveMass_mem_Ioo`: derivative formula for $\mathcal{M}'(c)$,
  negativity $\Delta(\mathcal{E}, c) < 0$, and strict decrease of $c \mapsto \mathcal{M}(c)$ on
  $(1, c_*)$ (Lemma 7 `\label{lem-stab-3}`, lines 796–852).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2406_06722

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

/-! ### Mass integral $\mathcal{M}(\mathcal{E}, c)$, wave mass $\mathcal{M}(c)$, and Remark 9 -/

/-- Quadrature mass integral
$\mathcal{M}(\mathcal{E}, c) = -2 \int_{-\sqrt{2\mathcal{E}}}^{\sqrt{2\mathcal{E}}}
\frac{\sqrt{2\mathcal{E} - \eta^2}}{\sqrt{c^2 - 2\eta}}\,d\eta$ (eq. 924). -/
@[expose] noncomputable def massIntegral (ℰ c : ℝ) : ℝ :=
  -2 * ∫ η in (-Real.sqrt (2 * ℰ))..(Real.sqrt (2 * ℰ)),
    Real.sqrt (2 * ℰ - η ^ 2) / Real.sqrt (c ^ 2 - 2 * η)

/-- Definitional unfolding of `massIntegral`. -/
theorem massIntegral_def (ℰ c : ℝ) :
    massIntegral ℰ c = -2 * ∫ η in (-Real.sqrt (2 * ℰ))..(Real.sqrt (2 * ℰ)),
      Real.sqrt (2 * ℰ - η ^ 2) / Real.sqrt (c ^ 2 - 2 * η) := rfl

/-- Wave mass $\mathcal{M}(c) = \int_{-\pi}^{\pi} \eta(u; c)\,du$ along the smooth single-lobe
wave family (`mass-monotonicity`, eq. 722). -/
@[expose] noncomputable def waveMass (c : ℝ) : ℝ :=
  ∫ u in (-Real.pi)..Real.pi, smoothWave c u

/-- Definitional unfolding of `waveMass`. -/
theorem waveMass_def (c : ℝ) : waveMass c = ∫ u in (-Real.pi)..Real.pi, smoothWave c u := rfl

/-- Wave momentum $\mathcal{Q}(c) = \int_{-\pi}^{\pi} (\partial_u \eta(u; c))^2\,du$ along the
smooth single-lobe wave family (Remark 9, eq. 786). -/
@[expose] noncomputable def waveMomentum (c : ℝ) : ℝ :=
  ∫ u in (-Real.pi)..Real.pi, (deriv (smoothWave c) u) ^ 2

/-- Definitional unfolding of `waveMomentum`. -/
theorem waveMomentum_def (c : ℝ) :
    waveMomentum c = ∫ u in (-Real.pi)..Real.pi, (deriv (smoothWave c) u) ^ 2 := rfl

private lemma ae_mem_Ioo_of_Ioc {a b : ℝ} : ∀ᵐ t ∂(volume.restrict (Ioc a b)), t ∈ Ioo a b := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  have hnull : volume (Ioc a b \ Ioo a b) = 0 := measure_mono_null (fun t ⟨ht1, ht2⟩ ↦
    mem_singleton_iff.mpr (le_antisymm ht1.2 (not_lt.mp fun hlt ↦ ht2 ⟨ht1.1, hlt⟩)))
    (measure_singleton b)
  have hae : ∀ᵐ t ∂volume, t ∉ Ioc a b \ Ioo a b :=
    ae_iff.mpr (by simpa only [Classical.not_not, Set.ofPred_mem_eq] using hnull)
  filter_upwards [hae] with t ht hmem; by_contra hnot; exact ht ⟨hmem, hnot⟩

private lemma integral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : ∀ x ∈ Ioo a b, f x = g x) : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact setIntegral_congr_ae measurableSet_Ioc
    ((ae_restrict_iff' measurableSet_Ioc).mp (ae_mem_Ioo_of_Ioc.mono fun x hx ↦ h x hx))

private lemma intervalIntegrable_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (h : ∀ x ∈ Ioo a b, f x = g x) :
    IntervalIntegrable g volume a b := by
  refine hf.congr_ae ?_; rw [uIoc_of_le hab]; exact ae_mem_Ioo_of_Ioc.mono fun x hx ↦ h x hx

private lemma hasDerivAt_intervalIntegral_of_dominated {a b x₀ : ℝ} (hab : a ≤ b)
    {F F' : ℝ → ℝ → ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 x₀) {bound : ℝ}
    (hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) (volume.restrict (Ioc a b)))
    (hF_int : IntervalIntegrable (F x₀) volume a b)
    (hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (Ioc a b)))
    (h_bound : ∀ t ∈ Ioo a b, ∀ x ∈ s, |F' x t| ≤ bound)
    (h_diff : ∀ t ∈ Ioo a b, ∀ x ∈ s, HasDerivAt (F · t) (F' x t) x) :
    HasDerivAt (fun x ↦ ∫ t in a..b, F x t) (∫ t in a..b, F' x₀ t) x₀ := by
  have hae := ae_mem_Ioo_of_Ioc (a := a) (b := b)
  simpa only [intervalIntegral.integral_of_le hab] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int.1 hF'_meas
      (hae.mono fun t ht x hx ↦ by rw [Real.norm_eq_abs]; exact h_bound t ht x hx)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hae.mono fun t ht x hx ↦ h_diff t ht x hx)).2

private lemma integral_eq_sub_of_hasDerivAt_Icc {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a b) : ∫ x in a..b, f' x = f b - f a :=
  integral_eq_sub_of_hasDerivAt_of_tendsto hab hderiv hint
    ((hcont a ⟨le_rfl, hab.le⟩).mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsGT hab)))
    ((hcont b ⟨hab.le, le_rfl⟩).mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsLT hab)))

private lemma integral_hasDerivAt_pi2_eq_zero {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc (-Real.pi / 2) (Real.pi / 2)))
    (hderiv : ∀ θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2), HasDerivAt f (f' θ) θ)
    (hint : IntervalIntegrable f' volume (-Real.pi / 2) (Real.pi / 2))
    (h_end : f (Real.pi / 2) = 0 ∧ f (-Real.pi / 2) = 0) :
    ∫ θ in (-Real.pi / 2)..(Real.pi / 2), f' θ = 0 := by
  rw [integral_eq_sub_of_hasDerivAt_Icc (by linarith [Real.pi_pos]) hcont hderiv hint,
    h_end.1, h_end.2, sub_self]

private lemma integral_pi_eq_two_mul_half_of_even {f : ℝ → ℝ}
    (hcont : Continuous f) (heven : ∀ u, f (-u) = f u) :
    ∫ u in (-Real.pi)..Real.pi, f u = 2 * ∫ u in (0 : ℝ)..Real.pi, f u := by
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := -Real.pi) (b := 0) (c := Real.pi)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hneg_side : (∫ u in (-Real.pi)..0, f u) = ∫ u in (0 : ℝ)..Real.pi, f u := by
    have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) (f := f)
    simp only [neg_zero] at h1; rw [← h1]; congr 1; ext u; exact heven u
  rw [hsplit, hneg_side]; ring

private lemma primitive_Icc_props {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hint : IntervalIntegrable f volume a b) (hsm : StronglyMeasurable f)
    (hcont_open : ∀ s ∈ Ioo a b, ContinuousAt f s) :
    let F : ℝ → ℝ := fun s ↦ ∫ t in a..s, f t
    ContinuousOn F (Icc a b) ∧ ∀ s ∈ Ioo a b, HasDerivAt F (f s) s := by
  dsimp only; constructor
  · refine (intervalIntegral.continuousOn_primitive_Icc
      (hint.1.congr_set_ae Ioc_ae_eq_Icc.symm)).congr fun s hs ↦ ?_
    change ∫ t in a..s, f t = ∫ t in Icc a s, f t
    rw [intervalIntegral.integral_of_le hs.1, setIntegral_congr_set Ioc_ae_eq_Icc]
  · intro s hs
    exact intervalIntegral.integral_hasDerivAt_right
      (hint.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hab.le ▸ Ioo_subset_Icc_self hs)))
      hsm.stronglyMeasurableAtFilter (hcont_open s hs)

private lemma sin_pos_of_mem_Ioo_pi2 {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])

private lemma cos_pos_of_mem_Ioo_pi2 {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩

private lemma sin_sq_le_one (θ : ℝ) : Real.sin θ ^ 2 ≤ 1 := by
  nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]

private lemma sin_sq_lt_one_of_cos_pos {θ : ℝ} (hc : 0 < Real.cos θ) : Real.sin θ ^ 2 < 1 := by
  nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hc]

private lemma rad_pos_of_mem_smooth {c ℰ : ℝ} (hc : 0 < c) (hℰ : ℰ ∈ Ioo 0 (energyCrit c))
    (θ : ℝ) : 0 < c ^ 2 - 2 * Real.sqrt (2 * ℰ) * Real.sin θ := by
  have := sqrt_two_mul_lt_half_sq hc hℰ.2; nlinarith [Real.sin_le_one θ, Real.sqrt_nonneg (2 * ℰ)]

private lemma hasDerivAt_two_mul_sqrt {E : ℝ} (hE : 0 < E) :
    HasDerivAt (fun x : ℝ ↦ Real.sqrt (2 * x)) (1 / Real.sqrt (2 * E)) E := by
  have hd0 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 E := by simpa using (hasDerivAt_id E).const_mul 2
  refine ((Real.hasDerivAt_sqrt (by positivity : 2 * E ≠ 0)).comp E hd0).congr_deriv ?_
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * E)).ne']

private lemma hasDerivAt_sqrt_c_sub_two_a_sin {c a : ℝ} (ha_lt : a < c ^ 2 / 2) (ha_nn : 0 ≤ a)
    (θ : ℝ) : HasDerivAt (fun x : ℝ ↦ Real.sqrt (c ^ 2 - 2 * a * Real.sin x))
      (-a * Real.cos θ / Real.sqrt (c ^ 2 - 2 * a * Real.sin θ)) θ := by
  have hrad : 0 < c ^ 2 - 2 * a * Real.sin θ := by nlinarith [Real.sin_le_one θ]
  have hd0 : HasDerivAt (fun x : ℝ ↦ c ^ 2 - 2 * a * Real.sin x) (-2 * a * Real.cos θ) θ := by
    convert (hasDerivAt_const θ (c ^ 2)).sub ((Real.hasDerivAt_sin θ).const_mul (2 * a)) using 1
    ring
  refine ((Real.hasDerivAt_sqrt hrad.ne').comp θ hd0).congr_deriv ?_
  field_simp [(Real.sqrt_pos.mpr hrad).ne']

private lemma hasDerivAt_cos_sq_div_sqrt_rad {c θ : ℝ} {f : ℝ → ℝ} {f' E : ℝ}
    (hrad : 0 < c ^ 2 - 2 * f E * Real.sin θ) (hf : HasDerivAt f f' E) :
    HasDerivAt (fun x ↦ Real.cos θ ^ 2 / Real.sqrt (c ^ 2 - 2 * f x * Real.sin θ))
      (Real.cos θ ^ 2 * Real.sin θ * f' /
        (Real.sqrt (c ^ 2 - 2 * f E * Real.sin θ) * (c ^ 2 - 2 * f E * Real.sin θ))) E := by
  have hd0 : HasDerivAt (fun x ↦ c ^ 2 - 2 * f x * Real.sin θ) (-2 * f' * Real.sin θ) E := by
    convert (hasDerivAt_const E (c ^ 2)).sub ((hf.const_mul 2).mul_const (Real.sin θ)) using 1
    ring
  refine ((hasDerivAt_const E (Real.cos θ ^ 2)).div
    ((Real.hasDerivAt_sqrt hrad.ne').comp E hd0) (Real.sqrt_pos.mpr hrad).ne').congr_deriv ?_
  dsimp only [Function.comp_apply]
  obtain ⟨s, hs⟩ : ∃ s, Real.sqrt (c ^ 2 - 2 * f E * Real.sin θ) = s := ⟨_, rfl⟩
  have hs_pos : 0 < s := hs ▸ Real.sqrt_pos.mpr hrad
  have hs_sq : s ^ 2 = c ^ 2 - 2 * f E * Real.sin θ := by rw [← hs]; exact Real.sq_sqrt hrad.le
  rw [hs]; field_simp [hs_pos.ne', hrad.ne']
  have hrad' : -(Real.sin θ * f E * 2) + c ^ 2 ≠ 0 := by linarith
  rw [hs_sq]; field_simp [hrad']; ring

private lemma trig_div_sqrt_continuous {c a : ℝ} (ha_lt : a < c ^ 2 / 2) (ha_nn : 0 ≤ a)
    {k : ℝ → ℝ} (hk : Continuous k) :
    Continuous fun θ : ℝ ↦ k θ / Real.sqrt (c ^ 2 - 2 * a * Real.sin θ) :=
  hk.div (by fun_prop) fun θ ↦ (Real.sqrt_pos.mpr (by nlinarith [Real.sin_le_one θ])).ne'

private lemma trig_div_sqrt_cube_continuous {c a : ℝ} (ha_lt : a < c ^ 2 / 2) (ha_nn : 0 ≤ a)
    {k : ℝ → ℝ} (hk : Continuous k) :
    Continuous fun θ : ℝ ↦ k θ /
      (Real.sqrt (c ^ 2 - 2 * a * Real.sin θ) * (c ^ 2 - 2 * a * Real.sin θ)) :=
  hk.div ((by fun_prop : Continuous fun θ ↦ Real.sqrt (c ^ 2 - 2 * a * Real.sin θ)).mul
    (by fun_prop)) fun θ ↦ mul_ne_zero
      (Real.sqrt_pos.mpr (by nlinarith [Real.sin_le_one θ])).ne' (by nlinarith [Real.sin_le_one θ])

private lemma intervalIntegrable_weight_mul {c ℰ : ℝ} (hc : 0 < c)
    (hℰ : ℰ ∈ Ioo 0 (energyCrit c)) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-Real.sqrt (2 * ℰ)) (Real.sqrt (2 * ℰ)))) :
    IntervalIntegrable
      (fun η : ℝ ↦ g η / (Real.sqrt (2 * ℰ - η ^ 2) * Real.sqrt (c ^ 2 - 2 * η)))
      volume (-Real.sqrt (2 * ℰ)) (Real.sqrt (2 * ℰ)) := by
  set a := Real.sqrt (2 * ℰ); have ha : 0 < a := Real.sqrt_pos.mpr (by linarith [hℰ.1])
  have ha_lt : a < c ^ 2 / 2 := sqrt_two_mul_lt_half_sq hc hℰ.2
  have hinv : IntervalIntegrable (fun η : ℝ ↦ 1 / Real.sqrt (2 * ℰ - η ^ 2)) volume (-a) a := by
    simpa only [a, Real.sq_sqrt (by linarith [hℰ.1] : 0 ≤ 2 * ℰ)] using
      intervalIntegrable_inv_sqrt_quad ha
  have hnum : ContinuousOn (fun η : ℝ ↦ g η / Real.sqrt (c ^ 2 - 2 * η)) (uIcc (-a) a) := by
    rw [uIcc_of_le (by linarith : -a ≤ a)]
    exact hg.div (by fun_prop) fun η hη ↦ (Real.sqrt_pos.mpr (by linarith [hη.2, ha_lt])).ne'
  convert hinv.continuousOn_mul hnum using 1; ext η; ring

private lemma integral_weight_pos {c ℰ : ℝ} (hc : 0 < c) (hℰ : ℰ ∈ Ioo 0 (energyCrit c)) :
    0 < ∫ η in (-Real.sqrt (2 * ℰ))..(Real.sqrt (2 * ℰ)),
      1 / (Real.sqrt (2 * ℰ - η ^ 2) * Real.sqrt (c ^ 2 - 2 * η)) := by
  set a := Real.sqrt (2 * ℰ); have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith [hℰ.1])
  have ha_lt : a < c ^ 2 / 2 := sqrt_two_mul_lt_half_sq hc hℰ.2
  set w : ℝ → ℝ := fun η ↦ 1 / (Real.sqrt (2 * ℰ - η ^ 2) * Real.sqrt (c ^ 2 - 2 * η))
  have hw0 : IntervalIntegrable w volume (-a) a := by
    simpa only [w, mul_one_div] using intervalIntegrable_weight_mul hc hℰ
      (g := fun _ : ℝ ↦ (1 : ℝ)) continuousOn_const
  rw [intervalIntegral.integral_of_le (by linarith), setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun η ↦ div_nonneg zero_le_one (by positivity))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hw0)]
  have hsub : Ioo (-a) a ⊆ Function.support w ∩ Ioc (-a) a := fun η hη ↦ by
    refine ⟨ne_of_gt ?_, Ioo_subset_Ioc_self hη⟩
    have hsq := sq_lt_of_abs_lt_sqrt hℰ.1.le (abs_lt.mpr hη); dsimp only [w]
    exact div_pos zero_lt_one (mul_pos (Real.sqrt_pos.mpr (by linarith))
      (Real.sqrt_pos.mpr (by linarith [hη.2, ha_lt])))
  exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith))
    (measure_mono hsub)

private lemma trig_to_eta_integral {ℰ : ℝ} (hℰ : 0 < ℰ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-Real.sqrt (2 * ℰ)) (Real.sqrt (2 * ℰ))))
    (hsm_g : StronglyMeasurable fun η : ℝ ↦ g η / Real.sqrt (2 * ℰ - η ^ 2)) :
    ∫ η in (-Real.sqrt (2 * ℰ))..(Real.sqrt (2 * ℰ)), g η / Real.sqrt (2 * ℰ - η ^ 2) =
      ∫ θ in (-Real.pi / 2)..(Real.pi / 2), g (Real.sqrt (2 * ℰ) * Real.sin θ) := by
  set a := Real.sqrt (2 * ℰ); have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = 2 * ℰ := Real.sq_sqrt (by positivity)
  have hinv : IntervalIntegrable (fun η : ℝ ↦ 1 / Real.sqrt (2 * ℰ - η ^ 2)) volume (-a) a := by
    simpa only [a, ha_sq] using intervalIntegrable_inv_sqrt_quad ha
  have hint : IntervalIntegrable (fun η : ℝ ↦ g η / Real.sqrt (2 * ℰ - η ^ 2)) volume (-a) a := by
    convert hinv.continuousOn_mul (by rwa [uIcc_of_le (by linarith : -a ≤ a)]) using 1; ext η; ring
  obtain ⟨hF_cont, hF_deriv⟩ := primitive_Icc_props (by linarith : -a < a) hint hsm_g fun s hs ↦ by
    have hsq_lt := sq_lt_of_abs_lt_sqrt hℰ.le (abs_lt.mpr hs)
    exact ((hg s (Ioo_subset_Icc_self hs)).continuousAt (Icc_mem_nhds hs.1 hs.2)).div
      ((continuous_const.sub (continuous_pow 2)).sqrt.continuousAt) (by positivity)
  set F : ℝ → ℝ := fun s ↦ ∫ t in (-a)..s, g t / Real.sqrt (2 * ℰ - t ^ 2)
  have hφ_mem : ∀ θ ∈ Icc (-Real.pi / 2) (Real.pi / 2), a * Real.sin θ ∈ Icc (-a) a :=
    fun θ _ ↦ ⟨by nlinarith [Real.neg_one_le_sin θ], by nlinarith [Real.sin_le_one θ]⟩
  have hftc := integral_eq_sub_of_hasDerivAt_Icc (a := -Real.pi / 2) (b := Real.pi / 2)
    (f := fun θ ↦ F (a * Real.sin θ)) (f' := fun θ ↦ g (a * Real.sin θ))
    (by linarith [Real.pi_pos]) (hF_cont.comp (by fun_prop) hφ_mem)
    (fun θ hθ ↦ by
      have hcos := cos_pos_of_mem_Ioo_pi2 hθ; have hsin_lt := sin_sq_lt_one_of_cos_pos hcos
      have hφ_ioo : a * Real.sin θ ∈ Ioo (-a) a :=
        ⟨by nlinarith [Real.neg_one_le_sin θ, sq_nonneg (Real.sin θ + 1)],
         by nlinarith [Real.sin_le_one θ, sq_nonneg (Real.sin θ - 1)]⟩
      refine ((hF_deriv (a * Real.sin θ) hφ_ioo).comp θ
        ((Real.hasDerivAt_sin θ).const_mul a)).congr_deriv ?_
      have hden : 2 * ℰ - (a * Real.sin θ) ^ 2 = (a * Real.cos θ) ^ 2 := by
        rw [← ha_sq]; linear_combination -a ^ 2 * Real.sin_sq_add_cos_sq θ
      rw [hden, Real.sqrt_sq (by positivity)]; field_simp [ha.ne', hcos.ne'])
    ((hg.comp (by fun_prop : Continuous fun θ : ℝ ↦ a * Real.sin θ).continuousOn hφ_mem
      ).intervalIntegrable_of_Icc (by linarith [Real.pi_pos]))
  have hpi2 : -Real.pi / 2 = -(Real.pi / 2) := by ring
  rw [Real.sin_pi_div_two, mul_one, hpi2, Real.sin_neg, Real.sin_pi_div_two, mul_neg_one, ← hpi2,
    show F (-a) = 0 by simp [F], sub_zero] at hftc
  exact hftc.symm

private lemma massIntegral_eq_trig {c ℰ : ℝ} (hc : 0 < c) (hℰ : ℰ ∈ Ioo 0 (energyCrit c)) :
    massIntegral ℰ c = -4 * ℰ * ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      Real.cos θ ^ 2 / Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * ℰ) * Real.sin θ) := by
  set a := Real.sqrt (2 * ℰ); have ha_sq : a ^ 2 = 2 * ℰ := Real.sq_sqrt (by linarith [hℰ.1])
  have ha_lt : a < c ^ 2 / 2 := sqrt_two_mul_lt_half_sq hc hℰ.2
  have hg_cont : ContinuousOn (fun η : ℝ ↦ (2 * ℰ - η ^ 2) / Real.sqrt (c ^ 2 - 2 * η))
      (Icc (-a) a) :=
    (by fun_prop : ContinuousOn (fun η : ℝ ↦ 2 * ℰ - η ^ 2) (Icc (-a) a)).div (by fun_prop)
      fun η hη ↦ (Real.sqrt_pos.mpr (by linarith [hη.2, ha_lt])).ne'
  have hrew : (∫ η in (-a)..a, Real.sqrt (2 * ℰ - η ^ 2) / Real.sqrt (c ^ 2 - 2 * η)) =
      ∫ η in (-a)..a,
        ((2 * ℰ - η ^ 2) / Real.sqrt (c ^ 2 - 2 * η)) / Real.sqrt (2 * ℰ - η ^ 2) := by
    refine integral_congr_Ioo (by linarith [Real.sqrt_nonneg (2 * ℰ)]) fun η hη ↦ ?_
    have hsq_lt := sq_lt_of_abs_lt_sqrt hℰ.1.le (abs_lt.mpr hη)
    set r := Real.sqrt (2 * ℰ - η ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    field_simp [hr_pos.ne']; rw [Real.sq_sqrt (by linarith)]
  rw [massIntegral_def]; dsimp only [a] at hrew ⊢
  rw [hrew, trig_to_eta_integral hℰ.1 hg_cont (by measurability : Measurable _).stronglyMeasurable]
  have htrig_rew : (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      (2 * ℰ - (a * Real.sin θ) ^ 2) / Real.sqrt (c ^ 2 - 2 * (a * Real.sin θ))) =
      2 * ℰ * ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        Real.cos θ ^ 2 / Real.sqrt (c ^ 2 - 2 * a * Real.sin θ) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext θ
    have hnum : 2 * ℰ - (a * Real.sin θ) ^ 2 = 2 * ℰ * Real.cos θ ^ 2 := by
      rw [mul_pow, ha_sq]; linear_combination -(2 * ℰ) * Real.sin_sq_add_cos_sq θ
    rw [hnum, show c ^ 2 - 2 * (a * Real.sin θ) = c ^ 2 - 2 * a * Real.sin θ by ring]; ring
  dsimp only [a] at htrig_rew; rw [htrig_rew]; ring

/-- Equivalence between the two quadrature expressions for $\mathcal{M}(\mathcal{E}, c)$ via
integration by parts (eqs. 813 and 924):
$\mathcal{M}(\mathcal{E}, c) = 2 \int_{-\sqrt{2\mathcal{E}}}^{\sqrt{2\mathcal{E}}}
\frac{\eta \sqrt{c^2 - 2\eta}}{\sqrt{2\mathcal{E} - \eta^2}}\,d\eta$. -/
theorem massIntegral_eq_signed_sqrt {c ℰ : ℝ} (hc : 0 < c) (hℰ : ℰ ∈ Ioo 0 (energyCrit c)) :
    massIntegral ℰ c = 2 * ∫ η in (-Real.sqrt (2 * ℰ))..(Real.sqrt (2 * ℰ)),
      η * Real.sqrt (c ^ 2 - 2 * η) / Real.sqrt (2 * ℰ - η ^ 2) := by
  set a := Real.sqrt (2 * ℰ); have ha_sq : a ^ 2 = 2 * ℰ := Real.sq_sqrt (by linarith [hℰ.1])
  have ha_lt : a < c ^ 2 / 2 := sqrt_two_mul_lt_half_sq hc hℰ.2
  have hg_cont : ContinuousOn (fun η : ℝ ↦ η * Real.sqrt (c ^ 2 - 2 * η)) (Icc (-a) a) :=
    (by fun_prop : Continuous fun η : ℝ ↦ η * Real.sqrt (c ^ 2 - 2 * η)).continuousOn
  rw [trig_to_eta_integral hℰ.1 hg_cont (by measurability : Measurable _).stronglyMeasurable]
  have hi1 : IntervalIntegrable (fun θ : ℝ ↦ -Real.sin θ * Real.sqrt (c ^ 2 - 2 * a * Real.sin θ))
      volume (-Real.pi / 2) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 := (trig_div_sqrt_continuous ha_lt (Real.sqrt_nonneg _)
    (by fun_prop : Continuous fun θ ↦ a * Real.cos θ ^ 2)).intervalIntegrable
      (μ := volume) (-Real.pi / 2) (Real.pi / 2)
  have hibp := integral_hasDerivAt_pi2_eq_zero
    (by fun_prop : Continuous fun θ ↦ Real.cos θ * Real.sqrt (c ^ 2 - 2 * a * Real.sin θ)
      ).continuousOn
    (fun θ _ ↦ by
      have hrad : 0 < c ^ 2 - 2 * a * Real.sin θ := rad_pos_of_mem_smooth hc hℰ θ
      refine ((Real.hasDerivAt_cos θ).mul
        (hasDerivAt_sqrt_c_sub_two_a_sin ha_lt (Real.sqrt_nonneg _) θ)).congr_deriv ?_
      dsimp only [Pi.neg_apply]
      obtain ⟨s, hs⟩ : ∃ s, Real.sqrt (c ^ 2 - 2 * a * Real.sin θ) = s := ⟨_, rfl⟩
      have hs_pos : 0 < s := hs ▸ Real.sqrt_pos.mpr hrad
      rw [hs]; field_simp [hs_pos.ne'])
    (hi1.add hi2.neg) ⟨by simp, by simp [show -Real.pi / 2 = -(Real.pi / 2) by ring]⟩
  rw [intervalIntegral.integral_add hi1 hi2.neg] at hibp
  dsimp only [Pi.neg_apply] at hibp
  have hneg2 : (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      -(a * Real.cos θ ^ 2 / Real.sqrt (c ^ 2 - 2 * a * Real.sin θ))) =
      -(∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        a * Real.cos θ ^ 2 / Real.sqrt (c ^ 2 - 2 * a * Real.sin θ)) :=
    intervalIntegral.integral_neg (a := -Real.pi / 2) (b := Real.pi / 2)
      (f := fun θ ↦ a * Real.cos θ ^ 2 / Real.sqrt (c ^ 2 - 2 * a * Real.sin θ))
  have hsin_eq : (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      a * Real.sin θ * Real.sqrt (c ^ 2 - 2 * (a * Real.sin θ))) =
      -a * ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        -Real.sin θ * Real.sqrt (c ^ 2 - 2 * a * Real.sin θ) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext θ
    rw [show c ^ 2 - 2 * (a * Real.sin θ) = c ^ 2 - 2 * a * Real.sin θ by ring]; ring
  have hcos_eq : (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      a * Real.cos θ ^ 2 / Real.sqrt (c ^ 2 - 2 * a * Real.sin θ)) =
      a * ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        Real.cos θ ^ 2 / Real.sqrt (c ^ 2 - 2 * a * Real.sin θ) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext θ; ring
  have hibp_eq : (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      -Real.sin θ * Real.sqrt (c ^ 2 - 2 * a * Real.sin θ)) =
      ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        a * Real.cos θ ^ 2 / Real.sqrt (c ^ 2 - 2 * a * Real.sin θ) := by linarith [hibp, hneg2]
  rw [hsin_eq, hibp_eq, hcos_eq, massIntegral_eq_trig hc hℰ]
  have hscale : -4 * ℰ = 2 * (-a * a) := by nlinarith [ha_sq]
  rw [hscale]; ring

/-- **Remark 9** (`M-Q`, eq. 782): along the smooth traveling wave branch for $c \in (1, c_*)$,
the wave mass equals minus the squared $L^2(-\pi, \pi)$ norm of $\partial_u \eta$,
$\mathcal{M}(c) = -\int_{-\pi}^{\pi} (\partial_u \eta(u; c))^2\,du = -\mathcal{Q}(c)$. -/
theorem waveMass_eq_neg_momentum {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    waveMass c = -waveMomentum c ∧
      waveMass c = -∫ u in (-Real.pi)..Real.pi, (deriv (smoothWave c) u) ^ 2 := by
  obtain ⟨hwave, _, _, _⟩ := smoothWave_props hc
  obtain ⟨hprof, hsmooth, hode⟩ := isSmoothSingleLobeWave_iff.mp hwave
  obtain ⟨hper, _, _, _⟩ := isSingleLobeProfile_iff.mp hprof
  have hzm := zero_mean_constraint_of_periodic_ode hper hode
  have hd_cont : Continuous (deriv (smoothWave c)) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp (hsmooth.of_le (by decide))).2.2.continuous
  rw [intervalIntegral.integral_add (f := smoothWave c) (g := fun u ↦ (deriv (smoothWave c) u) ^ 2)
    (hsmooth.continuous.intervalIntegrable _ _) ((hd_cont.pow 2).intervalIntegrable _ _)] at hzm
  rw [waveMass_def, waveMomentum_def]; exact ⟨by linarith, by linarith⟩

/-- Strict negativity of the wave mass $\mathcal{M}(c) < 0$ for every $c \in (1, c_*)$
(Remark 9, eq. 782). -/
theorem waveMass_neg {c : ℝ} (hc : c ∈ Ioo 1 cStar) : waveMass c < 0 := by
  obtain ⟨hwave, h0, hpi, _⟩ := smoothWave_props hc
  obtain ⟨_, hsmooth, _⟩ := isSmoothSingleLobeWave_iff.mp hwave
  have hℰ_pos : 0 < smoothWaveEnergy c := (smoothWaveEnergy_spec hc).1.1
  have hd_cont : Continuous (deriv (smoothWave c)) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp (hsmooth.of_le (by decide))).2.2.continuous
  obtain ⟨u₀, hu₀, hslope⟩ := exists_deriv_eq_slope (smoothWave c) Real.pi_pos
    hsmooth.continuous.continuousOn (hsmooth.differentiable (by decide)).differentiableOn
  have hd_ne : deriv (smoothWave c) u₀ ≠ 0 := by
    rw [hslope, h0, hpi]; intro h0_eq
    have hnum := (div_eq_zero_iff.mp h0_eq).resolve_right (sub_ne_zero.mpr Real.pi_pos.ne')
    linarith [Real.sqrt_pos.mpr (by positivity : 0 < 2 * smoothWaveEnergy c)]
  have hq_pos : 0 < ∫ u in (-Real.pi)..Real.pi, (deriv (smoothWave c) u) ^ 2 :=
    intervalIntegral.integral_pos (by linarith [Real.pi_pos]) (hd_cont.pow 2).continuousOn
      (fun u _ ↦ sq_nonneg _) ⟨u₀, ⟨by linarith [hu₀.1, Real.pi_pos], by linarith [hu₀.2]⟩,
        sq_pos_of_ne_zero hd_ne⟩
  linarith [(waveMass_eq_neg_momentum hc).2]

/-! ### Complete elliptic integral formula, quadrature mass, and endpoint limits -/

/-- Complete elliptic integral representation of $\mathcal{M}(\mathcal{E}, c)$ for $c > 0$ and
$\mathcal{E} \in (0, \mathcal{E}_c)$ (eqs. 924–929):
$$\mathcal{M}(\mathcal{E}, c) = -\frac{2}{3}\sqrt{c^2 + 2\sqrt{2\mathcal{E}}}
\left[c^2 E(k) - (c^2 - 2\sqrt{2\mathcal{E}}) K(k)\right], \quad
k = \sqrt{\frac{4\sqrt{2\mathcal{E}}}{c^2 + 2\sqrt{2\mathcal{E}}}}.$$ -/
theorem massIntegral_eq_elliptic {c ℰ : ℝ} (hc : 0 < c) (hℰ : ℰ ∈ Ioo 0 (energyCrit c)) :
    let k := Real.sqrt (4 * Real.sqrt (2 * ℰ) / (c ^ 2 + 2 * Real.sqrt (2 * ℰ)))
    massIntegral ℰ c = -(2 / 3 : ℝ) * Real.sqrt (c ^ 2 + 2 * Real.sqrt (2 * ℰ)) *
      (c ^ 2 * completeEllipticE k - (c ^ 2 - 2 * Real.sqrt (2 * ℰ)) * completeEllipticK k) := by
  dsimp only; set a := Real.sqrt (2 * ℰ)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith [hℰ.1])
  have ha_sq : a ^ 2 = 2 * ℰ := Real.sq_sqrt (by linarith [hℰ.1])
  have ha_lt : a < c ^ 2 / 2 := sqrt_two_mul_lt_half_sq hc hℰ.2
  set A := c ^ 2 + 2 * a; have hA_pos : 0 < A := by positivity
  set k := Real.sqrt (4 * a / A)
  have hk_sq : k ^ 2 = 4 * a / A := Real.sq_sqrt (by positivity)
  have hrad_pos : ∀ θ : ℝ, 0 < 1 - k ^ 2 * Real.sin θ ^ 2 := fun θ ↦ by
    have := sin_sq_le_one θ; rw [hk_sq, div_mul_eq_mul_div, sub_pos, div_lt_one hA_pos]
    dsimp only [A]; nlinarith
  have hcont_int : ContinuousOn (fun t : ℝ ↦ Real.sqrt (2 * ℰ - t ^ 2) / Real.sqrt (c ^ 2 - 2 * t))
      (Icc (-a) a) :=
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ Real.sqrt (2 * ℰ - t ^ 2)) (Icc (-a) a)).div
      (by fun_prop) fun t ht ↦ (Real.sqrt_pos.mpr (by linarith [ht.2, ha_lt])).ne'
  obtain ⟨hF_cont, hF_deriv⟩ := primitive_Icc_props (by linarith : -a < a)
    (hcont_int.intervalIntegrable_of_Icc (by linarith))
    ((by measurability : Measurable _).stronglyMeasurable) fun s hs ↦
      ((continuous_const.sub (continuous_pow 2)).sqrt.continuousAt).div
        ((continuous_const.sub (continuous_const.mul continuous_id)).sqrt.continuousAt)
        (Real.sqrt_pos.mpr (by linarith [hs.2, ha_lt])).ne'
  set F : ℝ → ℝ := fun s ↦ ∫ t in (-a)..s, Real.sqrt (2 * ℰ - t ^ 2) / Real.sqrt (c ^ 2 - 2 * t)
  set φ : ℝ → ℝ := fun θ ↦ a * (2 * Real.sin θ ^ 2 - 1)
  have hφ_mem : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), φ θ ∈ Icc (-a) a := fun θ _ ↦ by
    dsimp only [φ]; exact ⟨by nlinarith [sq_nonneg (Real.sin θ)], by nlinarith [sin_sq_le_one θ]⟩
  have hφ_ioo : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2), φ θ ∈ Ioo (-a) a := fun θ hθ ↦ by
    have hsin := sin_pos_of_mem_Ioo_pi2 hθ
    have hcos := cos_pos_of_mem_Ioo_pi2 ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    dsimp only [φ]
    exact ⟨by nlinarith [sq_pos_of_pos hsin], by nlinarith [sin_sq_lt_one_of_cos_pos hcos]⟩
  have hφ_deriv : ∀ θ : ℝ, HasDerivAt φ (4 * a * Real.sin θ * Real.cos θ) θ := fun θ ↦ by
    refine ((((Real.hasDerivAt_sin θ).pow 2).const_mul 2).sub_const 1 |>.const_mul a).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  set J : ℝ := ∫ θ in (0 : ℝ)..(Real.pi / 2),
    Real.sin θ ^ 2 * Real.cos θ ^ 2 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)
  have hk_div : ∀ {n : ℝ → ℝ} (_ : Continuous n), Continuous fun θ : ℝ ↦
      n θ / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := fun hn ↦
    hn.div (by fun_prop) fun θ ↦ (Real.sqrt_pos.mpr (hrad_pos θ)).ne'
  have hftc1 := integral_eq_sub_of_hasDerivAt_Icc (a := 0) (b := Real.pi / 2) (f := fun θ ↦ F (φ θ))
    (f' := fun θ ↦ (8 * a ^ 2 / Real.sqrt A) *
      (Real.sin θ ^ 2 * Real.cos θ ^ 2 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)))
    (by positivity) (hF_cont.comp ((by fun_prop : Continuous φ).continuousOn) hφ_mem)
    (fun θ hθ ↦ by
      refine ((hF_deriv (φ θ) (hφ_ioo θ hθ)).comp θ (hφ_deriv θ)).congr_deriv ?_
      have hsin := sin_pos_of_mem_Ioo_pi2 hθ
      have hcos := cos_pos_of_mem_Ioo_pi2 ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hrad_num : 2 * ℰ - (φ θ) ^ 2 = (2 * a * Real.sin θ * Real.cos θ) ^ 2 := by
        dsimp only [φ]; rw [← ha_sq]
        linear_combination -(4 * a ^ 2 * Real.sin θ ^ 2) * Real.sin_sq_add_cos_sq θ
      have hrad_den : c ^ 2 - 2 * φ θ = A * (1 - k ^ 2 * Real.sin θ ^ 2) := by
        dsimp only [φ]; rw [hk_sq]; field_simp [hA_pos.ne']; dsimp only [A]; ring
      rw [hrad_num, Real.sqrt_sq (by positivity), hrad_den, Real.sqrt_mul hA_pos.le]
      field_simp [(Real.sqrt_pos.mpr hA_pos).ne', (Real.sqrt_pos.mpr (hrad_pos θ)).ne']; ring)
    (((hk_div (by fun_prop : Continuous fun θ : ℝ ↦
      (8 * a ^ 2 / Real.sqrt A) * (Real.sin θ ^ 2 * Real.cos θ ^ 2))).intervalIntegrable
        _ _).congr (by intro θ _; ring))
  rw [show φ (Real.pi / 2) = a by simp [φ]; ring, show φ 0 = -a by simp [φ],
    show F (-a) = 0 by simp [F], sub_zero, intervalIntegral.integral_const_mul] at hftc1
  have hM_J : massIntegral ℰ c = -(16 * a ^ 2 / Real.sqrt A) * J := by
    rw [massIntegral_def]; change -2 * F a = _; dsimp only [J]; rw [← hftc1]; ring
  have hiE : IntervalIntegrable
      (fun θ : ℝ ↦ 2 * (1 - k ^ 2 / 2) * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))
      volume 0 (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hiK : IntervalIntegrable
      (fun θ : ℝ ↦ 2 * (1 - k ^ 2) * (1 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)))
      volume 0 (Real.pi / 2) :=
    ((hk_div (by fun_prop : Continuous fun θ : ℝ ↦ 2 * (1 - k ^ 2))).intervalIntegrable
      _ _).congr (by intro θ _; ring)
  have hiJ : IntervalIntegrable
      (fun θ : ℝ ↦
        3 * k ^ 4 * (Real.sin θ ^ 2 * Real.cos θ ^ 2 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)))
      volume 0 (Real.pi / 2) :=
    ((hk_div (by fun_prop : Continuous fun θ : ℝ ↦
      3 * k ^ 4 * (Real.sin θ ^ 2 * Real.cos θ ^ 2))).intervalIntegrable _ _).congr
        (by intro θ _; ring)
  have hftc2 := integral_eq_sub_of_hasDerivAt_Icc (a := 0) (b := Real.pi / 2)
    (f := fun θ ↦ k ^ 2 * Real.sin θ * Real.cos θ * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))
    (f' := fun θ ↦ 2 * (1 - k ^ 2 / 2) * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) -
      2 * (1 - k ^ 2) * (1 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)) -
      3 * k ^ 4 * (Real.sin θ ^ 2 * Real.cos θ ^ 2 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)))
    (by positivity) (by fun_prop)
    (fun θ _ ↦ by
      have hr := hrad_pos θ; have hs_pos : 0 < Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) :=
        Real.sqrt_pos.mpr hr
      obtain ⟨s, hs⟩ : ∃ s, Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) = s := ⟨_, rfl⟩
      have hs_sq : s ^ 2 = 1 - k ^ 2 * Real.sin θ ^ 2 := by rw [← hs]; exact Real.sq_sqrt hr.le
      have hd0 : HasDerivAt (fun x : ℝ ↦ 1 - k ^ 2 * Real.sin x ^ 2)
          (-2 * k ^ 2 * Real.sin θ * Real.cos θ) θ := by
        refine ((hasDerivAt_const θ (1 : ℝ)).sub
          (((Real.hasDerivAt_sin θ).pow 2).const_mul (k ^ 2))).congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
      have hd_rad : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - k ^ 2 * Real.sin x ^ 2))
          (-(k ^ 2 * Real.sin θ * Real.cos θ) / s) θ := by
        refine ((Real.hasDerivAt_sqrt hr.ne').comp θ hd0).congr_deriv ?_
        rw [hs] at hs_pos ⊢; field_simp [hs_pos.ne']
      have hd_pre : HasDerivAt (fun x : ℝ ↦ k ^ 2 * Real.sin x * Real.cos x)
          (k ^ 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) θ := by
        refine ((((Real.hasDerivAt_sin θ).const_mul (k ^ 2)).mul
          (Real.hasDerivAt_cos θ))).congr_deriv ?_; ring
      refine (hd_pre.mul hd_rad).congr_deriv ?_
      rw [hs] at hs_pos ⊢; field_simp [hs_pos.ne']; rw [hs_sq, Real.cos_sq']; ring)
    ((hiE.sub hiK).sub hiJ)
  simp only [Real.sin_zero, Real.cos_pi_div_two, mul_zero, zero_mul, sub_self,
    intervalIntegral.integral_sub (hiE.sub hiK) hiJ, intervalIntegral.integral_sub hiE hiK,
    intervalIntegral.integral_const_mul, ← completeEllipticE_def, ← completeEllipticK_def] at hftc2
  have hJ_rel : 3 * k ^ 4 * J =
      2 * (1 - k ^ 2 / 2) * completeEllipticE k - 2 * (1 - k ^ 2) * completeEllipticK k := by
    dsimp only [J]; linarith
  have hA_sqrt : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA_pos.le
  rw [hM_J]
  have hscale : -(16 * a ^ 2 / Real.sqrt A) * J =
      -(2 / 3 : ℝ) * Real.sqrt A * (A * (1 - k ^ 2 / 2) * completeEllipticE k -
        A * (1 - k ^ 2) * completeEllipticK k) := by
    have hcoeff : 16 * a ^ 2 / Real.sqrt A = Real.sqrt A * A * k ^ 4 := by
      rw [show k ^ 4 = (k ^ 2) ^ 2 by ring, hk_sq]
      field_simp [(Real.sqrt_pos.mpr hA_pos).ne', hA_pos.ne']; rw [hA_sqrt]; ring
    rw [hcoeff]; linear_combination -(1 / 3 : ℝ) * Real.sqrt A * A * hJ_rel
  have hc2_eq : A * (1 - k ^ 2 / 2) = c ^ 2 := by
    rw [hk_sq]; field_simp [hA_pos.ne']; dsimp only [A]; ring
  have hc2a_eq : A * (1 - k ^ 2) = c ^ 2 - 2 * a := by
    rw [hk_sq]; field_simp [hA_pos.ne']; dsimp only [A]; ring
  rw [hscale, hc2_eq, hc2a_eq]

/-- Quadrature mass representation $\mathcal{M}(c) = \mathcal{M}(\mathcal{E}(c), c)$ along the
smooth single-lobe wave family for $c \in (1, c_*)$. -/
theorem waveMass_eq_massIntegral {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    waveMass c = massIntegral (smoothWaveEnergy c) c := by
  have hc0 : 0 < c := by linarith [hc.1]
  have hspec := smoothWaveEnergy_spec hc; set ℰ := smoothWaveEnergy c
  set a := Real.sqrt (2 * ℰ); have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith [hspec.1.1])
  have ha_lt : a < c ^ 2 / 2 := sqrt_two_mul_lt_half_sq hc0 hspec.1.2
  obtain ⟨hwave, h0, hpi, hen⟩ := smoothWave_props hc
  obtain ⟨hprof, hsmooth, _⟩ := isSmoothSingleLobeWave_iff.mp hwave
  obtain ⟨_, heven, _, hanti⟩ := isSingleLobeProfile_iff.mp hprof
  have hdiff : Differentiable ℝ (smoothWave c) := hsmooth.differentiable (by decide)
  have hmass_half : waveMass c = 2 * ∫ u in (0 : ℝ)..Real.pi, smoothWave c u :=
    waveMass_def c ▸ integral_pi_eq_two_mul_half_of_even hsmooth.continuous heven
  have hg_cont : ContinuousOn (fun t : ℝ ↦ t * Real.sqrt (c ^ 2 - 2 * t)) (Icc (-a) a) :=
    (by fun_prop : Continuous fun t : ℝ ↦ t * Real.sqrt (c ^ 2 - 2 * t)).continuousOn
  have hint_t : IntervalIntegrable
      (fun t : ℝ ↦ t * Real.sqrt (c ^ 2 - 2 * t) / Real.sqrt (2 * ℰ - t ^ 2)) volume (-a) a := by
    have hinv : IntervalIntegrable (fun t : ℝ ↦ 1 / Real.sqrt (2 * ℰ - t ^ 2)) volume (-a) a := by
      simpa only [a, Real.sq_sqrt (by linarith [hspec.1.1] : 0 ≤ 2 * ℰ)] using
        intervalIntegrable_inv_sqrt_quad ha_pos
    convert hinv.continuousOn_mul (by rwa [uIcc_of_le (by linarith : -a ≤ a)]) using 1; ext t; ring
  obtain ⟨hG_cont, hG_deriv⟩ := primitive_Icc_props (by linarith : -a < a) hint_t
    ((by measurability : Measurable _).stronglyMeasurable) fun s hs ↦ by
      have hsq_lt := sq_lt_of_abs_lt_sqrt hspec.1.1.le (abs_lt.mpr hs)
      exact ((continuous_id.mul (continuous_const.sub
          (continuous_const.mul continuous_id)).sqrt).continuousAt).div
        ((continuous_const.sub (continuous_pow 2)).sqrt.continuousAt)
        (Real.sqrt_pos.mpr (by linarith)).ne'
  set G : ℝ → ℝ := fun s ↦ ∫ t in (-a)..s, t * Real.sqrt (c ^ 2 - 2 * t) / Real.sqrt (2 * ℰ - t ^ 2)
  have h0_eq : smoothWave c 0 = a := h0; have hpi_eq : smoothWave c Real.pi = -a := hpi
  have hη_mem : ∀ u ∈ Icc (0 : ℝ) Real.pi, smoothWave c u ∈ Icc (-a) a := fun u hu ↦
    ⟨hpi_eq ▸ hanti.antitoneOn hu ⟨Real.pi_pos.le, le_rfl⟩ hu.2,
     h0_eq ▸ hanti.antitoneOn ⟨le_rfl, Real.pi_pos.le⟩ hu hu.1⟩
  have hη_ioo : ∀ u ∈ Ioo (0 : ℝ) Real.pi, smoothWave c u ∈ Ioo (-a) a := fun u hu ↦
    ⟨hpi_eq ▸ hanti ⟨hu.1.le, hu.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hu.2,
     h0_eq ▸ hanti ⟨le_rfl, Real.pi_pos.le⟩ ⟨hu.1.le, hu.2.le⟩ hu.1⟩
  have hftc := integral_eq_sub_of_hasDerivAt_Icc (a := 0) (b := Real.pi)
    (f := fun u ↦ G (smoothWave c u)) (f' := fun u ↦ -smoothWave c u)
    Real.pi_pos (hG_cont.comp hsmooth.continuous.continuousOn hη_mem)
    (fun u hu ↦ by
      have hmem := hη_ioo u hu
      have hsq_lt := sq_lt_of_abs_lt_sqrt hspec.1.1.le (abs_lt.mpr hmem)
      have hden_pos : 0 < c ^ 2 - 2 * smoothWave c u := by linarith [hmem.2, ha_lt]
      have hder_eq := neg_deriv_of_energy_and_nonpos hden_pos (hen u)
        (antitoneOn_deriv_nonpos hanti.antitoneOn hu (hdiff u))
      refine ((hG_deriv (smoothWave c u) hmem).comp u (hdiff u).hasDerivAt).congr_deriv ?_
      change smoothWave c u * Real.sqrt (c ^ 2 - 2 * smoothWave c u) /
        Real.sqrt (2 * ℰ - smoothWave c u ^ 2) * deriv (smoothWave c) u = -smoothWave c u
      rw [hder_eq]; dsimp only [ℰ]
      obtain ⟨s1, hs1⟩ : ∃ s1, Real.sqrt (2 * smoothWaveEnergy c - smoothWave c u ^ 2) = s1 :=
        ⟨_, rfl⟩
      obtain ⟨s2, hs2⟩ : ∃ s2, Real.sqrt (c ^ 2 - 2 * smoothWave c u) = s2 := ⟨_, rfl⟩
      have hs1_pos : 0 < s1 := hs1 ▸ Real.sqrt_pos.mpr (by linarith)
      have hs2_pos : 0 < s2 := hs2 ▸ Real.sqrt_pos.mpr hden_pos
      rw [hs1, hs2]; field_simp [hs1_pos.ne', hs2_pos.ne'])
    (hsmooth.continuous.neg.intervalIntegrable _ _)
  rw [hpi_eq, h0_eq, show G (-a) = 0 by simp [G], zero_sub, intervalIntegral.integral_neg] at hftc
  rw [hmass_half, show ∫ u in (0 : ℝ)..Real.pi, smoothWave c u = G a by linarith,
    massIntegral_eq_signed_sqrt hc0 hspec.1]

/-- Small-amplitude mass limit $\lim_{c \to 1^+} \mathcal{M}(c) = 0$ (line 930). -/
theorem tendsto_waveMass_one :
    Tendsto waveMass (nhdsWithin 1 (Ioi 1)) (nhds 0) := by
  refine squeeze_zero_norm' ?_
    (by simpa only [mul_zero, Real.sqrt_zero] using
      ((tendsto_smoothWaveEnergy_one.const_mul 2).sqrt).const_mul (2 * Real.pi))
  filter_upwards [Ioo_mem_nhdsGT one_lt_cStar] with c hc
  rw [waveMass_def, Real.norm_eq_abs]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
    (C := Real.sqrt (2 * smoothWaveEnergy c)) (f := smoothWave c) fun u _ ↦ by
      rw [Real.norm_eq_abs]; exact smoothWave_abs_le hc u
  rw [Real.norm_eq_abs, show |Real.pi - -Real.pi| = 2 * Real.pi by
    rw [abs_of_pos (by linarith [Real.pi_pos])]; ring] at hle
  linarith

/-- Mass of the critical quadratic peaked wave at $c = c_*$:
$\int_{-\pi}^{\pi} \eta_{c_*}(u)\,du = -\frac{\pi^3}{24}$ (eq. 933). -/
theorem integral_peakedProfile :
    ∫ u in (-Real.pi)..Real.pi, peakedProfile u = -Real.pi ^ 3 / 24 := by
  have hprof := (isPeakedSingleLobeWave_iff.mp isPeakedSingleLobeWave_peakedProfile).1
  obtain ⟨_, heven, hcont, _⟩ := isSingleLobeProfile_iff.mp hprof
  have hhalf : (∫ u in (0 : ℝ)..Real.pi, peakedProfile u) = -Real.pi ^ 3 / 48 := by
    have hcongr : EqOn peakedProfile
        (fun u : ℝ ↦ (1 / 16 : ℝ) * (Real.pi ^ 2 - 4 * Real.pi * u + 2 * u ^ 2))
        (uIcc 0 Real.pi) := fun u hu ↦ by
      rw [uIcc_of_le Real.pi_pos.le] at hu; exact peakedProfile_eq_of_mem_Icc hu
    rw [intervalIntegral.integral_congr hcongr]
    have hftc := integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.pi)
      (f := fun u : ℝ ↦
        (1 / 16 : ℝ) * (Real.pi ^ 2 * u - 2 * Real.pi * u ^ 2 + (2 / 3 : ℝ) * u ^ 3))
      (f' := fun u : ℝ ↦ (1 / 16 : ℝ) * (Real.pi ^ 2 - 4 * Real.pi * u + 2 * u ^ 2))
      (fun u _ ↦ by
        refine (((((hasDerivAt_id u).const_mul (Real.pi ^ 2)).sub
          (((hasDerivAt_id u).pow 2).const_mul (2 * Real.pi))).add
          (((hasDerivAt_id u).pow 3).const_mul (2 / 3 : ℝ))).const_mul (1 / 16 : ℝ)).congr_deriv ?_
        simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
    rw [hftc]; ring
  rw [integral_pi_eq_two_mul_half_of_even hcont heven, hhalf]; ring

private lemma integral_cos_sq_div_sqrt_one_sub_sin :
    ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ 2 / Real.sqrt (1 - Real.sin θ) =
      4 * Real.sqrt 2 / 3 := by
  have heq : EqOn (fun θ ↦ Real.cos θ ^ 2 / Real.sqrt (1 - Real.sin θ))
      (fun θ ↦ Real.cos θ * Real.sqrt (1 + Real.sin θ)) (uIcc (-Real.pi / 2) (Real.pi / 2)) := by
    rw [uIcc_of_le (by linarith [Real.pi_pos])]; intro θ hθ
    rcases eq_or_lt_of_le hθ.1 with rfl | hgt
    · simp [show -Real.pi / 2 = -(Real.pi / 2) by ring]
    · rcases eq_or_lt_of_le hθ.2 with rfl | hlt
      · simp
      · have hcos := cos_pos_of_mem_Ioo_pi2 ⟨hgt, hlt⟩
        have h1m : 0 < 1 - Real.sin θ := by nlinarith [sin_sq_lt_one_of_cos_pos hcos]
        have h1p : 0 < 1 + Real.sin θ := by nlinarith [sin_sq_lt_one_of_cos_pos hcos]
        have hprod : Real.sqrt (1 - Real.sin θ) * Real.sqrt (1 + Real.sin θ) = Real.cos θ := by
          refine (sq_eq_sq₀ (by positivity) hcos.le).mp ?_
          rw [mul_pow, Real.sq_sqrt h1m.le, Real.sq_sqrt h1p.le, Real.cos_sq']; ring
        have hsm_pos : 0 < Real.sqrt (1 - Real.sin θ) := Real.sqrt_pos.mpr h1m
        obtain ⟨sm, hsm⟩ : ∃ sm, Real.sqrt (1 - Real.sin θ) = sm := ⟨_, rfl⟩
        obtain ⟨sp, hsp⟩ : ∃ sp, Real.sqrt (1 + Real.sin θ) = sp := ⟨_, rfl⟩
        dsimp only; rw [hsm] at hsm_pos; rw [hsm, hsp] at hprod ⊢
        rw [Real.cos_sq', show 1 - Real.sin θ ^ 2 = (1 - Real.sin θ) * (1 + Real.sin θ) by ring,
          show 1 - Real.sin θ = sm ^ 2 by rw [← hsm, Real.sq_sqrt h1m.le],
          show 1 + Real.sin θ = sp ^ 2 by rw [← hsp, Real.sq_sqrt h1p.le], ← hprod]
        field_simp [hsm_pos.ne']
  rw [intervalIntegral.integral_congr heq]
  have hftc := integral_eq_sub_of_hasDerivAt_Icc (a := -Real.pi / 2) (b := Real.pi / 2)
    (f := fun θ ↦ (2 / 3 : ℝ) * (1 + Real.sin θ) * Real.sqrt (1 + Real.sin θ))
    (f' := fun θ ↦ Real.cos θ * Real.sqrt (1 + Real.sin θ))
    (by linarith [Real.pi_pos]) (by fun_prop)
    (fun θ hθ ↦ by
      have h1p : 0 < 1 + Real.sin θ := by
        nlinarith [sin_sq_lt_one_of_cos_pos (cos_pos_of_mem_Ioo_pi2 hθ)]
      have hd0 : HasDerivAt (fun x : ℝ ↦ 1 + Real.sin x) (Real.cos θ) θ :=
        ((hasDerivAt_const θ (1 : ℝ)).add (Real.hasDerivAt_sin θ)).congr_deriv (by ring)
      refine ((hd0.const_mul (2 / 3 : ℝ)).mul
        ((Real.hasDerivAt_sqrt h1p.ne').comp θ hd0)).congr_deriv ?_
      dsimp only [Function.comp_apply]
      field_simp [(Real.sqrt_pos.mpr h1p).ne']; rw [Real.sq_sqrt h1p.le]; ring)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
  have hpi2 : -Real.pi / 2 = -(Real.pi / 2) := by ring
  rw [Real.sin_pi_div_two, hpi2, Real.sin_neg, Real.sin_pi_div_two, ← hpi2] at hftc
  norm_num at hftc; linarith

/-- Critical-speed mass limit $\lim_{c \to c_*^-} \mathcal{M}(c) = -\frac{\pi^3}{24}$ and
equivalence with the mass of the peaked wave `peakedProfile` (eq. 933). -/
theorem waveMass_cStar :
    ∫ u in (-Real.pi)..Real.pi, peakedProfile u = -Real.pi ^ 3 / 24 ∧
      Tendsto waveMass (nhdsWithin cStar (Iio cStar)) (nhds (-Real.pi ^ 3 / 24)) := by
  refine ⟨integral_peakedProfile, ?_⟩
  have hmem : Ioo 1 cStar ∈ nhdsWithin cStar (Iio cStar) := Ioo_mem_nhdsLT one_lt_cStar
  have hae := ae_mem_Ioo_of_Ioc (a := -Real.pi / 2) (b := Real.pi / 2)
  have h2Ec : Real.sqrt (2 * energyCrit cStar) = cStar ^ 2 / 2 := by
    rw [energyCrit_def, show 2 * (cStar ^ 4 / 8) = (cStar ^ 2 / 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hdom : Tendsto (fun c ↦ ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      Real.cos θ ^ 2 / Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * smoothWaveEnergy c) * Real.sin θ))
      (nhdsWithin cStar (Iio cStar)) (nhds (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        Real.cos θ ^ 2 /
          Real.sqrt (cStar ^ 2 - 2 * Real.sqrt (2 * energyCrit cStar) * Real.sin θ))) := by
    simp_rw [intervalIntegral.integral_of_le
      (by linarith [Real.pi_pos] : -Real.pi / 2 ≤ Real.pi / 2)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 * Real.sqrt 2)
      (Filter.Eventually.of_forall fun _ ↦ (by measurability : Measurable _).aestronglyMeasurable)
      (by
        filter_upwards [hmem] with c hc; filter_upwards [hae] with θ hθ
        have ha_lt := sqrt_two_mul_lt_half_sq (by linarith [hc.1]) (smoothWaveEnergy_spec hc).1.2
        have h1m : 0 < 1 - Real.sin θ := by
          nlinarith [sin_sq_lt_one_of_cos_pos (cos_pos_of_mem_Ioo_pi2 hθ)]
        have hc2_ge : 1 ≤ c ^ 2 := by nlinarith [hc.1]
        rw [Real.norm_of_nonneg (by positivity)]
        rcases le_total 0 (Real.sin θ) with hs | hs
        · have hrad_ge :
              1 - Real.sin θ ≤ c ^ 2 - 2 * Real.sqrt (2 * smoothWaveEnergy c) * Real.sin θ := by
            have h1 : c ^ 2 * (1 - Real.sin θ) ≤ c ^ 2 - 2 * Real.sqrt (2 * smoothWaveEnergy c) *
                Real.sin θ := by nlinarith
            nlinarith [hc2_ge, h1m]
          have hsm_pos : 0 < Real.sqrt (1 - Real.sin θ) := Real.sqrt_pos.mpr h1m
          obtain ⟨sm, hsm⟩ : ∃ sm, Real.sqrt (1 - Real.sin θ) = sm := ⟨_, rfl⟩
          have hsq_m : sm ^ 2 = 1 - Real.sin θ := by rw [← hsm]; exact Real.sq_sqrt h1m.le
          have hstep1 : Real.cos θ ^ 2 /
              Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * smoothWaveEnergy c) * Real.sin θ) ≤
              Real.cos θ ^ 2 / sm := div_le_div_of_nonneg_left (sq_nonneg _)
            (hsm ▸ hsm_pos) (hsm ▸ Real.sqrt_le_sqrt hrad_ge)
          have hstep2 : Real.cos θ ^ 2 / sm = sm * (1 + Real.sin θ) := by
            rw [hsm] at hsm_pos; rw [Real.cos_sq',
              show 1 - Real.sin θ ^ 2 = (1 - Real.sin θ) * (1 + Real.sin θ) by ring, ← hsq_m]
            field_simp [hsm_pos.ne']
          have hstep3 : sm * (1 + Real.sin θ) ≤ Real.sqrt 2 * 2 :=
            mul_le_mul (hsm ▸ Real.sqrt_le_sqrt (by linarith [Real.neg_one_le_sin θ]))
              (by linarith [Real.sin_le_one θ]) (by linarith [Real.neg_one_le_sin θ])
              (by positivity)
          rw [hstep2] at hstep1
          linarith [hstep1, hstep3, show Real.sqrt 2 * 2 = 2 * Real.sqrt 2 by ring]
        · have hrad_ge1 : 1 ≤ c ^ 2 - 2 * Real.sqrt (2 * smoothWaveEnergy c) * Real.sin θ := by
            nlinarith [Real.sqrt_nonneg (2 * smoothWaveEnergy c)]
          have hcos_le1 : Real.cos θ ^ 2 ≤ 1 := by
            nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]
          have hsq_ge1 : (1 : ℝ) ≤
              Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * smoothWaveEnergy c) * Real.sin θ) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hrad_ge1
          have hstep1 := div_le_div₀ zero_le_one hcos_le1 zero_lt_one hsq_ge1
          have h1_le_sq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
          exact hstep1.trans (by linarith [show (1 : ℝ) / 1 = 1 by norm_num]))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hae.mono fun θ hθ ↦ by
        have h1m : 0 < 1 - Real.sin θ := by
          nlinarith [sin_sq_lt_one_of_cos_pos (cos_pos_of_mem_Ioo_pi2 hθ)]
        have hrad0 : 0 < cStar ^ 2 - 2 * Real.sqrt (2 * energyCrit cStar) * Real.sin θ := by
          rw [h2Ec]; nlinarith [sq_pos_of_pos cStar_pos]
        exact tendsto_const_nhds.div ((((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2).sub
          (((tendsto_smoothWaveEnergy_cStar.const_mul 2).sqrt.const_mul 2).mul_const
            (Real.sin θ))).sqrt) (Real.sqrt_pos.mpr hrad0).ne')
  have hrew : (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      Real.cos θ ^ 2 /
        Real.sqrt (cStar ^ 2 - 2 * Real.sqrt (2 * energyCrit cStar) * Real.sin θ)) =
      (1 / cStar) * ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        Real.cos θ ^ 2 / Real.sqrt (1 - Real.sin θ) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext θ
    rw [h2Ec, show cStar ^ 2 - 2 * (cStar ^ 2 / 2) * Real.sin θ =
        cStar ^ 2 * (1 - Real.sin θ) by ring,
      Real.sqrt_mul (sq_nonneg cStar), Real.sqrt_sq cStar_pos.le]
    field_simp [cStar_pos.ne']
  have hprod := (tendsto_smoothWaveEnergy_cStar.const_mul (-4)).mul hdom
  rw [hrew, integral_cos_sq_div_sqrt_one_sub_sin, energyCrit_cStar] at hprod
  have hval :
      -4 * (Real.pi ^ 4 / 512) * ((1 / cStar) * (4 * Real.sqrt 2 / 3)) = -Real.pi ^ 3 / 24 := by
    rw [cStar_def]
    field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    rw [show Real.sqrt 2 ^ 2 = 2 from Real.sq_sqrt (by norm_num)]; ring
  rw [hval] at hprod
  refine hprod.congr' ?_
  filter_upwards [hmem] with c hc
  rw [waveMass_eq_massIntegral hc,
    massIntegral_eq_trig (by linarith [hc.1]) (smoothWaveEnergy_spec hc).1]

/-! ### Partial derivatives of $\mathcal{M}(\mathcal{E}, c)$ and $\mathcal{M}'(c)$ -/

private lemma ibp_div_sqrt_rad {c a : ℝ} (ha_lt : a < c ^ 2 / 2) (ha_nn : 0 ≤ a)
    {g g' : ℝ → ℝ} (hg_cont : Continuous g) (hg'_cont : Continuous g')
    (hg_deriv : ∀ θ : ℝ, HasDerivAt g (g' θ) θ)
    (h_end : g (Real.pi / 2) = 0 ∧ g (-Real.pi / 2) = 0) :
    (∫ θ in (-Real.pi / 2)..(Real.pi / 2), g' θ / Real.sqrt (c ^ 2 - 2 * a * Real.sin θ)) +
      ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        a * Real.cos θ * g θ /
          (Real.sqrt (c ^ 2 - 2 * a * Real.sin θ) * (c ^ 2 - 2 * a * Real.sin θ)) = 0 := by
  have hi1 := (trig_div_sqrt_continuous ha_lt ha_nn hg'_cont).intervalIntegrable
    (μ := volume) (-Real.pi / 2) (Real.pi / 2)
  have hi2 := (trig_div_sqrt_cube_continuous ha_lt ha_nn
    (by fun_prop : Continuous fun θ ↦ a * Real.cos θ * g θ)).intervalIntegrable
      (μ := volume) (-Real.pi / 2) (Real.pi / 2)
  have hibp := integral_hasDerivAt_pi2_eq_zero
    (trig_div_sqrt_continuous ha_lt ha_nn hg_cont).continuousOn
    (fun θ _ ↦ by
      have hrad : 0 < c ^ 2 - 2 * a * Real.sin θ := by nlinarith [Real.sin_le_one θ]
      refine ((hg_deriv θ).div (hasDerivAt_sqrt_c_sub_two_a_sin ha_lt ha_nn θ)
        (Real.sqrt_pos.mpr hrad).ne').congr_deriv ?_
      field_simp [(Real.sqrt_pos.mpr hrad).ne', hrad.ne']; rw [Real.sq_sqrt hrad.le]; ring)
    (hi1.add hi2) ⟨by simp [h_end.1], by simp [h_end.2]⟩
  rwa [intervalIntegral.integral_add hi1 hi2] at hibp

private lemma trig_sin_div_sqrt_to_eta {c ℰ : ℝ} (hc : 0 < c) (hℰ : ℰ ∈ Ioo 0 (energyCrit c)) :
    (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      Real.sin θ / Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * ℰ) * Real.sin θ)) =
      (1 / Real.sqrt (2 * ℰ)) * ∫ η in (-Real.sqrt (2 * ℰ))..(Real.sqrt (2 * ℰ)),
        η / (Real.sqrt (2 * ℰ - η ^ 2) * Real.sqrt (c ^ 2 - 2 * η)) := by
  set a := Real.sqrt (2 * ℰ); have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith [hℰ.1])
  have ha_lt : a < c ^ 2 / 2 := sqrt_two_mul_lt_half_sq hc hℰ.2
  have hg_cont : ContinuousOn (fun η : ℝ ↦ η / Real.sqrt (c ^ 2 - 2 * η)) (Icc (-a) a) :=
    continuousOn_id.div (by fun_prop) fun η hη ↦
      (Real.sqrt_pos.mpr (by linarith [hη.2, ha_lt])).ne'
  have htrig : (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      Real.sin θ / Real.sqrt (c ^ 2 - 2 * a * Real.sin θ)) =
      (1 / a) * ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        a * Real.sin θ / Real.sqrt (c ^ 2 - 2 * (a * Real.sin θ)) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext θ
    rw [show c ^ 2 - 2 * (a * Real.sin θ) = c ^ 2 - 2 * a * Real.sin θ by ring]
    field_simp [ha_pos.ne', (Real.sqrt_pos.mpr (rad_pos_of_mem_smooth hc hℰ θ)).ne']
  dsimp only [a] at htrig ⊢
  rw [htrig, ← trig_to_eta_integral hℰ.1 hg_cont
    (by measurability : Measurable _).stronglyMeasurable]
  congr 2; ext η; ring

/-- Speed partial derivative $\partial_c \mathcal{M}(\mathcal{E}, c) =
2c \int_{-\sqrt{2\mathcal{E}}}^{\sqrt{2\mathcal{E}}}
\frac{\eta\,d\eta}{\sqrt{2\mathcal{E} - \eta^2}\sqrt{c^2 - 2\eta}}$ (eq. 818). -/
theorem hasDerivAt_massIntegral_speed {c ℰ : ℝ} (hc : 0 < c) (hℰ : ℰ ∈ Ioo 0 (energyCrit c)) :
    HasDerivAt (fun s ↦ massIntegral ℰ s)
      (2 * c * ∫ η in (-Real.sqrt (2 * ℰ))..(Real.sqrt (2 * ℰ)),
        η / (Real.sqrt (2 * ℰ - η ^ 2) * Real.sqrt (c ^ 2 - 2 * η))) c := by
  have hℰ_pos : 0 < ℰ := hℰ.1; set a := Real.sqrt (2 * ℰ)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = 2 * ℰ := Real.sq_sqrt (by positivity)
  have ha_lt : a < c ^ 2 / 2 := sqrt_two_mul_lt_half_sq hc hℰ.2
  set c₁ := Real.sqrt ((c ^ 2 + 2 * a) / 2)
  have hc₁_pos : 0 < c₁ := Real.sqrt_pos.mpr (by positivity)
  have hc₁_sq : c₁ ^ 2 = (c ^ 2 + 2 * a) / 2 := Real.sq_sqrt (by positivity)
  have hm_pos : 0 < c₁ ^ 2 - 2 * a := by linarith [hc₁_sq, ha_lt]
  have hc₁_lt : c₁ < c := by rw [Real.sqrt_lt' hc]; nlinarith
  have hs_mem : Ioo c₁ (c + 1) ∈ 𝓝 c := Ioo_mem_nhds hc₁_lt (by linarith)
  have hrad_lb : ∀ s ∈ Ioo c₁ (c + 1), ∀ θ : ℝ, c₁ ^ 2 - 2 * a ≤ s ^ 2 - 2 * a * Real.sin θ :=
    fun s hs θ ↦ by nlinarith [hs.1, hc₁_pos, Real.sin_le_one θ, ha_pos]
  set F : ℝ → ℝ → ℝ := fun s θ ↦ Real.cos θ ^ 2 / Real.sqrt (s ^ 2 - 2 * a * Real.sin θ)
  set F' : ℝ → ℝ → ℝ := fun s θ ↦
    -(s * Real.cos θ ^ 2 / (Real.sqrt (s ^ 2 - 2 * a * Real.sin θ) * (s ^ 2 - 2 * a * Real.sin θ)))
  have hdom := hasDerivAt_intervalIntegral_of_dominated (a := -Real.pi / 2) (b := Real.pi / 2)
    (x₀ := c) (by linarith [Real.pi_pos]) (F := F) (F' := F') (s := Ioo c₁ (c + 1)) hs_mem
    (bound := (c + 1) / (Real.sqrt (c₁ ^ 2 - 2 * a) * (c₁ ^ 2 - 2 * a)))
    (Filter.Eventually.mono hs_mem fun s hs ↦
      ((by fun_prop : Continuous fun θ : ℝ ↦ Real.cos θ ^ 2).div (by fun_prop) fun θ ↦
        (Real.sqrt_pos.mpr (by linarith [hrad_lb s hs θ, hm_pos])).ne').aestronglyMeasurable)
    ((trig_div_sqrt_continuous ha_lt ha_pos.le
      (by fun_prop : Continuous fun θ ↦ Real.cos θ ^ 2)).intervalIntegrable _ _)
    ((by dsimp only [F']; measurability : Measurable (F' c)).aestronglyMeasurable)
    (fun θ _ s hs ↦ by
      have hr := hrad_lb s hs θ; have hs_pos : 0 < s := hc₁_pos.trans hs.1
      have hrad_pos : 0 < s ^ 2 - 2 * a * Real.sin θ := by linarith [hm_pos]
      dsimp only [F']
      rw [abs_neg, abs_div, abs_of_nonneg (mul_nonneg hs_pos.le (sq_nonneg _)),
        abs_of_pos (mul_pos (Real.sqrt_pos.mpr hrad_pos) hrad_pos)]
      have hcos_le : Real.cos θ ^ 2 ≤ 1 := by
        nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]
      exact div_le_div₀ (by positivity) (by nlinarith [hs.2])
        (mul_pos (Real.sqrt_pos.mpr hm_pos) hm_pos)
        (mul_le_mul (Real.sqrt_le_sqrt hr) hr hm_pos.le (Real.sqrt_nonneg _)))
    (fun θ _ s hs ↦ by
      have hrad_pos : 0 < s ^ 2 - 2 * a * Real.sin θ := by linarith [hrad_lb s hs θ, hm_pos]
      have hd0 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 2 * a * Real.sin θ) (2 * s) s := by
        simpa using ((hasDerivAt_id s).pow 2).sub_const (2 * a * Real.sin θ)
      have hsq_pos : 0 < Real.sqrt (s ^ 2 - 2 * a * Real.sin θ) := Real.sqrt_pos.mpr hrad_pos
      obtain ⟨sq_r, hsq_eq⟩ : ∃ sq_r, Real.sqrt (s ^ 2 - 2 * a * Real.sin θ) = sq_r := ⟨_, rfl⟩
      have hsq_d :
          HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 - 2 * a * Real.sin θ)) (s / sq_r) s := by
        refine ((Real.hasDerivAt_sqrt hrad_pos.ne').comp s hd0).congr_deriv ?_
        rw [hsq_eq] at hsq_pos ⊢; field_simp [hsq_pos.ne']
      refine ((hasDerivAt_const s (Real.cos θ ^ 2)).div hsq_d
        (Real.sqrt_pos.mpr hrad_pos).ne').congr_deriv ?_
      dsimp only [F']; rw [hsq_eq] at hsq_pos ⊢
      field_simp [hsq_pos.ne', hrad_pos.ne']; rw [← hsq_eq, Real.sq_sqrt hrad_pos.le]; ring)
  have hcongr : (fun s ↦ massIntegral ℰ s) =ᶠ[𝓝 c]
      (fun s ↦ -4 * ℰ * ∫ θ in (-Real.pi / 2)..(Real.pi / 2), F s θ) := by
    filter_upwards [hs_mem] with s hs
    have hs_sq : c₁ ^ 2 < s ^ 2 := by nlinarith [hs.1, hc₁_pos]
    refine massIntegral_eq_trig (hc₁_pos.trans hs.1) ⟨hℰ_pos, ?_⟩
    rw [energyCrit_def]; nlinarith [hc₁_sq, ha_lt, ha_sq]
  have hibp := ibp_div_sqrt_rad ha_lt ha_pos.le Real.continuous_cos (by fun_prop)
    Real.hasDerivAt_cos ⟨by simp, by simp [show -Real.pi / 2 = -(Real.pi / 2) by ring]⟩
  refine ((hdom.const_mul (-4 * ℰ)).congr_of_eventuallyEq hcongr).congr_deriv ?_
  have hF'_rew : (∫ θ in (-Real.pi / 2)..(Real.pi / 2), F' c θ) =
      (-c / a) * ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        a * Real.cos θ * Real.cos θ /
          (Real.sqrt (c ^ 2 - 2 * a * Real.sin θ) * (c ^ 2 - 2 * a * Real.sin θ)) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext θ; dsimp only [F']
    have hrad : 0 < c ^ 2 - 2 * a * Real.sin θ := rad_pos_of_mem_smooth hc hℰ θ
    field_simp [ha_pos.ne', (Real.sqrt_pos.mpr hrad).ne', hrad.ne']
  have hsin_eq : (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      a * Real.cos θ * Real.cos θ /
        (Real.sqrt (c ^ 2 - 2 * a * Real.sin θ) * (c ^ 2 - 2 * a * Real.sin θ))) =
      ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        Real.sin θ / Real.sqrt (c ^ 2 - 2 * a * Real.sin θ) := by
    have hneg : (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        -Real.sin θ / Real.sqrt (c ^ 2 - 2 * a * Real.sin θ)) =
        -(∫ θ in (-Real.pi / 2)..(Real.pi / 2),
          Real.sin θ / Real.sqrt (c ^ 2 - 2 * a * Real.sin θ)) := by
      rw [← intervalIntegral.integral_neg]; congr 1; ext θ; ring
    linarith [hibp]
  rw [hF'_rew, hsin_eq]; dsimp only [a]; rw [trig_sin_div_sqrt_to_eta hc hℰ]
  have ha_mul : Real.sqrt (2 * ℰ) * Real.sqrt (2 * ℰ) = 2 * ℰ := Real.mul_self_sqrt (by positivity)
  have hfront : -4 * ℰ * (-c / Real.sqrt (2 * ℰ)) * (1 / Real.sqrt (2 * ℰ)) = 2 * c := by
    rw [show -4 * ℰ * (-c / Real.sqrt (2 * ℰ)) * (1 / Real.sqrt (2 * ℰ)) =
      4 * ℰ * c / (Real.sqrt (2 * ℰ) * Real.sqrt (2 * ℰ)) by ring, ha_mul]
    field_simp [hℰ_pos.ne']; ring
  rw [← mul_assoc, ← mul_assoc, hfront]

private lemma hasDerivAt_massIntegral_energy_trig {c ℰ : ℝ} (hc : 0 < c)
    (hℰ : ℰ ∈ Ioo 0 (energyCrit c)) :
    HasDerivAt (fun E ↦ massIntegral E c)
      (-2 * (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
          Real.cos θ ^ 2 / Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * ℰ) * Real.sin θ)) -
        2 * (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
          Real.sin θ ^ 2 / Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * ℰ) * Real.sin θ))) ℰ := by
  have hℰ_pos : 0 < ℰ := hℰ.1; set a := Real.sqrt (2 * ℰ)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = 2 * ℰ := Real.sq_sqrt (by positivity)
  have ha_lt : a < c ^ 2 / 2 := sqrt_two_mul_lt_half_sq hc hℰ.2
  set E₁ := ℰ / 2; set E₂ := (ℰ + energyCrit c) / 2
  have hs_mem : Ioo E₁ E₂ ∈ 𝓝 ℰ :=
    Ioo_mem_nhds (by dsimp only [E₁]; linarith [hℰ.1]) (by dsimp only [E₂]; linarith [hℰ.2])
  have hE₁_pos : 0 < E₁ := by dsimp only [E₁]; linarith [hℰ.1]
  have hE₂_lt : E₂ < energyCrit c := by dsimp only [E₂]; linarith [hℰ.2]
  set m_rad : ℝ := c ^ 2 - 2 * Real.sqrt (2 * E₂)
  have hm_pos : 0 < m_rad := by
    have := sqrt_two_mul_lt_half_sq hc hE₂_lt; dsimp only [m_rad]; linarith
  have hrad_lb : ∀ E ∈ Ioo E₁ E₂, ∀ θ : ℝ, m_rad ≤ c ^ 2 - 2 * Real.sqrt (2 * E) * Real.sin θ :=
    fun E hE θ ↦ by
      have := Real.sqrt_le_sqrt (by linarith [hE.2] : 2 * E ≤ 2 * E₂)
      nlinarith [Real.sin_le_one θ, Real.sqrt_nonneg (2 * E)]
  set F : ℝ → ℝ → ℝ := fun E θ ↦
    Real.cos θ ^ 2 / Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * E) * Real.sin θ)
  set F' : ℝ → ℝ → ℝ := fun E θ ↦ Real.cos θ ^ 2 * Real.sin θ / (Real.sqrt (2 * E) *
    (Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * E) * Real.sin θ) *
      (c ^ 2 - 2 * Real.sqrt (2 * E) * Real.sin θ)))
  have hdom := hasDerivAt_intervalIntegral_of_dominated (a := -Real.pi / 2) (b := Real.pi / 2)
    (x₀ := ℰ) (by linarith [Real.pi_pos]) (F := F) (F' := F') (s := Ioo E₁ E₂) hs_mem
    (bound := 1 / (Real.sqrt (2 * E₁) * (Real.sqrt m_rad * m_rad)))
    (Filter.Eventually.mono hs_mem fun E hE ↦
      ((by fun_prop : Continuous fun θ : ℝ ↦ Real.cos θ ^ 2).div (by fun_prop) fun θ ↦
        (Real.sqrt_pos.mpr (by linarith [hrad_lb E hE θ])).ne').aestronglyMeasurable)
    ((trig_div_sqrt_continuous ha_lt ha_pos.le
      (by fun_prop : Continuous fun θ ↦ Real.cos θ ^ 2)).intervalIntegrable _ _)
    ((by dsimp only [F']; measurability : Measurable (F' ℰ)).aestronglyMeasurable)
    (fun θ _ E hE ↦ by
      have hr := hrad_lb E hE θ; have hE_pos : 0 < E := hE₁_pos.trans hE.1
      have hrad_pos : 0 < c ^ 2 - 2 * Real.sqrt (2 * E) * Real.sin θ := by linarith
      dsimp only [F']
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul,
        abs_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < 2 * E)),
        abs_of_pos (mul_pos (Real.sqrt_pos.mpr hrad_pos) hrad_pos)]
      have hcos_le : Real.cos θ ^ 2 ≤ 1 := by
        nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]
      have hnum_le : Real.cos θ ^ 2 * |Real.sin θ| ≤ 1 :=
        (mul_le_mul hcos_le (Real.abs_sin_le_one θ) (abs_nonneg _) zero_le_one).trans (by norm_num)
      exact div_le_div₀ zero_le_one hnum_le (by positivity)
        (mul_le_mul (Real.sqrt_le_sqrt (by linarith [hE.1]))
          (mul_le_mul (Real.sqrt_le_sqrt hr) hr (by linarith) (Real.sqrt_nonneg _))
          (by positivity) (Real.sqrt_nonneg _)))
    (fun θ _ E hE ↦ by
      have hE_pos : 0 < E := hE₁_pos.trans hE.1
      have hrad_pos : 0 < c ^ 2 - 2 * Real.sqrt (2 * E) * Real.sin θ := by linarith [hrad_lb E hE θ]
      refine (hasDerivAt_cos_sq_div_sqrt_rad (f := fun x ↦ Real.sqrt (2 * x))
        hrad_pos (hasDerivAt_two_mul_sqrt hE_pos)).congr_deriv ?_
      dsimp only [F']
      obtain ⟨sE, hsE⟩ : ∃ sE, Real.sqrt (2 * E) = sE := ⟨_, rfl⟩
      obtain ⟨sr, hsr⟩ : ∃ sr, Real.sqrt (c ^ 2 - 2 * sE * Real.sin θ) = sr := ⟨_, rfl⟩
      have hrad_sE : 0 < c ^ 2 - 2 * sE * Real.sin θ := hsE ▸ hrad_pos
      have hsE_pos : 0 < sE := hsE ▸ Real.sqrt_pos.mpr (by positivity)
      have hsr_pos : 0 < sr := hsr ▸ Real.sqrt_pos.mpr hrad_sE
      rw [hsE, hsr]; field_simp [hsE_pos.ne', hsr_pos.ne', hrad_sE.ne'])
  have hcongr : (fun E ↦ massIntegral E c) =ᶠ[𝓝 ℰ]
      (fun E ↦ (-4 * E) * ∫ θ in (-Real.pi / 2)..(Real.pi / 2), F E θ) := by
    filter_upwards [hs_mem] with E hE
    exact massIntegral_eq_trig hc ⟨hE₁_pos.trans hE.1, hE.2.trans hE₂_lt⟩
  have hibp := ibp_div_sqrt_rad ha_lt ha_pos.le
    (by fun_prop : Continuous fun θ ↦ Real.sin θ * Real.cos θ)
    (by fun_prop : Continuous fun θ ↦ Real.cos θ ^ 2 - Real.sin θ ^ 2)
    (fun θ ↦ ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).congr_deriv (by ring))
    ⟨by simp, by simp [show -Real.pi / 2 = -(Real.pi / 2) by ring]⟩
  refine ((((hasDerivAt_id ℰ).const_mul (-4)).mul hdom).congr_of_eventuallyEq
    hcongr).congr_deriv ?_
  have hF'_rew : (∫ θ in (-Real.pi / 2)..(Real.pi / 2), F' ℰ θ) =
      (1 / a ^ 2) * ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        a * Real.cos θ * (Real.sin θ * Real.cos θ) /
          (Real.sqrt (c ^ 2 - 2 * a * Real.sin θ) * (c ^ 2 - 2 * a * Real.sin θ)) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext θ; dsimp only [F', a]
    have hrad : 0 < c ^ 2 - 2 * Real.sqrt (2 * ℰ) * Real.sin θ := rad_pos_of_mem_smooth hc hℰ θ
    field_simp [ha_pos.ne', (Real.sqrt_pos.mpr hrad).ne', hrad.ne']
  have hsub_split : (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      (Real.cos θ ^ 2 - Real.sin θ ^ 2) / Real.sqrt (c ^ 2 - 2 * a * Real.sin θ)) =
      (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        Real.cos θ ^ 2 / Real.sqrt (c ^ 2 - 2 * a * Real.sin θ)) -
      ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        Real.sin θ ^ 2 / Real.sqrt (c ^ 2 - 2 * a * Real.sin θ) := by
    rw [← intervalIntegral.integral_sub
      ((trig_div_sqrt_continuous ha_lt ha_pos.le (by fun_prop)).intervalIntegrable _ _)
      ((trig_div_sqrt_continuous ha_lt ha_pos.le (by fun_prop)).intervalIntegrable _ _)]
    congr 1; ext θ; ring
  rw [hF'_rew, eq_neg_of_add_eq_zero_right hibp, hsub_split]
  dsimp only [F, a, id_eq]; rw [ha_sq]
  set Jc := ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
    Real.cos θ ^ 2 / Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * ℰ) * Real.sin θ)
  set Js := ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
    Real.sin θ ^ 2 / Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * ℰ) * Real.sin θ)
  field_simp [hℰ_pos.ne']; ring

/-- Energy partial derivative $\partial_{\mathcal{E}} \mathcal{M}(\mathcal{E}, c) =
\mathcal{E}^{-1} \int_{-\sqrt{2\mathcal{E}}}^{\sqrt{2\mathcal{E}}}
\frac{\eta\sqrt{c^2 - 2\eta}}{\sqrt{2\mathcal{E} - \eta^2}}\,d\eta -
\mathcal{E}^{-1} \int_{-\sqrt{2\mathcal{E}}}^{\sqrt{2\mathcal{E}}}
\frac{\eta^2\,d\eta}{\sqrt{2\mathcal{E} - \eta^2}\sqrt{c^2 - 2\eta}}$ (eq. 819). -/
theorem hasDerivAt_massIntegral_energy {c ℰ : ℝ} (hc : 0 < c) (hℰ : ℰ ∈ Ioo 0 (energyCrit c)) :
    HasDerivAt (fun E ↦ massIntegral E c)
      ((ℰ⁻¹ * ∫ η in (-Real.sqrt (2 * ℰ))..(Real.sqrt (2 * ℰ)),
          η * Real.sqrt (c ^ 2 - 2 * η) / Real.sqrt (2 * ℰ - η ^ 2)) -
        ℰ⁻¹ * ∫ η in (-Real.sqrt (2 * ℰ))..(Real.sqrt (2 * ℰ)),
          η ^ 2 / (Real.sqrt (2 * ℰ - η ^ 2) * Real.sqrt (c ^ 2 - 2 * η))) ℰ := by
  have hℰ_pos : 0 < ℰ := hℰ.1; set a := Real.sqrt (2 * ℰ)
  have ha_sq : a ^ 2 = 2 * ℰ := Real.sq_sqrt (by positivity)
  have ha_lt : a < c ^ 2 / 2 := sqrt_two_mul_lt_half_sq hc hℰ.2
  have hg2_cont : ContinuousOn (fun η : ℝ ↦ η ^ 2 / Real.sqrt (c ^ 2 - 2 * η)) (Icc (-a) a) :=
    (by fun_prop : ContinuousOn (fun η : ℝ ↦ η ^ 2) (Icc (-a) a)).div (by fun_prop) fun η hη ↦
      (Real.sqrt_pos.mpr (by linarith [hη.2, ha_lt])).ne'
  refine (hasDerivAt_massIntegral_energy_trig hc hℰ).congr_deriv ?_
  have hterm1 : -2 * (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      Real.cos θ ^ 2 / Real.sqrt (c ^ 2 - 2 * a * Real.sin θ)) =
      ℰ⁻¹ * ∫ η in (-a)..a, η * Real.sqrt (c ^ 2 - 2 * η) / Real.sqrt (2 * ℰ - η ^ 2) := by
    have h1 := massIntegral_eq_trig hc hℰ; have h2 := massIntegral_eq_signed_sqrt hc hℰ
    dsimp only [a] at h1 h2 ⊢
    have h3 : -2 * ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        Real.cos θ ^ 2 / Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * ℰ) * Real.sin θ) =
        ℰ⁻¹ * ((1 / 2 : ℝ) * massIntegral ℰ c) := by rw [h1]; field_simp [hℰ_pos.ne']; ring
    rw [h3, h2]; ring
  have hterm2 : 2 * (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      Real.sin θ ^ 2 / Real.sqrt (c ^ 2 - 2 * a * Real.sin θ)) =
      ℰ⁻¹ * ∫ η in (-a)..a, η ^ 2 / (Real.sqrt (2 * ℰ - η ^ 2) * Real.sqrt (c ^ 2 - 2 * η)) := by
    have hpull : (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        (a * Real.sin θ) ^ 2 / Real.sqrt (c ^ 2 - 2 * (a * Real.sin θ))) =
        (2 * ℰ) * ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
          Real.sin θ ^ 2 / Real.sqrt (c ^ 2 - 2 * a * Real.sin θ) := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext θ
      rw [mul_pow, ha_sq, show c ^ 2 - 2 * (a * Real.sin θ) = c ^ 2 - 2 * a * Real.sin θ by ring]
      ring
    have hrew : (∫ η in (-a)..a, η ^ 2 / (Real.sqrt (2 * ℰ - η ^ 2) * Real.sqrt (c ^ 2 - 2 * η))) =
        ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
          (a * Real.sin θ) ^ 2 / Real.sqrt (c ^ 2 - 2 * (a * Real.sin θ)) := by
      rw [← trig_to_eta_integral hℰ_pos hg2_cont
        (by measurability : Measurable _).stronglyMeasurable]
      congr 1; ext η; ring
    rw [hrew, hpull, ← mul_assoc, show ℰ⁻¹ * (2 * ℰ) = 2 by field_simp [hℰ_pos.ne']]
  dsimp only [a] at hterm1 hterm2 ⊢; rw [hterm1, hterm2]

private lemma periodFunction_deriv_speed_eq_eta {c ℰ : ℝ} (hc : 0 < c)
    (hℰ : ℰ ∈ Ioo 0 (energyCrit c)) :
    deriv (fun s ↦ periodFunction ℰ s) c =
      2 * c * ∫ η in (-Real.sqrt (2 * ℰ))..(Real.sqrt (2 * ℰ)),
        1 / (Real.sqrt (2 * ℰ - η ^ 2) * Real.sqrt (c ^ 2 - 2 * η)) := by
  set a := Real.sqrt (2 * ℰ); have ha_lt : a < c ^ 2 / 2 := sqrt_two_mul_lt_half_sq hc hℰ.2
  have hg_cont : ContinuousOn (fun η : ℝ ↦ 1 / Real.sqrt (c ^ 2 - 2 * η)) (Icc (-a) a) :=
    continuousOn_const.div (by fun_prop) fun η hη ↦
      (Real.sqrt_pos.mpr (by linarith [hη.2, ha_lt])).ne'
  rw [(hasDerivAt_periodFunction_speed_smooth hc hℰ).deriv]
  have hrew : (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      1 / Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * ℰ) * Real.sin θ)) =
      ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        1 / Real.sqrt (c ^ 2 - 2 * (Real.sqrt (2 * ℰ) * Real.sin θ)) := by
    congr 1; ext θ; rw [mul_assoc]
  rw [hrew,
    ← trig_to_eta_integral hℰ.1 hg_cont (by measurability : Measurable _).stronglyMeasurable]
  congr 2; ext η; ring

private lemma periodFunction_deriv_energy_eq_eta {c ℰ : ℝ} (hc : 0 < c)
    (hℰ : ℰ ∈ Ioo 0 (energyCrit c)) :
    deriv (fun E ↦ periodFunction E c) ℰ =
      -ℰ⁻¹ * ∫ η in (-Real.sqrt (2 * ℰ))..(Real.sqrt (2 * ℰ)),
        η / (Real.sqrt (2 * ℰ - η ^ 2) * Real.sqrt (c ^ 2 - 2 * η)) := by
  set a := Real.sqrt (2 * ℰ); have ha_sq : a ^ 2 = 2 * ℰ := Real.sq_sqrt (by linarith [hℰ.1])
  rw [(hasDerivAt_periodFunction_energy_smooth hc hℰ).deriv, trig_sin_div_sqrt_to_eta hc hℰ,
    ← mul_assoc]
  congr 1; have ha_mul : a * a = 2 * ℰ := by rw [← sq, ha_sq]
  rw [show -(2 / a) * (1 / a) = -(2 / (a * a)) by ring, ha_mul]; field_simp [hℰ.1.ne']

private lemma hasFDerivAt_massIntegral_pair {E₀ c₀ : ℝ}
    (hc₀ : 0 < c₀) (hE₀ : E₀ ∈ Ioo 0 (energyCrit c₀)) :
    ∃ L : (ℝ × ℝ) →L[ℝ] ℝ, HasFDerivAt (fun p : ℝ × ℝ ↦ massIntegral p.1 p.2) L (E₀, c₀) := by
  let U : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.1 ∈ Ioo 0 (energyCrit p.2)}
  have hEc_cont : Continuous energyCrit := by
    have : energyCrit = fun s : ℝ ↦ s ^ 4 / 8 := funext energyCrit_def; rw [this]; fun_prop
  have hU_mem : U ∈ 𝓝 (E₀, c₀) := ((isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst (hEc_cont.comp continuous_snd)))).mem_nhds ⟨hc₀, hE₀⟩
  let K : Set ℝ := Icc (-Real.pi / 2) (Real.pi / 2)
  let kern : (ℝ × ℝ) → ℝ → ℝ := fun p θ ↦
    Real.cos θ ^ 2 / Real.sqrt (p.2 ^ 2 - 2 * Real.sqrt (2 * p.1) * Real.sin θ)
  have hkern_c1 : ContDiffOn ℝ 1 kern.uncurry (U ×ˢ K) := by
    have h2p : ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦ Real.sqrt (2 * z.1.1)) (U ×ˢ K) :=
      ((contDiff_const.mul (contDiff_fst.comp contDiff_fst)).contDiffOn.sqrt
        fun z hz ↦ by dsimp only [Function.comp_apply]; linarith [hz.1.2.1])
    exact (((Real.contDiff_cos.comp contDiff_snd).pow 2).contDiffOn).div
      (((((contDiff_snd.comp contDiff_fst).pow 2).contDiffOn.sub
        ((contDiffOn_const.mul h2p).mul (Real.contDiff_sin.comp contDiff_snd).contDiffOn)).sqrt
        fun z hz ↦ (rad_pos_of_mem_smooth hz.1.1 hz.1.2 z.2).ne'))
      fun z hz ↦ (Real.sqrt_pos.mpr (rad_pos_of_mem_smooth hz.1.1 hz.1.2 z.2)).ne'
  have hI_fderiv := hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := (E₀, c₀))
    (s := Ioc (-Real.pi / 2) (Real.pi / 2)) hU_mem isCompact_Icc
    measure_Ioc_lt_top.ne Ioc_subset_Icc_self hkern_c1
  simp_rw [← intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos] : -Real.pi / 2 ≤ Real.pi / 2)] at hI_fderiv
  have hprod := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul (-4)).mul hI_fderiv
  have hcongr : (fun p : ℝ × ℝ ↦ massIntegral p.1 p.2) =ᶠ[𝓝 (E₀, c₀)]
      (fun p : ℝ × ℝ ↦ (-4 * p.1) * ∫ θ in (-Real.pi / 2)..(Real.pi / 2), kern p θ) := by
    filter_upwards [hU_mem] with p hp; exact massIntegral_eq_trig hp.1 hp.2
  exact ⟨_, hprod.congr_of_eventuallyEq hcongr⟩

/-- Wronskian-type determinant $\Delta(\mathcal{E}, c)$ governing the sign of $\mathcal{M}'(c)$ in
Lemma 7 (eqs. 828–831):
$$\Delta(\mathcal{E}, c) := \left(\int_{-\sqrt{2\mathcal{E}}}^{\sqrt{2\mathcal{E}}}
\frac{\eta\,d\eta}{\sqrt{2\mathcal{E} - \eta^2}\sqrt{c^2 - 2\eta}}\right)^2 +
\left(\int_{-\sqrt{2\mathcal{E}}}^{\sqrt{2\mathcal{E}}}
\frac{d\eta}{\sqrt{2\mathcal{E} - \eta^2}\sqrt{c^2 - 2\eta}}\right)
\left(\int_{-\sqrt{2\mathcal{E}}}^{\sqrt{2\mathcal{E}}}
\frac{\eta(c^2 - 3\eta)\,d\eta}{\sqrt{2\mathcal{E} - \eta^2}\sqrt{c^2 - 2\eta}}\right).$$ -/
@[expose] noncomputable def massDerivDet (ℰ c : ℝ) : ℝ :=
  let a := Real.sqrt (2 * ℰ)
  let w : ℝ → ℝ := fun η ↦ 1 / (Real.sqrt (2 * ℰ - η ^ 2) * Real.sqrt (c ^ 2 - 2 * η))
  (∫ η in (-a)..a, η * w η) ^ 2 +
    (∫ η in (-a)..a, w η) * (∫ η in (-a)..a, η * (c ^ 2 - 3 * η) * w η)

/-- Definitional unfolding of `massDerivDet`. -/
theorem massDerivDet_def (ℰ c : ℝ) :
    massDerivDet ℰ c =
      (∫ η in (-Real.sqrt (2 * ℰ))..(Real.sqrt (2 * ℰ)),
        η * (1 / (Real.sqrt (2 * ℰ - η ^ 2) * Real.sqrt (c ^ 2 - 2 * η)))) ^ 2 +
      (∫ η in (-Real.sqrt (2 * ℰ))..(Real.sqrt (2 * ℰ)),
        1 / (Real.sqrt (2 * ℰ - η ^ 2) * Real.sqrt (c ^ 2 - 2 * η))) *
      (∫ η in (-Real.sqrt (2 * ℰ))..(Real.sqrt (2 * ℰ)),
        η * (c ^ 2 - 3 * η) *
          (1 / (Real.sqrt (2 * ℰ - η ^ 2) * Real.sqrt (c ^ 2 - 2 * η)))) := rfl

private lemma sqrt_mul_inv_div_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (η : ℝ) :
    η * y * (1 / (Real.sqrt x * Real.sqrt y)) = η * Real.sqrt y / Real.sqrt x := by
  obtain ⟨s1, hs1⟩ : ∃ s1, Real.sqrt x = s1 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s2, Real.sqrt y = s2 := ⟨_, rfl⟩
  have hs1_pos : 0 < s1 := hs1 ▸ Real.sqrt_pos.mpr hx
  have hs2_pos : 0 < s2 := hs2 ▸ Real.sqrt_pos.mpr hy
  have hs2_sq : s2 ^ 2 = y := by rw [← hs2]; exact Real.sq_sqrt hy.le
  rw [hs1, hs2]; field_simp [hs1_pos.ne', hs2_pos.ne']; rw [hs2_sq]

private lemma integral_eta_cubic_weight_eq {c ℰ : ℝ} (hc : 0 < c)
    (hℰ : ℰ ∈ Ioo 0 (energyCrit c)) :
    (∫ η in (-Real.sqrt (2 * ℰ))..(Real.sqrt (2 * ℰ)),
      η * (c ^ 2 - 3 * η) * (1 / (Real.sqrt (2 * ℰ - η ^ 2) * Real.sqrt (c ^ 2 - 2 * η)))) =
      (∫ η in (-Real.sqrt (2 * ℰ))..(Real.sqrt (2 * ℰ)),
        η * Real.sqrt (c ^ 2 - 2 * η) / Real.sqrt (2 * ℰ - η ^ 2)) -
        ∫ η in (-Real.sqrt (2 * ℰ))..(Real.sqrt (2 * ℰ)),
          η ^ 2 * (1 / (Real.sqrt (2 * ℰ - η ^ 2) * Real.sqrt (c ^ 2 - 2 * η))) := by
  set a := Real.sqrt (2 * ℰ); have ha_lt : a < c ^ 2 / 2 := sqrt_two_mul_lt_half_sq hc hℰ.2
  set w : ℝ → ℝ := fun η ↦ 1 / (Real.sqrt (2 * ℰ - η ^ 2) * Real.sqrt (c ^ 2 - 2 * η))
  have hi2 : IntervalIntegrable (fun η : ℝ ↦ η ^ 2 * w η) volume (-a) a := by
    simpa only [w, mul_one_div] using
      intervalIntegrable_weight_mul hc hℰ (g := fun η : ℝ ↦ η ^ 2) (by fun_prop)
  have hi_num : IntervalIntegrable
      (fun η : ℝ ↦ η * Real.sqrt (c ^ 2 - 2 * η) / Real.sqrt (2 * ℰ - η ^ 2)) volume (-a) a := by
    refine intervalIntegrable_congr_Ioo (by linarith [Real.sqrt_nonneg (2 * ℰ)])
      (intervalIntegrable_weight_mul hc hℰ (g := fun η : ℝ ↦ η * (c ^ 2 - 2 * η)) (by fun_prop))
      fun η hη ↦ ?_
    have hsq := sq_lt_of_abs_lt_sqrt hℰ.1.le (abs_lt.mpr hη)
    rw [div_eq_mul_one_div]
    exact sqrt_mul_inv_div_eq (x := 2 * ℰ - η ^ 2) (y := c ^ 2 - 2 * η)
      (by linarith) (by linarith [hη.2, ha_lt]) η
  rw [← intervalIntegral.integral_sub hi_num hi2]
  refine integral_congr_Ioo (by linarith [Real.sqrt_nonneg (2 * ℰ)]) fun η hη ↦ ?_
  have hsq := sq_lt_of_abs_lt_sqrt hℰ.1.le (abs_lt.mpr hη)
  rw [← sqrt_mul_inv_div_eq (x := 2 * ℰ - η ^ 2) (y := c ^ 2 - 2 * η)
    (by linarith) (by linarith [hη.2, ha_lt]) η]
  dsimp only [w]; ring

/-- Differentiability and exact derivative formula for $\mathcal{M}(c)$ on $(1, c_*)$
(eqs. 823–825):
$$\mathcal{M}'(c) = \frac{2c}{\mathcal{E}(c)|\partial_{\mathcal{E}} T(\mathcal{E}(c), c)|}
\Delta(\mathcal{E}(c), c).$$ -/
theorem hasDerivAt_waveMass {c₀ : ℝ} (hc₀ : c₀ ∈ Ioo 1 cStar) :
    HasDerivAt waveMass
      (2 * c₀ / (smoothWaveEnergy c₀ * |deriv (fun E ↦ periodFunction E c₀) (smoothWaveEnergy c₀)|)
        * massDerivDet (smoothWaveEnergy c₀) c₀) c₀ := by
  have hc₀_pos : 0 < c₀ := by linarith [hc₀.1]
  have hspec₀ := smoothWaveEnergy_spec hc₀
  obtain ⟨L, hL⟩ := hasFDerivAt_massIntegral_pair hc₀_pos hspec₀.1
  have hcomp := (HasFDerivAt.comp (g := fun p : ℝ × ℝ ↦ massIntegral p.1 p.2)
    (f := fun s : ℝ ↦ (smoothWaveEnergy s, s)) c₀ hL
    ((hasDerivAt_smoothWaveEnergy hc₀).hasFDerivAt.prodMk
      (hasDerivAt_id' c₀).hasFDerivAt)).hasDerivAt
  set E₀ := smoothWaveEnergy c₀
  set M_E := deriv (fun E ↦ massIntegral E c₀) E₀; set M_c := deriv (fun s ↦ massIntegral E₀ s) c₀
  set E' := deriv smoothWaveEnergy c₀
  have hL_10 : L (1, 0) = M_E := by
    have hd := (HasFDerivAt.comp (g := fun p : ℝ × ℝ ↦ massIntegral p.1 p.2)
      (f := fun E : ℝ ↦ (E, c₀)) E₀ hL
      ((hasDerivAt_id' E₀).hasFDerivAt.prodMk (hasDerivAt_const E₀ c₀).hasFDerivAt)).hasDerivAt
    simpa [M_E, Function.comp_def] using hd.deriv.symm
  have hL_01 : L (0, 1) = M_c := by
    have hd := (HasFDerivAt.comp (g := fun p : ℝ × ℝ ↦ massIntegral p.1 p.2)
      (f := fun s : ℝ ↦ (E₀, s)) c₀ hL
      ((hasDerivAt_const c₀ E₀).hasFDerivAt.prodMk (hasDerivAt_id' c₀).hasFDerivAt)).hasDerivAt
    simpa [M_c, Function.comp_def] using hd.deriv.symm
  have hwave_eq : waveMass =ᶠ[𝓝 c₀] fun s ↦ massIntegral (smoothWaveEnergy s) s := by
    filter_upwards [isOpen_Ioo.mem_nhds hc₀] with s hs; exact waveMass_eq_massIntegral hs
  refine (hcomp.congr_of_eventuallyEq hwave_eq).congr_deriv ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, smul_eq_mul, one_mul, one_mul,
    show (-deriv (fun s ↦ periodFunction E₀ s) c₀ /
      deriv (fun E ↦ periodFunction E c₀) E₀) = E' from
      (hasDerivAt_smoothWaveEnergy hc₀).deriv.symm,
    show (E', (1 : ℝ)) = E' • ((1 : ℝ), (0 : ℝ)) + (1 : ℝ) • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
    map_add, map_smul, map_smul, hL_10, hL_01]
  simp only [smul_eq_mul, one_mul, add_comm]
  set a := Real.sqrt (2 * E₀)
  set w : ℝ → ℝ := fun η ↦ 1 / (Real.sqrt (2 * E₀ - η ^ 2) * Real.sqrt (c₀ ^ 2 - 2 * η))
  have hI1_rew : (∫ η in (-a)..a, η / (Real.sqrt (2 * E₀ - η ^ 2) * Real.sqrt (c₀ ^ 2 - 2 * η))) =
      ∫ η in (-a)..a, η * w η := by congr 1; ext η; dsimp only [w]; ring
  have hMc_eq : M_c = 2 * c₀ * ∫ η in (-a)..a, η * w η := by
    rw [show M_c = deriv (fun s ↦ massIntegral E₀ s) c₀ from rfl,
      (hasDerivAt_massIntegral_speed hc₀_pos hspec₀.1).deriv, ← hI1_rew]
  have hME_eq : M_E = E₀⁻¹ * ∫ η in (-a)..a, η * (c₀ ^ 2 - 3 * η) * w η := by
    have hI2_rew :
        (∫ η in (-a)..a, η ^ 2 / (Real.sqrt (2 * E₀ - η ^ 2) * Real.sqrt (c₀ ^ 2 - 2 * η))) =
        ∫ η in (-a)..a,
          η ^ 2 * (1 / (Real.sqrt (2 * E₀ - η ^ 2) * Real.sqrt (c₀ ^ 2 - 2 * η))) := by
      congr 1; ext η; ring
    rw [show M_E = deriv (fun E ↦ massIntegral E c₀) E₀ from rfl,
      (hasDerivAt_massIntegral_energy hc₀_pos hspec₀.1).deriv, ← mul_sub]
    dsimp only [a] at hI2_rew; rw [hI2_rew, ← integral_eta_cubic_weight_eq hc₀_pos hspec₀.1]
  have hTe_eq : deriv (fun E ↦ periodFunction E c₀) E₀ = -E₀⁻¹ * ∫ η in (-a)..a, η * w η := by
    rw [periodFunction_deriv_energy_eq_eta hc₀_pos hspec₀.1]
    dsimp only [a] at hI1_rew ⊢; rw [hI1_rew]
  have hE'_eq : E' = -(2 * c₀ * ∫ η in (-a)..a, w η) / (-E₀⁻¹ * ∫ η in (-a)..a, η * w η) := by
    rw [show E' = deriv smoothWaveEnergy c₀ from rfl, (hasDerivAt_smoothWaveEnergy hc₀).deriv,
      periodFunction_deriv_speed_eq_eta hc₀_pos hspec₀.1, hTe_eq]
  have hTe_neg := periodFunction_deriv_energy_neg_smooth hc₀_pos hspec₀.1
  have hTe_abs : |deriv (fun E ↦ periodFunction E c₀) E₀| = E₀⁻¹ * ∫ η in (-a)..a, η * w η := by
    rw [abs_of_neg hTe_neg, hTe_eq]; ring
  have hI1_ne : (∫ η in (-a)..a, η * w η) ≠ 0 :=
    right_ne_zero_of_mul (hTe_abs ▸ abs_pos.mpr hTe_neg.ne).ne'
  rw [hMc_eq, hME_eq, hE'_eq, hTe_abs, massDerivDet_def]
  set I₁ := ∫ η in (-a)..a, η * w η; set I₀ := ∫ η in (-a)..a, w η
  set I₃ := ∫ η in (-a)..a, η * (c₀ ^ 2 - 3 * η) * w η
  change 2 * c₀ * I₁ + -(2 * c₀ * I₀) / (-E₀⁻¹ * I₁) * (E₀⁻¹ * I₃) =
    2 * c₀ / (E₀ * (E₀⁻¹ * I₁)) * (I₁ ^ 2 + I₀ * I₃)
  field_simp [hspec₀.1.1.ne', hI1_ne]

/-! ### Negativity of $\Delta(\mathcal{E}, c)$ and Lemma 7 (`lem-stab-3`) -/

private lemma signed_mass_numerator_neg {c ℰ : ℝ} (hc : 0 < c) (hℰ : ℰ ∈ Ioo 0 (energyCrit c)) :
    ∫ η in (-Real.sqrt (2 * ℰ))..(Real.sqrt (2 * ℰ)),
      η * Real.sqrt (c ^ 2 - 2 * η) / Real.sqrt (2 * ℰ - η ^ 2) < 0 := by
  set a := Real.sqrt (2 * ℰ); have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith [hℰ.1])
  have ha_lt : a < c ^ 2 / 2 := sqrt_two_mul_lt_half_sq hc hℰ.2
  have hinv : IntervalIntegrable (fun η : ℝ ↦ 1 / Real.sqrt (2 * ℰ - η ^ 2)) volume (-a) a := by
    simpa only [a, Real.sq_sqrt (by linarith [hℰ.1] : 0 ≤ 2 * ℰ)] using
      intervalIntegrable_inv_sqrt_quad ha_pos
  have hint : IntervalIntegrable
      (fun η : ℝ ↦ η * Real.sqrt (c ^ 2 - 2 * η) / Real.sqrt (2 * ℰ - η ^ 2)) volume (-a) a := by
    convert hinv.continuousOn_mul
      (by fun_prop : ContinuousOn (fun η : ℝ ↦ η * Real.sqrt (c ^ 2 - 2 * η)) (uIcc (-a) a))
      using 1; ext η; ring
  have h0_mem : (0 : ℝ) ∈ uIcc (-a) a := by
    rw [uIcc_of_le (by linarith : -a ≤ a)]; exact ⟨by linarith, ha_pos.le⟩
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := -a) (b := 0) (c := a) (hint.mono_set (uIcc_subset_uIcc_left h0_mem))
    (hint.mono_set (uIcc_subset_uIcc_right h0_mem))).symm
  have hneg_side : (∫ η in (-a)..0, η * Real.sqrt (c ^ 2 - 2 * η) / Real.sqrt (2 * ℰ - η ^ 2)) =
      ∫ η in (0 : ℝ)..a, -η * Real.sqrt (c ^ 2 + 2 * η) / Real.sqrt (2 * ℰ - η ^ 2) := by
    have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := a)
      (f := fun η : ℝ ↦ η * Real.sqrt (c ^ 2 - 2 * η) / Real.sqrt (2 * ℰ - η ^ 2))
    simp only [neg_zero] at h1; rw [← h1]; congr 1; ext η
    rw [neg_sq, show c ^ 2 - 2 * -η = c ^ 2 + 2 * η by ring]
  have hi_pos_side := hint.mono_set (uIcc_subset_uIcc_right h0_mem)
  have hi_neg_side : IntervalIntegrable
      (fun η : ℝ ↦ -η * Real.sqrt (c ^ 2 + 2 * η) / Real.sqrt (2 * ℰ - η ^ 2)) volume 0 a := by
    convert (hinv.mono_set (uIcc_subset_uIcc_right h0_mem)).continuousOn_mul
      (by fun_prop : ContinuousOn (fun η : ℝ ↦ -η * Real.sqrt (c ^ 2 + 2 * η)) (uIcc 0 a))
      using 1; ext η; ring
  rw [hsplit, hneg_side, ← intervalIntegral.integral_add hi_neg_side hi_pos_side]
  set D : ℝ → ℝ := fun η ↦
    η * (Real.sqrt (c ^ 2 + 2 * η) - Real.sqrt (c ^ 2 - 2 * η)) / Real.sqrt (2 * ℰ - η ^ 2)
  have hpos_neg : 0 < ∫ η in (0 : ℝ)..a, D η := by
    rw [intervalIntegral.integral_of_le ha_pos.le]
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 a)] D := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
      have := Real.sqrt_le_sqrt (by linarith [hη.1] : c ^ 2 - 2 * η ≤ c ^ 2 + 2 * η)
      exact div_nonneg (mul_nonneg hη.1.le (by linarith)) (Real.sqrt_nonneg _)
    have hint_diff : IntegrableOn D (Ioc 0 a) volume :=
      ((hi_pos_side.add hi_neg_side).neg.1).congr_fun
        (fun η _ ↦ by dsimp only [Pi.neg_apply, Pi.add_apply, D]; ring) measurableSet_Ioc
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint_diff]
    have hsub : Ioo 0 a ⊆ Function.support D ∩ Ioc 0 a := fun η hη ↦ by
      refine ⟨ne_of_gt ?_, Ioo_subset_Ioc_self hη⟩
      have hsq_lt := sq_lt_of_abs_lt_sqrt hℰ.1.le (abs_lt.mpr ⟨by linarith [hη.1], hη.2⟩)
      have := Real.sqrt_lt_sqrt (by linarith [hη.2, ha_lt])
        (by linarith [hη.1] : c ^ 2 - 2 * η < c ^ 2 + 2 * η)
      exact div_pos (mul_pos hη.1 (by linarith)) (Real.sqrt_pos.mpr (by linarith))
    exact lt_of_lt_of_le
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith : 0 < a - 0))
      (measure_mono hsub)
  have hneg_eq : (∫ η in (0 : ℝ)..a,
      -η * Real.sqrt (c ^ 2 + 2 * η) / Real.sqrt (2 * ℰ - η ^ 2) +
        η * Real.sqrt (c ^ 2 - 2 * η) / Real.sqrt (2 * ℰ - η ^ 2)) =
      -(∫ η in (0 : ℝ)..a, D η) := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext η; dsimp only [D]; ring
  rw [hneg_eq]; linarith

private lemma weighted_cauchy_schwarz_neg {c ℰ : ℝ} (hc : 0 < c) (hℰ : ℰ ∈ Ioo 0 (energyCrit c)) :
    let a := Real.sqrt (2 * ℰ)
    let w : ℝ → ℝ := fun η ↦ 1 / (Real.sqrt (2 * ℰ - η ^ 2) * Real.sqrt (c ^ 2 - 2 * η))
    (∫ η in (-a)..a, η * w η) ^ 2 -
      (∫ η in (-a)..a, w η) * (∫ η in (-a)..a, η ^ 2 * w η) < 0 := by
  dsimp only; set a := Real.sqrt (2 * ℰ)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith [hℰ.1])
  have ha_lt : a < c ^ 2 / 2 := sqrt_two_mul_lt_half_sq hc hℰ.2
  set w : ℝ → ℝ := fun η ↦ 1 / (Real.sqrt (2 * ℰ - η ^ 2) * Real.sqrt (c ^ 2 - 2 * η))
  have hw_mul : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc (-a) a) →
      IntervalIntegrable (fun η ↦ g η * w η) volume (-a) a := fun hg ↦ by
    simpa only [w, mul_one_div] using intervalIntegrable_weight_mul hc hℰ hg
  have hw0 : IntervalIntegrable w volume (-a) a := by
    simpa using hw_mul (g := fun _ : ℝ ↦ (1 : ℝ)) continuousOn_const
  have hw1 := hw_mul (g := fun η : ℝ ↦ η) continuousOn_id
  have hw2 := hw_mul (g := fun η : ℝ ↦ η ^ 2) (by fun_prop)
  set I₀ := ∫ η in (-a)..a, w η; set I₁ := ∫ η in (-a)..a, η * w η
  set I₂ := ∫ η in (-a)..a, η ^ 2 * w η
  have hI₀_pos : 0 < I₀ := integral_weight_pos hc hℰ
  set t := I₁ / I₀
  have hquad_pos : 0 < ∫ η in (-a)..a, (η - t) ^ 2 * w η := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc (-a) a)] fun η ↦ (η - t) ^ 2 * w η :=
      Filter.Eventually.of_forall fun η ↦
        mul_nonneg (sq_nonneg _) (div_nonneg zero_le_one (by positivity))
    have hint_q : IntegrableOn (fun η ↦ (η - t) ^ 2 * w η) (Ioc (-a) a) volume :=
      ((hw2.sub (hw1.const_mul (2 * t))).add (hw0.const_mul (t ^ 2))).1.congr_fun
        (fun η _ ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; ring) measurableSet_Ioc
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint_q]
    have hsub : Ioo (-a) a \ {t} ⊆ Function.support (fun η ↦ (η - t) ^ 2 * w η) ∩ Ioc (-a) a :=
      fun η ⟨hη, hne⟩ ↦ by
        refine ⟨ne_of_gt ?_, Ioo_subset_Ioc_self hη⟩
        have hsq := sq_lt_of_abs_lt_sqrt hℰ.1.le (abs_lt.mpr hη); dsimp only [w]
        exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
          (div_pos zero_lt_one (mul_pos (Real.sqrt_pos.mpr (by linarith))
            (Real.sqrt_pos.mpr (by linarith [hη.2, ha_lt]))))
    exact lt_of_lt_of_le
      (by rw [measure_sdiff_null (measure_singleton t), Real.volume_Ioo]
          exact ENNReal.ofReal_pos.mpr (by linarith)) (measure_mono hsub)
  have hquad_exp : (∫ η in (-a)..a, (η - t) ^ 2 * w η) = I₂ - 2 * t * I₁ + t ^ 2 * I₀ := by
    have hrew : (∫ η in (-a)..a, (η - t) ^ 2 * w η) =
        ∫ η in (-a)..a, (η ^ 2 * w η - (2 * t) * (η * w η) + t ^ 2 * w η) := by congr 1; ext η; ring
    rw [hrew,
      intervalIntegral.integral_add (hw2.sub (hw1.const_mul (2 * t))) (hw0.const_mul (t ^ 2)),
      intervalIntegral.integral_sub hw2 (hw1.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hquad_exp] at hquad_pos
  have hmul := mul_pos hI₀_pos hquad_pos
  have hident : I₀ * (I₂ - 2 * t * I₁ + t ^ 2 * I₀) = I₀ * I₂ - I₁ ^ 2 := by
    dsimp only [t]; field_simp [hI₀_pos.ne']; ring
  linarith

/-- Strict negativity of $\Delta(\mathcal{E}, c)$ for all $c > 0$ and
$\mathcal{E} \in (0, \mathcal{E}_c)$ (eqs. 833–850). -/
theorem massDerivDet_neg {c ℰ : ℝ} (hc : 0 < c) (hℰ : ℰ ∈ Ioo 0 (energyCrit c)) :
    massDerivDet ℰ c < 0 := by
  have hprod_neg := mul_neg_of_pos_of_neg (integral_weight_pos hc hℰ)
    (signed_mass_numerator_neg hc hℰ)
  have hcs := weighted_cauchy_schwarz_neg hc hℰ
  rw [massDerivDet_def, integral_eta_cubic_weight_eq hc hℰ]; dsimp only at hcs; linarith

/-- Strict negativity $\mathcal{M}'(c) < 0$ for every $c \in (1, c_*)$ (`lem-stab-3`). -/
theorem deriv_waveMass_neg {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    deriv waveMass c < 0 := by
  have hc0 : 0 < c := by linarith [hc.1]
  have hspec := smoothWaveEnergy_spec hc
  have hTe_ne : deriv (fun E ↦ periodFunction E c) (smoothWaveEnergy c) ≠ 0 :=
    (periodFunction_deriv_energy_neg_smooth hc0 hspec.1).ne
  rw [(hasDerivAt_waveMass hc).deriv]
  exact mul_neg_of_pos_of_neg
    (div_pos (by positivity) (mul_pos hspec.1.1 (abs_pos.mpr hTe_ne)))
    (massDerivDet_neg hc0 hspec.1)

/-- **Lemma 7** (`lem-stab-3`, eqs. 796–852): the mass mapping
$(1, c_*) \ni c \mapsto \mathcal{M}(c) = \int_{-\pi}^{\pi} \eta(u; c)\,du$ is strictly decreasing on
$(1, c_*)$. -/
theorem lemma_7_mass_monotonicity : StrictAntiOn waveMass (Ioo 1 cStar) := by
  have hmono : StrictMonoOn (fun c ↦ -waveMass c) (Ioo 1 cStar) :=
    strictMonoOn_of_deriv_pos (convex_Ioo 1 cStar)
      (fun c hc ↦ (hasDerivAt_waveMass hc).continuousAt.continuousWithinAt.neg)
      (fun c hc ↦ by
        have hc' : c ∈ Ioo 1 cStar := by rwa [interior_Ioo] at hc
        rw [show deriv (fun c ↦ -waveMass c) c = -deriv waveMass c from deriv.neg]
        linarith [deriv_waveMass_neg hc'])
  intro c₁ hc₁ c₂ hc₂ hlt; linarith [hmono hc₁ hc₂ hlt]

/-- Corollary of Remark 9 and Lemma 7 (eqs. 782–788): the wave momentum
$(1, c_*) \ni c \mapsto \mathcal{Q}(c) = \int_{-\pi}^{\pi} (\partial_u \eta(u; c))^2\,du$ is
strictly increasing on $(1, c_*)$. -/
theorem remark_9_momentum_strictMono : StrictMonoOn waveMomentum (Ioo 1 cStar) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  have h1 := (waveMass_eq_neg_momentum hc₁).1; have h2 := (waveMass_eq_neg_momentum hc₂).1
  linarith [lemma_7_mass_monotonicity hc₁ hc₂ hlt]

/-- Range bound $\mathcal{M}(c) \in (-\pi^3 / 24, 0)$ for every smooth wave speed
$c \in (1, c_*)$, combining Lemma 7 (`lem-stab-3`) with the endpoint limits at $c = 1$ and
$c = c_*$. -/
theorem waveMass_mem_Ioo {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    waveMass c ∈ Ioo (-Real.pi ^ 3 / 24) 0 := by
  refine ⟨?_, waveMass_neg hc⟩
  have hmid : (c + cStar) / 2 ∈ Ioo 1 cStar := ⟨by linarith [hc.1, hc.2], by linarith [hc.2]⟩
  have hge_mid : -Real.pi ^ 3 / 24 ≤ waveMass ((c + cStar) / 2) := by
    refine le_of_tendsto (f := waveMass) waveMass_cStar.2 ?_
    filter_upwards [Ioo_mem_nhdsLT hmid.2] with s hs
    exact (lemma_7_mass_monotonicity hmid ⟨hmid.1.trans hs.1, hs.2⟩ hs.1).le
  linarith [lemma_7_mass_monotonicity hc hmid (by linarith [hc.2])]

end Papers.arxiv_2406_06722
