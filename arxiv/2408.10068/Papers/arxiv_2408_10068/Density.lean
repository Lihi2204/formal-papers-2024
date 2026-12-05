module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoran Li, "Analysis of The Limiting
   Spectral Distribution of Large Random Matrices of The Marčenko-Pastur Type",
   arXiv:2408.10068, https://arxiv.org/abs/2408.10068, DOI:
   https://doi.org/10.1142/S2010326325500078. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Probability.CDF
public import Papers.arxiv_2408_10068.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.MetricSpace.Sequences
import Papers.arxiv_2408_10068.TechnicalLemmas
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-!
# Density Function and Real Analyticity of Deformed Marčenko–Pastur Laws

Boundary Stieltjes transform existence, continuity, cumulative distribution differentiability,
and real analyticity of the limiting spectral density where positive for `arXiv:2408.10068`,
proved under standard Lean axioms.

## Main declarations

* `exists_bounded_stieltjesM_on_upperHalfNhd`: local boundedness of `stieltjesM` on upper-half
  neighborhoods of points in `nonsigSet B`.
* `exists_bounded_alphaDiag_on_upperHalfNhd`: local boundedness of `alphaDiag` near points in
  `nonsigSet B` when `A ≠ Measure.dirac 0`.
* `exists_bounded_betaDiag_on_upperHalfNhd`: local boundedness of `betaDiag` under finite second
  moment of `A`.
* `eq_of_tendsto_stieltjesM_of_mem_nonsigSet`: uniqueness of subsequential boundary limits of
  `stieltjesM` at points of `nonsigSet B`.
* `tendsto_stieltjesM_nhdsWithin_of_mem_nonsigSet`, `continuousOn_underlineM_nonsigSet`,
  `hasDerivAt_cdf_limitingMeasure_of_mem_nonsigSet`, `continuousOn_limitingDensity_nonsigSet`,
  `analyticAt_limitingDensity_of_pos`, `main_density_theorem`: full boundary density and real
  analyticity theory on `nonsigSet B`.

## Source correspondence

* `\label{lemma:boundedness}` (`draft.tex:381-397`): `exists_bounded_stieltjesM_on_upperHalfNhd`.
* `\label{lemma:boundedness_integrals}` (`draft.tex:400-415`):
  `exists_bounded_alphaDiag_on_upperHalfNhd`.
* `\label{lemma:boundedness_beta}` (`draft.tex:417-425`):
  `exists_bounded_betaDiag_on_upperHalfNhd`.
* `\label{lemma:same_limit_converg}` (`draft.tex:429-464, 924-959`):
  `eq_of_tendsto_stieltjesM_of_mem_nonsigSet`.
* `\label{thm:main}`, `\label{eq:expression_density}` (`draft.tex:353-359, 465-490`):
  `tendsto_stieltjesM_nhdsWithin_of_mem_nonsigSet`, `continuousOn_underlineM_nonsigSet`,
  `hasDerivAt_cdf_limitingMeasure_of_mem_nonsigSet`, `continuousOn_limitingDensity_nonsigSet`,
  `analyticAt_limitingDensity_of_pos`, `main_density_theorem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_10068

open Filter MeasureTheory ProbabilityTheory Complex Set
open scoped Topology ComplexConjugate ENNReal

/-! ### Measure-theoretic and analytic helpers -/

private theorem measure_compl_singleton_pos_of_ne_dirac {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a : ℝ} (h : μ ≠ Measure.dirac a) : 0 < μ ({a}ᶜ) := by
  rw [pos_iff_ne_zero]; intro h0; apply h; ext s hs; rw [Measure.dirac_apply' a hs]
  by_cases ha : a ∈ s
  · have hsum := measure_add_measure_compl (μ := μ) hs
    rw [measure_mono_null (Set.compl_subset_compl.mpr (singleton_subset_iff.mpr ha)) h0,
      add_zero, measure_univ] at hsum; simp [ha, hsum]
  · simp [ha, measure_mono_null (subset_compl_singleton_iff.mpr ha) h0]

private theorem exists_annulus_measureReal_pos_of_ne_dirac_zero {A : Measure ℝ}
    [IsProbabilityMeasure A] (hA0 : A ≠ Measure.dirac 0) :
    ∃ δ : ℝ, 0 < δ ∧ 0 < A.real {u : ℝ | δ ≤ |u| ∧ |u| ≤ δ⁻¹} := by
  let S (n : ℕ) : Set ℝ := {u : ℝ | ((n + 1 : ℕ) : ℝ)⁻¹ ≤ |u| ∧ |u| ≤ ((n + 1 : ℕ) : ℝ)}
  have hU : (⋃ n : ℕ, S n) = ({0} : Set ℝ)ᶜ := by
    ext u; simp only [mem_iUnion, S, Set.mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
    refine ⟨fun ⟨n, hn, _⟩ hu ↦ ?_, fun hu ↦ ?_⟩
    · have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
      rw [hu, abs_zero] at hn; linarith
    obtain ⟨n, hn⟩ := exists_nat_ge (max |u| |u|⁻¹)
    have hle : max |u| |u|⁻¹ ≤ ((n + 1 : ℕ) : ℝ) := hn.trans (by exact_mod_cast Nat.le_succ n)
    exact ⟨n, (inv_anti₀ (inv_pos.mpr (abs_pos.mpr hu))
      ((le_max_right _ _).trans hle)).trans_eq (inv_inv _), (le_max_left _ _).trans hle⟩
  have hpos := measure_compl_singleton_pos_of_ne_dirac hA0; rw [← hU] at hpos
  obtain ⟨n, hn⟩ : ∃ n : ℕ, A (S n) ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact hpos.ne' (nonpos_iff_eq_zero.mp ((measure_iUnion_le S).trans_eq (by simp [hnone])))
  refine ⟨((n + 1 : ℕ) : ℝ)⁻¹, by positivity, ?_⟩
  rw [show {u : ℝ | ((n + 1 : ℕ) : ℝ)⁻¹ ≤ |u| ∧ |u| ≤ (((n + 1 : ℕ) : ℝ)⁻¹)⁻¹} = S n by simp [S],
    measureReal_def]; exact ENNReal.toReal_pos hn (measure_ne_top A _)

private theorem exists_compact_Icc_measureReal_ge_half (B : Measure ℝ) [IsProbabilityMeasure B] :
    ∃ R : ℝ, 0 < R ∧ 1 / 2 ≤ B.real (Icc (-R) R) := by
  let K (n : ℕ) : Set ℝ := Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)
  have hiU : (⋃ n : ℕ, K n) = univ := by
    ext x; simp only [mem_iUnion, K, mem_Icc, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact ⟨n, by push_cast; linarith [(abs_le.mp hn).1],
      by push_cast; linarith [(abs_le.mp hn).2]⟩
  have hmono : Monotone K := fun a b hab x hx ↦ by
    have : ((a + 1 : ℕ) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hab 1
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have htend_enn : Tendsto (fun n : ℕ ↦ B (K n)) atTop (𝓝 1) := by
    rw [← measure_univ (μ := B), ← hiU]
    exact (tendsto_measure_iUnion_atTop hmono).congr fun _ ↦ rfl
  obtain ⟨n, hn⟩ := ((tendsto_order.mp (((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp
    htend_enn).congr fun _ ↦ rfl)).1 (1 / 2) (by norm_num)).exists
  exact ⟨((n + 1 : ℕ) : ℝ), by positivity, hn.le⟩

private theorem measureReal_abs_gt_le_integral_sq_div {A : Measure ℝ} [IsProbabilityMeasure A]
    (hA2 : Integrable (fun u : ℝ ↦ u ^ 2) A) {K : ℝ} (hK : 0 < K) :
    A.real {u : ℝ | K < |u|} ≤ (∫ u : ℝ, u ^ 2 ∂A) / K ^ 2 :=
  (measureReal_mono fun u hu ↦ (sq_abs u ▸ pow_lt_pow_left₀ hu hK.le (by decide)).le).trans
    ((le_div_iff₀' (sq_pos_of_pos hK)).mpr
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun u ↦ sq_nonneg u) hA2 (K ^ 2)))

private theorem one_add_ofReal_mul_ne_zero {m : ℂ} (hm : m.im ≠ 0) (u : ℝ) :
    1 + (u : ℂ) * m ≠ 0 := by
  rcases eq_or_ne u 0 with rfl | hu; · simp
  · exact fun h0 ↦ mul_ne_zero hu hm (by simpa using congrArg Complex.im h0)

private theorem norm_div_one_add_le {m : ℂ} (hm : m.im ≠ 0) (u : ℝ) :
    ‖(u : ℂ) / (1 + (u : ℂ) * m)‖ ≤ |m.im|⁻¹ := by
  have hpos := norm_pos_iff.mpr (one_add_ofReal_mul_ne_zero hm u); have him_pos := abs_pos.mpr hm
  have him_le : |u| * |m.im| ≤ ‖1 + (u : ℂ) * m‖ :=
    (by simp [abs_mul] : |u| * |m.im| = |(1 + (u : ℂ) * m).im|).trans_le
      (Complex.abs_im_le_norm _)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ hpos, mul_comm]
  calc |u| = |u| * |m.im| * |m.im|⁻¹ := by rw [mul_inv_cancel_right₀ him_pos.ne']
    _ ≤ ‖1 + (u : ℂ) * m‖ * |m.im|⁻¹ := mul_le_mul_of_nonneg_right him_le (by positivity)

private theorem sq_div_norm_sq_one_add_le {m : ℂ} (hm : m.im ≠ 0) (u : ℝ) :
    u ^ 2 / ‖1 + (u : ℂ) * m‖ ^ 2 ≤ (|m.im|⁻¹) ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_div_one_add_le hm u) 2
  rwa [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs] at h

private theorem continuous_div_one_add {m : ℂ} (hm : m.im ≠ 0) :
    Continuous (fun u : ℝ ↦ (u : ℂ) / (1 + (u : ℂ) * m)) :=
  Complex.continuous_ofReal.div
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    (one_add_ofReal_mul_ne_zero hm)

private theorem integrable_div_one_add {A : Measure ℝ} [IsFiniteMeasure A] {m : ℂ}
    (hm : m.im ≠ 0) : Integrable (fun u : ℝ ↦ (u : ℂ) / (1 + (u : ℂ) * m)) A :=
  Integrable.of_bound (continuous_div_one_add hm).aestronglyMeasurable |m.im|⁻¹
    (ae_of_all _ (norm_div_one_add_le hm))

private theorem integrable_sq_div_norm_sq_one_add {A : Measure ℝ} [IsFiniteMeasure A] {m : ℂ}
    (hm : m.im ≠ 0) : Integrable (fun u : ℝ ↦ u ^ 2 / ‖1 + (u : ℂ) * m‖ ^ 2) A :=
  Integrable.of_bound
    (((continuous_pow 2).div ((continuous_norm.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).pow 2)
      fun u ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (one_add_ofReal_mul_ne_zero hm u)))
      ).aestronglyMeasurable
    ((|m.im|⁻¹) ^ 2) (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact sq_div_norm_sq_one_add_le hm u)

private theorem integrable_inv_norm_sub_sq {B : Measure ℝ} [IsFiniteMeasure B] {w : ℂ}
    (hw : w.im ≠ 0) : Integrable (fun τ : ℝ ↦ (‖(τ : ℂ) - w‖ ^ 2)⁻¹) B := by
  have hcont : Continuous (fun τ : ℝ ↦ (‖(τ : ℂ) - w‖ ^ 2)⁻¹) :=
    ((continuous_norm.comp (Complex.continuous_ofReal.sub continuous_const)).pow 2).inv₀
      fun τ ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr fun h ↦
        hw (by simpa using (congrArg Complex.im h).symm))
  refine Integrable.of_bound hcont.aestronglyMeasurable ((|w.im|⁻¹) ^ 2) (ae_of_all _ fun τ ↦ ?_)
  have hres := Complex.norm_resolvent_real_le w τ hw
  rw [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, norm_inv] at hres
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← inv_pow]
  exact pow_le_pow_left₀ (by positivity) hres 2

/-! ### Local boundedness of `stieltjesM`, `alphaDiag`, and `betaDiag` -/

/-- Local boundedness of `stieltjesM` on an upper-half-plane neighborhood of any point in
`nonsigSet B`. -/
theorem exists_bounded_stieltjesM_on_upperHalfNhd {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ) {x : ℝ}
    (hx : x ∈ nonsigSet B) :
    ∃ ε > 0, ∃ C : ℝ, ∀ z ∈ upperHalfNhd x ε, ‖stieltjesM γ A B z‖ ≤ C := by
  obtain ⟨εB, hεB, CB, hCB⟩ := mem_nonsigSet_iff.mp hx; by_contra hnot; push Not at hnot
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max CB 0 + 1) (max (2 / εB) (2 * Real.sqrt γ / εB + 1)))
  have hn_pos : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hCB_lt : CB < n := by
    linarith [(le_max_left (max CB 0 + 1) _).trans_lt hn, le_max_left CB 0]
  have h2ε : 2 / εB < n := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn
  have hγ_ε : 2 * Real.sqrt γ / εB < n := by
    linarith [((le_max_right (2 / εB) _).trans (le_max_right _ _)).trans_lt hn]
  obtain ⟨z, hz_mem, hz_gt⟩ := hnot (1 / ((n : ℝ) + 1)) (by positivity) n
  obtain ⟨hz_dist, hz_im⟩ := mem_upperHalfNhd_iff.mp hz_mem
  have hα_gt : (n : ℝ) ^ 2 < alphaDiag γ A B z :=
    (pow_lt_pow_left₀ (hz_gt.trans_le (norm_stieltjesM_le_sqrt_alphaDiag hγ.le hz_im))
      hn_pos.le (by decide)).trans_eq (Real.sq_sqrt (alphaDiag_pos hγ.le hz_im).le)
  let J : ℂ := ∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * stieltjesM γ A B z) ∂A
  have hprod_lt : alphaDiag γ A B z * (γ * ‖J‖ ^ 2) < 1 :=
    (mul_le_mul_of_nonneg_left (gamma_mul_norm_integral_sq_le_betaDiag (A := A) (B := B)
      hγ.le hz_im) (alphaDiag_pos hγ.le hz_im).le).trans_lt
      (alphaDiag_mul_betaDiag_lt_one hγ.le hz_im)
  have hJ_sq : ((n : ℝ) * (γ * ‖J‖)) ^ 2 ≤ Real.sqrt γ ^ 2 := by
    rw [Real.sq_sqrt hγ.le]
    have h1 : (n : ℝ) ^ 2 * (γ * ‖J‖ ^ 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hα_gt.le (by positivity)).trans hprod_lt.le
    calc ((n : ℝ) * (γ * ‖J‖)) ^ 2 = γ * ((n : ℝ) ^ 2 * (γ * ‖J‖ ^ 2)) := by ring
      _ ≤ γ := by nlinarith [hγ.le]
  have hJ_le : γ * ‖J‖ ≤ εB / 2 :=
    ((le_div_iff₀' hn_pos).mpr (le_of_sq_le_sq hJ_sq (Real.sqrt_nonneg γ))).trans
      ((div_le_div_iff₀ hn_pos two_pos).mpr (by linarith [(div_lt_iff₀ hεB).mp hγ_ε]))
  have hz_le : ‖z - (x : ℂ)‖ ≤ εB / 2 := hz_dist.trans
    ((div_le_div_iff₀ (by positivity) two_pos).mpr (by linarith [(div_lt_iff₀ hεB).mp h2ε]))
  have hw_mem : shiftedArg γ A B z ∈ upperHalfNhd x εB := by
    refine mem_upperHalfNhd_iff.mpr ⟨?_, im_shiftedArg_pos hγ.le hz_im⟩
    rw [show shiftedArg γ A B z - (x : ℂ) = z - x - γ * J by rw [shiftedArg_apply]; ring]
    exact (norm_sub_le _ _).trans
      (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hγ]; linarith)
  linarith [show ‖stieltjesM γ A B z‖ ≤ CB from
    (stieltjesM_master_eq (A := A) (B := B) hγ.le hz_im) ▸ hCB _ hw_mem]

/-- Local boundedness of `alphaDiag` on an upper-half-plane neighborhood of any point in
`nonsigSet B` when `A ≠ Measure.dirac 0`. -/
theorem exists_bounded_alphaDiag_on_upperHalfNhd {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ) (hA0 : A ≠ Measure.dirac 0)
    {x : ℝ} (hx : x ∈ nonsigSet B) :
    ∃ ε > 0, ∃ C : ℝ, ∀ z ∈ upperHalfNhd x ε, alphaDiag γ A B z ≤ C := by
  obtain ⟨ε, hε, C₀, hC₀⟩ := exists_bounded_stieltjesM_on_upperHalfNhd (A := A) hγ hx
  obtain ⟨δ, hδ, hAS⟩ := exists_annulus_measureReal_pos_of_ne_dirac_zero hA0
  let M := max C₀ 0; let S : Set ℝ := {u : ℝ | δ ≤ |u| ∧ |u| ≤ δ⁻¹}
  have hmS : MeasurableSet S :=
    (measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  let c := γ * (A.real S * (δ ^ 2 / (1 + δ⁻¹ * M) ^ 2)); have hc : 0 < c := by positivity
  refine ⟨ε, hε, c⁻¹, fun z hz ↦ ?_⟩; obtain ⟨-, hz_im⟩ := mem_upperHalfNhd_iff.mp hz
  have hm_le : ‖stieltjesM γ A B z‖ ≤ M := (hC₀ z hz).trans (le_max_left C₀ 0)
  have hm_im : (stieltjesM γ A B z).im ≠ 0 := (im_stieltjesM_pos hγ.le hz_im).ne'
  have hint := integrable_sq_div_norm_sq_one_add (A := A) hm_im
  have hconst_le : ∫ _ in S, (δ ^ 2 / (1 + δ⁻¹ * M) ^ 2) ∂A ≤
      ∫ u in S, u ^ 2 / ‖1 + (u : ℂ) * stieltjesM γ A B z‖ ^ 2 ∂A := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top A _)) hint.integrableOn
      hmS fun u hu ↦ ?_
    have hden_pos := norm_pos_iff.mpr (one_add_ofReal_mul_ne_zero hm_im u)
    have hden_le : ‖1 + (u : ℂ) * stieltjesM γ A B z‖ ≤ 1 + δ⁻¹ * M :=
      (norm_add_le _ _).trans (by
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact add_le_add_right (mul_le_mul hu.2 hm_le (norm_nonneg _) (by positivity)) 1)
    exact (div_le_div_of_nonneg_left (sq_nonneg δ) (sq_pos_of_pos hden_pos)
      (pow_le_pow_left₀ hden_pos.le hden_le 2)).trans (div_le_div_of_nonneg_right
        ((pow_le_pow_left₀ hδ.le hu.1 2).trans_eq (sq_abs u)) (sq_nonneg _))
  rw [setIntegral_const, smul_eq_mul] at hconst_le
  have hβ_ge : c ≤ betaDiag γ A B z := by
    rw [betaDiag_apply]
    exact mul_le_mul_of_nonneg_left
      (hconst_le.trans (setIntegral_le_integral hint (ae_of_all _ fun _ ↦ by positivity))) hγ.le
  rw [← one_div]; exact (le_div_iff₀ hc).mpr ((mul_le_mul_of_nonneg_left hβ_ge
    (alphaDiag_pos hγ.le hz_im).le).trans (alphaDiag_mul_betaDiag_lt_one hγ.le hz_im).le)

private theorem half_div_sq_le_alphaDiag {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 ≤ γ) {R : ℝ}
    (hB : 1 / 2 ≤ B.real (Icc (-R) R)) {z : ℂ} (hz : 0 < z.im) :
    (1 / 2) / (R + ‖shiftedArg γ A B z‖) ^ 2 ≤ alphaDiag γ A B z := by
  set w := shiftedArg γ A B z
  have hw : w.im ≠ 0 := (im_shiftedArg_pos (A := A) (B := B) hγ hz).ne'
  have hint := integrable_inv_norm_sub_sq (B := B) hw
  have hconst_le : ∫ _ in Icc (-R) R, ((R + ‖w‖) ^ 2)⁻¹ ∂B ≤
      ∫ τ in Icc (-R) R, (‖(τ : ℂ) - w‖ ^ 2)⁻¹ ∂B := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top B _)) hint.integrableOn
      measurableSet_Icc fun τ hτ ↦ ?_
    have hτ_ne : ‖(τ : ℂ) - w‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦
      hw (by simpa using (congrArg Complex.im h).symm)
    have hle : ‖(τ : ℂ) - w‖ ≤ R + ‖w‖ := (norm_sub_le _ _).trans (by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact add_le_add_left (abs_le.mpr hτ) _)
    exact inv_anti₀ (sq_pos_of_ne_zero hτ_ne) (pow_le_pow_left₀ (norm_nonneg _) hle 2)
  rw [setIntegral_const, smul_eq_mul] at hconst_le; rw [div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_right hB (by positivity)).trans (hconst_le.trans ?_)
  rw [alphaDiag_apply]; exact setIntegral_le_integral hint (ae_of_all _ fun _ ↦ by positivity)

private theorem norm_shiftedArg_sub_le_of_norm_stieltjesM_le {γ K : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 ≤ γ) (hK : 0 < K)
    (htail : γ * A.real {u : ℝ | K < |u|} ≤ (1 / 4) ^ 2) {z : ℂ} (hz : 0 < z.im)
    (hm_norm : ‖stieltjesM γ A B z‖ ≤ 1 / (2 * K)) :
    ‖shiftedArg γ A B z - z‖ ≤ 2 * γ * K + (1 / 4) * Real.sqrt (betaDiag γ A B z) := by
  let m := stieltjesM γ A B z; have hm : m.im ≠ 0 := (im_stieltjesM_pos hγ hz).ne'
  let S₁ : Set ℝ := {u : ℝ | |u| ≤ K}; let S₂ : Set ℝ := {u : ℝ | K < |u|}
  have hmS₁ : MeasurableSet S₁ := measurableSet_le continuous_abs.measurable measurable_const
  have hcompl : S₂ = S₁ᶜ := by ext u; simp [S₁, S₂, not_le]
  have hint_norm := (integrable_div_one_add (A := A) hm).norm
  have hbound_S₁ : ∫ u in S₁, ‖(u : ℂ) / (1 + (u : ℂ) * m)‖ ∂A ≤ 2 * K := by
    have hle : ∫ u in S₁, ‖(u : ℂ) / (1 + (u : ℂ) * m)‖ ∂A ≤ ∫ _ in S₁, (2 * K) ∂A := by
      refine setIntegral_mono_on hint_norm.integrableOn
        (integrableOn_const (hs := measure_ne_top A _)) hmS₁ fun u hu ↦ ?_
      have h1 : ‖(u : ℂ) * m‖ ≤ 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul hu hm_norm (norm_nonneg _) hK.le).trans_eq (by field_simp [hK.ne'])
      have h2 : 1 / 2 ≤ ‖1 + (u : ℂ) * m‖ := by
        have hsub := norm_sub_norm_le (1 : ℂ) (-(u : ℂ) * m)
        simp only [sub_neg_eq_add, neg_mul, norm_neg, norm_one] at hsub; linarith
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (by linarith)]
      nlinarith [show |u| ≤ K from hu]
    rw [setIntegral_const, smul_eq_mul] at hle
    nlinarith [(measureReal_mono (subset_univ S₁)).trans_eq (probReal_univ (μ := A))]
  have hbound_S₂ : γ * ∫ u in S₂, ‖(u : ℂ) / (1 + (u : ℂ) * m)‖ ∂A ≤
      (1 / 4) * Real.sqrt (betaDiag γ A B z) := by
    let f : ℝ → ℝ := S₂.indicator (fun _ ↦ (1 : ℝ))
    let g (u : ℝ) : ℝ := ‖(u : ℂ) / (1 + (u : ℂ) * m)‖
    have hmS₂ : MeasurableSet S₂ := hcompl ▸ hmS₁.compl
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      (MemLp.of_bound (f := f) (measurable_const.indicator hmS₂).aestronglyMeasurable 1
        (ae_of_all _ fun u ↦ by dsimp [f]; by_cases hu : u ∈ S₂ <;> simp [hu]))
      (MemLp.of_bound hint_norm.aestronglyMeasurable |m.im|⁻¹ (ae_of_all _ fun u ↦ by
        simpa [Real.norm_eq_abs] using norm_div_one_add_le hm u))
    rw [show ∫ u : ℝ, f u ^ 2 ∂A = A.real S₂ by
          rw [show (fun u ↦ f u ^ 2) = f from funext fun u ↦ by
              dsimp [f]; by_cases hu : u ∈ S₂ <;> simp [hu],
            integral_indicator_const (1 : ℝ) hmS₂, smul_eq_mul, mul_one],
        show ∫ u : ℝ, g u ^ 2 ∂A = ∫ u : ℝ, u ^ 2 / ‖1 + (u : ℂ) * m‖ ^ 2 ∂A from
          integral_congr_ae (ae_of_all _ fun u ↦ by
            dsimp [g]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]),
        show ∫ u : ℝ, f u * g u ∂A = ∫ u in S₂, g u ∂A by
          rw [← integral_indicator hmS₂]
          exact integral_congr_ae (ae_of_all _ fun u ↦ by
            dsimp [f]; by_cases hu : u ∈ S₂ <;> simp [hu])] at hcs
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (betaDiag_nonneg hγ)]
    exact ((mul_le_mul_of_nonneg_left hcs (sq_nonneg γ)).trans_eq
      (by rw [betaDiag_apply]; ring)).trans
      (mul_le_mul_of_nonneg_right htail (betaDiag_nonneg hγ))
  have h1 : γ * ‖∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * m) ∂A‖ ≤
      γ * ((∫ u in S₁, ‖(u : ℂ) / (1 + (u : ℂ) * m)‖ ∂A) +
        ∫ u in S₂, ‖(u : ℂ) / (1 + (u : ℂ) * m)‖ ∂A) := by
    rw [hcompl, integral_add_compl hmS₁ hint_norm]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hγ
  rw [shiftedArg_apply, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hγ]; nlinarith

/-- Local boundedness of `betaDiag` on an upper-half-plane neighborhood under finite second
moment of `A`. -/
theorem exists_bounded_betaDiag_on_upperHalfNhd {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ)
    (hA2 : Integrable (fun u : ℝ ↦ u ^ 2) A) (x : ℝ) :
    ∃ ε > 0, ∃ C : ℝ, ∀ z ∈ upperHalfNhd x ε, betaDiag γ A B z ≤ C := by
  obtain ⟨R, hR, hBR⟩ := exists_compact_Icc_measureReal_ge_half B
  let M₂ := max (∫ u : ℝ, u ^ 2 ∂A) 0; let K := Real.sqrt (16 * γ * M₂) + 1
  have hK : 0 < K := by positivity
  have htail : γ * A.real {u : ℝ | K < |u|} ≤ (1 / 4) ^ 2 := by
    have hK_sq : 16 * γ * M₂ ≤ K ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (by dsimp [K]; linarith : Real.sqrt (16 * γ * M₂) ≤ K) 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    calc γ * A.real {u : ℝ | K < |u|}
        ≤ γ * ((∫ u : ℝ, u ^ 2 ∂A) / K ^ 2) :=
          mul_le_mul_of_nonneg_left (measureReal_abs_gt_le_integral_sq_div hA2 hK) hγ.le
      _ ≤ γ * (M₂ / K ^ 2) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg K)) hγ.le
      _ ≤ (1 / 4) ^ 2 := by rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hK)]; nlinarith
  let W_max := 4 * γ * K + R + 2 * (|x| + 1)
  refine ⟨1, zero_lt_one, max ((2 * K) ^ 2) (2 * (R + W_max) ^ 2), fun z hz ↦ ?_⟩
  obtain ⟨hz_dist, hz_im⟩ := mem_upperHalfNhd_iff.mp hz
  by_cases hsmall : betaDiag γ A B z ≤ (2 * K) ^ 2; · exact hsmall.trans (le_max_left _ _)
  · push Not at hsmall
    have hα_lt : alphaDiag γ A B z ≤ (1 / (2 * K)) ^ 2 := by
      rw [one_div_pow, le_div_iff₀ (sq_pos_of_pos (by positivity : 0 < 2 * K))]
      exact (mul_le_mul_of_nonneg_left hsmall.le (alphaDiag_pos hγ.le hz_im).le).trans
        (alphaDiag_mul_betaDiag_lt_one hγ.le hz_im).le
    have hm_norm : ‖stieltjesM γ A B z‖ ≤ 1 / (2 * K) :=
      (norm_stieltjesM_le_sqrt_alphaDiag hγ.le hz_im).trans
        ((Real.sqrt_le_sqrt hα_lt).trans_eq (Real.sqrt_sq (by positivity)))
    set w := shiftedArg γ A B z
    have hβ_le_w : betaDiag γ A B z ≤ 2 * (R + ‖w‖) ^ 2 := by
      have hprod := (mul_le_mul_of_nonneg_right
        (half_div_sq_le_alphaDiag (A := A) hγ.le hBR hz_im)
        (betaDiag_nonneg hγ.le)).trans (alphaDiag_mul_betaDiag_lt_one hγ.le hz_im).le
      rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos (by positivity : 0 < R + ‖w‖))] at hprod
      linarith
    have hsqrt_β : Real.sqrt (betaDiag γ A B z) ≤ 2 * (R + ‖w‖) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (R + ‖w‖)]⟩
    have hwz := norm_shiftedArg_sub_le_of_norm_stieltjesM_le (B := B) hγ.le hK htail hz_im hm_norm
    have hz_norm : ‖z‖ ≤ |x| + 1 := by
      have h1 := norm_le_insert' z (x : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h1; linarith
    have hw_norm : ‖w‖ ≤ W_max := by
      have hw_tri := norm_le_insert' w z; dsimp only [w, W_max] at hwz hw_tri hsqrt_β ⊢; linarith
    exact (hβ_le_w.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by norm_num))).trans (le_max_right _ _)

/-! ### Uniqueness of subsequential boundary limits on `nonsigSet B` -/

private theorem norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_re (a b : ℂ) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (conj a * b).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, sub_re, sub_im, mul_re, conj_re, conj_im]; ring

private theorem lintegral_diff_sq_le {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ) {z₁ z₂ : ℂ}
    (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal
        (‖(p.2 : ℂ) / ((1 + (p.2 : ℂ) * stieltjesM γ A B z₂) *
            ((p.1 : ℂ) - shiftedArg γ A B z₂)) -
          (p.2 : ℂ) / ((1 + (p.2 : ℂ) * conj (stieltjesM γ A B z₁)) *
            ((p.1 : ℂ) - conj (shiftedArg γ A B z₁)))‖ ^ 2) ∂(B.prod A) ≤
      ENNReal.ofReal (2 * ‖1 - alphaAux γ A B z₁ z₂ * betaAux γ A B z₁ z₂‖ / γ) := by
  let m₁ := stieltjesM γ A B z₁; let m₂ := stieltjesM γ A B z₂
  let w₁ := shiftedArg γ A B z₁; let w₂ := shiftedArg γ A B z₂
  have hcm₁ : (conj m₁).im ≠ 0 := by
    rw [conj_im]; exact neg_ne_zero.mpr (im_stieltjesM_pos hγ.le hz₁).ne'
  have hm₂ : m₂.im ≠ 0 := (im_stieltjesM_pos hγ.le hz₂).ne'
  have hw₁ : w₁.im ≠ 0 := (im_shiftedArg_pos hγ.le hz₁).ne'
  have hw₂ : w₂.im ≠ 0 := (im_shiftedArg_pos hγ.le hz₂).ne'
  let g₁ (τ : ℝ) : ℂ := ((τ : ℂ) - conj w₁)⁻¹; let g₂ (τ : ℝ) : ℂ := ((τ : ℂ) - w₂)⁻¹
  let h₁ (u : ℝ) : ℂ := (u : ℂ) / (1 + (u : ℂ) * conj m₁)
  let h₂ (u : ℝ) : ℂ := (u : ℂ) / (1 + (u : ℂ) * m₂)
  let f₁ (p : ℝ × ℝ) : ℂ := g₁ p.1 * h₁ p.2; let f₂ (p : ℝ × ℝ) : ℂ := g₂ p.1 * h₂ p.2
  have hint_pair : ∀ {g h : ℝ → ℂ} {z : ℂ}, 0 < z.im →
      (∀ τ, ‖g τ‖ ^ 2 = (‖(τ : ℂ) - shiftedArg γ A B z‖ ^ 2)⁻¹) →
      (∀ u, ‖h u‖ ^ 2 = u ^ 2 / ‖1 + (u : ℂ) * stieltjesM γ A B z‖ ^ 2) →
      Integrable (fun p : ℝ × ℝ ↦ ‖g p.1 * h p.2‖ ^ 2) (B.prod A) ∧
        γ * ∫ p : ℝ × ℝ, ‖g p.1 * h p.2‖ ^ 2 ∂(B.prod A) =
          alphaDiag γ A B z * betaDiag γ A B z := fun {g h z} hz hg hh ↦ by
    have hgi := (integrable_inv_norm_sub_sq (B := B)
      (im_shiftedArg_pos hγ.le hz).ne').congr (ae_of_all _ fun τ ↦ (hg τ).symm)
    have hhi := (integrable_sq_div_norm_sq_one_add (A := A)
      (im_stieltjesM_pos hγ.le hz).ne').congr (ae_of_all _ fun u ↦ (hh u).symm)
    refine ⟨(hgi.mul_prod hhi).congr (ae_of_all _ fun p ↦ by dsimp; rw [norm_mul, mul_pow]), ?_⟩
    rw [show (fun p : ℝ × ℝ ↦ ‖g p.1 * h p.2‖ ^ 2) = fun p ↦ ‖g p.1‖ ^ 2 * ‖h p.2‖ ^ 2 from
        funext fun p ↦ by rw [norm_mul, mul_pow],
      integral_prod_mul (L := ℝ) (fun τ ↦ ‖g τ‖ ^ 2) (fun u ↦ ‖h u‖ ^ 2),
      integral_congr_ae (ae_of_all _ hg), ← alphaDiag_apply,
      integral_congr_ae (ae_of_all _ hh), mul_left_comm, ← betaDiag_apply]
  obtain ⟨hf₁', hint_f₁⟩ := hint_pair (g := g₁) (h := h₁) hz₁
    (fun τ ↦ by dsimp [g₁]; rw [norm_inv, show (τ : ℂ) - conj w₁ = conj ((τ : ℂ) - w₁) by simp,
      RCLike.norm_conj, inv_pow])
    (fun u ↦ by dsimp [h₁]; rw [norm_div, show 1 + (u : ℂ) * conj m₁ = conj (1 + (u : ℂ) * m₁)
      by simp, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs])
  obtain ⟨hf₂', hint_f₂⟩ := hint_pair (g := g₂) (h := h₂) hz₂
    (fun τ ↦ by dsimp [g₂]; rw [norm_inv, inv_pow])
    (fun u ↦ by dsimp [h₂]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs])
  have hf₁ : Integrable (fun p : ℝ × ℝ ↦ ‖f₁ p‖ ^ 2) (B.prod A) := hf₁'
  have hf₂ : Integrable (fun p : ℝ × ℝ ↦ ‖f₂ p‖ ^ 2) (B.prod A) := hf₂'
  have hcg_eq : ∀ τ : ℝ, conj (g₁ τ) * g₂ τ = (((τ : ℂ) - w₁) * ((τ : ℂ) - w₂))⁻¹ := fun τ ↦ by
    dsimp [g₁, g₂]; rw [map_inv₀, show conj ((τ : ℂ) - conj w₁) = (τ : ℂ) - w₁ by simp, ← mul_inv]
  have hcg_int : Integrable (fun τ : ℝ ↦ conj (g₁ τ) * g₂ τ) B := by
    have hcont : Continuous (fun τ : ℝ ↦ (((τ : ℂ) - w₁) * ((τ : ℂ) - w₂))⁻¹) :=
      ((Complex.continuous_ofReal.sub continuous_const).mul
        (Complex.continuous_ofReal.sub continuous_const)).inv₀ fun τ ↦ mul_ne_zero
        (fun h ↦ hw₁ (by simpa using (congrArg Complex.im h).symm))
        (fun h ↦ hw₂ (by simpa using (congrArg Complex.im h).symm))
    refine (Integrable.of_bound hcont.aestronglyMeasurable (|w₁.im|⁻¹ * |w₂.im|⁻¹)
      (ae_of_all _ fun τ ↦ ?_)).congr (ae_of_all _ fun τ ↦ (hcg_eq τ).symm)
    have hb₁ := Complex.norm_resolvent_real_le w₁ τ hw₁
    have hb₂ := Complex.norm_resolvent_real_le w₂ τ hw₂
    simp only [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap] at hb₁ hb₂
    rw [mul_inv, norm_mul]; exact mul_le_mul hb₁ hb₂ (norm_nonneg _) (by positivity)
  have hch_int : Integrable (fun u : ℝ ↦ conj (h₁ u) * h₂ u) A :=
    Integrable.of_bound ((Complex.continuous_conj.comp (continuous_div_one_add hcm₁)).mul
      (continuous_div_one_add hm₂)).aestronglyMeasurable (|(conj m₁).im|⁻¹ * |m₂.im|⁻¹)
      (ae_of_all _ fun u ↦ by
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul (norm_div_one_add_le hcm₁ u) (norm_div_one_add_le hm₂ u)
          (norm_nonneg _) (by positivity))
  have hcf_int : Integrable (fun p : ℝ × ℝ ↦ conj (f₁ p) * f₂ p) (B.prod A) :=
    (hcg_int.mul_prod hch_int).congr (ae_of_all _ fun p ↦ by dsimp [f₁, f₂]; rw [map_mul]; ring)
  have hre_int : Integrable (fun p : ℝ × ℝ ↦ (conj (f₁ p) * f₂ p).re) (B.prod A) := by
    simpa [RCLike.re_eq_complex_re] using hcf_int.re
  have hint_cross : γ * ∫ p : ℝ × ℝ, (conj (f₁ p) * f₂ p).re ∂(B.prod A) =
      (alphaAux γ A B z₁ z₂ * betaAux γ A B z₁ z₂).re := by
    have hre : ∫ p : ℝ × ℝ, (conj (f₁ p) * f₂ p).re ∂(B.prod A) =
        (∫ p : ℝ × ℝ, conj (f₁ p) * f₂ p ∂(B.prod A)).re := by
      simpa [RCLike.re_eq_complex_re] using integral_re hcf_int
    have hp : ∫ p : ℝ × ℝ, conj (f₁ p) * f₂ p ∂(B.prod A) =
        (∫ τ : ℝ, conj (g₁ τ) * g₂ τ ∂B) * ∫ u : ℝ, conj (h₁ u) * h₂ u ∂A := by
      rw [show (fun p : ℝ × ℝ ↦ conj (f₁ p) * f₂ p) =
          fun p ↦ (conj (g₁ p.1) * g₂ p.1) * (conj (h₁ p.2) * h₂ p.2) from
        funext fun p ↦ by dsimp [f₁, f₂]; rw [map_mul]; ring]
      exact integral_prod_mul (μ := B) (ν := A) (L := ℂ)
        (fun τ ↦ conj (g₁ τ) * g₂ τ) (fun u ↦ conj (h₁ u) * h₂ u)
    have hh : (γ : ℂ) * ∫ u : ℝ, conj (h₁ u) * h₂ u ∂A = betaAux γ A B z₁ z₂ := by
      rw [betaAux_apply]; congr 1; exact integral_congr_ae (ae_of_all _ fun u ↦ by
        dsimp [h₁, h₂, m₁, m₂]; simp [div_mul_div_comm, sq])
    rw [hre, hp, integral_congr_ae (ae_of_all _ hcg_eq), ← alphaAux_apply,
      ← Complex.re_ofReal_mul, ← mul_assoc, mul_comm (γ : ℂ) _, mul_assoc, hh]
  let D (p : ℝ × ℝ) : ℝ := ‖f₂ p - f₁ p‖ ^ 2
  have htarget_pw : ∀ p : ℝ × ℝ,
      D p = (‖f₁ p‖ ^ 2 + ‖f₂ p‖ ^ 2) - 2 * (conj (f₁ p) * f₂ p).re := fun p ↦ by
    dsimp [D]; rw [norm_sub_rev, norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_re]
  have hD_eq : ∀ p : ℝ × ℝ,
      ‖(p.2 : ℂ) / ((1 + (p.2 : ℂ) * m₂) * ((p.1 : ℂ) - w₂)) -
        (p.2 : ℂ) / ((1 + (p.2 : ℂ) * conj m₁) * ((p.1 : ℂ) - conj w₁))‖ ^ 2 = D p := fun p ↦ by
    dsimp [D, f₁, f₂, g₁, g₂, h₁, h₂]; congr 1
    rw [show (p.2 : ℂ) / ((1 + (p.2 : ℂ) * m₂) * ((p.1 : ℂ) - w₂)) =
        ((p.1 : ℂ) - w₂)⁻¹ * ((p.2 : ℂ) / (1 + (p.2 : ℂ) * m₂)) by
          rw [div_eq_mul_inv, mul_inv]; ring,
      show (p.2 : ℂ) / ((1 + (p.2 : ℂ) * conj m₁) * ((p.1 : ℂ) - conj w₁)) =
        ((p.1 : ℂ) - conj w₁)⁻¹ * ((p.2 : ℂ) / (1 + (p.2 : ℂ) * conj m₁)) by
          rw [div_eq_mul_inv, mul_inv]; ring]
  have hD_int : Integrable D (B.prod A) :=
    ((hf₁.add hf₂).sub (hre_int.const_mul 2)).congr (ae_of_all _ fun p ↦ (htarget_pw p).symm)
  rw [lintegral_congr (fun p ↦ by rw [hD_eq p]),
    ← ofReal_integral_eq_lintegral_ofReal hD_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀' hγ).mpr ?_)
  have hint_eq : ∫ p, D p ∂(B.prod A) = (∫ p, ‖f₁ p‖ ^ 2 ∂(B.prod A) +
      ∫ p, ‖f₂ p‖ ^ 2 ∂(B.prod A)) - 2 * ∫ p, (conj (f₁ p) * f₂ p).re ∂(B.prod A) := by
    rw [integral_congr_ae (ae_of_all _ htarget_pw),
      integral_sub (f := fun p ↦ ‖f₁ p‖ ^ 2 + ‖f₂ p‖ ^ 2)
        (g := fun p ↦ 2 * (conj (f₁ p) * f₂ p).re) (hf₁.add hf₂) (hre_int.const_mul 2),
      integral_add (f := fun p ↦ ‖f₁ p‖ ^ 2) (g := fun p ↦ ‖f₂ p‖ ^ 2) hf₁ hf₂,
      integral_const_mul]
  rw [hint_eq, mul_sub, mul_add, hint_f₁, hint_f₂, ← mul_assoc, mul_comm γ 2, mul_assoc,
    hint_cross]
  linarith [alphaDiag_mul_betaDiag_lt_one (A := A) (B := B) hγ.le hz₁,
    alphaDiag_mul_betaDiag_lt_one (A := A) (B := B) hγ.le hz₂,
    show 1 - (alphaAux γ A B z₁ z₂ * betaAux γ A B z₁ z₂).re ≤
      ‖1 - alphaAux γ A B z₁ z₂ * betaAux γ A B z₁ z₂‖ from by
    simpa using Complex.re_le_norm (1 - alphaAux γ A B z₁ z₂ * betaAux γ A B z₁ z₂)]

private theorem lintegral_limiting_kernel_pos {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hA0 : A ≠ Measure.dirac 0)
    (hB_nd : ∀ a : ℝ, B ≠ Measure.dirac a) {m₁ m₂ w₁ w₂ : ℂ} (hm_ne : conj m₁ - m₂ ≠ 0)
    {M K : ℝ} (hM : 0 ≤ M) (hK : 0 < K) :
    0 < ∫⁻ p : ℝ × ℝ, ENNReal.ofReal
      (‖(p.2 : ℂ) * ((1 + (p.2 : ℂ) * conj m₁) * ((p.1 : ℂ) - w₁) -
          (1 + (p.2 : ℂ) * m₂) * ((p.1 : ℂ) - w₂))‖ ^ 2 /
        ((1 + M * |p.2|) ^ 4 * (2 * p.1 ^ 2 + 2 * K ^ 2) ^ 2)) ∂(B.prod A) := by
  let num (p : ℝ × ℝ) : ℂ := (p.2 : ℂ) *
    ((1 + (p.2 : ℂ) * conj m₁) * ((p.1 : ℂ) - w₁) - (1 + (p.2 : ℂ) * m₂) * ((p.1 : ℂ) - w₂))
  let den (p : ℝ × ℝ) : ℝ := (1 + M * |p.2|) ^ 4 * (2 * p.1 ^ 2 + 2 * K ^ 2) ^ 2
  let F (p : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (‖num p‖ ^ 2 / den p)
  have hden_pos : ∀ p : ℝ × ℝ, 0 < den p := fun p ↦
    mul_pos (pow_pos (by positivity) 4) (pow_pos (by positivity) 2)
  have hF_meas : Measurable F := ENNReal.measurable_ofReal.comp
    (((continuous_norm.comp (by fun_prop : Continuous num)).pow 2).div
      (by fun_prop : Continuous den) fun p ↦ (hden_pos p).ne').measurable
  rw [lintegral_prod_symm' F hF_meas, lintegral_pos_iff_support hF_meas.lintegral_prod_left]
  refine (measure_compl_singleton_pos_of_ne_dirac hA0).trans_le (measure_mono fun u hu ↦ ?_)
  have hFu_meas : Measurable (fun τ : ℝ ↦ F (τ, u)) :=
    hF_meas.comp (measurable_id.prodMk measurable_const)
  rw [Function.mem_support, ← pos_iff_ne_zero, lintegral_pos_iff_support hFu_meas]
  let P : ℂ := (u : ℂ) ^ 2 * (conj m₁ - m₂)
  let Q : ℂ := (u : ℂ) * ((w₂ - w₁) + (u : ℂ) * (m₂ * w₂ - conj m₁ * w₁))
  have hP_ne : P ≠ 0 := mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hu)) hm_ne
  have hnum_eq : ∀ τ : ℝ, num (τ, u) = P * (τ : ℂ) + Q := fun τ ↦ by dsimp [num, P, Q]; ring
  by_cases hroot : ∃ τ₀ : ℝ, P * (τ₀ : ℂ) + Q = 0
  · obtain ⟨τ₀, hτ₀⟩ := hroot
    refine (measure_compl_singleton_pos_of_ne_dirac (hB_nd τ₀)).trans_le
      (measure_mono fun τ hτ ↦ ?_)
    rw [Function.mem_support, ← pos_iff_ne_zero]
    have hn_ne : num (τ, u) ≠ 0 := fun h0 ↦ hτ (Complex.ofReal_injective (sub_eq_zero.mp
      ((mul_eq_zero.mp (by linear_combination (hnum_eq τ).symm.trans h0 - hτ₀ :
        P * ((τ : ℂ) - (τ₀ : ℂ)) = 0)).resolve_left hP_ne)))
    exact ENNReal.ofReal_pos.mpr
      (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hn_ne)) (hden_pos (τ, u)))
  · push Not at hroot
    rw [show Function.support (fun τ : ℝ ↦ F (τ, u)) = univ by
      ext τ; simp only [Function.mem_support, mem_univ, iff_true, ← pos_iff_ne_zero]
      exact ENNReal.ofReal_pos.mpr (div_pos (sq_pos_of_pos (norm_pos_iff.mpr
        (by rw [hnum_eq τ]; exact hroot τ))) (hden_pos (τ, u))), measure_univ]
    exact zero_lt_one

/-- Uniqueness of subsequential boundary limits of `stieltjesM` at any point of `nonsigSet B`. -/
theorem eq_of_tendsto_stieltjesM_of_mem_nonsigSet {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ) (hA0 : A ≠ Measure.dirac 0)
    (hB_nd : ∀ a : ℝ, B ≠ Measure.dirac a) (hA2 : Integrable (fun u : ℝ ↦ u ^ 2) A)
    {x : ℝ} (hx : x ∈ nonsigSet B) {z₁ z₂ : ℕ → ℂ}
    (hz₁_im : ∀ n, 0 < (z₁ n).im) (hz₂_im : ∀ n, 0 < (z₂ n).im)
    (hz₁ : Tendsto z₁ atTop (𝓝 (x : ℂ))) (hz₂ : Tendsto z₂ atTop (𝓝 (x : ℂ)))
    {m₁ m₂ : ℂ} (hm₁ : Tendsto (fun n ↦ stieltjesM γ A B (z₁ n)) atTop (𝓝 m₁))
    (hm₂ : Tendsto (fun n ↦ stieltjesM γ A B (z₂ n)) atTop (𝓝 m₂)) :
    m₁ = m₂ := by
  by_contra hne
  have hconj_ne : conj m₁ - m₂ ≠ 0 := fun h0 ↦ by
    have heq := sub_eq_zero.mp h0; have hc := congrArg Complex.im heq
    have hm₁_im := ge_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp hm₁)
      (Eventually.of_forall fun n ↦ (im_stieltjesM_pos hγ.le (hz₁_im n)).le)
    have hm₂_im := ge_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp hm₂)
      (Eventually.of_forall fun n ↦ (im_stieltjesM_pos hγ.le (hz₂_im n)).le)
    simp only [conj_im] at hc
    exact hne (Complex.ext (by simpa using congrArg Complex.re heq) (by linarith))
  obtain ⟨ε₁, hε₁, CM, hCM⟩ := exists_bounded_stieltjesM_on_upperHalfNhd (A := A) hγ hx
  obtain ⟨ε₂, hε₂, Cα₀, hCα₀⟩ := exists_bounded_alphaDiag_on_upperHalfNhd hγ hA0 hx
  obtain ⟨ε₃, hε₃, Cβ₀, hCβ₀⟩ := exists_bounded_betaDiag_on_upperHalfNhd (B := B) hγ hA2 x
  let ε := min ε₁ (min ε₂ ε₃); have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ hε₃)
  let M := max CM 0; have hM : 0 ≤ M := le_max_right CM 0
  let Cα := max Cα₀ 1; have hCα : 0 < Cα := lt_of_lt_of_le zero_lt_one (le_max_right Cα₀ 1)
  let Cβ := max Cβ₀ 1
  have hev_z : ∀ {z : ℕ → ℂ}, (∀ n, 0 < (z n).im) → Tendsto z atTop (𝓝 (x : ℂ)) →
      ∀ᶠ n in atTop, z n ∈ upperHalfNhd x ε := fun hzim hzt ↦ by
    filter_upwards [Metric.tendsto_nhds.mp hzt ε hε] with n hn
    rw [dist_eq_norm] at hn; exact mem_upperHalfNhd_iff.mpr ⟨hn.le, hzim n⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((hev_z hz₁_im hz₁).and (hev_z hz₂_im hz₂))
  let z₁' (k : ℕ) := z₁ (k + N₀); let z₂' (k : ℕ) := z₂ (k + N₀)
  have hz₁'_mem : ∀ k, z₁' k ∈ upperHalfNhd x ε := fun k ↦ (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).1
  have hz₂'_mem : ∀ k, z₂' k ∈ upperHalfNhd x ε := fun k ↦ (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).2
  have hz₁'_im : ∀ k, 0 < (z₁' k).im := fun k ↦ (mem_upperHalfNhd_iff.mp (hz₁'_mem k)).2
  have hz₂'_im : ∀ k, 0 < (z₂' k).im := fun k ↦ (mem_upperHalfNhd_iff.mp (hz₂'_mem k)).2
  have hz₁'_t := (tendsto_add_atTop_iff_nat N₀).mpr hz₁
  have hz₂'_t := (tendsto_add_atTop_iff_nat N₀).mpr hz₂
  have hm₁'_t := (tendsto_add_atTop_iff_nat N₀).mpr hm₁
  have hm₂'_t := (tendsto_add_atTop_iff_nat N₀).mpr hm₂
  have hα_le : ∀ k, ‖alphaAux γ A B (z₁' k) (z₂' k)‖ ≤ Cα := fun k ↦ by
    have hsub := (min_le_right ε₁ (min ε₂ ε₃)).trans (min_le_left ε₂ ε₃)
    have h1 := (hCα₀ _ (upperHalfNhd_mono hsub (hz₁'_mem k))).trans (le_max_left Cα₀ 1)
    have h2 := (hCα₀ _ (upperHalfNhd_mono hsub (hz₂'_mem k))).trans (le_max_left Cα₀ 1)
    exact (norm_alphaAux_le_sqrt_mul_sqrt hγ.le (hz₁'_im k) (hz₂'_im k)).trans
      ((Real.sqrt_le_sqrt (mul_le_mul h1 h2 (alphaDiag_pos hγ.le (hz₂'_im k)).le
        hCα.le)).trans_eq (by rw [← sq, Real.sqrt_sq hCα.le]))
  have hnum_zero : Tendsto (fun k ↦ ‖(z₁' k - z₂' k) * alphaAux γ A B (z₁' k) (z₂' k)‖)
      atTop (𝓝 0) := by
    have hsub := hz₁'_t.sub hz₂'_t; rw [sub_self] at hsub
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa [z₁', z₂'] using (tendsto_norm_zero.comp hsub).mul_const Cα)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hα_le k) (norm_nonneg _)
  have hden_zero : Tendsto (fun k ↦ ‖1 - alphaAux γ A B (z₁' k) (z₂' k) *
      betaAux γ A B (z₁' k) (z₂' k)‖) atTop (𝓝 0) := by
    have hm_pos : 0 < ‖m₁ - m₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [zero_div] using hnum_zero.div_const (‖m₁ - m₂‖ / 2))
    filter_upwards [(tendsto_order.mp (continuous_norm.continuousAt.tendsto.comp
      (hm₁'_t.sub hm₂'_t))).1 (‖m₁ - m₂‖ / 2) (half_lt_self hm_pos)] with k hk
    rw [le_div_iff₀' (half_pos hm_pos)]
    have hid : (stieltjesM γ A B (z₁' k) - stieltjesM γ A B (z₂' k)) *
        (1 - alphaAux γ A B (z₁' k) (z₂' k) * betaAux γ A B (z₁' k) (z₂' k)) =
        (z₁' k - z₂' k) * alphaAux γ A B (z₁' k) (z₂' k) := by
      linear_combination stieltjesM_sub_stieltjesM_eq (A := A) (B := B) hγ.le
        (hz₁'_im k) (hz₂'_im k)
    exact (mul_le_mul_of_nonneg_right hk.le (norm_nonneg _)).trans_eq
      (by dsimp [z₁', z₂']; rw [← norm_mul, hid])
  let c₁ (k : ℕ) : ℂ := (γ : ℂ) * ∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * stieltjesM γ A B (z₁' k)) ∂A
  let c₂ (k : ℕ) : ℂ := (γ : ℂ) * ∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * stieltjesM γ A B (z₂' k)) ∂A
  let R_c : ℝ := Real.sqrt (γ * Cβ)
  have hc_bdd : ∀ k, (conj (c₁ k), c₂ k) ∈ Metric.closedBall (0 : ℂ × ℂ) R_c := fun k ↦ by
    have hnorm_c : ∀ {w : ℂ}, w ∈ upperHalfNhd x ε → 0 < w.im →
        ‖(γ : ℂ) * ∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * stieltjesM γ A B w) ∂A‖ ≤ R_c :=
      fun {w} hw hw_im ↦ Real.le_sqrt_of_sq_le (by
        have hβ : betaDiag γ A B w ≤ Cβ :=
          (hCβ₀ _ (upperHalfNhd_mono ((min_le_right _ _).trans (min_le_right _ _)) hw)).trans
            (le_max_left Cβ₀ 1)
        have h1 := gamma_mul_norm_integral_sq_le_betaDiag (A := A) (B := B) hγ.le hw_im
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hγ, mul_pow]; nlinarith)
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, RCLike.norm_conj]
    exact ⟨hnorm_c (hz₁'_mem k) (hz₁'_im k), hnorm_c (hz₂'_mem k) (hz₂'_im k)⟩
  obtain ⟨cLim, -, φ, hφ, hc_tend⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hc_bdd
  let w₁_seq (j : ℕ) : ℂ := conj (shiftedArg γ A B (z₁' (φ j)))
  let w₂_seq (j : ℕ) : ℂ := shiftedArg γ A B (z₂' (φ j))
  have hw₁_t : Tendsto w₁_seq atTop (𝓝 ((x : ℂ) - cLim.1)) := by
    have h := (Complex.continuous_conj.tendsto (x : ℂ)).comp (hz₁'_t.comp hφ.tendsto_atTop)
    rw [Complex.conj_ofReal] at h
    exact (h.sub (continuous_fst.continuousAt.tendsto.comp hc_tend)).congr fun j ↦ by
      dsimp [w₁_seq, c₁]; rw [shiftedArg_apply, map_sub]
  have hw₂_t : Tendsto w₂_seq atTop (𝓝 ((x : ℂ) - cLim.2)) :=
    ((hz₂'_t.comp hφ.tendsto_atTop).sub
      (continuous_snd.continuousAt.tendsto.comp hc_tend)).congr fun j ↦ by
      dsimp [w₂_seq, c₂]; rw [shiftedArg_apply]
  let K : ℝ := |x| + ε + R_c + 1; have hK : 0 < K := by positivity
  have hbw_norm : ∀ {w c : ℂ}, w ∈ upperHalfNhd x ε → ‖c‖ ≤ R_c → ‖w - c‖ ≤ K :=
    fun {w c} hw hc ↦ by
      have h1 := norm_sub_le ((w - (x : ℂ)) + (x : ℂ)) c
      have h2 := norm_add_le (w - (x : ℂ)) (x : ℂ)
      have hw_d := (mem_upperHalfNhd_iff.mp hw).1
      rw [Complex.norm_real, Real.norm_eq_abs] at h2
      rw [show w - c = (w - (x : ℂ)) + (x : ℂ) - c by ring]; dsimp [K]; linarith
  have hc_norm_pair : ∀ j, ‖c₁ (φ j)‖ ≤ R_c ∧ ‖c₂ (φ j)‖ ≤ R_c := fun j ↦ by
    have hbd := hc_bdd (φ j)
    rwa [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff,
      RCLike.norm_conj] at hbd
  let den (p : ℝ × ℝ) : ℝ := (1 + M * |p.2|) ^ 4 * (2 * p.1 ^ 2 + 2 * K ^ 2) ^ 2
  let num_seq (j : ℕ) (p : ℝ × ℝ) : ℂ := (p.2 : ℂ) *
    ((1 + (p.2 : ℂ) * conj (stieltjesM γ A B (z₁' (φ j)))) * ((p.1 : ℂ) - w₁_seq j) -
      (1 + (p.2 : ℂ) * stieltjesM γ A B (z₂' (φ j))) * ((p.1 : ℂ) - w₂_seq j))
  let num_lim (p : ℝ × ℝ) : ℂ := (p.2 : ℂ) *
    ((1 + (p.2 : ℂ) * conj m₁) * ((p.1 : ℂ) - ((x : ℂ) - cLim.1)) -
      (1 + (p.2 : ℂ) * m₂) * ((p.1 : ℂ) - ((x : ℂ) - cLim.2)))
  let G_seq (j : ℕ) (p : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (‖num_seq j p‖ ^ 2 / den p)
  let G_lim (p : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (‖num_lim p‖ ^ 2 / den p)
  let D_seq (j : ℕ) (p : ℝ × ℝ) : ℝ :=
    ‖(p.2 : ℂ) / ((1 + (p.2 : ℂ) * stieltjesM γ A B (z₂' (φ j))) * ((p.1 : ℂ) - w₂_seq j)) -
      (p.2 : ℂ) / ((1 + (p.2 : ℂ) * conj (stieltjesM γ A B (z₁' (φ j)))) *
        ((p.1 : ℂ) - w₁_seq j))‖ ^ 2
  have hG_meas : ∀ j, Measurable (G_seq j) := fun j ↦ ENNReal.measurable_ofReal.comp
    (((continuous_norm.comp (by dsimp [num_seq]; fun_prop : Continuous (num_seq j))).pow 2).div
      (by dsimp [den]; fun_prop : Continuous den)
      fun p ↦ (mul_pos (pow_pos (by positivity) 4) (pow_pos (by positivity) 2)).ne').measurable
  have hG_le_D : ∀ j p, G_seq j p ≤ ENNReal.ofReal (D_seq j p) := fun j p ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    have hm₁_im : (conj (stieltjesM γ A B (z₁' (φ j)))).im ≠ 0 := by
      simp [(im_stieltjesM_pos hγ.le (hz₁'_im (φ j))).ne']
    have hm₂_im : (stieltjesM γ A B (z₂' (φ j))).im ≠ 0 :=
      (im_stieltjesM_pos hγ.le (hz₂'_im (φ j))).ne'
    have hw₁_im : (w₁_seq j).im ≠ 0 := by
      dsimp [w₁_seq]; simp [(im_shiftedArg_pos hγ.le (hz₁'_im (φ j))).ne']
    have hw₂_im : (w₂_seq j).im ≠ 0 :=
      (im_shiftedArg_pos (A := A) (B := B) hγ.le (hz₂'_im (φ j))).ne'
    have hd₃ : (p.1 : ℂ) - w₁_seq j ≠ 0 :=
      fun h ↦ hw₁_im (by simpa using (congrArg Complex.im h).symm)
    have hd₄ : (p.1 : ℂ) - w₂_seq j ≠ 0 :=
      fun h ↦ hw₂_im (by simpa using (congrArg Complex.im h).symm)
    have hd₁ := one_add_ofReal_mul_ne_zero hm₁_im p.2
    have hd₂ := one_add_ofReal_mul_ne_zero hm₂_im p.2
    have hD_eq : D_seq j p = ‖num_seq j p‖ ^ 2 /
        (‖1 + (p.2 : ℂ) * conj (stieltjesM γ A B (z₁' (φ j)))‖ ^ 2 *
          ‖1 + (p.2 : ℂ) * stieltjesM γ A B (z₂' (φ j))‖ ^ 2 *
          ‖(p.1 : ℂ) - w₁_seq j‖ ^ 2 * ‖(p.1 : ℂ) - w₂_seq j‖ ^ 2) := by
      dsimp [D_seq]
      rw [show (p.2 : ℂ) / ((1 + (p.2 : ℂ) * stieltjesM γ A B (z₂' (φ j))) *
            ((p.1 : ℂ) - w₂_seq j)) -
          (p.2 : ℂ) / ((1 + (p.2 : ℂ) * conj (stieltjesM γ A B (z₁' (φ j)))) *
            ((p.1 : ℂ) - w₁_seq j)) =
          num_seq j p / ((1 + (p.2 : ℂ) * conj (stieltjesM γ A B (z₁' (φ j)))) *
            (1 + (p.2 : ℂ) * stieltjesM γ A B (z₂' (φ j))) *
            ((p.1 : ℂ) - w₁_seq j) * ((p.1 : ℂ) - w₂_seq j)) by
          dsimp [num_seq]; field_simp [hd₁, hd₂, hd₃, hd₄],
        norm_div, div_pow, norm_mul, norm_mul, norm_mul, mul_pow, mul_pow,
        mul_pow, norm_mul, mul_pow]
    have hbm : ∀ {z : ℂ}, ‖z‖ ≤ M → ‖1 + (p.2 : ℂ) * z‖ ^ 2 ≤ (1 + M * |p.2|) ^ 2 :=
      fun {z} hz ↦ pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le (1 : ℂ) _).trans (by
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        nlinarith [abs_nonneg p.2])) 2
    have hbw : ∀ {w : ℂ}, ‖w‖ ≤ K → ‖(p.1 : ℂ) - w‖ ^ 2 ≤ 2 * p.1 ^ 2 + 2 * K ^ 2 :=
      fun {w} hw ↦ by
        have ht : ‖(p.1 : ℂ) - w‖ ≤ |p.1| + K := (norm_sub_le (p.1 : ℂ) w).trans (by
          rw [Complex.norm_real, Real.norm_eq_abs]; linarith)
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) ht 2, sq_nonneg (|p.1| - K), sq_abs p.1]
    have hm₁_n : ‖conj (stieltjesM γ A B (z₁' (φ j)))‖ ≤ M := by
      rw [RCLike.norm_conj]
      exact (hCM _ (upperHalfNhd_mono (min_le_left _ _) (hz₁'_mem (φ j)))).trans (le_max_left _ _)
    have hm₂_n : ‖stieltjesM γ A B (z₂' (φ j))‖ ≤ M :=
      (hCM _ (upperHalfNhd_mono (min_le_left _ _) (hz₂'_mem (φ j)))).trans (le_max_left _ _)
    have hw₁_n : ‖w₁_seq j‖ ≤ K := by
      dsimp [w₁_seq]; rw [shiftedArg_apply, RCLike.norm_conj]
      exact hbw_norm (hz₁'_mem (φ j)) (hc_norm_pair j).1
    have hw₂_n : ‖w₂_seq j‖ ≤ K := by
      dsimp [w₂_seq]; rw [shiftedArg_apply]; exact hbw_norm (hz₂'_mem (φ j)) (hc_norm_pair j).2
    have hden_le : ‖1 + (p.2 : ℂ) * conj (stieltjesM γ A B (z₁' (φ j)))‖ ^ 2 *
        ‖1 + (p.2 : ℂ) * stieltjesM γ A B (z₂' (φ j))‖ ^ 2 *
        ‖(p.1 : ℂ) - w₁_seq j‖ ^ 2 * ‖(p.1 : ℂ) - w₂_seq j‖ ^ 2 ≤ den p := by
      rw [mul_assoc (_ * _)]
      exact mul_le_mul ((mul_le_mul (hbm hm₁_n) (hbm hm₂_n) (sq_nonneg _)
          (by positivity)).trans_eq (by ring))
        ((mul_le_mul (hbw hw₁_n) (hbw hw₂_n) (sq_nonneg _) (by positivity)).trans_eq (by ring))
        (by positivity) (by positivity)
    rw [hD_eq]; exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le
  have hG_pw : ∀ p, Tendsto (fun j ↦ G_seq j p) atTop (𝓝 (G_lim p)) := fun p ↦ by
    have hcm₁_t :=
      Complex.continuous_conj.continuousAt.tendsto.comp (hm₁'_t.comp hφ.tendsto_atTop)
    have hn_t : Tendsto (fun j ↦ num_seq j p) atTop (𝓝 (num_lim p)) :=
      tendsto_const_nhds.mul (((tendsto_const_nhds.add (tendsto_const_nhds.mul hcm₁_t)).mul
        (tendsto_const_nhds.sub hw₁_t)).sub
        ((tendsto_const_nhds.add (tendsto_const_nhds.mul (hm₂'_t.comp hφ.tendsto_atTop))).mul
          (tendsto_const_nhds.sub hw₂_t)))
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((continuous_norm.continuousAt.tendsto.comp hn_t).pow 2).div_const (den p))
  have hlint_tend0 : Tendsto (fun j ↦ ∫⁻ p, ENNReal.ofReal (D_seq j p) ∂(B.prod A))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ bot_le)
      (fun j ↦ lintegral_diff_sq_le hγ (hz₁'_im (φ j)) (hz₂'_im (φ j)))
    have henn := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa using ((hden_zero.comp hφ.tendsto_atTop).const_mul 2).div_const γ :
        Tendsto (fun j ↦ 2 * ‖1 - alphaAux γ A B (z₁' (φ j)) (z₂' (φ j)) *
          betaAux γ A B (z₁' (φ j)) (z₂' (φ j))‖ / γ) atTop (𝓝 0))
    rwa [ENNReal.ofReal_zero] at henn
  have hfatou : ∫⁻ p, G_lim p ∂(B.prod A) ≤ 0 := calc
    ∫⁻ p, G_lim p ∂(B.prod A)
        = ∫⁻ p, liminf (fun j ↦ G_seq j p) atTop ∂(B.prod A) :=
          lintegral_congr fun p ↦ ((hG_pw p).liminf_eq).symm
    _ ≤ liminf (fun j ↦ ∫⁻ p, G_seq j p ∂(B.prod A)) atTop := lintegral_liminf_le hG_meas
    _ ≤ liminf (fun j ↦ ∫⁻ p, ENNReal.ofReal (D_seq j p) ∂(B.prod A)) atTop :=
        liminf_le_liminf (Eventually.of_forall fun j ↦ lintegral_mono (hG_le_D j))
    _ = 0 := hlint_tend0.liminf_eq
  exact (not_lt_of_ge hfatou) (lintegral_limiting_kernel_pos hA0 hB_nd hconj_ne hM hK)

/-! ### Boundary Stieltjes limit, density derivative, and real analyticity -/

private noncomputable def upperSeq (x : ℝ) (n : ℕ) : ℂ :=
  (x : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I

private theorem im_upperSeq (x : ℝ) (n : ℕ) : (upperSeq x n).im = 1 / ((n : ℝ) + 1) := by
  rw [upperSeq, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im,
    zero_add, mul_one, one_div]

private theorem im_upperSeq_pos (x : ℝ) (n : ℕ) : 0 < (upperSeq x n).im := by
  rw [im_upperSeq]; positivity

private theorem tendsto_upperSeq_nhds (x : ℝ) : Tendsto (upperSeq x) atTop (𝓝 (x : ℂ)) := by
  have hy0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hc : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    rw [← Complex.ofReal_zero]
    exact (Complex.continuous_ofReal.tendsto 0).comp hy0
  have ht : Tendsto (fun n : ℕ ↦ (x : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I) atTop
      (𝓝 ((x : ℂ) + (0 : ℂ) * I)) :=
    (tendsto_const_nhds (x := (x : ℂ))).add (hc.mul_const I)
  rw [zero_mul, add_zero] at ht
  exact ht.congr fun _ ↦ rfl

private theorem tendsto_upperSeq_nhdsWithin (x : ℝ) :
    Tendsto (upperSeq x) atTop (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (upperSeq x) (tendsto_upperSeq_nhds x)
    (Eventually.of_forall (im_upperSeq_pos x))

/-- At every point `x ∈ nonsigSet B`, `stieltjesM γ A B z` converges to `underlineM γ A B x` as
`z → x` in the open upper half-plane. -/
theorem tendsto_stieltjesM_nhdsWithin_of_mem_nonsigSet {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ) (hA0 : A ≠ Measure.dirac 0)
    (hB_nd : ∀ a : ℝ, B ≠ Measure.dirac a) (hA2 : Integrable (fun u : ℝ ↦ u ^ 2) A)
    {x : ℝ} (hx : x ∈ nonsigSet B) :
    Tendsto (stieltjesM γ A B) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (underlineM γ A B x)) := by
  obtain ⟨ε, hε, C₀, hC₀⟩ := exists_bounded_stieltjesM_on_upperHalfNhd (A := A) hγ hx
  let M : ℝ := max C₀ 0; let z₀ := upperSeq x; have hz₀_t := tendsto_upperSeq_nhds x
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hz₀_t ε hε)
  have hm₀_bdd : ∀ k, stieltjesM γ A B (z₀ (k + N₀)) ∈ Metric.closedBall (0 : ℂ) M := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (hC₀ _ (mem_upperHalfNhd_iff.mpr ⟨?_, im_upperSeq_pos x _⟩)).trans (le_max_left _ _)
    rw [← dist_eq_norm]; exact (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).le
  obtain ⟨m₀, -, φ, hφ, hm₀_t⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hm₀_bdd
  have htend : Tendsto (stieltjesM γ A B) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 m₀) := by
    by_contra hnot; rw [Metric.tendsto_nhdsWithin_nhds] at hnot; push Not at hnot
    obtain ⟨δ, hδ, hex⟩ := hnot
    choose w hw_im hw_dist hw_far using fun n : ℕ ↦ hex (1 / ((n : ℝ) + 1)) (by positivity)
    have hw_t : Tendsto w atTop (𝓝 (x : ℂ)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hw_dist n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hw_t ε hε)
    have hmw_bdd : ∀ k, stieltjesM γ A B (w (k + N₁)) ∈ Metric.closedBall (0 : ℂ) M := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (hC₀ _ (mem_upperHalfNhd_iff.mpr ⟨?_, hw_im _⟩)).trans (le_max_left _ _)
      rw [← dist_eq_norm]; exact (hN₁ (k + N₁) (Nat.le_add_left N₁ k)).le
    obtain ⟨m₂, -, ψ, hψ, hm₂_t⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hmw_bdd
    have hdist_ge : δ ≤ dist m₂ m₀ := ge_of_tendsto (hm₂_t.dist tendsto_const_nhds)
      (Eventually.of_forall fun j ↦ hw_far (ψ j + N₁))
    have hne : m₀ ≠ m₂ := fun heq ↦ by rw [heq, dist_self] at hdist_ge; linarith
    exact hne (eq_of_tendsto_stieltjesM_of_mem_nonsigSet hγ hA0 hB_nd hA2 hx
      (fun j ↦ im_upperSeq_pos x (φ j + N₀)) (fun j ↦ hw_im (ψ j + N₁))
      (((tendsto_add_atTop_iff_nat N₀).mpr hz₀_t).comp hφ.tendsto_atTop)
      (((tendsto_add_atTop_iff_nat N₁).mpr hw_t).comp hψ.tendsto_atTop) hm₀_t hm₂_t)
  rwa [underlineM_eq_of_tendsto htend]

/-- Continuity of the boundary Stieltjes limit `underlineM` on `nonsigSet B`. -/
theorem continuousOn_underlineM_nonsigSet {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ) (hA0 : A ≠ Measure.dirac 0)
    (hB_nd : ∀ a : ℝ, B ≠ Measure.dirac a) (hA2 : Integrable (fun u : ℝ ↦ u ^ 2) A) :
    ContinuousOn (underlineM γ A B) (nonsigSet B) := by
  intro x₀ hx₀; refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]; intro r hr
  obtain ⟨δ₁, hδ₁, hlim₀⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_stieltjesM_nhdsWithin_of_mem_nonsigSet hγ hA0 hB_nd hA2 hx₀) (r / 2) (half_pos hr)
  obtain ⟨δ₂, hδ₂, hball_sub⟩ := Metric.mem_nhds_iff.mp ((isOpen_nonsigSet B).mem_nhds hx₀)
  refine ⟨min (δ₁ / 2) δ₂, lt_min (half_pos hδ₁) hδ₂, fun x hx_dist ↦ ?_⟩
  have hx : x ∈ nonsigSet B := hball_sub (lt_of_lt_of_le hx_dist (min_le_right _ _))
  obtain ⟨δ₃, hδ₃, hlim_x⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_stieltjesM_nhdsWithin_of_mem_nonsigSet hγ hA0 hB_nd hA2 hx) (r / 2) (half_pos hr)
  let η := min (δ₁ / 4) (δ₃ / 2); have hη : 0 < η := lt_min (by positivity) (half_pos hδ₃)
  let z : ℂ := (x : ℂ) + (η : ℂ) * I
  have hz_im : z ∈ {w : ℂ | 0 < w.im} := by change 0 < z.im; dsimp [z]; simp [hη]
  have hzx : dist z (x : ℂ) = η := by
    rw [dist_eq_norm]; dsimp [z]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, norm_I, mul_one,
      Real.norm_eq_abs, abs_of_pos hη]
  have hd_x : dist (stieltjesM γ A B z) (underlineM γ A B x) < r / 2 :=
    hlim_x hz_im (hzx.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₃)))
  have hzx₀ : dist z (x₀ : ℂ) < δ₁ := by
    have hxx₀ : dist (x : ℂ) (x₀ : ℂ) < δ₁ / 2 := by
      have h1 : dist x x₀ < δ₁ / 2 := lt_of_lt_of_le hx_dist (min_le_left _ _)
      rwa [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, ← Real.dist_eq]
    linarith [dist_triangle z (x : ℂ) (x₀ : ℂ), min_le_left (δ₁ / 4) (δ₃ / 2)]
  linarith [hlim₀ hz_im hzx₀,
    dist_triangle_left (underlineM γ A B x) (underlineM γ A B x₀) (stieltjesM γ A B z)]

/-- At every point `x ∈ nonsigSet B`, the cumulative distribution function of `limitingMeasure`
has derivative `limitingDensity γ A B x`. -/
theorem hasDerivAt_cdf_limitingMeasure_of_mem_nonsigSet {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ) (hA0 : A ≠ Measure.dirac 0)
    (hB_nd : ∀ a : ℝ, B ≠ Measure.dirac a) (hA2 : Integrable (fun u : ℝ ↦ u ^ 2) A)
    {x : ℝ} (hx : x ∈ nonsigSet B) :
    HasDerivAt (cdf (limitingMeasure γ A B)) (limitingDensity γ A B x) x := by
  have := isProbabilityMeasure_limitingMeasure (A := A) (B := B) hγ.le
  have ht := Complex.continuous_im.continuousAt.tendsto.comp
    (tendsto_stieltjesM_nhdsWithin_of_mem_nonsigSet hγ hA0 hB_nd hA2 hx)
  rw [stieltjesM_def] at ht; rw [limitingDensity_apply]
  exact hasDerivAt_cdf_of_tendsto_im_stieltjes ht

/-- Continuity of `limitingDensity` on `nonsigSet B`. -/
theorem continuousOn_limitingDensity_nonsigSet {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ) (hA0 : A ≠ Measure.dirac 0)
    (hB_nd : ∀ a : ℝ, B ≠ Measure.dirac a) (hA2 : Integrable (fun u : ℝ ↦ u ^ 2) A) :
    ContinuousOn (limitingDensity γ A B) (nonsigSet B) := by
  rw [limitingDensity_def]; exact continuousOn_const.mul
    (Complex.continuous_im.comp_continuousOn (continuousOn_underlineM_nonsigSet hγ hA0 hB_nd hA2))

private theorem hasDerivAt_auxIntegralA {A : Measure ℝ} [IsFiniteMeasure A] {m : ℂ}
    (hm : m.im ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ ∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * w) ∂A)
      (∫ u : ℝ, -(u : ℂ) ^ 2 / (1 + (u : ℂ) * m) ^ 2 ∂A) m := by
  let r : ℝ := |m.im| / 2; have hr : 0 < r := half_pos (abs_pos.mpr hm)
  have hs : Metric.ball m r ∈ 𝓝 m := Metric.ball_mem_nhds m hr
  have hw_im : ∀ w ∈ Metric.ball m r, r < |w.im| := fun w hw ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have h1 : |m.im - w.im| ≤ ‖w - m‖ := by
      rw [abs_sub_comm]; simpa using Complex.abs_im_le_norm (w - m)
    linarith [abs_sub_abs_le_abs_sub m.im w.im, show |m.im| = 2 * r by ring]
  have hmeas : ∀ᶠ w in 𝓝 m, AEStronglyMeasurable (fun u : ℝ ↦ (u : ℂ) / (1 + (u : ℂ) * w)) A :=
    Filter.Eventually.mono hs fun w hw ↦
      (continuous_div_one_add (abs_pos.mp (hr.trans (hw_im w hw)))).aestronglyMeasurable
  have hcont_d : Continuous (fun u : ℝ ↦ -(u : ℂ) ^ 2 / (1 + (u : ℂ) * m) ^ 2) :=
    (Complex.continuous_ofReal.pow 2).neg.div
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 2)
      fun u ↦ pow_ne_zero 2 (one_add_ofReal_mul_ne_zero hm u)
  have hbound : ∀ᵐ (u : ℝ) ∂A, ∀ w ∈ Metric.ball m r,
      ‖-(u : ℂ) ^ 2 / (1 + (u : ℂ) * w) ^ 2‖ ≤ (r⁻¹) ^ 2 := ae_of_all A fun u w hw ↦ by
    have hw_ne : w.im ≠ 0 := abs_pos.mp (hr.trans (hw_im w hw))
    rw [norm_div, norm_neg, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact (sq_div_norm_sq_one_add_le hw_ne u).trans
      (pow_le_pow_left₀ (by positivity) (inv_anti₀ hr (hw_im w hw).le) 2)
  have hderiv : ∀ᵐ (u : ℝ) ∂A, ∀ w ∈ Metric.ball m r,
      HasDerivAt (fun w : ℂ ↦ (u : ℂ) / (1 + (u : ℂ) * w))
        (-(u : ℂ) ^ 2 / (1 + (u : ℂ) * w) ^ 2) w := ae_of_all A fun u w hw ↦ by
    have hd_den : HasDerivAt (fun w : ℂ ↦ 1 + (u : ℂ) * w) (u : ℂ) w := by
      simpa using (hasDerivAt_id w).const_mul (u : ℂ) |>.const_add (1 : ℂ)
    exact ((hasDerivAt_const w (u : ℂ)).div hd_den
      (one_add_ofReal_mul_ne_zero (abs_pos.mp (hr.trans (hw_im w hw))) u)).congr_deriv (by ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : ℂ) (u : ℝ) ↦ (u : ℂ) / (1 + (u : ℂ) * w))
    (F' := fun (w : ℂ) (u : ℝ) ↦ -(u : ℂ) ^ 2 / (1 + (u : ℂ) * w) ^ 2)
    hs hmeas (integrable_div_one_add hm) hcont_d.aestronglyMeasurable hbound
    (integrable_const ((r⁻¹) ^ 2)) hderiv).2

private theorem norm_integral_resolvent_sq_lt {B : Measure ℝ} [IsProbabilityMeasure B]
    (hB_nd : ∀ a : ℝ, B ≠ Measure.dirac a) {w₀ : ℂ} (hw₀ : 0 < w₀.im) :
    ‖∫ τ : ℝ, resolvent (R := ℝ) w₀ τ ^ 2 ∂B‖ < ∫ τ : ℝ, (‖(τ : ℂ) - w₀‖ ^ 2)⁻¹ ∂B := by
  let g (τ : ℝ) : ℂ := (((τ : ℂ) - w₀) ^ 2)⁻¹
  rw [show (fun τ : ℝ ↦ resolvent (R := ℝ) w₀ τ ^ 2) = g from funext fun τ ↦ by
    simp [g, resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, inv_pow]]
  have hsub_ne : ∀ τ : ℝ, (τ : ℂ) - w₀ ≠ 0 :=
    fun τ h ↦ hw₀.ne' (by simpa using (congrArg Complex.im h).symm)
  have hg_norm : ∀ τ : ℝ, ‖g τ‖ = (‖(τ : ℂ) - w₀‖ ^ 2)⁻¹ := fun τ ↦ by
    dsimp [g]; rw [norm_inv, norm_pow]
  have hnorm_int : Integrable (fun τ : ℝ ↦ ‖g τ‖) B :=
    (integrable_inv_norm_sub_sq hw₀.ne').congr (ae_of_all _ fun τ ↦ (hg_norm τ).symm)
  have hg_int : Integrable g B := (integrable_norm_iff
    (((Complex.continuous_ofReal.sub continuous_const).pow 2).inv₀
      fun τ ↦ pow_ne_zero 2 (hsub_ne τ)).aestronglyMeasurable).mp hnorm_int
  rw [← integral_congr_ae (ae_of_all _ hg_norm)]
  refine lt_of_le_of_ne (norm_integral_le_integral_norm g) fun heq ↦ ?_
  have hrhs_pos : 0 < ∫ τ : ℝ, ‖g τ‖ ∂B := by
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ norm_nonneg _) hnorm_int,
      show Function.support (fun τ : ℝ ↦ ‖g τ‖) = univ by
        ext τ; simp [g, hsub_ne τ], measure_univ]; exact zero_lt_one
  let I_val : ℂ := ∫ τ : ℝ, g τ ∂B; have hI_pos : 0 < ‖I_val‖ := heq.symm ▸ hrhs_pos
  let θ : ℂ := conj I_val / (‖I_val‖ : ℂ)
  have hθ_norm : ‖θ‖ = 1 := by
    dsimp [θ]; rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hI_pos, div_self hI_pos.ne']
  have hθI_re : (θ * I_val).re = ‖I_val‖ := by
    rw [show θ * I_val = (‖I_val‖ : ℂ) by
      dsimp [θ]; rw [div_mul_eq_mul_div, Complex.conj_mul', sq,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hI_pos.ne')], Complex.ofReal_re]
  let h (τ : ℝ) : ℝ := ‖g τ‖ - (θ * g τ).re
  have hh_nn : ∀ τ : ℝ, 0 ≤ h τ := fun τ ↦ by
    have h1 : (θ * g τ).re ≤ ‖θ * g τ‖ := Complex.re_le_norm _
    rw [norm_mul, hθ_norm, one_mul] at h1; dsimp [h]; linarith
  have hh_zero : ∫ τ : ℝ, h τ ∂B = 0 := by
    have h1 : ∫ τ : ℝ, (θ * g τ).re ∂B = (∫ τ : ℝ, θ * g τ ∂B).re := by
      simpa [RCLike.re_eq_complex_re] using integral_re (hg_int.const_mul θ)
    have hre_int : Integrable (fun τ : ℝ ↦ (θ * g τ).re) B := by
      simpa [RCLike.re_eq_complex_re] using (hg_int.const_mul θ).re
    dsimp [h]
    rw [integral_sub hnorm_int hre_int, h1, integral_const_mul, hθI_re, ← heq, sub_self]
  have hsupp_zero : ¬ 0 < B (Function.support h) := by
    have hre_int : Integrable (fun τ : ℝ ↦ (θ * g τ).re) B := by
      simpa [RCLike.re_eq_complex_re] using (hg_int.const_mul θ).re
    rw [← integral_pos_iff_support_of_nonneg hh_nn (hnorm_int.sub hre_int), hh_zero]
    exact lt_irrefl 0
  have huniq : ∀ τ₁ τ₂ : ℝ, h τ₁ = 0 → h τ₂ = 0 → τ₁ = τ₂ := fun τ₁ τ₂ h₁ h₂ ↦ by
    have hphase : ∀ τ : ℝ, h τ = 0 →
        (((τ : ℂ) - w₀) ^ 2) / ((‖(τ : ℂ) - w₀‖ ^ 2 : ℝ) : ℂ) = θ := fun τ hτ ↦ by
      let ζ : ℂ := θ * g τ
      have hre_norm : ζ.re = ‖ζ‖ := by
        dsimp [h] at hτ; rw [norm_mul, hθ_norm, one_mul]; dsimp [ζ]; linarith
      have him_zero : ζ.im = 0 := by
        have hns := Complex.normSq_eq_norm_sq ζ; rw [Complex.normSq_apply, ← hre_norm] at hns
        nlinarith [sq_nonneg ζ.im]
      have hζ_eq : ζ = (‖g τ‖ : ℂ) := Complex.ext
        (by rw [Complex.ofReal_re, hre_norm, norm_mul, hθ_norm, one_mul])
        (by rw [Complex.ofReal_im, him_zero])
      dsimp [ζ, g] at hζ_eq; rw [hg_norm τ, Complex.ofReal_inv] at hζ_eq
      rw [div_eq_mul_inv, mul_comm, ← hζ_eq, mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero 2 (hsub_ne τ)), mul_one]
    have hp_eq := (hphase τ₁ h₁).trans (hphase τ₂ h₂).symm
    let s₁ := τ₁ - w₀.re; let s₂ := τ₂ - w₀.re; let b := w₀.im
    have hre_im : ∀ τ : ℝ,
        ((((τ : ℂ) - w₀) ^ 2) / ((‖(τ : ℂ) - w₀‖ ^ 2 : ℝ) : ℂ)).re =
          ((τ - w₀.re) ^ 2 - b ^ 2) / ((τ - w₀.re) ^ 2 + b ^ 2) ∧
        ((((τ : ℂ) - w₀) ^ 2) / ((‖(τ : ℂ) - w₀‖ ^ 2 : ℝ) : ℂ)).im =
          (-2 * (τ - w₀.re) * b) / ((τ - w₀.re) ^ 2 + b ^ 2) := fun τ ↦ by
      have hd : (τ : ℂ) - w₀ = ((τ - w₀.re : ℝ) : ℂ) - (b : ℂ) * I :=
        Complex.ext (by simp [b]) (by simp [b])
      have hn : ‖(τ : ℂ) - w₀‖ ^ 2 = (τ - w₀.re) ^ 2 + b ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [b, sq]
      rw [hn, hd, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm]
      exact ⟨by rw [Complex.re_ofReal_mul]; simp [sq]; ring,
        by rw [Complex.im_ofReal_mul]; simp [sq]; ring⟩
    have hp_re := congrArg Complex.re hp_eq; have hp_im := congrArg Complex.im hp_eq
    rw [(hre_im τ₁).1, (hre_im τ₂).1, div_eq_div_iff (by positivity) (by positivity)] at hp_re
    have hsq_eq : s₁ ^ 2 = s₂ ^ 2 := by dsimp [s₁, s₂]; nlinarith [sq_pos_of_pos hw₀]
    rw [(hre_im τ₁).2, (hre_im τ₂).2] at hp_im
    change (-2 * s₁ * b) / (s₁ ^ 2 + b ^ 2) = (-2 * s₂ * b) / (s₂ ^ 2 + b ^ 2) at hp_im
    rw [hsq_eq, div_eq_div_iff (by positivity) (by positivity)] at hp_im
    have hs_eq : s₁ = s₂ := sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
      2 * b * (s₂ ^ 2 + b ^ 2) * (s₁ - s₂) = 0)).resolve_left (by positivity))
    dsimp [s₁, s₂] at hs_eq; linarith
  by_cases hex : ∃ τ₀ : ℝ, h τ₀ = 0
  · obtain ⟨τ₀, hτ₀⟩ := hex
    exact hsupp_zero ((measure_compl_singleton_pos_of_ne_dirac (hB_nd τ₀)).trans_le
      (measure_mono fun τ hτ h0 ↦ hτ (huniq τ τ₀ h0 hτ₀)))
  · push Not at hex
    rw [show Function.support h = univ by ext τ; simp [hex τ], measure_univ] at hsupp_zero
    exact hsupp_zero zero_lt_one

/-- Real analyticity of `limitingDensity` at any `x₀ ∈ nonsigSet B` where
`0 < limitingDensity γ A B x₀`. -/
theorem analyticAt_limitingDensity_of_pos {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ) (hA0 : A ≠ Measure.dirac 0)
    (hB_nd : ∀ a : ℝ, B ≠ Measure.dirac a) (hA2 : Integrable (fun u : ℝ ↦ u ^ 2) A)
    {x₀ : ℝ} (hx₀ : x₀ ∈ nonsigSet B) (hpos : 0 < limitingDensity γ A B x₀) :
    AnalyticAt ℝ (limitingDensity γ A B) x₀ := by
  let m₀ := underlineM γ A B x₀
  have hm₀_im : 0 < m₀.im := by
    rw [limitingDensity_apply] at hpos
    exact pos_of_mul_pos_right hpos (inv_nonneg.mpr Real.pi_pos.le)
  let K_int (m : ℂ) : ℂ := ∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * m) ∂A
  have hB₀_int_pos : 0 < ∫ u : ℝ, u ^ 2 / ‖1 + (u : ℂ) * m₀‖ ^ 2 ∂A := by
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ by positivity)
      (integrable_sq_div_norm_sq_one_add hm₀_im.ne')]
    exact (measure_compl_singleton_pos_of_ne_dirac hA0).trans_le (measure_mono fun u hu ↦
      div_ne_zero (pow_ne_zero 2 hu)
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr (one_add_ofReal_mul_ne_zero hm₀_im.ne' u))))
  have hK_im : (K_int m₀).im = -m₀.im * ∫ u : ℝ, u ^ 2 / ‖1 + (u : ℂ) * m₀‖ ^ 2 ∂A := by
    have h1 : (K_int m₀).im = ∫ u : ℝ, ((u : ℂ) / (1 + (u : ℂ) * m₀)).im ∂A := by
      simpa [K_int, RCLike.im_eq_complex_im] using
        (integral_im (integrable_div_one_add hm₀_im.ne')).symm
    rw [h1, ← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only
    rw [Complex.div_im, ← Complex.normSq_eq_norm_sq]
    simp only [ofReal_re, ofReal_im, add_re, add_im, one_re, one_im, mul_re, mul_im, zero_mul,
      add_zero, zero_add, zero_div, zero_sub]; ring
  let w₀ : ℂ := (x₀ : ℂ) - (γ : ℂ) * K_int m₀
  have hw₀_im : 0 < w₀.im := by
    rw [show w₀.im = γ * (m₀.im * ∫ u : ℝ, u ^ 2 / ‖1 + (u : ℂ) * m₀‖ ^ 2 ∂A) by
      dsimp [w₀]; simp only [ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, hK_im]; ring]
    positivity
  have hopen_im : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
  have han_K : AnalyticAt ℂ K_int m₀ := DifferentiableOn.analyticAt
    (fun w hw ↦ (hasDerivAt_auxIntegralA (A := A) hw).differentiableAt.differentiableWithinAt)
    (hopen_im.mem_nhds hm₀_im.ne')
  have hnot_supp : ∀ z : ℂ, z.im ≠ 0 → z ∉ algebraMap ℝ ℂ '' B.support := by
    rintro z hz ⟨τ, -, rfl⟩; exact hz (by simp)
  have han_R : AnalyticAt ℂ (resolventTransform B) w₀ := DifferentiableOn.analyticAt
    (fun z hz ↦ (MeasureTheory.hasDerivAt_resolventTransform z
      (hnot_supp z hz)).differentiableAt.differentiableWithinAt) (hopen_im.mem_nhds hw₀_im.ne')
  let G (p : ℂ × ℂ) : ℂ := resolventTransform B (p.1 - (γ : ℂ) * K_int p.2) - p.2
  have han_G : AnalyticAt ℂ G ((x₀ : ℂ), m₀) :=
    (han_R.comp_of_eq ((analyticAt_fst (p := ((x₀ : ℂ), m₀))).sub
      (analyticAt_const.mul (han_K.comp_of_eq (analyticAt_snd (p := ((x₀ : ℂ), m₀))) rfl)))
      rfl).sub (analyticAt_snd (p := ((x₀ : ℂ), m₀)))
  let z_seq := upperSeq x₀; have hz_im := im_upperSeq_pos x₀
  have hm_seq_t := (tendsto_stieltjesM_nhdsWithin_of_mem_nonsigSet hγ hA0 hB_nd hA2 hx₀).comp
    (tendsto_upperSeq_nhdsWithin x₀)
  have hG_zero : G ((x₀ : ℂ), m₀) = 0 := tendsto_nhds_unique
    (han_G.continuousAt.tendsto.comp ((tendsto_upperSeq_nhds x₀).prodMk_nhds hm_seq_t))
    (tendsto_const_nhds.congr fun n ↦ by
      dsimp [G, K_int]; rw [← shiftedArg_apply, ← stieltjesM_master_eq hγ.le (hz_im n), sub_self])
  let α₀ : ℂ := ∫ τ : ℝ, resolvent (R := ℝ) w₀ τ ^ 2 ∂B
  let β₀ : ℂ := (γ : ℂ) * ∫ u : ℝ, (u : ℂ) ^ 2 / (1 + (u : ℂ) * m₀) ^ 2 ∂A
  let A₀ : ℝ := ∫ τ : ℝ, (‖(τ : ℂ) - w₀‖ ^ 2)⁻¹ ∂B
  let B₀ : ℝ := γ * ∫ u : ℝ, u ^ 2 / ‖1 + (u : ℂ) * m₀‖ ^ 2 ∂A
  have hβ_tend : Tendsto (fun n ↦ betaDiag γ A B (z_seq n)) atTop (𝓝 B₀) := by
    refine ((tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ ((m₀.im / 2)⁻¹) ^ 2)
      (Eventually.of_forall fun n ↦
        (integrable_sq_div_norm_sq_one_add (im_stieltjesM_pos hγ.le (hz_im n)).ne').1)
      ?_ (integrable_const _) ?_).const_mul γ).congr fun n ↦ (betaDiag_apply γ A B (z_seq n)).symm
    · filter_upwards [(tendsto_order.mp (Complex.continuous_im.continuousAt.tendsto.comp
        hm_seq_t)).1 (m₀.im / 2) (half_lt_self hm₀_im)] with n hn
      refine ae_of_all _ fun u ↦ ?_
      have hpos_n : 0 < (stieltjesM γ A B (z_seq n)).im := (half_pos hm₀_im).trans hn
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (sq_div_norm_sq_one_add_le hpos_n.ne' u).trans (by
        rw [abs_of_pos hpos_n]
        exact pow_le_pow_left₀ (inv_nonneg.mpr hpos_n.le) (inv_anti₀ (half_pos hm₀_im) hn.le) 2)
    · exact ae_of_all _ fun u ↦ tendsto_const_nhds.div ((continuous_norm.continuousAt.tendsto.comp
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hm_seq_t))).pow 2)
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr (one_add_ofReal_mul_ne_zero hm₀_im.ne' u)))
  have hw_seq_t : Tendsto (fun n ↦ shiftedArg γ A B (z_seq n)) atTop (𝓝 w₀) :=
    ((tendsto_upperSeq_nhds x₀).sub
      (tendsto_const_nhds.mul (han_K.continuousAt.tendsto.comp hm_seq_t))).congr
      fun n ↦ (shiftedArg_apply γ A B (z_seq n)).symm
  have hα_tend : Tendsto (fun n ↦ alphaDiag γ A B (z_seq n)) atTop (𝓝 A₀) := by
    refine (tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ ((w₀.im / 2)⁻¹) ^ 2)
      (Eventually.of_forall fun n ↦
        (integrable_inv_norm_sub_sq (im_shiftedArg_pos hγ.le (hz_im n)).ne').1)
      ?_ (integrable_const _) ?_).congr fun n ↦ (alphaDiag_apply γ A B (z_seq n)).symm
    · filter_upwards [(tendsto_order.mp (Complex.continuous_im.continuousAt.tendsto.comp
        hw_seq_t)).1 (w₀.im / 2) (half_lt_self hw₀_im)] with n hn
      refine ae_of_all _ fun τ ↦ ?_
      have hpos_n : 0 < (shiftedArg γ A B (z_seq n)).im := (half_pos hw₀_im).trans hn
      have hres := Complex.norm_resolvent_real_le (shiftedArg γ A B (z_seq n)) τ hpos_n.ne'
      rw [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, norm_inv,
        abs_of_pos hpos_n] at hres
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) (hres.trans (inv_anti₀ (half_pos hw₀_im) hn.le)) 2
    · exact ae_of_all _ fun τ ↦ ((continuous_norm.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub hw_seq_t)).pow 2).inv₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr
        fun hc ↦ hw₀_im.ne' (by simpa using (congrArg Complex.im hc).symm)))
  have hAB_one : A₀ * B₀ = 1 := by
    have hrhs : Tendsto (fun n ↦ ((z_seq n).im / (stieltjesM γ A B (z_seq n)).im) *
        alphaDiag γ A B (z_seq n)) atTop (𝓝 0) := by
      have him_z : Tendsto (fun n ↦ (z_seq n).im) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ (im_upperSeq x₀ n).symm
      simpa using (him_z.div (Complex.continuous_im.continuousAt.tendsto.comp hm_seq_t)
        hm₀_im.ne').mul hα_tend
    linarith [tendsto_nhds_unique (tendsto_const_nhds.sub (hα_tend.mul hβ_tend))
      (hrhs.congr fun n ↦ (one_sub_alphaDiag_mul_betaDiag_eq hγ.le (hz_im n)).symm)]
  have hβ₀_le : ‖β₀‖ ≤ B₀ := by
    dsimp [β₀, B₀]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hγ]
    exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (ae_of_all _ fun u ↦ by
        dsimp; rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs])))
      hγ.le
  have hprod_lt_one : ‖α₀ * β₀‖ < 1 := by
    rw [norm_mul]
    calc ‖α₀‖ * ‖β₀‖ ≤ ‖α₀‖ * B₀ := mul_le_mul_of_nonneg_left hβ₀_le (norm_nonneg _)
      _ < A₀ * B₀ := mul_lt_mul_of_pos_right (norm_integral_resolvent_sq_lt hB_nd hw₀_im)
          (mul_pos hγ hB₀_int_pos)
      _ = 1 := hAB_one
  have hderiv_G : deriv (fun m : ℂ ↦ G ((x₀ : ℂ), m)) m₀ ≠ 0 := by
    have hd_arg : HasDerivAt (fun m : ℂ ↦ (x₀ : ℂ) - (γ : ℂ) * K_int m) β₀ m₀ := by
      refine ((hasDerivAt_const m₀ (x₀ : ℂ)).sub
        ((hasDerivAt_auxIntegralA (A := A) hm₀_im.ne').const_mul (γ : ℂ))).congr_deriv ?_
      dsimp [β₀]; rw [show (∫ u : ℝ, -(u : ℂ) ^ 2 / (1 + (u : ℂ) * m₀) ^ 2 ∂A) =
          -(∫ u : ℝ, (u : ℂ) ^ 2 / (1 + (u : ℂ) * m₀) ^ 2 ∂A) by
        rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)]; ring
    have hd_G : HasDerivAt (fun m : ℂ ↦ G ((x₀ : ℂ), m)) (α₀ * β₀ - 1) m₀ :=
      ((MeasureTheory.hasDerivAt_resolventTransform (μ := B) w₀
        (hnot_supp w₀ hw₀_im.ne')).comp m₀ hd_arg).sub (hasDerivAt_id m₀)
    rw [hd_G.deriv]; intro h0; linarith [show ‖α₀ * β₀‖ = 1 by rw [sub_eq_zero.mp h0, norm_one]]
  obtain ⟨g, hg_an, -, -, hg_iff⟩ :=
    han_G.exists_analyticAt_eventually_eq_zero_iff hG_zero hderiv_G
  obtain ⟨r₀, hr₀, hball_iff⟩ := Metric.mem_nhds_iff.mp hg_iff
  obtain ⟨r₁, hr₁, hg_an_ball⟩ := Metric.mem_nhds_iff.mp hg_an.eventually_analyticAt
  obtain ⟨r₂, hr₂, hx_nonsig⟩ := Metric.mem_nhds_iff.mp ((isOpen_nonsigSet B).mem_nhds hx₀)
  obtain ⟨δ₀, hδ₀, hlim₀⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_stieltjesM_nhdsWithin_of_mem_nonsigSet hγ hA0 hB_nd hA2 hx₀) r₀ hr₀
  let δ := min (min r₀ r₁) (min r₂ δ₀)
  have hδ : 0 < δ := lt_min (lt_min hr₀ hr₁) (lt_min hr₂ hδ₀)
  have hev_eq : limitingDensity γ A B =ᶠ[𝓝 x₀] fun x : ℝ ↦ Real.pi⁻¹ * (g (x : ℂ)).im := by
    filter_upwards [Metric.ball_mem_nhds x₀ hδ] with x hx_d
    have hx_ns : x ∈ nonsigSet B := hx_nonsig (Metric.mem_ball.mpr
      (lt_of_lt_of_le hx_d ((min_le_right _ _).trans (min_le_left _ _))))
    have hxc_d : dist (x : ℂ) (x₀ : ℂ) < δ := by
      rwa [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, ← Real.dist_eq]
    have hev_z : (fun n ↦ g (upperSeq x n)) =ᶠ[atTop] fun n ↦
        stieltjesM γ A B (upperSeq x n) := by
      filter_upwards [(tendsto_upperSeq_nhds x).eventually
        (Metric.isOpen_ball.mem_nhds hxc_d)] with n hn
      have hmem : (upperSeq x n, stieltjesM γ A B (upperSeq x n)) ∈
          Metric.ball ((x₀ : ℂ), m₀) r₀ := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨lt_of_lt_of_le hn ((min_le_left _ _).trans (min_le_left _ _)),
          hlim₀ (im_upperSeq_pos x n)
            (lt_of_lt_of_le hn ((min_le_right _ _).trans (min_le_right _ _)))⟩
      exact (hball_iff hmem).mp (by
        dsimp [G, K_int]
        rw [← shiftedArg_apply, ← stieltjesM_master_eq hγ.le (im_upperSeq_pos x n), sub_self])
    rw [limitingDensity_apply, tendsto_nhds_unique
      ((tendsto_stieltjesM_nhdsWithin_of_mem_nonsigSet hγ hA0 hB_nd hA2 hx_ns).comp
        (tendsto_upperSeq_nhdsWithin x))
      (((hg_an_ball (lt_of_lt_of_le hxc_d
        ((min_le_left _ _).trans (min_le_right _ _)))).continuousAt.tendsto.comp
        (tendsto_upperSeq_nhds x)).congr' hev_z)]
  exact (analyticAt_const.mul hg_an.im_ofReal).congr hev_eq.symm

/-- Combined density theorem on `nonsigSet B`: boundary Stieltjes convergence, continuity of
`underlineM`, continuous density derivative `f(x) = π⁻¹ Im m̲(x)` of the cumulative distribution
function, and real analyticity wherever `f(x) > 0`. -/
theorem main_density_theorem {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ) (hA0 : A ≠ Measure.dirac 0)
    (hB_nd : ∀ a : ℝ, B ≠ Measure.dirac a) (hA2 : Integrable (fun u : ℝ ↦ u ^ 2) A) :
    (∀ x ∈ nonsigSet B,
        Tendsto (stieltjesM γ A B) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (underlineM γ A B x))) ∧
      ContinuousOn (underlineM γ A B) (nonsigSet B) ∧
      (∀ x ∈ nonsigSet B,
        HasDerivAt (cdf (limitingMeasure γ A B)) (limitingDensity γ A B x) x) ∧
      ContinuousOn (limitingDensity γ A B) (nonsigSet B) ∧
      (∀ x ∈ nonsigSet B, 0 < limitingDensity γ A B x →
        AnalyticAt ℝ (limitingDensity γ A B) x) :=
  ⟨fun _ hx ↦ tendsto_stieltjesM_nhdsWithin_of_mem_nonsigSet hγ hA0 hB_nd hA2 hx,
    continuousOn_underlineM_nonsigSet hγ hA0 hB_nd hA2,
    fun _ hx ↦ hasDerivAt_cdf_limitingMeasure_of_mem_nonsigSet hγ hA0 hB_nd hA2 hx,
    continuousOn_limitingDensity_nonsigSet hγ hA0 hB_nd hA2,
    fun _ hx hp ↦ analyticAt_limitingDensity_of_pos hγ hA0 hB_nd hA2 hx hp⟩


end Papers.arxiv_2408_10068
