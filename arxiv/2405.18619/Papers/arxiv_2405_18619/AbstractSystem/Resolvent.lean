module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Vilmos Komornik, Mauricio
   Sepúlveda, Octavio Vera, "Stability of the Rao-Nakra sandwich beam with a dissipation of
   fractional derivative type: theoretical and numerical study", arXiv:2405.18619v1,
   https://arxiv.org/abs/2405.18619, DOI: https://doi.org/10.1002/mma.10707. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18619.AbstractSystem.Semigroup

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Normed.Operator.Resolvent.NeumannSeries
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.RestrictScalars

/-!
# Spectral Properties and Imaginary-Axis Resolvent Bounds for the Abstract Fractional System

Establishes injectivity of the augmented generator `fractionalDampedGenerator` for all `η ≥ 0`,
failure of `0 ∈ ρ(𝒜)` when `η = 0` on nontrivial spaces, and explicit quantitative imaginary-axis
resolvent estimates for the abstract fractional damped system `\eqref{abstract}` of Ammari,
Komornik, Sepúlveda, and Vera (`arXiv:2405.18619v1`, Sections 4.1–4.2).

## Main declarations

- `Papers.arxiv_2405_18619.ker_fractionalDampedGenerator_eq_bot`: `ker 𝒜 = ⊥` for all `η ≥ 0`.
- `Papers.arxiv_2405_18619.zero_notMem_resolventSet_fractionalDampedGenerator_eta_zero`:
  `0 ∉ ρ(𝒜)` at `η = 0` when `H` is nontrivial.
- `Papers.arxiv_2405_18619.fractionalDampedResolventBound` (`_def`, `_pos`): explicit positive
  constant in the quantitative imaginary-axis resolvent estimate.
- `Papers.arxiv_2405_18619.mem_resolventSet_and_norm_resolvent_imag_le_fractionalDampedGenerator`:
  unified imaginary-axis resolvent bound for every `ω : ℝ` with `0 < η ∨ ω ≠ 0`.
- `Papers.arxiv_2405_18619.resolvent_bound_imag_eta_pos`: `iℝ ⊆ ρ(𝒜)` and
  `‖R(iω, 𝒜)‖ ≤ K * (1 + |ω|) ^ (1 - α)` for `η > 0`.
- `Papers.arxiv_2405_18619.resolvent_bound_imag_eta_zero`: `iℝ \ {0} ⊆ ρ(𝒜)` with
  `‖R(iω, 𝒜)‖ ≤ K₀ * |ω|⁻¹` for `0 < |ω| ≤ 1` and `‖R(iω, 𝒜)‖ ≤ K₁ * |ω| ^ (1 - α)` for `1 ≤ |ω|`
  when `η = 0`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped NNReal Topology InnerProductSpace

namespace Papers.arxiv_2405_18619

open TauCeti.Semigroups

/-! ### Section 1: Explicit resolvent bound constant -/

section ResolventBoundConstant

/-- Explicit positive constant `K(α, c₀, r)` appearing in the quantitative imaginary-axis
resolvent bound for `fractionalDampedGenerator`. -/
@[expose]
def fractionalDampedResolventBound (α c₀ r : ℝ) : ℝ :=
  ((8 + 3 * c₀⁻¹ ^ 2) * (2 * Real.sqrt 2 / Real.sin (α * Real.pi / 2)) +
    10 * c₀⁻¹ ^ 2 + 3) * (r ^ (1 - α) + r ^ (-(1 : ℝ)))

/-- Definitional unfolding of `fractionalDampedResolventBound`. -/
theorem fractionalDampedResolventBound_def (α c₀ r : ℝ) :
    fractionalDampedResolventBound α c₀ r =
      ((8 + 3 * c₀⁻¹ ^ 2) * (2 * Real.sqrt 2 / Real.sin (α * Real.pi / 2)) +
        10 * c₀⁻¹ ^ 2 + 3) * (r ^ (1 - α) + r ^ (-(1 : ℝ))) :=
  (rfl)

/-- Positivity of `fractionalDampedResolventBound α c₀ r` for `0 < α < 1`, `c₀ > 0`, and
`r > 0`. -/
theorem fractionalDampedResolventBound_pos {α c₀ r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hc₀ : 0 < c₀) (hr : 0 < r) :
    0 < fractionalDampedResolventBound α c₀ r := by
  have hsin : 0 < Real.sin (α * Real.pi / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  rw [fractionalDampedResolventBound_def]
  positivity

end ResolventBoundConstant

/-! ### Section 2: Kernel, zero in the spectrum at `η = 0`, and imaginary-axis resolvent bounds -/

section SpectralAndResolvent

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma pos_of_sq_pos_nonneg {x : ℝ} (hx : 0 < x ^ 2) (hnn : 0 ≤ x) : 0 < x :=
  lt_of_le_of_ne hnn fun h0 ↦ by rw [← h0] at hx; norm_num at hx

private lemma re_inner_self_eq_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) x

private lemma complex_inner_self_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  simp [inner_self_eq_norm_sq_to_K]

private lemma l2_norm_sq_eq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : Lp E 2 (volume : Measure ℝ)) : ‖f‖ ^ 2 = ∫ ξ : ℝ, ‖f ξ‖ ^ 2 := by
  rw [← re_inner_self_eq_norm_sq f, L2.inner_def,
    show (∫ ξ : ℝ, ⟪f ξ, f ξ⟫_ℂ) = ((∫ ξ : ℝ, ‖f ξ‖ ^ 2 : ℝ) : ℂ) by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (ae_of_all _ fun ξ ↦ by
        dsimp only; rw [complex_inner_self_eq_ofReal_norm_sq]),
    Complex.ofReal_re]

private lemma l2_norm_sq_eq_integral_real (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖f‖ ^ 2 = ∫ ξ : ℝ, ‖f ξ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq f, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun ξ ↦ by dsimp only; rw [real_inner_self_eq_norm_sq])

private lemma imag_re_add_pos_or_im_ne_zero {η ω : ℝ} (hηω : 0 < η ∨ ω ≠ 0) :
    0 < ((ω : ℂ) * Complex.I).re + η ∨ ((ω : ℂ) * Complex.I).im ≠ 0 := by
  rcases hηω with h | h <;> [exact Or.inl (by simp [h]); exact Or.inr (by simp [h])]

private lemma norm_add_imag_sq (η ω : ℝ) :
    ‖(η : ℂ) + (ω : ℂ) * Complex.I‖ ^ 2 = η ^ 2 + ω ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]

private lemma norm_add_imag_pos {η ω : ℝ} (hηω : 0 < η ∨ ω ≠ 0) :
    0 < ‖(η : ℂ) + (ω : ℂ) * Complex.I‖ :=
  pos_of_sq_pos_nonneg (by rw [norm_add_imag_sq]; rcases hηω with h | h <;> positivity)
    (norm_nonneg _)

private def mbodjeResolventPart {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ω : ℝ} (hηω : 0 < η ∨ ω ≠ 0) (w : E) :
    Lp E 2 (volume : Measure ℝ) :=
  (memLp_mbodjeResolvent_smul (η := η) (z := (ω : ℂ) * Complex.I) hα0 hα1
    (imag_re_add_pos_or_im_ne_zero hηω) w).toLp _

private lemma mbodjeResolventPart_ae_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ω : ℝ} (hηω : 0 < η ∨ ω ≠ 0) (w : E) :
    ∀ᵐ ξ ∂volume, (((ω : ℂ) * Complex.I) + ((ξ ^ 2 + η : ℝ) : ℂ)) •
        mbodjeResolventPart hα0 hα1 hηω w ξ = (mbodjeWeight α ξ : ℝ) • w :=
  memLp_mbodjeResolvent_toLp_ae_eq hα0 hα1 (imag_re_add_pos_or_im_ne_zero hηω) w

private lemma integrable_sq_add_eta_mul_norm_sq_local {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (η : ℝ) {Φ : Lp E 2 (volume : Measure ℝ)}
    (hξΦ : MemLp (fun ξ : ℝ ↦ ξ • Φ ξ) 2 volume) :
    Integrable (fun ξ : ℝ ↦ (ξ ^ 2 + η) * ‖Φ ξ‖ ^ 2) volume := by
  have hΦ2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable Φ)).mp (Lp.memLp Φ)
  have hξ2 := (memLp_two_iff_integrable_sq_norm hξΦ.aestronglyMeasurable).mp hξΦ
  refine (hξ2.add (hΦ2.const_mul η)).congr (ae_of_all _ fun ξ ↦ ?_)
  change ‖ξ • Φ ξ‖ ^ 2 + η * ‖Φ ξ‖ ^ 2 = (ξ ^ 2 + η) * ‖Φ ξ‖ ^ 2
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

/-- Injectivity of `fractionalDampedGenerator`: `ker 𝒜 = ⊥` for all `η ≥ 0`. -/
theorem ker_fractionalDampedGenerator_eq_bot {j : V →L[ℂ] H} (hj : Function.Injective j)
    {L : V →ₗ.[ℂ] H} (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 ≤ η) :
    LinearPMap.ker (fractionalDampedGenerator hj L hα0 hα1 η) = ⊥ := by
  rw [LinearPMap.ker_eq_bot']; intro X hAX
  obtain ⟨u, v, Φ, hX_eq, _, hpos, hvel, hdiff_ae⟩ :=
    exists_triple_of_mem_fractionalDampedGenerator_domain hj L hα0 hα1 η X
  have hv0 : v = 0 := by simpa [hAX] using hpos.symm
  have hΦ0 : Φ = 0 := by
    apply Lp.ext
    have hAx0 : (fractionalDampedGenerator hj L hα0 hα1 η X).diff = 0 := by rw [hAX]; rfl
    have hne0 : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hdiff_ae, Lp.coeFn_zero H 2 volume, hne0] with ξ hξ h0 hne
    have hdiff0 : (fractionalDampedGenerator hj L hα0 hα1 η X).diff ξ = 0 := by rw [hAx0]; exact h0
    rw [hv0, map_zero, smul_zero, add_zero] at hξ
    have hpos_r : 0 < ξ ^ 2 + η := by have : 0 < ξ ^ 2 := sq_pos_of_ne_zero hne; linarith
    have hcoef : -((ξ ^ 2 + η : ℝ) : ℂ) ≠ 0 :=
      neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hpos_r.ne')
    rw [h0, Pi.zero_apply]; exact (smul_eq_zero.mp (hξ.symm.trans hdiff0)).resolve_left hcoef
  have hLu0 : L u = 0 := by
    have hvel0 : (fractionalDampedGenerator hj L hα0 hα1 η X).vel = 0 := by rw [hAX]; rfl
    have hint0 : (∫ ξ : ℝ, mbodjeWeight α ξ • Φ ξ) = 0 := by
      rw [hΦ0]
      exact (integral_congr_ae ((Lp.coeFn_zero H 2 volume).mono fun ξ hξ ↦ by
        change mbodjeWeight α ξ • (0 : Lp H 2 volume) ξ = 0
        rw [hξ, Pi.zero_apply, smul_zero])).trans (integral_zero ℝ H)
    rw [hint0, smul_zero, sub_zero, hvel0] at hvel
    exact neg_eq_zero.mp hvel.symm
  have hu0 : (u : V) = 0 := by
    have h0 := congrArg Complex.re (hL_symm u (u : V))
    rw [hLu0, inner_zero_right, Complex.zero_re, re_inner_self_eq_norm_sq] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0.symm)
  exact Subtype.ext <| by rw [hX_eq, hu0, hv0, map_zero, hΦ0]; rfl

/-- At `η = 0`, if `H` is nontrivial then `0 ∉ ρ(𝒜)`. -/
theorem zero_notMem_resolventSet_fractionalDampedGenerator_eta_zero [Nontrivial H]
    {j : V →L[ℂ] H} (hj : Function.Injective j) (L : V →ₗ.[ℂ] H)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (0 : ℂ) ∉ LinearPMap.resolventSet (fractionalDampedGenerator hj L hα0 hα1 0) := by
  intro h0; obtain ⟨e, he⟩ := exists_ne (0 : H)
  let hfun : ℝ → H :=
    (Ioo (0 : ℝ) 1).indicator (fun _ ↦ e) - (Ioo (-1 : ℝ) 0).indicator (fun _ ↦ e)
  have hh_mem : MemLp hfun 2 volume :=
    (memLp_indicator_const 2 measurableSet_Ioo.nullMeasurableSet e
      (Or.inr measure_Ioo_lt_top.ne)).sub
      (memLp_indicator_const 2 measurableSet_Ioo.nullMeasurableSet e (Or.inr measure_Ioo_lt_top.ne))
  obtain ⟨X, hXeq⟩ := (LinearPMap.smul_sub_bijective h0).surjective
    (⟨0, 0, hh_mem.toLp _⟩ : FractionalDampedSpace V H α hα0 hα1)
  obtain ⟨_, v, Φ, _, _, _, _, hdiff_ae⟩ :=
    exists_triple_of_mem_fractionalDampedGenerator_domain hj L hα0 hα1 0 X
  have hneg_diff : -(fractionalDampedGenerator hj L hα0 hα1 0 X).diff = hh_mem.toLp _ := by
    simpa using congrArg FractionalDampedSpace.diff hXeq
  have hrel : ∀ᵐ ξ ∂volume, ((ξ ^ 2 : ℝ) : ℂ) • Φ ξ - (mbodjeWeight α ξ : ℝ) • j v = hfun ξ := by
    filter_upwards [hdiff_ae, hh_mem.coeFn_toLp,
      Lp.coeFn_neg (fractionalDampedGenerator hj L hα0 hα1 0 X).diff] with ξ hξ hh hneg
    have hneg' : -((fractionalDampedGenerator hj L hα0 hα1 0 X).diff ξ) = hh_mem.toLp _ ξ := by
      rw [← hneg_diff]; exact hneg.symm
    rw [hh, hξ, add_zero, neg_add, neg_smul, neg_neg] at hneg'
    simpa [sub_eq_add_neg] using hneg'
  have hrel_neg : ∀ᵐ ξ ∂volume,
      ((ξ ^ 2 : ℝ) : ℂ) • Φ (-ξ) - (mbodjeWeight α ξ : ℝ) • j v = -hfun ξ := by
    filter_upwards [(Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
      hrel] with ξ hξ
    rw [neg_sq, mbodjeWeight_neg] at hξ
    have hh_odd : hfun (-ξ) = -hfun ξ := by
      dsimp only [hfun, Pi.sub_apply]
      have h1 : (-ξ ∈ Ioo (0 : ℝ) 1) ↔ (ξ ∈ Ioo (-1 : ℝ) 0) :=
        ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
      have h2 : (-ξ ∈ Ioo (-1 : ℝ) 0) ↔ (ξ ∈ Ioo (0 : ℝ) 1) :=
        ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
      by_cases ha : ξ ∈ Ioo (0 : ℝ) 1 <;> by_cases hb : ξ ∈ Ioo (-1 : ℝ) 0
      · exfalso; linarith [ha.1, hb.2]
      · simp [h1.not.mpr hb, h2.mpr ha, ha, hb]
      · simp [h1.mpr hb, h2.not.mpr ha, ha, hb]
      · simp [h1.not.mpr hb, h2.not.mpr ha, ha, hb]
    rwa [hh_odd] at hξ
  have hdiff_l2 : Integrable (fun ξ : ℝ ↦ ‖Φ ξ - Φ (-ξ)‖ ^ 2) volume := by
    have h1 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable Φ)).mp (Lp.memLp Φ)
    have h2 : Integrable (fun ξ : ℝ ↦ ‖Φ (-ξ)‖ ^ 2) volume :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
        (Homeomorph.neg ℝ).measurableEmbedding |>.mpr h1
    refine ((h1.add h2).const_mul 2).mono'
      (((Lp.aestronglyMeasurable Φ).sub ((Lp.aestronglyMeasurable Φ).comp_measurePreserving
        (Measure.measurePreserving_neg _))).norm.pow 2) (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (Φ ξ) (Φ (-ξ))) 2
    change ‖Φ ξ - Φ (-ξ)‖ ^ 2 ≤ 2 * (‖Φ ξ‖ ^ 2 + ‖Φ (-ξ)‖ ^ 2)
    nlinarith [sq_nonneg (‖Φ ξ‖ - ‖Φ (-ξ)‖)]
  have hbad : IntegrableOn (fun ξ : ℝ ↦ ξ ^ (-(4 : ℝ))) (Ioo 0 1) := by
    have he_pos : 0 < ‖e‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr he)
    refine (hdiff_l2.integrableOn.const_mul (4 * ‖e‖ ^ 2)⁻¹).mono'
      ((continuousOn_id.rpow_const fun ξ (hξ : ξ ∈ Ioo 0 1) ↦
        Or.inl hξ.1.ne').aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (hrel.and hrel_neg)] with ξ hξ ⟨h1, h2⟩
    have hsub : ((ξ ^ 2 : ℝ) : ℂ) • (Φ ξ - Φ (-ξ)) = (2 : ℝ) • e := by
      have hhξ : hfun ξ = e := by
        have hnot : ξ ∉ Ioo (-1 : ℝ) 0 := fun hc ↦ by linarith [hξ.1, hc.2]
        simp [hfun, hξ, hnot]
      rw [hhξ] at h1 h2
      rw [smul_sub, show ((ξ ^ 2 : ℝ) : ℂ) • Φ ξ - ((ξ ^ 2 : ℝ) : ℂ) • Φ (-ξ) =
        (((ξ ^ 2 : ℝ) : ℂ) • Φ ξ - (mbodjeWeight α ξ : ℝ) • j v) -
          (((ξ ^ 2 : ℝ) : ℂ) • Φ (-ξ) - (mbodjeWeight α ξ : ℝ) • j v) by abel,
        h1, h2, sub_neg_eq_add, two_smul]
    have hnorm := congrArg norm hsub
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ξ), norm_smul,
      Real.norm_of_nonneg zero_le_two] at hnorm
    have hξ0 : 0 < ξ := hξ.1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hξ0.le _)]
    have hsq_eq : ‖Φ ξ - Φ (-ξ)‖ ^ 2 = 4 * ‖e‖ ^ 2 * ξ ^ (-(4 : ℝ)) := by
      have hmul : (ξ ^ 2 * ‖Φ ξ - Φ (-ξ)‖) ^ 2 = (2 * ‖e‖) ^ 2 := by rw [hnorm]
      have hξ4 : ξ ^ (4 : ℝ) = (ξ ^ 2) ^ 2 := by
        have h1' : (ξ ^ (4 : ℝ)) = ξ ^ (4 : ℕ) := Real.rpow_natCast ξ 4
        rw [h1']; ring
      rw [Real.rpow_neg hξ0.le, hξ4]
      rw [mul_pow, mul_pow] at hmul
      have hne4 : (ξ ^ 2) ^ 2 ≠ 0 := by positivity
      field_simp [hne4]; linarith
    change ξ ^ (-(4 : ℝ)) ≤ (4 * ‖e‖ ^ 2)⁻¹ * ‖Φ ξ - Φ (-ξ)‖ ^ 2
    rw [hsq_eq]; field_simp [he_pos.ne']; exact le_rfl
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hbad; norm_num at hbad

private lemma sin_mul_rpow_le_re_cpow_add_imag {α η ω : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hη : 0 ≤ η) (hηω : 0 < η ∨ ω ≠ 0) :
    Real.sin (α * Real.pi / 2) * ‖(η : ℂ) + (ω : ℂ) * Complex.I‖ ^ (α - 1) ≤
      (((η : ℂ) + (ω : ℂ) * Complex.I) ^ ((α - 1 : ℝ) : ℂ)).re := by
  set w : ℂ := (η : ℂ) + (ω : ℂ) * Complex.I
  have hw_ne : w ≠ 0 := by
    intro h0
    have hre : η = 0 := by simpa [w] using congrArg Complex.re h0
    have him : ω = 0 := by simpa [w] using congrArg Complex.im h0
    rcases hηω with hpos | hne
    · linarith
    · exact hne him
  have harg : |w.arg| ≤ Real.pi / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.mpr (by simp [w, hη])
  have hre_eq : (w ^ ((α - 1 : ℝ) : ℂ)).re = ‖w‖ ^ (α - 1) * Real.cos ((1 - α) * |w.arg|) := by
    rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.exp_re, Complex.mul_re, Complex.mul_im,
      Complex.log_re, Complex.log_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      mul_zero, zero_add, ← Real.rpow_def_of_pos (norm_pos_iff.mpr hw_ne)]
    congr 1; rw [show w.arg * (α - 1) = -((1 - α) * w.arg) by ring, Real.cos_neg]
    rcases le_total 0 w.arg with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
  rw [hre_eq, mul_comm]; have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hcos : Real.sin (α * Real.pi / 2) ≤ Real.cos ((1 - α) * |w.arg|) := by
    rw [← Real.cos_pi_div_two_sub,
      show Real.pi / 2 - α * Real.pi / 2 = (1 - α) * (Real.pi / 2) by ring]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg h1α.le (abs_nonneg _))
      (by nlinarith [Real.pi_pos]) (mul_le_mul_of_nonneg_left harg h1α.le)
  exact mul_le_mul_of_nonneg_left hcos (Real.rpow_nonneg (norm_nonneg w) _)

private lemma sq_add_eta_div_norm_sq_le {η ω : ℝ} (hη : 0 ≤ η) (hηω : 0 < η ∨ ω ≠ 0) (ξ : ℝ) :
    (ξ ^ 2 + η) / ‖((ω : ℂ) * Complex.I) + ((ξ ^ 2 + η : ℝ) : ℂ)‖ ^ 2 ≤
      Real.sqrt 2 / ‖(η : ℂ) + (ω : ℂ) * Complex.I‖ := by
  set a : ℝ := ξ ^ 2 + η; have ha : η ≤ a := by dsimp [a]; linarith [sq_nonneg ξ]
  set r : ℝ := ‖(η : ℂ) + (ω : ℂ) * Complex.I‖
  have hr_sq : r ^ 2 = η ^ 2 + ω ^ 2 := by
    dsimp [r]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hr_pos : 0 < r :=
    pos_of_sq_pos_nonneg (by rw [hr_sq]; rcases hηω with h | h <;> positivity) (norm_nonneg _)
  have hden_eq : ‖((ω : ℂ) * Complex.I) + ((a : ℝ) : ℂ)‖ ^ 2 = a ^ 2 + ω ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hden_pos : 0 < a ^ 2 + ω ^ 2 := by
    rcases hηω with h | h
    · have : 0 < a := h.trans_le ha; positivity
    · positivity
  rw [hden_eq, div_le_div_iff₀ hden_pos hr_pos]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, hr_sq]
  have haη : η ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hη ha 2
  nlinarith [sq_nonneg (a ^ 2 - ω ^ 2), sq_nonneg a, sq_nonneg ω]

private lemma inv_norm_sq_add_imag_le {η ω : ℝ} (hη : 0 ≤ η) (hηω : 0 < η ∨ ω ≠ 0) (ξ : ℝ) :
    (‖((ω : ℂ) * Complex.I) + ((ξ ^ 2 + η : ℝ) : ℂ)‖ ^ 2)⁻¹ ≤ 2 / (ξ ^ 2 + η + |ω|) ^ 2 := by
  have hden_eq : ‖((ω : ℂ) * Complex.I) + ((ξ ^ 2 + η : ℝ) : ℂ)‖ ^ 2 =
      (ξ ^ 2 + η) ^ 2 + ω ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hpos1 : 0 < (ξ ^ 2 + η) ^ 2 + ω ^ 2 := by rcases hηω with h | h <;> positivity
  have hpos2 : 0 < ξ ^ 2 + η + |ω| := by
    rcases hηω with h | h
    · positivity
    · have : 0 < |ω| := abs_pos.mpr h; positivity
  rw [hden_eq, ← one_div, div_le_div_iff₀ hpos1 (by positivity)]
  nlinarith [sq_nonneg (ξ ^ 2 + η - |ω|), sq_abs ω]

private lemma norm_add_imag_le_add_abs {η ω : ℝ} (hη : 0 ≤ η) :
    ‖(η : ℂ) + (ω : ℂ) * Complex.I‖ ≤ η + |ω| :=
  (norm_add_le _ _).trans_eq (by simp [abs_of_nonneg hη])

private lemma integrable_and_integral_mbodjeWeight_sq_div_norm_sq_imag_le
    {α η ω : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 ≤ η) (hηω : 0 < η ∨ ω ≠ 0) :
    Integrable (fun ξ : ℝ ↦ (mbodjeWeight α ξ) ^ 2 /
        ‖((ω : ℂ) * Complex.I) + ((ξ ^ 2 + η : ℝ) : ℂ)‖ ^ 2) volume ∧
      ∫ ξ : ℝ, (mbodjeWeight α ξ) ^ 2 / ‖((ω : ℂ) * Complex.I) + ((ξ ^ 2 + η : ℝ) : ℂ)‖ ^ 2 ≤
        2 * (1 - α) * ‖(η : ℂ) + (ω : ℂ) * Complex.I‖ ^ (α - 2) / mbodjeConstant α := by
  set r : ℝ := ‖(η : ℂ) + (ω : ℂ) * Complex.I‖
  have hr_sq : r ^ 2 = η ^ 2 + ω ^ 2 := by
    dsimp [r]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hr_pos : 0 < r :=
    pos_of_sq_pos_nonneg (by rw [hr_sq]; rcases hηω with h | h <;> positivity) (norm_nonneg _)
  have hηω_pos : 0 < η + |ω| := hr_pos.trans_le (norm_add_imag_le_add_abs hη)
  have hμ_pos : 0 < mbodjeConstant α := mbodjeConstant_pos hα0 hα1
  have hbase_int :
      Integrable (fun ξ : ℝ ↦ (mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + η + |ω|) ^ 2) volume :=
    ((integrable_mbodjeWeight_sq_div_sq_add hα0 hα1 hηω_pos).const_mul (η + |ω|)⁻¹).mono'
      ((((measurable_mbodjeWeight α).pow_const 2).div
        (((measurable_id.pow_const 2).add_const η).add_const |ω| |>.pow_const
          2)).aestronglyMeasurable)
      (ae_of_all _ fun ξ ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        have hfrac : 1 / (ξ ^ 2 + η + |ω|) ^ 2 ≤ (η + |ω|)⁻¹ / (ξ ^ 2 + (η + |ω|)) := by
          have hpos_den : 0 < ξ ^ 2 + η + |ω| := by linarith [sq_nonneg ξ]
          rw [div_le_div_iff₀ (pow_pos hpos_den 2) (by linarith [sq_nonneg ξ])]
          have h1 : (η + |ω|) * ((η + |ω|)⁻¹ * (ξ ^ 2 + η + |ω|) ^ 2) =
              (ξ ^ 2 + η + |ω|) ^ 2 := by field_simp [hηω_pos.ne']
          nlinarith [sq_nonneg ξ]
        calc (mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + η + |ω|) ^ 2
            = (mbodjeWeight α ξ) ^ 2 * (1 / (ξ ^ 2 + η + |ω|) ^ 2) := by ring
          _ ≤ (mbodjeWeight α ξ) ^ 2 * ((η + |ω|)⁻¹ / (ξ ^ 2 + (η + |ω|))) := by gcongr
          _ = (η + |ω|)⁻¹ * ((mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + (η + |ω|))) := by ring)
  have hw_int : Integrable (fun ξ : ℝ ↦ (mbodjeWeight α ξ) ^ 2 /
      ‖((ω : ℂ) * Complex.I) + ((ξ ^ 2 + η : ℝ) : ℂ)‖ ^ 2) volume :=
    (hbase_int.const_mul 2).mono'
      ((((measurable_mbodjeWeight α).pow_const 2).div
        ((measurable_const.add (Complex.continuous_ofReal.measurable.comp
          ((measurable_id.pow_const 2).add_const η))).norm.pow_const 2)).aestronglyMeasurable)
      (ae_of_all _ fun ξ ↦ by
        rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
        exact (mul_le_mul_of_nonneg_left (inv_norm_sq_add_imag_le hη hηω ξ)
          (sq_nonneg _)).trans_eq (by ring))
  refine ⟨hw_int, ?_⟩
  have hstep : ∫ ξ : ℝ, (mbodjeWeight α ξ) ^ 2 /
        ‖((ω : ℂ) * Complex.I) + ((ξ ^ 2 + η : ℝ) : ℂ)‖ ^ 2 ≤
      2 * ∫ ξ : ℝ, (mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + η + |ω|) ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono hw_int (hbase_int.const_mul 2) fun ξ ↦ by
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left (inv_norm_sq_add_imag_le hη hηω ξ) (sq_nonneg _)).trans_eq
        (by ring)
  have heq_int : ∫ ξ : ℝ, (mbodjeWeight α ξ) ^ 2 / (ξ ^ 2 + η + |ω|) ^ 2 =
      (1 - α) * (η + |ω|) ^ (α - 2) / mbodjeConstant α := by
    rw [eq_div_iff hμ_pos.ne', mul_comm]
    exact integral_mbodjeWeight_sq_div_sq_add_eta_sq hα0 hα1 (by linarith)
  have hrpow : (η + |ω|) ^ (α - 2) ≤ r ^ (α - 2) :=
    Real.rpow_le_rpow_of_nonpos hr_pos (norm_add_imag_le_add_abs hη) (by linarith)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  calc _ ≤ 2 * ((1 - α) * (η + |ω|) ^ (α - 2) / mbodjeConstant α) := by
        rw [← heq_int]; exact hstep
    _ ≤ 2 * ((1 - α) * r ^ (α - 2) / mbodjeConstant α) := by gcongr
    _ = 2 * (1 - α) * r ^ (α - 2) / mbodjeConstant α := by ring

section QuantitativeResolvent

private lemma mem_resolventSet_fractionalDamped_of_re_pos [CompleteSpace V] [CompleteSpace H]
    {j : V →L[ℂ] H} (hj : Function.Injective j)
    {L : V →ₗ.[ℂ] H} (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    (hL_surj : Function.Surjective L) {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 ≤ η)
    {z : ℂ} (hz : 0 < z.re) :
    z ∈ LinearPMap.resolventSet (fractionalDampedGenerator hj L hα0 hα1 η) := by
  set A := fractionalDampedGenerator hj L hα0 hα1 η
  have hA_diss : ∀ U : A.domain, (⟪A U, (U : FractionalDampedSpace V H α hα0 hα1)⟫_ℂ).re ≤ 0 :=
    fun U ↦ by
      rw [re_inner_fractionalDampedGenerator_self hj hL_symm hα0 hα1 η U]
      have hμ := (mbodjeConstant_pos hα0 hα1).le
      have hint_nn : 0 ≤ ∫ ξ : ℝ, (ξ ^ 2 + η) *
          ‖(U : FractionalDampedSpace V H α hα0 hα1).diff ξ‖ ^ 2 :=
        integral_nonneg fun ξ ↦ mul_nonneg (by positivity) (sq_nonneg _)
      nlinarith
  have hA_m := isMDissipative_fractionalDampedGenerator hj hL_symm hL_surj hα0 hα1 hη
  have hbound : ∀ (w : ℂ) (_ : 0 < w.re) (x : A.domain),
      w.re * ‖(x : FractionalDampedSpace V H α hα0 hα1)‖ ≤
        ‖w • (x : FractionalDampedSpace V H α hα0 hα1) - A x‖ := fun w hw x ↦ by
    by_cases hx : (x : FractionalDampedSpace V H α hα0 hα1) = 0
    · rw [hx, norm_zero, mul_zero]; exact norm_nonneg _
    · have h1 : w.re * ‖(x : FractionalDampedSpace V H α hα0 hα1)‖ ^ 2 ≤
          (⟪(x : FractionalDampedSpace V H α hα0 hα1),
            w • (x : FractionalDampedSpace V H α hα0 hα1) - A x⟫_ℂ).re := by
        rw [inner_sub_right, inner_smul_right, complex_inner_self_eq_ofReal_norm_sq,
          Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          ← inner_conj_symm (x : FractionalDampedSpace V H α hα0 hα1) (A x), Complex.conj_re]
        linarith [hA_diss x]
      have h2 := (Complex.re_le_norm _).trans (norm_inner_le_norm
        (x : FractionalDampedSpace V H α hα0 hα1)
        (w • (x : FractionalDampedSpace V H α hα0 hα1) - A x))
      nlinarith [norm_pos_iff.mpr hx]
  set σ : ℝ := z.re
  have hσ_mem : (σ : ℂ) ∈ LinearPMap.resolventSet A := by
    simpa only [Complex.coe_algebraMap] using
      (LinearPMap.mem_resolventSet_restrictScalars_iff (A := A) (mu := σ)).mp
        (hA_m.mem_resolventSet hz)
  have hstep : ∀ n : ℕ, ∀ t : ℝ, |t| ≤ (n : ℝ) * (σ / 2) →
      ((σ : ℂ) + (t : ℂ) * Complex.I) ∈ LinearPMap.resolventSet A := by
    intro n; induction n with
    | zero =>
      intro t ht; have ht0 : t = 0 := abs_nonpos_iff.mp (by simpa using ht)
      rw [ht0, Complex.ofReal_zero, zero_mul, add_zero]; exact hσ_mem
    | succ n ih =>
      intro t ht
      by_cases hle : |t| ≤ (n : ℝ) * (σ / 2)
      · exact ih t hle
      · push Not at hle
        set t' : ℝ :=
          if σ / 2 < t then t - σ / 2 else if t < -(σ / 2) then t + σ / 2 else 0
        have hnn : 0 ≤ (n : ℝ) * (σ / 2) := by positivity
        have ht'_le : |t'| ≤ (n : ℝ) * (σ / 2) := by
          push_cast at ht
          have hadd : ((n : ℝ) + 1) * (σ / 2) = (n : ℝ) * (σ / 2) + σ / 2 := by ring
          dsimp only [t']; split_ifs with h1 h2
          · rw [abs_of_pos (by linarith)]; rw [abs_of_pos (by linarith)] at ht; linarith
          · rw [abs_of_neg (by linarith)]; rw [abs_of_neg (by linarith)] at ht; linarith
          · simpa using hnn
        have hdiff : |t - t'| ≤ σ / 2 := by
          dsimp only [t']; split_ifs with h1 h2
          · rw [show t - (t - σ / 2) = σ / 2 by ring, abs_of_pos (by positivity)]
          · rw [show t - (t + σ / 2) = -(σ / 2) by ring, abs_neg, abs_of_pos (by positivity)]
          · rw [sub_zero, abs_le]; constructor <;> linarith
        set lam : ℂ := (σ : ℂ) + (t' : ℂ) * Complex.I
        set mu : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
        have hlam_mem := ih t' ht'_le
        have hlam_norm : ‖LinearPMap.resolvent A lam‖ ≤ σ⁻¹ :=
          (LinearPMap.isResolventAt_resolvent hlam_mem).norm_le_inv hz
            (by simpa [lam, σ] using hbound lam (by simp [lam, σ, hz]))
        have hq : ‖mu - lam‖ * ‖LinearPMap.resolvent A lam‖ < 1 := by
          have hsub : mu - lam = ((t - t' : ℝ) : ℂ) * Complex.I := by
            dsimp only [lam, mu]; push_cast; ring
          rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
          calc |t - t'| * ‖LinearPMap.resolvent A lam‖ ≤ σ / 2 * σ⁻¹ :=
                mul_le_mul hdiff hlam_norm (norm_nonneg _) (by positivity)
            _ = 1 / 2 := by field_simp [hz.ne']
            _ < 1 := by norm_num
        exact TauCeti.LinearPMap.mem_resolventSet_of_norm_mul_lt_one hlam_mem hq
  obtain ⟨n, hn⟩ := exists_nat_gt (|z.im| / (σ / 2))
  rw [← Complex.re_add_im z]
  exact hstep n z.im (by linarith [(div_lt_iff₀ (show 0 < σ / 2 by positivity)).mp hn])

private lemma mem_resolventSet_and_norm_resolvent_le_of_imag_lower_bound_fractional
    [CompleteSpace V] [CompleteSpace H] {j : V →L[ℂ] H} (hj : Function.Injective j)
    {L : V →ₗ.[ℂ] H} (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    (hL_surj : Function.Surjective L) {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 ≤ η)
    (ω : ℝ) {K : ℝ} (hK : 0 < K)
    (hlb : ∀ X : (fractionalDampedGenerator hj L hα0 hα1 η).domain,
      ‖(X : FractionalDampedSpace V H α hα0 hα1)‖ ≤
        K * ‖((ω : ℂ) * Complex.I) • (X : FractionalDampedSpace V H α hα0 hα1) -
          fractionalDampedGenerator hj L hα0 hα1 η X‖) :
    ((ω : ℂ) * Complex.I) ∈ LinearPMap.resolventSet (fractionalDampedGenerator hj L hα0 hα1 η) ∧
      ‖LinearPMap.resolvent (fractionalDampedGenerator hj L hα0 hα1 η)
        ((ω : ℂ) * Complex.I)‖ ≤ K := by
  set A := fractionalDampedGenerator hj L hα0 hα1 η
  set σ : ℝ := 1 / (4 * K)
  have hσ_pos : 0 < σ := by positivity
  set z : ℂ := (σ : ℂ) + (ω : ℂ) * Complex.I
  have hz_mem : z ∈ A.resolventSet :=
    mem_resolventSet_fractionalDamped_of_re_pos hj hL_symm hL_surj hα0 hα1 hη
      (by simp [z, hσ_pos])
  have hRz_norm : ‖LinearPMap.resolvent A z‖ ≤ (4 / 3) * K := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    let x : A.domain := ⟨LinearPMap.resolvent A z y, LinearPMap.resolvent_mem_domain hz_mem y⟩
    have hx_eq : ((ω : ℂ) * Complex.I) • (x : FractionalDampedSpace V H α hα0 hα1) - A x =
        y - (σ : ℂ) • (x : FractionalDampedSpace V H α hα0 hα1) := by
      have h2 : z • (x : FractionalDampedSpace V H α hα0 hα1) - A x = y :=
        LinearPMap.smul_sub_apply_resolvent hz_mem y
      calc ((ω : ℂ) * Complex.I) • (x : FractionalDampedSpace V H α hα0 hα1) - A x
          = (z • (x : FractionalDampedSpace V H α hα0 hα1) - A x) -
              (σ : ℂ) • (x : FractionalDampedSpace V H α hα0 hα1) := by
            simp only [z, add_smul]; abel
        _ = y - (σ : ℂ) • (x : FractionalDampedSpace V H α hα0 hα1) := by rw [h2]
    have h1 := hlb x
    rw [hx_eq] at h1
    have h2 : ‖y - (σ : ℂ) • (x : FractionalDampedSpace V H α hα0 hα1)‖ ≤
        ‖y‖ + σ * ‖(x : FractionalDampedSpace V H α hα0 hα1)‖ :=
      (norm_sub_le _ _).trans <| by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le]
    have hKσ : K * σ = 1 / 4 := by dsimp [σ]; field_simp
    have h3 : ‖(x : FractionalDampedSpace V H α hα0 hα1)‖ ≤
        K * ‖y‖ + (1 / 4) * ‖(x : FractionalDampedSpace V H α hα0 hα1)‖ := by
      calc ‖(x : FractionalDampedSpace V H α hα0 hα1)‖
          ≤ K * (‖y‖ + σ * ‖(x : FractionalDampedSpace V H α hα0 hα1)‖) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 hK.le)
        _ = K * ‖y‖ + (K * σ) * ‖(x : FractionalDampedSpace V H α hα0 hα1)‖ := by ring
        _ = K * ‖y‖ + (1 / 4) * ‖(x : FractionalDampedSpace V H α hα0 hα1)‖ := by rw [hKσ]
    linarith
  have hdist : ‖(ω : ℂ) * Complex.I - z‖ * ‖LinearPMap.resolvent A z‖ < 1 := by
    have hsub : ‖(ω : ℂ) * Complex.I - z‖ = σ := by
      rw [show (ω : ℂ) * Complex.I - z = -(σ : ℂ) by dsimp [z]; ring, norm_neg,
        Complex.norm_real, Real.norm_of_nonneg hσ_pos.le]
    rw [hsub]
    calc σ * ‖LinearPMap.resolvent A z‖ ≤ σ * ((4 / 3) * K) := by gcongr
      _ = 1 / 3 := by dsimp [σ]; field_simp
      _ < 1 := by norm_num
  have hiω_mem : (ω : ℂ) * Complex.I ∈ A.resolventSet :=
    TauCeti.LinearPMap.mem_resolventSet_of_norm_mul_lt_one hz_mem hdist
  refine ⟨hiω_mem, ContinuousLinearMap.opNorm_le_bound _ hK.le fun y ↦ ?_⟩
  let x : A.domain := ⟨LinearPMap.resolvent A ((ω : ℂ) * Complex.I) y,
    LinearPMap.resolvent_mem_domain hiω_mem y⟩
  have h1 := hlb x
  have h2 : ((ω : ℂ) * Complex.I) • (x : FractionalDampedSpace V H α hα0 hα1) - A x = y :=
    LinearPMap.smul_sub_apply_resolvent hiω_mem y
  rwa [h2] at h1

private lemma resolvent_diff_split_ae {j : V →L[ℂ] H} (hj : Function.Injective j)
    (L : V →ₗ.[ℂ] H) {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (_hη : 0 ≤ η)
    {ω : ℝ} (hηω : 0 < η ∨ ω ≠ 0)
    {u : L.domain} {v : V} {Φ : Lp H 2 (volume : Measure ℝ)}
    {X : (fractionalDampedGenerator hj L hα0 hα1 η).domain}
    (hX_eq : (X : FractionalDampedSpace V H α hα0 hα1) = ⟨(u : V), j v, Φ⟩)
    (hdiff_ae : ∀ᵐ ξ ∂volume, (fractionalDampedGenerator hj L hα0 hα1 η X).diff ξ =
      -((ξ ^ 2 + η : ℝ) : ℂ) • Φ ξ + (mbodjeWeight α ξ : ℝ) • j v) :
    let z : ℂ := (ω : ℂ) * Complex.I
    let Φv : Lp H 2 (volume : Measure ℝ) := mbodjeResolventPart hα0 hα1 hηω (j v)
    let F := z • (X : FractionalDampedSpace V H α hα0 hα1) -
      fractionalDampedGenerator hj L hα0 hα1 η X
    ∀ᵐ ξ ∂volume, (Φ - Φv) ξ = (z + ((ξ ^ 2 + η : ℝ) : ℂ))⁻¹ • F.diff ξ := by
  intro z Φv F
  have hF_diff : ∀ᵐ ξ ∂volume, F.diff ξ = z • Φ ξ -
      (-((ξ ^ 2 + η : ℝ) : ℂ) • Φ ξ + (mbodjeWeight α ξ : ℝ) • j v) := by
    have hcoe : F.diff = z • Φ - (fractionalDampedGenerator hj L hα0 hα1 η X).diff := by
      dsimp only [F]; rw [FractionalDampedSpace.sub_diff, FractionalDampedSpace.smul_diff, hX_eq]
    filter_upwards [hdiff_ae,
      Lp.coeFn_sub (z • Φ) (fractionalDampedGenerator hj L hα0 hα1 η X).diff,
      Lp.coeFn_smul z Φ] with ξ hd hsub hsm
    rw [hcoe, hsub, Pi.sub_apply, hsm, Pi.smul_apply, hd]
  filter_upwards [hF_diff, mbodjeResolventPart_ae_eq hα0 hα1 hηω (j v),
    Lp.coeFn_sub Φ Φv] with ξ hF hΦv hsub
  have hsum : (z + ((ξ ^ 2 + η : ℝ) : ℂ)) • (Φ - Φv) ξ = F.diff ξ := by
    rw [hsub, Pi.sub_apply, smul_sub, add_smul, hΦv, hF, neg_smul]; abel
  have hne : z + ((ξ ^ 2 + η : ℝ) : ℂ) ≠ 0 := by
    intro h0
    have hsq : ‖z + ((ξ ^ 2 + η : ℝ) : ℂ)‖ ^ 2 = (ξ ^ 2 + η) ^ 2 + ω ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [z, sq]
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    have hpos : 0 < (ξ ^ 2 + η) ^ 2 + ω ^ 2 := by rcases hηω with hpos | hne_ω <;> positivity
    linarith
  have hinv := congrArg (fun w : H ↦ (z + ((ξ ^ 2 + η : ℝ) : ℂ))⁻¹ • w) hsum
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hinv

private lemma norm_vel_sq_le_of_imag_resolvent [CompleteSpace H]
    {j : V →L[ℂ] H} (hj : Function.Injective j) {L : V →ₗ.[ℂ] H}
    (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 ≤ η) {ω : ℝ} (hηω : 0 < η ∨ ω ≠ 0)
    {u : L.domain} {v : V} {Φ : Lp H 2 (volume : Measure ℝ)}
    {X : (fractionalDampedGenerator hj L hα0 hα1 η).domain}
    (hX_eq : (X : FractionalDampedSpace V H α hα0 hα1) = ⟨(u : V), j v, Φ⟩)
    (hξΦ : MemLp (fun ξ : ℝ ↦ ξ • Φ ξ) 2 volume)
    (hdiff_ae : ∀ᵐ ξ ∂volume, (fractionalDampedGenerator hj L hα0 hα1 η X).diff ξ =
      -((ξ ^ 2 + η : ℝ) : ℂ) • Φ ξ + (mbodjeWeight α ξ : ℝ) • j v) :
    let z : ℂ := (ω : ℂ) * Complex.I
    let F := z • (X : FractionalDampedSpace V H α hα0 hα1) -
      fractionalDampedGenerator hj L hα0 hα1 η X
    let r : ℝ := ‖(η : ℂ) + z‖
    ‖j v‖ ^ 2 ≤ (2 * Real.sqrt 2 / Real.sin (α * Real.pi / 2)) *
      (r ^ (1 - α) * ‖(X : FractionalDampedSpace V H α hα0 hα1)‖ * ‖F‖ +
        r ^ (-α) * ‖F‖ ^ 2) := by
  intro z F r
  have hz : 0 < z.re + η ∨ z.im ≠ 0 := imag_re_add_pos_or_im_ne_zero hηω
  have hr_pos : 0 < r := norm_add_imag_pos hηω
  have hμ_pos : 0 < mbodjeConstant α := mbodjeConstant_pos hα0 hα1
  set Φv : Lp H 2 (volume : Measure ℝ) := mbodjeResolventPart hα0 hα1 hηω (j v)
  set Φh : Lp H 2 (volume : Measure ℝ) := Φ - Φv
  have hΦh_ae : ∀ᵐ ξ ∂volume, Φh ξ = (z + ((ξ ^ 2 + η : ℝ) : ℂ))⁻¹ • F.diff ξ :=
    resolvent_diff_split_ae hj L hα0 hα1 hη hηω hX_eq hdiff_ae
  have hdiss : mbodjeConstant α * ∫ ξ : ℝ, (ξ ^ 2 + η) * ‖Φ ξ‖ ^ 2 ≤
      ‖(X : FractionalDampedSpace V H α hα0 hα1)‖ * ‖F‖ := by
    have hre : (⟪(X : FractionalDampedSpace V H α hα0 hα1), F⟫_ℂ).re =
        mbodjeConstant α * ∫ ξ : ℝ, (ξ ^ 2 + η) * ‖Φ ξ‖ ^ 2 := by
      have hXF : ⟪(X : FractionalDampedSpace V H α hα0 hα1), F⟫_ℂ =
          z * ((‖(X : FractionalDampedSpace V H α hα0 hα1)‖ ^ 2 : ℝ) : ℂ) -
            starRingEnd ℂ ⟪fractionalDampedGenerator hj L hα0 hα1 η X,
              (X : FractionalDampedSpace V H α hα0 hα1)⟫_ℂ := by
        dsimp only [F]
        rw [inner_sub_right, inner_smul_right, complex_inner_self_eq_ofReal_norm_sq,
          inner_conj_symm (X : FractionalDampedSpace V H α hα0 hα1)]
      have hre_z :
          (z * ((‖(X : FractionalDampedSpace V H α hα0 hα1)‖ ^ 2 : ℝ) : ℂ)).re = 0 := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; simp [z]
      rw [hXF, Complex.sub_re, hre_z, zero_sub, Complex.conj_re,
        re_inner_fractionalDampedGenerator_self hj hL_symm hα0 hα1 η X, hX_eq]
      dsimp only; ring
    rw [← hre]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hF_int_sq : Integrable (fun ξ : ℝ ↦ (Real.sqrt 2 / r) * ‖F.diff ξ‖ ^ 2) volume :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F.diff)).mp
      (Lp.memLp F.diff)).const_mul _
  have hΦh_int : Integrable (fun ξ : ℝ ↦ (ξ ^ 2 + η) * ‖Φh ξ‖ ^ 2) volume := by
    have hm : AEStronglyMeasurable (fun ξ : ℝ ↦ (ξ ^ 2 + η) * ‖Φh ξ‖ ^ 2) volume :=
      ((measurable_id.pow_const 2).add_const η).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable Φh).norm.pow 2)
    refine hF_int_sq.mono' hm ?_
    filter_upwards [hΦh_ae] with ξ hξ
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _)), hξ, norm_smul, norm_inv,
      mul_pow, ← mul_assoc, inv_pow, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (sq_add_eta_div_norm_sq_le hη hηω ξ) (sq_nonneg _)
  have hΦh_bound : mbodjeConstant α * ∫ ξ : ℝ, (ξ ^ 2 + η) * ‖Φh ξ‖ ^ 2 ≤
      (Real.sqrt 2 / r) * ‖F‖ ^ 2 := by
    have hint_le : ∫ ξ : ℝ, (ξ ^ 2 + η) * ‖Φh ξ‖ ^ 2 ≤
        ∫ ξ : ℝ, (Real.sqrt 2 / r) * ‖F.diff ξ‖ ^ 2 := by
      refine integral_mono_ae hΦh_int hF_int_sq ?_
      filter_upwards [hΦh_ae] with ξ hξ
      rw [hξ, norm_smul, norm_inv, mul_pow, ← mul_assoc, inv_pow, ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (sq_add_eta_div_norm_sq_le hη hηω ξ) (sq_nonneg _)
    rw [integral_const_mul, ← l2_norm_sq_eq_integral F.diff] at hint_le
    calc mbodjeConstant α * ∫ ξ : ℝ, (ξ ^ 2 + η) * ‖Φh ξ‖ ^ 2
        ≤ mbodjeConstant α * ((Real.sqrt 2 / r) * ‖F.diff‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hint_le hμ_pos.le
      _ = (Real.sqrt 2 / r) * (mbodjeConstant α * ‖F.diff‖ ^ 2) := by ring
      _ ≤ (Real.sqrt 2 / r) * ‖F‖ ^ 2 :=
          mul_le_mul_of_nonneg_left F.mbodjeConstant_mul_norm_diff_sq_le (by positivity)
  have hΦv_ae := mbodjeResolventPart_ae_eq hα0 hα1 hηω (j v)
  have hΦv_int := integrable_sq_add_eta_mul_norm_sq_mbodjeResolvent hα0 hα1 hz hΦv_ae
  have hΦ_int := integrable_sq_add_eta_mul_norm_sq_local η hξΦ
  have hΦv_energy := mbodjeResolvent_energy_re hα0 hα1 hz hΦv_ae
  change mbodjeConstant α * (z.re * ‖Φv‖ ^ 2 + ∫ ξ : ℝ, (ξ ^ 2 + η) * ‖Φv ξ‖ ^ 2) =
    (((η : ℂ) + z) ^ ((α - 1 : ℝ) : ℂ)).re * ‖j v‖ ^ 2 at hΦv_energy
  rw [show z.re = 0 by simp [z], zero_mul, zero_add] at hΦv_energy
  have hΦv_comb : mbodjeConstant α * ∫ ξ : ℝ, (ξ ^ 2 + η) * ‖Φv ξ‖ ^ 2 ≤
      2 * ‖(X : FractionalDampedSpace V H α hα0 hα1)‖ * ‖F‖ +
        2 * (Real.sqrt 2 / r) * ‖F‖ ^ 2 := by
    have hint_le : ∫ ξ : ℝ, (ξ ^ 2 + η) * ‖Φv ξ‖ ^ 2 ≤
        ∫ ξ : ℝ, 2 * ((ξ ^ 2 + η) * ‖Φ ξ‖ ^ 2) + 2 * ((ξ ^ 2 + η) * ‖Φh ξ‖ ^ 2) := by
      refine integral_mono_ae hΦv_int ((hΦ_int.const_mul 2).add (hΦh_int.const_mul 2)) ?_
      filter_upwards [Lp.coeFn_sub Φ Φv] with ξ hsub
      have htri : ‖Φv ξ‖ ≤ ‖Φ ξ‖ + ‖Φh ξ‖ := by
        rw [show Φv ξ = Φ ξ - Φh ξ by dsimp only [Φh]; rw [hsub, Pi.sub_apply]; abel]
        exact norm_sub_le _ _
      have hsq : ‖Φv ξ‖ ^ 2 ≤ 2 * ‖Φ ξ‖ ^ 2 + 2 * ‖Φh ξ‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖Φ ξ‖ - ‖Φh ξ‖)]
      have hnn : 0 ≤ ξ ^ 2 + η := by positivity
      nlinarith
    rw [integral_add (hΦ_int.const_mul 2) (hΦh_int.const_mul 2), integral_const_mul,
      integral_const_mul] at hint_le
    nlinarith [hμ_pos, hdiss, hΦh_bound]
  have hsin_pos : 0 < Real.sin (α * Real.pi / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hlower := mul_le_mul_of_nonneg_right
    (sin_mul_rpow_le_re_cpow_add_imag hα0 hα1 hη hηω) (sq_nonneg ‖j v‖)
  rw [← hΦv_energy] at hlower
  have hinv_le := mul_le_mul_of_nonneg_left (hlower.trans hΦv_comb)
    (show 0 ≤ (Real.sin (α * Real.pi / 2))⁻¹ * r ^ (1 - α) by positivity)
  have hL_simp : ((Real.sin (α * Real.pi / 2))⁻¹ * r ^ (1 - α)) *
      (Real.sin (α * Real.pi / 2) * r ^ (α - 1) * ‖j v‖ ^ 2) = ‖j v‖ ^ 2 := by
    have hr_cancel : r ^ (1 - α) * r ^ (α - 1) = 1 := by
      rw [← Real.rpow_add hr_pos, show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero]
    calc ((Real.sin (α * Real.pi / 2))⁻¹ * r ^ (1 - α)) *
          (Real.sin (α * Real.pi / 2) * r ^ (α - 1) * ‖j v‖ ^ 2)
        = ((Real.sin (α * Real.pi / 2))⁻¹ * Real.sin (α * Real.pi / 2)) *
            (r ^ (1 - α) * r ^ (α - 1)) * ‖j v‖ ^ 2 := by ring
      _ = 1 * 1 * ‖j v‖ ^ 2 := by rw [inv_mul_cancel₀ hsin_pos.ne', hr_cancel]
      _ = ‖j v‖ ^ 2 := by ring
  have hR_le : ((Real.sin (α * Real.pi / 2))⁻¹ * r ^ (1 - α)) *
        (2 * ‖(X : FractionalDampedSpace V H α hα0 hα1)‖ * ‖F‖ +
          2 * (Real.sqrt 2 / r) * ‖F‖ ^ 2) ≤
      (2 * Real.sqrt 2 / Real.sin (α * Real.pi / 2)) *
        (r ^ (1 - α) * ‖(X : FractionalDampedSpace V H α hα0 hα1)‖ * ‖F‖ +
          r ^ (-α) * ‖F‖ ^ 2) := by
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    have hr_α : r ^ (1 - α) * r⁻¹ = r ^ (-α) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hr_pos, show (1 - α) + (-1) = -α by ring]
    have heq1 : ((Real.sin (α * Real.pi / 2))⁻¹ * r ^ (1 - α)) *
          (2 * ‖(X : FractionalDampedSpace V H α hα0 hα1)‖ * ‖F‖ +
            2 * (Real.sqrt 2 / r) * ‖F‖ ^ 2) =
        (2 / Real.sin (α * Real.pi / 2)) *
            (r ^ (1 - α) * ‖(X : FractionalDampedSpace V H α hα0 hα1)‖ * ‖F‖) +
          (2 * Real.sqrt 2 / Real.sin (α * Real.pi / 2)) * (r ^ (-α) * ‖F‖ ^ 2) := by
      rw [mul_add, ← hr_α]; ring
    rw [heq1, mul_add]; gcongr; linarith
  exact hL_simp ▸ hinv_le.trans hR_le

private lemma mbodjeConstant_mul_norm_diff_sq_le_of_imag_resolvent
    {j : V →L[ℂ] H} (hj : Function.Injective j) (L : V →ₗ.[ℂ] H)
    {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 ≤ η) {ω : ℝ} (hηω : 0 < η ∨ ω ≠ 0)
    {u : L.domain} {v : V} {Φ : Lp H 2 (volume : Measure ℝ)}
    {X : (fractionalDampedGenerator hj L hα0 hα1 η).domain}
    (hX_eq : (X : FractionalDampedSpace V H α hα0 hα1) = ⟨(u : V), j v, Φ⟩)
    (hdiff_ae : ∀ᵐ ξ ∂volume, (fractionalDampedGenerator hj L hα0 hα1 η X).diff ξ =
      -((ξ ^ 2 + η : ℝ) : ℂ) • Φ ξ + (mbodjeWeight α ξ : ℝ) • j v) :
    let z : ℂ := (ω : ℂ) * Complex.I
    let F := z • (X : FractionalDampedSpace V H α hα0 hα1) -
      fractionalDampedGenerator hj L hα0 hα1 η X
    let r : ℝ := ‖(η : ℂ) + z‖
    mbodjeConstant α * ‖Φ‖ ^ 2 ≤
      4 * (1 - α) * r ^ (α - 2) * ‖j v‖ ^ 2 + 2 * r ^ (-(2 : ℝ)) * ‖F‖ ^ 2 := by
  intro z F r
  have hr_sq : r ^ 2 = η ^ 2 + ω ^ 2 := norm_add_imag_sq η ω
  have hr_pos : 0 < r := norm_add_imag_pos hηω
  have hμ_pos : 0 < mbodjeConstant α := mbodjeConstant_pos hα0 hα1
  set Φv : Lp H 2 (volume : Measure ℝ) := mbodjeResolventPart hα0 hα1 hηω (j v)
  set Φh : Lp H 2 (volume : Measure ℝ) := Φ - Φv
  have hΦv_bound : mbodjeConstant α * ‖Φv‖ ^ 2 ≤ 2 * (1 - α) * r ^ (α - 2) * ‖j v‖ ^ 2 := by
    obtain ⟨hw_int, hw_le⟩ :=
      integrable_and_integral_mbodjeWeight_sq_div_norm_sq_imag_le hα0 hα1 hη hηω
    have hsq_eq : ‖Φv‖ ^ 2 = (∫ ξ : ℝ, (mbodjeWeight α ξ) ^ 2 /
        ‖z + ((ξ ^ 2 + η : ℝ) : ℂ)‖ ^ 2) * ‖j v‖ ^ 2 := by
      rw [l2_norm_sq_eq_integral Φv, ← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_mbodjeResolvent_smul (η := η) (z := z) hα0 hα1
        (imag_re_add_pos_or_im_ne_zero hηω) (j v)).coeFn_toLp] with ξ hξ
      rw [show Φv ξ = (mbodjeResolventPart hα0 hα1 hηω (j v)) ξ from rfl,
        show (mbodjeResolventPart hα0 hα1 hηω (j v)) ξ = _ from hξ, norm_smul, norm_div,
        Complex.norm_real, Real.norm_of_nonneg (mbodjeWeight_nonneg _ _), mul_pow, div_pow]
    rw [hsq_eq, ← mul_assoc]
    have hmul := mul_le_mul_of_nonneg_left hw_le hμ_pos.le
    rw [mul_div_cancel₀ _ hμ_pos.ne'] at hmul
    exact mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
  have hΦh_bound : mbodjeConstant α * ‖Φh‖ ^ 2 ≤ r ^ (-(2 : ℝ)) * ‖F‖ ^ 2 := by
    have hΦh_ae := resolvent_diff_split_ae hj L hα0 hα1 hη hηω hX_eq hdiff_ae
    have hF_int : Integrable (fun ξ : ℝ ↦ r ^ (-(2 : ℝ)) * ‖F.diff ξ‖ ^ 2) volume :=
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F.diff)).mp
        (Lp.memLp F.diff)).const_mul _
    have hΦh_int : Integrable (fun ξ : ℝ ↦ ‖Φh ξ‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable Φh)).mp (Lp.memLp Φh)
    have hint_le : ∫ ξ : ℝ, ‖Φh ξ‖ ^ 2 ≤ ∫ ξ : ℝ, r ^ (-(2 : ℝ)) * ‖F.diff ξ‖ ^ 2 := by
      refine integral_mono_ae hΦh_int hF_int ?_
      filter_upwards [hΦh_ae] with ξ hξ
      have hden_ge : r ^ 2 ≤ ‖z + ((ξ ^ 2 + η : ℝ) : ℂ)‖ ^ 2 := by
        rw [hr_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [z, sq]
        nlinarith [sq_nonneg ξ, hη]
      have hinv_le : (‖z + ((ξ ^ 2 + η : ℝ) : ℂ)‖ ^ 2)⁻¹ ≤ r ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg hr_pos.le, Real.rpow_two]
        exact inv_anti₀ (pow_pos hr_pos 2) hden_ge
      rw [hξ, norm_smul, norm_inv, mul_pow, inv_pow]
      exact mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)
    rw [← l2_norm_sq_eq_integral Φh, integral_const_mul,
      ← l2_norm_sq_eq_integral F.diff] at hint_le
    calc mbodjeConstant α * ‖Φh‖ ^ 2 ≤ mbodjeConstant α * (r ^ (-(2 : ℝ)) * ‖F.diff‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hint_le hμ_pos.le
      _ = r ^ (-(2 : ℝ)) * (mbodjeConstant α * ‖F.diff‖ ^ 2) := by ring
      _ ≤ r ^ (-(2 : ℝ)) * ‖F‖ ^ 2 :=
          mul_le_mul_of_nonneg_left F.mbodjeConstant_mul_norm_diff_sq_le (by positivity)
  have hΦ_sq : ‖Φ‖ ^ 2 ≤ 2 * ‖Φv‖ ^ 2 + 2 * ‖Φh‖ ^ 2 := by
    have htri : ‖Φ‖ ≤ ‖Φv‖ + ‖Φh‖ := by
      rw [show Φ = Φv + Φh by dsimp only [Φh]; abel]; exact norm_add_le _ _
    have := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖Φv‖ - ‖Φh‖)]
  nlinarith [hμ_pos, hΦv_bound, hΦh_bound]

private lemma norm_pos_sq_le_of_imag_resolvent [CompleteSpace H]
    {j : V →L[ℂ] H} (hj : Function.Injective j) {L : V →ₗ.[ℂ] H}
    (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 ≤ η) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hcoerc : ∀ u : V, c₀ * ‖j u‖ ≤ ‖u‖) {ω : ℝ} (hηω : 0 < η ∨ ω ≠ 0)
    {u : L.domain} {v : V} {Φ : Lp H 2 (volume : Measure ℝ)}
    {X : (fractionalDampedGenerator hj L hα0 hα1 η).domain}
    (hX_eq : (X : FractionalDampedSpace V H α hα0 hα1) = ⟨(u : V), j v, Φ⟩)
    (hξΦ : MemLp (fun ξ : ℝ ↦ ξ • Φ ξ) 2 volume)
    (hpos_eq : (fractionalDampedGenerator hj L hα0 hα1 η X).pos = v)
    (hvel_eq : (fractionalDampedGenerator hj L hα0 hα1 η X).vel =
      -L u - (mbodjeConstant α : ℝ) • ∫ ξ : ℝ, mbodjeWeight α ξ • Φ ξ)
    (hdiff_ae : ∀ᵐ ξ ∂volume, (fractionalDampedGenerator hj L hα0 hα1 η X).diff ξ =
      -((ξ ^ 2 + η : ℝ) : ℂ) • Φ ξ + (mbodjeWeight α ξ : ℝ) • j v) :
    let z : ℂ := (ω : ℂ) * Complex.I
    let F := z • (X : FractionalDampedSpace V H α hα0 hα1) -
      fractionalDampedGenerator hj L hα0 hα1 η X
    let r : ℝ := ‖(η : ℂ) + z‖
    ‖(u : V)‖ ^ 2 ≤ (3 + 3 * c₀⁻¹ ^ 2 * r ^ (2 * α - 2)) * ‖j v‖ ^ 2 +
      (4 * c₀⁻¹ ^ 2 + 6 * (1 - α) * c₀⁻¹ ^ 2 * r ^ (α - 2)) * ‖F‖ ^ 2 := by
  intro z F r
  have hz : 0 < z.re + η ∨ z.im ≠ 0 := imag_re_add_pos_or_im_ne_zero hηω
  have hr_pos : 0 < r := norm_add_imag_pos hηω
  have hμ_pos : 0 < mbodjeConstant α := mbodjeConstant_pos hα0 hα1
  set Φv : Lp H 2 (volume : Measure ℝ) := mbodjeResolventPart hα0 hα1 hηω (j v)
  set Φh : Lp H 2 (volume : Measure ℝ) := Φ - Φv
  have hΦ_int := integrable_mbodjeWeight_smul_of_memLp_mul hα0 hα1 hξΦ
  have hΦv_int : Integrable (fun ξ : ℝ ↦ mbodjeWeight α ξ • Φv ξ) volume := by
    refine ((integrable_mbodjeWeight_sq_div_sq_add_eta_complex hα0 hα1 hz).smul_const
      (j v)).congr ?_
    filter_upwards [(memLp_mbodjeResolvent_smul (η := η) (z := z) hα0 hα1 hz (j v)).coeFn_toLp]
      with ξ hξ
    rw [show Φv ξ = (mbodjeResolventPart hα0 hα1 hηω (j v)) ξ from rfl,
      show (mbodjeResolventPart hα0 hα1 hηω (j v)) ξ = _ from hξ,
      ← Complex.coe_smul, smul_smul]; congr 1
    rw [mul_div_assoc', ← sq, Complex.ofReal_pow,
      show z + ((ξ ^ 2 + η : ℝ) : ℂ) = (ξ : ℂ) ^ 2 + (η : ℂ) + z by push_cast; ring]
  have hΦh_int : Integrable (fun ξ : ℝ ↦ mbodjeWeight α ξ • Φh ξ) volume := by
    refine (hΦ_int.sub hΦv_int).congr ?_
    filter_upwards [Lp.coeFn_sub Φ Φv] with ξ hsub
    change mbodjeWeight α ξ • Φ ξ - mbodjeWeight α ξ • Φv ξ = mbodjeWeight α ξ • Φh ξ
    have hsub' : Φh ξ = Φ ξ - Φv ξ := hsub
    rw [hsub', smul_sub]
  have hint_split : (mbodjeConstant α : ℝ) • ∫ ξ : ℝ, mbodjeWeight α ξ • Φ ξ =
      (((η : ℂ) + z) ^ ((α - 1 : ℝ) : ℂ)) • j v +
        (mbodjeConstant α : ℝ) • ∫ ξ : ℝ, mbodjeWeight α ξ • Φh ξ := by
    have hadd_int : (∫ ξ : ℝ, mbodjeWeight α ξ • Φ ξ) =
        (∫ ξ : ℝ, mbodjeWeight α ξ • Φv ξ) + ∫ ξ : ℝ, mbodjeWeight α ξ • Φh ξ := by
      rw [← integral_add hΦv_int hΦh_int]
      refine integral_congr_ae ((Lp.coeFn_sub Φ Φv).mono fun ξ hsub ↦ ?_)
      change mbodjeWeight α ξ • Φ ξ = mbodjeWeight α ξ • Φv ξ + mbodjeWeight α ξ • Φh ξ
      have hsub' : Φh ξ = Φ ξ - Φv ξ := hsub
      rw [hsub', ← smul_add, add_sub_cancel]
    rw [hadd_int, smul_add,
      mbodjeResolvent_output_integral hα0 hα1 hz (mbodjeResolventPart_ae_eq hα0 hα1 hηω (j v))]
  have hIh_bound : ‖(mbodjeConstant α : ℝ) • ∫ ξ : ℝ, mbodjeWeight α ξ • Φh ξ‖ ≤
      Real.sqrt (2 * (1 - α)) * r ^ ((α - 2) / 2) * ‖F‖ := by
    have hΦh_ae := resolvent_diff_split_ae hj L hα0 hα1 hη hηω hX_eq hdiff_ae
    let g₁ : ℝ → ℝ := fun ξ ↦ mbodjeWeight α ξ / ‖z + ((ξ ^ 2 + η : ℝ) : ℂ)‖
    let g₂ : ℝ → ℝ := fun ξ ↦ ‖F.diff ξ‖
    obtain ⟨hw_int, hw_le⟩ :=
      integrable_and_integral_mbodjeWeight_sq_div_norm_sq_imag_le hα0 hα1 hη hηω
    have hg₁_aes : AEStronglyMeasurable g₁ volume :=
      ((measurable_mbodjeWeight α).div ((measurable_const.add
        (Complex.continuous_ofReal.measurable.comp
          ((measurable_id.pow_const 2).add_const η))).norm)).aestronglyMeasurable
    have hg₁_mem : MemLp g₁ 2 volume := by
      rw [memLp_two_iff_integrable_sq_norm hg₁_aes]
      exact hw_int.congr (ae_of_all _ fun ξ ↦ by
        dsimp only [g₁]
        rw [Real.norm_of_nonneg (div_nonneg (mbodjeWeight_nonneg _ _) (norm_nonneg _)), div_pow])
    have hg₂_mem : MemLp g₂ 2 volume := (Lp.memLp F.diff).norm
    set L₁ : Lp ℝ 2 volume := hg₁_mem.toLp g₁
    set L₂ : Lp ℝ 2 volume := hg₂_mem.toLp g₂
    have hcs : ∫ ξ : ℝ, g₁ ξ * g₂ ξ ≤ ‖L₁‖ * ‖L₂‖ := by
      have hinner : ∫ ξ : ℝ, g₁ ξ * g₂ ξ = ⟪L₁, L₂⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hg₁_mem.coeFn_toLp, hg₂_mem.coeFn_toLp] with ξ h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial]; ring
      rw [hinner]; exact le_trans (le_abs_self _) (abs_real_inner_le_norm L₁ L₂)
    have hL₁_sq : ‖L₁‖ ^ 2 ≤ 2 * (1 - α) * r ^ (α - 2) / mbodjeConstant α := by
      rw [l2_norm_sq_eq_integral_real L₁]
      refine (le_of_eq (integral_congr_ae (hg₁_mem.coeFn_toLp.mono fun ξ h1 ↦ ?_))).trans hw_le
      change ‖(hg₁_mem.toLp g₁) ξ‖ ^ 2 =
        mbodjeWeight α ξ ^ 2 / ‖(ω : ℂ) * Complex.I + ((ξ ^ 2 + η : ℝ) : ℂ)‖ ^ 2
      rw [h1, Real.norm_of_nonneg (div_nonneg (mbodjeWeight_nonneg _ _) (norm_nonneg _)), div_pow]
    have hL₂_sq : ‖L₂‖ ^ 2 ≤ ‖F‖ ^ 2 / mbodjeConstant α := by
      rw [l2_norm_sq_eq_integral_real L₂, le_div_iff₀' hμ_pos]
      have heq : ∫ ξ : ℝ, ‖L₂ ξ‖ ^ 2 = ‖F.diff‖ ^ 2 := by
        rw [l2_norm_sq_eq_integral F.diff]
        refine integral_congr_ae (hg₂_mem.coeFn_toLp.mono fun ξ h2 ↦ ?_)
        change ‖(hg₂_mem.toLp g₂) ξ‖ ^ 2 = ‖F.diff ξ‖ ^ 2
        rw [h2, Real.norm_of_nonneg (norm_nonneg _)]
      rw [heq]; exact F.mbodjeConstant_mul_norm_diff_sq_le
    have hprod_sq : (mbodjeConstant α * (‖L₁‖ * ‖L₂‖)) ^ 2 ≤
        (Real.sqrt (2 * (1 - α)) * r ^ ((α - 2) / 2) * ‖F‖) ^ 2 := by
      have h1α : 0 ≤ 2 * (1 - α) := by linarith
      calc (mbodjeConstant α * (‖L₁‖ * ‖L₂‖)) ^ 2
          = (mbodjeConstant α * ‖L₁‖ ^ 2) * (mbodjeConstant α * ‖L₂‖ ^ 2) := by ring
        _ ≤ (2 * (1 - α) * r ^ (α - 2)) * ‖F‖ ^ 2 := by
            refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
            · exact (mul_le_mul_of_nonneg_left hL₁_sq hμ_pos.le).trans_eq
                (mul_div_cancel₀ _ hμ_pos.ne')
            · exact (mul_le_mul_of_nonneg_left hL₂_sq hμ_pos.le).trans_eq
                (mul_div_cancel₀ _ hμ_pos.ne')
        _ = (Real.sqrt (2 * (1 - α)) * r ^ ((α - 2) / 2) * ‖F‖) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt h1α, ← Real.rpow_natCast (r ^ ((α - 2) / 2)) 2,
              ← Real.rpow_mul hr_pos.le, show ((α - 2) / 2) * (2 : ℕ) = α - 2 by norm_num]
    have hprod_le : mbodjeConstant α * (‖L₁‖ * ‖L₂‖) ≤
        Real.sqrt (2 * (1 - α)) * r ^ ((α - 2) / 2) * ‖F‖ :=
      le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hprod_sq
    calc ‖(mbodjeConstant α : ℝ) • ∫ ξ : ℝ, mbodjeWeight α ξ • Φh ξ‖
        = mbodjeConstant α * ‖∫ ξ : ℝ, mbodjeWeight α ξ • Φh ξ‖ := by
          rw [norm_smul, Real.norm_of_nonneg hμ_pos.le]
      _ ≤ mbodjeConstant α * ∫ ξ : ℝ, ‖mbodjeWeight α ξ • Φh ξ‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hμ_pos.le
      _ ≤ mbodjeConstant α * ∫ ξ : ℝ, g₁ ξ * g₂ ξ := by
          refine mul_le_mul_of_nonneg_left (integral_mono_ae hΦh_int.norm
            (hg₁_mem.integrable_mul hg₂_mem) ?_) hμ_pos.le
          filter_upwards [hΦh_ae] with ξ hξ
          rw [norm_smul, Real.norm_of_nonneg (mbodjeWeight_nonneg _ _), hξ, norm_smul, norm_inv]
          dsimp only [g₁, g₂]; rw [div_eq_mul_inv, mul_assoc]
      _ ≤ mbodjeConstant α * (‖L₁‖ * ‖L₂‖) := mul_le_mul_of_nonneg_left hcs hμ_pos.le
      _ ≤ Real.sqrt (2 * (1 - α)) * r ^ ((α - 2) / 2) * ‖F‖ := hprod_le
  have hF1 : z • (u : V) - v = F.pos := by
    change z • (u : V) - v = (z • (X : FractionalDampedSpace V H α hα0 hα1) -
      fractionalDampedGenerator hj L hα0 hα1 η X).pos
    rw [FractionalDampedSpace.sub_pos, FractionalDampedSpace.smul_pos, hX_eq, hpos_eq]
  have hF2 : z • j v + L u +
      (mbodjeConstant α : ℝ) • ∫ ξ : ℝ, mbodjeWeight α ξ • Φ ξ = F.vel := by
    change _ = (z • (X : FractionalDampedSpace V H α hα0 hα1) -
      fractionalDampedGenerator hj L hα0 hα1 η X).vel
    rw [FractionalDampedSpace.sub_vel, FractionalDampedSpace.smul_vel, hX_eq, hvel_eq]
    abel
  have hpair := congrArg (fun w : H ↦ (⟪j (u : V), w⟫_ℂ).re) hF2
  rw [hint_split, inner_add_right, inner_add_right, inner_add_right,
    hL_symm u (u : V), Complex.add_re, Complex.add_re, Complex.add_re,
    re_inner_self_eq_norm_sq] at hpair
  have hcross : (⟪j (u : V), z • j v⟫_ℂ).re = -‖j v‖ ^ 2 - (⟪j F.pos, j v⟫_ℂ).re := by
    have hz_star : starRingEnd ℂ z = -z := by apply Complex.ext <;> simp [z]
    have hjF1 : z • j (u : V) = j v + j F.pos := by
      have := congrArg j hF1; rw [map_sub, map_smul] at this; exact eq_add_of_sub_eq' this
    rw [inner_smul_right,
      show z * ⟪j (u : V), j v⟫_ℂ = ⟪starRingEnd ℂ z • j (u : V), j v⟫_ℂ by
        rw [inner_smul_left, starRingEnd_self_apply],
      hz_star, neg_smul, hjF1, inner_neg_left, inner_add_left, Complex.neg_re, Complex.add_re,
      re_inner_self_eq_norm_sq]
    ring
  have hju_le : ‖j (u : V)‖ ≤ c₀⁻¹ * ‖(u : V)‖ := by
    rw [inv_mul_eq_div, le_div_iff₀' hc₀]; exact hcoerc (u : V)
  have hjf_le : ‖j F.pos‖ ≤ c₀⁻¹ * ‖F‖ := by
    calc ‖j F.pos‖ ≤ c₀⁻¹ * ‖F.pos‖ := by rw [inv_mul_eq_div, le_div_iff₀' hc₀]; exact hcoerc F.pos
      _ ≤ c₀⁻¹ * ‖F‖ := mul_le_mul_of_nonneg_left F.norm_pos_le (by positivity)
  have ht1 : (⟪j F.pos, j v⟫_ℂ).re ≤ (1 / 2) * ‖j v‖ ^ 2 + (1 / 2) * c₀⁻¹ ^ 2 * ‖F‖ ^ 2 := by
    have hcs := (Complex.re_le_norm _).trans (norm_inner_le_norm (j F.pos) (j v))
    have hmul : ‖j F.pos‖ * ‖j v‖ ≤ c₀⁻¹ * ‖F‖ * ‖j v‖ :=
      mul_le_mul_of_nonneg_right hjf_le (norm_nonneg _)
    nlinarith [sq_nonneg (‖j v‖ - c₀⁻¹ * ‖F‖)]
  have ht2 :
      (⟪j (u : V), F.vel⟫_ℂ).re ≤ (1 / 6) * ‖(u : V)‖ ^ 2 + (3 / 2) * c₀⁻¹ ^ 2 * ‖F‖ ^ 2 := by
    have hcs := (Complex.re_le_norm _).trans (norm_inner_le_norm (j (u : V)) F.vel)
    have hmul : ‖j (u : V)‖ * ‖F.vel‖ ≤ (c₀⁻¹ * ‖(u : V)‖) * ‖F‖ :=
      mul_le_mul hju_le F.norm_vel_le (norm_nonneg _) (by positivity)
    nlinarith [sq_nonneg (‖(u : V)‖ - 3 * c₀⁻¹ * ‖F‖)]
  have hcpow_norm : ‖((η : ℂ) + z) ^ ((α - 1 : ℝ) : ℂ)‖ = r ^ (α - 1) := by
    have hw_ne : (η : ℂ) + z ≠ 0 := norm_pos_iff.mp hr_pos
    rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.norm_exp, Complex.mul_re, Complex.log_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← Real.rpow_def_of_pos hr_pos]
  have ht3 : -(⟪j (u : V), (((η : ℂ) + z) ^ ((α - 1 : ℝ) : ℂ)) • j v⟫_ℂ).re ≤
      (1 / 6) * ‖(u : V)‖ ^ 2 + (3 / 2) * c₀⁻¹ ^ 2 * r ^ (2 * α - 2) * ‖j v‖ ^ 2 := by
    have hcs : -(⟪j (u : V), (((η : ℂ) + z) ^ ((α - 1 : ℝ) : ℂ)) • j v⟫_ℂ).re ≤
        ‖j (u : V)‖ * ‖(((η : ℂ) + z) ^ ((α - 1 : ℝ) : ℂ)) • j v‖ := by
      rw [← Complex.neg_re]
      exact ((Complex.re_le_norm _).trans (by rw [norm_neg])).trans (norm_inner_le_norm _ _)
    rw [norm_smul, hcpow_norm] at hcs
    have hmul : ‖j (u : V)‖ * (r ^ (α - 1) * ‖j v‖) ≤
        (c₀⁻¹ * ‖(u : V)‖) * (r ^ (α - 1) * ‖j v‖) :=
      mul_le_mul_of_nonneg_right hju_le (by positivity)
    have hsq_r : (r ^ (α - 1)) ^ 2 = r ^ (2 * α - 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr_pos.le,
        show (α - 1) * (2 : ℕ) = 2 * α - 2 by norm_num; ring]
    have hyoung : (c₀⁻¹ * ‖(u : V)‖) * (r ^ (α - 1) * ‖j v‖) ≤
        (1 / 6) * ‖(u : V)‖ ^ 2 + (3 / 2) * c₀⁻¹ ^ 2 * r ^ (2 * α - 2) * ‖j v‖ ^ 2 := by
      have h0 := sq_nonneg (‖(u : V)‖ - 3 * c₀⁻¹ * r ^ (α - 1) * ‖j v‖)
      have h1 : (‖(u : V)‖ - 3 * c₀⁻¹ * r ^ (α - 1) * ‖j v‖) ^ 2 =
          ‖(u : V)‖ ^ 2 - 6 * ((c₀⁻¹ * ‖(u : V)‖) * (r ^ (α - 1) * ‖j v‖)) +
            9 * c₀⁻¹ ^ 2 * r ^ (2 * α - 2) * ‖j v‖ ^ 2 := by
        linear_combination 9 * c₀⁻¹ ^ 2 * ‖j v‖ ^ 2 * hsq_r
      linarith only [h0, h1]
    exact (hcs.trans hmul).trans hyoung
  have ht4 :
      -(⟪j (u : V), (mbodjeConstant α : ℝ) • ∫ ξ : ℝ, mbodjeWeight α ξ • Φh ξ⟫_ℂ).re ≤
        (1 / 6) * ‖(u : V)‖ ^ 2 + 3 * (1 - α) * c₀⁻¹ ^ 2 * r ^ (α - 2) * ‖F‖ ^ 2 := by
    have hcs :
        -(⟪j (u : V), (mbodjeConstant α : ℝ) • ∫ ξ : ℝ, mbodjeWeight α ξ • Φh ξ⟫_ℂ).re ≤
          ‖j (u : V)‖ * ‖(mbodjeConstant α : ℝ) • ∫ ξ : ℝ, mbodjeWeight α ξ • Φh ξ‖ := by
      rw [← Complex.neg_re]
      exact ((Complex.re_le_norm _).trans (by rw [norm_neg])).trans (norm_inner_le_norm _ _)
    have hmul : ‖j (u : V)‖ * ‖(mbodjeConstant α : ℝ) • ∫ ξ : ℝ, mbodjeWeight α ξ • Φh ξ‖ ≤
        (c₀⁻¹ * ‖(u : V)‖) * (Real.sqrt (2 * (1 - α)) * r ^ ((α - 2) / 2) * ‖F‖) :=
      mul_le_mul hju_le hIh_bound (norm_nonneg _) (by positivity)
    have h1α : 0 ≤ 2 * (1 - α) := by linarith
    have hsq_r : (Real.sqrt (2 * (1 - α)) * r ^ ((α - 2) / 2)) ^ 2 =
        2 * (1 - α) * r ^ (α - 2) := by
      rw [mul_pow, Real.sq_sqrt h1α, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hr_pos.le,
        show ((α - 2) / 2) * (2 : ℕ) = α - 2 by norm_num]
    have hyoung : (c₀⁻¹ * ‖(u : V)‖) * (Real.sqrt (2 * (1 - α)) * r ^ ((α - 2) / 2) * ‖F‖) ≤
        (1 / 6) * ‖(u : V)‖ ^ 2 + 3 * (1 - α) * c₀⁻¹ ^ 2 * r ^ (α - 2) * ‖F‖ ^ 2 := by
      have h0 := sq_nonneg
        (‖(u : V)‖ - 3 * c₀⁻¹ * (Real.sqrt (2 * (1 - α)) * r ^ ((α - 2) / 2)) * ‖F‖)
      have h1 : (‖(u : V)‖ -
            3 * c₀⁻¹ * (Real.sqrt (2 * (1 - α)) * r ^ ((α - 2) / 2)) * ‖F‖) ^ 2 =
          ‖(u : V)‖ ^ 2 -
            6 * ((c₀⁻¹ * ‖(u : V)‖) * (Real.sqrt (2 * (1 - α)) * r ^ ((α - 2) / 2) * ‖F‖)) +
            18 * (1 - α) * c₀⁻¹ ^ 2 * r ^ (α - 2) * ‖F‖ ^ 2 := by
        linear_combination 9 * c₀⁻¹ ^ 2 * ‖F‖ ^ 2 * hsq_r
      linarith only [h0, h1]
    exact (hcs.trans hmul).trans hyoung
  linarith only [hpair, hcross, ht1, ht2, ht3, ht4]

private lemma norm_le_fractionalDampedResolventBound_mul [CompleteSpace H]
    {j : V →L[ℂ] H} (hj : Function.Injective j) {L : V →ₗ.[ℂ] H}
    (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 ≤ η) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hcoerc : ∀ u : V, c₀ * ‖j u‖ ≤ ‖u‖) {ω : ℝ} (hηω : 0 < η ∨ ω ≠ 0)
    (X : (fractionalDampedGenerator hj L hα0 hα1 η).domain) :
    ‖(X : FractionalDampedSpace V H α hα0 hα1)‖ ≤
      fractionalDampedResolventBound α c₀ ‖(η : ℂ) + (ω : ℂ) * Complex.I‖ *
        ‖((ω : ℂ) * Complex.I) • (X : FractionalDampedSpace V H α hα0 hα1) -
          fractionalDampedGenerator hj L hα0 hα1 η X‖ := by
  obtain ⟨u, v, Φ, hX_eq, hξΦ, hpos_eq, hvel_eq, hdiff_ae⟩ :=
    exists_triple_of_mem_fractionalDampedGenerator_domain hj L hα0 hα1 η X
  set z : ℂ := (ω : ℂ) * Complex.I
  set F : FractionalDampedSpace V H α hα0 hα1 :=
    z • (X : FractionalDampedSpace V H α hα0 hα1) - fractionalDampedGenerator hj L hα0 hα1 η X
  set r : ℝ := ‖(η : ℂ) + z‖
  have hr_pos : 0 < r := norm_add_imag_pos hηω
  have hv_sq :=
    norm_vel_sq_le_of_imag_resolvent hj hL_symm hα0 hα1 hη hηω hX_eq hξΦ hdiff_ae
  have hΦ_sq :=
    mbodjeConstant_mul_norm_diff_sq_le_of_imag_resolvent hj L hα0 hα1 hη hηω hX_eq hdiff_ae
  have hu_sq := norm_pos_sq_le_of_imag_resolvent hj hL_symm hα0 hα1 hη hc₀ hcoerc hηω hX_eq hξΦ
    hpos_eq hvel_eq hdiff_ae
  dsimp only at hv_sq hΦ_sq hu_sq
  have hX_sq : ‖(X : FractionalDampedSpace V H α hα0 hα1)‖ ^ 2 =
      ‖(u : V)‖ ^ 2 + ‖j v‖ ^ 2 + mbodjeConstant α * ‖Φ‖ ^ 2 := by
    rw [FractionalDampedSpace.norm_sq_eq, hX_eq]
  set R₁ : ℝ := r ^ (1 - α) + r ^ (-(1 : ℝ))
  have hR₁_nn : 0 ≤ R₁ := by positivity
  have hr_1α_le : r ^ (1 - α) ≤ R₁ := le_add_of_nonneg_right (by positivity)
  have hr_neg1_le : r ^ (-(1 : ℝ)) ≤ R₁ := le_add_of_nonneg_left (by positivity)
  have hr_α1_le : r ^ (α - 1) ≤ R₁ := by
    rcases le_total 1 r with h1 | h1
    · exact (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)).trans
        ((Real.one_le_rpow h1 (by linarith)).trans hr_1α_le)
    · exact (Real.rpow_le_rpow_of_exponent_ge hr_pos h1 (by linarith)).trans hr_neg1_le
  have hr_neg2_le : 1 + r ^ (-(2 : ℝ)) ≤ R₁ ^ 2 := by
    have hsq : R₁ ^ 2 = r ^ (2 * (1 - α)) + 2 * r ^ (-α) + r ^ (-(2 : ℝ)) := by
      have h1 : (r ^ (1 - α)) ^ 2 = r ^ (2 * (1 - α)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr_pos.le]; congr 1; push_cast; ring
      have h2 : (r ^ (-(1 : ℝ))) ^ 2 = r ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr_pos.le]; congr 1; norm_num
      have h3 : r ^ (1 - α) * r ^ (-(1 : ℝ)) = r ^ (-α) := by
        rw [← Real.rpow_add hr_pos]; congr 1; ring
      dsimp only [R₁]; linear_combination h1 + h2 + 2 * h3
    rcases le_total 1 r with h1 | h1
    · linarith only [hsq, Real.one_le_rpow h1 (show 0 ≤ 2 * (1 - α) by linarith),
        Real.rpow_nonneg hr_pos.le (-α)]
    · linarith only [hsq, Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr_pos h1
        (show -α ≤ 0 by linarith), Real.rpow_nonneg hr_pos.le (2 * (1 - α))]
  have h1_le_Rsq : 1 ≤ R₁ ^ 2 := (le_add_of_nonneg_right (by positivity)).trans hr_neg2_le
  have hneg2_le_Rsq : r ^ (-(2 : ℝ)) ≤ R₁ ^ 2 :=
    (le_add_of_nonneg_left zero_le_one).trans hr_neg2_le
  have hr_negα_le : r ^ (-α) ≤ R₁ ^ 2 := by
    rcases le_total 1 r with h1 | h1
    · exact (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)).trans h1_le_Rsq
    · exact (Real.rpow_le_rpow_of_exponent_ge hr_pos h1 (by linarith)).trans hneg2_le_Rsq
  have hr_α2_le : r ^ (α - 2) ≤ R₁ ^ 2 := by
    rcases le_total 1 r with h1 | h1
    · exact (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)).trans h1_le_Rsq
    · exact (Real.rpow_le_rpow_of_exponent_ge hr_pos h1 (by linarith)).trans hneg2_le_Rsq
  have hsin_pos : 0 < Real.sin (α * Real.pi / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  set Cα : ℝ := 2 * Real.sqrt 2 / Real.sin (α * Real.pi / 2)
  have hCα_pos : 0 < Cα := by positivity
  set xN : ℝ := ‖(X : FractionalDampedSpace V H α hα0 hα1)‖
  set fN : ℝ := ‖F‖
  have hprod_v1 : r ^ (2 * α - 2) * r ^ (1 - α) = r ^ (α - 1) := by
    rw [← Real.rpow_add hr_pos]; congr 1; ring
  have hprod_v2 : r ^ (2 * α - 2) * r ^ (-α) = r ^ (α - 2) := by
    rw [← Real.rpow_add hr_pos]; congr 1; ring
  have hprod_p1 : r ^ (α - 2) * r ^ (1 - α) = r ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_add hr_pos]; congr 1; ring
  have hprod_p2 : r ^ (α - 2) * r ^ (-α) = r ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_add hr_pos]; congr 1; ring
  have hv_R : ‖j v‖ ^ 2 ≤ Cα * (R₁ * xN * fN + R₁ ^ 2 * fN ^ 2) :=
    hv_sq.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr_1α_le (norm_nonneg _))
        (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hr_negα_le (sq_nonneg _))) hCα_pos.le)
  have hrv_R : r ^ (2 * α - 2) * ‖j v‖ ^ 2 ≤ Cα * (R₁ * xN * fN + R₁ ^ 2 * fN ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hv_sq (Real.rpow_nonneg hr_pos.le (2 * α - 2))
    refine hmul.trans ?_
    have heq : r ^ (2 * α - 2) * (Cα * (r ^ (1 - α) * xN * fN + r ^ (-α) * fN ^ 2)) =
        Cα * (r ^ (α - 1) * xN * fN + r ^ (α - 2) * fN ^ 2) := by
      linear_combination Cα * xN * fN * hprod_v1 + Cα * fN ^ 2 * hprod_v2
    rw [heq]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr_α1_le (norm_nonneg _))
        (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hr_α2_le (sq_nonneg _))) hCα_pos.le
  have hΦ_R : mbodjeConstant α * ‖Φ‖ ^ 2 ≤
      4 * Cα * (R₁ * xN * fN + R₁ ^ 2 * fN ^ 2) + 2 * R₁ ^ 2 * fN ^ 2 := by
    have h1α : 4 * (1 - α) ≤ 4 := by linarith only [hα0]
    have hmul : 4 * (1 - α) * r ^ (α - 2) * ‖j v‖ ^ 2 ≤
        4 * Cα * (R₁ * xN * fN + R₁ ^ 2 * fN ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hv_sq (show 0 ≤ 4 * (1 - α) * r ^ (α - 2) by positivity)
      refine hm.trans ?_
      have heq : (4 * (1 - α) * r ^ (α - 2)) *
            (Cα * (r ^ (1 - α) * xN * fN + r ^ (-α) * fN ^ 2)) =
          4 * (1 - α) * Cα * (r ^ (-(1 : ℝ)) * xN * fN + r ^ (-(2 : ℝ)) * fN ^ 2) := by
        linear_combination 4 * (1 - α) * Cα * xN * fN * hprod_p1 +
          4 * (1 - α) * Cα * fN ^ 2 * hprod_p2
      rw [heq]
      refine mul_le_mul (by gcongr) (add_le_add ?_ ?_) (by positivity) (by positivity)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr_neg1_le (norm_nonneg _))
          (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_right hneg2_le_Rsq (sq_nonneg _)
    have h2 : 2 * r ^ (-(2 : ℝ)) * fN ^ 2 ≤ 2 * R₁ ^ 2 * fN ^ 2 := by gcongr
    exact hΦ_sq.trans (add_le_add hmul h2)
  have hu_R : ‖(u : V)‖ ^ 2 ≤
      (3 + 3 * c₀⁻¹ ^ 2) * Cα * (R₁ * xN * fN + R₁ ^ 2 * fN ^ 2) +
        10 * c₀⁻¹ ^ 2 * R₁ ^ 2 * fN ^ 2 := by
    have h1 : 3 * ‖j v‖ ^ 2 ≤ 3 * Cα * (R₁ * xN * fN + R₁ ^ 2 * fN ^ 2) := by
      have := mul_le_mul_of_nonneg_left hv_R (by norm_num : (0 : ℝ) ≤ 3); linarith only [this]
    have h2 : 3 * c₀⁻¹ ^ 2 * r ^ (2 * α - 2) * ‖j v‖ ^ 2 ≤
        3 * c₀⁻¹ ^ 2 * Cα * (R₁ * xN * fN + R₁ ^ 2 * fN ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hrv_R (show 0 ≤ 3 * c₀⁻¹ ^ 2 by positivity)
      calc 3 * c₀⁻¹ ^ 2 * r ^ (2 * α - 2) * ‖j v‖ ^ 2
          = (3 * c₀⁻¹ ^ 2) * (r ^ (2 * α - 2) * ‖j v‖ ^ 2) := by ring
        _ ≤ (3 * c₀⁻¹ ^ 2) * (Cα * (R₁ * xN * fN + R₁ ^ 2 * fN ^ 2)) := hm
        _ = 3 * c₀⁻¹ ^ 2 * Cα * (R₁ * xN * fN + R₁ ^ 2 * fN ^ 2) := by ring
    have h3 : (4 * c₀⁻¹ ^ 2 + 6 * (1 - α) * c₀⁻¹ ^ 2 * r ^ (α - 2)) * fN ^ 2 ≤
        10 * c₀⁻¹ ^ 2 * R₁ ^ 2 * fN ^ 2 := by
      have ha : 4 * c₀⁻¹ ^ 2 * 1 ≤ 4 * c₀⁻¹ ^ 2 * R₁ ^ 2 := by gcongr
      have hb : 6 * (1 - α) * c₀⁻¹ ^ 2 * r ^ (α - 2) ≤ 6 * c₀⁻¹ ^ 2 * R₁ ^ 2 := by
        calc 6 * (1 - α) * c₀⁻¹ ^ 2 * r ^ (α - 2)
            ≤ 6 * 1 * c₀⁻¹ ^ 2 * r ^ (α - 2) := by gcongr; linarith only [hα0]
          _ ≤ 6 * 1 * c₀⁻¹ ^ 2 * R₁ ^ 2 := by gcongr
          _ = 6 * c₀⁻¹ ^ 2 * R₁ ^ 2 := by ring
      have hab : 4 * c₀⁻¹ ^ 2 + 6 * (1 - α) * c₀⁻¹ ^ 2 * r ^ (α - 2) ≤
          10 * c₀⁻¹ ^ 2 * R₁ ^ 2 := by linarith only [ha, hb]
      exact mul_le_mul_of_nonneg_right hab (sq_nonneg fN)
    have hu_exp : (3 + 3 * c₀⁻¹ ^ 2 * r ^ (2 * α - 2)) * ‖j v‖ ^ 2 =
        3 * ‖j v‖ ^ 2 + 3 * c₀⁻¹ ^ 2 * r ^ (2 * α - 2) * ‖j v‖ ^ 2 := by ring
    have hR_exp : (3 + 3 * c₀⁻¹ ^ 2) * Cα * (R₁ * xN * fN + R₁ ^ 2 * fN ^ 2) =
        3 * Cα * (R₁ * xN * fN + R₁ ^ 2 * fN ^ 2) +
          3 * c₀⁻¹ ^ 2 * Cα * (R₁ * xN * fN + R₁ ^ 2 * fN ^ 2) := by ring
    linarith only [hu_sq, hu_exp, hR_exp, h1, h2, h3]
  set M₀ : ℝ := (8 + 3 * c₀⁻¹ ^ 2) * Cα + 10 * c₀⁻¹ ^ 2 + 2
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have hquad : xN ^ 2 ≤ M₀ * (R₁ * xN * fN) + M₀ * (R₁ ^ 2 * fN ^ 2) := by
    have hcoef_eq : ((8 + 3 * c₀⁻¹ ^ 2) * Cα) * (R₁ * xN * fN + R₁ ^ 2 * fN ^ 2) =
        (3 + 3 * c₀⁻¹ ^ 2) * Cα * (R₁ * xN * fN + R₁ ^ 2 * fN ^ 2) +
          Cα * (R₁ * xN * fN + R₁ ^ 2 * fN ^ 2) + 4 * Cα * (R₁ * xN * fN + R₁ ^ 2 * fN ^ 2) := by
      ring
    have hcoef2 : (10 * c₀⁻¹ ^ 2 + 2) * (R₁ ^ 2 * fN ^ 2) =
        10 * c₀⁻¹ ^ 2 * R₁ ^ 2 * fN ^ 2 + 2 * R₁ ^ 2 * fN ^ 2 := by ring
    have hsum : xN ^ 2 ≤ ((8 + 3 * c₀⁻¹ ^ 2) * Cα) * (R₁ * xN * fN + R₁ ^ 2 * fN ^ 2) +
        (10 * c₀⁻¹ ^ 2 + 2) * (R₁ ^ 2 * fN ^ 2) := by
      linarith only [hX_sq, hu_R, hv_R, hΦ_R, hcoef_eq, hcoef2]
    have hcross_nn : 0 ≤ (10 * c₀⁻¹ ^ 2 + 2) * (R₁ * xN * fN) := by positivity
    have hM_expand : M₀ * (R₁ * xN * fN) + M₀ * (R₁ ^ 2 * fN ^ 2) =
        ((8 + 3 * c₀⁻¹ ^ 2) * Cα) * (R₁ * xN * fN + R₁ ^ 2 * fN ^ 2) +
          (10 * c₀⁻¹ ^ 2 + 2) * (R₁ ^ 2 * fN ^ 2) +
          (10 * c₀⁻¹ ^ 2 + 2) * (R₁ * xN * fN) := by dsimp only [M₀]; ring
    linarith only [hsum, hcross_nn, hM_expand]
  have hyoung : M₀ * (R₁ * xN * fN) ≤ (1 / 2) * xN ^ 2 + (1 / 2) * M₀ ^ 2 * R₁ ^ 2 * fN ^ 2 := by
    have hsq_eq : (xN - M₀ * R₁ * fN) ^ 2 =
        xN ^ 2 - 2 * (M₀ * (R₁ * xN * fN)) + M₀ ^ 2 * R₁ ^ 2 * fN ^ 2 := by ring
    linarith only [sq_nonneg (xN - M₀ * R₁ * fN), hsq_eq]
  have hfinal_sq : xN ^ 2 ≤ ((M₀ + 1) * R₁ * fN) ^ 2 := by
    have heq : (M₀ ^ 2 + 2 * M₀) * R₁ ^ 2 * fN ^ 2 =
        2 * ((1 / 2) * M₀ ^ 2 * R₁ ^ 2 * fN ^ 2 + M₀ * (R₁ ^ 2 * fN ^ 2)) := by ring
    have h1 : xN ^ 2 ≤ (M₀ ^ 2 + 2 * M₀) * R₁ ^ 2 * fN ^ 2 := by linarith only [hquad, hyoung, heq]
    have hdiff : ((M₀ + 1) * R₁ * fN) ^ 2 - (M₀ ^ 2 + 2 * M₀) * R₁ ^ 2 * fN ^ 2 =
        (R₁ * fN) ^ 2 := by ring
    have h2 : (M₀ ^ 2 + 2 * M₀) * R₁ ^ 2 * fN ^ 2 ≤ ((M₀ + 1) * R₁ * fN) ^ 2 := by
      linarith only [hdiff, sq_nonneg (R₁ * fN)]
    exact h1.trans h2
  have hM₁_eq : M₀ + 1 = (8 + 3 * c₀⁻¹ ^ 2) * (2 * Real.sqrt 2 / Real.sin (α * Real.pi / 2)) +
      10 * c₀⁻¹ ^ 2 + 3 := by dsimp only [M₀, Cα]; ring
  rw [fractionalDampedResolventBound_def, ← hM₁_eq]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hfinal_sq.trans_eq (by ring))

/-- **Quantitative imaginary-axis resolvent bound**: for every `ω : ℝ` such that `0 < η ∨ ω ≠ 0`,
`(ω : ℂ) * Complex.I` belongs to the resolvent set of `fractionalDampedGenerator` and satisfies
`‖resolvent 𝒜 (iω)‖ ≤ fractionalDampedResolventBound α c₀ ‖(η : ℂ) + (ω : ℂ) * I‖`. -/
theorem mem_resolventSet_and_norm_resolvent_imag_le_fractionalDampedGenerator
    [CompleteSpace V] [CompleteSpace H] {j : V →L[ℂ] H} (hj : Function.Injective j)
    {L : V →ₗ.[ℂ] H} (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    (hL_surj : Function.Surjective L) {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 ≤ η)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hcoerc : ∀ u : V, c₀ * ‖j u‖ ≤ ‖u‖)
    {ω : ℝ} (hηω : 0 < η ∨ ω ≠ 0) :
    ((ω : ℂ) * Complex.I) ∈ LinearPMap.resolventSet (fractionalDampedGenerator hj L hα0 hα1 η) ∧
      ‖LinearPMap.resolvent (fractionalDampedGenerator hj L hα0 hα1 η)
        ((ω : ℂ) * Complex.I)‖ ≤
          fractionalDampedResolventBound α c₀ ‖(η : ℂ) + (ω : ℂ) * Complex.I‖ :=
  mem_resolventSet_and_norm_resolvent_le_of_imag_lower_bound_fractional hj hL_symm
    hL_surj hα0 hα1 hη ω
    (fractionalDampedResolventBound_pos hα0 hα1 hc₀ (norm_add_imag_pos hηω))
    (norm_le_fractionalDampedResolventBound_mul hj hL_symm hα0 hα1 hη hc₀ hcoerc hηω)

private def resolventConst (α c₀ : ℝ) : ℝ :=
  (8 + 3 * c₀⁻¹ ^ 2) * (2 * Real.sqrt 2 / Real.sin (α * Real.pi / 2)) + 10 * c₀⁻¹ ^ 2 + 3

private lemma resolventConst_pos {α c₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc₀ : 0 < c₀) :
    0 < resolventConst α c₀ := by
  have hsin_pos : 0 < Real.sin (α * Real.pi / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  unfold resolventConst; positivity

/-- **Imaginary-axis resolvent bound in the regime `η > 0`**: `iℝ ⊆ ρ(𝒜)` and
`‖R(iω, 𝒜)‖ ≤ K * (1 + |ω|) ^ (1 - α)` for all `ω ∈ ℝ`. -/
theorem resolvent_bound_imag_eta_pos
    [CompleteSpace V] [CompleteSpace H] {j : V →L[ℂ] H} (hj : Function.Injective j)
    {L : V →ₗ.[ℂ] H} (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    (hL_surj : Function.Surjective L) {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hcoerc : ∀ u : V, c₀ * ‖j u‖ ≤ ‖u‖) :
    (∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈
        LinearPMap.resolventSet (fractionalDampedGenerator hj L hα0 hα1 η)) ∧
      ∃ K > 0, ∀ ω : ℝ,
        ‖LinearPMap.resolvent (fractionalDampedGenerator hj L hα0 hα1 η)
          ((ω : ℂ) * Complex.I)‖ ≤ K * (1 + |ω|) ^ (1 - α) := by
  have hmem := fun ω : ℝ ↦
    mem_resolventSet_and_norm_resolvent_imag_le_fractionalDampedGenerator
      hj hL_symm hL_surj hα0 hα1 hη.le hc₀ hcoerc (ω := ω) (Or.inl hη)
  have hC₀_pos : 0 < resolventConst α c₀ := resolventConst_pos hα0 hα1 hc₀
  set K : ℝ := resolventConst α c₀ * ((max η 1) ^ (1 - α) + η⁻¹)
  refine ⟨fun ω ↦ (hmem ω).1, K, by positivity, fun ω ↦ (hmem ω).2.trans ?_⟩
  rw [fractionalDampedResolventBound_def]
  change resolventConst α c₀ * (‖(η : ℂ) + (ω : ℂ) * Complex.I‖ ^ (1 - α) +
    ‖(η : ℂ) + (ω : ℂ) * Complex.I‖ ^ (-(1 : ℝ))) ≤ K * (1 + |ω|) ^ (1 - α)
  set r : ℝ := ‖(η : ℂ) + (ω : ℂ) * Complex.I‖
  have hr_ge : η ≤ r := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [norm_add_imag_sq]; linarith [sq_nonneg ω]
  have hr_le : r ≤ max η 1 * (1 + |ω|) :=
    (norm_add_imag_le_add_abs hη.le).trans
      (by nlinarith [le_max_left η 1, le_max_right η 1, abs_nonneg ω])
  have h1α : 0 ≤ 1 - α := by linarith
  have hpow1 : r ^ (1 - α) ≤ (max η 1) ^ (1 - α) * (1 + |ω|) ^ (1 - α) :=
    (Real.rpow_le_rpow (norm_nonneg _) hr_le h1α).trans_eq
      (Real.mul_rpow (by positivity) (by positivity))
  have hpow2 : r ^ (-(1 : ℝ)) ≤ η⁻¹ * (1 + |ω|) ^ (1 - α) := by
    have hinv : r ^ (-(1 : ℝ)) ≤ η⁻¹ := by rw [Real.rpow_neg_one]; exact inv_anti₀ hη hr_ge
    have h1ω : 1 ≤ (1 + |ω|) ^ (1 - α) := Real.one_le_rpow (by linarith [abs_nonneg ω]) h1α
    nlinarith [inv_pos.mpr hη]
  have hsum : r ^ (1 - α) + r ^ (-(1 : ℝ)) ≤
      ((max η 1) ^ (1 - α) + η⁻¹) * (1 + |ω|) ^ (1 - α) := by linarith
  exact (mul_le_mul_of_nonneg_left hsum hC₀_pos.le).trans_eq (by dsimp [K]; ring)

/-- **Imaginary-axis resolvent bounds in the regime `η = 0`**: `iℝ \ {0} ⊆ ρ(𝒜)` with
`‖R(iω, 𝒜)‖ ≤ K₀ * |ω|⁻¹` for `0 < |ω| ≤ 1` and `‖R(iω, 𝒜)‖ ≤ K₁ * |ω| ^ (1 - α)` for
`1 ≤ |ω|`. -/
theorem resolvent_bound_imag_eta_zero
    [CompleteSpace V] [CompleteSpace H] {j : V →L[ℂ] H} (hj : Function.Injective j)
    {L : V →ₗ.[ℂ] H} (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    (hL_surj : Function.Surjective L) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hcoerc : ∀ u : V, c₀ * ‖j u‖ ≤ ‖u‖) :
    (∀ ω : ℝ, ω ≠ 0 → ((ω : ℂ) * Complex.I) ∈
        LinearPMap.resolventSet (fractionalDampedGenerator hj L hα0 hα1 0)) ∧
      (∃ K₀ > 0, ∀ ω : ℝ, 0 < |ω| → |ω| ≤ 1 →
        ‖LinearPMap.resolvent (fractionalDampedGenerator hj L hα0 hα1 0)
          ((ω : ℂ) * Complex.I)‖ ≤ K₀ * |ω| ^ (-(1 : ℝ))) ∧
      (∃ K₁ > 0, ∀ ω : ℝ, 1 ≤ |ω| →
        ‖LinearPMap.resolvent (fractionalDampedGenerator hj L hα0 hα1 0)
          ((ω : ℂ) * Complex.I)‖ ≤ K₁ * |ω| ^ (1 - α)) := by
  have hmem := fun ω (hω : ω ≠ 0) ↦
    mem_resolventSet_and_norm_resolvent_imag_le_fractionalDampedGenerator
      hj hL_symm hL_surj hα0 hα1 le_rfl hc₀ hcoerc (ω := ω) (Or.inr hω)
  have hC₀_pos : 0 < resolventConst α c₀ := resolventConst_pos hα0 hα1 hc₀
  have hr_abs : ∀ ω : ℝ, ‖((0 : ℝ) : ℂ) + (ω : ℂ) * Complex.I‖ = |ω| := fun ω ↦ by simp
  refine ⟨fun ω hω ↦ (hmem ω hω).1,
    ⟨2 * resolventConst α c₀, by positivity, fun ω hω0 hω1 ↦ ?_⟩,
    ⟨2 * resolventConst α c₀, by positivity, fun ω hω1 ↦ ?_⟩⟩
  · refine (hmem ω (abs_pos.mp hω0)).2.trans ?_
    rw [fractionalDampedResolventBound_def, hr_abs ω]
    have hpow : |ω| ^ (1 - α) ≤ |ω| ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hω0 hω1 (by linarith)
    change resolventConst α c₀ * (|ω| ^ (1 - α) + |ω| ^ (-(1 : ℝ))) ≤
      2 * resolventConst α c₀ * |ω| ^ (-(1 : ℝ))
    nlinarith
  · refine (hmem ω (abs_pos.mp (lt_of_lt_of_le zero_lt_one hω1))).2.trans ?_
    rw [fractionalDampedResolventBound_def, hr_abs ω]
    have hpow : |ω| ^ (-(1 : ℝ)) ≤ |ω| ^ (1 - α) :=
      Real.rpow_le_rpow_of_exponent_le hω1 (by linarith)
    change resolventConst α c₀ * (|ω| ^ (1 - α) + |ω| ^ (-(1 : ℝ))) ≤
      2 * resolventConst α c₀ * |ω| ^ (1 - α)
    nlinarith

end QuantitativeResolvent

end SpectralAndResolvent

end Papers.arxiv_2405_18619

end
