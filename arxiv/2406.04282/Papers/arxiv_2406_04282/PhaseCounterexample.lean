module
/-
Source paper attribution (adapted work):
- Authors: Benedikt Böck, Michael Baur, Nurettin Turan, Dominik Semmler, Wolfgang Utschick
- Title: "A Statistical Characterization of Wireless Channels Conditioned on Side Information"
- Source: arXiv:2406.04282 (v1), https://arxiv.org/abs/2406.04282v1
- Copyright: Copyright © 2024 Benedikt Böck, Michael Baur, Nurettin Turan, Dominik Semmler,
  Wolfgang Utschick (retained under CC BY 4.0)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided "AS IS" without warranty of any kind; see Section 5 of the
  CC BY 4.0 Legal Code.
- Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the source
  paper; changes were made by translating the informal mathematical text into formal Lean 4 code.
- Non-endorsement: Neither the authors nor any attribution parties endorse this formalization or
  its use.
-/

public import Papers.arxiv_2406_04282.MainTheorem

/-!
# Counterexample: Marginal vs. Joint Conditional Phase Uniformity in Theorem 1

This module constructs a single-probability-space 2-path ($L = 2$, $M_{\mathrm{SC}} = 2$,
$M_{\mathrm{SN}} = M_{\mathrm{R}} = M_{\mathrm{T}} = 1$) channel model (`errataParams`,
`errataJointMeasure`, `errataJointPhaseVec`, `errataJointZ`) demonstrating the exact boundary
between Assumption 2, Equation (9),
and Theorem 1 (, `letter_arxiv.tex:202-215, 290-293`):

On the single probability space $(\mathbb{R} \times \mathbb{R}, P)$ with
$P = \mu_{\mathcal{U}([0, 1))} \times \mu_{\mathcal{U}([0, 1))}$, define
$\beta_0(\omega) = 2\pi\omega_1$,
$\beta_1(\omega) = 2\pi\,\mathrm{fract}(\omega_1 + \omega_2)$,
$\bm{\Xi}(\omega) \equiv \texttt{errataParams}$ ($\tau_0 = 0, \tau_1 = 1/2, p_0 = p_1 = 1$),
and side information $z(\omega) = \omega_2$. Under this **single** probability measure $P$:

1. Assumption 1 (`HasUniformPhases`) holds (`hasUniformPhases_errataJoint`).
2. Assumption 2 (`HasIndependentPhases`: prior mutual independence of $(\beta_0, \beta_1)$ and
   independence from $\bm{\Xi}$) holds (`hasIndependentPhases_errataJoint`).
3. Equation (9) (`HasMarginalCondUniformPhases`: $\beta_\ell \mid (\bm{\Xi}, z) \sim
   \mathcal{U}([0, 2\pi])$ for each $\ell$) holds (`hasMarginalCondUniformPhases_errataJoint`).
4. Both $\mathbb{E}[\bm{H} \mid z] = \bm{0}$ a.e. and $\mathbb{E}[\bm{H} \mid z \in A] = \bm{0}$
   hold (`condChannelMean_errataJoint_ae_eq_zero`, `eventChannelMean_errataJoint_eq_zero`).
5. Yet because $z = \omega_2$ couples the phase difference
   $\beta_1 - \beta_0 \equiv 2\pi z \pmod{2\pi}$, we have
   $|H(\omega)_{i_0}|^2 = 2 + 2\cos(2\pi z(\omega))$ and
   $|H(\omega)_{i_1}|^2 = 2 - 2\cos(2\pi z(\omega))$, so
   - $\mathbb{E}[\bm{H}\bm{H}^{\mathrm{H}} \mid z](\omega) \notin \bar{\mathcal{C}}_{\mathcal{T}}$
     for $P$-almost every $\omega$, and
   - on the positive-probability event $A = [0, 1/6]$ ($P(z^{-1}(A)) = 1/6 > 0$),
     $\mathbb{E}[\bm{H}\bm{H}^{\mathrm{H}} \mid z \in A] \notin \bar{\mathcal{C}}_{\mathcal{T}}$
     (`errata_marginal_uniform_not_fourDomainToeplitz`).
-/

@[expose] public section

namespace Papers.arxiv_2406_04282

open MeasureTheory ProbabilityTheory Complex Matrix
open scoped Matrix ComplexConjugate ENNReal ProbabilityTheory

section ErrataJointModel

/-- Concrete 2-path channel parameters ($L = 2$) for the counterexample to sufficiency of marginal
conditional phase uniformity (Eq. (9) , `letter_arxiv.tex:206-208`):
- Path $0$: $p_0 = 1$, $\tau_0 = 0$, $\nu_0 = 0$, $\theta_{\mathrm{R}, 0} = 0$,
  $\theta_{\mathrm{T}, 0} = 0$.
- Path $1$: $p_1 = 1$, $\tau_1 = 1/2$, $\nu_1 = 0$, $\theta_{\mathrm{R}, 1} = 0$,
  $\theta_{\mathrm{T}, 1} = 0$. -/
noncomputable def errataParams : ChannelParams 2 :=
  fun ℓ ↦
    if ℓ = 0 then
      { p := 1, τ := 0, ν := 0, θ_R := 0, θ_T := 0 }
    else
      { p := 1, τ := 1 / 2, ν := 0, θ_R := 0, θ_T := 0 }

/-- First subcarrier index $i_0 = (0, 0, 0, 0)$ in `ChannelIndex 2 1 1 1`. -/
def errataIdx0 : ChannelIndex 2 1 1 1 := (0, 0, 0, 0)

/-- Second subcarrier index $i_1 = (1, 0, 0, 0)$ in `ChannelIndex 2 1 1 1`. -/
def errataIdx1 : ChannelIndex 2 1 1 1 := (1, 0, 0, 0)

/-- Uniform probability measure $\mathcal{U}([0, 1))$ on $\mathbb{R}$, given by Lebesgue measure
conditioned on `Set.Ico 0 1`. -/
noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume[|Set.Ico (0 : ℝ) 1]

/-- `unitIntervalMeasure` equals the restriction of Lebesgue measure to `Set.Ico 0 1`. -/
theorem unitIntervalMeasure_eq_restrict :
    unitIntervalMeasure = volume.restrict (Set.Ico (0 : ℝ) 1) := by
  rw [unitIntervalMeasure, ProbabilityTheory.cond, Real.volume_Ico, sub_zero,
    ENNReal.ofReal_one, inv_one, one_smul]

/-- `unitIntervalMeasure` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureUnitIntervalMeasure :
    IsProbabilityMeasure unitIntervalMeasure := by
  refine ⟨?_⟩
  rw [unitIntervalMeasure_eq_restrict, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
    ENNReal.ofReal_one]

/-- Single joint probability measure $P = \mu_{\mathcal{U}([0, 1))} \times
\mu_{\mathcal{U}([0, 1))}$ on $\Omega = \mathbb{R} \times \mathbb{R}$. -/
noncomputable def errataJointMeasure : Measure (ℝ × ℝ) :=
  unitIntervalMeasure.prod unitIntervalMeasure

/-- `errataJointMeasure` is a probability measure on $\mathbb{R} \times \mathbb{R}$. -/
instance instIsProbabilityMeasureErrataJointMeasure :
    IsProbabilityMeasure errataJointMeasure := by
  dsimp [errataJointMeasure]
  infer_instance

/-- Phase vector $\bm{\beta}(\omega) = (2\pi\omega_1, 2\pi\,\mathrm{fract}(\omega_1 + \omega_2))$
on $(\mathbb{R} \times \mathbb{R}, \texttt{errataJointMeasure})$. -/
noncomputable def errataJointPhaseVec (ω : ℝ × ℝ) (ℓ : Fin 2) : ℝ :=
  if ℓ = 0 then 2 * Real.pi * ω.1 else 2 * Real.pi * Int.fract (ω.1 + ω.2)

/-- Deterministic channel parameter map $\bm{\Xi}(\omega) = \texttt{errataParams}$ for the
single-space counterexample. -/
noncomputable def errataJointXi (_ : ℝ × ℝ) : ChannelParams 2 :=
  errataParams

/-- Side information $z(\omega) = \omega_2$ exposing the fractional phase difference
$(\beta_1 - \beta_0)/(2\pi) \pmod{1}$. -/
def errataJointZ (ω : ℝ × ℝ) : ℝ := ω.2

private lemma measurable_intFloor : Measurable (Int.floor : ℝ → ℤ) := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion (Set.to_countable s) fun m _ ↦ by
    rw [Int.preimage_floor_singleton]
    exact measurableSet_Ico

private lemma measurable_intFract : Measurable (Int.fract : ℝ → ℝ) :=
  measurable_id.sub (measurable_from_top.comp measurable_intFloor)

/-- `errataJointPhaseVec` is measurable. -/
theorem measurable_errataJointPhaseVec : Measurable errataJointPhaseVec := by
  rw [measurable_pi_iff]
  intro ℓ
  by_cases h : ℓ = 0
  · simp only [errataJointPhaseVec, h, ↓reduceIte]
    exact measurable_const.mul measurable_fst
  · simp only [errataJointPhaseVec, h, ↓reduceIte]
    exact measurable_const.mul (measurable_intFract.comp (measurable_fst.add measurable_snd))

/-- `errataJointZ` is measurable. -/
theorem measurable_errataJointZ : Measurable errataJointZ :=
  measurable_snd

private lemma measurePreserving_fract_add (c : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ Int.fract (x + c)) unitIntervalMeasure unitIntervalMeasure := by
  have hm : Measurable (fun x : ℝ ↦ Int.fract (x + c)) :=
    measurable_intFract.comp (measurable_id.add measurable_const)
  refine ⟨hm, ?_⟩
  ext t ht
  rw [Measure.map_apply hm ht, unitIntervalMeasure_eq_restrict,
    Measure.restrict_apply (hm ht), Measure.restrict_apply ht]
  let f : ℝ := Int.fract c
  have hf0 : 0 ≤ f := Int.fract_nonneg c
  have hf1 : f < 1 := Int.fract_lt_one c
  have hfract_eq : ∀ x : ℝ, Int.fract (x + c) = Int.fract (x + f) := by
    intro x
    have hc : x + c = x + f + (⌊c⌋ : ℤ) := by
      dsimp [f]
      rw [← Int.self_sub_floor c]
      ring
    rw [hc, Int.fract_add_intCast]
  have hs_split : Set.Ico (0 : ℝ) 1 = Set.Ico 0 (1 - f) ∪ Set.Ico (1 - f) 1 := by
    ext x; simp only [Set.mem_Ico, Set.mem_union]; constructor
    · intro hx
      by_cases hlt : x < 1 - f
      · exact .inl ⟨hx.1, hlt⟩
      · exact .inr ⟨not_lt.mp hlt, hx.2⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · exact ⟨h0, lt_of_lt_of_le h1 (sub_le_self _ hf0)⟩
      · exact ⟨le_trans (sub_nonneg.mpr hf1.le) h0, h1⟩
  have hdisj_s : Disjoint (Set.Ico (0 : ℝ) (1 - f)) (Set.Ico (1 - f) 1) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_le_of_gt hx₁.2 hx₂.1
  have ht_split : Set.Ico (0 : ℝ) 1 = Set.Ico 0 f ∪ Set.Ico f 1 := by
    ext x; simp only [Set.mem_Ico, Set.mem_union]; constructor
    · intro hx
      by_cases hlt : x < f
      · exact .inl ⟨hx.1, hlt⟩
      · exact .inr ⟨not_lt.mp hlt, hx.2⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · exact ⟨h0, h1.trans hf1⟩
      · exact ⟨hf0.trans h0, h1⟩
  have hdisj_t : Disjoint (Set.Ico (0 : ℝ) f) (Set.Ico f 1) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_le_of_gt hx₁.2 hx₂.1
  have hpre1 :
      ((fun x : ℝ ↦ Int.fract (x + c)) ⁻¹' t) ∩ Set.Ico 0 (1 - f) =
        (fun x : ℝ ↦ x + f) ⁻¹' (t ∩ Set.Ico f 1) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, hfract_eq x]
    constructor
    · rintro ⟨hmem, hx0, hx1⟩
      have hxf : Int.fract (x + f) = x + f :=
        Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      rw [hxf] at hmem
      exact ⟨hmem, by linarith, by linarith⟩
    · rintro ⟨hmem, hxf0, hxf1⟩
      have hxf : Int.fract (x + f) = x + f :=
        Int.fract_eq_self.mpr ⟨by linarith, hxf1⟩
      rw [hxf]
      exact ⟨hmem, by linarith, by linarith⟩
  have hpre2 :
      ((fun x : ℝ ↦ Int.fract (x + c)) ⁻¹' t) ∩ Set.Ico (1 - f) 1 =
        (fun x : ℝ ↦ x + (f - 1)) ⁻¹' (t ∩ Set.Ico 0 f) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, hfract_eq x]
    constructor
    · rintro ⟨hmem, hx0, hx1⟩
      have hxf : Int.fract (x + f) = x + (f - 1) := by
        rw [show x + f = x + (f - 1) + (1 : ℤ) by push_cast; ring, Int.fract_add_intCast]
        exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      rw [hxf] at hmem
      exact ⟨hmem, by linarith, by linarith⟩
    · rintro ⟨hmem, hxf0, hxf1⟩
      have hxf : Int.fract (x + f) = x + (f - 1) := by
        rw [show x + f = x + (f - 1) + (1 : ℤ) by push_cast; ring, Int.fract_add_intCast]
        exact Int.fract_eq_self.mpr ⟨hxf0, by linarith⟩
      rw [hxf]
      exact ⟨hmem, by linarith, by linarith⟩
  nth_rw 1 [hs_split]
  rw [Set.inter_union_distrib_left,
    measure_union ((hdisj_s.mono Set.inter_subset_right Set.inter_subset_right))
      ((hm ht).inter measurableSet_Ico),
    hpre1, hpre2,
    (measurePreserving_add_right volume f).measure_preimage
      (ht.inter measurableSet_Ico).nullMeasurableSet,
    (measurePreserving_add_right volume (f - 1)).measure_preimage
      (ht.inter measurableSet_Ico).nullMeasurableSet,
    add_comm]
  rw [← measure_union (hdisj_t.mono Set.inter_subset_right Set.inter_subset_right)
    (ht.inter measurableSet_Ico),
    ← Set.inter_union_distrib_left, ← ht_split]

private lemma cond_volume_Ico_eq_uniformTwoPiMeasure :
    volume[|Set.Ico (0 : ℝ) (2 * Real.pi)] = uniformTwoPiMeasure := by
  rw [uniformTwoPiMeasure_def, ProbabilityTheory.cond, ProbabilityTheory.cond,
    Measure.restrict_congr_set Ico_ae_eq_Icc, Real.volume_Ico, Real.volume_Icc]

private lemma measurePreserving_scaleTwoPi :
    MeasurePreserving (fun x : ℝ ↦ (2 * Real.pi) * x) unitIntervalMeasure uniformTwoPiMeasure := by
  have hm : Measurable (fun x : ℝ ↦ (2 * Real.pi) * x) := measurable_const.mul measurable_id
  refine ⟨hm, ?_⟩
  ext t ht
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Measure.map_apply hm ht, unitIntervalMeasure_eq_restrict, Measure.restrict_apply (hm ht),
    ← cond_volume_Ico_eq_uniformTwoPiMeasure, ProbabilityTheory.cond_apply
      (μ := volume) (s := Set.Ico (0 : ℝ) (2 * Real.pi)) measurableSet_Ico t]
  have hpre : ((fun x : ℝ ↦ (2 * Real.pi) * x) ⁻¹' t) ∩ Set.Ico 0 1 =
      (fun x : ℝ ↦ (2 * Real.pi) * x) ⁻¹' (t ∩ Set.Ico 0 (2 * Real.pi)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    constructor
    · rintro ⟨hx, h0, h1⟩
      exact ⟨hx, mul_nonneg hpi.le h0, by nlinarith⟩
    · rintro ⟨hx, h0, h1⟩
      refine ⟨hx, nonneg_of_mul_nonneg_right h0 hpi, ?_⟩
      nlinarith
  rw [hpre, Real.volume_preimage_mul_left hpi.ne', Real.volume_Ico, sub_zero,
    abs_of_pos (inv_pos.mpr hpi), ← ENNReal.ofReal_inv_of_pos hpi, Set.inter_comm]

private noncomputable def errataT1 (ω : ℝ × ℝ) : ℝ × ℝ :=
  (ω.1, Int.fract (ω.1 + ω.2))

private noncomputable def errataT2 (ω : ℝ × ℝ) : ℝ × ℝ :=
  (ω.2, Int.fract (ω.1 + ω.2))

private lemma measurePreserving_errataT1 :
    MeasurePreserving errataT1 errataJointMeasure errataJointMeasure := by
  have hm : Measurable errataT1 :=
    measurable_fst.prodMk (measurable_intFract.comp (measurable_fst.add measurable_snd))
  refine ⟨hm, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS, errataJointMeasure, Measure.prod_apply (hm hS),
    Measure.prod_apply hS]
  refine lintegral_congr fun x ↦ ?_
  have hpre : Prod.mk x ⁻¹' (errataT1 ⁻¹' S) =
      (fun y : ℝ ↦ Int.fract (y + x)) ⁻¹' (Prod.mk x ⁻¹' S) := by
    ext y
    simp [errataT1, add_comm]
  rw [hpre]
  exact (measurePreserving_fract_add x).measure_preimage
    (hS.preimage measurable_prodMk_left).nullMeasurableSet

private lemma measurePreserving_errataT2 :
    MeasurePreserving errataT2 errataJointMeasure errataJointMeasure := by
  have hm : Measurable errataT2 :=
    measurable_snd.prodMk (measurable_intFract.comp (measurable_fst.add measurable_snd))
  refine ⟨hm, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS, errataJointMeasure, Measure.prod_apply_symm (hm hS),
    Measure.prod_apply hS]
  refine lintegral_congr fun y ↦ ?_
  have hpre : (fun x : ℝ ↦ (x, y)) ⁻¹' (errataT2 ⁻¹' S) =
      (fun x : ℝ ↦ Int.fract (x + y)) ⁻¹' (Prod.mk y ⁻¹' S) := by
    ext x
    simp [errataT2]
  rw [hpre]
  exact (measurePreserving_fract_add y).measure_preimage
    (hS.preimage measurable_prodMk_left).nullMeasurableSet

/-- Under `errataJointMeasure`, the phase vector `errataJointPhaseVec` has exact joint law
`uniformPhaseVecMeasure 2`. -/
theorem hasLaw_errataJointPhaseVec :
    HasLaw errataJointPhaseVec (uniformPhaseVecMeasure 2) errataJointMeasure := by
  refine ⟨measurable_errataJointPhaseVec.aemeasurable, ?_⟩
  symm
  rw [uniformPhaseVecMeasure_def]
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply measurable_errataJointPhaseVec (MeasurableSet.univ_pi hs),
    Fin.prod_univ_two]
  have hpre_eq : errataJointPhaseVec ⁻¹' Set.univ.pi s =
      errataT1 ⁻¹' (((fun x : ℝ ↦ 2 * Real.pi * x) ⁻¹' s 0) ×ˢ
        ((fun x : ℝ ↦ 2 * Real.pi * x) ⁻¹' s 1)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
      errataT1]
    constructor
    · intro h
      exact ⟨by simpa [errataJointPhaseVec] using h 0,
        by simpa [errataJointPhaseVec] using h 1⟩
    · rintro ⟨h0, h1⟩ ℓ
      fin_cases ℓ
      · simpa [errataJointPhaseVec] using h0
      · simpa [errataJointPhaseVec] using h1
  have hm0 : MeasurableSet ((fun x : ℝ ↦ 2 * Real.pi * x) ⁻¹' s 0) :=
    (measurable_const.mul measurable_id) (hs 0)
  have hm1 : MeasurableSet ((fun x : ℝ ↦ 2 * Real.pi * x) ⁻¹' s 1) :=
    (measurable_const.mul measurable_id) (hs 1)
  rw [hpre_eq, measurePreserving_errataT1.measure_preimage (hm0.prod hm1).nullMeasurableSet,
    errataJointMeasure, Measure.prod_prod,
    ← measurePreserving_scaleTwoPi.measure_preimage (hs 0).nullMeasurableSet,
    ← measurePreserving_scaleTwoPi.measure_preimage (hs 1).nullMeasurableSet]

/-- Under the single measure `errataJointMeasure`, `errataJointPhaseVec` satisfies Assumption 1
(`HasUniformPhases`, , Eq. (2) ). -/
theorem hasUniformPhases_errataJoint :
    HasUniformPhases errataJointPhaseVec errataJointMeasure := by
  intro ℓ
  exact (measurePreserving_eval_uniformPhaseVecMeasure 2 ℓ).hasLaw.comp hasLaw_errataJointPhaseVec

/-- Under the single measure `errataJointMeasure`, `errataJointPhaseVec` and `errataJointXi`
satisfy Assumption 2 (`HasIndependentPhases`, , Eqs. (3)–(4)):
`errataJointPhaseVec` is independent of `errataJointXi` and its coordinates are mutually
independent. -/
theorem hasIndependentPhases_errataJoint :
    HasIndependentPhases errataJointPhaseVec errataJointXi errataJointMeasure := by
  refine ⟨indepFun_const_right _ _, ?_⟩
  have hlaw := hasLaw_errataJointPhaseVec
  have heval (ℓ : Fin 2) :
      Measure.map (fun ω ↦ errataJointPhaseVec ω ℓ) errataJointMeasure = uniformTwoPiMeasure :=
    (hasUniformPhases_errataJoint ℓ).map_eq
  refine (iIndepFun_iff_map_fun_eq_pi_map (f := fun ℓ ω ↦ errataJointPhaseVec ω ℓ)
    fun ℓ ↦ ((measurable_pi_apply ℓ).comp measurable_errataJointPhaseVec).aemeasurable).mpr ?_
  simp only [heval]
  exact hlaw.map_eq.trans (uniformPhaseVecMeasure_def 2)

/-- Under the single measure `errataJointMeasure`, every individual phase
$\beta_\ell \mid (\bm{\Xi}, z)$ has conditional law $\mathcal{U}([0, 2\pi])$, satisfying
Equation (9) (, `HasMarginalCondUniformPhases`). -/
theorem hasMarginalCondUniformPhases_errataJoint :
    HasMarginalCondUniformPhases errataJointPhaseVec errataJointXi errataJointZ
      errataJointMeasure := by
  intro ℓ
  have hβℓ : Measurable fun ω : ℝ × ℝ ↦ errataJointPhaseVec ω ℓ :=
    (measurable_pi_apply ℓ).comp measurable_errataJointPhaseVec
  have hXz : Measurable fun ω : ℝ × ℝ ↦ (errataJointXi ω, errataJointZ ω) :=
    measurable_const.prodMk measurable_errataJointZ
  have hind : IndepFun (fun ω : ℝ × ℝ ↦ (errataJointXi ω, errataJointZ ω))
      (fun ω : ℝ × ℝ ↦ errataJointPhaseVec ω ℓ) errataJointMeasure := by
    have hz_ind : IndepFun errataJointZ (fun ω ↦ errataJointPhaseVec ω ℓ) errataJointMeasure := by
      have hfst_snd :
          IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd errataJointMeasure := by
        rw [indepFun_iff_map_prod_eq_prod_map_map
          measurable_fst.aemeasurable measurable_snd.aemeasurable,
          show (fun ω : ℝ × ℝ ↦ (ω.1, ω.2)) = id from rfl, Measure.map_id]
        dsimp [errataJointMeasure]
        rw [measurePreserving_fst.map_eq, measurePreserving_snd.map_eq]
      fin_cases ℓ
      · exact hfst_snd.symm.comp measurable_id (measurable_const.mul measurable_id)
      · dsimp
        have heq_z : errataJointZ = Prod.fst ∘ errataT2 := rfl
        have heq_b : (fun ω : ℝ × ℝ ↦ errataJointPhaseVec ω 1) =
            (fun x : ℝ ↦ 2 * Real.pi * x) ∘ Prod.snd ∘ errataT2 := rfl
        have hcomp : IndepFun (Prod.fst ∘ errataT2) (Prod.snd ∘ errataT2) errataJointMeasure := by
          rw [indepFun_iff_map_prod_eq_prod_map_map
            (measurable_fst.comp measurePreserving_errataT2.measurable).aemeasurable
            (measurable_snd.comp measurePreserving_errataT2.measurable).aemeasurable]
          have hpair : (fun ω : ℝ × ℝ ↦ ((Prod.fst ∘ errataT2) ω, (Prod.snd ∘ errataT2) ω)) =
              errataT2 := rfl
          rw [hpair, measurePreserving_errataT2.map_eq,
            ← Measure.map_map measurable_fst measurePreserving_errataT2.measurable,
            ← Measure.map_map measurable_snd measurePreserving_errataT2.measurable,
            measurePreserving_errataT2.map_eq]
          simpa [Measure.map_id] using (indepFun_iff_map_prod_eq_prod_map_map
            measurable_fst.aemeasurable measurable_snd.aemeasurable).mp hfst_snd
        rw [heq_z, heq_b]
        exact hcomp.comp measurable_id (measurable_const.mul measurable_id)
    have hpack : (fun ω : ℝ × ℝ ↦ (errataJointXi ω, errataJointZ ω)) =
        (fun z : ℝ ↦ (errataParams, z)) ∘ errataJointZ := rfl
    rw [hpack]
    exact hz_ind.comp (measurable_const.prodMk measurable_id) measurable_id
  refine ⟨hXz.aemeasurable.prodMk hβℓ.aemeasurable, ?_⟩
  have hmap_ℓ :
      Measure.map (fun ω : ℝ × ℝ ↦ errataJointPhaseVec ω ℓ) errataJointMeasure =
        uniformTwoPiMeasure :=
    (hasUniformPhases_errataJoint ℓ).map_eq
  rw [Measure.compProd_const, ← hmap_ℓ]
  exact (indepFun_iff_map_prod_eq_prod_map_map hXz.aemeasurable hβℓ.aemeasurable).mp hind

/-- Under `errataJointMeasure`, the conditional channel mean given $z$ vanishes almost everywhere
and every event-conditioned channel mean vanishes. -/
theorem condChannelMean_errataJoint_eq_zero :
    (∀ i : ChannelIndex 2 1 1 1,
      (fun ω ↦ condChannelMean 2 1 1 1 2 1 1 errataJointXi errataJointPhaseVec
        errataJointZ errataJointMeasure ω i) =ᵐ[errataJointMeasure] 0) ∧
    (∀ ⦃A : Set ℝ⦄, MeasurableSet A →
      eventChannelMean 2 1 1 1 2 1 1 errataJointXi errataJointPhaseVec
        errataJointZ errataJointMeasure A = 0) :=
  ⟨fun i ↦ condChannelMean_ae_eq_zero 2 1 1 1 2 1 1 measurable_errataJointPhaseVec
      measurable_const measurable_errataJointZ (fun _ ↦ integrable_const _)
      hasMarginalCondUniformPhases_errataJoint i,
    fun _ hA ↦ eventChannelMean_eq_zero 2 1 1 1 2 1 1 measurable_errataJointPhaseVec
      measurable_const measurable_errataJointZ (fun _ ↦ integrable_const _)
      hasMarginalCondUniformPhases_errataJoint hA⟩

private lemma pathSteeringVec_errata_idx0 (ℓ : Fin 2) :
    pathSteeringVec 2 1 1 1 1 1 (errataParams ℓ) errataIdx0 = 1 := by
  simp [pathSteeringVec_def, errataIdx0, fourDomainVec_apply, freqSteeringVec_apply,
    timeSteeringVec_apply, rxSteeringVec_apply, txSteeringVec_apply]

private lemma pathSteeringVec_errata_path0_idx1 :
    pathSteeringVec 2 1 1 1 1 1 (errataParams 0) errataIdx1 = 1 := by
  simp [pathSteeringVec_def, errataIdx1, errataParams, fourDomainVec_apply, freqSteeringVec_apply,
    timeSteeringVec_apply, rxSteeringVec_apply, txSteeringVec_apply]

private lemma pathSteeringVec_errata_path1_idx1 :
    pathSteeringVec 2 1 1 1 1 1 (errataParams 1) errataIdx1 = -1 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [pathSteeringVec_def, errataIdx1, errataParams, h10, ↓reduceIte, fourDomainVec_apply,
    freqSteeringVec_apply, timeSteeringVec_apply, rxSteeringVec_apply, txSteeringVec_apply,
    Fin.coe_ofNat_eq_mod, Nat.one_mod, Nat.zero_mod, CharP.cast_eq_zero, mul_zero, zero_mul,
    Complex.exp_zero, mul_one, Nat.cast_one]
  have harg : -Complex.I * ((2 * Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ) =
      -(Real.pi * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

private lemma exp_neg_I_errataJoint_one (ω : ℝ × ℝ) :
    Complex.exp (-Complex.I * (errataJointPhaseVec ω 1 : ℂ)) =
      Complex.exp (-Complex.I * (2 * Real.pi * ω.1 : ℂ)) *
        Complex.exp (-Complex.I * (2 * Real.pi * ω.2 : ℂ)) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [errataJointPhaseVec, h10, ↓reduceIte]
  rw [← Int.self_sub_floor (ω.1 + ω.2),
    show 2 * Real.pi * (ω.1 + ω.2 - (⌊ω.1 + ω.2⌋ : ℤ)) =
      (2 * Real.pi * ω.1 + 2 * Real.pi * ω.2) - (⌊ω.1 + ω.2⌋ : ℤ) * (2 * Real.pi) by ring,
    Complex.ofReal_sub, mul_sub, Complex.exp_sub]
  have hper : Complex.exp
      (-Complex.I * (((⌊ω.1 + ω.2⌋ : ℤ) : ℝ) * (2 * Real.pi) : ℝ)) = 1 := by
    rw [show -Complex.I * ((((⌊ω.1 + ω.2⌋ : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
        (-(⌊ω.1 + ω.2⌋ : ℤ) : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [hper, div_one, Complex.ofReal_add, mul_add, Complex.exp_add]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]

private lemma normSq_one_add_exp_neg_I (θ : ℝ) :
    ((1 + Complex.exp (-Complex.I * (θ : ℂ))) *
        star (1 + Complex.exp (-Complex.I * (θ : ℂ)))) =
      (2 + 2 * Real.cos θ : ℝ) := by
  rw [show star (1 + Complex.exp (-Complex.I * (θ : ℂ))) =
      (starRingEnd ℂ) (1 + Complex.exp (-Complex.I * (θ : ℂ))) from rfl,
    Complex.mul_conj']
  norm_cast
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : (1 + Complex.exp (-Complex.I * (θ : ℂ))).re = 1 + Real.cos θ := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have him : (1 + Complex.exp (-Complex.I * (θ : ℂ))).im = -Real.sin θ := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.add_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, zero_add]
  rw [hre, him]
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  nlinarith [htrig]

private lemma normSq_one_sub_exp_neg_I (θ : ℝ) :
    ((1 - Complex.exp (-Complex.I * (θ : ℂ))) *
        star (1 - Complex.exp (-Complex.I * (θ : ℂ)))) =
      (2 - 2 * Real.cos θ : ℝ) := by
  rw [show star (1 - Complex.exp (-Complex.I * (θ : ℂ))) =
      (starRingEnd ℂ) (1 - Complex.exp (-Complex.I * (θ : ℂ))) from rfl,
    Complex.mul_conj']
  norm_cast
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : (1 - Complex.exp (-Complex.I * (θ : ℂ))).re = 1 - Real.cos θ := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have him : (1 - Complex.exp (-Complex.I * (θ : ℂ))).im = Real.sin θ := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, zero_sub, neg_neg]
  rw [hre, him]
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  nlinarith [htrig]

/-- Exact pointwise formula for the $(i_0, i_0)$ and $(i_1, i_1)$ outer-product diagonal entries
in `errataJointModel`: $|H(\omega)_{i_0}|^2 = 2 + 2\cos(2\pi z(\omega))$ and
$|H(\omega)_{i_1}|^2 = 2 - 2\cos(2\pi z(\omega))$. -/
theorem vecOuter_channelVec_errataJoint_diag (ω : ℝ × ℝ) :
    vecOuter (channelVec 2 1 1 1 2 1 1 errataParams (errataJointPhaseVec ω))
        (channelVec 2 1 1 1 2 1 1 errataParams (errataJointPhaseVec ω))
        errataIdx0 errataIdx0 = ((2 + 2 * Real.cos (2 * Real.pi * errataJointZ ω) : ℝ) : ℂ) ∧
      vecOuter (channelVec 2 1 1 1 2 1 1 errataParams (errataJointPhaseVec ω))
        (channelVec 2 1 1 1 2 1 1 errataParams (errataJointPhaseVec ω))
        errataIdx1 errataIdx1 = ((2 - 2 * Real.cos (2 * Real.pi * errataJointZ ω) : ℝ) : ℂ) := by
  have hp0 : (errataParams 0).p = 1 := rfl
  have hp1 : (errataParams 1).p = 1 := rfl
  have hβ0 : errataJointPhaseVec ω 0 = 2 * Real.pi * ω.1 := rfl
  have hexp1 := exp_neg_I_errataJoint_one ω
  have hunit :
      Complex.exp (-Complex.I * (2 * Real.pi * ω.1 : ℂ)) *
        star (Complex.exp (-Complex.I * (2 * Real.pi * ω.1 : ℂ))) = 1 := by
    have hstar : star (Complex.exp (-Complex.I * (2 * Real.pi * ω.1 : ℂ))) =
        Complex.exp (Complex.I * (2 * Real.pi * ω.1 : ℂ)) := by
      simp only [RCLike.star_def, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I,
        map_ofNat, Complex.conj_ofReal, neg_neg]
    rw [hstar]
    simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
      exp_neg_I_mul_exp_I (2 * Real.pi * ω.1)
  constructor
  · have hH0 : channelVec 2 1 1 1 2 1 1 errataParams (errataJointPhaseVec ω) errataIdx0 =
        Complex.exp (-Complex.I * (2 * Real.pi * ω.1 : ℂ)) *
          (1 + Complex.exp (-Complex.I * ((2 * Real.pi * errataJointZ ω : ℝ) : ℂ))) := by
      rw [channelVec_apply, Fin.sum_univ_two, hp0, hp1, hβ0, Real.sqrt_one,
        pathSteeringVec_errata_idx0 0, pathSteeringVec_errata_idx0 1, hexp1]
      simp [errataJointZ]
      ring
    rw [vecOuter_apply, hH0, star_mul,
      show Complex.exp (-Complex.I * (2 * Real.pi * ω.1 : ℂ)) *
          (1 + Complex.exp (-Complex.I * ((2 * Real.pi * errataJointZ ω : ℝ) : ℂ))) *
          (star (1 + Complex.exp (-Complex.I * ((2 * Real.pi * errataJointZ ω : ℝ) : ℂ))) *
            star (Complex.exp (-Complex.I * (2 * Real.pi * ω.1 : ℂ)))) =
        (Complex.exp (-Complex.I * (2 * Real.pi * ω.1 : ℂ)) *
            star (Complex.exp (-Complex.I * (2 * Real.pi * ω.1 : ℂ)))) *
          ((1 + Complex.exp (-Complex.I * ((2 * Real.pi * errataJointZ ω : ℝ) : ℂ))) *
            star (1 + Complex.exp (-Complex.I * ((2 * Real.pi * errataJointZ ω : ℝ) : ℂ))))
        by ring,
      hunit, one_mul, normSq_one_add_exp_neg_I]
  · have hH1 : channelVec 2 1 1 1 2 1 1 errataParams (errataJointPhaseVec ω) errataIdx1 =
        Complex.exp (-Complex.I * (2 * Real.pi * ω.1 : ℂ)) *
          (1 - Complex.exp (-Complex.I * ((2 * Real.pi * errataJointZ ω : ℝ) : ℂ))) := by
      rw [channelVec_apply, Fin.sum_univ_two, hp0, hp1, hβ0, Real.sqrt_one,
        pathSteeringVec_errata_path0_idx1, pathSteeringVec_errata_path1_idx1, hexp1]
      simp [errataJointZ]
      ring
    rw [vecOuter_apply, hH1, star_mul,
      show Complex.exp (-Complex.I * (2 * Real.pi * ω.1 : ℂ)) *
          (1 - Complex.exp (-Complex.I * ((2 * Real.pi * errataJointZ ω : ℝ) : ℂ))) *
          (star (1 - Complex.exp (-Complex.I * ((2 * Real.pi * errataJointZ ω : ℝ) : ℂ))) *
            star (Complex.exp (-Complex.I * (2 * Real.pi * ω.1 : ℂ)))) =
        (Complex.exp (-Complex.I * (2 * Real.pi * ω.1 : ℂ)) *
            star (Complex.exp (-Complex.I * (2 * Real.pi * ω.1 : ℂ)))) *
          ((1 - Complex.exp (-Complex.I * ((2 * Real.pi * errataJointZ ω : ℝ) : ℂ))) *
            star (1 - Complex.exp (-Complex.I * ((2 * Real.pi * errataJointZ ω : ℝ) : ℂ))))
        by ring,
      hunit, one_mul, normSq_one_sub_exp_neg_I]

private lemma integrable_two_add_mul_cos (c : ℝ) (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    Integrable (fun ω : ℝ × ℝ ↦ 2 + c * Real.cos (2 * Real.pi * errataJointZ ω)) μ := by
  refine (integrable_const (2 : ℝ)).add ((Integrable.of_bound ?_ 1 ?_).const_mul c)
  · exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable.comp
      measurable_errataJointZ).aestronglyMeasurable
  · exact ae_of_all _ fun ω ↦ by
      simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (2 * Real.pi * errataJointZ ω)

private lemma integrable_two_sub_mul_cos (c : ℝ) (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    Integrable (fun ω : ℝ × ℝ ↦ 2 - c * Real.cos (2 * Real.pi * errataJointZ ω)) μ := by
  refine (integrable_const (2 : ℝ)).sub ((Integrable.of_bound ?_ 1 ?_).const_mul c)
  · exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable.comp
      measurable_errataJointZ).aestronglyMeasurable
  · exact ae_of_all _ fun ω ↦ by
      simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (2 * Real.pi * errataJointZ ω)

/-- Under `errataJointMeasure`, the conditional second-moment matrix `condChannelCov` has diagonal
entries $2 + 2\cos(2\pi z(\omega))$ and $2 - 2\cos(2\pi z(\omega))$ almost everywhere, so it
violates four-domain Toeplitz covariance membership `errataJointMeasure`-almost everywhere. -/
theorem condChannelCov_errataJoint_ae_not_fourDomainToeplitz :
    ∀ᵐ ω ∂errataJointMeasure,
      condChannelCov 2 1 1 1 2 1 1 errataJointXi errataJointPhaseVec errataJointZ
        errataJointMeasure ω ∉ fourDomainToeplitzCovSet 2 1 1 1 := by
  have hm0 : StronglyMeasurable[MeasurableSpace.comap errataJointZ inferInstance]
      (fun ω : ℝ × ℝ ↦ ((2 + 2 * Real.cos (2 * Real.pi * errataJointZ ω) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_const.add
      (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))))).stronglyMeasurable.comp_measurable
      (Measurable.of_comap_le le_rfl)
  have hm1 : StronglyMeasurable[MeasurableSpace.comap errataJointZ inferInstance]
      (fun ω : ℝ × ℝ ↦ ((2 - 2 * Real.cos (2 * Real.pi * errataJointZ ω) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub
      (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))))).stronglyMeasurable.comp_measurable
      (Measurable.of_comap_le le_rfl)
  have hint0 : Integrable
      (fun ω : ℝ × ℝ ↦ ((2 + 2 * Real.cos (2 * Real.pi * errataJointZ ω) : ℝ) : ℂ))
      errataJointMeasure :=
    (integrable_two_add_mul_cos 2 errataJointMeasure).ofReal
  have hint1 : Integrable
      (fun ω : ℝ × ℝ ↦ ((2 - 2 * Real.cos (2 * Real.pi * errataJointZ ω) : ℝ) : ℂ))
      errataJointMeasure :=
    (integrable_two_sub_mul_cos 2 errataJointMeasure).ofReal
  have hce0 :
      (fun ω ↦ condChannelCov 2 1 1 1 2 1 1 errataJointXi errataJointPhaseVec errataJointZ
        errataJointMeasure ω errataIdx0 errataIdx0) =ᵐ[errataJointMeasure]
        fun ω ↦ ((2 + 2 * Real.cos (2 * Real.pi * errataJointZ ω) : ℝ) : ℂ) := by
    have hfun :
        (fun ω ↦ vecOuter (channelVec 2 1 1 1 2 1 1 (errataJointXi ω) (errataJointPhaseVec ω))
            (channelVec 2 1 1 1 2 1 1 (errataJointXi ω) (errataJointPhaseVec ω))
            errataIdx0 errataIdx0) =
          fun ω ↦ ((2 + 2 * Real.cos (2 * Real.pi * errataJointZ ω) : ℝ) : ℂ) := by
      ext ω; exact (vecOuter_channelVec_errataJoint_diag ω).1
    change errataJointMeasure[fun ω ↦
        vecOuter (channelVec 2 1 1 1 2 1 1 (errataJointXi ω) (errataJointPhaseVec ω))
          (channelVec 2 1 1 1 2 1 1 (errataJointXi ω) (errataJointPhaseVec ω))
          errataIdx0 errataIdx0 | MeasurableSpace.comap errataJointZ inferInstance] =ᵐ[
            errataJointMeasure] _
    rw [hfun, condExp_of_stronglyMeasurable measurable_errataJointZ.comap_le hm0 hint0]
  have hce1 :
      (fun ω ↦ condChannelCov 2 1 1 1 2 1 1 errataJointXi errataJointPhaseVec errataJointZ
        errataJointMeasure ω errataIdx1 errataIdx1) =ᵐ[errataJointMeasure]
        fun ω ↦ ((2 - 2 * Real.cos (2 * Real.pi * errataJointZ ω) : ℝ) : ℂ) := by
    have hfun :
        (fun ω ↦ vecOuter (channelVec 2 1 1 1 2 1 1 (errataJointXi ω) (errataJointPhaseVec ω))
            (channelVec 2 1 1 1 2 1 1 (errataJointXi ω) (errataJointPhaseVec ω))
            errataIdx1 errataIdx1) =
          fun ω ↦ ((2 - 2 * Real.cos (2 * Real.pi * errataJointZ ω) : ℝ) : ℂ) := by
      ext ω; exact (vecOuter_channelVec_errataJoint_diag ω).2
    change errataJointMeasure[fun ω ↦
        vecOuter (channelVec 2 1 1 1 2 1 1 (errataJointXi ω) (errataJointPhaseVec ω))
          (channelVec 2 1 1 1 2 1 1 (errataJointXi ω) (errataJointPhaseVec ω))
          errataIdx1 errataIdx1 | MeasurableSpace.comap errataJointZ inferInstance] =ᵐ[
            errataJointMeasure] _
    rw [hfun, condExp_of_stronglyMeasurable measurable_errataJointZ.comap_le hm1 hint1]
  have hω2_mem : ∀ᵐ ω ∂errataJointMeasure, ω.2 ∈ Set.Ico (0 : ℝ) 1 := by
    rw [ae_iff,
      show {a : ℝ × ℝ | ¬a.2 ∈ Set.Ico (0 : ℝ) 1} = Set.univ ×ˢ (Set.Ico (0 : ℝ) 1)ᶜ by
        ext ⟨x, y⟩; simp,
      errataJointMeasure, Measure.prod_prod, measure_univ, one_mul,
      unitIntervalMeasure_eq_restrict, Measure.restrict_apply measurableSet_Ico.compl,
      Set.compl_inter_self, measure_empty]
  have hcos_nz : ∀ᵐ ω ∂errataJointMeasure, Real.cos (2 * Real.pi * errataJointZ ω) ≠ 0 := by
    have hset_meas : MeasurableSet
        {y : ℝ | y ∈ Set.Ico (0 : ℝ) 1 ∧ Real.cos (2 * Real.pi * y) = 0} :=
      measurableSet_Ico.inter (measurableSet_eq_fun
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable)
        measurable_const)
    have hzero_set : unitIntervalMeasure
        {y : ℝ | y ∈ Set.Ico (0 : ℝ) 1 ∧ Real.cos (2 * Real.pi * y) = 0} = 0 := by
      have hsub : {y : ℝ | y ∈ Set.Ico (0 : ℝ) 1 ∧ Real.cos (2 * Real.pi * y) = 0} ⊆
          ({1 / 4, 3 / 4} : Set ℝ) := by
        rintro y ⟨⟨hy0, hy1⟩, hcos⟩
        have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
        by_cases hhalf : y ≤ 1 / 2
        · have heq := Real.strictAntiOn_cos.injOn ⟨by nlinarith, by nlinarith⟩
            ⟨by positivity, by linarith⟩ (hcos.trans Real.cos_pi_div_two.symm)
          left
          exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
            2 * Real.pi * (y - 1 / 4) = 0)).resolve_left (by positivity))
        · have hcos' : Real.cos (2 * Real.pi - 2 * Real.pi * y) = Real.cos (Real.pi / 2) := by
            rw [Real.cos_two_pi_sub, hcos, Real.cos_pi_div_two]
          have heq := Real.strictAntiOn_cos.injOn ⟨by nlinarith, by nlinarith⟩
            ⟨by positivity, by linarith⟩ hcos'
          right
          exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
            2 * Real.pi * (y - 3 / 4) = 0)).resolve_left (by positivity))
      have hvol_pair : volume ({1 / 4, 3 / 4} : Set ℝ) = 0 := by
        rw [show ({1 / 4, 3 / 4} : Set ℝ) = {1 / 4} ∪ {3 / 4} from rfl]
        exact measure_union_null Real.volume_singleton Real.volume_singleton
      rw [unitIntervalMeasure_eq_restrict, Measure.restrict_apply hset_meas]
      exact measure_mono_null (Set.inter_subset_left.trans hsub) hvol_pair
    have hprod_zero : errataJointMeasure
        (Set.univ ×ˢ {y : ℝ | y ∈ Set.Ico (0 : ℝ) 1 ∧ Real.cos (2 * Real.pi * y) = 0}) = 0 := by
      rw [errataJointMeasure, Measure.prod_prod, measure_univ, one_mul]
      exact hzero_set
    have hae_not : ∀ᵐ ω ∂errataJointMeasure,
        ¬ (ω.2 ∈ Set.Ico (0 : ℝ) 1 ∧ Real.cos (2 * Real.pi * ω.2) = 0) := by
      rw [ae_iff]
      convert hprod_zero using 2
      ext ω
      simp [and_assoc]
    filter_upwards [hω2_mem, hae_not] with ω hω2 hnz
    exact fun h0 ↦ hnz ⟨hω2, h0⟩
  filter_upwards [hce0, hce1, hcos_nz] with ω h0 h1 hnz hmem
  have hdiag := hmem.1.diag_eq errataIdx0 errataIdx1
  rw [h0, h1] at hdiag
  have hreal := congrArg Complex.re hdiag
  simp only [Complex.ofReal_re] at hreal
  exact hnz (by linarith)

/-- On the positive-probability event $A = [0, 1/6]$ ($P(z^{-1}(A)) = 1/6 > 0$) under
`errataJointMeasure`, the event-conditioned covariance matrix `eventChannelCov` does not belong to
`fourDomainToeplitzCovSet 2 1 1 1`. -/
theorem eventChannelCov_errataJoint_not_fourDomainToeplitz :
    let A : Set ℝ := Set.Icc (0 : ℝ) (1 / 6)
    MeasurableSet A ∧
    0 < errataJointMeasure (errataJointZ ⁻¹' A) ∧
    eventChannelCov 2 1 1 1 2 1 1 errataJointXi errataJointPhaseVec errataJointZ
      errataJointMeasure A ∉ fourDomainToeplitzCovSet 2 1 1 1 := by
  intro A
  have hA : MeasurableSet A := measurableSet_Icc
  have hmeas_pre : errataJointMeasure (errataJointZ ⁻¹' A) = ENNReal.ofReal (1 / 6) := by
    have hpre : errataJointZ ⁻¹' A = Set.univ ×ˢ A := by ext ω; simp [errataJointZ, A]
    have hsub : A ∩ Set.Ico (0 : ℝ) 1 = A :=
      Set.inter_eq_left.mpr fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
    rw [hpre, errataJointMeasure, Measure.prod_prod, measure_univ, one_mul,
      unitIntervalMeasure_eq_restrict, Measure.restrict_apply hA, hsub, Real.volume_Icc, sub_zero]
  refine ⟨hA, by rw [hmeas_pre]; exact ENNReal.ofReal_pos.mpr (by norm_num), fun hmem ↦ ?_⟩
  have hdiag := hmem.1.diag_eq errataIdx0 errataIdx1
  let μ := errataJointMeasure[|errataJointZ ⁻¹' A]
  have hpos : errataJointMeasure (errataJointZ ⁻¹' A) ≠ 0 := by
    rw [hmeas_pre]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hfin : errataJointMeasure (errataJointZ ⁻¹' A) ≠ ⊤ := measure_ne_top _ _
  have hprob : IsProbabilityMeasure μ := cond_isProbabilityMeasure_of_finite hpos hfin
  have h0_eq : eventChannelCov 2 1 1 1 2 1 1 errataJointXi errataJointPhaseVec errataJointZ
      errataJointMeasure A errataIdx0 errataIdx0 =
      ∫ ω, ((2 + 2 * Real.cos (2 * Real.pi * errataJointZ ω) : ℝ) : ℂ) ∂μ := by
    change ∫ ω, vecOuter (channelVec 2 1 1 1 2 1 1 (errataJointXi ω) (errataJointPhaseVec ω))
        (channelVec 2 1 1 1 2 1 1 (errataJointXi ω) (errataJointPhaseVec ω))
        errataIdx0 errataIdx0 ∂μ = _
    congr 1; ext ω; exact (vecOuter_channelVec_errataJoint_diag ω).1
  have h1_eq : eventChannelCov 2 1 1 1 2 1 1 errataJointXi errataJointPhaseVec errataJointZ
      errataJointMeasure A errataIdx1 errataIdx1 =
      ∫ ω, ((2 - 2 * Real.cos (2 * Real.pi * errataJointZ ω) : ℝ) : ℂ) ∂μ := by
    change ∫ ω, vecOuter (channelVec 2 1 1 1 2 1 1 (errataJointXi ω) (errataJointPhaseVec ω))
        (channelVec 2 1 1 1 2 1 1 (errataJointXi ω) (errataJointPhaseVec ω))
        errataIdx1 errataIdx1 ∂μ = _
    congr 1; ext ω; exact (vecOuter_channelVec_errataJoint_diag ω).2
  have hint0 : Integrable (fun ω : ℝ × ℝ ↦ 2 + 2 * Real.cos (2 * Real.pi * errataJointZ ω)) μ :=
    integrable_two_add_mul_cos 2 μ
  have hint1 : Integrable (fun ω : ℝ × ℝ ↦ 2 - 2 * Real.cos (2 * Real.pi * errataJointZ ω)) μ :=
    integrable_two_sub_mul_cos 2 μ
  have hre0 : (eventChannelCov 2 1 1 1 2 1 1 errataJointXi errataJointPhaseVec errataJointZ
      errataJointMeasure A errataIdx0 errataIdx0).re =
      ∫ ω, (2 + 2 * Real.cos (2 * Real.pi * errataJointZ ω)) ∂μ := by
    rw [h0_eq]
    exact (Complex.reCLM.integral_comp_comm hint0.ofReal).symm
  have hre1 : (eventChannelCov 2 1 1 1 2 1 1 errataJointXi errataJointPhaseVec errataJointZ
      errataJointMeasure A errataIdx1 errataIdx1).re =
      ∫ ω, (2 - 2 * Real.cos (2 * Real.pi * errataJointZ ω)) ∂μ := by
    rw [h1_eq]
    exact (Complex.reCLM.integral_comp_comm hint1.ofReal).symm
  have hae_A : ∀ᵐ ω ∂μ, ω ∈ errataJointZ ⁻¹' A :=
    ae_cond_mem (measurable_errataJointZ hA)
  have hlow0 : 3 ≤ ∫ ω, (2 + 2 * Real.cos (2 * Real.pi * errataJointZ ω)) ∂μ := by
    have hle : (fun _ : ℝ × ℝ ↦ (3 : ℝ)) ≤ᵐ[μ]
        fun ω ↦ 2 + 2 * Real.cos (2 * Real.pi * errataJointZ ω) := by
      filter_upwards [hae_A] with ω hω
      have hcos : 1 / 2 ≤ Real.cos (2 * Real.pi * errataJointZ ω) := by
        rw [← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (by positivity) hω.1)
          (by linarith [Real.pi_pos]) (by nlinarith [hω.2, Real.pi_pos])
      linarith
    calc (3 : ℝ) = ∫ _ : ℝ × ℝ, (3 : ℝ) ∂μ := by simp
      _ ≤ ∫ ω, (2 + 2 * Real.cos (2 * Real.pi * errataJointZ ω)) ∂μ :=
        integral_mono_ae (integrable_const _) hint0 hle
  have hhigh1 : ∫ ω, (2 - 2 * Real.cos (2 * Real.pi * errataJointZ ω)) ∂μ ≤ 1 := by
    have hle : (fun ω ↦ 2 - 2 * Real.cos (2 * Real.pi * errataJointZ ω)) ≤ᵐ[μ]
        fun _ : ℝ × ℝ ↦ (1 : ℝ) := by
      filter_upwards [hae_A] with ω hω
      have hcos : 1 / 2 ≤ Real.cos (2 * Real.pi * errataJointZ ω) := by
        rw [← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (by positivity) hω.1)
          (by linarith [Real.pi_pos]) (by nlinarith [hω.2, Real.pi_pos])
      linarith
    calc ∫ ω, (2 - 2 * Real.cos (2 * Real.pi * errataJointZ ω)) ∂μ
        ≤ ∫ _ : ℝ × ℝ, (1 : ℝ) ∂μ := integral_mono_ae hint1 (integrable_const _) hle
      _ = 1 := by simp
  have hre_eq := congrArg Complex.re hdiag
  rw [hre0, hre1] at hre_eq
  linarith

/-- On `errataJointMeasure`, `HasJointCondUniformPhases` cannot hold (since Theorem 1 would
otherwise place every event-conditioned covariance matrix inside `fourDomainToeplitzCovSet`). -/
theorem not_hasJointCondUniformPhases_errataJoint :
    ¬ HasJointCondUniformPhases errataJointPhaseVec errataJointXi errataJointZ
        errataJointMeasure := by
  intro hjoint
  obtain ⟨hA, _, hnot⟩ := eventChannelCov_errataJoint_not_fourDomainToeplitz
  exact hnot (mem_fourDomainToeplitzCovSet_eventChannelCov 2 1 1 1 2 1 1
    measurable_errataJointPhaseVec measurable_const measurable_errataJointZ
    (fun _ _ ↦ integrable_const _) hjoint hA)

/-- **Single-Probability-Space Counterexample to Sufficiency of Marginal Conditional Phase
Uniformity** (Eq. (9) , `README.md#formalization-notes` item 1):
on the single probability space $(\mathbb{R} \times \mathbb{R}, \texttt{errataJointMeasure})$,
1. Assumption 1 (`HasUniformPhases`) holds,
2. Assumption 2 (`HasIndependentPhases`) holds,
3. Equation (9) (`HasMarginalCondUniformPhases`) holds,
4. the conditional channel mean vanishes (`condChannelMean =ᵐ 0` and `eventChannelMean = 0`),
yet
5. `condChannelCov` fails to lie in `fourDomainToeplitzCovSet 2 1 1 1` almost everywhere, and
6. on $A = [0, 1/6]$ ($P(z^{-1}(A)) > 0$), `eventChannelCov ∉ fourDomainToeplitzCovSet 2 1 1 1`.
-/
theorem errata_marginal_uniform_not_fourDomainToeplitz :
    HasUniformPhases errataJointPhaseVec errataJointMeasure ∧
    HasIndependentPhases errataJointPhaseVec errataJointXi errataJointMeasure ∧
    HasMarginalCondUniformPhases errataJointPhaseVec errataJointXi errataJointZ
      errataJointMeasure ∧
    (∀ i : ChannelIndex 2 1 1 1,
      (fun ω ↦ condChannelMean 2 1 1 1 2 1 1 errataJointXi errataJointPhaseVec
        errataJointZ errataJointMeasure ω i) =ᵐ[errataJointMeasure] 0) ∧
    (∀ ⦃A : Set ℝ⦄, MeasurableSet A →
      eventChannelMean 2 1 1 1 2 1 1 errataJointXi errataJointPhaseVec
        errataJointZ errataJointMeasure A = 0) ∧
    (∀ᵐ ω ∂errataJointMeasure,
      condChannelCov 2 1 1 1 2 1 1 errataJointXi errataJointPhaseVec errataJointZ
        errataJointMeasure ω ∉ fourDomainToeplitzCovSet 2 1 1 1) ∧
    (∃ A : Set ℝ, MeasurableSet A ∧
      0 < errataJointMeasure (errataJointZ ⁻¹' A) ∧
      eventChannelCov 2 1 1 1 2 1 1 errataJointXi errataJointPhaseVec errataJointZ
        errataJointMeasure A ∉ fourDomainToeplitzCovSet 2 1 1 1) :=
  ⟨hasUniformPhases_errataJoint, hasIndependentPhases_errataJoint,
    hasMarginalCondUniformPhases_errataJoint, condChannelMean_errataJoint_eq_zero.1,
    condChannelMean_errataJoint_eq_zero.2, condChannelCov_errataJoint_ae_not_fourDomainToeplitz,
    ⟨Set.Icc (0 : ℝ) (1 / 6), eventChannelCov_errataJoint_not_fourDomainToeplitz⟩⟩

end ErrataJointModel

end Papers.arxiv_2406_04282
