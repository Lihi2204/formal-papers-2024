module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahar Mendelson, Grigoris Paouris, Roman
   Vershynin, "Can we spot a fake?", arXiv:2410.18880 (v1), https://arxiv.org/abs/2410.18880.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18880.Defs

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Papers.arxiv_2410_18880.MaureySamson
import Papers.arxiv_2410_18880.UndetectableLower

/-!
# Non-Gaussian Extensions and Focused Width (`arXiv:2410.18880v1`, Sections 4–5)

This module formalizes the non-Gaussian detectability and undetectability theorems from Section 4
and the focused width theory from Section 5 of Mendelson, Paouris, and Vershynin,
*Can we spot a fake?* (`arXiv:2410.18880v1`), under standard Lean axioms:

- `detectable_upper_nonGaussian` (Theorem 4.1): Markov
  detectability for arbitrary random vectors `X` and origin-symmetric sets `T` when
  `r > 2 u · w̄_X(T)`.
- `undetectable_lower_nonGaussian` (Theorem 4.2):
  undetectability for independent, symmetric, `[-1, 1]`-valued coordinates and closed highly
  symmetric sets `T`, with exact tail constant `2 exp(-u² / 16)` proved via Maurey–Samson
  infimal-convolution concentration on `[0, 1]ⁿ` and sign-flipping invariance.
- `focusedWidth_eq_sInf_scaledWidth` (Definition 5.1 equivalence): polar-scaling duality between
  `IsFocusedCover` and
  `IsScaledFocusedCover`.
- `focusedWidth_le_scaledWidth` (Lemma 5.2): `w̃_X(T) ≤ w̄_X(T)`.
- `detectable_upper_focused` (Theorem 5.3): detectability for
  general random vectors `X` and origin-symmetric sets `T` when `r > 2 u · w̃_X(T)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Pointwise

namespace Papers.arxiv_2410_18880

/-! ### Auxiliary Properties of the Scaled Support Function -/

section ScaledSupport

variable {n : ℕ}

private def scaledSup (H : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun h : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x h / ‖h‖ ^ 2) '' H)

private lemma bddAbove_scaledSup (H : Set (EuclideanSpace ℝ (Fin n))) (hρ : 0 < inradius H)
    (x : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun h : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x h / ‖h‖ ^ 2) '' H) := by
  refine ⟨‖x‖ / inradius H, fun _ ⟨h, hh, h_eq⟩ ↦ h_eq ▸ ?_⟩
  have hh_pos : 0 < ‖h‖ := norm_pos_of_inradius_pos hρ hh
  calc inner ℝ x h / ‖h‖ ^ 2
      ≤ (‖x‖ * ‖h‖) / ‖h‖ ^ 2 :=
        div_le_div_of_nonneg_right (real_inner_le_norm x h) (sq_nonneg _)
    _ = ‖x‖ / ‖h‖ := by field_simp [hh_pos.ne']
    _ ≤ ‖x‖ / inradius H := div_le_div_of_nonneg_left (norm_nonneg _) hρ (inradius_le hh)

private lemma scaledSup_le_norm_div (H : Set (EuclideanSpace ℝ (Fin n))) (hρ : 0 < inradius H)
    (x : EuclideanSpace ℝ (Fin n)) :
    scaledSup H x ≤ ‖x‖ / inradius H := by
  refine csSup_le ((nonempty_of_inradius_pos hρ).image _) fun _ ⟨h, hh, h_eq⟩ ↦ h_eq ▸ ?_
  have hh_pos : 0 < ‖h‖ := norm_pos_of_inradius_pos hρ hh
  calc inner ℝ x h / ‖h‖ ^ 2
      ≤ (‖x‖ * ‖h‖) / ‖h‖ ^ 2 :=
        div_le_div_of_nonneg_right (real_inner_le_norm x h) (sq_nonneg _)
    _ = ‖x‖ / ‖h‖ := by field_simp [hh_pos.ne']
    _ ≤ ‖x‖ / inradius H := div_le_div_of_nonneg_left (norm_nonneg _) hρ (inradius_le hh)

private lemma scaledSup_nonneg (H : Set (EuclideanSpace ℝ (Fin n)))
    (hH_sym : isOriginSymmetric H) (hρ : 0 < inradius H)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ scaledSup H x := by
  obtain ⟨h₀, hh₀⟩ := nonempty_of_inradius_pos hρ
  have hbdd := bddAbove_scaledSup H hρ x
  have h1 : inner ℝ x h₀ / ‖h₀‖ ^ 2 ≤ scaledSup H x := le_csSup hbdd ⟨h₀, hh₀, rfl⟩
  have h2 : inner ℝ x (-h₀) / ‖-h₀‖ ^ 2 ≤ scaledSup H x :=
    le_csSup hbdd ⟨-h₀, hH_sym h₀ hh₀, rfl⟩
  rw [inner_neg_right, norm_neg, neg_div] at h2
  linarith

private lemma scaledWidth_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → EuclideanSpace ℝ (Fin n)) (P : Measure Ω)
    {H : Set (EuclideanSpace ℝ (Fin n))} (hH_sym : isOriginSymmetric H)
    (hρ : 0 < inradius H) :
    0 ≤ scaledWidth X P H :=
  integral_nonneg fun ω ↦ scaledSup_nonneg H hH_sym hρ (X ω)

private lemma integrable_scaledSup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX_meas : Measurable X) (hX_int : Integrable X P)
    {H : Set (EuclideanSpace ℝ (Fin n))} (hH_sym : isOriginSymmetric H)
    (hρ : 0 < inradius H) :
    Integrable (fun ω ↦ scaledSup H (X ω)) P := by
  have hmeas : Measurable (fun ω ↦ scaledSup H (X ω)) :=
    (lipschitzWith_scaledSup hρ).continuous.measurable.comp hX_meas
  refine (hX_int.norm.const_mul (1 / inradius H)).mono' hmeas.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  rw [Real.norm_of_nonneg (scaledSup_nonneg H hH_sym hρ (X ω)), one_div, inv_mul_eq_div]
  exact scaledSup_le_norm_div H hρ (X ω)

private lemma probReal_compl_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} (hs : MeasurableSet s) :
    P.real sᶜ = 1 - P.real s := by
  simp only [Measure.real]
  rw [measure_compl hs (measure_ne_top P s), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

private lemma detectable_upper_of_scaledFocusedCover {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hX_meas : Measurable X) (hX_int : Integrable X P)
    {T H : Set (EuclideanSpace ℝ (Fin n))} (hcov : IsScaledFocusedCover T H)
    {u r : ℝ} (hu : 0 < u) (hr : 2 * u * scaledWidth X P H < r) :
    ∃ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A ∧
      1 - 1 / u < P.real {ω | X ω ∈ A} ∧
      P.real {ω | X ω ∈ A - r • T} < 1 / u := by
  rcases hcov with ⟨hH_sym, hH_ρ, hTH⟩
  have hfX_int := integrable_scaledSup hX_meas hX_int hH_sym hH_ρ
  have hfX_meas : Measurable (fun ω ↦ scaledSup H (X ω)) :=
    (lipschitzWith_scaledSup hH_ρ).continuous.measurable.comp hX_meas
  have hw_nonneg : 0 ≤ scaledWidth X P H := scaledWidth_nonneg X P hH_sym hH_ρ
  have hr_pos : 0 < r := by nlinarith
  have hr2_pos : 0 < r / 2 := by positivity
  set A : Set (EuclideanSpace ℝ (Fin n)) := {x | scaledSup H x < r / 2}
  have hA_meas : MeasurableSet A :=
    (isOpen_lt (lipschitzWith_scaledSup hH_ρ).continuous continuous_const).measurableSet
  have hA_inner : ∀ x ∈ A, ∀ h ∈ H, inner ℝ x h < (r / 2) * ‖h‖ ^ 2 := by
    intro x hx h hh
    have hh_pos : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_of_inradius_pos hH_ρ hh)
    exact (div_lt_iff₀ hh_pos).mp (lt_of_le_of_lt
      (le_csSup (bddAbove_scaledSup H hH_ρ x) ⟨h, hh, rfl⟩) hx)
  have hdisj : Disjoint A (A - r • T) := by
    rw [Set.disjoint_left]
    rintro x hxA ⟨a, haA, b, ⟨t, htT, rfl⟩, hsub⟩
    obtain ⟨h, hhH, hth⟩ := hTH t htT
    have h1 := hA_inner x hxA (-h) (hH_sym h hhH)
    have h2 := hA_inner a haA h hhH
    rw [inner_neg_right, norm_neg] at h1
    have ha_eq : a = x + r • t := by rw [← hsub, sub_add_cancel]
    have hinner_eq : inner ℝ a h - inner ℝ x h = r * inner ℝ t h := by
      rw [ha_eq, inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring
    nlinarith
  have htail : P.real {ω | r / 2 ≤ scaledSup H (X ω)} < 1 / u := by
    rcases hw_nonneg.eq_or_lt with hw0 | hw_pos
    · have hae : (fun ω ↦ scaledSup H (X ω)) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ω ↦ scaledSup_nonneg H hH_sym hH_ρ (X ω))
          hfX_int).mp hw0.symm
      have hzero : P {ω | r / 2 ≤ scaledSup H (X ω)} = 0 :=
        measure_mono_null (fun ω hω ↦ by
          simp only [Set.mem_ofPred_eq, Pi.zero_apply] at hω ⊢; linarith) (ae_iff.mp hae)
      simp [Measure.real, hzero, hu]
    · set c : ℝ≥0 := Real.toNNReal (r / 2)
      have hc_real : (c : ℝ) = r / 2 := Real.coe_toNNReal _ hr2_pos.le
      have hmarkov := mul_meas_ge_le_lintegral (μ := P)
        (f := fun ω ↦ ENNReal.ofReal (scaledSup H (X ω))) hfX_meas.ennreal_ofReal c
      have hset : {ω | (c : ℝ≥0∞) ≤ ENNReal.ofReal (scaledSup H (X ω))} =
          {ω | r / 2 ≤ scaledSup H (X ω)} := by
        ext ω; simp only [Set.mem_ofPred_eq, c]
        exact ENNReal.ofReal_le_ofReal_iff (scaledSup_nonneg H hH_sym hH_ρ (X ω))
      have hlint : ∫⁻ ω, ENNReal.ofReal (scaledSup H (X ω)) ∂P =
          ENNReal.ofReal (scaledWidth X P H) :=
        (ofReal_integral_eq_lintegral_ofReal hfX_int
          (Filter.Eventually.of_forall fun ω ↦ scaledSup_nonneg H hH_sym hH_ρ (X ω))).symm
      rw [hset, hlint] at hmarkov
      have hreal : (r / 2) * P.real {ω | r / 2 ≤ scaledSup H (X ω)} ≤ scaledWidth X P H := by
        have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
        rw [ENNReal.toReal_mul, ENNReal.coe_toReal, hc_real,
          ENNReal.toReal_ofReal hw_nonneg] at htoReal
        exact htoReal
      have hdiv1 : P.real {ω | r / 2 ≤ scaledSup H (X ω)} ≤ scaledWidth X P H / (r / 2) :=
        (le_div_iff₀' hr2_pos).mpr hreal
      have hdiv2 : scaledWidth X P H / (r / 2) < scaledWidth X P H / (u * scaledWidth X P H) :=
        div_lt_div_of_pos_left hw_pos (mul_pos hu hw_pos) (by linarith)
      have hdiv3 : scaledWidth X P H / (u * scaledWidth X P H) = 1 / u := by
        field_simp [hw_pos.ne', hu.ne']
      linarith
  have hcomp : {ω | X ω ∈ A} = {ω | r / 2 ≤ scaledSup H (X ω)}ᶜ := by ext ω; simp [A]
  have hA_prob : 1 - 1 / u < P.real {ω | X ω ∈ A} := by
    rw [hcomp, probReal_compl_eq (measurableSet_le measurable_const hfX_meas)]
    linarith
  have hsub_compl : {ω | X ω ∈ A - r • T} ⊆ {ω | X ω ∈ A}ᶜ := fun ω hω1 hω2 ↦
    Set.disjoint_left.mp hdisj hω2 hω1
  have hsub_prob : P.real {ω | X ω ∈ A - r • T} < 1 / u := by
    calc P.real {ω | X ω ∈ A - r • T}
        ≤ P.real ({ω | X ω ∈ A}ᶜ) := measureReal_mono hsub_compl
      _ = 1 - P.real {ω | X ω ∈ A} := probReal_compl_eq (hA_meas.preimage hX_meas)
      _ < 1 / u := by linarith
  exact ⟨A, hA_meas, hA_prob, hsub_prob⟩

end ScaledSupport

/-! ### Section 4: Non-Gaussian Detectability Upper Bound (Theorem 4.1) -/

section Theorem41

/-- **Theorem 4.1**: For an arbitrary integrable random vector
`X` in `ℝⁿ` and an origin-symmetric set `T` with `0 < inradius T`, if `r > 2 u · w̄_X(T)` for
`u > 0`, then the scaled half-space test `A = {x | sup_{t ∈ T} ⟪x, t / ‖t‖₂²⟫ < r / 2}` detects
any perturbation in `r • T` with false-positive and false-negative probabilities `< 1 / u`. -/
theorem detectable_upper_nonGaussian {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hX_meas : Measurable X) (hX_int : Integrable X P)
    {T : Set (EuclideanSpace ℝ (Fin n))} (hT_sym : isOriginSymmetric T)
    (hρ : 0 < inradius T) {u r : ℝ} (hu : 0 < u)
    (hr : 2 * u * scaledWidth X P T < r) :
    ∃ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A ∧
      1 - 1 / u < P.real {ω | X ω ∈ A} ∧
      P.real {ω | X ω ∈ A - r • T} < 1 / u :=
  detectable_upper_of_scaledFocusedCover hX_meas hX_int
    ⟨hT_sym, hρ, fun t ht ↦ ⟨t, ht, by rw [real_inner_self_eq_norm_sq]⟩⟩ hu hr

end Theorem41

/-! ### Section 4: Non-Gaussian Undetectability Lower Bound (Theorem 4.2) -/

section Theorem42

private def flipSign {n : ℕ} (I : Finset (Fin n)) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if i ∈ I then -x i else x i

private lemma flipSign_involutive {n : ℕ} (I : Finset (Fin n)) (x : Fin n → ℝ) :
    flipSign I (flipSign I x) = x := by
  ext i; by_cases hi : i ∈ I <;> simp [flipSign, hi]

private lemma toLp_flipSign_eq_sub {n : ℕ} (I : Finset (Fin n)) (x : Fin n → ℝ) :
    WithLp.toLp 2 (flipSign I x) =
      WithLp.toLp 2 x - (2 : ℝ) • restrictVec I (WithLp.toLp 2 x) := by
  ext i
  simp only [flipSign, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, restrictVec_apply]
  by_cases hi : i ∈ I <;> simp [hi]; ring

private lemma restrictNorm_toLp_flipSign {n : ℕ} (I J : Finset (Fin n)) (x : Fin n → ℝ) :
    restrictNorm I (WithLp.toLp 2 (flipSign J x)) = restrictNorm I (WithLp.toLp 2 x) := by
  refine restrictNorm_eq_of_abs_eq (fun i ↦ ?_) I
  by_cases hi : i ∈ J <;> simp [flipSign, hi]

private lemma measurable_flipSign {n : ℕ} (I : Finset (Fin n)) : Measurable (flipSign I) :=
  measurable_pi_iff.mpr fun i ↦ by
    by_cases hi : i ∈ I
    · have : (fun x : Fin n → ℝ ↦ flipSign I x i) = fun x ↦ -x i :=
        funext fun x ↦ by simp [flipSign, hi]
      rw [this]; exact (measurable_pi_apply i).neg
    · have : (fun x : Fin n → ℝ ↦ flipSign I x i) = fun x ↦ x i :=
        funext fun x ↦ by simp [flipSign, hi]
      rw [this]; exact measurable_pi_apply i

private lemma map_flipSign_pi {n : ℕ} {μ : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    (hsym : ∀ i, (μ i).map Neg.neg = μ i) (I : Finset (Fin n)) :
    (Measure.pi μ).map (flipSign I) = Measure.pi μ := by
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_flipSign I) (MeasurableSet.univ_pi hs)]
  have hpre : flipSign I ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i ↦ if i ∈ I then Neg.neg ⁻¹' s i else s i) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, flipSign]
    refine forall_congr' fun i ↦ ?_
    by_cases hi : i ∈ I <;> simp [hi]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ I
  · simp only [hi, ↓reduceIte]
    rw [← Measure.map_apply measurable_neg (hs i), hsym i]
  · simp [hi]

private lemma sign_flip_exists_measurable {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (hsym : ∀ i, (μ i).map Neg.neg = μ i)
    (g : (Fin n → ℝ) → Finset (Fin n)) (hg_meas : Measurable g)
    (hg_inv : ∀ J x, g (flipSign J x) = g x) {B₀ B₁ : Set (Fin n → ℝ)}
    (hB₀_meas : MeasurableSet B₀) (hmap_mem : ∀ x ∈ B₀, flipSign (g x) x ∈ B₁) :
    ∃ B_meas : Set (Fin n → ℝ), MeasurableSet B_meas ∧ B_meas ⊆ B₁ ∧
      (Measure.pi μ) B₀ ≤ (Measure.pi μ) B_meas := by
  let Φ : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ flipSign (g x) x
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun i ↦ by
      have hset : MeasurableSet {x | i ∈ g x} := by
        change MeasurableSet (g ⁻¹' {I : Finset (Fin n) | i ∈ I})
        exact hg_meas MeasurableSet.of_discrete
      exact Measurable.ite hset (measurable_pi_apply i).neg (measurable_pi_apply i)
  let C : Finset (Fin n) → Set (Fin n → ℝ) := fun I ↦ {x | g x = I}
  have hC_meas : ∀ I, MeasurableSet (C I) := fun I ↦ by
    change MeasurableSet (g ⁻¹' {I})
    exact hg_meas MeasurableSet.of_discrete
  have hΦ_map : (Measure.pi μ).map Φ = Measure.pi μ := by
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply hΦ_meas hS]
    have huniv : (⋃ I ∈ (Finset.univ : Finset (Finset (Fin n))), C I) = Set.univ := by
      ext x; simp [C]
    have hdisj : Pairwise fun I J ↦ Disjoint (C I) (C J) := fun I J hIJ ↦
      Set.disjoint_left.mpr fun x hxI hxJ ↦ hIJ (hxI.symm.trans hxJ)
    have hpart1 : (Measure.pi μ) (Φ ⁻¹' S) =
        ∑ I ∈ Finset.univ, (Measure.pi μ) ((Φ ⁻¹' S) ∩ C I) := by
      rw [← measure_biUnion_finset (fun I _ J _ hIJ ↦ (hdisj hIJ).mono Set.inter_subset_right
        Set.inter_subset_right) (fun I _ ↦ (hΦ_meas hS).inter (hC_meas I)),
        ← Set.inter_iUnion₂, huniv, Set.inter_univ]
    have hpart2 : (Measure.pi μ) S = ∑ I ∈ Finset.univ, (Measure.pi μ) (S ∩ C I) := by
      rw [← measure_biUnion_finset (fun I _ J _ hIJ ↦ (hdisj hIJ).mono Set.inter_subset_right
        Set.inter_subset_right) (fun I _ ↦ hS.inter (hC_meas I)),
        ← Set.inter_iUnion₂, huniv, Set.inter_univ]
    rw [hpart1, hpart2]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hpiece : (Φ ⁻¹' S) ∩ C I = flipSign I ⁻¹' (S ∩ C I) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, C, Set.mem_ofPred_eq, Φ]
      refine ⟨fun ⟨hS', rfl⟩ ↦ ⟨hS', hg_inv (g x) x⟩, fun ⟨hS', hgI⟩ ↦ ?_⟩
      have hgx : g x = I := (hg_inv I x).symm.trans hgI
      rw [hgx]; exact ⟨hS', rfl⟩
    rw [hpiece, ← Measure.map_apply (measurable_flipSign I) (hS.inter (hC_meas I)),
      map_flipSign_pi hsym I]
  let B_meas : Set (Fin n → ℝ) :=
    ⋃ I ∈ (Finset.univ : Finset (Finset (Fin n))), flipSign I ⁻¹' (B₀ ∩ C I)
  refine ⟨B_meas, Finset.measurableSet_biUnion _ fun I _ ↦
    (measurable_flipSign I) (hB₀_meas.inter (hC_meas I)), ?_, ?_⟩
  · rintro y hy
    simp only [B_meas, Set.mem_iUnion, Set.mem_preimage, Set.mem_inter_iff, C,
      Set.mem_ofPred_eq] at hy
    obtain ⟨I, _, hyB₀, hgI⟩ := hy
    have hgy : g y = I := (hg_inv I y).symm.trans hgI
    have hinv_y : flipSign (g (flipSign I y)) (flipSign I y) = y := by
      rw [hgI, flipSign_involutive]
    rw [← hinv_y]
    exact hmap_mem (flipSign I y) hyB₀
  · have hsub : B₀ ⊆ Φ ⁻¹' B_meas := by
      intro x hxB₀
      simp only [B_meas, Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, C,
        Set.mem_ofPred_eq, Φ]
      exact ⟨g x, Finset.mem_univ _, by simp [flipSign_involutive, hxB₀],
        by simp [flipSign_involutive]⟩
    calc (Measure.pi μ) B₀
        ≤ (Measure.pi μ) (Φ ⁻¹' B_meas) := measure_mono hsub
      _ = ((Measure.pi μ).map Φ) B_meas := (Measure.map_apply hΦ_meas
          (Finset.measurableSet_biUnion _ fun I _ ↦
            (measurable_flipSign I) (hB₀_meas.inter (hC_meas I)))).symm
      _ = (Measure.pi μ) B_meas := by rw [hΦ_map]

/-- **Theorem 4.2**: Let `X = (X₁, …, Xₙ)` have independent,
symmetric, `[-1, 1]`-valued coordinates, and let `T ⊆ ℝⁿ` be a closed highly symmetric set with
`0 < inradius T`. If `0 ≤ r ≤ 2 w̄_X(T) - u / ρ(T)` for `u > 0`, then for every measurable set
`A ⊆ ℝⁿ`,
`P(X ∈ A - r • T) ≥ P(X ∈ A) - 2 exp(-u² / 16)`. -/
theorem undetectable_lower_nonGaussian {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P)
    (hsym : ∀ i, (P.map (X i)).map Neg.neg = P.map (X i))
    (hbound : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (-1 : ℝ) 1)
    {T : Set (EuclideanSpace ℝ (Fin n))} (hT_closed : IsClosed T)
    (hT_sym : IsHighlySymmetric T) (hρ : 0 < inradius T)
    {u r : ℝ} (hu : 0 < u) (hr0 : 0 ≤ r)
    (hr : r ≤ 2 * scaledWidth (fun ω ↦ WithLp.toLp 2 (fun i ↦ X i ω)) P T - u / inradius T)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    P.real {ω | WithLp.toLp 2 (fun i ↦ X i ω) ∈ A - r • T} ≥
      P.real {ω | WithLp.toLp 2 (fun i ↦ X i ω) ∈ A} - 2 * Real.exp (-u ^ 2 / 16) := by
  classical
  let Xcoord : Ω → (Fin n → ℝ) := fun ω i ↦ X i ω
  let Xvec : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 (Xcoord ω)
  have hXcoord_meas : Measurable Xcoord := measurable_pi_iff.mpr hX_meas
  have htoLp_cont : Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous
  rcases hr0.eq_or_lt with rfl | hr_pos
  · obtain ⟨t₀, ht₀⟩ := nonempty_of_inradius_pos hρ
    have hsub : A - (0 : ℝ) • T = A := by
      ext x; simp only [Set.mem_sub, Set.mem_smul_set, zero_smul]
      exact ⟨fun ⟨a, ha, _, ⟨_, _, rfl⟩, h_eq⟩ ↦ by simpa [← h_eq] using ha,
        fun hx ↦ ⟨x, hx, 0, ⟨t₀, ht₀, rfl⟩, sub_zero x⟩⟩
    rw [hsub]
    have hexp_nonneg : 0 ≤ 2 * Real.exp (-u ^ 2 / 16) := by positivity
    linarith
  let μ : Fin n → Measure ℝ := fun i ↦ P.map (X i)
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    ⟨by rw [Measure.map_apply (hX_meas i) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hpi : P.map Xcoord = Measure.pi μ :=
    hindep.map_fun_eq_pi_map fun i ↦ (hX_meas i).aemeasurable
  let Y : Fin n → Ω → ℝ := fun i ω ↦ |X i ω|
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ continuous_abs.measurable.comp (hX_meas i)
  have hY_indep : iIndepFun Y P :=
    hindep.comp (fun _ t ↦ |t|) fun _ ↦ continuous_abs.measurable
  let ν : Fin n → Measure ℝ := fun i ↦ P.map (Y i)
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦
    ⟨by rw [Measure.map_apply (hY_meas i) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let Ycoord : Ω → (Fin n → ℝ) := fun ω i ↦ Y i ω
  have hYcoord_meas : Measurable Ycoord := measurable_pi_iff.mpr hY_meas
  have hpi_Y : P.map Ycoord = Measure.pi ν :=
    hY_indep.map_fun_eq_pi_map fun i ↦ (hY_meas i).aemeasurable
  have hsupp_Y : ∀ i, ∀ᵐ y ∂ν i, y ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    dsimp [ν]
    have hmeas_icc : MeasurableSet {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1} := measurableSet_Icc
    rw [ae_map_iff (hY_meas i).aemeasurable hmeas_icc]
    filter_upwards [hbound i] with ω hω
    exact ⟨abs_nonneg _, abs_le.mpr hω⟩
  let f : (Fin n → ℝ) → ℝ := fun x ↦
    sSup ((fun I : Finset (Fin n) ↦ restrictNorm I (WithLp.toLp 2 x) / supportMinNorm T I) ''
      (supportFamily T : Set (Finset (Fin n))))
  have hf_lip_euclid := lipschitzWith_sSup_supportFamily hT_closed hT_sym hρ
  have hf_cont : Continuous f := hf_lip_euclid.continuous.comp htoLp_cont
  have hf_conv : ConvexOn ℝ (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) f := by
    refine ⟨convex_pi fun _ _ ↦ convex_Icc _ _, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hSF_ne : ((fun I : Finset (Fin n) ↦
        restrictNorm I (WithLp.toLp 2 (a • x + b • y)) / supportMinNorm T I) ''
        (supportFamily T : Set (Finset (Fin n)))).Nonempty :=
      (Finset.coe_nonempty.mpr (supportFamily_nonempty (nonempty_of_inradius_pos hρ))).image _
    have hSF_bdd : ∀ z : Fin n → ℝ, BddAbove
        ((fun I : Finset (Fin n) ↦ restrictNorm I (WithLp.toLp 2 z) / supportMinNorm T I) ''
          (supportFamily T : Set (Finset (Fin n)))) :=
      fun _ ↦ ((supportFamily T).finite_toSet.image _).bddAbove
    refine csSup_le hSF_ne fun _ ⟨I, hI, h_eq⟩ ↦ h_eq ▸ ?_
    have hpos : 0 < supportMinNorm T I := supportMinNorm_pos hρ hI
    have htoLp_lin : WithLp.toLp 2 (a • x + b • y) =
        a • WithLp.toLp 2 x + b • WithLp.toLp 2 y := rfl
    have hconv := (convexOn_restrictNorm I).2 (Set.mem_univ (WithLp.toLp 2 x))
      (Set.mem_univ (WithLp.toLp 2 y)) ha hb hab
    rw [htoLp_lin]
    calc restrictNorm I (a • WithLp.toLp 2 x + b • WithLp.toLp 2 y) / supportMinNorm T I
        ≤ (a * restrictNorm I (WithLp.toLp 2 x) + b * restrictNorm I (WithLp.toLp 2 y)) /
            supportMinNorm T I := div_le_div_of_nonneg_right hconv hpos.le
      _ = a * (restrictNorm I (WithLp.toLp 2 x) / supportMinNorm T I) +
            b * (restrictNorm I (WithLp.toLp 2 y) / supportMinNorm T I) := by ring
      _ ≤ a * f x + b * f y :=
          add_le_add (mul_le_mul_of_nonneg_left (le_csSup (hSF_bdd x) ⟨I, hI, rfl⟩) ha)
            (mul_le_mul_of_nonneg_left (le_csSup (hSF_bdd y) ⟨I, hI, rfl⟩) hb)
  have hf_lip : ∀ x ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
      ∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
        |f x - f y| ≤ (1 / inradius T) * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
    intro x _ y _
    have h1 := hf_lip_euclid.dist_le_mul (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    change |f x - f y| ≤ (1 / inradius T) * dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) at h1
    rw [dist_eq_norm, EuclideanSpace.norm_eq] at h1
    refine h1.trans_eq ?_
    congr 2; exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hf_abs_eq : ∀ x : Fin n → ℝ, f (fun i ↦ |x i|) = f x := by
    intro x
    simp only [f]; congr 1; ext r; simp only [Set.mem_image]
    have hnorm_eq : ∀ I : Finset (Fin n),
        restrictNorm I (WithLp.toLp 2 fun i ↦ |x i|) = restrictNorm I (WithLp.toLp 2 x) :=
      fun I ↦ restrictNorm_eq_of_abs_eq (fun i ↦ abs_abs (x i)) I
    simp_rw [hnorm_eq]
  have hint_eq : ∫ y, f y ∂(Measure.pi ν) = scaledWidth Xvec P T := by
    rw [← hpi_Y, integral_map hYcoord_meas.aemeasurable hf_cont.aestronglyMeasurable,
      scaledWidth_eq_integral_sSup_supportFamily hT_closed hT_sym hρ]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ hf_abs_eq (Xcoord ω))
  let s : ℝ := u / (2 * inradius T)
  have hconc := convex_lipschitz_unitCube_lower_tail ν hsupp_Y hf_cont hf_conv
    (by positivity : 0 < 1 / inradius T) hf_lip (by positivity : 0 ≤ s)
  have hexp_eq : -(s ^ 2) / (2 * (1 / inradius T) ^ 2) = -u ^ 2 / 8 := by
    dsimp [s]; field_simp [hρ.ne']; ring
  rw [hint_eq, hexp_eq] at hconc
  let E : Set (Fin n → ℝ) := {x | r / 2 < f x}
  have hE_meas : MeasurableSet E := (isOpen_lt continuous_const hf_cont).measurableSet
  have hEc_Y : P.real {ω | Xcoord ω ∈ Eᶜ} ≤ Real.exp (-u ^ 2 / 8) := by
    have hset_sub : {ω | Xcoord ω ∈ Eᶜ} ⊆
        Ycoord ⁻¹' {y | f y ≤ scaledWidth Xvec P T - s} := by
      intro ω hω
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, Set.mem_preimage] at hω ⊢
      rw [hf_abs_eq (Xcoord ω)]
      have hs2 : 2 * s = u / inradius T := by dsimp [s]; ring
      linarith [hr, hs2]
    have hmeas_sub : MeasurableSet {y | f y ≤ scaledWidth Xvec P T - s} :=
      (isClosed_le hf_cont continuous_const).measurableSet
    calc P.real {ω | Xcoord ω ∈ Eᶜ}
        ≤ P.real (Ycoord ⁻¹' {y | f y ≤ scaledWidth Xvec P T - s}) := measureReal_mono hset_sub
      _ = (P.map Ycoord).real {y | f y ≤ scaledWidth Xvec P T - s} :=
          (map_measureReal_apply hYcoord_meas hmeas_sub).symm
      _ = (Measure.pi ν).real {y | f y ≤ scaledWidth Xvec P T - s} := by rw [hpi_Y]
      _ ≤ Real.exp (-u ^ 2 / 8) := hconc
  have hSF_ne := supportFamily_nonempty (nonempty_of_inradius_pos hρ)
  let I₀ : Finset (Fin n) := hSF_ne.choose
  have hI₀ : I₀ ∈ supportFamily T := hSF_ne.choose_spec
  let valid : (Fin n → ℝ) → Finset (Finset (Fin n)) := fun x ↦
    (supportFamily T).filter fun I ↦
      r / 2 ≤ restrictNorm I (WithLp.toLp 2 x) / supportMinNorm T I
  let g : (Fin n → ℝ) → Finset (Fin n) := fun x ↦
    if h : (valid x).Nonempty then h.choose else I₀
  have hvalid_fiber : ∀ S : Finset (Finset (Fin n)),
      MeasurableSet {x : Fin n → ℝ | valid x = S} := by
    intro S
    have hpre : {x : Fin n → ℝ | valid x = S} =
        ⋂ I : Finset (Fin n),
          if I ∈ S then {x : Fin n → ℝ | I ∈ supportFamily T ∧
            r / 2 ≤ restrictNorm I (WithLp.toLp 2 x) / supportMinNorm T I}
          else {x : Fin n → ℝ | I ∈ supportFamily T ∧
            r / 2 ≤ restrictNorm I (WithLp.toLp 2 x) / supportMinNorm T I}ᶜ := by
      ext x
      simp only [valid, Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter, Set.mem_iInter]
      refine forall_congr' fun I ↦ ?_
      by_cases hIS : I ∈ S <;> simp [hIS]
    rw [hpre]
    refine MeasurableSet.iInter fun I ↦ ?_
    have hmeas_I : MeasurableSet {x : Fin n → ℝ | I ∈ supportFamily T ∧
        r / 2 ≤ restrictNorm I (WithLp.toLp 2 x) / supportMinNorm T I} := by
      by_cases hI : I ∈ supportFamily T
      · simp only [hI, true_and]
        exact (isClosed_le continuous_const
          (((lipschitzWith_restrictNorm I).continuous.comp htoLp_cont).div_const _)).measurableSet
      · simp [hI]
    by_cases hIS : I ∈ S
    · simp only [hIS, ↓reduceIte]; exact hmeas_I
    · simp only [hIS, ↓reduceIte]; exact hmeas_I.compl
  have hg_meas : Measurable g := by
    refine measurable_to_countable fun x₀ ↦ ?_
    have hpre : g ⁻¹' {g x₀} =
        ⋃ S ∈ (Finset.univ : Finset (Finset (Finset (Fin n)))).filter
          (fun S : Finset (Finset (Fin n)) ↦
            (if h : S.Nonempty then h.choose else I₀) = g x₀),
          {x : Fin n → ℝ | valid x = S} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_ofPred_eq, exists_prop]
      exact ⟨fun h ↦ ⟨valid x, h, rfl⟩, fun ⟨S, hS, hv⟩ ↦ by subst hv; exact hS⟩
    rw [hpre]
    exact Finset.measurableSet_biUnion _ fun S _ ↦ hvalid_fiber S
  have hg_inv : ∀ J x, g (flipSign J x) = g x := by
    intro J x
    have hval_eq : valid (flipSign J x) = valid x := by
      ext I; simp only [valid, Finset.mem_filter, restrictNorm_toLp_flipSign]
    simp only [g, hval_eq]
  let B₀ : Set (Fin n → ℝ) := (WithLp.toLp 2 ⁻¹' A) ∩ E
  let B₁ : Set (Fin n → ℝ) := WithLp.toLp 2 ⁻¹' (A - r • T)
  have hB₀_meas : MeasurableSet B₀ := (htoLp_cont.measurable hA).inter hE_meas
  have hmap_mem : ∀ x ∈ B₀, flipSign (g x) x ∈ B₁ := by
    intro x ⟨hxA, hxE⟩
    have hval_ne : (valid x).Nonempty := by
      rcases Finset.exists_max_image (supportFamily T)
        (fun I ↦ restrictNorm I (WithLp.toLp 2 x) / supportMinNorm T I) hSF_ne with
        ⟨Imax, hImax, hmax⟩
      have hf_le : f x ≤ restrictNorm Imax (WithLp.toLp 2 x) / supportMinNorm T Imax := by
        refine csSup_le ((Finset.coe_nonempty.mpr hSF_ne).image _) ?_
        rintro _ ⟨I, hI, rfl⟩
        exact hmax I hI
      exact ⟨Imax, Finset.mem_filter.mpr ⟨hImax, le_trans (le_of_lt hxE) hf_le⟩⟩
    have hpick : g x ∈ valid x := by
      dsimp [g]
      by_cases h : (valid x).Nonempty
      · simp only [h, ↓reduceDIte]; exact h.choose_spec
      · exact False.elim (h hval_ne)
    obtain ⟨hI_mem, hr2⟩ := Finset.mem_filter.mp hpick
    set I := g x
    have hν_pos : 0 < supportMinNorm T I := supportMinNorm_pos hρ hI_mem
    let t : EuclideanSpace ℝ (Fin n) := (2 / r) • restrictVec I (WithLp.toLp 2 x)
    have ht_supp : supportSet t ⊆ I := by
      rw [supportSet_smul (div_ne_zero (by norm_num) hr_pos.ne')]
      exact supportSet_restrictVec_subset I (WithLp.toLp 2 x)
    have ht_norm : supportMinNorm T I ≤ ‖t‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos hr_pos, norm_restrictVec, div_mul_eq_mul_div]
      have hcross : r * supportMinNorm T I ≤ 2 * restrictNorm I (WithLp.toLp 2 x) := by
        linarith [(div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hν_pos).mp hr2]
      refine (le_div_iff₀ (a := supportMinNorm T I)
        (b := 2 * restrictNorm I (WithLp.toLp 2 x)) (c := r) hr_pos).mpr ?_
      linarith [mul_comm (supportMinNorm T I) r]
    have ht_mem : t ∈ T :=
      mem_of_supportSet_subset_of_supportMinNorm_le hT_closed hT_sym hI_mem ht_supp ht_norm
    have hflip_eq : WithLp.toLp 2 (flipSign I x) = WithLp.toLp 2 x - r • t := by
      rw [toLp_flipSign_eq_sub I x]
      dsimp [t]
      rw [smul_smul, mul_div_cancel₀ _ hr_pos.ne']
    change WithLp.toLp 2 (flipSign I x) ∈ A - r • T
    rw [hflip_eq]
    exact ⟨WithLp.toLp 2 x, hxA, r • t, ⟨t, ht_mem, rfl⟩, rfl⟩
  obtain ⟨B_meas, hBm_meas, hBm_sub, hBm_le⟩ :=
    sign_flip_exists_measurable hsym g hg_meas hg_inv hB₀_meas hmap_mem
  have hBm_real_le : (Measure.pi μ).real B₀ ≤ (Measure.pi μ).real B_meas :=
    ENNReal.toReal_mono (measure_ne_top (Measure.pi μ) B_meas) hBm_le
  have hA_sub : {ω | Xvec ω ∈ A} ⊆ (Xcoord ⁻¹' B₀) ∪ {ω | Xcoord ω ∈ Eᶜ} := by
    intro ω hω
    by_cases hE : Xcoord ω ∈ E
    · exact Or.inl ⟨hω, hE⟩
    · exact Or.inr hE
  have hBm_pull : P.real (Xcoord ⁻¹' B_meas) ≤ P.real {ω | Xvec ω ∈ A - r • T} :=
    measureReal_mono fun ω hω ↦ hBm_sub hω
  have hexp_le : Real.exp (-u ^ 2 / 8) ≤ 2 * Real.exp (-u ^ 2 / 16) := by
    have h1 : Real.exp (-u ^ 2 / 8) ≤ Real.exp (-u ^ 2 / 16) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])
    have h2 : 0 ≤ Real.exp (-u ^ 2 / 16) := Real.exp_nonneg _
    linarith
  have h_upper : P.real {ω | Xvec ω ∈ A} ≤
      P.real {ω | Xvec ω ∈ A - r • T} + 2 * Real.exp (-u ^ 2 / 16) := by
    calc P.real {ω | Xvec ω ∈ A}
        ≤ P.real ((Xcoord ⁻¹' B₀) ∪ {ω | Xcoord ω ∈ Eᶜ}) := measureReal_mono hA_sub
      _ ≤ P.real (Xcoord ⁻¹' B₀) + P.real {ω | Xcoord ω ∈ Eᶜ} := measureReal_union_le _ _
      _ = (P.map Xcoord).real B₀ + P.real {ω | Xcoord ω ∈ Eᶜ} := by
          rw [map_measureReal_apply hXcoord_meas hB₀_meas]
      _ = (Measure.pi μ).real B₀ + P.real {ω | Xcoord ω ∈ Eᶜ} := by rw [hpi]
      _ ≤ (Measure.pi μ).real B_meas + Real.exp (-u ^ 2 / 8) := add_le_add hBm_real_le hEc_Y
      _ = (P.map Xcoord).real B_meas + Real.exp (-u ^ 2 / 8) := by rw [hpi]
      _ = P.real (Xcoord ⁻¹' B_meas) + Real.exp (-u ^ 2 / 8) := by
          rw [map_measureReal_apply hXcoord_meas hBm_meas]
      _ ≤ P.real {ω | Xvec ω ∈ A - r • T} + 2 * Real.exp (-u ^ 2 / 16) :=
          add_le_add hBm_pull hexp_le
  linarith

end Theorem42

/-! ### Section 5: Focused Width and Focused Detectability (Eq. (5.4), Lemma 5.2, Theorem 5.3) -/

section Section5

variable {n : ℕ}

private def invScale (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (1 / ‖v‖ ^ 2) • v

private lemma norm_invScale {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    ‖invScale v‖ = 1 / ‖v‖ := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [invScale, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp [hv_pos.ne']

private lemma invScale_neg (v : EuclideanSpace ℝ (Fin n)) :
    invScale (-v) = -invScale v := by
  simp [invScale, smul_neg]

private lemma inner_invScale_right (x v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (invScale v) = inner ℝ x v / ‖v‖ ^ 2 := by
  rw [invScale, inner_smul_right, one_div, inv_mul_eq_div]

private lemma inner_invScale_div_norm_sq {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (invScale v) / ‖invScale v‖ ^ 2 = inner ℝ x v := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [inner_invScale_right, norm_invScale hv]
  field_simp [hv_pos.ne']

private lemma isScaledFocusedCover_invScale {T S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsFocusedCover T S) (hS_ne : (S \ {0}).Nonempty) :
    IsScaledFocusedCover T (invScale '' (S \ {0})) := by
  rcases hS with ⟨hS_sym, hS_bdd, hS_cov⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨s, ⟨hs, hs0⟩, rfl⟩
    exact ⟨-s, ⟨hS_sym s hs, neg_ne_zero.mpr hs0⟩, invScale_neg s⟩
  · obtain ⟨R, hR_pos, hR⟩ := hS_bdd.exists_pos_norm_le
    refine lt_of_lt_of_le (div_pos zero_lt_one hR_pos) (le_csInf ?_ ?_)
    · obtain ⟨s₀, hs₀⟩ := hS_ne
      exact ⟨‖invScale s₀‖, ⟨invScale s₀, ⟨s₀, hs₀, rfl⟩, rfl⟩⟩
    · rintro _ ⟨_, ⟨s, ⟨hs, hs0⟩, rfl⟩, rfl⟩
      rw [norm_invScale hs0]
      exact div_le_div_of_nonneg_left zero_le_one (norm_pos_iff.mpr hs0) (hR s hs)
  · intro t ht
    obtain ⟨s, hs, hts⟩ := hS_cov t ht
    have hs0 : s ≠ 0 := by rintro rfl; simp at hts; linarith
    refine ⟨invScale s, ⟨s, ⟨hs, hs0⟩, rfl⟩, ?_⟩
    rw [norm_invScale hs0, inner_invScale_right, one_div_pow]
    exact div_le_div_of_nonneg_right hts (sq_nonneg _)

private lemma width_eq_scaledWidth_invScale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : Ω → EuclideanSpace ℝ (Fin n)) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_sym : isOriginSymmetric S) (hS_bdd : Bornology.IsBounded S)
    (hS_ne : (S \ {0}).Nonempty) :
    width X P S = scaledWidth X P (invScale '' (S \ {0})) := by
  rw [width_def, scaledWidth_def]
  congr 1; ext ω
  have himg : (fun h ↦ inner ℝ (X ω) h / ‖h‖ ^ 2) '' (invScale '' (S \ {0})) =
      (fun s ↦ inner ℝ (X ω) s) '' (S \ {0}) := by
    ext r; simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨s, ⟨hs, hs0⟩, rfl⟩, h_eq⟩ ↦ ⟨s, ⟨hs, hs0⟩,
      (inner_invScale_div_norm_sq hs0 _).symm.trans h_eq⟩,
      fun ⟨s, ⟨hs, hs0⟩, h_eq⟩ ↦ ⟨invScale s, ⟨s, ⟨hs, hs0⟩, rfl⟩,
        (inner_invScale_div_norm_sq hs0 _).trans h_eq⟩⟩
  rw [himg]
  by_cases h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ S
  · obtain ⟨R, _, hR⟩ := hS_bdd.exists_pos_norm_le
    have hbdd : BddAbove ((fun s ↦ inner ℝ (X ω) s) '' (S \ {0})) :=
      ⟨‖X ω‖ * R, fun _ ⟨s, ⟨hs, _⟩, h_eq⟩ ↦ h_eq ▸
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hR s hs) (norm_nonneg _))⟩
    obtain ⟨s₀, hs₀, hs₀_ne⟩ := hS_ne
    have h0_le : 0 ≤ sSup ((fun s ↦ inner ℝ (X ω) s) '' (S \ {0})) := by
      have h1 : inner ℝ (X ω) s₀ ≤ sSup ((fun s ↦ inner ℝ (X ω) s) '' (S \ {0})) :=
        le_csSup hbdd ⟨s₀, ⟨hs₀, hs₀_ne⟩, rfl⟩
      have h2 : inner ℝ (X ω) (-s₀) ≤ sSup ((fun s ↦ inner ℝ (X ω) s) '' (S \ {0})) :=
        le_csSup hbdd ⟨-s₀, ⟨hS_sym s₀ hs₀, neg_ne_zero.mpr hs₀_ne⟩, rfl⟩
      rw [inner_neg_right] at h2; linarith
    have hsplit : S = insert 0 (S \ {0}) := (Set.insert_sdiff_self_of_mem h0).symm
    conv_lhs => rw [hsplit, Set.image_insert_eq,
      csSup_insert hbdd ⟨inner ℝ (X ω) s₀, ⟨s₀, ⟨hs₀, hs₀_ne⟩, rfl⟩⟩]
    rw [inner_zero_right]
    exact max_eq_right h0_le
  · rw [Set.sdiff_singleton_eq_self h0]

/-- **Definition 5.1 Equivalence**: The focused `X`-width
`w̃_X(T)` equals
`inf { w̄_X(H) : H origin-symmetric, ρ(H) > 0, ∀ t ∈ T, ∃ h ∈ H, ⟪t, h⟫ ≥ ‖h‖₂² }`. -/
theorem focusedWidth_eq_sInf_scaledWidth {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (X : Ω → EuclideanSpace ℝ (Fin n))
    (T : Set (EuclideanSpace ℝ (Fin n))) :
    focusedWidth X P T =
      sInf {w : ℝ | ∃ H : Set (EuclideanSpace ℝ (Fin n)),
        IsScaledFocusedCover T H ∧ w = scaledWidth X P H} := by
  classical
  rw [focusedWidth_def]
  set lhsSet := {w : ℝ | ∃ S : Set (EuclideanSpace ℝ (Fin n)),
    IsFocusedCover T S ∧ w = width X P S}
  set rhsSet := {w : ℝ | ∃ H : Set (EuclideanSpace ℝ (Fin n)),
    IsScaledFocusedCover T H ∧ w = scaledWidth X P H}
  have hdir2 : ∀ H, IsScaledFocusedCover T H →
      IsFocusedCover T (invScale '' H) ∧ scaledWidth X P H = width X P (invScale '' H) := by
    rintro H ⟨hH_sym, hH_ρ, hH_cov⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rintro _ ⟨h, hh, rfl⟩; exact ⟨-h, hH_sym h hh, invScale_neg h⟩
    · rw [isBounded_iff_forall_norm_le]
      refine ⟨1 / inradius H, ?_⟩
      rintro _ ⟨h, hh, rfl⟩
      rw [norm_invScale (ne_zero_of_inradius_pos hH_ρ hh)]
      exact div_le_div_of_nonneg_left zero_le_one hH_ρ (inradius_le hh)
    · intro t ht
      obtain ⟨h, hh, hth⟩ := hH_cov t ht
      have hh0 : h ≠ 0 := ne_zero_of_inradius_pos hH_ρ hh
      have hh_pos : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh0)
      refine ⟨invScale h, ⟨h, hh, rfl⟩, ?_⟩
      rw [inner_invScale_right]; exact (le_div_iff₀ hh_pos).mpr (by linarith)
    · rw [width_def, scaledWidth_def]
      congr 1; ext ω; congr 1
      ext r; simp only [Set.mem_image]
      exact ⟨fun ⟨h, hh, h_eq⟩ ↦ ⟨invScale h, ⟨h, hh, rfl⟩,
        (inner_invScale_right (X ω) h).trans h_eq⟩,
        fun ⟨_, ⟨h, hh, rfl⟩, h_eq⟩ ↦ ⟨h, hh, (inner_invScale_right (X ω) h).symm.trans h_eq⟩⟩
  by_cases hT : T.Nonempty
  · congr 1; ext w; simp only [lhsSet, rhsSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨S, hS, rfl⟩
      obtain ⟨t₀, ht₀⟩ := hT
      obtain ⟨s₀, hs₀, hts₀⟩ := hS.2.2 t₀ ht₀
      have hs₀_ne : s₀ ≠ 0 := by rintro rfl; simp at hts₀; linarith
      exact ⟨invScale '' (S \ {0}), isScaledFocusedCover_invScale hS ⟨s₀, hs₀, hs₀_ne⟩,
        width_eq_scaledWidth_invScale X hS.1 hS.2.1 ⟨s₀, hs₀, hs₀_ne⟩⟩
    · rintro ⟨H, hH, rfl⟩
      obtain ⟨hS, hw⟩ := hdir2 H hH
      exact ⟨invScale '' H, hS, hw⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hT
    subst hT
    have hwidth_nonneg : ∀ S, IsFocusedCover ∅ S → 0 ≤ width X P S := by
      intro S hS
      by_cases hS_ne : (S \ {0}).Nonempty
      · rw [width_eq_scaledWidth_invScale X hS.1 hS.2.1 hS_ne]
        have hcov := isScaledFocusedCover_invScale hS hS_ne
        exact scaledWidth_nonneg X P hcov.1 hcov.2.1
      · rw [Set.not_nonempty_iff_eq_empty] at hS_ne
        have hsub : S ⊆ {0} := Set.sdiff_eq_empty.mp hS_ne
        have hval : width X P S = 0 := by
          rw [width_def]
          have : ∀ ω, sSup ((fun s ↦ inner ℝ (X ω) s) '' S) = 0 := fun ω ↦ by
            rcases Set.subset_singleton_iff_eq.mp hsub with rfl | rfl <;> simp
          simp [this]
        exact hval.ge
    have hlhs : sInf lhsSet = 0 := by
      have h0_mem : (0 : ℝ) ∈ lhsSet :=
        ⟨∅, ⟨fun _ h ↦ h.elim, Bornology.isBounded_empty, fun _ h ↦ h.elim⟩, by simp [width_def]⟩
      exact le_antisymm (csInf_le ⟨0, fun _ ⟨S, hS, h_eq⟩ ↦ h_eq ▸ hwidth_nonneg S hS⟩ h0_mem)
        (le_csInf ⟨0, h0_mem⟩ fun _ ⟨S, hS, h_eq⟩ ↦ h_eq ▸ hwidth_nonneg S hS)
    rw [hlhs]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hempty : rhsSet = ∅ := by
        ext w; simp only [rhsSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨H, ⟨_, hH_ρ, _⟩, _⟩
        obtain ⟨h₀, hh₀⟩ := nonempty_of_inradius_pos hH_ρ
        have h0 : h₀ = 0 := Subsingleton.elim _ _
        have hle := inradius_le hh₀
        rw [h0, norm_zero] at hle; linarith
      rw [hempty, Real.sInf_empty]
    · let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
      have he_norm : ‖e‖ = 1 := by simp [e]
      let Hk : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
        {((k : ℝ) + 1) • e, -(((k : ℝ) + 1) • e)}
      have hHk_cov : ∀ k : ℕ, IsScaledFocusedCover ∅ (Hk k) := by
        intro k
        refine ⟨?_, ?_, fun _ h ↦ h.elim⟩
        · rintro h (rfl | rfl)
          · exact Or.inr rfl
          · exact Or.inl (neg_neg _)
        · have hc : 0 < (k : ℝ) + 1 := by positivity
          refine lt_of_lt_of_le hc (le_csInf ⟨‖((k : ℝ) + 1) • e‖,
            ⟨((k : ℝ) + 1) • e, Or.inl rfl, rfl⟩⟩ ?_)
          rintro _ ⟨h, (rfl | rfl), rfl⟩ <;>
            simp [norm_smul, he_norm, Real.norm_of_nonneg hc.le]
      have hHk_val : ∀ k : ℕ, scaledWidth X P (Hk k) =
          (∫ ω, |(X ω).ofLp ⟨0, hn⟩| ∂P) / ((k : ℝ) + 1) := by
        intro k
        have hc : 0 < (k : ℝ) + 1 := by positivity
        rw [scaledWidth_def, ← integral_div]
        congr 1; ext ω
        have hnorm_e : ‖((k : ℝ) + 1) • e‖ ^ 2 = ((k : ℝ) + 1) ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg hc.le, he_norm, mul_one]
        have h1 : inner ℝ (X ω) (((k : ℝ) + 1) • e) / ‖((k : ℝ) + 1) • e‖ ^ 2 =
            (X ω).ofLp ⟨0, hn⟩ / ((k : ℝ) + 1) := by
          rw [inner_smul_right, hnorm_e]
          have hinner_e : inner ℝ (X ω) e = (X ω).ofLp ⟨0, hn⟩ := by
            simp [e, EuclideanSpace.inner_single_right]
          rw [hinner_e]; field_simp [hc.ne']
        have h2 : inner ℝ (X ω) (-(((k : ℝ) + 1) • e)) / ‖-(((k : ℝ) + 1) • e)‖ ^ 2 =
            -((X ω).ofLp ⟨0, hn⟩ / ((k : ℝ) + 1)) := by
          rw [inner_neg_right, norm_neg, neg_div, h1]
        have himg_k : (fun h ↦ inner ℝ (X ω) h / ‖h‖ ^ 2) '' (Hk k) =
            {(X ω).ofLp ⟨0, hn⟩ / ((k : ℝ) + 1), -((X ω).ofLp ⟨0, hn⟩ / ((k : ℝ) + 1))} := by
          ext r; simp only [Hk, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨_, (rfl | rfl), h_eq⟩
            · exact Or.inl (h_eq.symm.trans h1)
            · exact Or.inr (h_eq.symm.trans h2)
          · rintro (rfl | rfl)
            · exact ⟨((k : ℝ) + 1) • e, Or.inl rfl, h1⟩
            · exact ⟨-(((k : ℝ) + 1) • e), Or.inr rfl, h2⟩
        rw [himg_k, csSup_pair, ← abs_eq_max_neg, abs_div, abs_of_pos hc]
      have hne_rhs : rhsSet.Nonempty := ⟨scaledWidth X P (Hk 0), Hk 0, hHk_cov 0, rfl⟩
      have hbdd_rhs : BddBelow rhsSet := ⟨0, fun _ ⟨H, hH, h_eq⟩ ↦
        h_eq ▸ scaledWidth_nonneg X P hH.1 hH.2.1⟩
      refine le_antisymm
        (le_csInf hne_rhs fun _ ⟨H, hH, h_eq⟩ ↦ h_eq ▸ scaledWidth_nonneg X P hH.1 hH.2.1) ?_
      have htend : Filter.Tendsto (fun k : ℕ ↦ scaledWidth X P (Hk k)) Filter.atTop (nhds 0) := by
        simp_rw [hHk_val, div_eq_mul_inv]
        simpa using (tendsto_const_nhds (x := ∫ ω, |(X ω).ofLp ⟨0, hn⟩| ∂P)).mul
          tendsto_one_div_add_atTop_nhds_zero_nat
      exact ge_of_tendsto htend (Filter.Eventually.of_forall fun k ↦
        csInf_le hbdd_rhs ⟨Hk k, hHk_cov k, rfl⟩)

/-- **Lemma 5.2 (Focusing can only reduce the width)**: For any random vector `X` in `ℝⁿ` and
any origin-symmetric set `T` with `0 < inradius T`, `w̃_X(T) ≤ w̄_X(T)`. -/
theorem focusedWidth_le_scaledWidth {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (X : Ω → EuclideanSpace ℝ (Fin n))
    {T : Set (EuclideanSpace ℝ (Fin n))} (hT_sym : isOriginSymmetric T)
    (hρ : 0 < inradius T) :
    focusedWidth X P T ≤ scaledWidth X P T := by
  rw [focusedWidth_eq_sInf_scaledWidth]
  refine csInf_le ⟨0, fun _ ⟨H, hH, h_eq⟩ ↦ h_eq ▸ scaledWidth_nonneg X P hH.1 hH.2.1⟩
    ⟨T, ⟨hT_sym, hρ, fun t ht ↦ ⟨t, ht, by rw [real_inner_self_eq_norm_sq]⟩⟩, rfl⟩

/-- **Theorem 5.3**: For any integrable random vector `X` in `ℝⁿ`
and any origin-symmetric set `T` with `0 < inradius T`, if `r > 2 u · w̃_X(T)` for `u > 0`, then
there exists a measurable acceptance region `A ⊆ ℝⁿ` such that
`P(X ∈ A) > 1 - 1 / u` and `P(X ∈ A - r • T) < 1 / u`. -/
theorem detectable_upper_focused {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hX_meas : Measurable X) (hX_int : Integrable X P)
    {T : Set (EuclideanSpace ℝ (Fin n))} (hT_sym : isOriginSymmetric T)
    (hρ : 0 < inradius T) {u r : ℝ} (hu : 0 < u)
    (hr : 2 * u * focusedWidth X P T < r) :
    ∃ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A ∧
      1 - 1 / u < P.real {ω | X ω ∈ A} ∧
      P.real {ω | X ω ∈ A - r • T} < 1 / u := by
  rw [focusedWidth_eq_sInf_scaledWidth] at hr
  have hlt : sInf {w : ℝ | ∃ H : Set (EuclideanSpace ℝ (Fin n)),
      IsScaledFocusedCover T H ∧ w = scaledWidth X P H} < r / (2 * u) :=
    (lt_div_iff₀' (by positivity)).mpr hr
  have hbdd : BddBelow {w : ℝ | ∃ H : Set (EuclideanSpace ℝ (Fin n)),
      IsScaledFocusedCover T H ∧ w = scaledWidth X P H} :=
    ⟨0, fun _ ⟨H, hH, h_eq⟩ ↦ h_eq ▸ scaledWidth_nonneg X P hH.1 hH.2.1⟩
  have hne : {w : ℝ | ∃ H : Set (EuclideanSpace ℝ (Fin n)),
      IsScaledFocusedCover T H ∧ w = scaledWidth X P H}.Nonempty :=
    ⟨scaledWidth X P T, T,
      ⟨hT_sym, hρ, fun t ht ↦ ⟨t, ht, by rw [real_inner_self_eq_norm_sq]⟩⟩, rfl⟩
  obtain ⟨w, ⟨H, hH, rfl⟩, hw_lt⟩ := (csInf_lt_iff hbdd hne).mp hlt
  have hrH : 2 * u * scaledWidth X P H < r := (lt_div_iff₀' (by positivity)).mp hw_lt
  exact detectable_upper_of_scaledFocusedCover hX_meas hX_int hH hu hrH

end Section5

end Papers.arxiv_2410_18880
