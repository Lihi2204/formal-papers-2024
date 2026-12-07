module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Elfiatoure, Mohammadali Mohammadi,
   Hien Quoc Ngo, Hyundong Shin, Michail Matthaiou, "Multiple-Target Detection in Cell-Free
   Massive MIMO-Assisted ISAC", arXiv:2404.17263 (v2), https://arxiv.org/abs/2404.17263.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2404_17263.SpectralEfficiency

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Per-AP Power Constraints and Downlink Second-Moment Helpers

Probability/independence second-moment helpers on `DownlinkSignalSpace` together with exact per-AP
average transmit power moments (`Eq. (11)` ↔ `Eq. (38)` / `Eqs. (39c)–(39d)`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2404_17263.integral_normSq_txComVec`,
  `Papers.arxiv_2404_17263.integral_normSq_toLp_txComVec`: expected communication power.
- `Papers.arxiv_2404_17263.integral_normSq_txSenVec`,
  `Papers.arxiv_2404_17263.integral_normSq_toLp_txSenVec`: expected sensing power.
- `Papers.arxiv_2404_17263.cAPPowerSum_eq_strong_add_weak`: Eq. `(38)` strong/weak expansion.
- `Papers.arxiv_2404_17263.perAP_power_constraint_identity`,
  `Papers.arxiv_2404_17263.isPowerFeasible_imp_eq11`,
  `Papers.arxiv_2404_17263.eq11_iff_isPowerFeasible`: Eq. `(11)` ↔ `IsPowerFeasible`.

## Source correspondence

- `Final.tex` (`arXiv:2404.17263v2`):
  - Section II-C (`L592–595`), Section IV (`L1013–1024`).
-/

public section

namespace Papers.arxiv_2404_17263

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix

/-! ### Probability, Independence, and Second-Moment Helpers -/

private lemma integral_complex_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) : ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) := by
  have h := integral_ofReal (𝕜 := ℂ) (f := f) (μ := μ)
  rwa [RCLike.ofReal_eq_complex_ofReal] at h

private lemma dotProduct_finset_sum_right {N : ℕ} {α : Type*} (u : Fin N → ℂ) (s : Finset α)
    (f : α → Fin N → ℂ) : u ⬝ᵥ (∑ i ∈ s, f i) = ∑ i ∈ s, u ⬝ᵥ f i := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm

lemma memLp_hasLaw_coord {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {N : ℕ}
    {U : Ω → Fin N → ℂ} {v : ℝ}
    (hU : HasLaw U (properComplexGaussianMeasure (0 : Fin N → ℂ) ((v : ℂ) • 1)) P)
    (n : Fin N) : MemLp (fun ω ↦ U ω n) 2 P := by
  simpa [Function.comp_def] using
    hU.memLp_comp (memLp_apply_properComplexGaussianMeasure 0 ((v : ℂ) • 1) n 2 (by simp))

private lemma measurePreserving_downlink_pilot (M K L τt N : ℕ) (μxc : Fin K → Measure ℂ)
    (μxr : Fin M → Fin L → Measure ℂ) [∀ k, IsProbabilityMeasure (μxc k)]
    [∀ m l, IsProbabilityMeasure (μxr m l)] :
    MeasurePreserving (Prod.fst : DownlinkSignalSpace M K L τt N → UplinkPilotSpace M K τt N)
      (downlinkSignalMeasure M K L τt N μxc μxr) (uplinkPilotMeasure M K τt N) := by
  rw [downlinkSignalMeasure_def]; exact measurePreserving_fst

private lemma integral_downlink_pilot_real {M K L τt N : ℕ} (μxc : Fin K → Measure ℂ)
    (μxr : Fin M → Fin L → Measure ℂ) [∀ k, IsProbabilityMeasure (μxc k)]
    [∀ m l, IsProbabilityMeasure (μxr m l)] {f : UplinkPilotSpace M K τt N → ℝ}
    (hf : Measurable f) :
    ∫ z : DownlinkSignalSpace M K L τt N, f z.1 ∂downlinkSignalMeasure M K L τt N μxc μxr =
      ∫ ω : UplinkPilotSpace M K τt N, f ω ∂uplinkPilotMeasure M K τt N := by
  simpa [Function.comp_def] using
    (measurePreserving_downlink_pilot M K L τt N μxc μxr).hasLaw.integral_comp
      hf.aestronglyMeasurable

private lemma iIndepFun_xc_downlink (M K L τt N : ℕ) (μxc : Fin K → Measure ℂ)
    (μxr : Fin M → Fin L → Measure ℂ) [∀ k, IsProbabilityMeasure (μxc k)]
    [∀ m l, IsProbabilityMeasure (μxr m l)] :
    iIndepFun (fun (k : Fin K) (z : DownlinkSignalSpace M K L τt N) ↦ z.2.1 k)
      (downlinkSignalMeasure M K L τt N μxc μxr) ∧
      (∀ k, HasLaw (fun z : DownlinkSignalSpace M K L τt N ↦ z.2.1 k) (μxc k)
        (downlinkSignalMeasure M K L τt N μxc μxr)) := by
  let P := downlinkSignalMeasure M K L τt N μxc μxr
  have hmp : MeasurePreserving (fun z : DownlinkSignalSpace M K L τt N ↦ z.2.1) P
      (Measure.pi μxc) := by
    rw [show P = downlinkSignalMeasure M K L τt N μxc μxr from rfl, downlinkSignalMeasure_def]
    exact measurePreserving_fst.comp measurePreserving_snd
  have hlaw (k : Fin K) : HasLaw (fun z : DownlinkSignalSpace M K L τt N ↦ z.2.1 k) (μxc k) P :=
    (measurePreserving_eval μxc k).hasLaw.comp hmp.hasLaw
  have hm_eval (k : Fin K) : AEMeasurable (fun z : DownlinkSignalSpace M K L τt N ↦ z.2.1 k) P :=
    ((measurable_pi_apply k).comp hmp.measurable).aemeasurable
  refine ⟨?_, hlaw⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map hm_eval, show P.map (fun z k ↦ z.2.1 k) = Measure.pi μxc
    from by simpa [Function.comp_def] using hmp.map_eq]
  congr 1; funext k; exact (hlaw k).map_eq.symm

lemma iIndepFun_xr_downlink (M K L τt N : ℕ) (μxc : Fin K → Measure ℂ)
    (μxr : Fin M → Fin L → Measure ℂ) [∀ k, IsProbabilityMeasure (μxc k)]
    [∀ m l, IsProbabilityMeasure (μxr m l)] :
    iIndepFun (fun (p : Fin M × Fin L) (z : DownlinkSignalSpace M K L τt N) ↦ z.2.2.1 p.1 p.2)
      (downlinkSignalMeasure M K L τt N μxc μxr) ∧
      (∀ m l, HasLaw (fun z : DownlinkSignalSpace M K L τt N ↦ z.2.2.1 m l) (μxr m l)
        (downlinkSignalMeasure M K L τt N μxc μxr)) := by
  let μ_xr : Measure (Fin M → Fin L → ℂ) := Measure.pi fun m : Fin M ↦ Measure.pi (μxr m)
  let P := downlinkSignalMeasure M K L τt N μxc μxr
  have hmp : MeasurePreserving (fun z : DownlinkSignalSpace M K L τt N ↦ z.2.2.1) P μ_xr := by
    rw [show P = downlinkSignalMeasure M K L τt N μxc μxr from rfl, downlinkSignalMeasure_def]
    exact measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd)
  have hlaw_z (m : Fin M) (l : Fin L) :
      HasLaw (fun z : DownlinkSignalSpace M K L τt N ↦ z.2.2.1 m l) (μxr m l) P :=
    ((measurePreserving_eval (μxr m) l).hasLaw.comp
      (measurePreserving_eval (fun m' : Fin M ↦ Measure.pi (μxr m')) m).hasLaw).comp hmp.hasLaw
  have hm' : Measurable (fun (xr : Fin M → Fin L → ℂ) (p : Fin M × Fin L) ↦ xr p.1 p.2) :=
    measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have hm_eval (p : Fin M × Fin L) :
      AEMeasurable (fun z : DownlinkSignalSpace M K L τt N ↦ z.2.2.1 p.1 p.2) P :=
    ((measurable_pi_apply p.2).comp ((measurable_pi_apply p.1).comp hmp.measurable)).aemeasurable
  have hmap_pi : μ_xr.map (fun (xr : Fin M → Fin L → ℂ) (p : Fin M × Fin L) ↦ xr p.1 p.2) =
      Measure.pi fun p : Fin M × Fin L ↦ μxr p.1 p.2 := by
    refine (Measure.pi_eq (μ := fun p : Fin M × Fin L ↦ μxr p.1 p.2) fun s hs ↦ ?_).symm
    rw [Measure.map_apply hm' (.univ_pi hs), show (fun (xr : Fin M → Fin L → ℂ)
        (p : Fin M × Fin L) ↦ xr p.1 p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun m ↦ Set.univ.pi fun l ↦ s (m, l) from by ext; simp [Set.mem_pi],
      Measure.pi_pi]; simp_rw [Measure.pi_pi, ← Fintype.prod_prod_type']
  refine ⟨?_, hlaw_z⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map hm_eval,
    show P.map (fun z (p : Fin M × Fin L) ↦ z.2.2.1 p.1 p.2) =
      μ_xr.map (fun (xr : Fin M → Fin L → ℂ) (p : Fin M × Fin L) ↦ xr p.1 p.2) from by
      rw [← hmp.map_eq, Measure.map_map hm' hmp.measurable]; rfl, hmap_pi]
  congr 1; funext p; exact (hlaw_z p.1 p.2).map_eq.symm

lemma indepFun_pilotXc_xr_downlink (M K L τt N : ℕ) (μxc : Fin K → Measure ℂ)
    (μxr : Fin M → Fin L → Measure ℂ) [∀ k, IsProbabilityMeasure (μxc k)]
    [∀ m l, IsProbabilityMeasure (μxr m l)] :
    (fun z : DownlinkSignalSpace M K L τt N ↦ (z.1, z.2.1)) ⟂ᵢ[downlinkSignalMeasure M K L τt N
      μxc μxr] (fun z : DownlinkSignalSpace M K L τt N ↦ z.2.2.1) := by
  let P := downlinkSignalMeasure M K L τt N μxc μxr
  let μ₁ := uplinkPilotMeasure M K τt N
  let μ₂ := Measure.pi μxc
  let μ₃ : Measure (Fin M → Fin L → ℂ) := Measure.pi fun m : Fin M ↦ Measure.pi (μxr m)
  let μ₄ := properComplexGaussianMeasure (0 : Fin K → ℂ) 1
  have hf : Measurable (fun z : DownlinkSignalSpace M K L τt N ↦ (z.1, z.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hg : Measurable (fun z : DownlinkSignalSpace M K L τt N ↦ z.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hmp_xr : MeasurePreserving (fun z : DownlinkSignalSpace M K L τt N ↦ z.2.2.1) P μ₃ := by
    rw [show P = downlinkSignalMeasure M K L τt N μxc μxr from rfl, downlinkSignalMeasure_def]
    exact measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd)
  refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t hs ht ↦ ?_
  have hP_s : P ((fun z ↦ (z.1, z.2.1)) ⁻¹' s) = ∫⁻ ω, μ₂ (Prod.mk ω ⁻¹' s) ∂μ₁ := by
    rw [show P = μ₁.prod (μ₂.prod (μ₃.prod μ₄)) from downlinkSignalMeasure_def M K L τt N μxc μxr,
      Measure.prod_apply (hf hs)]
    refine lintegral_congr fun ω ↦ ?_
    have hm1 : MeasurableSet (Prod.mk ω ⁻¹' s) := hs.preimage measurable_prodMk_left
    rw [show Prod.mk ω ⁻¹' ((fun z : DownlinkSignalSpace M K L τt N ↦ (z.1, z.2.1)) ⁻¹' s) =
        (Prod.mk ω ⁻¹' s) ×ˢ (Set.univ : Set ((Fin M → Fin L → ℂ) × (Fin K → ℂ))) from by
      ext r; simp, Measure.prod_prod, measure_univ, mul_one]
  have hP_t : P ((fun z ↦ z.2.2.1) ⁻¹' t) = μ₃ t := by
    rw [← hmp_xr.measure_preimage ht.nullMeasurableSet]
  have hP_st : P ((fun z ↦ (z.1, z.2.1)) ⁻¹' s ∩ (fun z ↦ z.2.2.1) ⁻¹' t) =
      (∫⁻ ω, μ₂ (Prod.mk ω ⁻¹' s) ∂μ₁) * μ₃ t := by
    rw [show P = μ₁.prod (μ₂.prod (μ₃.prod μ₄)) from downlinkSignalMeasure_def M K L τt N μxc μxr,
      Measure.prod_apply ((hf hs).inter (hg ht))]
    have hstep (ω : UplinkPilotSpace M K τt N) : (μ₂.prod (μ₃.prod μ₄))
        (Prod.mk ω ⁻¹' ((fun z ↦ (z.1, z.2.1)) ⁻¹' s ∩ (fun z ↦ z.2.2.1) ⁻¹' t)) =
        μ₂ (Prod.mk ω ⁻¹' s) * μ₃ t := by
      have hm1 : MeasurableSet (Prod.mk ω ⁻¹' s) := hs.preimage measurable_prodMk_left
      rw [show Prod.mk ω ⁻¹' ((fun z ↦ (z.1, z.2.1)) ⁻¹' s ∩ (fun z ↦ z.2.2.1) ⁻¹' t) =
          (Prod.mk ω ⁻¹' s) ×ˢ (t ×ˢ Set.univ) from by ext r; simp,
        Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one]
    simp_rw [hstep]; exact lintegral_mul_const (μ₃ t) (measurable_measure_prodMk_left hs)
  rw [hP_s, hP_t, hP_st]

lemma integral_normSq_sum_mul_orthog {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] (A X : ι → Ω → ℂ) (c : ι → ℝ)
    (hA : ∀ i, MemLp (A i) 2 P) (hX : ∀ i, MemLp (X i) 2 P)
    (hind : ∀ i j, (fun ω ↦ A i ω * star (A j ω)) ⟂ᵢ[P] (fun ω ↦ X i ω * star (X j ω)))
    (horth : ∀ i j, ∫ ω, X i ω * star (X j ω) ∂P = if i = j then (c i : ℂ) else 0) :
    Integrable (fun ω ↦ ‖∑ i : ι, A i ω * X i ω‖ ^ 2) P ∧
      ∫ ω, ‖∑ i : ι, A i ω * X i ω‖ ^ 2 ∂P = ∑ i : ι, c i * ∫ ω, ‖A i ω‖ ^ 2 ∂P := by
  have hfact (i j : ι) (ω : Ω) : (A i ω * X i ω) * star (A j ω * X j ω) =
      (A i ω * star (A j ω)) * (X i ω * star (X j ω)) := by simp only [star_mul]; ring
  have hint_ij (i j : ι) : Integrable (fun ω ↦ (A i ω * X i ω) * star (A j ω * X j ω)) P :=
    funext (hfact i j) ▸ (hind i j).integrable_mul ((hA i).integrable_mul (hA j).star)
      ((hX i).integrable_mul (hX j).star)
  have hterm (i j : ι) : ∫ ω, (A i ω * X i ω) * star (A j ω * X j ω) ∂P =
      if i = j then (c i : ℂ) * ∫ ω, ((‖A i ω‖ ^ 2 : ℝ) : ℂ) ∂P else 0 := by
    simp_rw [hfact i j]; rw [(hind i j).integral_fun_mul_eq_mul_integral
      ((hA i).integrable_mul (hA j).star).aestronglyMeasurable
      ((hX i).integrable_mul (hX j).star).aestronglyMeasurable, horth i j]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, mul_comm]; congr 1
      exact integral_congr_ae (ae_of_all P fun ω ↦ by
        dsimp only; rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq])
    · simp [hij]
  have hsq (ω : Ω) : ((‖∑ i : ι, A i ω * X i ω‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : ι, ∑ j : ι, (A i ω * X i ω) * star (A j ω * X j ω) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, star_sum,
      Finset.sum_mul_sum]
  have hint_sum :
      Integrable (fun ω ↦ ∑ i : ι, ∑ j : ι, (A i ω * X i ω) * star (A j ω * X j ω)) P :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j
  refine ⟨by simpa only [RCLike.re_eq_complex_re, ← Complex.ofReal_pow, Complex.ofReal_re]
      using (funext hsq ▸ hint_sum : Integrable (fun ω ↦ ((‖∑ i : ι, A i ω * X i ω‖ ^ 2 :
        ℝ) : ℂ)) P).re, Complex.ofReal_injective ((integral_complex_ofReal _).symm.trans ?_)⟩
  simp_rw [hsq]; rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij _ j, hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; simp_rw [integral_complex_ofReal]
  push_cast; rfl

lemma integral_normSq_sum_of_iIndepFun_mean_zero {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] {Z : ι → Ω → ℂ}
    (hmem : ∀ i, MemLp (Z i) 2 P) (hind : iIndepFun Z P) (hmean : ∀ i, ∫ ω, Z i ω ∂P = 0) :
    ∫ ω, ‖∑ i : ι, Z i ω‖ ^ 2 ∂P = ∑ i : ι, ∫ ω, ‖Z i ω‖ ^ 2 ∂P := by
  classical
  have horth (i j : ι) :
      ∫ ω, Z i ω * star (Z j ω) ∂P = if i = j then ((∫ ω, ‖Z i ω‖ ^ 2 ∂P : ℝ) : ℂ) else 0 := by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; rw [← integral_complex_ofReal]
      exact integral_congr_ae (ae_of_all P fun ω ↦ by
        dsimp only; rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq])
    · simp only [hij, ↓reduceIte]
      have h1 := (hind.indepFun hij).comp measurable_id continuous_star.measurable
      dsimp only [Function.comp_def, id_eq] at h1
      rw [h1.integral_fun_mul_eq_mul_integral (hmem i).aestronglyMeasurable
        (hmem j).star.aestronglyMeasurable, hmean i, zero_mul]
  simpa using (integral_normSq_sum_mul_orthog (fun _ _ ↦ 1) Z (fun i ↦ ∫ ω, ‖Z i ω‖ ^ 2 ∂P)
    (fun _ ↦ memLp_const _) hmem (fun _ _ ↦ indepFun_const_left _ _) horth).2

private lemma integral_normSq_sum_indep_unitVar {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype ι] (A X : ι → Ω → ℂ) (hA : ∀ i, MemLp (A i) 2 P)
    (hX : ∀ i, MemLp (X i) 2 P) (hX_ind : iIndepFun X P) (hX_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hX_var : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = 1)
    (hindAX : ∀ i j, (fun ω ↦ A i ω * star (A j ω)) ⟂ᵢ[P] (fun ω ↦ X i ω * star (X j ω))) :
    Integrable (fun ω ↦ ‖∑ i : ι, A i ω * X i ω‖ ^ 2) P ∧
      ∫ ω, ‖∑ i : ι, A i ω * X i ω‖ ^ 2 ∂P = ∑ i : ι, ∫ ω, ‖A i ω‖ ^ 2 ∂P := by
  classical
  have horthX (i j : ι) :
      ∫ ω, X i ω * star (X j ω) ∂P = if i = j then ((1 : ℝ) : ℂ) else 0 := by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, Complex.ofReal_one]
      rw [show (fun ω ↦ X i ω * star (X i ω)) = fun ω ↦ ((‖X i ω‖ ^ 2 : ℝ) : ℂ) from
        funext fun ω ↦ by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq],
        integral_complex_ofReal, hX_var i, Complex.ofReal_one]
    · simp only [hij, ↓reduceIte]
      have h1 := (hX_ind.indepFun hij).comp measurable_id continuous_star.measurable
      dsimp only [Function.comp_def, id_eq] at h1
      rw [h1.integral_fun_mul_eq_mul_integral (hX i).aestronglyMeasurable
        (hX j).star.aestronglyMeasurable, hX_mean i, zero_mul]
  have hres := integral_normSq_sum_mul_orthog A X (fun _ ↦ 1) hA hX hindAX horthX
  exact ⟨hres.1, hres.2.trans (Finset.sum_congr rfl fun _ _ ↦ one_mul _)⟩

lemma integral_normSq_sum_pilot_xc {M K L τt N : ℕ} (μxc : Fin K → Measure ℂ)
    (μxr : Fin M → Fin L → Measure ℂ) [∀ k, IsProbabilityMeasure (μxc k)]
    [∀ m l, IsProbabilityMeasure (μxr m l)] (hxc_mem : ∀ k, MemLp (id : ℂ → ℂ) 2 (μxc k))
    (hxc_mean : ∀ k, ∫ w : ℂ, w ∂μxc k = 0) (hxc_var : ∀ k, ∫ w : ℂ, ‖w‖ ^ 2 ∂μxc k = 1)
    (A : Fin K → UplinkPilotSpace M K τt N → ℂ) (hmA : ∀ k, Measurable (A k))
    (hmemA : ∀ k, MemLp (A k) 2 (uplinkPilotMeasure M K τt N)) :
    let P := downlinkSignalMeasure M K L τt N μxc μxr
    Integrable (fun z : DownlinkSignalSpace M K L τt N ↦ ‖∑ k : Fin K, A k z.1 * z.2.1 k‖ ^ 2) P ∧
      ∫ z : DownlinkSignalSpace M K L τt N, ‖∑ k : Fin K, A k z.1 * z.2.1 k‖ ^ 2 ∂P =
        ∑ k : Fin K, ∫ ω : UplinkPilotSpace M K τt N, ‖A k ω‖ ^ 2 ∂uplinkPilotMeasure M K τt N := by
  intro P; obtain ⟨hxc_ind, hxc_law⟩ := iIndepFun_xc_downlink M K L τt N μxc μxr
  have hmp_p := measurePreserving_downlink_pilot M K L τt N μxc μxr
  have hmemX (k : Fin K) : MemLp (fun z : DownlinkSignalSpace M K L τt N ↦ z.2.1 k) 2 P := by
    simpa [Function.comp_def] using (hxc_law k).memLp_comp (hxc_mem k)
  have hmeanX (k : Fin K) : ∫ z : DownlinkSignalSpace M K L τt N, z.2.1 k ∂P = 0 := by
    simpa [Function.comp_def] using
      ((hxc_law k).integral_comp continuous_id.aestronglyMeasurable).trans (hxc_mean k)
  have hvarX (k : Fin K) : ∫ z : DownlinkSignalSpace M K L τt N, ‖z.2.1 k‖ ^ 2 ∂P = 1 := by
    simpa [Function.comp_def] using ((hxc_law k).integral_comp
      (by fun_prop : Continuous fun w : ℂ ↦ ‖w‖ ^ 2).aestronglyMeasurable).trans (hxc_var k)
  have hindAX (k₁ k₂ : Fin K) : (fun z : DownlinkSignalSpace M K L τt N ↦
      A k₁ z.1 * star (A k₂ z.1)) ⟂ᵢ[P] (fun z ↦ z.2.1 k₁ * star (z.2.1 k₂)) := by
    dsimp only [P]; rw [downlinkSignalMeasure_def]
    exact indepFun_prod ((hmA k₁).mul (continuous_star.measurable.comp (hmA k₂)))
      (by fun_prop : Continuous fun r : (Fin K → ℂ) × (Fin M → Fin L → ℂ) × (Fin K → ℂ) ↦
        r.1 k₁ * star (r.1 k₂)).measurable
  have hres := integral_normSq_sum_indep_unitVar (fun k (z : DownlinkSignalSpace M K L τt N) ↦
      A k z.1) (fun k (z : DownlinkSignalSpace M K L τt N) ↦ z.2.1 k)
    (fun k ↦ (hmemA k).comp_measurePreserving hmp_p) hmemX hxc_ind hmeanX hvarX hindAX
  exact ⟨hres.1, hres.2.trans (Finset.sum_congr rfl fun k _ ↦
    integral_downlink_pilot_real μxc μxr ((hmA k).norm.pow_const 2))⟩

lemma integral_normSq_sum_xr {M K L τt N : ℕ} (μxc : Fin K → Measure ℂ)
    (μxr : Fin M → Fin L → Measure ℂ) [∀ k, IsProbabilityMeasure (μxc k)]
    [∀ m l, IsProbabilityMeasure (μxr m l)] (hxr_mem : ∀ m l, MemLp (id : ℂ → ℂ) 2 (μxr m l))
    (hxr_mean : ∀ m l, ∫ w : ℂ, w ∂μxr m l = 0)
    (hxr_var : ∀ m l, ∫ w : ℂ, ‖w‖ ^ 2 ∂μxr m l = 1) (c : Fin M → Fin L → ℂ) :
    let P := downlinkSignalMeasure M K L τt N μxc μxr
    Integrable (fun z : DownlinkSignalSpace M K L τt N ↦
        ‖∑ m : Fin M, ∑ l : Fin L, c m l * z.2.2.1 m l‖ ^ 2) P ∧
      ∫ z : DownlinkSignalSpace M K L τt N,
          ‖∑ m : Fin M, ∑ l : Fin L, c m l * z.2.2.1 m l‖ ^ 2 ∂P =
        ∑ m : Fin M, ∑ l : Fin L, ‖c m l‖ ^ 2 := by
  intro P; obtain ⟨hxr_ind, hxr_law⟩ := iIndepFun_xr_downlink M K L τt N μxc μxr
  have hmemX (p : Fin M × Fin L) :
      MemLp (fun z : DownlinkSignalSpace M K L τt N ↦ z.2.2.1 p.1 p.2) 2 P := by
    simpa [Function.comp_def] using (hxr_law p.1 p.2).memLp_comp (hxr_mem p.1 p.2)
  have hmeanX (p : Fin M × Fin L) :
      ∫ z : DownlinkSignalSpace M K L τt N, z.2.2.1 p.1 p.2 ∂P = 0 := by
    simpa [Function.comp_def] using
      ((hxr_law p.1 p.2).integral_comp continuous_id.aestronglyMeasurable).trans
        (hxr_mean p.1 p.2)
  have hvarX (p : Fin M × Fin L) :
      ∫ z : DownlinkSignalSpace M K L τt N, ‖z.2.2.1 p.1 p.2‖ ^ 2 ∂P = 1 := by
    simpa [Function.comp_def] using ((hxr_law p.1 p.2).integral_comp
      (by fun_prop : Continuous fun w : ℂ ↦ ‖w‖ ^ 2).aestronglyMeasurable).trans (hxr_var p.1 p.2)
  have hres := integral_normSq_sum_indep_unitVar (fun (p : Fin M × Fin L) _ ↦ c p.1 p.2)
    (fun (p : Fin M × Fin L) (z : DownlinkSignalSpace M K L τt N) ↦ z.2.2.1 p.1 p.2)
    (fun _ ↦ memLp_const _) hmemX hxr_ind hmeanX hvarX
    fun p q ↦ indepFun_const_left (c p.1 p.2 * star (c q.1 q.2)) _
  have hprod (z : DownlinkSignalSpace M K L τt N) :
      ∑ p : Fin M × Fin L, c p.1 p.2 * z.2.2.1 p.1 p.2 =
        ∑ m : Fin M, ∑ l : Fin L, c m l * z.2.2.1 m l := Fintype.sum_prod_type _
  simp_rw [hprod] at hres
  refine ⟨hres.1, hres.2.trans ?_⟩
  simp_rw [integral_const, probReal_univ, one_smul, Fintype.sum_prod_type]

private lemma memLp_zfPrecoder_coord {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (S : Fin M → Finset (Fin K))
    (m : Fin M) {k : Fin K} (hk : k ∈ S m) (hcard : (S m).card < N) (hτ : 0 < τt)
    (hρt : 0 < ρt) (hβ : ∀ k' ∈ S m, 0 < β m k') (n : Fin N) :
    MemLp (fun ω : UplinkPilotSpace M K τt N ↦ zfPrecoder ρt β Φ S ω m k n) 2
      (uplinkPilotMeasure M K τt N) := by
  have hm : AEStronglyMeasurable (fun ω : UplinkPilotSpace M K τt N ↦
      zfPrecoder ρt β Φ S ω m k n) (uplinkPilotMeasure M K τt N) :=
    ((measurable_pi_apply n).comp (measurable_zfPrecoder ρt β Φ S m k)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm).2 (Integrable.mono'
    (integrable_normSq_zfPrecoder ρt β hΦ S m hk hcard hτ hρt hβ) (hm.norm.pow 2) ?_)
  filter_upwards with ω; rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact Finset.single_le_sum (fun x _ ↦ sq_nonneg ‖zfPrecoder ρt β Φ S ω m k x‖) (Finset.mem_univ n)

lemma memLp_mrPrecoder_coord {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (m : Fin M) (k : Fin K)
    (hρt : 0 ≤ ρt) (hβ : 0 ≤ β m k) (n : Fin N) :
    MemLp (fun ω : UplinkPilotSpace M K τt N ↦ mrPrecoder ρt β Φ ω m k n) 2
      (uplinkPilotMeasure M K τt N) := by
  simp_rw [mrPrecoder_apply]; exact memLp_hasLaw_coord (hasLaw_gHat ρt β hΦ hρt hβ) n

/-- Unified PZF communication precoding vector selecting ZF for `k ∈ S m` and MR for
`k ∉ S m`. -/
noncomputable def pzfPrecoder {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S : Fin M → Finset (Fin K))
    (ω : UplinkPilotSpace M K τt N) (m : Fin M) (k : Fin K) : Fin N → ℂ :=
  if k ∈ S m then zfPrecoder ρt β Φ S ω m k else mrPrecoder ρt β Φ ω m k

lemma pzfPrecoder_def {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S : Fin M → Finset (Fin K))
    (ω : UplinkPilotSpace M K τt N) (m : Fin M) (k : Fin K) :
    pzfPrecoder ρt β Φ S ω m k =
      if k ∈ S m then zfPrecoder ρt β Φ S ω m k else mrPrecoder ρt β Φ ω m k := (rfl)

lemma measurable_pzfPrecoder {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S : Fin M → Finset (Fin K)) (m : Fin M) (k : Fin K) :
    Measurable (fun ω : UplinkPilotSpace M K τt N ↦ pzfPrecoder ρt β Φ S ω m k) := by
  by_cases hk : k ∈ S m <;> simp only [pzfPrecoder_def, hk, ↓reduceIte]
  exacts [measurable_zfPrecoder ρt β Φ S m k, measurable_mrPrecoder ρt β Φ m k]

lemma memLp_pzfPrecoder_coord {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (S : Fin M → Finset (Fin K))
    (hN : ∀ m, (S m).card < N) (hτ : 0 < τt) (hρt : 0 < ρt) (hβ : ∀ m k, 0 < β m k)
    (m : Fin M) (k : Fin K) (n : Fin N) :
    MemLp (fun ω : UplinkPilotSpace M K τt N ↦ pzfPrecoder ρt β Φ S ω m k n) 2
      (uplinkPilotMeasure M K τt N) := by
  by_cases hk : k ∈ S m <;> simp only [pzfPrecoder_def, hk, ↓reduceIte]
  · exact memLp_zfPrecoder_coord ρt β hΦ S m hk (hN m) hτ hρt (fun j _ ↦ hβ m j) n
  · exact memLp_mrPrecoder_coord ρt β hΦ m k hρt.le (hβ m k).le n

lemma pzfPrecoder_eq_comp_eval {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S : Fin M → Finset (Fin K)) (m : Fin M) (k : Fin K) :
    ∃ f : (Fin K → Fin N → ℂ) × Matrix (Fin N) (Fin τt) ℂ → Fin N → ℂ, Measurable f ∧
      ∀ ω : UplinkPilotSpace M K τt N, pzfPrecoder ρt β Φ S ω m k = f (ω m) := by
  refine ⟨fun x ↦ pzfPrecoder ρt β Φ S (fun _ ↦ x) m k, ?_, fun ω ↦ ?_⟩
  · have he : Measurable (fun x : (Fin K → Fin N → ℂ) × Matrix (Fin N) (Fin τt) ℂ ↦
        (fun _ : Fin M ↦ x)) := measurable_pi_iff.mpr fun _ ↦ measurable_id
    exact (measurable_pzfPrecoder ρt β Φ S m k).comp he
  · by_cases hk : k ∈ S m <;> simp only [pzfPrecoder_def, hk, ↓reduceIte]
    · simp [zfPrecoder_of_mem _ _ _ _ _ _ hk, strongGramMatrix_def, estimateMatrix_def,
        gHat_def, despreadPilot_def, pilotReception_def, channelMatrix_def, channelVec_def]
    · simp [mrPrecoder_def, gHat_def, despreadPilot_def, pilotReception_def, channelMatrix_def,
        channelVec_def]

lemma txComVec_eq_sum_pzfPrecoder {M K τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) {S W : Fin M → Finset (Fin K)} (hP : IsUEPartition S W)
    (ηc : Fin M → Fin K → ℝ) (ω : UplinkPilotSpace M K τt N) (xc : Fin K → ℂ) (m : Fin M) :
    txComVec ρ ρt β Φ S W ηc ω xc m =
      ∑ k : Fin K, ((Real.sqrt (ρ * ηc m k) : ℂ) * xc k) • pzfPrecoder ρt β Φ S ω m k := by
  rw [txComVec_def]
  have hS : ∑ k ∈ S m, (Real.sqrt (ρ * ηc m k) : ℂ) • (xc k • zfPrecoder ρt β Φ S ω m k) =
      ∑ k ∈ S m, ((Real.sqrt (ρ * ηc m k) : ℂ) * xc k) • pzfPrecoder ρt β Φ S ω m k :=
    Finset.sum_congr rfl fun k hk ↦ by simp [pzfPrecoder_def, hk, smul_smul]
  have hW : ∑ k ∈ W m, (Real.sqrt (ρ * ηc m k) : ℂ) • (xc k • mrPrecoder ρt β Φ ω m k) =
      ∑ k ∈ W m, ((Real.sqrt (ρ * ηc m k) : ℂ) * xc k) • pzfPrecoder ρt β Φ S ω m k :=
    Finset.sum_congr rfl fun k hkW ↦ by
      have hk := (hP.mem_weak_iff m k).mp hkW; simp [pzfPrecoder_def, hk, smul_smul]
  rw [hS, hW, ← Finset.sum_union (isUEPartition_iff.mp hP m).1, (isUEPartition_iff.mp hP m).2]

lemma dotProduct_txSenVec {M L N : ℕ} (u : Fin N → ℂ) (ρ d lam : ℝ)
    (θ : Fin M → Fin L → ℝ) (ηs : Fin M → Fin L → ℝ) (xr : Fin M → Fin L → ℂ) (m : Fin M) :
    u ⬝ᵥ txSenVec ρ d lam θ ηs xr m =
      ∑ l : Fin L, ((Real.sqrt (ρ * ηs m l) : ℂ) *
        (u ⬝ᵥ ulaResponse d lam (θ m l) N)) * xr m l := by
  rw [txSenVec_def, dotProduct_finset_sum_right]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

lemma iIndepFun_ap_uplinkPilotMeasure {M K τt N : ℕ} :
    iIndepFun (fun (m : Fin M) (ω : UplinkPilotSpace M K τt N) ↦ ω m)
      (uplinkPilotMeasure M K τt N) := by
  rw [uplinkPilotMeasure_def]; exact iIndepFun_pi fun _ ↦ aemeasurable_id

lemma memLp_txComVec_dot {M K L τt N : ℕ} (ρ ρt : ℝ)
    (β : Fin M → Fin K → ℝ) {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1)
    {S W : Fin M → Finset (Fin K)} (hN : ∀ m, (S m).card < N)
    (ηc : Fin M → Fin K → ℝ) (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ)
    [∀ k, IsProbabilityMeasure (μxc k)] [∀ m l, IsProbabilityMeasure (μxr m l)]
    (hτ : 0 < τt) (hρt : 0 < ρt) (hβ : ∀ m k, 0 < β m k)
    (hxc_mem : ∀ k, MemLp (id : ℂ → ℂ) 2 (μxc k)) (m : Fin M) (u : Fin N → ℂ) :
    MemLp (fun z : DownlinkSignalSpace M K L τt N ↦
      u ⬝ᵥ txComVec ρ ρt β Φ S W ηc z.1 z.2.1 m) 2
      (downlinkSignalMeasure M K L τt N μxc μxr) := by
  let P := downlinkSignalMeasure M K L τt N μxc μxr
  have hmp_p := measurePreserving_downlink_pilot M K L τt N μxc μxr
  obtain ⟨_, hxc_law⟩ := iIndepFun_xc_downlink M K L τt N μxc μxr
  have htx (z : DownlinkSignalSpace M K L τt N) :
      u ⬝ᵥ txComVec ρ ρt β Φ S W ηc z.1 z.2.1 m =
        ∑ k ∈ S m, ((Real.sqrt (ρ * ηc m k) : ℂ) *
            (u ⬝ᵥ zfPrecoder ρt β Φ S z.1 m k)) * z.2.1 k +
          ∑ k ∈ W m, ((Real.sqrt (ρ * ηc m k) : ℂ) *
            (u ⬝ᵥ mrPrecoder ρt β Φ z.1 m k)) * z.2.1 k := by
    rw [txComVec_def, dotProduct_add, dotProduct_finset_sum_right, dotProduct_finset_sum_right]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_ <;>
      · rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have hprod_mem {f : UplinkPilotSpace M K τt N → ℂ}
      (hf_mem : MemLp f 2 (uplinkPilotMeasure M K τt N)) (hf_m : Measurable f) (k : Fin K) :
      MemLp (fun z : DownlinkSignalSpace M K L τt N ↦ f z.1 * z.2.1 k) 2 P := by
    have hind : (fun z : DownlinkSignalSpace M K L τt N ↦ f z.1) ⟂ᵢ[P] (fun z ↦ z.2.1 k) := by
      dsimp only [P]; rw [downlinkSignalMeasure_def]
      exact indepFun_prod hf_m ((measurable_pi_apply k).comp measurable_fst)
    have hind2 := hind.comp (by fun_prop : Continuous fun w : ℂ ↦ ‖w‖ ^ 2).measurable
      (by fun_prop : Continuous fun w : ℂ ↦ ‖w‖ ^ 2).measurable
    have hfP := hf_mem.comp_measurePreserving hmp_p
    have hxP : MemLp (fun z : DownlinkSignalSpace M K L τt N ↦ z.2.1 k) 2 P := by
      simpa [Function.comp_def] using (hxc_law k).memLp_comp (hxc_mem k)
    have haesm : AEStronglyMeasurable (fun z : DownlinkSignalSpace M K L τt N ↦
        f z.1 * z.2.1 k) P := hfP.aestronglyMeasurable.mul hxP.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm haesm).2 ?_
    rw [show (fun z : DownlinkSignalSpace M K L τt N ↦ ‖f z.1 * z.2.1 k‖ ^ 2) =
        fun z ↦ ‖f z.1‖ ^ 2 * ‖z.2.1 k‖ ^ 2 from funext fun z ↦ by rw [norm_mul, mul_pow]]
    exact hind2.integrable_mul (hfP.integrable_norm_pow two_ne_zero)
      (hxP.integrable_norm_pow two_ne_zero)
  change MemLp (fun z : DownlinkSignalSpace M K L τt N ↦
    u ⬝ᵥ txComVec ρ ρt β Φ S W ηc z.1 z.2.1 m) 2 P
  simp_rw [htx]
  refine (memLp_finsetSum (S m) fun k hk ↦ ?_).add (memLp_finsetSum (W m) fun k _ ↦ ?_)
  · exact hprod_mem ((memLp_finsetSum Finset.univ fun n _ ↦ (memLp_zfPrecoder_coord ρt β hΦ S m hk
      (hN m) hτ hρt (fun j _ ↦ hβ m j) n).const_mul (u n)).const_mul _)
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun n _ ↦
        measurable_const.mul ((measurable_pi_apply n).comp (measurable_zfPrecoder ρt β Φ S m k)))) k
  · exact hprod_mem ((memLp_finsetSum Finset.univ fun n _ ↦
      (memLp_mrPrecoder_coord ρt β hΦ m k hρt.le (hβ m k).le n).const_mul (u n)).const_mul _)
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun n _ ↦
        measurable_const.mul ((measurable_pi_apply n).comp (measurable_mrPrecoder ρt β Φ m k)))) k

lemma memLp_txSenVec_dot {M K L τt N : ℕ} (ρ d lam : ℝ) (θ : Fin M → Fin L → ℝ)
    (ηs : Fin M → Fin L → ℝ) (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ)
    [∀ k, IsProbabilityMeasure (μxc k)] [∀ m l, IsProbabilityMeasure (μxr m l)]
    (hxr_mem : ∀ m l, MemLp (id : ℂ → ℂ) 2 (μxr m l)) (m : Fin M) (u : Fin N → ℂ) :
    MemLp (fun z : DownlinkSignalSpace M K L τt N ↦ u ⬝ᵥ txSenVec ρ d lam θ ηs z.2.2.1 m) 2
      (downlinkSignalMeasure M K L τt N μxc μxr) := by
  let P := downlinkSignalMeasure M K L τt N μxc μxr
  obtain ⟨_, hxr_law⟩ := iIndepFun_xr_downlink M K L τt N μxc μxr
  change MemLp (fun z : DownlinkSignalSpace M K L τt N ↦
    u ⬝ᵥ txSenVec ρ d lam θ ηs z.2.2.1 m) 2 P
  simp_rw [dotProduct_txSenVec]
  refine memLp_finsetSum Finset.univ fun l _ ↦ ?_
  have hxP : MemLp (fun z : DownlinkSignalSpace M K L τt N ↦ z.2.2.1 m l) 2 P := by
    simpa [Function.comp_def] using (hxr_law m l).memLp_comp (hxr_mem m l)
  exact hxP.const_mul _

/-! ### Per-AP Power Moments and Eq. `(11)` ↔ `(38)` Equivalence -/

/-- Expected squared norm of communication transmit vector `x_{c,m}` (`Eq. (11)` / `Eq. (38)`):
`𝔼[‖x_{c,m}‖²] = ρ * ∑_k η^c_{mk} γ_{mk} ν_{mk}`. -/
theorem integral_normSq_txComVec {M K L τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1)
    {S W : Fin M → Finset (Fin K)} (hP : IsUEPartition S W) (hN : ∀ m, (S m).card < N)
    (ηc : Fin M → Fin K → ℝ) (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ)
    [∀ k, IsProbabilityMeasure (μxc k)] [∀ m l, IsProbabilityMeasure (μxr m l)]
    (hτ : 0 < τt) (hρt : 0 < ρt) (hρ : 0 ≤ ρ) (hβ : ∀ m k, 0 < β m k)
    (hηc : ∀ m k, 0 ≤ ηc m k) (hxc_mem : ∀ k, MemLp (id : ℂ → ℂ) 2 (μxc k))
    (hxc_mean : ∀ k, ∫ w : ℂ, w ∂μxc k = 0)
    (hxc_var : ∀ k, ∫ w : ℂ, ‖w‖ ^ 2 ∂μxc k = 1) (m : Fin M) :
    ∫ z : DownlinkSignalSpace M K L τt N,
        ∑ n : Fin N, ‖txComVec ρ ρt β Φ S W ηc z.1 z.2.1 m n‖ ^ 2
        ∂downlinkSignalMeasure M K L τt N μxc μxr =
      ρ * cAPPowerSum S W N ηc (fun m' k ↦ mmseGain (τt : ℝ) ρt (β m' k)) m := by
  let P := downlinkSignalMeasure M K L τt N μxc μxr
  have hcoord (n : Fin N) :
      Integrable (fun z : DownlinkSignalSpace M K L τt N ↦
        ‖txComVec ρ ρt β Φ S W ηc z.1 z.2.1 m n‖ ^ 2) P ∧
      ∫ z : DownlinkSignalSpace M K L τt N,
          ‖txComVec ρ ρt β Φ S W ηc z.1 z.2.1 m n‖ ^ 2 ∂P =
        ∑ k : Fin K, ρ * ηc m k * ∫ ω : UplinkPilotSpace M K τt N,
          ‖pzfPrecoder ρt β Φ S ω m k n‖ ^ 2 ∂uplinkPilotMeasure M K τt N := by
    let A (k : Fin K) (ω : UplinkPilotSpace M K τt N) : ℂ :=
      (Real.sqrt (ρ * ηc m k) : ℂ) * pzfPrecoder ρt β Φ S ω m k n
    have htx (z : DownlinkSignalSpace M K L τt N) :
        txComVec ρ ρt β Φ S W ηc z.1 z.2.1 m n = ∑ k : Fin K, A k z.1 * z.2.1 k := by
      rw [txComVec_eq_sum_pzfPrecoder ρ ρt β Φ hP ηc z.1 z.2.1 m, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; simp only [A, Pi.smul_apply, smul_eq_mul]; ring
    have hres := integral_normSq_sum_pilot_xc (τt := τt) (N := N) μxc μxr hxc_mem hxc_mean
      hxc_var A (fun k ↦ measurable_const.mul ((measurable_pi_apply n).comp
        (measurable_pzfPrecoder ρt β Φ S m k)))
      fun k ↦ (memLp_pzfPrecoder_coord ρt β hΦ S hN hτ hρt hβ m k n).const_mul _
    simp_rw [← htx] at hres
    refine ⟨hres.1, hres.2.trans (Finset.sum_congr rfl fun k _ ↦ ?_)⟩
    have hns (ω : UplinkPilotSpace M K τt N) :
        ‖A k ω‖ ^ 2 = (ρ * ηc m k) * ‖pzfPrecoder ρt β Φ S ω m k n‖ ^ 2 := by
      dsimp only [A]; rw [norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (mul_nonneg hρ (hηc m k))]
    simp_rw [hns, integral_const_mul]
  change ∫ z, ∑ n : Fin N, ‖txComVec ρ ρt β Φ S W ηc z.1 z.2.1 m n‖ ^ 2 ∂P = _
  rw [integral_finsetSum Finset.univ fun n _ ↦ (hcoord n).1]
  simp_rw [fun n ↦ (hcoord n).2]; rw [Finset.sum_comm, cAPPowerSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum]
  have hsum_int : (∑ n : Fin N, ∫ ω : UplinkPilotSpace M K τt N,
        ‖pzfPrecoder ρt β Φ S ω m k n‖ ^ 2 ∂uplinkPilotMeasure M K τt N) =
      mmseGain (τt : ℝ) ρt (β m k) * νCoeff S W N m k := by
    by_cases hk : k ∈ S m
    · have hkW : k ∉ W m := (hP.mem_weak_iff m k).not.mpr (not_not.mpr hk)
      have hint (n : Fin N) : Integrable (fun ω : UplinkPilotSpace M K τt N ↦
          ‖zfPrecoder ρt β Φ S ω m k n‖ ^ 2) (uplinkPilotMeasure M K τt N) :=
        (memLp_zfPrecoder_coord ρt β hΦ S m hk (hN m) hτ hρt (fun j _ ↦ hβ m j)
          n).integrable_norm_pow two_ne_zero
      simp only [pzfPrecoder_def, hk, ↓reduceIte]
      rw [← integral_finsetSum Finset.univ fun n _ ↦ hint n,
        integral_normSq_zfPrecoder ρt β hΦ S m hk (hN m) hτ hρt (fun j _ ↦ hβ m j),
        νCoeff_def, δStrong_of_mem hk, δWeak_of_not_mem hkW]; ring
    · have hkW : k ∈ W m := (hP.mem_weak_iff m k).mpr hk
      have hint (n : Fin N) : Integrable (fun ω : UplinkPilotSpace M K τt N ↦
          ‖mrPrecoder ρt β Φ ω m k n‖ ^ 2) (uplinkPilotMeasure M K τt N) :=
        (memLp_mrPrecoder_coord ρt β hΦ m k hρt.le (hβ m k).le n).integrable_norm_pow two_ne_zero
      simp only [pzfPrecoder_def, hk, ↓reduceIte]
      rw [← integral_finsetSum Finset.univ fun n _ ↦ hint n,
        integral_normSq_mrPrecoder ρt β hΦ m k hρt.le (hβ m k).le,
        νCoeff_def, δStrong_of_not_mem hk, δWeak_of_mem hkW]; ring
  rw [hsum_int]; ring

/-- EuclideanSpace norm version of `integral_normSq_txComVec`. -/
theorem integral_normSq_toLp_txComVec {M K L τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1)
    {S W : Fin M → Finset (Fin K)} (hP : IsUEPartition S W) (hN : ∀ m, (S m).card < N)
    (ηc : Fin M → Fin K → ℝ) (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ)
    [∀ k, IsProbabilityMeasure (μxc k)] [∀ m l, IsProbabilityMeasure (μxr m l)]
    (hτ : 0 < τt) (hρt : 0 < ρt) (hρ : 0 ≤ ρ) (hβ : ∀ m k, 0 < β m k)
    (hηc : ∀ m k, 0 ≤ ηc m k) (hxc_mem : ∀ k, MemLp (id : ℂ → ℂ) 2 (μxc k))
    (hxc_mean : ∀ k, ∫ w : ℂ, w ∂μxc k = 0)
    (hxc_var : ∀ k, ∫ w : ℂ, ‖w‖ ^ 2 ∂μxc k = 1) (m : Fin M) :
    ∫ z : DownlinkSignalSpace M K L τt N,
        ‖WithLp.toLp 2 (txComVec ρ ρt β Φ S W ηc z.1 z.2.1 m)‖ ^ 2
        ∂downlinkSignalMeasure M K L τt N μxc μxr =
      ρ * cAPPowerSum S W N ηc (fun m' k ↦ mmseGain (τt : ℝ) ρt (β m' k)) m := by
  simp_rw [EuclideanSpace.norm_sq_eq]
  exact integral_normSq_txComVec ρ ρt β hΦ hP hN ηc μxc μxr hτ hρt hρ hβ hηc
    hxc_mem hxc_mean hxc_var m

/-- Expected squared norm of sensing transmit vector `x_{r,m}` (`Eq. (11)` / `Eq. (39d)`):
`𝔼[‖x_{r,m}‖²] = ρ * N * ∑_l η^s_{ml}`. -/
theorem integral_normSq_txSenVec {M K L τt N : ℕ} (ρ d lam : ℝ) (θ : Fin M → Fin L → ℝ)
    (ηs : Fin M → Fin L → ℝ) (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ)
    [∀ k, IsProbabilityMeasure (μxc k)] [∀ m l, IsProbabilityMeasure (μxr m l)]
    (hρ : 0 ≤ ρ) (hηs : ∀ m l, 0 ≤ ηs m l)
    (hxr_mem : ∀ m l, MemLp (id : ℂ → ℂ) 2 (μxr m l))
    (hxr_mean : ∀ m l, ∫ w : ℂ, w ∂μxr m l = 0)
    (hxr_var : ∀ m l, ∫ w : ℂ, ‖w‖ ^ 2 ∂μxr m l = 1) (m : Fin M) :
    ∫ z : DownlinkSignalSpace M K L τt N,
        ∑ n : Fin N, ‖txSenVec ρ d lam θ ηs z.2.2.1 m n‖ ^ 2
        ∂downlinkSignalMeasure M K L τt N μxc μxr =
      ρ * (N : ℝ) * sAPPowerSum ηs m := by
  let P := downlinkSignalMeasure M K L τt N μxc μxr
  have hcoord (n : Fin N) :
      Integrable (fun z : DownlinkSignalSpace M K L τt N ↦
        ‖txSenVec ρ d lam θ ηs z.2.2.1 m n‖ ^ 2) P ∧
      ∫ z : DownlinkSignalSpace M K L τt N,
          ‖txSenVec ρ d lam θ ηs z.2.2.1 m n‖ ^ 2 ∂P =
        ∑ l : Fin L, ρ * ηs m l * ‖ulaResponse d lam (θ m l) N n‖ ^ 2 := by
    let c (m' : Fin M) (l : Fin L) : ℂ :=
      if m' = m then (Real.sqrt (ρ * ηs m l) : ℂ) * ulaResponse d lam (θ m l) N n else 0
    have htx (z : DownlinkSignalSpace M K L τt N) :
        txSenVec ρ d lam θ ηs z.2.2.1 m n =
          ∑ m' : Fin M, ∑ l : Fin L, c m' l * z.2.2.1 m' l := by
      rw [txSenVec_def, Finset.sum_apply, Finset.sum_eq_single m
        (fun m' _ hm' ↦ Finset.sum_eq_zero fun l _ ↦ by simp [c, hm'])
        (fun hm ↦ absurd (Finset.mem_univ m) hm)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [c, ↓reduceIte, Pi.smul_apply, smul_eq_mul]; ring
    have hres := integral_normSq_sum_xr (τt := τt) (N := N) μxc μxr hxr_mem hxr_mean hxr_var c
    simp_rw [← htx] at hres
    refine ⟨hres.1, hres.2.trans ?_⟩
    rw [Finset.sum_eq_single m (fun m' _ hm' ↦ Finset.sum_eq_zero fun l _ ↦ by simp [c, hm'])
      (fun hm ↦ absurd (Finset.mem_univ m) hm)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [c, ↓reduceIte, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (mul_nonneg hρ (hηs m l))]
  change ∫ z, ∑ n : Fin N, ‖txSenVec ρ d lam θ ηs z.2.2.1 m n‖ ^ 2 ∂P = _
  rw [integral_finsetSum Finset.univ fun n _ ↦ (hcoord n).1]
  simp_rw [fun n ↦ (hcoord n).2]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_norm_sq_ulaResponse, sAPPowerSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- EuclideanSpace norm version of `integral_normSq_txSenVec`. -/
theorem integral_normSq_toLp_txSenVec {M K L τt N : ℕ} (ρ d lam : ℝ) (θ : Fin M → Fin L → ℝ)
    (ηs : Fin M → Fin L → ℝ) (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ)
    [∀ k, IsProbabilityMeasure (μxc k)] [∀ m l, IsProbabilityMeasure (μxr m l)]
    (hρ : 0 ≤ ρ) (hηs : ∀ m l, 0 ≤ ηs m l)
    (hxr_mem : ∀ m l, MemLp (id : ℂ → ℂ) 2 (μxr m l))
    (hxr_mean : ∀ m l, ∫ w : ℂ, w ∂μxr m l = 0)
    (hxr_var : ∀ m l, ∫ w : ℂ, ‖w‖ ^ 2 ∂μxr m l = 1) (m : Fin M) :
    ∫ z : DownlinkSignalSpace M K L τt N,
        ‖WithLp.toLp 2 (txSenVec (N := N) ρ d lam θ ηs z.2.2.1 m)‖ ^ 2
        ∂downlinkSignalMeasure M K L τt N μxc μxr =
      ρ * (N : ℝ) * sAPPowerSum ηs m := by
  simp_rw [EuclideanSpace.norm_sq_eq]
  exact integral_normSq_txSenVec ρ d lam θ ηs μxc μxr hρ hηs hxr_mem hxr_mean hxr_var m

/-- Explicit expansion of `cAPPowerSum` into strong and weak UE sums matching Eq. `(38)`
(`downlink:power:cons`, `L1018–1022`). -/
theorem cAPPowerSum_eq_strong_add_weak {M K : ℕ} {S W : Fin M → Finset (Fin K)}
    (hP : IsUEPartition S W) (N : ℕ) (ηc γ : Fin M → Fin K → ℝ) (m : Fin M) :
    cAPPowerSum S W N ηc γ m =
      ∑ k ∈ S m, ηc m k * (γ m k / ((N : ℝ) - ((S m).card : ℝ))) +
        ∑ k ∈ W m, (N : ℝ) * γ m k * ηc m k := by
  rw [cAPPowerSum_def, ← (isUEPartition_iff.mp hP m).2,
    Finset.sum_union (isUEPartition_iff.mp hP m).1]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkW : k ∉ W m := (hP.mem_weak_iff m k).not.mpr (not_not.mpr hk)
    rw [νCoeff_def, δStrong_of_mem hk, δWeak_of_not_mem hkW]; ring
  · refine Finset.sum_congr rfl fun k hkW ↦ ?_
    have hk : k ∉ S m := (hP.mem_weak_iff m k).mp hkW
    rw [νCoeff_def, δStrong_of_not_mem hk, δWeak_of_mem hkW]; ring

/-- Exact identity connecting the operational LHS of Eq. `(11)` (`eq:powerconst`) to the closed-form
per-AP power terms in Eq. `(38)` and Eqs. `(39c)–(39d)`. -/
theorem perAP_power_constraint_identity {M K L τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1)
    {S W : Fin M → Finset (Fin K)} (hP : IsUEPartition S W) (hN : ∀ m, (S m).card < N)
    (d lam : ℝ) (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ)
    (ηs : Fin M → Fin L → ℝ) (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ)
    [∀ k, IsProbabilityMeasure (μxc k)] [∀ m l, IsProbabilityMeasure (μxr m l)]
    (hτ : 0 < τt) (hρt : 0 < ρt) (hρ : 0 ≤ ρ) (hβ : ∀ m k, 0 < β m k)
    (hηc : ∀ m k, 0 ≤ ηc m k) (hηs : ∀ m l, 0 ≤ ηs m l)
    (hxc_mem : ∀ k, MemLp (id : ℂ → ℂ) 2 (μxc k))
    (hxc_mean : ∀ k, ∫ w : ℂ, w ∂μxc k = 0) (hxc_var : ∀ k, ∫ w : ℂ, ‖w‖ ^ 2 ∂μxc k = 1)
    (hxr_mem : ∀ m l, MemLp (id : ℂ → ℂ) 2 (μxr m l))
    (hxr_mean : ∀ m l, ∫ w : ℂ, w ∂μxr m l = 0)
    (hxr_var : ∀ m l, ∫ w : ℂ, ‖w‖ ^ 2 ∂μxr m l = 1) (m : Fin M) :
    let P := downlinkSignalMeasure M K L τt N μxc μxr
    let γ := fun m' k ↦ mmseGain (τt : ℝ) ρt (β m' k)
    a m * (∫ z : DownlinkSignalSpace M K L τt N,
        ∑ n : Fin N, ‖txComVec ρ ρt β Φ S W ηc z.1 z.2.1 m n‖ ^ 2 ∂P) +
      (1 - a m) * (∫ z : DownlinkSignalSpace M K L τt N,
        ∑ n : Fin N, ‖txSenVec ρ d lam θ ηs z.2.2.1 m n‖ ^ 2 ∂P) =
      ρ * (a m * cAPPowerSum S W N ηc γ m + (1 - a m) * ((N : ℝ) * sAPPowerSum ηs m)) := by
  dsimp only
  rw [integral_normSq_txComVec ρ ρt β hΦ hP hN ηc μxc μxr hτ hρt hρ hβ hηc
      hxc_mem hxc_mean hxc_var m,
    integral_normSq_txSenVec ρ d lam θ ηs μxc μxr hρ hηs hxr_mem hxr_mean hxr_var m]
  ring

/-- `IsPowerFeasible` implies Eq. `(11)` (`eq:powerconst`) at every AP when `a m ∈ {0, 1}`. -/
theorem isPowerFeasible_imp_eq11 {M K L τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1)
    {S W : Fin M → Finset (Fin K)} (hP : IsUEPartition S W) (hN : ∀ m, (S m).card < N)
    (d lam : ℝ) (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ)
    (ηs : Fin M → Fin L → ℝ) (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ)
    [∀ k, IsProbabilityMeasure (μxc k)] [∀ m l, IsProbabilityMeasure (μxr m l)]
    (hτ : 0 < τt) (hρt : 0 < ρt) (hρ : 0 ≤ ρ) (hβ : ∀ m k, 0 < β m k)
    (ha : ∀ m, a m = 0 ∨ a m = 1) (hηc : ∀ m k, 0 ≤ ηc m k) (hηs : ∀ m l, 0 ≤ ηs m l)
    (hxc_mem : ∀ k, MemLp (id : ℂ → ℂ) 2 (μxc k))
    (hxc_mean : ∀ k, ∫ w : ℂ, w ∂μxc k = 0) (hxc_var : ∀ k, ∫ w : ℂ, ‖w‖ ^ 2 ∂μxc k = 1)
    (hxr_mem : ∀ m l, MemLp (id : ℂ → ℂ) 2 (μxr m l))
    (hxr_mean : ∀ m l, ∫ w : ℂ, w ∂μxr m l = 0)
    (hxr_var : ∀ m l, ∫ w : ℂ, ‖w‖ ^ 2 ∂μxr m l = 1)
    (hfeas : IsPowerFeasible S W N (fun m' k ↦ mmseGain (τt : ℝ) ρt (β m' k)) a ηc ηs) :
    let P := downlinkSignalMeasure M K L τt N μxc μxr
    ∀ m : Fin M,
      a m * (∫ z : DownlinkSignalSpace M K L τt N,
          ∑ n : Fin N, ‖txComVec ρ ρt β Φ S W ηc z.1 z.2.1 m n‖ ^ 2 ∂P) +
        (1 - a m) * (∫ z : DownlinkSignalSpace M K L τt N,
          ∑ n : Fin N, ‖txSenVec ρ d lam θ ηs z.2.2.1 m n‖ ^ 2 ∂P) ≤ ρ := by
  intro P m; obtain ⟨hc_le, hs_le⟩ := isPowerFeasible_iff.mp hfeas
  rw [perAP_power_constraint_identity ρ ρt β hΦ hP hN d lam θ a ηc ηs μxc μxr hτ hρt hρ hβ hηc
    hηs hxc_mem hxc_mean hxc_var hxr_mem hxr_mean hxr_var m]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (hN m))
  have hunit : a m * cAPPowerSum S W N ηc (fun m' k ↦ mmseGain (τt : ℝ) ρt (β m' k)) m +
      (1 - a m) * ((N : ℝ) * sAPPowerSum ηs m) ≤ 1 := by
    rcases ha m with hm0 | hm1
    · rw [hm0, zero_mul, zero_add, sub_zero, one_mul]
      have hs := hs_le m; rw [hm0, sub_zero] at hs; exact (le_div_iff₀' hNpos).mp hs
    · rw [hm1, sub_self, zero_mul, add_zero, one_mul]; simpa [hm1] using hc_le m
  calc ρ * (a m * cAPPowerSum S W N ηc (fun m' k ↦ mmseGain (τt : ℝ) ρt (β m' k)) m +
        (1 - a m) * ((N : ℝ) * sAPPowerSum ηs m)) ≤ ρ * 1 := mul_le_mul_of_nonneg_left hunit hρ
    _ = ρ := mul_one ρ

/-- Exact equivalence between Eq. `(11)` (`eq:powerconst`) and `IsPowerFeasible`
(`Eqs. (39c)–(39d)`, equivalent to Eq. `(38)` via `cAPPowerSum_eq_strong_add_weak`) when
`0 < ρ`, `a m ∈ {0, 1}`, and inactive-mode power coefficients vanish. -/
theorem eq11_iff_isPowerFeasible {M K L τt N : ℕ} (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1)
    {S W : Fin M → Finset (Fin K)} (hP : IsUEPartition S W) (hN : ∀ m, (S m).card < N)
    (d lam : ℝ) (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ)
    (ηs : Fin M → Fin L → ℝ) (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ)
    [∀ k, IsProbabilityMeasure (μxc k)] [∀ m l, IsProbabilityMeasure (μxr m l)]
    (hτ : 0 < τt) (hρt : 0 < ρt) (hρ : 0 < ρ) (hβ : ∀ m k, 0 < β m k)
    (ha : ∀ m, a m = 0 ∨ a m = 1) (hηc : ∀ m k, 0 ≤ ηc m k) (hηs : ∀ m l, 0 ≤ ηs m l)
    (hzero : (∀ m k, a m = 0 → ηc m k = 0) ∧ (∀ m l, a m = 1 → ηs m l = 0))
    (hxc_mem : ∀ k, MemLp (id : ℂ → ℂ) 2 (μxc k))
    (hxc_mean : ∀ k, ∫ w : ℂ, w ∂μxc k = 0) (hxc_var : ∀ k, ∫ w : ℂ, ‖w‖ ^ 2 ∂μxc k = 1)
    (hxr_mem : ∀ m l, MemLp (id : ℂ → ℂ) 2 (μxr m l))
    (hxr_mean : ∀ m l, ∫ w : ℂ, w ∂μxr m l = 0)
    (hxr_var : ∀ m l, ∫ w : ℂ, ‖w‖ ^ 2 ∂μxr m l = 1) :
    let P := downlinkSignalMeasure M K L τt N μxc μxr
    (∀ m : Fin M,
      a m * (∫ z : DownlinkSignalSpace M K L τt N,
          ∑ n : Fin N, ‖txComVec ρ ρt β Φ S W ηc z.1 z.2.1 m n‖ ^ 2 ∂P) +
        (1 - a m) * (∫ z : DownlinkSignalSpace M K L τt N,
          ∑ n : Fin N, ‖txSenVec ρ d lam θ ηs z.2.2.1 m n‖ ^ 2 ∂P) ≤ ρ) ↔
      IsPowerFeasible S W N (fun m' k ↦ mmseGain (τt : ℝ) ρt (β m' k)) a ηc ηs := by
  intro P; constructor
  · intro heq11; rw [isPowerFeasible_iff]
    have hpow (m : Fin M) :
        a m * cAPPowerSum S W N ηc (fun m' k ↦ mmseGain (τt : ℝ) ρt (β m' k)) m +
          (1 - a m) * ((N : ℝ) * sAPPowerSum ηs m) ≤ 1 := by
      have hm := heq11 m
      rw [perAP_power_constraint_identity ρ ρt β hΦ hP hN d lam θ a ηc ηs μxc μxr hτ hρt hρ.le
        hβ hηc hηs hxc_mem hxc_mean hxc_var hxr_mem hxr_mean hxr_var m] at hm
      exact le_of_mul_le_mul_left (by simpa only [mul_one] using hm) hρ
    refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
    · rcases ha m with hm0 | hm1
      · rw [cAPPowerSum_def, hm0]; simp_rw [hzero.1 m _ hm0, zero_mul]; simp
      · simpa [hm1] using hpow m
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (hN m))
      rcases ha m with hm0 | hm1
      · have hs := hpow m; rw [hm0, zero_mul, zero_add, sub_zero, one_mul] at hs
        rw [hm0, sub_zero]; exact (le_div_iff₀' hNpos).mpr hs
      · rw [sAPPowerSum_def, hm1, sub_self, zero_div]; simp_rw [hzero.2 m _ hm1]; simp
  · exact isPowerFeasible_imp_eq11 ρ ρt β hΦ hP hN d lam θ a ηc ηs μxc μxr hτ hρt hρ.le hβ ha
      hηc hηs hxc_mem hxc_mean hxc_var hxr_mem hxr_mean hxr_var

end Papers.arxiv_2404_17263
