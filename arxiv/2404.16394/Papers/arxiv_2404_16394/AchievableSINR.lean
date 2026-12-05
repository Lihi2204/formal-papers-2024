module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Pandelis
   Kourtessis, Symeon Chatzinotas, "STAR-RIS-Assisted Communication Radar Coexistence: Analysis
   and Optimization", arXiv:2404.16394 (v1), https://arxiv.org/abs/2404.16394. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_16394.RadarSINR
public import Papers.arxiv_2404_16394.StarRisProjections

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Achievable Downlink SINRs, Remark 1 Phase Shaping, and ES vs. MS Dominance

Formalization of MRT power normalizations, Theorem 2 (`\label{Theorem2}`, `\label{SINR4}`,
Appendix B `\label{Theor2}`) in both the Gaussian-equivalent effective-channel model and the exact
cascaded-Rayleigh model, Remark 1 (`L271–272`) on spatial-correlation phase shaping, and ES vs. MS
protocol dominance (`L128`) of Papazafeiropoulos, Kourtessis, and Chatzinotas
(`arXiv:2404.16394v1`).

## Main declarations

- `inv_sum_integral_vecNormSq_gauss_eq_normFactor`,
  `div_sum_integral_vecNormSq_gauss_eq_budgetNormFactor`: Gaussian-equivalent MRT normalizations.
- `theorem2_commSINR_gauss`, `theorem2_commSINR_cascaded`: Gaussian-equivalent and exact
  cascaded-Rayleigh closed-form UE downlink SINRs.
- `remark1_risQuadTrace_one_phase_invariant`, `remark1_sumSE_one_phase_invariant`,
  `remark1_exists_sincRisCorrMatrix_phase_sensitive`: Remark 1 spatial correlation phase shaping.
- `sumSE_energySplitting_bddAbove`, `sSup_sumSE_modeSwitching_le_energySplitting`,
  `exists_sumSE_modeSwitching_lt_energySplitting`: ES vs. MS protocol dominance (`L128`).

## Source correspondence

- Section II.A (`L128`): MS vs. ES achievable sum-SE dominance (`sSup` and strict separation).
- Section III (`\label{PerformanceAnalysis}`): Theorem 2 (`\label{Theorem2}`, `\label{SINR4}`),
  and Remark 1 (`L271–272`).
- Appendix B (`\label{Theor2}`): full variance, inter-user, and fourth-moment proofs.
-/

public section

namespace Papers.arxiv_2404_16394

open MeasureTheory ProbabilityTheory Matrix TauCeti.Probability
open scoped Matrix ComplexOrder MatrixOrder BigOperators ENNReal

noncomputable section

/-! ### 1. Gaussian-Equivalent Normalizations and Helpers -/

/-- Under `gaussChannelMeasure`, MRT inverse total-power normalization equals `normFactor Rbsi`. -/
theorem inv_sum_integral_vecNormSq_gauss_eq_normFactor {M N Q K : ℕ}
    (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ) (Rrsk : Matrix (Fin Q) (Fin Q) ℂ)
    (hRbsi : ∀ i, (Rbsi i).PosSemidef) :
    (∑ i : Fin K, ∫ ω, vecNormSq (ω.2.2.2.1 i) ∂gaussChannelMeasure N Rbsi Rrsk)⁻¹ =
      normFactor Rbsi := by
  rw [normFactor_def]; congr 1; exact Finset.sum_congr rfl fun i _ ↦
    integral_vecNormSq_properComplexGaussian (hasLaw_gaussChannel_f_coord N Rbsi Rrsk i) (hRbsi i)

/-- Under `gaussChannelMeasure`, equal-power budget normalization equals `budgetNormFactor`. -/
theorem div_sum_integral_vecNormSq_gauss_eq_budgetNormFactor {M N Q K : ℕ}
    (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ) (Rrsk : Matrix (Fin Q) (Fin Q) ℂ)
    (hRbsi : ∀ i, (Rbsi i).PosSemidef) :
    (K : ℝ) / (∑ i : Fin K, ∫ ω, vecNormSq (ω.2.2.2.1 i) ∂gaussChannelMeasure N Rbsi Rrsk) =
      budgetNormFactor Rbsi := by
  rw [budgetNormFactor_def]; congr 1; exact Finset.sum_congr rfl fun i _ ↦
    integral_vecNormSq_properComplexGaussian (hasLaw_gaussChannel_f_coord N Rbsi Rrsk i) (hRbsi i)

private lemma hasLaw_id_fn {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    HasLaw (fun x ↦ x) μ μ := ⟨aemeasurable_id, Measure.map_id⟩

private lemma ofReal_re_trace_self_loc {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) : ((A.trace).re : ℂ) = A.trace := by
  simpa only [one_mul] using ofReal_re_trace_mul_of_posSemidef Matrix.PosSemidef.one hA

private lemma allMomentsLpMat_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n : ℕ}
    {A B : Ω → Matrix (Fin m) (Fin n) ℂ} (hA : AllMomentsLpMat P A) (hB : AllMomentsLpMat P B) :
    AllMomentsLpMat P (fun ω ↦ A ω + B ω) :=
  (allMomentsLpMat_iff P _).mpr fun i j ↦
    ((allMomentsLpMat_iff P A).mp hA i j).add ((allMomentsLpMat_iff P B).mp hB i j)

private lemma hasLaw_gaussChannel_f_pair {M Q K : ℕ} (N : ℕ)
    (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ) (Rrsk : Matrix (Fin Q) (Fin Q) ℂ)
    {k i : Fin K} (hki : i ≠ k) :
    HasLaw (fun ω : GaussChannelSample M N Q K ↦ (ω.2.2.2.1 k, ω.2.2.2.1 i))
      ((properComplexGaussianMeasure 0 (Rbsi k)).prod (properComplexGaussianMeasure 0 (Rbsi i)))
      (gaussChannelMeasure N Rbsi Rrsk) := by
  let Pπ := Measure.pi fun j ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) (Rbsi j)
  have hpi : HasLaw (fun f : Fin K → Fin M → ℂ ↦ (f k, f i))
      ((properComplexGaussianMeasure 0 (Rbsi k)).prod (properComplexGaussianMeasure 0 (Rbsi i)))
      Pπ := by
    have hind : IndepFun (fun f : Fin K → Fin M → ℂ ↦ f k) (fun f ↦ f i) Pπ :=
      (iIndepFun_pi (X := fun _ (x : Fin M → ℂ) ↦ x) (fun _ ↦ aemeasurable_id)).indepFun hki.symm
    have hmk : Measurable (fun f : Fin K → Fin M → ℂ ↦ f k) := measurable_pi_apply k
    have hmi : Measurable (fun f : Fin K → Fin M → ℂ ↦ f i) := measurable_pi_apply i
    refine ⟨(hmk.prodMk hmi).aemeasurable,
      (indepFun_iff_map_prod_eq_prod_map_map hmk.aemeasurable hmi.aemeasurable).mp hind |>.trans
        ?_⟩
    rw [(measurePreserving_eval (fun j ↦ properComplexGaussianMeasure 0 (Rbsi j)) k).map_eq,
      (measurePreserving_eval (fun j ↦ properComplexGaussianMeasure 0 (Rbsi j)) i).map_eq]
  exact hpi.comp (hasLaw_gaussChannel_f N Rbsi Rrsk)

/-! ### 2. Theorem 2 (`\label{Theorem2}`, `\label{SINR4}`, Appendix B) -/

/-- **Theorem 2 (`\label{Theorem2}`, Gaussian-equivalent model)**: exact closed-form downlink
communication SINR under `gaussChannelMeasure N Rbsi Rrsk`. -/
theorem theorem2_commSINR_gauss {M N Q K Z : ℕ}
    (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ) (Rrsk : Matrix (Fin Q) (Fin Q) ℂ)
    (hRbsi : ∀ i, (Rbsi i).PosSemidef) (hRrsk : Rrsk.PosSemidef)
    (uBar : Fin Z → Fin Q → ℂ) (lamBar ρ σcSq : ℝ) (L : ℕ) (k : Fin K) :
    stochCommSINR (gaussChannelMeasure N Rbsi Rrsk) k (fun ω ↦ ω.2.2.2.1 k)
      (fun i ω ↦ ω.2.2.2.1 i) (fun ω ↦ ω.2.2.2.2) uBar lamBar ρ σcSq L =
      commSINRGauss Rbsi Rrsk uBar lamBar ρ σcSq L k := by
  let P := gaussChannelMeasure N Rbsi Rrsk
  have hm_k := hasLaw_gaussChannel_f_coord (M := M) (Q := Q) N Rbsi Rrsk k
  have hnum : ‖∫ ω : GaussChannelSample M N Q K, star (ω.2.2.2.1 k) ⬝ᵥ ω.2.2.2.1 k ∂P‖ ^ 2 =
      sigPower (Rbsi k) := by
    have h1 := hm_k.integral_star_dotProduct_mulVec_properComplexGaussianMeasure (hRbsi k)
      (1 : Matrix (Fin M) (Fin M) ℂ)
    simp only [Matrix.one_mulVec, Matrix.one_mul] at h1
    rw [← ofReal_re_trace_self_loc (hRbsi k)] at h1
    dsimp only [P]
    rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs, sigPower_def]
  have hvar : ∫ ω : GaussChannelSample M N Q K,
      ‖star (ω.2.2.2.1 k) ⬝ᵥ ω.2.2.2.1 k -
        (∫ ω', star (ω'.2.2.2.1 k) ⬝ᵥ ω'.2.2.2.1 k ∂P)‖ ^ 2 ∂P =
      ((Rbsi k * Rbsi k).trace).re :=
    integral_self_inner_var_properComplexGaussian hm_k (hRbsi k)
  have hinter (i : Fin K) (hi : i ∈ Finset.univ.erase k) :
      ∫ ω : GaussChannelSample M N Q K, ‖star (ω.2.2.2.1 k) ⬝ᵥ ω.2.2.2.1 i‖ ^ 2 ∂P =
        ((Rbsi k * Rbsi i).trace).re := by
    have hki : i ≠ k := Finset.ne_of_mem_erase hi
    let Qk := properComplexGaussianMeasure (0 : Fin M → ℂ) (Rbsi k)
    let Qi := properComplexGaussianMeasure (0 : Fin M → ℂ) (Rbsi i)
    let Ppair := Qk.prod Qi
    have hpair := hasLaw_gaussChannel_f_pair N Rbsi Rrsk hki
    have hφ_int : Integrable (fun p : (Fin M → ℂ) × (Fin M → ℂ) ↦ ‖star p.1 ⬝ᵥ p.2‖ ^ 2) Ppair := by
      have hp1 : AllMomentsLpVec Ppair Prod.fst := (allMomentsLpVec_iff Ppair Prod.fst).mpr fun m ↦
        allMomentsLp_coord (MeasurePreserving.hasLaw (P := Ppair) measurePreserving_fst) m
      have hp2 : AllMomentsLpVec Ppair Prod.snd := (allMomentsLpVec_iff Ppair Prod.snd).mpr fun m ↦
        allMomentsLp_coord (MeasurePreserving.hasLaw (P := Ppair) measurePreserving_snd) m
      exact (hp1.star_dotProduct hp2).integrable_norm_sq
    rw [show (fun ω : GaussChannelSample M N Q K ↦ ‖star (ω.2.2.2.1 k) ⬝ᵥ ω.2.2.2.1 i‖ ^ 2) =
        (fun p : (Fin M → ℂ) × (Fin M → ℂ) ↦ ‖star p.1 ⬝ᵥ p.2‖ ^ 2) ∘
          fun ω ↦ (ω.2.2.2.1 k, ω.2.2.2.1 i) from rfl,
      hpair.integral_comp hφ_int.aestronglyMeasurable, integral_prod_symm _ hφ_int]
    simp_rw [integral_norm_sq_star_dotProduct_properComplexGaussian (hasLaw_id_fn Qk) (hRbsi k)]
    have hLawI := hasLaw_id_fn Qi
    have hint := hLawI.integrable_star_dotProduct_mulVec_properComplexGaussianMeasure (Rbsi k)
    have hre := congrArg Complex.re
      (hLawI.integral_star_dotProduct_mulVec_properComplexGaussianMeasure (hRbsi i) (Rbsi k))
    rw [← RCLike.re_eq_complex_re, ← integral_re hint, RCLike.re_eq_complex_re] at hre
    exact hre
  have hrad (z : Fin Z) :
      ∫ ω : GaussChannelSample M N Q K, ‖star ω.2.2.2.2 ⬝ᵥ uBar z‖ ^ 2 ∂P =
        (star (uBar z) ⬝ᵥ (Rrsk *ᵥ uBar z)).re :=
    integral_norm_sq_star_dotProduct_properComplexGaussian
      (hasLaw_gaussChannel_hRSk N Rbsi Rrsk) hRrsk (uBar z)
  rw [stochCommSINR_def, commSINRGauss_def, interfPowerGauss_def, radarInterfTerm_def, hnum, hvar,
    Finset.sum_congr rfl hinter, Finset.sum_congr rfl fun z _ ↦ hrad z]

private lemma allMomentsLpMat_condCovBSk {M N K : ℕ} (βBk : Fin K → ℝ) (βBS : ℝ) (βSk : Fin K → ℝ)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) (Rris : Matrix (Fin N) (Fin N) ℂ)
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (k : Fin K) :
    AllMomentsLpMat (properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) 1)
      (condCovBSk βBk βBS βSk Rbs Rris Φ w k) := by
  let PZ := properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) 1
  have heq : condCovBSk βBk βBS βSk Rbs Rris Φ w k = fun Z ↦ (βBk k : ℂ) • Rbs +
      (βSk k : ℂ) • (corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ Z (a, b)) Rris *
        (Φ (w k) * Rris * (Φ (w k))ᴴ) *
        (corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ Z (a, b)) Rris)ᴴ) := by
    ext Z; simp only [condCovBSk_def, condG_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [heq]
  have hH := allMomentsLpMat_corrRayleigh (hasLaw_id_fn PZ) βBS Rbs Rris
  exact allMomentsLpMat_add ((allMomentsLpMat_const Rbs).const_smul _)
    (((hH.mul (allMomentsLpMat_const _)).mul hH.conjTranspose).const_smul _)

private lemma condCovBSk_self_moments {M N K : ℕ} {βBk : Fin K → ℝ} {βBS : ℝ} {βSk : Fin K → ℝ}
    (hBk : ∀ i, 0 ≤ βBk i) (hBS : 0 ≤ βBS) (hSk : ∀ i, 0 ≤ βSk i)
    {Rbs : Matrix (Fin M) (Fin M) ℂ} (hRbs : Rbs.PosSemidef)
    {Rris : Matrix (Fin N) (Fin N) ℂ} (hRris : Rris.PosSemidef)
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (k : Fin K) :
    let PZ := properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) 1
    let Rbsik := covBSk (βBk k) (βBS * βSk k) Rbs Rris (Φ (w k))
    let Mk := Rris * Φ (w k) * Rris * (Φ (w k))ᴴ
    ∫ Z : Fin M × Fin N → ℂ, (((condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace).re ^ 2 +
        ((condCovBSk βBk βBS βSk Rbs Rris Φ w k Z *
          condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace).re) ∂PZ =
      ((Rbsik * Rbsik).trace).re + ((Rbsik.trace).re) ^ 2 +
        (βBS * βSk k) ^ 2 * (((Rbs * Rbs).trace).re + ((Rbs.trace).re) ^ 2) *
          ((Mk * Mk).trace).re := by
  intro PZ Rbsik Mk
  let Mk' := Φ (w k) * Rris * (Φ (w k))ᴴ
  have hMk' : Mk'.PosSemidef := hRris.mul_mul_conjTranspose_same (Φ (w k))
  let H (Z : Fin M × Fin N → ℂ) :=
    corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ Z (a, b)) Rris
  let S (Z : Fin M × Fin N → ℂ) := H Z * Mk' * (H Z)ᴴ
  have hLawZ : HasLaw (fun Z : Fin M × Fin N → ℂ ↦ Z) PZ PZ := hasLaw_id_fn PZ
  have hH : AllMomentsLpMat PZ H := allMomentsLpMat_corrRayleigh hLawZ βBS Rbs Rris
  have hS : AllMomentsLpMat PZ S := (hH.mul (allMomentsLpMat_const Mk')).mul hH.conjTranspose
  have hc_eq (Z : Fin M × Fin N → ℂ) :
      (((condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace).re ^ 2 +
        ((condCovBSk βBk βBS βSk Rbs Rris Φ w k Z *
          condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace).re) =
        (((condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace ^ 2 +
          (condCovBSk βBk βBS βSk Rbs Rris Φ w k Z *
            condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace)).re := by
    have hpsd := posSemidef_condCovBSk βBS Φ w k (hBk k) (hSk k) hRbs hRris Z
    have h1 : (condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace =
        (((condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace).re : ℂ) :=
      (ofReal_re_trace_self_loc hpsd).symm
    have h2 : (condCovBSk βBk βBS βSk Rbs Rris Φ w k Z *
          condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace =
        (((condCovBSk βBk βBS βSk Rbs Rris Φ w k Z *
          condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace).re : ℂ) :=
      (ofReal_re_trace_mul_of_posSemidef hpsd hpsd).symm
    conv_rhs => rw [h1, h2]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_add, Complex.ofReal_re]
  have hC : AllMomentsLpMat PZ (condCovBSk βBk βBS βSk Rbs Rris Φ w k) :=
    allMomentsLpMat_condCovBSk βBk βBS βSk Rbs Rris Φ w k
  have hintC : Integrable (fun Z ↦ (condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace ^ 2 +
      (condCovBSk βBk βBS βSk Rbs Rris Φ w k Z *
        condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace) PZ :=
    ((hC.trace.mul hC.trace).add (hC.mul hC).trace).integrable.congr
      (Filter.Eventually.of_forall fun Z ↦ by simp only [sq])
  simp_rw [hc_eq]
  rw [show (∫ Z, ((condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace ^ 2 +
        (condCovBSk βBk βBS βSk Rbs Rris Φ w k Z *
          condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace).re ∂PZ) =
      (∫ Z, (condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace ^ 2 +
        (condCovBSk βBk βBS βSk Rbs Rris Φ w k Z *
          condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace ∂PZ).re from
      by simpa only [RCLike.re_eq_complex_re] using integral_re hintC]
  let F0 : (Fin M × Fin N → ℂ) → ℂ := fun _ ↦ (βBk k : ℂ) ^ 2 * (Rbs.trace ^ 2 + (Rbs * Rbs).trace)
  let F1 (Z : Fin M × Fin N → ℂ) : ℂ :=
    (2 * (βBk k : ℂ) * (βSk k : ℂ) * Rbs.trace) * ((1 * S Z).trace)
  let F2 (Z : Fin M × Fin N → ℂ) : ℂ := (2 * (βBk k : ℂ) * (βSk k : ℂ)) * ((Rbs * S Z).trace)
  let F3 (Z : Fin M × Fin N → ℂ) : ℂ := (βSk k : ℂ) ^ 2 * ((S Z).trace ^ 2)
  let F4 (Z : Fin M × Fin N → ℂ) : ℂ := (βSk k : ℂ) ^ 2 * ((S Z * S Z).trace)
  have hexp (Z : Fin M × Fin N → ℂ) :
      (condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace ^ 2 +
        (condCovBSk βBk βBS βSk Rbs Rris Φ w k Z *
          condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace =
        F0 Z + F1 Z + F2 Z + F3 Z + F4 Z := by
    have hsplit : condCovBSk βBk βBS βSk Rbs Rris Φ w k Z =
        (βBk k : ℂ) • Rbs + (βSk k : ℂ) • S Z := by
      simp only [condCovBSk_def, condG_def, S, H, Mk', Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hsplit, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [F0, F1, F2, F3, F4, Matrix.trace_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm (S Z) Rbs, Matrix.one_mul]
    ring
  have hI0 : Integrable F0 PZ := integrable_const _
  have hI1 : Integrable F1 PZ := ((allMomentsLpMat_const 1).mul hS).trace.integrable.const_mul _
  have hI2 : Integrable F2 PZ := ((allMomentsLpMat_const Rbs).mul hS).trace.integrable.const_mul _
  have hI3 : Integrable F3 PZ :=
    ((hS.trace.mul hS.trace).integrable.congr
      (Filter.Eventually.of_forall fun Z ↦ by simp only [sq])).const_mul _
  have hI4 : Integrable F4 PZ := (hS.mul hS).trace.integrable.const_mul _
  have hI01 : Integrable (fun Z ↦ F0 Z + F1 Z) PZ := hI0.fun_add hI1
  have hI012 : Integrable (fun Z ↦ F0 Z + F1 Z + F2 Z) PZ := hI01.fun_add hI2
  have hI0123 : Integrable (fun Z ↦ F0 Z + F1 Z + F2 Z + F3 Z) PZ := hI012.fun_add hI3
  have hval : ∫ Z, (condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace ^ 2 +
      (condCovBSk βBk βBS βSk Rbs Rris Φ w k Z *
        condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace ∂PZ =
      ((βBk k : ℂ) ^ 2 * (Rbs.trace ^ 2 + (Rbs * Rbs).trace)) +
      (2 * (βBk k : ℂ) * (βSk k : ℂ) * Rbs.trace) *
        ((βBS : ℂ) * (1 * Rbs).trace * (Rris * Mk').trace) +
      (2 * (βBk k : ℂ) * (βSk k : ℂ)) * ((βBS : ℂ) * (Rbs * Rbs).trace * (Rris * Mk').trace) +
      (βSk k : ℂ) ^ 2 * ((βBS : ℂ) ^ 2 * (Rbs.trace ^ 2 * (Rris * Mk').trace ^ 2 +
        (Rbs * Rbs).trace * ((Rris * Mk') * (Rris * Mk')).trace)) +
      (βSk k : ℂ) ^ 2 * (((βBS * βBS : ℝ) : ℂ) * ((Rbs * Rbs).trace * (Rris * Mk').trace *
        (Rris * Mk').trace + Rbs.trace * Rbs.trace * ((Rris * Mk') * (Rris * Mk')).trace)) := by
    simp_rw [hexp]
    rw [integral_add hI0123 hI4, integral_add hI012 hI3, integral_add hI01 hI2,
      integral_add hI0 hI1]
    dsimp only [F0, F1, F2, F3, F4]
    rw [integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_trace_mul_corrRayleighMatrix_sandwich hLawZ hBS hRbs hRris 1 Mk',
      integral_trace_mul_corrRayleighMatrix_sandwich hLawZ hBS hRbs hRris Rbs Mk',
      integral_mul_trace_corrRayleighMatrix_sandwich hLawZ hBS hRbs hRris Mk',
      integral_trace_sandwich_mul_sandwich_corrRayleighMatrix hLawZ hBS hBS hRbs hRris Mk' Mk']
  have hRbsik_eq : (Rbsik * Rbsik).trace.re =
      (βBk k + βBS * βSk k * risQuadTrace Rris (Φ (w k))) ^ 2 * ((Rbs * Rbs).trace).re := by
    simp only [Rbsik, covBSk_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    conv_lhs => rw [← ofReal_re_trace_mul_of_posSemidef hRbs hRbs]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hRbsik_tr : Rbsik.trace.re =
      (βBk k + βBS * βSk k * risQuadTrace Rris (Φ (w k))) * Rbs.trace.re := by
    simp only [Rbsik, covBSk_def, Matrix.trace_smul, smul_eq_mul]
    conv_lhs => rw [← ofReal_re_trace_self_loc hRbs]
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  conv_lhs =>
    rw [hval, Matrix.one_mul,
      ← ofReal_re_trace_self_loc hRbs, ← ofReal_re_trace_mul_of_posSemidef hRbs hRbs,
      ← ofReal_re_trace_mul_of_posSemidef hRris hMk',
      ← ofReal_re_trace_sandwich_prod hRris hMk' hMk',
      show (Rris * Mk').trace.re = risQuadTrace Rris (Φ (w k)) by
        rw [risQuadTrace_def]; simp only [Mk', Matrix.mul_assoc],
      show Rris * Mk' = Mk by simp only [Mk, Mk', Matrix.mul_assoc],
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
  conv_rhs => rw [hRbsik_eq, hRbsik_tr]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_pow, Complex.ofReal_re]
  ring

private lemma theorem2_cascaded_self_var {M N Q K : ℕ} {βBk : Fin K → ℝ} {βBS : ℝ}
    {βSk : Fin K → ℝ} (hBk : ∀ i, 0 ≤ βBk i) (hBS : 0 ≤ βBS) (hSk : ∀ i, 0 ≤ βSk i)
    {Rbs : Matrix (Fin M) (Fin M) ℂ} (hRbs : Rbs.PosSemidef)
    {Rris : Matrix (Fin N) (Fin N) ℂ} (hRris : Rris.PosSemidef)
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (k : Fin K) :
    let P := fastFadingMeasure M N Q K
    let f := fastFadingEffBS (M := M) (N := N) (Q := Q) (K := K) βBk βBS βSk Rbs Rris Φ w k
    let Rbsik := covBSk (βBk k) (βBS * βSk k) Rbs Rris (Φ (w k))
    let Mk := Rris * Φ (w k) * Rris * (Φ (w k))ᴴ
    ∫ ω, ‖star (f ω) ⬝ᵥ f ω - (∫ ω', star (f ω') ⬝ᵥ f ω' ∂P)‖ ^ 2 ∂P =
      ((Rbsik * Rbsik).trace).re +
        (βBS * βSk k) ^ 2 * (((Rbs * Rbs).trace).re + ((Rbs.trace).re) ^ 2) *
          ((Mk * Mk).trace).re := by
  intro P f Rbsik Mk
  let PZ := properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) 1
  let P23 := (properComplexGaussianMeasure (0 : Fin K × Fin M → ℂ) 1).prod
    (properComplexGaussianMeasure (0 : Fin K × Fin N → ℂ) 1)
  have : IsProbabilityMeasure P23 := Measure.prod.instIsProbabilityMeasure _ _
  have : SFinite P23 := inferInstance
  let μR : ℝ := ((Rbsik.trace).re)
  have hmean : ∫ ω', star (f ω') ⬝ᵥ f ω' ∂P = (μR : ℂ) := by
    have hvec : (fun ω' ↦ star (f ω') ⬝ᵥ f ω') = fun ω' ↦ (vecNormSq (f ω') : ℂ) :=
      funext fun ω' ↦ (ofReal_vecNormSq (f ω')).symm
    have hint_norm : Integrable (fun ω' ↦ vecNormSq (f ω')) P := by
      simpa only [vecNormSq_def] using integrable_finsetSum _ fun m _ ↦
        ((allMomentsLpVec_iff P f).mp (allMomentsLpVec_fastFadingEffBS (Q := Q)
          βBk βBS βSk Rbs Rris Φ w k) m).integrable_norm_sq
    rw [hvec, show (fun ω' ↦ (vecNormSq (f ω') : ℂ)) = fun ω' ↦ Complex.ofRealCLM (vecNormSq (f ω'))
        from rfl, Complex.ofRealCLM.integral_comp_comm hint_norm, Complex.ofRealCLM_apply,
      integral_vecNormSq_fastFadingEffBS Φ w k (hBk k) hBS (hSk k) hRbs hRris]
  let g (Z : Fin M × Fin N → ℂ) (p : (Fin K × Fin M → ℂ) × (Fin K × Fin N → ℂ)) : Fin M → ℂ :=
    effBSCond βBk βBS βSk Rbs Rris Φ w k Z (fun m ↦ p.1 (k, m), fun n ↦ p.2 (k, n))
  let ψ (q : (Fin M × Fin N → ℂ) × (Fin K × Fin M → ℂ) × (Fin K × Fin N → ℂ)) : ℝ :=
    (vecNormSq (g q.1 q.2) - μR) ^ 2
  have hψ_int : Integrable ψ (PZ.prod P23) := by
    have hm123 := allMomentsLpVec_effBSCond_prod βBk βBS βSk Rbs Rris Φ w k
    have hptq (q : (Fin M × Fin N → ℂ) × (Fin K × Fin M → ℂ) × (Fin K × Fin N → ℂ)) :
        ‖star (g q.1 q.2) ⬝ᵥ g q.1 q.2 + (-μR : ℂ)‖ ^ 2 = ψ q := by
      have h1 : star (g q.1 q.2) ⬝ᵥ g q.1 q.2 = (vecNormSq (g q.1 q.2) : ℂ) :=
        (ofReal_vecNormSq (g q.1 q.2)).symm
      rw [h1, show (vecNormSq (g q.1 q.2) : ℂ) + (-μR : ℂ) = ((vecNormSq (g q.1 q.2) - μR : ℝ) : ℂ)
        by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact ((hm123.star_dotProduct hm123).add
      (allMomentsLp_const (-μR : ℂ))).integrable_norm_sq.congr
      (Filter.Eventually.of_forall hptq)
  have hpt (ω : FastFadingSample M N Q K) : ‖star (f ω) ⬝ᵥ f ω - (μR : ℂ)‖ ^ 2 =
      (ψ ∘ fun ω ↦ (ω.1, (ω.2.1, ω.2.2.1))) ω := by
    have hve : star (f ω) ⬝ᵥ f ω = (vecNormSq (f ω) : ℂ) := (ofReal_vecNormSq (f ω)).symm
    rw [hve, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [Function.comp_def, ψ, g, effBSCond_def, condG_def, f, fastFadingEffBS_def,
      effChannelBS_def, fastFadingHBS_def]
  rw [hmean, funext hpt, (hasLaw_proj123 M N Q K).integral_comp hψ_int.aestronglyMeasurable,
    integral_prod _ hψ_int]
  have hin (Z : Fin M × Fin N → ℂ) : ∫ p, ψ (Z, p) ∂P23 =
      ((condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace).re ^ 2 +
        ((condCovBSk βBk βBS βSk Rbs Rris Φ w k Z *
          condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace).re -
        2 * μR * ((condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace).re + μR ^ 2 := by
    have hLawg : HasLaw (g Z)
        (properComplexGaussianMeasure 0 (condCovBSk βBk βBS βSk Rbs Rris Φ w k Z)) P23 :=
      (hasLaw_effBSCond βBS Φ w k (hBk k) (hSk k) hRbs hRris Z).comp (hasLaw_slice1_BS k)
    have hC := posSemidef_condCovBSk βBS Φ w k (hBk k) (hSk k) hRbs hRris Z
    have hint1 : Integrable (fun p ↦ vecNormSq (g Z p)) P23 := by
      have h := (hLawg.integrable_star_dotProduct_mulVec_properComplexGaussianMeasure 1).re
      simpa only [Matrix.one_mulVec, ← ofReal_vecNormSq, RCLike.re_eq_complex_re,
        Complex.ofReal_re] using h
    have hint2 : Integrable (fun p ↦ vecNormSq (g Z p) ^ 2) P23 := by
      have h := (hLawg.integrable_mul_star_dotProduct_mulVec_properComplexGaussianMeasure 1 1).re
      simpa only [Matrix.one_mulVec, ← ofReal_vecNormSq, ← Complex.ofReal_mul,
        RCLike.re_eq_complex_re, Complex.ofReal_re, sq] using h
    have heq (p) : ψ (Z, p) = ‖(vecNormSq (g Z p) : ℂ) - (μR : ℂ)‖ ^ 2 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [heq]
    rw [integral_norm_sq_ofReal_sub hint1 hint2,
      integral_vecNormSq_properComplexGaussian hLawg hC,
      integral_vecNormSq_sq_properComplexGaussian hLawg hC]
  have hC_int : AllMomentsLpMat PZ (condCovBSk βBk βBS βSk Rbs Rris Φ w k) :=
    allMomentsLpMat_condCovBSk βBk βBS βSk Rbs Rris Φ w k
  have hi_sq : Integrable (fun Z ↦ ((condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace).re ^ 2 +
      ((condCovBSk βBk βBS βSk Rbs Rris Φ w k Z *
        condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace).re) PZ := by
    have htr : AllMomentsLp PZ (fun Z ↦ (condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace) :=
      hC_int.trace
    have hsq : Integrable (fun Z ↦ ((condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace).re ^ 2)
        PZ := by
      refine (htr.mul htr).integrable_re.congr (Filter.Eventually.of_forall fun Z ↦ ?_)
      have hpsd := posSemidef_condCovBSk βBS Φ w k (hBk k) (hSk k) hRbs hRris Z
      have h1 : (condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace =
          (((condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace).re : ℂ) :=
        (ofReal_re_trace_self_loc hpsd).symm
      dsimp only
      conv_lhs => rw [h1]
      rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]
    exact hsq.fun_add (hC_int.mul hC_int).trace.integrable_re
  have hi_tr : Integrable (fun Z ↦ ((condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace).re) PZ :=
    hC_int.trace.integrable_re
  have htr_val : ∫ Z, ((condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace).re ∂PZ = μR := by
    have hv := congrArg Complex.re (integral_trace_mul_condCovBSk (βBk := βBk) (βSk := βSk)
      Φ w k hBS hRbs hRris (1 : Matrix (Fin M) (Fin M) ℂ))
    simp only [Matrix.one_mul] at hv
    rw [← RCLike.re_eq_complex_re, ← integral_re hC_int.trace.integrable,
      RCLike.re_eq_complex_re] at hv
    exact hv
  have hi_tr2 : Integrable (fun Z ↦
      2 * μR * ((condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace).re) PZ :=
    hi_tr.const_mul (2 * μR)
  have hi_sub : Integrable (fun Z ↦
      (((condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace).re ^ 2 +
        ((condCovBSk βBk βBS βSk Rbs Rris Φ w k Z *
          condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace).re) -
      2 * μR * ((condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace).re) PZ :=
    (hi_sq.sub hi_tr2).congr (Filter.Eventually.of_forall fun Z ↦ Pi.sub_apply _ _ Z)
  have hint_sub : ∫ Z,
      (((condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace).re ^ 2 +
        ((condCovBSk βBk βBS βSk Rbs Rris Φ w k Z *
          condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace).re) -
      2 * μR * ((condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace).re ∂PZ =
      (∫ Z, ((condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace).re ^ 2 +
        ((condCovBSk βBk βBS βSk Rbs Rris Φ w k Z *
          condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace).re ∂PZ) -
      ∫ Z, 2 * μR * ((condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace).re ∂PZ :=
    integral_sub hi_sq hi_tr2
  rw [integral_congr_ae (Filter.Eventually.of_forall hin),
    integral_add hi_sub (integrable_const (μR ^ 2)), hint_sub,
    integral_const_mul, integral_const, probReal_univ, one_smul, htr_val,
    condCovBSk_self_moments hBk hBS hSk hRbs hRris Φ w k]
  ring

private lemma hasLaw_two_users_effBSCond {M N K : ℕ} {βBk : Fin K → ℝ} {βBS : ℝ}
    {βSk : Fin K → ℝ} (hBk : ∀ j, 0 ≤ βBk j) (hSk : ∀ j, 0 ≤ βSk j)
    {Rbs : Matrix (Fin M) (Fin M) ℂ} (hRbs : Rbs.PosSemidef)
    {Rris : Matrix (Fin N) (Fin N) ℂ} (hRris : Rris.PosSemidef)
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion)
    {k i : Fin K} (hki : k ≠ i) (Z : Fin M × Fin N → ℂ) :
    let P23 := (properComplexGaussianMeasure (0 : Fin K × Fin M → ℂ) 1).prod
      (properComplexGaussianMeasure (0 : Fin K × Fin N → ℂ) 1)
    HasLaw (fun p : (Fin K × Fin M → ℂ) × (Fin K × Fin N → ℂ) ↦
        (effBSCond βBk βBS βSk Rbs Rris Φ w k Z (fun m ↦ p.1 (k, m), fun n ↦ p.2 (k, n)),
          effBSCond βBk βBS βSk Rbs Rris Φ w i Z (fun m ↦ p.1 (i, m), fun n ↦ p.2 (i, n))))
      ((properComplexGaussianMeasure 0 (condCovBSk βBk βBS βSk Rbs Rris Φ w k Z)).prod
        (properComplexGaussianMeasure 0 (condCovBSk βBk βBS βSk Rbs Rris Φ w i Z))) P23 := by
  intro P23
  let PB := properComplexGaussianMeasure (0 : Fin M → ℂ) 1
  let PS := properComplexGaussianMeasure (0 : Fin N → ℂ) 1
  have hB : HasLaw (fun p : Fin K × Fin M → ℂ ↦ (fun m ↦ p (k, m), fun m ↦ p (i, m)))
      (PB.prod PB) (properComplexGaussianMeasure (0 : Fin K × Fin M → ℂ) 1) :=
    hasLaw_two_rows_stdComplexGaussian (hasLaw_id_fn _) hki
  have hS : HasLaw (fun p : Fin K × Fin N → ℂ ↦ (fun n ↦ p (k, n), fun n ↦ p (i, n)))
      (PS.prod PS) (properComplexGaussianMeasure (0 : Fin K × Fin N → ℂ) 1) :=
    hasLaw_two_rows_stdComplexGaussian (hasLaw_id_fn _) hki
  have hBS_mp : HasLaw (fun p : (Fin K × Fin M → ℂ) × (Fin K × Fin N → ℂ) ↦
      (((fun m ↦ p.1 (k, m), fun m ↦ p.1 (i, m)),
        (fun n ↦ p.2 (k, n), fun n ↦ p.2 (i, n)))))
      ((PB.prod PB).prod (PS.prod PS)) P23 :=
    (MeasurePreserving.prod ⟨by fun_prop, hB.map_eq⟩ ⟨by fun_prop, hS.map_eq⟩).hasLaw
  have hcomm : MeasurePreserving (fun q : ((Fin M → ℂ) × (Fin M → ℂ)) ×
      ((Fin N → ℂ) × (Fin N → ℂ)) ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2)))
      ((PB.prod PB).prod (PS.prod PS)) ((PB.prod PS).prod (PB.prod PS)) := by
    have h1 : MeasurePreserving (fun q : ((Fin M → ℂ) × (Fin M → ℂ)) ×
        ((Fin N → ℂ) × (Fin N → ℂ)) ↦ (q.1.1, (q.1.2, (q.2.1, q.2.2))))
        ((PB.prod PB).prod (PS.prod PS)) (PB.prod (PB.prod (PS.prod PS))) :=
      MeasureTheory.measurePreserving_prodAssoc PB PB (PS.prod PS)
    have h2 : MeasurePreserving (fun q : (Fin M → ℂ) × (Fin M → ℂ) ×
        ((Fin N → ℂ) × (Fin N → ℂ)) ↦ (q.1, (q.2.2.1, (q.2.1, q.2.2.2))))
        (PB.prod (PB.prod (PS.prod PS))) (PB.prod (PS.prod (PB.prod PS))) := by
      have hi : MeasurePreserving (fun r : (Fin M → ℂ) × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
          (r.2.1, (r.1, r.2.2))) (PB.prod (PS.prod PS)) (PS.prod (PB.prod PS)) :=
        ((MeasureTheory.measurePreserving_prodAssoc PS PB PS).comp
          ((MeasureTheory.Measure.measurePreserving_swap (μ := PB) (ν := PS)).prod
            (MeasurePreserving.id PS))).comp
          (MeasureTheory.measurePreserving_prodAssoc PB PS PS).symm
      exact (MeasurePreserving.id PB).prod hi
    have h3 : MeasurePreserving (fun q : (Fin M → ℂ) × (Fin N → ℂ) ×
        ((Fin M → ℂ) × (Fin N → ℂ)) ↦ ((q.1, q.2.1), q.2.2))
        (PB.prod (PS.prod (PB.prod PS))) ((PB.prod PS).prod (PB.prod PS)) :=
      (MeasureTheory.measurePreserving_prodAssoc PB PS (PB.prod PS)).symm
    exact h3.comp (h2.comp h1)
  have hlaw_k := hasLaw_effBSCond βBS Φ w k (hBk k) (hSk k) hRbs hRris Z
  have hlaw_i := hasLaw_effBSCond βBS Φ w i (hBk i) (hSk i) hRbs hRris Z
  have hcont_k : Continuous (effBSCond βBk βBS βSk Rbs Rris Φ w k Z) := by
    refine continuous_pi fun m ↦ ?_
    simp only [effBSCond_def, corrRayleighVec_def, Matrix.mulVec, dotProduct, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]; fun_prop
  have hcont_i : Continuous (effBSCond βBk βBS βSk Rbs Rris Φ w i Z) := by
    refine continuous_pi fun m ↦ ?_
    simp only [effBSCond_def, corrRayleighVec_def, Matrix.mulVec, dotProduct, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]; fun_prop
  have hmp_prod : HasLaw (fun q : ((Fin M → ℂ) × (Fin N → ℂ)) × ((Fin M → ℂ) × (Fin N → ℂ)) ↦
      (effBSCond βBk βBS βSk Rbs Rris Φ w k Z q.1,
        effBSCond βBk βBS βSk Rbs Rris Φ w i Z q.2))
      ((properComplexGaussianMeasure 0 (condCovBSk βBk βBS βSk Rbs Rris Φ w k Z)).prod
        (properComplexGaussianMeasure 0 (condCovBSk βBk βBS βSk Rbs Rris Φ w i Z)))
      ((PB.prod PS).prod (PB.prod PS)) :=
    (MeasurePreserving.prod ⟨hcont_k.measurable, hlaw_k.map_eq⟩
      ⟨hcont_i.measurable, hlaw_i.map_eq⟩).hasLaw
  exact hmp_prod.comp (hcomm.hasLaw.comp hBS_mp)

private lemma theorem2_cascaded_inter_user {M N Q K : ℕ} {βBk : Fin K → ℝ} {βBS : ℝ}
    {βSk : Fin K → ℝ} (hBk : ∀ j, 0 ≤ βBk j) (hBS : 0 ≤ βBS) (hSk : ∀ j, 0 ≤ βSk j)
    {Rbs : Matrix (Fin M) (Fin M) ℂ} (hRbs : Rbs.PosSemidef)
    {Rris : Matrix (Fin N) (Fin N) ℂ} (hRris : Rris.PosSemidef)
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion)
    {k i : Fin K} (hik : i ≠ k) :
    let P := fastFadingMeasure M N Q K
    let fk := fastFadingEffBS (M := M) (N := N) (Q := Q) (K := K) βBk βBS βSk Rbs Rris Φ w k
    let fi := fastFadingEffBS (M := M) (N := N) (Q := Q) (K := K) βBk βBS βSk Rbs Rris Φ w i
    let Rbsik := covBSk (βBk k) (βBS * βSk k) Rbs Rris (Φ (w k))
    let Rbsii := covBSk (βBk i) (βBS * βSk i) Rbs Rris (Φ (w i))
    let Mk := Rris * Φ (w k) * Rris * (Φ (w k))ᴴ
    let Mi := Rris * Φ (w i) * Rris * (Φ (w i))ᴴ
    ∫ ω, ‖star (fk ω) ⬝ᵥ fi ω‖ ^ 2 ∂P =
      ((Rbsik * Rbsii).trace).re +
        (βBS * βSk k) * (βBS * βSk i) * ((Rbs.trace).re) ^ 2 * ((Mk * Mi).trace).re := by
  intro P fk fi Rbsik Rbsii Mk Mi
  let PZ := properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) 1
  let P23 := (properComplexGaussianMeasure (0 : Fin K × Fin M → ℂ) 1).prod
    (properComplexGaussianMeasure (0 : Fin K × Fin N → ℂ) 1)
  have : IsProbabilityMeasure P23 := Measure.prod.instIsProbabilityMeasure _ _
  have : SFinite P23 := inferInstance
  let gk (Z : Fin M × Fin N → ℂ) (p : (Fin K × Fin M → ℂ) × (Fin K × Fin N → ℂ)) : Fin M → ℂ :=
    effBSCond βBk βBS βSk Rbs Rris Φ w k Z (fun m ↦ p.1 (k, m), fun n ↦ p.2 (k, n))
  let gi (Z : Fin M × Fin N → ℂ) (p : (Fin K × Fin M → ℂ) × (Fin K × Fin N → ℂ)) : Fin M → ℂ :=
    effBSCond βBk βBS βSk Rbs Rris Φ w i Z (fun m ↦ p.1 (i, m), fun n ↦ p.2 (i, n))
  let ψ (q : (Fin M × Fin N → ℂ) × (Fin K × Fin M → ℂ) × (Fin K × Fin N → ℂ)) : ℝ :=
    ‖star (gk q.1 q.2) ⬝ᵥ gi q.1 q.2‖ ^ 2
  have hψ_int : Integrable ψ (PZ.prod P23) := by
    have hk : AllMomentsLpVec (PZ.prod P23) (fun q ↦ gk q.1 q.2) :=
      allMomentsLpVec_effBSCond_prod βBk βBS βSk Rbs Rris Φ w k
    have hi : AllMomentsLpVec (PZ.prod P23) (fun q ↦ gi q.1 q.2) :=
      allMomentsLpVec_effBSCond_prod βBk βBS βSk Rbs Rris Φ w i
    exact (hk.star_dotProduct hi).integrable_norm_sq
  have hpt (ω : FastFadingSample M N Q K) :
      ‖star (fk ω) ⬝ᵥ fi ω‖ ^ 2 = (ψ ∘ fun ω ↦ (ω.1, (ω.2.1, ω.2.2.1))) ω := by
    simp only [Function.comp_def, ψ, gk, gi, fk, fi, fastFadingEffBS_def, effChannelBS_def,
      fastFadingHBS_def, effBSCond_def, condG_def]
  rw [funext hpt, (hasLaw_proj123 M N Q K).integral_comp hψ_int.aestronglyMeasurable,
    integral_prod _ hψ_int]
  have hin (Z : Fin M × Fin N → ℂ) : ∫ p, ψ (Z, p) ∂P23 =
      ((condCovBSk βBk βBS βSk Rbs Rris Φ w k Z *
        condCovBSk βBk βBS βSk Rbs Rris Φ w i Z).trace).re := by
    let Ck := condCovBSk βBk βBS βSk Rbs Rris Φ w k Z
    let Ci := condCovBSk βBk βBS βSk Rbs Rris Φ w i Z
    let Pk := properComplexGaussianMeasure (0 : Fin M → ℂ) Ck
    let Pi_ := properComplexGaussianMeasure (0 : Fin M → ℂ) Ci
    let Ppair := Pk.prod Pi_
    have : SFinite Pk := inferInstance
    have : SFinite Pi_ := inferInstance
    have : IsProbabilityMeasure Ppair := Measure.prod.instIsProbabilityMeasure _ _
    have : SFinite Ppair := inferInstance
    have hpair := hasLaw_two_users_effBSCond (βBS := βBS) hBk hSk hRbs hRris Φ w hik.symm Z
    have hφ_int : Integrable (fun r : (Fin M → ℂ) × (Fin M → ℂ) ↦ ‖star r.1 ⬝ᵥ r.2‖ ^ 2)
        Ppair := by
      have hp1 : AllMomentsLpVec Ppair Prod.fst := (allMomentsLpVec_iff Ppair Prod.fst).mpr fun m ↦
        allMomentsLp_coord (MeasurePreserving.hasLaw (P := Ppair) measurePreserving_fst) m
      have hp2 : AllMomentsLpVec Ppair Prod.snd := (allMomentsLpVec_iff Ppair Prod.snd).mpr fun m ↦
        allMomentsLp_coord (MeasurePreserving.hasLaw (P := Ppair) measurePreserving_snd) m
      exact (hp1.star_dotProduct hp2).integrable_norm_sq
    have hCk := posSemidef_condCovBSk βBS Φ w k (hBk k) (hSk k) hRbs hRris Z
    have hCi := posSemidef_condCovBSk βBS Φ w i (hBk i) (hSk i) hRbs hRris Z
    rw [show (fun p ↦ ψ (Z, p)) =
        (fun r : (Fin M → ℂ) × (Fin M → ℂ) ↦ ‖star r.1 ⬝ᵥ r.2‖ ^ 2) ∘
          fun p ↦ (gk Z p, gi Z p) from rfl,
      hpair.integral_comp hφ_int.aestronglyMeasurable, integral_prod_symm _ hφ_int]
    simp_rw [integral_norm_sq_star_dotProduct_properComplexGaussian (hasLaw_id_fn Pk) hCk]
    have hLawI := hasLaw_id_fn Pi_
    have hint := hLawI.integrable_star_dotProduct_mulVec_properComplexGaussianMeasure Ck
    have hre := congrArg Complex.re
      (hLawI.integral_star_dotProduct_mulVec_properComplexGaussianMeasure hCi Ck)
    rw [← RCLike.re_eq_complex_re, ← integral_re hint, RCLike.re_eq_complex_re] at hre
    exact hre
  rw [integral_congr_ae (Filter.Eventually.of_forall hin)]
  let Mk' := Φ (w k) * Rris * (Φ (w k))ᴴ
  let Mi' := Φ (w i) * Rris * (Φ (w i))ᴴ
  have hMk' : Mk'.PosSemidef := hRris.mul_mul_conjTranspose_same (Φ (w k))
  have hMi' : Mi'.PosSemidef := hRris.mul_mul_conjTranspose_same (Φ (w i))
  let H (Z : Fin M × Fin N → ℂ) := corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ Z (a, b)) Rris
  let Sk (Z : Fin M × Fin N → ℂ) := H Z * Mk' * (H Z)ᴴ
  let Si (Z : Fin M × Fin N → ℂ) := H Z * Mi' * (H Z)ᴴ
  have hLawZ := hasLaw_id_fn PZ
  have hH : AllMomentsLpMat PZ H := allMomentsLpMat_corrRayleigh hLawZ βBS Rbs Rris
  have hSkL : AllMomentsLpMat PZ Sk := (hH.mul (allMomentsLpMat_const Mk')).mul hH.conjTranspose
  have hSiL : AllMomentsLpMat PZ Si := (hH.mul (allMomentsLpMat_const Mi')).mul hH.conjTranspose
  have hCkL : AllMomentsLpMat PZ (condCovBSk βBk βBS βSk Rbs Rris Φ w k) :=
    allMomentsLpMat_condCovBSk βBk βBS βSk Rbs Rris Φ w k
  have hCiL : AllMomentsLpMat PZ (condCovBSk βBk βBS βSk Rbs Rris Φ w i) :=
    allMomentsLpMat_condCovBSk βBk βBS βSk Rbs Rris Φ w i
  have hint_prod : Integrable (fun Z ↦ (condCovBSk βBk βBS βSk Rbs Rris Φ w k Z *
      condCovBSk βBk βBS βSk Rbs Rris Φ w i Z).trace) PZ := (hCkL.mul hCiL).trace.integrable
  rw [show (∫ Z, ((condCovBSk βBk βBS βSk Rbs Rris Φ w k Z *
        condCovBSk βBk βBS βSk Rbs Rris Φ w i Z).trace).re ∂PZ) =
      (∫ Z, (condCovBSk βBk βBS βSk Rbs Rris Φ w k Z *
        condCovBSk βBk βBS βSk Rbs Rris Φ w i Z).trace ∂PZ).re from
      by simpa only [RCLike.re_eq_complex_re] using integral_re hint_prod]
  let G0 : (Fin M × Fin N → ℂ) → ℂ := fun _ ↦ (βBk k : ℂ) * (βBk i : ℂ) * (Rbs * Rbs).trace
  let G1 (Z : Fin M × Fin N → ℂ) : ℂ := ((βBk k : ℂ) * (βSk i : ℂ)) * (Rbs * Si Z).trace
  let G2 (Z : Fin M × Fin N → ℂ) : ℂ := ((βSk k : ℂ) * (βBk i : ℂ)) * (Rbs * Sk Z).trace
  let G3 (Z : Fin M × Fin N → ℂ) : ℂ := ((βSk k : ℂ) * (βSk i : ℂ)) * (Sk Z * Si Z).trace
  have hexp (Z : Fin M × Fin N → ℂ) :
      (condCovBSk βBk βBS βSk Rbs Rris Φ w k Z *
        condCovBSk βBk βBS βSk Rbs Rris Φ w i Z).trace =
        G0 Z + G1 Z + G2 Z + G3 Z := by
    have hk_eq : condCovBSk βBk βBS βSk Rbs Rris Φ w k Z =
        (βBk k : ℂ) • Rbs + (βSk k : ℂ) • Sk Z := by
      simp only [condCovBSk_def, condG_def, Sk, H, Mk', Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hi_eq : condCovBSk βBk βBS βSk Rbs Rris Φ w i Z =
        (βBk i : ℂ) • Rbs + (βSk i : ℂ) • Si Z := by
      simp only [condCovBSk_def, condG_def, Si, H, Mi', Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hk_eq, hi_eq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [G0, G1, G2, G3, Matrix.trace_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm (Sk Z) Rbs]
    ring
  have hI0 : Integrable G0 PZ := integrable_const _
  have hI1 : Integrable G1 PZ := ((allMomentsLpMat_const Rbs).mul hSiL).trace.integrable.const_mul _
  have hI2 : Integrable G2 PZ := ((allMomentsLpMat_const Rbs).mul hSkL).trace.integrable.const_mul _
  have hI3 : Integrable G3 PZ := (hSkL.mul hSiL).trace.integrable.const_mul _
  have hI01 : Integrable (fun Z ↦ G0 Z + G1 Z) PZ := hI0.fun_add hI1
  have hI012 : Integrable (fun Z ↦ G0 Z + G1 Z + G2 Z) PZ := hI01.fun_add hI2
  have hval : ∫ Z, (condCovBSk βBk βBS βSk Rbs Rris Φ w k Z *
        condCovBSk βBk βBS βSk Rbs Rris Φ w i Z).trace ∂PZ =
      ((βBk k : ℂ) * (βBk i : ℂ) * (Rbs * Rbs).trace) +
      ((βBk k : ℂ) * (βSk i : ℂ)) * ((βBS : ℂ) * (Rbs * Rbs).trace * (Rris * Mi').trace) +
      ((βSk k : ℂ) * (βBk i : ℂ)) * ((βBS : ℂ) * (Rbs * Rbs).trace * (Rris * Mk').trace) +
      ((βSk k : ℂ) * (βSk i : ℂ)) * (((βBS * βBS : ℝ) : ℂ) *
        ((Rbs * Rbs).trace * (Rris * Mk').trace * (Rris * Mi').trace +
          Rbs.trace * Rbs.trace * ((Rris * Mk') * (Rris * Mi')).trace)) := by
    simp_rw [hexp]
    rw [integral_add hI012 hI3, integral_add hI01 hI2, integral_add hI0 hI1]
    dsimp only [G0, G1, G2, G3]
    rw [integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_const_mul, integral_const_mul,
      integral_trace_mul_corrRayleighMatrix_sandwich hLawZ hBS hRbs hRris Rbs Mi',
      integral_trace_mul_corrRayleighMatrix_sandwich hLawZ hBS hRbs hRris Rbs Mk',
      integral_trace_sandwich_mul_sandwich_corrRayleighMatrix hLawZ hBS hBS hRbs hRris Mk' Mi']
  have hRbsiki_eq : (Rbsik * Rbsii).trace.re =
      (βBk k + βBS * βSk k * risQuadTrace Rris (Φ (w k))) *
        (βBk i + βBS * βSk i * risQuadTrace Rris (Φ (w i))) * ((Rbs * Rbs).trace).re := by
    simp only [Rbsik, Rbsii, covBSk_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul]
    conv_lhs => rw [← ofReal_re_trace_mul_of_posSemidef hRbs hRbs]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  conv_lhs =>
    rw [hval,
      ← ofReal_re_trace_self_loc hRbs, ← ofReal_re_trace_mul_of_posSemidef hRbs hRbs,
      ← ofReal_re_trace_mul_of_posSemidef hRris hMk',
      ← ofReal_re_trace_mul_of_posSemidef hRris hMi',
      ← ofReal_re_trace_sandwich_prod hRris hMk' hMi',
      show (Rris * Mk').trace.re = risQuadTrace Rris (Φ (w k)) by
        rw [risQuadTrace_def]; simp only [Mk', Matrix.mul_assoc],
      show (Rris * Mi').trace.re = risQuadTrace Rris (Φ (w i)) by
        rw [risQuadTrace_def]; simp only [Mi', Matrix.mul_assoc],
      show Rris * Mk' = Mk by simp only [Mk, Mk', Matrix.mul_assoc],
      show Rris * Mi' = Mi by simp only [Mi, Mi', Matrix.mul_assoc]]
  conv_rhs => rw [hRbsiki_eq]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
  ring

private lemma theorem2_cascaded_radar_term {M N Q K : ℕ} {βRk : Fin K → ℝ} {βSR : ℝ}
    {βSk : Fin K → ℝ} (k : Fin K) (hRk : 0 ≤ βRk k) (hSR : 0 ≤ βSR) (hSk : 0 ≤ βSk k)
    {Rr : Matrix (Fin Q) (Fin Q) ℂ} (hRr : Rr.PosSemidef)
    {Rris : Matrix (Fin N) (Fin N) ℂ} (hRris : Rris.PosSemidef)
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion)
    {Z : ℕ} (uBar : Fin Z → Fin Q → ℂ) :
    ∑ z : Fin Z, ∫ ω, ‖star (fastFadingEffRS βRk βSR βSk Rr Rris Φ w k ω) ⬝ᵥ uBar z‖ ^ 2
        ∂fastFadingMeasure M N Q K =
      radarInterfTerm uBar (covRSk (βRk k) (βSR * βSk k) Rr Rris (Φ (w k))) := by
  have hm := (allMomentsLpVec_iff _ _).mp
    (allMomentsLpVec_fastFadingEffRS (M := M) (Q := Q) βRk βSR βSk Rr Rris Φ w k)
  rw [radarInterfTerm_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  exact integral_norm_sq_star_dotProduct_of_cov (fun q₁ q₂ ↦ ((hm q₁).mul (hm q₂).conj).integrable)
    (fun q₁ q₂ ↦ integral_fastFadingEffRS_mul_star Φ w k hRk hSR hSk hRr hRris q₁ q₂) (uBar z)

/-- **Theorem 2 (`\label{Theorem2}`, exact cascaded-Rayleigh model)**: exact closed-form downlink
communication SINR under `fastFadingMeasure`, capturing both BS–RIS fourth-moment self-variance
and cross-user coupling terms. -/
theorem theorem2_commSINR_cascaded {M N Q K Z : ℕ} {βBk βSk βRk : Fin K → ℝ} {βBS βSR : ℝ}
    (k : Fin K) (hBk : ∀ i, 0 ≤ βBk i) (hBS : 0 ≤ βBS) (hSk : ∀ i, 0 ≤ βSk i) (hSR : 0 ≤ βSR)
    (hRk : 0 ≤ βRk k) {Rbs : Matrix (Fin M) (Fin M) ℂ} (hRbs : Rbs.PosSemidef)
    {Rris : Matrix (Fin N) (Fin N) ℂ} (hRris : Rris.PosSemidef)
    {Rr : Matrix (Fin Q) (Fin Q) ℂ} (hRr : Rr.PosSemidef)
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion)
    (uBar : Fin Z → Fin Q → ℂ) (lamBar ρ σcSq : ℝ) (L : ℕ) :
    stochCommSINR (fastFadingMeasure M N Q K) k
      (fastFadingEffBS βBk βBS βSk Rbs Rris Φ w k)
      (fastFadingEffBS βBk βBS βSk Rbs Rris Φ w)
      (fastFadingEffRS βRk βSR βSk Rr Rris Φ w k) uBar lamBar ρ σcSq L =
      commSINRCascaded (fun i ↦ covBSk (βBk i) (βBS * βSk i) Rbs Rris (Φ (w i)))
        (covRSk (βRk k) (βSR * βSk k) Rr Rris (Φ (w k))) Rbs Rris Φ w
        (fun i ↦ βBS * βSk i) uBar lamBar ρ σcSq L k := by
  let P := fastFadingMeasure M N Q K
  let fk := fastFadingEffBS (M := M) (N := N) (Q := Q) (K := K) βBk βBS βSk Rbs Rris Φ w k
  let Rbsik := covBSk (βBk k) (βBS * βSk k) Rbs Rris (Φ (w k))
  have hm := (allMomentsLpVec_iff P fk).mp
    (allMomentsLpVec_fastFadingEffBS (Q := Q) βBk βBS βSk Rbs Rris Φ w k)
  have hnum : ‖∫ ω, star (fk ω) ⬝ᵥ fk ω ∂P‖ ^ 2 = sigPower Rbsik := by
    have hint_norm : Integrable (fun ω ↦ vecNormSq (fk ω)) P := by
      simpa only [vecNormSq_def] using integrable_finsetSum _ fun m _ ↦ (hm m).integrable_norm_sq
    have hvec : (fun ω ↦ star (fk ω) ⬝ᵥ fk ω) = fun ω ↦ Complex.ofRealCLM (vecNormSq (fk ω)) :=
      funext fun ω ↦ (ofReal_vecNormSq (fk ω)).symm
    rw [hvec, Complex.ofRealCLM.integral_comp_comm hint_norm, Complex.ofRealCLM_apply,
      integral_vecNormSq_fastFadingEffBS Φ w k (hBk k) hBS (hSk k) hRbs hRris,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, sigPower_def]
  have hvar := theorem2_cascaded_self_var (Q := Q) hBk hBS hSk hRbs hRris Φ w k
  have hinter : ∑ i ∈ Finset.univ.erase k,
      ∫ ω, ‖star (fk ω) ⬝ᵥ fastFadingEffBS βBk βBS βSk Rbs Rris Φ w i ω‖ ^ 2 ∂P =
      (∑ i ∈ Finset.univ.erase k,
        ((covBSk (βBk k) (βBS * βSk k) Rbs Rris (Φ (w k)) *
          covBSk (βBk i) (βBS * βSk i) Rbs Rris (Φ (w i))).trace).re) +
      ∑ i ∈ Finset.univ.erase k,
        (βBS * βSk k) * (βBS * βSk i) * ((Rbs.trace).re) ^ 2 *
          (((Rris * Φ (w k) * Rris * (Φ (w k))ᴴ) *
            (Rris * Φ (w i) * Rris * (Φ (w i))ᴴ)).trace).re := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi ↦
      theorem2_cascaded_inter_user hBk hBS hSk hRbs hRris Φ w (Finset.ne_of_mem_erase hi)
  have hrad := theorem2_cascaded_radar_term (M := M) k hRk hSR (hSk k) hRr hRris Φ w uBar
  rw [stochCommSINR_def, commSINRCascaded_def, interfPowerCascaded_def, interfPowerGauss_def, hnum,
    hvar, hinter, hrad]
  congr 1; ring

/-! ### 3. Remark 1 (`L271–272`): Spatial Correlation Phase Shaping -/

/-- **Remark 1 (Uncorrelated RIS phase invariance)**: under isotropic unit correlation
`\mathbf{R}_{\mathrm{RIS}} = \mathbf{I}_N`, `risQuadTrace` equals `\sum_n \beta_n^2` for any
unit-modulus phase vector. -/
theorem remark1_risQuadTrace_one_phase_invariant {N : ℕ} (β : Fin N → ℝ)
    {θ₁ θ₂ : Fin N → ℂ} (hθ₁ : IsUnitModulusPhase θ₁) (hθ₂ : IsUnitModulusPhase θ₂) :
    risQuadTrace (1 : Matrix (Fin N) (Fin N) ℂ) (passiveBeamforming β θ₁) =
      risQuadTrace (1 : Matrix (Fin N) (Fin N) ℂ) (passiveBeamforming β θ₂) := by
  rw [risQuadTrace_one β hθ₁, risQuadTrace_one β hθ₂]

/-- **Remark 1 (`sumSE` phase invariance for `\mathbf{R}_{\mathrm{RIS}} = \mathbf{I}_N`)**: when
`\mathbf{R}_{\mathrm{RIS}} = \mathbf{I}_N`, `starRisSumSEGauss` depends only on the STAR-RIS
amplitudes `(\beta^t, \beta^r)` and is invariant under arbitrary unit-modulus phase changes. -/
theorem remark1_sumSE_one_phase_invariant {K M N Q Z : ℕ} (τc : ℝ)
    (βBk βBSk βRk βRSk : Fin K → ℝ) (Rbs : Matrix (Fin M) (Fin M) ℂ)
    (Rr : Matrix (Fin Q) (Fin Q) ℂ) (uBar : Fin Z → Fin Q → ℂ) (w : Fin K → RisRegion)
    (ρ σcSq : ℝ) (L : ℕ) (βt βr : Fin N → ℝ) {θt₁ θt₂ θr₁ θr₂ : Fin N → ℂ}
    (ht₁ : IsUnitModulusPhase θt₁) (ht₂ : IsUnitModulusPhase θt₂)
    (hr₁ : IsUnitModulusPhase θr₁) (hr₂ : IsUnitModulusPhase θr₂) :
    starRisSumSEGauss τc βBk βBSk βRk βRSk Rbs (1 : Matrix (Fin N) (Fin N) ℂ) Rr uBar w ρ σcSq L
        βt βr θt₁ θr₁ =
      starRisSumSEGauss τc βBk βBSk βRk βRSk Rbs (1 : Matrix (Fin N) (Fin N) ℂ) Rr uBar w ρ σcSq
        L βt βr θt₂ θr₂ := by
  have hcovBS : userCovBSk βBk βBSk Rbs (1 : Matrix (Fin N) (Fin N) ℂ) w βt βr θt₁ θr₁ =
      userCovBSk βBk βBSk Rbs (1 : Matrix (Fin N) (Fin N) ℂ) w βt βr θt₂ θr₂ := by
    ext i m₁ m₂
    simp only [userCovBSk_def, covBSk_def]
    cases hwi : w i <;> simp only [modeSelect_trans, modeSelect_refl]
    · rw [risQuadTrace_one βt ht₁, risQuadTrace_one βt ht₂]
    · rw [risQuadTrace_one βr hr₁, risQuadTrace_one βr hr₂]
  have hcovRS (k : Fin K) :
      userCovRSk βRk βRSk Rr (1 : Matrix (Fin N) (Fin N) ℂ) w βt βr θt₁ θr₁ k =
        userCovRSk βRk βRSk Rr (1 : Matrix (Fin N) (Fin N) ℂ) w βt βr θt₂ θr₂ k := by
    simp only [userCovRSk_def, covRSk_def]
    cases hwk : w k <;> simp only [modeSelect_trans, modeSelect_refl]
    · rw [risQuadTrace_one βt ht₁, risQuadTrace_one βt ht₂]
    · rw [risQuadTrace_one βr hr₁, risQuadTrace_one βr hr₂]
  simp only [starRisSumSEGauss_def, hcovBS, hcovRS]

/-- **Remark 1 (Correlated RIS phase sensitivity)**: under a correlated `sincRisCorrMatrix`
(`\lambda = 1`, element separation `\pi / 4` under Mathlib's unnormalized `Real.sinc`), changing
unit-modulus phases strictly changes `risQuadTrace` even with fixed unit amplitudes. -/
theorem remark1_exists_sincRisCorrMatrix_phase_sensitive :
    let pos : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun i ↦
      if i = 0 then 0 else (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![Real.pi / 4, 0, 0]
    let Rris := sincRisCorrMatrix pos 1
    let β : Fin 2 → ℝ := fun _ ↦ 1
    let θ₁ : Fin 2 → ℂ := fun _ ↦ 1
    let θ₂ : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else Complex.I
    IsUnitModulusPhase θ₁ ∧ IsUnitModulusPhase θ₂ ∧
      risQuadTrace Rris (passiveBeamforming β θ₁) ≠
        risQuadTrace Rris (passiveBeamforming β θ₂) := by
  intro pos Rris β θ₁ θ₂
  refine ⟨isUnitModulusPhase_iff.mpr fun _ ↦ by simp [θ₁],
    isUnitModulusPhase_iff.mpr fun i ↦ by fin_cases i <;> simp [θ₂], ?_⟩
  have hpos_dist : ‖pos 0 - pos 1‖ = Real.pi / 4 := by
    simp only [pos, Fin.isValue, ↓reduceIte, one_ne_zero, zero_sub, norm_neg]
    rw [EuclideanSpace.norm_eq]
    have hpi : 0 ≤ Real.pi / 4 := by positivity [Real.pi_pos]
    simp [Fin.sum_univ_three, Real.sqrt_sq hpi]
  have hsinc_pos : 0 < Real.sinc (Real.pi / 2) := by
    rw [Real.sinc_of_ne_zero (by positivity [Real.pi_pos]), Real.sin_pi_div_two]
    positivity [Real.pi_pos]
  have harg : 2 * (Real.pi / 4) / 1 = Real.pi / 2 := by ring
  have h01 : Rris 0 1 = (Real.sinc (Real.pi / 2) : ℂ) := by
    simp only [Rris, sincRisCorrMatrix_def, Matrix.of_apply, hpos_dist, harg]
  have h10 : Rris 1 0 = (Real.sinc (Real.pi / 2) : ℂ) := by
    simp only [Rris, sincRisCorrMatrix_def, Matrix.of_apply, norm_sub_rev, hpos_dist, harg]
  have h00 : Rris 0 0 = 1 := sincRisCorrMatrix_diag pos 1 0
  have h11 : Rris 1 1 = 1 := sincRisCorrMatrix_diag pos 1 1
  have hq1 : risQuadTrace Rris (passiveBeamforming β θ₁) = 2 + 2 * Real.sinc (Real.pi / 2) ^ 2 := by
    have hΦ1 : passiveBeamforming β θ₁ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [β, θ₁]
    rw [risQuadTrace_def, hΦ1, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_one]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, h00, h01, h10, h11]
    simp only [mul_one, Complex.add_re, Complex.one_re, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hq2 : risQuadTrace Rris (passiveBeamforming β θ₂) = 2 := by
    let Φ₂ := passiveBeamforming β θ₂
    have hΦ2_d0 : Φ₂ 0 0 = 1 := by simp [Φ₂, β, θ₂]
    have hΦ2_d1 : Φ₂ 1 1 = Complex.I := by simp [Φ₂, β, θ₂]
    have hΦ2_01 : Φ₂ 0 1 = 0 := passiveBeamforming_apply_ne β θ₂ (by decide)
    have hΦ2_10 : Φ₂ 1 0 = 0 := passiveBeamforming_apply_ne β θ₂ (by decide)
    have hΦ2H_d0 : Φ₂ᴴ 0 0 = 1 := by simp [Φ₂, β, θ₂]
    have hΦ2H_d1 : Φ₂ᴴ 1 1 = -Complex.I := by simp [Φ₂, β, θ₂]
    have hΦ2H_01 : Φ₂ᴴ 0 1 = 0 := by simp [Matrix.conjTranspose_apply, hΦ2_10]
    have hΦ2H_10 : Φ₂ᴴ 1 0 = 0 := by simp [Matrix.conjTranspose_apply, hΦ2_01]
    rw [risQuadTrace_def]
    change (Rris * Φ₂ * Rris * Φ₂ᴴ).trace.re = 2
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, h00, h01, h10, h11,
      hΦ2_d0, hΦ2_d1, hΦ2_01, hΦ2_10, hΦ2H_d0, hΦ2H_d1, hΦ2H_01, hΦ2H_10]
    norm_num [Complex.I_mul_I]
  rw [hq1, hq2]
  have hs2 : 0 < 2 * Real.sinc (Real.pi / 2) ^ 2 := by positivity
  linarith

/-! ### 4. Section II.A (`L128`): Energy Splitting (ES) vs. Mode Switching (MS) Dominance -/

private lemma sigPower_le_card_mul_re_trace_sq {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) : sigPower A ≤ (M : ℝ) * ((A * A).trace).re := by
  rw [sigPower_def, Matrix.trace]
  simp only [Matrix.diag_apply, Complex.re_sum]
  have hcs : (∑ m : Fin M, (A m m).re) ^ 2 ≤ (M : ℝ) * ∑ m : Fin M, (A m m).re ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
      (fun _ ↦ (1 : ℝ)) (fun m ↦ (A m m).re)
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] using h
  have hfro : ((A * A).trace).re = ∑ i : Fin M, ∑ j : Fin M, ‖A i j‖ ^ 2 := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : A j i = star (A i j) := by
      simpa [Matrix.IsHermitian] using (congrFun (congrFun hA j) i).symm
    rw [hji, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hdiag : ∑ i : Fin M, (A i i).re ^ 2 ≤ ((A * A).trace).re := by
    rw [hfro]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc (A i i).re ^ 2 = |(A i i).re| ^ 2 := (sq_abs _).symm
      _ ≤ ‖A i i‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
      _ ≤ ∑ j : Fin M, ‖A i j‖ ^ 2 :=
          Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖A i j‖) (Finset.mem_univ i)
  nlinarith

/-- Uniform upper bound (`\mathrm{BddAbove}`) on achievable sum SE over the ES feasible set. -/
theorem sumSE_energySplitting_bddAbove {K M N Q Z : ℕ} {τc : ℝ} (hτ : 0 ≤ τc)
    {βBk βBSk βRk βRSk : Fin K → ℝ} (hBk : ∀ k, 0 ≤ βBk k) (hBSk : ∀ k, 0 ≤ βBSk k)
    (hRk : ∀ k, 0 ≤ βRk k) (hRSk : ∀ k, 0 ≤ βRSk k)
    {Rbs : Matrix (Fin M) (Fin M) ℂ} (hRbs : Rbs.PosSemidef)
    {Rris : Matrix (Fin N) (Fin N) ℂ} (hRris : Rris.PosSemidef)
    {Rr : Matrix (Fin Q) (Fin Q) ℂ} (hRr : Rr.PosSemidef)
    (uBar : Fin Z → Fin Q → ℂ) (w : Fin K → RisRegion) {ρ σcSq : ℝ} (hρ : 0 ≤ ρ)
    (hσ : 0 ≤ σcSq) (L : ℕ) :
    BddAbove { t : ℝ | ∃ (βt βr : Fin N → ℝ) (θt θr : Fin N → ℂ),
      IsFeasibleP2 θt θr βt βr ∧
      t = starRisSumSEGauss τc βBk βBSk βRk βRSk Rbs Rris Rr uBar w ρ σcSq L βt βr θt θr } := by
  refine ⟨(1 / τc) * ((K : ℝ) * Real.logb 2 (1 + (M : ℝ))), ?_⟩
  rintro t ⟨βt, βr, θt, θr, _, rfl⟩
  let Φ (u : RisRegion) := passiveBeamforming (modeSelect βt βr u) (modeSelect θt θr u)
  let Rbsi (i : Fin K) := userCovBSk βBk βBSk Rbs Rris w βt βr θt θr i
  have hRbsi : ∀ i, (Rbsi i).PosSemidef := fun i ↦ by
    rw [show Rbsi i = covBSk (βBk i) (βBSk i) Rbs Rris (Φ (w i)) from userCovBSk_def ..]
    exact posSemidef_covBSk (hBk i) (hBSk i) hRbs hRris (Φ (w i))
  have hlam : 0 ≤ normFactor Rbsi := by
    rw [normFactor_def]
    exact inv_nonneg.mpr (Finset.sum_nonneg fun i _ ↦
      re_trace_mul_nonneg_of_posSemidef (Matrix.PosSemidef.one) (hRbsi i) |>.trans_eq
        (by rw [Matrix.one_mul]))
  rw [starRisSumSEGauss_def, sumSE_def]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hτ)
  calc ∑ k : Fin K, Real.logb 2 (1 + commSINRGauss Rbsi
        (userCovRSk βRk βRSk Rr Rris w βt βr θt θr k) uBar (normFactor Rbsi) ρ σcSq L k)
      ≤ ∑ _ : Fin K, Real.logb 2 (1 + (M : ℝ)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hRrsk : (userCovRSk βRk βRSk Rr Rris w βt βr θt θr k).PosSemidef := by
          rw [userCovRSk_def]
          exact posSemidef_covRSk (hRk k) (hRSk k) hRr hRris (Φ (w k))
        have hself : 0 ≤ ((Rbsi k * Rbsi k).trace).re :=
          re_trace_mul_nonneg_of_posSemidef (hRbsi k) (hRbsi k)
        have hrad_nn : 0 ≤ radarInterfTerm uBar (userCovRSk βRk βRSk Rr Rris w βt βr θt θr k) := by
          rw [radarInterfTerm_def]
          exact Finset.sum_nonneg fun z _ ↦
            (Complex.nonneg_iff.mp (hRrsk.dotProduct_mulVec_nonneg (uBar z))).1
        have hrest : 0 ≤ (∑ i ∈ Finset.univ.erase k, ((Rbsi k * Rbsi i).trace).re) +
            ((K : ℝ) / (normFactor Rbsi * ρ * (Z : ℝ) * (L : ℝ))) *
              radarInterfTerm uBar (userCovRSk βRk βRSk Rr Rris w βt βr θt θr k) +
            σcSq * (K : ℝ) / (normFactor Rbsi * ρ) := by
          have h1 : 0 ≤ ∑ i ∈ Finset.univ.erase k, ((Rbsi k * Rbsi i).trace).re :=
            Finset.sum_nonneg fun i _ ↦ re_trace_mul_nonneg_of_posSemidef (hRbsi k) (hRbsi i)
          have h2 : 0 ≤ ((K : ℝ) / (normFactor Rbsi * ρ * (Z : ℝ) * (L : ℝ))) *
              radarInterfTerm uBar (userCovRSk βRk βRSk Rr Rris w βt βr θt θr k) :=
            mul_nonneg (by positivity) hrad_nn
          have h3 : 0 ≤ σcSq * (K : ℝ) / (normFactor Rbsi * ρ) := by positivity
          linarith
        have hγ_nonneg : 0 ≤ commSINRGauss Rbsi
            (userCovRSk βRk βRSk Rr Rris w βt βr θt θr k) uBar (normFactor Rbsi) ρ σcSq L k := by
          rw [commSINRGauss_def, interfPowerGauss_def]
          exact div_nonneg (sigPower_nonneg _) (by linarith)
        have hγ_le : commSINRGauss Rbsi
            (userCovRSk βRk βRSk Rr Rris w βt βr θt θr k) uBar (normFactor Rbsi) ρ σcSq L k ≤
            (M : ℝ) := by
          rw [commSINRGauss_def, interfPowerGauss_def]
          have hsig_le := sigPower_le_card_mul_re_trace_sq (hRbsi k).isHermitian
          rcases hself.eq_or_lt with h0 | hpos
          · have hs0 : sigPower (Rbsi k) = 0 := by
              rw [← h0, mul_zero] at hsig_le
              linarith [sigPower_nonneg (Rbsi k)]
            rw [hs0, zero_div]; exact Nat.cast_nonneg M
          · have hden_pos : 0 < ((Rbsi k * Rbsi k).trace).re +
                (∑ i ∈ Finset.univ.erase k, ((Rbsi k * Rbsi i).trace).re) +
                ((K : ℝ) / (normFactor Rbsi * ρ * (Z : ℝ) * (L : ℝ))) *
                  radarInterfTerm uBar (userCovRSk βRk βRSk Rr Rris w βt βr θt θr k) +
                σcSq * (K : ℝ) / (normFactor Rbsi * ρ) := by linarith
            rw [div_le_iff₀ hden_pos]
            calc sigPower (Rbsi k) ≤ (M : ℝ) * ((Rbsi k * Rbsi k).trace).re := hsig_le
              _ ≤ (M : ℝ) * (((Rbsi k * Rbsi k).trace).re +
                  (∑ i ∈ Finset.univ.erase k, ((Rbsi k * Rbsi i).trace).re) +
                  ((K : ℝ) / (normFactor Rbsi * ρ * (Z : ℝ) * (L : ℝ))) *
                    radarInterfTerm uBar (userCovRSk βRk βRSk Rr Rris w βt βr θt θr k) +
                  σcSq * (K : ℝ) / (normFactor Rbsi * ρ)) := by
                exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg M)
        exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    _ = (K : ℝ) * Real.logb 2 (1 + (M : ℝ)) := by simp

/-- **ES vs. MS dominance (`L128`)**: the supremal achievable downlink sum spectral efficiency
under mode switching (MS) never exceeds the supremal achievable sum SE under energy splitting
(ES). -/
theorem sSup_sumSE_modeSwitching_le_energySplitting {K M N Q Z : ℕ} {τc : ℝ} (hτ : 0 ≤ τc)
    {βBk βBSk βRk βRSk : Fin K → ℝ} (hBk : ∀ k, 0 ≤ βBk k) (hBSk : ∀ k, 0 ≤ βBSk k)
    (hRk : ∀ k, 0 ≤ βRk k) (hRSk : ∀ k, 0 ≤ βRSk k)
    {Rbs : Matrix (Fin M) (Fin M) ℂ} (hRbs : Rbs.PosSemidef)
    {Rris : Matrix (Fin N) (Fin N) ℂ} (hRris : Rris.PosSemidef)
    {Rr : Matrix (Fin Q) (Fin Q) ℂ} (hRr : Rr.PosSemidef)
    (uBar : Fin Z → Fin Q → ℂ) (w : Fin K → RisRegion) {ρ σcSq : ℝ} (hρ : 0 ≤ ρ)
    (hσ : 0 ≤ σcSq) (L : ℕ) :
    sSup { t : ℝ | ∃ (βt βr : Fin N → ℝ) (θt θr : Fin N → ℂ),
        IsStarRisPhase θt θr ∧ IsModeSwitchingAmplitude βt βr ∧
        t = starRisSumSEGauss τc βBk βBSk βRk βRSk Rbs Rris Rr uBar w ρ σcSq L βt βr θt θr } ≤
      sSup { t : ℝ | ∃ (βt βr : Fin N → ℝ) (θt θr : Fin N → ℂ),
        IsFeasibleP2 θt θr βt βr ∧
        t = starRisSumSEGauss τc βBk βBSk βRk βRSk Rbs Rris Rr uBar w ρ σcSq L βt βr θt θr } := by
  refine csSup_le_csSup
    (sumSE_energySplitting_bddAbove hτ hBk hBSk hRk hRSk hRbs hRris hRr uBar w hρ hσ L) ?_ ?_
  · refine ⟨_, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1,
      isStarRisPhase_iff.mpr ⟨isUnitModulusPhase_iff.mpr fun _ ↦ by simp,
        isUnitModulusPhase_iff.mpr fun _ ↦ by simp⟩,
      isModeSwitchingAmplitude_iff.mpr
        ⟨fun _ ↦ Or.inr rfl, fun _ ↦ Or.inl rfl, fun _ ↦ by norm_num⟩, rfl⟩
  · rintro t ⟨βt, βr, θt, θr, hθ, hβ, rfl⟩
    exact ⟨βt, βr, θt, θr, isFeasibleP2_iff.mpr ⟨hθ, hβ.isEnergySplittingAmplitude⟩, rfl⟩

/-- **Strict ES vs. MS separation (`L128`)**: on a concrete 2-user (`T` and `R`) STAR-RIS
coexistence system, the supremal achievable sum SE under energy splitting strictly exceeds the
supremal achievable sum SE under mode switching. -/
theorem exists_sumSE_modeSwitching_lt_energySplitting :
    let βBk : Fin 2 → ℝ := 0
    let βBSk : Fin 2 → ℝ := fun _ ↦ 1
    let βRk : Fin 2 → ℝ := 0
    let βRSk : Fin 2 → ℝ := 0
    let Rbs : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Rris : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Rr : Matrix (Fin 1) (Fin 1) ℂ := 1
    let uBar : Fin 1 → Fin 1 → ℂ := 0
    let w : Fin 2 → RisRegion := fun k ↦ if k = 0 then .trans else .refl
    sSup { t : ℝ | ∃ (βt βr : Fin 1 → ℝ) (θt θr : Fin 1 → ℂ),
        IsStarRisPhase θt θr ∧ IsModeSwitchingAmplitude βt βr ∧
        t = starRisSumSEGauss 1 βBk βBSk βRk βRSk Rbs Rris Rr uBar w 20 1 1 βt βr θt θr } <
      sSup { t : ℝ | ∃ (βt βr : Fin 1 → ℝ) (θt θr : Fin 1 → ℂ),
        IsFeasibleP2 θt θr βt βr ∧
        t = starRisSumSEGauss 1 βBk βBSk βRk βRSk Rbs Rris Rr uBar w 20 1 1 βt βr θt θr } := by
  intro βBk βBSk βRk βRSk Rbs Rris Rr uBar w
  have heval (βt βr : Fin 1 → ℝ) (θt θr : Fin 1 → ℂ) (hθ : IsStarRisPhase θt θr)
      (hsum : βt 0 ^ 2 + βr 0 ^ 2 = 1) :
      starRisSumSEGauss 1 βBk βBSk βRk βRSk Rbs Rris Rr uBar w 20 1 1 βt βr θt θr =
        Real.logb 2 (1 + (βt 0 ^ 2) ^ 2 / (βt 0 ^ 2 + 1 / 10)) +
          Real.logb 2 (1 + (βr 0 ^ 2) ^ 2 / (βr 0 ^ 2 + 1 / 10)) := by
    rcases isStarRisPhase_iff.mp hθ with ⟨ht_u, hr_u⟩
    have hrt : risQuadTrace Rris (passiveBeamforming βt θt) = βt 0 ^ 2 := by
      simpa using risQuadTrace_one βt ht_u
    have hrr : risQuadTrace Rris (passiveBeamforming βr θr) = βr 0 ^ 2 := by
      simpa using risQuadTrace_one βr hr_u
    let Rbsi := userCovBSk βBk βBSk Rbs Rris w βt βr θt θr
    have hR0 : Rbsi 0 = ((βt 0 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      simp [Rbsi, userCovBSk_def, covBSk_def, w, βBk, βBSk, hrt, Rbs]
    have hR1 : Rbsi 1 = ((βr 0 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      simp [Rbsi, userCovBSk_def, covBSk_def, w, βBk, βBSk, hrr, Rbs]
    have hlam : normFactor Rbsi = 1 := by
      rw [normFactor_def, Fin.sum_univ_two, hR0, hR1]
      simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_one, smul_eq_mul,
        mul_one, Complex.ofReal_re]
      rw [hsum, inv_one]
    have hrad0 (k : Fin 2) : radarInterfTerm uBar (userCovRSk βRk βRSk Rr Rris w βt βr θt θr k) =
        0 := by
      simp [radarInterfTerm_def, uBar]
    have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    have hden0 : interfPowerGauss Rbsi (userCovRSk βRk βRSk Rr Rris w βt βr θt θr 0) uBar
        (normFactor Rbsi) 20 1 1 0 = βt 0 ^ 2 + 1 / 10 := by
      rw [interfPowerGauss_def, he0, Finset.sum_singleton, hrad0, hlam, hR0, hR1]
      simp only [Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        Nat.cast_one, smul_eq_mul, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re]
      nlinarith [hsum]
    have hden1 : interfPowerGauss Rbsi (userCovRSk βRk βRSk Rr Rris w βt βr θt θr 1) uBar
        (normFactor Rbsi) 20 1 1 1 = βr 0 ^ 2 + 1 / 10 := by
      rw [interfPowerGauss_def, he1, Finset.sum_singleton, hrad0, hlam, hR0, hR1]
      simp only [Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        Nat.cast_one, smul_eq_mul, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re]
      nlinarith [hsum]
    have hs0 : sigPower (Rbsi 0) = (βt 0 ^ 2) ^ 2 := by
      rw [sigPower_def, hR0]
      simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_one, smul_eq_mul,
        mul_one, Complex.ofReal_re]
    have hs1 : sigPower (Rbsi 1) = (βr 0 ^ 2) ^ 2 := by
      rw [sigPower_def, hR1]
      simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_one, smul_eq_mul,
        mul_one, Complex.ofReal_re]
    rw [starRisSumSEGauss_def, sumSE_def, div_one, one_mul, Fin.sum_univ_two, commSINRGauss_def,
      commSINRGauss_def, hs0, hs1, hden0, hden1]
  have hms_le : sSup { t : ℝ | ∃ (βt βr : Fin 1 → ℝ) (θt θr : Fin 1 → ℂ),
      IsStarRisPhase θt θr ∧ IsModeSwitchingAmplitude βt βr ∧
      t = starRisSumSEGauss 1 βBk βBSk βRk βRSk Rbs Rris Rr uBar w 20 1 1 βt βr θt θr } ≤
      Real.logb 2 (21 / 11) := by
    refine csSup_le ?_ ?_
    · refine ⟨_, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1,
        isStarRisPhase_iff.mpr ⟨isUnitModulusPhase_iff.mpr fun _ ↦ by simp,
          isUnitModulusPhase_iff.mpr fun _ ↦ by simp⟩,
        isModeSwitchingAmplitude_iff.mpr
          ⟨fun _ ↦ Or.inr rfl, fun _ ↦ Or.inl rfl, fun _ ↦ by norm_num⟩, rfl⟩
    · rintro t ⟨βt, βr, θt, θr, hθ, hms, rfl⟩
      rcases isModeSwitchingAmplitude_iff.mp hms with ⟨ht, hr, hsum⟩
      rw [heval βt βr θt θr hθ (hsum 0)]
      rcases ht 0 with ht0 | ht1 <;> rcases hr 0 with hr0 | hr1
      · have h0 := hsum 0; rw [ht0, hr0] at h0; norm_num at h0
      · simp [ht0, hr1]; norm_num
      · simp [ht1, hr0]; norm_num
      · have h0 := hsum 0; rw [ht1, hr1] at h0; norm_num at h0
  have hes_bdd : BddAbove { t : ℝ | ∃ (βt βr : Fin 1 → ℝ) (θt θr : Fin 1 → ℂ),
      IsFeasibleP2 θt θr βt βr ∧
      t = starRisSumSEGauss 1 βBk βBSk βRk βRSk Rbs Rris Rr uBar w 20 1 1 βt βr θt θr } :=
    sumSE_energySplitting_bddAbove (by norm_num) (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) Matrix.PosSemidef.one Matrix.PosSemidef.one
      Matrix.PosSemidef.one uBar w (by norm_num) (by norm_num) 1
  let βes : Fin 1 → ℝ := fun _ ↦ Real.sqrt (1 / 2)
  have hβes_nonneg : ∀ n : Fin 1, 0 ≤ βes n := fun _ ↦ Real.sqrt_nonneg _
  have hβes_sum : ∀ n : Fin 1, βes n ^ 2 + βes n ^ 2 = 1 := fun _ ↦ by
    dsimp [βes]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have h1_phase : IsStarRisPhase (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ : Fin 1 ↦ (1 : ℂ)) :=
    isStarRisPhase_iff.mpr ⟨isUnitModulusPhase_iff.mpr fun _ ↦ by simp,
      isUnitModulusPhase_iff.mpr fun _ ↦ by simp⟩
  have hes_mem : starRisSumSEGauss 1 βBk βBSk βRk βRSk Rbs Rris Rr uBar w 20 1 1
      βes βes (fun _ ↦ 1) (fun _ ↦ 1) ∈
      { t : ℝ | ∃ (βt βr : Fin 1 → ℝ) (θt θr : Fin 1 → ℂ),
        IsFeasibleP2 θt θr βt βr ∧
        t = starRisSumSEGauss 1 βBk βBSk βRk βRSk Rbs Rris Rr uBar w 20 1 1 βt βr θt θr } :=
    ⟨βes, βes, fun _ ↦ 1, fun _ ↦ 1,
      isFeasibleP2_iff.mpr ⟨h1_phase,
        isEnergySplittingAmplitude_iff.mpr ⟨hβes_nonneg, hβes_nonneg, hβes_sum⟩⟩, rfl⟩
  have hes_val : starRisSumSEGauss 1 βBk βBSk βRk βRSk Rbs Rris Rr uBar w 20 1 1
      βes βes (fun _ ↦ 1) (fun _ ↦ 1) = Real.logb 2 (289 / 144) := by
    rw [heval βes βes (fun _ ↦ 1) (fun _ ↦ 1) h1_phase (hβes_sum 0)]
    have hsq : βes 0 ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    rw [hsq]
    have hnum : (1 + (1 / 2 : ℝ) ^ 2 / (1 / 2 + 1 / 10)) = 17 / 12 := by norm_num
    rw [hnum, ← Real.logb_mul (by norm_num) (by norm_num)]
    norm_num
  have hlt : Real.logb 2 (21 / 11 : ℝ) < Real.logb 2 (289 / 144 : ℝ) :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  exact lt_of_le_of_lt hms_le (hlt.trans_le (hes_val ▸ le_csSup hes_bdd hes_mem))

end

end Papers.arxiv_2404_16394
