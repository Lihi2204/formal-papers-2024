module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andras Balogh, Tamer Oraby, "Stochastic
   games of parental vaccination decision making and bounded rationality", arXiv:2411.05369,
   https://arxiv.org/abs/2411.05369v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.LogIntegralComparison
public import PaperLib.Probability.Martingale.ContinuousStrongLaw
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.EuclideanDiffusionIto
public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.Calculus.Gradient
public import Papers.arxiv_2411_05369.Defs
public import Papers.arxiv_2411_05369.DiseaseFreeAndVaccination
public import Papers.arxiv_2411_05369.EndemicPersistence
public import Papers.arxiv_2411_05369.FluctuationBounds

/-!
# Appendix Supporting Lemmas Recall and Non-Vacuity Witnesses (`arXiv:2411.05369`)

This module provides 1-to-1 recalls inside `namespace Papers.arxiv_2411_05369` of the four
supporting lemmas stated in Appendix A.1 of Balogh and Oraby (`arXiv:2411.05369`, `main_2.tex`,
lines 989–1041), together with unconditional joint-hypothesis non-vacuity witnesses for Theorems
`\ref{thm:diseasefree}`, `\ref{thm23}`, and `\ref{thm24}`:

1. **Lemma `\ref{lHop}` (`\eqref{gen_LHospital}`, `main_2.tex:989-993`)**:
   generalized L'Hôpital `liminf` and `limsup` ratio inequalities (`lemma_lHop`, `lemma_lHop_real`).
2. **Lemma `\ref{ito}` (`main_2.tex:997-1015`)**:
   one-dimensional and multi-dimensional Itô formulas (`lemma_ito`, `lemma_ito_on`,
   `lemma_ito_multidim`).
3. **Lemma `\ref{martin}` (`main_2.tex:1019-1021`)**:
   strong law of large numbers for continuous local martingales and `L²`-bounded continuous
   martingales (`lemma_martin`, `lemma_martin_martingale`).
4. **Lemma `\ref{Ap1}` (`main_2.tex:1025-1041`)**:
   logarithmic-integral asymptotic comparison lower and upper bounds (`lemma_Ap1_ge`,
   `lemma_Ap1_le`).
5. **Unconditional non-vacuity witnesses**:
   `exists_thm_disease_free_witness` and `exists_thm23_thm24_witness`.

## Source correspondence

* `main_2.tex` (`arXiv:2411.05369`, Appendix `\ref{A.supp}`):
  * Lemma `\ref{lHop}` (`main_2.tex:989-993`): `lemma_lHop`, `lemma_lHop_real`.
  * Lemma `\ref{ito}` (`main_2.tex:997-1015`): `lemma_ito`, `lemma_ito_on`, `lemma_ito_multidim`.
  * Lemma `\ref{martin}` (`main_2.tex:1019-1021`): `lemma_martin`, `lemma_martin_martingale`.
  * Lemma `\ref{Ap1}` (`main_2.tex:1025-1041`): `lemma_Ap1_ge`, `lemma_Ap1_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology intervalIntegral
open TauCeti TauCeti.Probability
open scoped NNReal ENNReal Gradient RealInnerProductSpace

namespace Papers.arxiv_2411_05369

/-- **Appendix Lemma `\ref{lHop}` (`\eqref{gen_LHospital}`, `main_2.tex:989-993`, extended-real)**:
generalized L'Hôpital ratio bounds in `EReal` (Young, 1910). -/
theorem lemma_lHop {f f' g g' : ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ t ≥ t₀, HasDerivAt f (f' t) t) (hg : ∀ t ≥ t₀, HasDerivAt g (g' t) t)
    (hg'_pos : ∀ t ≥ t₀, 0 < g' t) (hg_pos : ∀ t ≥ t₀, 0 < g t)
    (hg_top : Tendsto g atTop atTop) :
    Filter.liminf (fun t ↦ ((f' t / g' t : ℝ) : EReal)) atTop ≤
      Filter.liminf (fun t ↦ ((f t / g t : ℝ) : EReal)) atTop ∧
    Filter.liminf (fun t ↦ ((f t / g t : ℝ) : EReal)) atTop ≤
      Filter.limsup (fun t ↦ ((f t / g t : ℝ) : EReal)) atTop ∧
    Filter.limsup (fun t ↦ ((f t / g t : ℝ) : EReal)) atTop ≤
      Filter.limsup (fun t ↦ ((f' t / g' t : ℝ) : EReal)) atTop :=
  ⟨Asymptotics.liminf_div_le_liminf_div_of_deriv hf hg hg'_pos hg_pos hg_top,
    Filter.liminf_le_limsup,
    Asymptotics.limsup_div_le_limsup_div_of_deriv hf hg hg'_pos hg_pos hg_top⟩

/-- **Appendix Lemma `\ref{lHop}` (`\eqref{gen_LHospital}`, `main_2.tex:989-993`, real-valued)**:
generalized L'Hôpital ratio bounds in `ℝ` under asymptotic boundedness. -/
theorem lemma_lHop_real {f f' g g' : ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ t ≥ t₀, HasDerivAt f (f' t) t) (hg : ∀ t ≥ t₀, HasDerivAt g (g' t) t)
    (hg'_pos : ∀ t ≥ t₀, 0 < g' t) (hg_pos : ∀ t ≥ t₀, 0 < g t)
    (hg_top : Tendsto g atTop atTop)
    (h_below_deriv : atTop.IsBoundedUnder (· ≥ ·) (fun t ↦ f' t / g' t))
    (h_above_ratio : atTop.IsBoundedUnder (· ≤ ·) (fun t ↦ f t / g t))
    (h_below_ratio : atTop.IsBoundedUnder (· ≥ ·) (fun t ↦ f t / g t))
    (h_above_deriv : atTop.IsBoundedUnder (· ≤ ·) (fun t ↦ f' t / g' t)) :
    Filter.liminf (fun t ↦ f' t / g' t) atTop ≤ Filter.liminf (fun t ↦ f t / g t) atTop ∧
    Filter.liminf (fun t ↦ f t / g t) atTop ≤ Filter.limsup (fun t ↦ f t / g t) atTop ∧
    Filter.limsup (fun t ↦ f t / g t) atTop ≤ Filter.limsup (fun t ↦ f' t / g' t) atTop :=
  ⟨Asymptotics.liminf_div_le_liminf_div_of_deriv_real
      hf hg hg'_pos hg_pos hg_top h_below_deriv h_above_ratio,
    Filter.liminf_le_limsup h_above_ratio h_below_ratio,
    Asymptotics.limsup_div_le_limsup_div_of_deriv_real
      hf hg hg'_pos hg_pos hg_top h_below_ratio h_above_deriv⟩

/-- **Appendix Lemma `\ref{ito}` (1D global `C²` Itô formula, `main_2.tex:997-1007`)**:
if `X` is a continuous Itô process `dX = μ dt + σ dW` and `F ∈ C²(ℝ, ℝ)`, then
`dF(X) = (F'(X) μ + (1/2) F''(X) σ²) dt + F'(X) σ dW`. -/
theorem lemma_ito {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X μ σ : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ W P X μ σ) {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    IsItoProcess ℱ W P (fun t ω ↦ F (X t ω))
      (fun t ω ↦ deriv F (X t ω) * μ t ω + (1 / 2) * deriv (deriv F) (X t ω) * (σ t ω) ^ 2)
      (fun t ω ↦ deriv F (X t ω) * σ t ω) :=
  hX.comp_contDiff hF

/-- **Appendix Lemma `\ref{ito}` (1D open-domain `C²` Itô formula, `main_2.tex:997-1007`)**:
pathwise integral form of Itô's formula for `F ∈ C²(U, ℝ)` when `X t ω ∈ U` almost surely. -/
theorem lemma_ito_on {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X μ σ : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ W P X μ σ) {U : Set ℝ} (hU : IsOpen U) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F U) (hXU : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ U) :
    (fun t ω ↦ F (X t ω)) ≡ᵐ[P] fun t ω ↦ F (X 0 ω) +
      (∫ s in Ioc 0 t, (deriv F (X s ω) * μ s ω +
        (1 / 2) * deriv (deriv F) (X s ω) * (σ s ω) ^ 2) ∂nnvolume) +
      hX.isFilteredPreBrownian.localItoIntegral (fun s ω ↦ deriv F (X s ω) * σ s ω) t ω :=
  hX.comp_contDiffOn_indist hU hF hXU

/-- **Appendix Lemma `\ref{ito}` (multi-dimensional `C²` Itô formula, `main_2.tex:1009-1015`)**:
for a `d`-dimensional continuous Brownian semimartingale `X` driven by independent filtered
Brownian motions `B` and `F ∈ C²(ℝᵈ, ℝ)`, `F(X_t) - F(X_0)` decomposes into the multi-driver
stochastic integral of `∇F(X)ᵀ σ` plus the Lebesgue integral of
`⟪∇F(X), b⟫ + (1/2) ∑_i (∇²F(X))_{ii} σ_i²`. -/
theorem lemma_ito_multidim {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hcB : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 2 F) (T : ℝ≥0)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {σ : Fin d → ℝ≥0 → Ω → ℝ}
    {b : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ i : Fin d, ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω i = X 0 ω i + (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (σ i) t ω +
        ∫ s in Iic t, b s ω i ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (X t ω) - F (X 0 ω) =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ (Iic T).indicator
          (fun _ ↦ ∇ F (predictableLeftSample X s ω') i * σ i s ω') s) t ω +
      ∫ s in Iic t, (⟪∇ F (X s ω), b s ω⟫ +
        (1 / 2) * ∑ i : Fin d, hessianMatrix F (X s ω) i i * (σ i s ω) ^ 2) ∂nnvolume :=
  hB.ito_formula_contDiff_euclidean hcB hF T hX_ad hX_cont hσ hb hX

/-- **Appendix Lemma `\ref{martin}` (`main_2.tex:1019-1021`, local martingale SLLN)**:
if `M` is a sample-path continuous local martingale with `M_0 = 0` and uniform linear
second-moment growth `E[M_{t ∧ τ_k}²] ≤ C t`, then `M_t / t → 0` almost surely as `t → ∞`. -/
theorem lemma_martin {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    (hloc : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (hM_sa : StronglyAdapted ℱ M) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hL2 : ∀ k : ℕ, ∀ t : ℝ≥0, MemLp (stoppedProcess M (hloc.localSeq k) t) 2 P)
    (hgrowth : ∃ C : ℝ, ∀ k : ℕ, ∀ t : ℝ≥0,
      ∫ ω, (stoppedProcess M (hloc.localSeq k) t ω) ^ 2 ∂P ≤ C * t) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ M t ω / (t : ℝ)) atTop (𝓝 0) :=
  ae_tendsto_div_id_zero_of_locally_martingale hloc hM_sa hc hM0 hL2 hgrowth

/-- **Appendix Lemma `\ref{martin}` (`main_2.tex:1019-1021`, `limsup` martingale SLLN)**:
if `M` is a sample-path continuous `L²` martingale with `M_0 = 0` and
`limsup_{n → ∞} E[M_n²] / n < ∞`, then `M_t / t → 0` almost surely as `t → ∞`. -/
theorem lemma_martin_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (hL2 : ∀ t : ℝ≥0, MemLp (M t) 2 P)
    (hlimsup : Filter.limsup
      (fun n : ℕ ↦ (((∫ ω, (M n ω) ^ 2 ∂P) / (n : ℝ) : ℝ) : EReal)) atTop < ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ M t ω / (t : ℝ)) atTop (𝓝 0) :=
  hM.ae_tendsto_div_id_zero_of_limsup hc hM0 hL2 hlimsup

/-- **Appendix Lemma `\ref{Ap1}` (`main_2.tex:1025-1030`, lower bound)**:
if `f` is continuous and positive on `[0, ∞)`, `a(t) / t → L > 0`, `b > 0`, and
`log f(t) ≥ a(t) - b ∫₀^t f(s) ds` for all `t ≥ 0`, then
`liminf_{t → ∞} (1/t) ∫₀^t f(s) ds ≥ L / b` (under asymptotic upper boundedness). -/
theorem lemma_Ap1_ge {f a : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_pos : ∀ t ≥ 0, 0 < f t)
    {L b : ℝ} (hL : 0 < L) (hb : 0 < b)
    (ha : Tendsto (fun t ↦ a t / t) atTop (𝓝 L))
    (hineq : ∀ t ≥ 0, a t - b * ∫ s in (0 : ℝ)..t, f s ≤ Real.log (f t))
    (h_above : atTop.IsBoundedUnder (· ≤ ·) (fun t ↦ (1 / t) * ∫ s in (0 : ℝ)..t, f s)) :
    L / b ≤ Filter.liminf (fun t ↦ (1 / t) * ∫ s in (0 : ℝ)..t, f s) atTop :=
  Asymptotics.liminf_avg_integral_ge_of_log_le_real hf_cont hf_pos hL hb ha hineq h_above

/-- **Appendix Lemma `\ref{Ap1}` (`main_2.tex:1025-1030`, upper bound)**:
if `f` is continuous and positive on `[0, ∞)`, `a(t) / t → L > 0`, `b > 0`, and
`log f(t) ≤ a(t) - b ∫₀^t f(s) ds` for all `t ≥ 0`, then
`limsup_{t → ∞} (1/t) ∫₀^t f(s) ds ≤ L / b`. -/
theorem lemma_Ap1_le {f a : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_pos : ∀ t ≥ 0, 0 < f t)
    {L b : ℝ} (hL : 0 < L) (hb : 0 < b)
    (ha : Tendsto (fun t ↦ a t / t) atTop (𝓝 L))
    (hineq : ∀ t ≥ 0, Real.log (f t) ≤ a t - b * ∫ s in (0 : ℝ)..t, f s) :
    Filter.limsup (fun t ↦ (1 / t) * ∫ s in (0 : ℝ)..t, f s) atTop ≤ L / b :=
  Asymptotics.limsup_avg_integral_le_of_log_le_real hf_cont hf_pos hL hb ha hineq

private lemma isStronglyPredictable_fst_comp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {g : ℝ≥0 → ℝ} (hg : Continuous g) :
    IsStronglyPredictable ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ g t) := by
  have hfst : Measurable[ℱ.predictable, inferInstance] (Prod.fst : ℝ≥0 × Ω → ℝ≥0) := by
    rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map,
      BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Ioi (α := ℝ≥0)]
    refine MeasurableSpace.generateFrom_le fun s ⟨a, ha⟩ ↦ ?_
    subst ha
    rw [MeasurableSpace.map_def]
    have hpre : (Prod.fst : ℝ≥0 × Ω → ℝ≥0) ⁻¹' Ioi a = Ioi a ×ˢ univ := by ext ⟨t, ω⟩; simp
    rw [hpre]
    exact measurableSet_predictable_Ioi_prod (𝓕 := ℱ) (i := a) MeasurableSet.univ
  exact (hg.measurable.comp hfst).stronglyMeasurable

private lemma integrableOn_Ioc_nnvolume_of_continuous {g : ℝ → ℝ} (hg : Continuous g) (T : ℝ≥0) :
    IntegrableOn (fun s : ℝ≥0 ↦ g (s : ℝ)) (Ioc 0 T) nnvolume := by
  have hsub : Ioc (0 : ℝ) (T : ℝ) ⊆ range ((↑) : ℝ≥0 → ℝ) := fun u hu ↦ ⟨⟨u, hu.1.le⟩, rfl⟩
  have hmap : (nnvolume.restrict (Ioc 0 T)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (0 : ℝ) (T : ℝ)) := by
    rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap,
      Measure.restrict_restrict NNReal.isClosedEmbedding_coe.isClosed_range.measurableSet,
      inter_eq_right.mpr hsub]
  have hint_vol : IntegrableOn g (Ioc (0 : ℝ) (T : ℝ)) volume :=
    hg.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [IntegrableOn, ← hmap,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff] at hint_vol
  exact hint_vol

/-- **Non-vacuous witness for `thm_disease_free` (both `(C.I)` and `(C.II)`)**:
on a nontrivial probability space, there exist coupled SIR-replicator solutions with `0 < I t ω`
everywhere satisfying `(C.I)` (`σ₁² / β > max 1 (R₀ / 2)`) and `(C.II)` (`R₀^s < 1 ∧ σ₁² ≤ β`). -/
theorem exists_thm_disease_free_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W₁ W₂ : ℝ≥0 → Ω → ℝ) (p₁ p₂ : ModelParams) (S I x : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < I t ω) ∧
      IsCoupledSIRSolution ℱ P W₁ W₂ p₁ S I x ∧
      p₁.σ₁ ^ 2 / p₁.β > max 1 (p₁.R₀ / 2) ∧
      IsCoupledSIRSolution ℱ P W₁ W₂ p₂ S I x ∧
      p₂.R₀s < 1 ∧ p₂.σ₁ ^ 2 ≤ p₂.β := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hW, hNontriv, hItoSq, _⟩ := exists_isItoProcess_brownian_sq
  have hcW := hItoSq.ae_continuous_W
  let S : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 0
  let I : ℝ≥0 → Ω → ℝ := fun t _ ↦ (1 / 2 : ℝ) * Real.exp (-2 * (t : ℝ))
  let x : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 1
  have hI_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < I t ω := .of_forall fun _ t ↦ by
    dsimp only [I]; positivity
  have hI_cont_det : Continuous (fun t : ℝ≥0 ↦ (1 / 2 : ℝ) * Real.exp (-2 * (t : ℝ))) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val))
  have mkSol : ∀ p : ModelParams, p.μ = 1 → p.γ = 1 →
      IsCoupledSIRSolution ℱ P W W p S I x := fun p hμ hγ ↦ by
    have hdI : (fun t ω ↦ p.sirDriftI (S t ω) (I t ω) (x t ω)) =
        fun (t : ℝ≥0) (_ : Ω) ↦ -Real.exp (-2 * (t : ℝ)) := by
      ext t ω; simp [S, I, ModelParams.sirDriftI_def, hμ, hγ]; ring
    have hsI : (fun t ω ↦ p.sirDiffI (S t ω) (I t ω) (x t ω)) = 0 := by
      ext t ω; simp [S, ModelParams.sirDiffI_def]
    have hI_ito : IsItoProcess ℱ W P I
        (fun t ω ↦ p.sirDriftI (S t ω) (I t ω) (x t ω))
        (fun t ω ↦ p.sirDiffI (S t ω) (I t ω) (x t ω)) := by
      rw [hdI, hsI]
      have hI_pred : IsStronglyPredictable ℱ I :=
        isStronglyPredictable_fst_comp ℱ hI_cont_det
      have hb_pred : IsStronglyPredictable ℱ
          (fun (t : ℝ≥0) (_ : Ω) ↦ -Real.exp (-2 * (t : ℝ))) :=
        isStronglyPredictable_fst_comp ℱ
          (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).neg
      have hb_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
          IntegrableOn (fun s : ℝ≥0 ↦ -Real.exp (-2 * (s : ℝ))) (Ioc 0 T) nnvolume :=
        .of_forall fun _ ↦
          integrableOn_Ioc_nnvolume_of_continuous
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg
      refine ⟨hW, hcW, hI_pred, .of_forall fun _ ↦ hI_cont_det, hb_pred, hb_int,
        ⟨stronglyMeasurable_const, .of_forall fun _ _ ↦ MemLp.zero⟩, ?_⟩
      filter_upwards [hW.localItoIntegral_zero_indist hcW] with ω hz t
      simp only [hz t, Pi.zero_apply, add_zero]
      have hsub : Ioc (0 : ℝ) (t : ℝ) ⊆ range ((↑) : ℝ≥0 → ℝ) := fun u hu ↦ ⟨⟨u, hu.1.le⟩, rfl⟩
      have hmap : (nnvolume.restrict (Ioc 0 t)).map ((↑) : ℝ≥0 → ℝ) =
          volume.restrict (Ioc (0 : ℝ) (t : ℝ)) := by
        rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc,
          NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap,
          Measure.restrict_restrict NNReal.isClosedEmbedding_coe.isClosed_range.measurableSet,
          inter_eq_right.mpr hsub]
      have h1 := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
        (μ := nnvolume.restrict (Ioc 0 t)) (g := fun s : ℝ ↦ -Real.exp (-2 * s))
      have hint_eq : ∫ s in Ioc 0 t, -Real.exp (-2 * (s : ℝ)) ∂nnvolume =
          ∫ s in (0 : ℝ)..(t : ℝ), -Real.exp (-2 * s) := by
        rw [hmap, ← intervalIntegral.integral_of_le t.coe_nonneg] at h1
        exact (MeasureTheory.integral_congr_ae (.of_forall fun s ↦ by simp)).trans h1.symm
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) (t : ℝ),
          HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-2 * u)) (-Real.exp (-2 * s)) s :=
        fun s _ ↦ by
          have hd : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-2 * u))
              ((1 / 2 : ℝ) * (-2 * Real.exp (-2 * s))) s := by
            simpa [mul_comm] using
              (((hasDerivAt_id s).const_mul (-2 : ℝ)).exp).const_mul (1 / 2 : ℝ)
          convert hd using 1; ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).neg.intervalIntegrable 0 t)
      rw [hint_eq, hftc]
      dsimp only [I]
      simp only [NNReal.coe_zero, mul_zero, Real.exp_zero, mul_one]
      ring
    refine ⟨hW, hW, hcW, hcW, ?_, hI_ito, ?_, ?_⟩
    · have hdS : (fun t ω ↦ p.sirDriftS (S t ω) (I t ω) (x t ω)) = 0 := by
        ext t ω; simp [S, x, ModelParams.sirDriftS_def]
      have hsS : (fun t ω ↦ p.sirDiffS (S t ω) (I t ω) (x t ω)) = 0 := by
        ext t ω; simp [S, ModelParams.sirDiffS_def]
      rw [hdS, hsS]
      exact IsItoProcess.const hW hcW (stronglyMeasurable_const (b := (0 : ℝ)))
    · have hdX : (fun t ω ↦ p.sirDriftX (S t ω) (I t ω) (x t ω)) = 0 := by
        ext t ω; simp [x, ModelParams.sirDriftX_def]
      have hsX : (fun t ω ↦ p.sirDiffX (S t ω) (I t ω) (x t ω)) = 0 := by
        ext t ω; simp [x, ModelParams.sirDiffX_def]
      rw [hdX, hsX]
      exact IsItoProcess.const hW hcW (stronglyMeasurable_const (b := (1 : ℝ)))
    · refine .of_forall fun _ t ↦ ?_
      rw [mem_invariantSimplex_iff]
      dsimp only [S, I, x]
      have hexp_pos : 0 < Real.exp (-2 * (t : ℝ)) := Real.exp_pos _
      have hexp_le : Real.exp (-2 * (t : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) t.coe_nonneg)
      exact ⟨le_rfl, mul_nonneg (by norm_num) hexp_pos.le, by linarith, zero_le_one, le_rfl⟩
  let p₁ : ModelParams :=
    { μ := 1, β := 1, γ := 1, κ := 1, ω := 0, δ := 0, σ₁ := 2, σ₂ := 1, σ₃ := 1,
      hμ := by norm_num, hβ := by norm_num, hγ := by norm_num, hκ := by norm_num,
      hσ₁ := by norm_num, hσ₂ := by norm_num, hσ₃ := by norm_num }
  let p₂ : ModelParams :=
    { μ := 1, β := 1, γ := 1, κ := 1, ω := 0, δ := 0, σ₁ := 1, σ₂ := 1, σ₃ := 1,
      hμ := by norm_num, hβ := by norm_num, hγ := by norm_num, hκ := by norm_num,
      hσ₁ := by norm_num, hσ₂ := by norm_num, hσ₃ := by norm_num }
  refine ⟨Ω, mΩ, P, hP, ℱ, W, W, p₁, p₂, S, I, x, hNontriv, hI_pos,
    mkSol p₁ rfl rfl, ?_, mkSol p₂ rfl rfl, ?_, ?_⟩
  · simp [p₁, ModelParams.R₀_def, gt_iff_lt, max_lt_iff]; norm_num
  · simp [p₂, ModelParams.R₀s_def]; norm_num
  · simp [p₂]

/-- **Non-vacuous witness for `thm23_endemic4`, `thm23_endemic5`, and `thm24`**:
on a nontrivial probability space, there exist parameters `p` (`1 < p.R₀s`,
`p.σ₁ ^ 2 / p.β < p.R₀ / 2`, `p.σ₁ = 0`), a coupled SIR-replicator solution `(S, I, x)` with
`0 < I t ω` everywhere, and `x₀ < 1 - 1 / p.R₀s` such that `timeAvg x → x₀` almost surely. -/
theorem exists_thm23_thm24_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W₁ W₂ : ℝ≥0 → Ω → ℝ) (p : ModelParams) (S I x : ℝ≥0 → Ω → ℝ) (x₀ : ℝ),
      Nontrivial Ω ∧
      IsCoupledSIRSolution ℱ P W₁ W₂ p S I x ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < I t ω) ∧
      1 < p.R₀s ∧
      p.σ₁ ^ 2 / p.β < p.R₀ / 2 ∧
      p.σ₁ = 0 ∧
      x₀ < 1 - 1 / p.R₀s ∧
      ∀ᵐ ω ∂P, Tendsto (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ x s.toNNReal ω) (T : ℝ))
        atTop (𝓝 x₀) := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hW, hNontriv, hItoSq, _⟩ := exists_isItoProcess_brownian_sq
  have hcW := hItoSq.ae_continuous_W
  let p : ModelParams :=
    { μ := 1, β := 16, γ := 1, κ := 1, ω := 0, δ := -1, σ₁ := 0, σ₂ := 0, σ₃ := 0,
      hμ := by norm_num, hβ := by norm_num, hγ := by norm_num, hκ := by norm_num,
      hσ₁ := by norm_num, hσ₂ := by norm_num, hσ₃ := by norm_num }
  let S : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 1 / 8
  let I : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 3 / 20
  let x : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 23 / 40
  let x₀ : ℝ := 23 / 40
  have hdS : (fun t ω ↦ p.sirDriftS (S t ω) (I t ω) (x t ω)) = 0 := by
    ext t ω; simp [p, S, I, x, ModelParams.sirDriftS_def]; norm_num
  have hdI : (fun t ω ↦ p.sirDriftI (S t ω) (I t ω) (x t ω)) = 0 := by
    ext t ω; simp [p, S, I, x, ModelParams.sirDriftI_def]; norm_num
  have hdX : (fun t ω ↦ p.sirDriftX (S t ω) (I t ω) (x t ω)) = 0 := by
    ext t ω; simp [p, S, I, x, ModelParams.sirDriftX_def]; norm_num
  have hsS : (fun t ω ↦ p.sirDiffS (S t ω) (I t ω) (x t ω)) = 0 := by
    ext t ω; simp [p, S, I, x, ModelParams.sirDiffS_def]
  have hsI : (fun t ω ↦ p.sirDiffI (S t ω) (I t ω) (x t ω)) = 0 := by
    ext t ω; simp [p, S, I, x, ModelParams.sirDiffI_def]
  have hsX : (fun t ω ↦ p.sirDiffX (S t ω) (I t ω) (x t ω)) = 0 := by
    ext t ω; simp [p, S, I, x, ModelParams.sirDiffX_def]
  have hsol : IsCoupledSIRSolution ℱ P W W p S I x :=
    { hW₁ := hW, hW₂ := hW, hW₁_cont := hcW, hW₂_cont := hcW,
      hS_ito := by rw [hdS, hsS]; exact IsItoProcess.const hW hcW stronglyMeasurable_const,
      hI_ito := by rw [hdI, hsI]; exact IsItoProcess.const hW hcW stronglyMeasurable_const,
      hx_ito := by rw [hdX, hsX]; exact IsItoProcess.const hW hcW stronglyMeasurable_const,
      ae_in_simplex := .of_forall fun _ _ ↦ by
        rw [mem_invariantSimplex_iff]; dsimp only [S, I, x]; norm_num }
  have hx_tendsto : ∀ᵐ ω ∂P,
      Tendsto (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ x s.toNNReal ω) (T : ℝ)) atTop (𝓝 x₀) := by
    refine .of_forall fun _ ↦ tendsto_const_nhds.congr'
      ((eventually_ge_atTop (1 : ℝ≥0)).mono fun T hT ↦ ?_)
    have hT_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hT)
    dsimp only [x, x₀]
    rw [timeAvg_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [hT_pos.ne']
  refine ⟨Ω, mΩ, P, hP, ℱ, W, W, p, S, I, x, x₀, hNontriv, hsol,
    .of_forall fun _ _ ↦ by norm_num [I], ?_, ?_, rfl, ?_, hx_tendsto⟩
  · simp only [p, ModelParams.R₀s_def]; norm_num
  · simp only [p, ModelParams.R₀_def]; norm_num
  · simp only [p, x₀, ModelParams.R₀s_def]; norm_num

end Papers.arxiv_2411_05369

end
end
