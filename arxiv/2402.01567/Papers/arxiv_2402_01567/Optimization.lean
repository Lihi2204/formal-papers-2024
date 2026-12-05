module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Zhiyu Zhang, Yunbum Kook, Yan
   Dai, "Understanding Adam Optimizer via Online Learning of Updates: Adam is FTRL in Disguise",
   arXiv:2402.01567 (v1), https://arxiv.org/abs/2402.01567. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Uniform
public import PaperLib.Probability.Independence.IIDSample
public import Papers.arxiv_2402_01567.Defs
public import Papers.arxiv_2402_01567.AdamFtrl

/-!
# Stochastic Optimization Guarantees via Online Learning of Updates (`arXiv:2402.01567v1`)

Formalizes the Online Learning of Updates (OLU) stochastic nonconvex optimization reduction from
Ahn, Zhang, Kook, and Dai (`arXiv:2402.01567v1`) for `C^1` objectives `F : ℝ^d → ℝ` and the
regularized sparse hinge-loss landscape, proved under standard Lean axioms.

## Source correspondence & errata

- `main_ICML.tex` `\label{thm:informal}` (L203–205): `thm_informal_optimization_bound`,
  `thm_informal_optimization_compare`.
- `main_ICML.tex` `\label{sec:optimization}` (L490–523), `\label{thm:guarantee}` (L501–512),
  `\label{pf:thm:guarantee}` (L1142–1153): `sub_eq_integral_gradient_segment`,
  `isUniform_Icc_zero_one_iff_hasLaw`, `isIIDSample_prod_uniform_iff`, `integrable_oluIter_obj`,
  `thm_guarantee`, `integrable_oluStep_of_bounded`, `thm_guarantee_nonconvex_witness`.
- `main_ICML.tex` `\label{sec:concrete}` (L555–596), `\label{fig:hinge}` (L563–582):
  `regHingeLoss`, `sparseHingeLoss`, `regHingeLoss_isMinOn_univ_iff`,
  `sparseHingeLoss_coord_isMinOn_univ_iff`.
- **Errata (`\label{thm:guarantee}`, L505)**: L505 writes `g_t = g(w_{t - 1} + s_t Δ_t, z_t)`,
  whereas `\label{pf:thm:guarantee}` (L1150) uses causal `g_t = g(w_{t - 1} + s_t Δ_{t - 1}, z_t)`
  (`oluGrad`); see `README.md#formalization-notes` and
  `counterexample_thm_guarantee_unshifted_update`.
-/

public section

namespace Papers.arxiv_2402_01567

open MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace ENNReal

/-! ### Directional fundamental theorem of calculus & law bridges -/

/-- Directional fundamental theorem of calculus along `[x, x + Δ]` for a `C^1` function
`F : EuclideanSpace ℝ (Fin d) → ℝ`. -/
theorem sub_eq_integral_gradient_segment {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 1 F) (x Δ : EuclideanSpace ℝ (Fin d)) :
    F (x + Δ) - F x = ∫ s in Set.Icc (0 : ℝ) 1, ⟪gradient F (x + s • Δ), Δ⟫_ℝ := by
  have hF_diff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ F (x + r • Δ)) ⟪gradient F (x + s • Δ), Δ⟫_ℝ s := fun s _ ↦ by
    rw [inner_gradient_left]
    exact (hF_diff (x + s • Δ)).hasFDerivAt.comp_hasDerivAt s
      ((by simpa [one_smul] using (hasDerivAt_id s).smul_const Δ :
        HasDerivAt (fun r : ℝ ↦ r • Δ) Δ s).const_add x)
  have hcont : Continuous (fun s : ℝ ↦ ⟪gradient F (x + s • Δ), Δ⟫_ℝ) :=
    (funext fun _ ↦ inner_gradient_left : (fun s : ℝ ↦ ⟪gradient F (x + s • Δ), Δ⟫_ℝ) =
      fun s : ℝ ↦ fderiv ℝ F (x + s • Δ) Δ) ▸ ((hF.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  simp only [one_smul, zero_smul, add_zero] at hftc
  rw [← hftc, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

private instance instIsProbabilityMeasure_restrict_Icc_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨?_⟩; rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num

/-- `X` is uniformly distributed on `[0, 1]` iff it has law `volume.restrict (Set.Icc 0 1)`. -/
theorem isUniform_Icc_zero_one_iff_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} : MeasureTheory.pdf.IsUniform X (Set.Icc (0 : ℝ) 1) P ↔
      HasLaw X (volume.restrict (Set.Icc (0 : ℝ) 1)) P := by
  change HasLaw X (ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) 1)) P ↔ _
  have hvol : volume (Set.Icc (0 : ℝ) 1) = 1 := by rw [Real.volume_Icc]; norm_num
  rw [ProbabilityTheory.cond, hvol, inv_one, one_smul]

/-- Two-way bridge between `IsIIDSample` of `t ↦ (s t, z t)` under
`(volume.restrict (Set.Icc 0 1)).prod ν` and round-wise `iIndepFun`, within-round `IndepFun`,
measurability, `IsUniform (s t) [0, 1]`, and `HasLaw (z t) ν`. -/
theorem isIIDSample_prod_uniform_iff {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Z} [IsProbabilityMeasure ν]
    (s : ℕ → Ω → ℝ) (z : ℕ → Ω → Z) :
    IsIIDSample (fun t ω ↦ (s t ω, z t ω)) ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν) P ↔
      iIndepFun (fun t ω ↦ (s t ω, z t ω)) P ∧ (∀ t, IndepFun (s t) (z t) P) ∧
        (∀ t, Measurable (s t)) ∧ (∀ t, Measurable (z t)) ∧
        (∀ t, MeasureTheory.pdf.IsUniform (s t) (Set.Icc (0 : ℝ) 1) P) ∧
        (∀ t, HasLaw (z t) ν P) := by
  let μS := volume.restrict (Set.Icc (0 : ℝ) 1)
  refine ⟨fun h ↦ ?_, fun ⟨hseq, hpair, hs_m, hz_m, hs_u, hz_l⟩ ↦
    isIIDSample_iff.mpr ⟨hseq, fun t ↦ (hs_m t).prodMk (hz_m t), fun t ↦
      ((indepFun_iff_hasLaw_prodMk_prod (isUniform_Icc_zero_one_iff_hasLaw.mp (hs_u t))
        (hz_l t)).mp (hpair t)).map_eq⟩⟩
  have hs_l : ∀ t, HasLaw (s t) μS P := fun t ↦
    ({ aemeasurable := measurable_fst.aemeasurable, map_eq := Measure.fst_prod } :
      HasLaw Prod.fst μS (μS.prod ν)).fun_comp (h.hasLaw t)
  have hz_l : ∀ t, HasLaw (z t) ν P := fun t ↦
    ({ aemeasurable := measurable_snd.aemeasurable, map_eq := Measure.snd_prod } :
      HasLaw Prod.snd ν (μS.prod ν)).fun_comp (h.hasLaw t)
  exact ⟨h.iIndepFun, fun t ↦ (indepFun_iff_hasLaw_prodMk_prod (hs_l t) (hz_l t)).mpr (h.hasLaw t),
    fun t ↦ (h.measurable t).fst, fun t ↦ (h.measurable t).snd,
    fun t ↦ isUniform_Icc_zero_one_iff_hasLaw.mpr (hs_l t), hz_l⟩

/-! ### Causal prefix measurability and main stochastic OLU optimization guarantee -/

private noncomputable def oluPrefixState {d : ℕ} {Z : Type*}
    (gradOracle : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (learner : OnlineLearner d) (w₀ : EuclideanSpace ℝ (Fin d)) :
    (t : ℕ) → (Fin t → ℝ × Z) → EuclideanSpace ℝ (Fin d) × (Fin t → EuclideanSpace ℝ (Fin d))
  | 0, _ => (w₀, Fin.elim0)
  | t + 1, sz =>
    let prev := oluPrefixState gradOracle learner w₀ t (fun j : Fin t ↦ sz ⟨j.val, by omega⟩)
    let Δ_t := learner t prev.2
    let g_next := gradOracle (prev.1 + (sz ⟨t, by omega⟩).1 • Δ_t) (sz ⟨t, by omega⟩).2
    (prev.1 + Δ_t, fun k : Fin (t + 1) ↦ if hk : k.val < t then prev.2 ⟨k.val, hk⟩ else g_next)

private theorem measurable_oluPrefixState {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {gradOracle : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (horacle_meas : Measurable (Function.uncurry gradOracle))
    {learner : OnlineLearner d} (hlearner_meas : ∀ t, Measurable (learner t))
    (w₀ : EuclideanSpace ℝ (Fin d)) : ∀ t : ℕ, Measurable (oluPrefixState gradOracle learner w₀ t)
  | 0 => measurable_const
  | t + 1 => by
    have hinit : Measurable (fun (sz : Fin (t + 1) → ℝ × Z) (j : Fin t) ↦ sz ⟨j.val, by omega⟩) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (⟨j.val, by omega⟩ : Fin (t + 1))
    have hprev := (measurable_oluPrefixState horacle_meas hlearner_meas w₀ t).comp hinit
    have hΔ := (hlearner_meas t).comp hprev.snd
    have hlast : Measurable (fun sz : Fin (t + 1) → ℝ × Z ↦ sz ⟨t, by omega⟩) :=
      measurable_pi_apply (⟨t, by omega⟩ : Fin (t + 1))
    have hg := horacle_meas.comp ((hprev.fst.add (hlast.fst.smul hΔ)).prodMk hlast.snd)
    refine (hprev.fst.add hΔ).prodMk (measurable_pi_iff.mpr fun k ↦ ?_)
    by_cases hk : k.val < t <;> simp only [hk, ↓reduceDIte]
    · exact (measurable_pi_apply ⟨k.val, hk⟩).comp hprev.snd
    · exact hg

private theorem oluPrefixState_eq {d : ℕ} {Z : Type*}
    (gradOracle : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (learner : OnlineLearner d) (w₀ : EuclideanSpace ℝ (Fin d)) (s : ℕ → ℝ) (z : ℕ → Z) :
    ∀ t : ℕ,
      (oluPrefixState gradOracle learner w₀ t (fun j : Fin t ↦ (s (j.val + 1), z (j.val + 1)))).1 =
        oluIter gradOracle learner w₀ s z t ∧
      ∀ j : Fin t, (oluPrefixState gradOracle learner w₀ t
        (fun k : Fin t ↦ (s (k.val + 1), z (k.val + 1)))).2 j =
          oluGrad gradOracle learner w₀ s z (j.val + 1)
  | 0 => ⟨by simp [oluPrefixState], fun j ↦ Fin.elim0 j⟩
  | t + 1 => by
    have ih := oluPrefixState_eq gradOracle learner w₀ s z t
    have hΔ : learner t (oluPrefixState gradOracle learner w₀ t
        (fun j : Fin t ↦ (s (j.val + 1), z (j.val + 1)))).2 =
          oluUpdate gradOracle learner w₀ s z t := by
      rw [funext ih.2, ← oluUpdate_eq_learner_oluGrad gradOracle learner w₀ s z t]
    refine ⟨by dsimp [oluPrefixState]; rw [hΔ, ih.1, ← oluIter_succ], fun k ↦ ?_⟩
    dsimp [oluPrefixState]; by_cases hk : k.val < t
    · simp [hk, ih.2 ⟨k.val, hk⟩]
    · simp [show k.val = t by omega, hΔ, ih.1]

private theorem exists_measurable_oluIterUpdate {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {gradOracle : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (horacle_meas : Measurable (Function.uncurry gradOracle))
    {learner : OnlineLearner d} (hlearner_meas : ∀ t, Measurable (learner t))
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∃ φ : (Fin t → ℝ × Z) → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      Measurable φ ∧ ∀ (s : ℕ → ℝ) (z : ℕ → Z),
        φ (fun j : Fin t ↦ (s (j.val + 1), z (j.val + 1))) =
          (oluIter gradOracle learner w₀ s z t, oluUpdate gradOracle learner w₀ s z t) := by
  refine ⟨fun sz ↦ let st := oluPrefixState gradOracle learner w₀ t sz; (st.1, learner t st.2),
    ?_, fun s z ↦ ?_⟩
  · have hst := measurable_oluPrefixState horacle_meas hlearner_meas w₀ t
    exact hst.fst.prodMk ((hlearner_meas t).comp hst.snd)
  · have h := oluPrefixState_eq gradOracle learner w₀ s z t
    dsimp; rw [h.1, funext h.2, ← oluUpdate_eq_learner_oluGrad gradOracle learner w₀ s z t]

section Guarantee

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
  {F : EuclideanSpace ℝ (Fin d) → ℝ}
  {gradOracle : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
  {learner : OnlineLearner d} (w₀ : EuclideanSpace ℝ (Fin d)) {s : ℕ → Ω → ℝ} {z : ℕ → Ω → Z}

private theorem oluStep_integrable_and_integral_eq
    (hF : ContDiff ℝ 1 F) (horacle_meas : Measurable (Function.uncurry gradOracle))
    (horacle_int : ∀ x, Integrable (gradOracle x) ν)
    (horacle_unbiased : ∀ x, ∫ z, gradOracle x z ∂ν = gradient F x)
    (hlearner_meas : ∀ t, Measurable (learner t))
    (hiid : IsIIDSample (fun t ω ↦ (s t ω, z t ω))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν) P) {t : ℕ}
    (hstep : Integrable (fun ω ↦
      ⟪oluGrad gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) (t + 1),
        oluUpdate gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) t⟫_ℝ) P) :
    Integrable (fun ω ↦ F (oluIter gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) (t + 1)) -
        F (oluIter gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) t)) P ∧
      ∫ ω, ⟪oluGrad gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) (t + 1),
          oluUpdate gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) t⟫_ℝ ∂P =
        ∫ ω, (F (oluIter gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) (t + 1)) -
          F (oluIter gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) t)) ∂P := by
  let μS : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let Yseq : ℕ → Ω → ℝ × Z := fun k ω ↦ (s (k + 1) ω, z (k + 1) ω)
  have hY_iid : IsIIDSample Yseq (μS.prod ν) P :=
    hiid.comp_injective (fun _ _ h ↦ Nat.add_right_cancel h)
  rcases exists_measurable_oluIterUpdate horacle_meas hlearner_meas w₀ t with ⟨φ, hφ_meas, hφ_eq⟩
  let X : Ω → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := fun ω ↦
    (oluIter gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) t,
      oluUpdate gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) t)
  have hX_eq : X = φ ∘ fun ω (j : Fin t) ↦ Yseq j ω := funext fun ω ↦ (hφ_eq _ _).symm
  have hX_meas : Measurable X :=
    hX_eq ▸ hφ_meas.comp (measurable_pi_iff.mpr fun j ↦ hY_iid.measurable j.val)
  have hXY_law : HasLaw (fun ω ↦ (X ω, Yseq t ω)) ((P.map X).prod (μS.prod ν)) P :=
    (indepFun_iff_hasLaw_prodMk_prod (hasLaw_map hX_meas.aemeasurable) (hY_iid.hasLaw t)).mp
      (hX_eq ▸ (hY_iid.iIndepFun.indepFun_prefix hY_iid.measurable t).comp hφ_meas measurable_id)
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr inferInstance
  let Ψ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × Z) → ℝ :=
    fun p ↦ ⟪gradOracle (p.1.1 + p.2.1 • p.1.2) p.2.2, p.1.2⟫_ℝ
  have hΨ_meas : Measurable Ψ := continuous_inner.measurable.comp ((horacle_meas.comp
    ((measurable_fst.fst.add (measurable_snd.fst.smul measurable_fst.snd)).prodMk
      measurable_snd.snd)).prodMk measurable_fst.snd)
  have hΨ_comp : (fun ω ↦ Ψ (X ω, Yseq t ω)) = fun ω ↦
      ⟪oluGrad gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) (t + 1),
        oluUpdate gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) t⟫_ℝ := by
    funext ω; simp [Ψ, X, Yseq]
  have hXY_meas : Measurable (fun ω ↦ (X ω, Yseq t ω)) := hX_meas.prodMk (hY_iid.measurable t)
  have hΨ_int : Integrable Ψ ((P.map X).prod (μS.prod ν)) := by
    rw [← hXY_law.map_eq, integrable_map_measure hΨ_meas.aestronglyMeasurable hXY_meas.aemeasurable]
    change Integrable (fun ω ↦ Ψ (X ω, Yseq t ω)) P; rwa [hΨ_comp]
  have hslice_eq : ∀ᵐ x ∂(P.map X),
      (∫ y : ℝ × Z, Ψ (x, y) ∂(μS.prod ν)) = F (x.1 + x.2) - F x.1 := by
    filter_upwards [hΨ_int.prod_right_ae] with x hx
    rw [MeasureTheory.integral_prod _ hx]
    have hinner : ∀ r : ℝ, (∫ ζ : Z, Ψ (x, (r, ζ)) ∂ν) = ⟪gradient F (x.1 + r • x.2), x.2⟫_ℝ :=
      fun r ↦ (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ real_inner_comm _ _)).trans
      (by rw [integral_inner (horacle_int (x.1 + r • x.2)) x.2, horacle_unbiased, real_inner_comm])
    simp_rw [hinner]; exact (sub_eq_integral_gradient_segment hF x.1 x.2).symm
  let Φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ F (x.1 + x.2) - F x.1
  have hΦ_meas : Measurable Φ := ((hF.continuous.comp (continuous_fst.add continuous_snd)).sub
    (hF.continuous.comp continuous_fst)).measurable
  have hΦ_int : Integrable (fun ω ↦ Φ (X ω)) P :=
    (integrable_map_measure hΦ_meas.aestronglyMeasurable hX_meas.aemeasurable).mp
      (hΨ_int.integral_prod_left.congr hslice_eq)
  have hΦ_comp : (fun ω ↦ Φ (X ω)) = fun ω ↦
      F (oluIter gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) (t + 1)) -
        F (oluIter gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) t) := by
    funext ω; simp [Φ, X]
  refine ⟨hΦ_comp ▸ hΦ_int, ?_⟩
  rw [← hΨ_comp, ← integral_map hXY_meas.aemeasurable hΨ_meas.aestronglyMeasurable, hXY_law.map_eq,
    MeasureTheory.integral_prod Ψ hΨ_int, integral_congr_ae hslice_eq,
    integral_map hX_meas.aemeasurable hΦ_meas.aestronglyMeasurable, hΦ_comp]

omit [IsProbabilityMeasure P] in
private theorem integrable_sum_finset {ι : Type*} (S : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ S, Integrable (f i) P) : Integrable (fun ω ↦ ∑ i ∈ S, f i ω) P := by
  classical induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr
      (Filter.Eventually.of_forall fun ω ↦ by simp [Finset.sum_insert ha])

private theorem integrable_and_guarantee_aux
    (hF : ContDiff ℝ 1 F) (horacle_meas : Measurable (Function.uncurry gradOracle))
    (horacle_int : ∀ x, Integrable (gradOracle x) ν)
    (horacle_unbiased : ∀ x, ∫ z, gradOracle x z ∂ν = gradient F x)
    (hlearner_meas : ∀ t, Measurable (learner t))
    (hiid : IsIIDSample (fun t ω ↦ (s t ω, z t ω))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν) P) :
    ∀ (T : ℕ),
      (∀ t < T, Integrable (fun ω ↦
        ⟪oluGrad gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) (t + 1),
          oluUpdate gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) t⟫_ℝ) P) →
      Integrable (fun ω ↦ F (oluIter gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) T)) P ∧
        ∀ u : ℕ → EuclideanSpace ℝ (Fin d),
          ∫ ω, F (oluIter gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) T) ∂P - F w₀ =
            ∫ ω, ((∑ t ∈ Finset.Icc 1 T,
                ⟪oluGrad gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) t, u (t - 1)⟫_ℝ) +
              dynamicRegret (oluGrad gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω))
                (oluUpdate gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω)) u T) ∂P
  | 0, _ => ⟨by simp, fun _ ↦ by simp⟩
  | T + 1, hstep_int => by
    have ih := integrable_and_guarantee_aux hF horacle_meas horacle_int horacle_unbiased
      hlearner_meas hiid T (fun t ht ↦ hstep_int t (Nat.lt_succ_of_lt ht))
    have htop := oluStep_integrable_and_integral_eq P ν w₀ hF horacle_meas horacle_int
      horacle_unbiased hlearner_meas hiid (hstep_int T (Nat.lt_succ_self T))
    have hInt_succ : Integrable (fun ω ↦
        F (oluIter gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) (T + 1))) P :=
      (ih.1.add htop.1).congr (Filter.Eventually.of_forall fun _ ↦ by dsimp; ring)
    refine ⟨hInt_succ, fun u ↦ ?_⟩
    have hsum_int : Integrable (fun ω ↦ ∑ t ∈ Finset.Icc 1 T,
        ⟪oluGrad gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) t,
          oluUpdate gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) (t - 1)⟫_ℝ) P :=
      integrable_sum_finset P (Finset.Icc 1 T) fun t ht ↦ by
        rcases Finset.mem_Icc.mp ht with ⟨ht1, _⟩
        simpa [Nat.sub_add_cancel ht1] using hstep_int (t - 1) (by omega)
    have ih_u := ih.2 u
    simp_rw [← oluObjective_eq, oluObjective_eq_sum_inner] at ih_u ⊢
    simp_rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 T), Nat.add_sub_cancel]
    rw [integral_add hsum_int (hstep_int T (Nat.lt_succ_self T)), ← ih_u, htop.2,
      integral_sub hInt_succ ih.1]; ring

/-- Integrability of the terminal objective value `F (w_T)` under the causal OLU rollout. -/
theorem integrable_oluIter_obj
    (hF : ContDiff ℝ 1 F) (horacle_meas : Measurable (Function.uncurry gradOracle))
    (horacle_int : ∀ x, Integrable (gradOracle x) ν)
    (horacle_unbiased : ∀ x, ∫ z, gradOracle x z ∂ν = gradient F x)
    (hlearner_meas : ∀ t, Measurable (learner t))
    (hiid : IsIIDSample (fun t ω ↦ (s t ω, z t ω))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν) P) {T : ℕ}
    (hstep_int : ∀ t < T, Integrable (fun ω ↦
      ⟪oluGrad gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) (t + 1),
        oluUpdate gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) t⟫_ℝ) P) :
    Integrable (fun ω ↦
      F (oluIter gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) T)) P :=
  (integrable_and_guarantee_aux P ν w₀ hF horacle_meas horacle_int horacle_unbiased hlearner_meas
    hiid T hstep_int).1

/-- **Importance of dynamic regret in Online Learning of Updates (OLU)**: for any `C^1` objective
`F : ℝ^d → ℝ`, unbiased stochastic gradient oracle `gradOracle`, measurable causal online learner
`learner`, i.i.d. samples `s_t ~ Unif([0, 1])` and `z_t ~ ν`, horizon `T`, and comparator sequence
`u`, `𝔼[F(w_T)] - F(w_0) = 𝔼[∑_{t = 1}^T ⟪g_t, u_{t - 1}⟫ + R_T(u_{0 : T - 1})]`. -/
theorem thm_guarantee
    (hF : ContDiff ℝ 1 F) (horacle_meas : Measurable (Function.uncurry gradOracle))
    (horacle_int : ∀ x, Integrable (gradOracle x) ν)
    (horacle_unbiased : ∀ x, ∫ z, gradOracle x z ∂ν = gradient F x)
    (hlearner_meas : ∀ t, Measurable (learner t))
    (hiid : IsIIDSample (fun t ω ↦ (s t ω, z t ω))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν) P) {T : ℕ}
    (hstep_int : ∀ t < T, Integrable (fun ω ↦
      ⟪oluGrad gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) (t + 1),
        oluUpdate gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) t⟫_ℝ) P)
    (u : ℕ → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, F (oluIter gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) T) ∂P - F w₀ =
      ∫ ω, ((∑ t ∈ Finset.Icc 1 T,
          ⟪oluGrad gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) t, u (t - 1)⟫_ℝ) +
        dynamicRegret (oluGrad gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω))
          (oluUpdate gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω)) u T) ∂P :=
  (integrable_and_guarantee_aux P ν w₀ hF horacle_meas horacle_int horacle_unbiased hlearner_meas
    hiid T hstep_int).2 u

/-! ### Automatic step integrability & quantitative optimization bounds -/

omit [MeasurableSpace Z] in
private theorem norm_oluIter_le_of_step_bounds
    (gradOracle : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (learner : OnlineLearner d) (s : ℕ → ℝ) (z : ℕ → Z) (B : ℕ → ℝ) :
    ∀ (t : ℕ), (∀ k < t, ∀ hist, ‖learner k hist‖ ≤ B k) →
      ‖oluIter gradOracle learner w₀ s z t‖ ≤ ‖w₀‖ + ∑ k ∈ Finset.range t, B k
  | 0, _ => by simp
  | t + 1, hB => by
    have ih := norm_oluIter_le_of_step_bounds gradOracle learner s z B t
      (fun k hk ↦ hB k (Nat.lt_succ_of_lt hk))
    have hstep : ‖oluUpdate gradOracle learner w₀ s z t‖ ≤ B t := by
      rw [oluUpdate_eq_learner_oluGrad]; exact hB t (Nat.lt_succ_self t) _
    rw [oluIter_succ, Finset.sum_range_succ, ← add_assoc]
    exact (norm_add_le _ _).trans (add_le_add ih hstep)

private theorem integrable_oluStep_of_bounded_add_integrable
    (horacle_meas : Measurable (Function.uncurry gradOracle)) {K : Z → ℝ} (hK_int : Integrable K ν)
    (horacle_bound : ∀ R ≥ 0, ∃ M ≥ 0, ∀ x, ‖x‖ ≤ R → ∀ z, ‖gradOracle x z‖ ≤ M + K z)
    (hlearner_meas : ∀ t, Measurable (learner t))
    {T : ℕ} (hlearner_bound : ∀ t < T, ∃ B ≥ 0, ∀ hist, ‖learner t hist‖ ≤ B)
    (hiid : IsIIDSample (fun t ω ↦ (s t ω, z t ω))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν) P) :
    ∀ t < T, Integrable (fun ω ↦
      ⟪oluGrad gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) (t + 1),
        oluUpdate gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) t⟫_ℝ) P := by
  intro t ht
  let B : ℕ → ℝ := fun k ↦ if hk : k < T then (hlearner_bound k hk).choose else 0
  have hB0 : ∀ k ≤ t, 0 ≤ B k := fun k hk ↦ by
    simpa only [B, lt_of_le_of_lt hk ht, ↓reduceDIte] using
      (hlearner_bound k (lt_of_le_of_lt hk ht)).choose_spec.1
  have hB : ∀ k ≤ t, ∀ hist, ‖learner k hist‖ ≤ B k := fun k hk hist ↦ by
    simpa only [B, lt_of_le_of_lt hk ht, ↓reduceDIte] using
      (hlearner_bound k (lt_of_le_of_lt hk ht)).choose_spec.2 hist
  let R : ℝ := ‖w₀‖ + (∑ k ∈ Finset.range t, B k) + B t
  rcases horacle_bound R (add_nonneg (add_nonneg (norm_nonneg w₀) (Finset.sum_nonneg
    fun k hk ↦ hB0 k (Nat.le_of_lt (Finset.mem_range.mp hk)))) (hB0 t le_rfl)) with ⟨M, _, hM⟩
  rcases (isIIDSample_prod_uniform_iff s z).mp hiid with ⟨_, _, _, _, hs_unif, hz_law⟩
  have hs_law := isUniform_Icc_zero_one_iff_hasLaw.mp (hs_unif (t + 1))
  have hs_ae : ∀ᵐ ω ∂P, s (t + 1) ω ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_map_iff hs_law.aemeasurable measurableSet_Icc).mp
      (hs_law.map_eq.symm ▸ ae_restrict_mem measurableSet_Icc)
  rcases exists_measurable_oluIterUpdate horacle_meas hlearner_meas w₀ t with ⟨φ, hφ_meas, hφ_eq⟩
  let w := fun ω k ↦ oluIter gradOracle learner w₀ (fun j ↦ s j ω) (fun j ↦ z j ω) k
  let Δ := fun ω k ↦ oluUpdate gradOracle learner w₀ (fun j ↦ s j ω) (fun j ↦ z j ω) k
  let g := fun ω k ↦ oluGrad gradOracle learner w₀ (fun j ↦ s j ω) (fun j ↦ z j ω) k
  have hpair_meas : Measurable (fun ω ↦ (w ω t, Δ ω t)) :=
    (funext fun ω ↦ (hφ_eq _ _).symm : (fun ω ↦ (w ω t, Δ ω t)) =
      φ ∘ fun ω (j : Fin t) ↦ (s (j.val + 1) ω, z (j.val + 1) ω)) ▸
      hφ_meas.comp (measurable_pi_iff.mpr fun j ↦ hiid.measurable (j.val + 1))
  have hg_meas : Measurable (fun ω ↦ g ω (t + 1)) := by
    simp only [g, oluGrad_succ]
    exact horacle_meas.comp ((hpair_meas.fst.add
      ((hiid.measurable (t + 1)).fst.smul hpair_meas.snd)).prodMk (hiid.measurable (t + 1)).snd)
  refine (((integrable_const M).add ((hz_law (t + 1)).integrable_comp hK_int)).mul_const
      (B t)).mono'
    (continuous_inner.measurable.comp (hg_meas.prodMk hpair_meas.snd)).aestronglyMeasurable ?_
  filter_upwards [hs_ae] with ω ⟨hs0, hs1⟩
  have hw_le := norm_oluIter_le_of_step_bounds w₀ gradOracle learner
    (fun k ↦ s k ω) (fun k ↦ z k ω) B t (fun k hk ↦ hB k (Nat.le_of_lt hk))
  have hΔ_le : ‖Δ ω t‖ ≤ B t := by dsimp [Δ]; rw [oluUpdate_eq_learner_oluGrad]; exact hB t le_rfl _
  have hsmul_le : ‖s (t + 1) ω • Δ ω t‖ ≤ 1 * B t := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (abs_le.mpr ⟨by linarith, hs1⟩) hΔ_le (norm_nonneg _) zero_le_one
  have hq_le : ‖w ω t + s (t + 1) ω • Δ ω t‖ ≤ R := by
    simpa [R] using (norm_add_le _ _).trans (add_le_add hw_le hsmul_le)
  have hg_le : ‖g ω (t + 1)‖ ≤ M + K (z (t + 1) ω) := by
    dsimp [g]; rw [oluGrad_succ]; exact hM _ hq_le (z (t + 1) ω)
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul hg_le hΔ_le (norm_nonneg _) ((norm_nonneg _).trans hg_le))

/-- Bounded-learner integrability helper: if `learner` has uniformly bounded outputs and
`gradOracle` is bounded on bounded `x`-balls uniformly in `z`, every OLU step is `P`-integrable. -/
theorem integrable_oluStep_of_bounded
    (horacle_meas : Measurable (Function.uncurry gradOracle))
    (horacle_bound : ∀ R ≥ 0, ∃ M ≥ 0, ∀ x, ‖x‖ ≤ R → ∀ z, ‖gradOracle x z‖ ≤ M)
    (hlearner_meas : ∀ t, Measurable (learner t))
    (hlearner_bound : ∃ B ≥ 0, ∀ t hist, ‖learner t hist‖ ≤ B)
    (hiid : IsIIDSample (fun t ω ↦ (s t ω, z t ω))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν) P) (T : ℕ) :
    ∀ t < T, Integrable (fun ω ↦
      ⟪oluGrad gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) (t + 1),
        oluUpdate gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) t⟫_ℝ) P := by
  rcases hlearner_bound with ⟨B, hB0, hB⟩
  refine integrable_oluStep_of_bounded_add_integrable P ν w₀ horacle_meas (integrable_const (0 : ℝ))
    (fun R hR ↦ ?_) hlearner_meas (fun t _ ↦ ⟨B, hB0, hB t⟩) hiid
  rcases horacle_bound R hR with ⟨M, hM0, hM⟩
  exact ⟨M, hM0, fun x hx z ↦ by simpa using hM x hx z⟩

/-- Quantitative optimization guarantee from an upper bound `B` on the expected OLU objective. -/
theorem thm_informal_optimization_bound
    (hF : ContDiff ℝ 1 F) (horacle_meas : Measurable (Function.uncurry gradOracle))
    (horacle_int : ∀ x, Integrable (gradOracle x) ν)
    (horacle_unbiased : ∀ x, ∫ z, gradOracle x z ∂ν = gradient F x)
    (hlearner_meas : ∀ t, Measurable (learner t))
    (hiid : IsIIDSample (fun t ω ↦ (s t ω, z t ω))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν) P) {T : ℕ}
    (hstep_int : ∀ t < T, Integrable (fun ω ↦
      ⟪oluGrad gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) (t + 1),
        oluUpdate gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) t⟫_ℝ) P)
    {u : ℕ → EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hbound : ∫ ω, ((∑ t ∈ Finset.Icc 1 T,
          ⟪oluGrad gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) t, u (t - 1)⟫_ℝ) +
        dynamicRegret (oluGrad gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω))
          (oluUpdate gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω)) u T) ∂P ≤ B) :
    ∫ ω, F (oluIter gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) T) ∂P - F w₀ ≤ B := by
  rwa [thm_guarantee P ν w₀ hF horacle_meas horacle_int horacle_unbiased hlearner_meas hiid
    hstep_int u]

/-- Optimization comparison between two causal online learners `learner₁` and `learner₂`:
`𝔼[F(w_{1, T})] ≤ 𝔼[F(w_{2, T})]` iff `learner₁` has no larger expected `oluObjective`. -/
theorem thm_informal_optimization_compare
    (hF : ContDiff ℝ 1 F) (horacle_meas : Measurable (Function.uncurry gradOracle))
    (horacle_int : ∀ x, Integrable (gradOracle x) ν)
    (horacle_unbiased : ∀ x, ∫ z, gradOracle x z ∂ν = gradient F x)
    {learner₁ learner₂ : OnlineLearner d}
    (hlearner₁_meas : ∀ t, Measurable (learner₁ t)) (hlearner₂_meas : ∀ t, Measurable (learner₂ t))
    (hiid : IsIIDSample (fun t ω ↦ (s t ω, z t ω))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν) P) {T : ℕ}
    (hstep₁_int : ∀ t < T, Integrable (fun ω ↦
      ⟪oluGrad gradOracle learner₁ w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) (t + 1),
        oluUpdate gradOracle learner₁ w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) t⟫_ℝ) P)
    (hstep₂_int : ∀ t < T, Integrable (fun ω ↦
      ⟪oluGrad gradOracle learner₂ w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) (t + 1),
        oluUpdate gradOracle learner₂ w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) t⟫_ℝ) P)
    (u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin d)) :
    (∫ ω, F (oluIter gradOracle learner₁ w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) T) ∂P ≤
        ∫ ω, F (oluIter gradOracle learner₂ w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) T) ∂P) ↔
      ∫ ω, oluObjective (oluGrad gradOracle learner₁ w₀ (fun k ↦ s k ω) (fun k ↦ z k ω))
          (oluUpdate gradOracle learner₁ w₀ (fun k ↦ s k ω) (fun k ↦ z k ω)) u₁ T ∂P ≤
        ∫ ω, oluObjective (oluGrad gradOracle learner₂ w₀ (fun k ↦ s k ω) (fun k ↦ z k ω))
          (oluUpdate gradOracle learner₂ w₀ (fun k ↦ s k ω) (fun k ↦ z k ω)) u₂ T ∂P := by
  have h1 := thm_guarantee P ν w₀ hF horacle_meas horacle_int horacle_unbiased hlearner₁_meas hiid
    hstep₁_int u₁
  have h2 := thm_guarantee P ν w₀ hF horacle_meas horacle_int horacle_unbiased hlearner₂_meas hiid
    hstep₂_int u₂
  simp_rw [oluObjective_eq]; constructor <;> intro h <;> linarith

end Guarantee

/-! ### Counterexample refuting the literal unshifted gradient query -/

/-- Genuine-carrier counterexample on `EuclideanSpace ℝ (Fin 1)` (`F(w) = ‖w‖^2 / 2`, noiseless
oracle, `s_t ~ Unif([0, 1])`, causal schedule learner `Δ_0 = 0, Δ_1 = e_0, Δ_2 = 0`, `T = 2`)
where `𝔼[F(w_2)] - F(w_0) = 1 / 2`, whereas under the literal unshifted query
`g_t = gradOracle(w_{t - 1} + s_t • Δ_t, z_t)`, the expected OLU objective is `0 ≠ 1 / 2`. -/
theorem counterexample_thm_guarantee_unshifted_update :
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ ‖w‖ ^ 2 / 2
    let ν : Measure Unit := Measure.dirac ()
    let gradOracle : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) :=
      fun w _ ↦ gradient F w
    let learner : OnlineLearner 1 := fun t _ ↦ if t = 1 then WithLp.toLp 2 ![1] else 0
    let w₀ : EuclideanSpace ℝ (Fin 1) := 0
    let P : Measure (ℕ → ℝ × Unit) :=
      Measure.infinitePi (Function.const ℕ ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν))
    let s : ℕ → (ℕ → ℝ × Unit) → ℝ := fun t ω ↦ (ω t).1
    let z : ℕ → (ℕ → ℝ × Unit) → Unit := fun t ω ↦ (ω t).2
    let w := fun (ω : ℕ → ℝ × Unit) t ↦
      oluIter gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) t
    let Δ := fun (ω : ℕ → ℝ × Unit) t ↦
      oluUpdate gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) t
    let gUnshifted : (ℕ → ℝ × Unit) → ℕ → EuclideanSpace ℝ (Fin 1) :=
      fun ω t ↦ if t = 0 then 0 else gradOracle (w ω (t - 1) + s t ω • Δ ω t) (z t ω)
    IsProbabilityMeasure P ∧ IsProbabilityMeasure ν ∧ ContDiff ℝ 1 F ∧
      Measurable (Function.uncurry gradOracle) ∧ (∀ x, Integrable (gradOracle x) ν) ∧
      (∀ x, ∫ ζ, gradOracle x ζ ∂ν = gradient F x) ∧ (∀ t, Measurable (learner t)) ∧
      IsIIDSample (fun t ω ↦ (s t ω, z t ω)) ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν) P ∧
      ∫ ω, F (w ω 2) ∂P - F w₀ = 1 / 2 ∧
      ∀ u : ℕ → EuclideanSpace ℝ (Fin 1),
        ∫ ω, ((∑ t ∈ Finset.Icc 1 2, ⟪gUnshifted ω t, u (t - 1)⟫_ℝ) +
            dynamicRegret (gUnshifted ω) (Δ ω) u 2) ∂P = 0 ∧
          ∫ ω, F (w ω 2) ∂P - F w₀ ≠
            ∫ ω, ((∑ t ∈ Finset.Icc 1 2, ⟪gUnshifted ω t, u (t - 1)⟫_ℝ) +
              dynamicRegret (gUnshifted ω) (Δ ω) u 2) ∂P := by
  intro F ν gradOracle learner w₀ P s z w Δ gUnshifted
  have hiid : IsIIDSample (fun t ω ↦ (s t ω, z t ω))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν) P := by
    simpa [s, z, P] using
      isIIDSample_eval_infinitePi (ι := ℕ) ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν)
  have : IsProbabilityMeasure P := hiid.isProbabilityMeasure_left
  let π0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hF_eq : F = fun x : EuclideanSpace ℝ (Fin 1) ↦ (π0 x) ^ 2 / 2 := by
    ext x; simp [F, π0, PiLp.norm_sq_eq_of_L2]
  have hgrad_eq : ∀ x : EuclideanSpace ℝ (Fin 1), gradient F x = x := fun x ↦ by
    refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_); rw [hF_eq]
    exact ((by convert (hasDerivAt_pow 2 (π0 x)).div_const 2 using 1; ring :
      HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) (π0 x) (π0 x)).comp_hasFDerivAt x
        π0.hasFDerivAt).congr_fderiv (by ext v; simp [π0, PiLp.inner_apply, mul_comm])
  have hΔ0 : ∀ ω, Δ ω 0 = 0 := fun ω ↦ by simp [Δ, oluUpdate_zero, learner]
  have hΔ1 : ∀ ω, Δ ω 1 = WithLp.toLp 2 ![1] := fun ω ↦ by
    simp [Δ, oluUpdate_eq_learner_oluGrad, learner]
  have hΔ2 : ∀ ω, Δ ω 2 = 0 := fun ω ↦ by simp [Δ, oluUpdate_eq_learner_oluGrad, learner]
  have hw1 : ∀ ω, w ω 1 = 0 := fun ω ↦ by
    change oluIter gradOracle learner w₀ _ _ (0 + 1) = 0
    rw [oluIter_succ, oluIter_zero]; change w₀ + Δ ω 0 = 0; rw [hΔ0 ω]; simp [w₀]
  have hw2 : ∀ ω, w ω 2 = WithLp.toLp 2 ![1] := fun ω ↦ by
    change oluIter gradOracle learner w₀ _ _ (1 + 1) = _
    rw [oluIter_succ]; change w ω 1 + Δ ω 1 = _; rw [hw1 ω, hΔ1 ω, zero_add]
  have hF_w2 : ∫ ω, F (w ω 2) ∂P - F w₀ = 1 / 2 := by simp [hw2, hF_eq, w₀, π0]
  refine ⟨inferInstance, inferInstance, hF_eq ▸ ((π0.contDiff).pow 2).div_const 2,
    (funext fun ⟨x, _⟩ ↦ hgrad_eq x : Function.uncurry gradOracle = Prod.fst) ▸ measurable_fst,
    fun _ ↦ integrable_const _, fun _ ↦ by simp [gradOracle], fun _ ↦ measurable_const, hiid,
    hF_w2, fun u ↦ ?_⟩
  have hint_zero : ∫ ω, ((∑ t ∈ Finset.Icc 1 2, ⟪gUnshifted ω t, u (t - 1)⟫_ℝ) +
      dynamicRegret (gUnshifted ω) (Δ ω) u 2) ∂P = 0 := by
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp; rw [← oluObjective_eq, oluObjective_eq_sum_inner,
      show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)]
    simp [gUnshifted, hw1 ω, hΔ0 ω, hΔ2 ω, gradOracle, hgrad_eq]
  exact ⟨hint_zero, by rw [hF_w2, hint_zero]; norm_num⟩

/-! ### Concrete nonconvex witness with Rademacher noise and discounted FTRL -/

private theorem sum_Icc_one_eq_sum_fin (t : ℕ) (f : ℕ → ℝ) :
    ∑ s ∈ Finset.Icc 1 t, f s = ∑ j : Fin t, f (j.val + 1) :=
  (Finset.sum_bij (fun (j : Fin t) _ ↦ j.val + 1)
    (fun _ _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun s hs ↦ ⟨⟨s - 1, by rcases Finset.mem_Icc.mp hs with ⟨_, h2⟩; omega⟩, Finset.mem_univ _,
      by rcases Finset.mem_Icc.mp hs with ⟨h1, _⟩; dsimp; omega⟩) (fun _ _ ↦ rfl)).symm

private theorem discountedFtrlOnlineLearner_eq_adam {d : ℕ} (α : ℕ → ℝ) {β₁ β₂ : ℝ}
    (hβ₁0 : 0 < β₁) (hβ₁1 : β₁ ≤ 1) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ ≤ 1)
    (t : ℕ) (hist : Fin t → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    discountedFtrlOnlineLearner α β₁ β₂ t hist i =
      -α t * (∑ j : Fin t, β₁ ^ (t - (j.val + 1)) * hist j i) /
        Real.sqrt (∑ j : Fin t, (β₂ ^ (t - (j.val + 1)) * hist j i) ^ 2) := by
  let zSeq : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ if hk : 1 ≤ k ∧ k ≤ t then hist ⟨k - 1, by omega⟩ else 0
  have hgrad : ∀ j : Fin t, oluGrad (fun _ z ↦ z) (discountedFtrlOnlineLearner α β₁ β₂) 0
      (fun _ ↦ 0) zSeq (j.val + 1) = hist j := fun j ↦ by
    rw [oluGrad_succ]; simp [zSeq, show 1 ≤ j.val + 1 ∧ j.val + 1 ≤ t by omega]
  have hupd := oluUpdate_eq_learner_oluGrad (fun _ z ↦ z) (discountedFtrlOnlineLearner α β₁ β₂)
    0 (fun _ ↦ 0) zSeq t
  rw [funext hgrad] at hupd
  have heq := hupd.symm.trans
    (prop_adam_olu_trajectory (fun _ z ↦ z) α hβ₁0 hβ₁1 hβ₂0 hβ₂1 0 (fun _ ↦ 0) zSeq t)
  rw [congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) heq, adamUpdate_apply, adamScaled1D_eq,
    sum_Icc_one_eq_sum_fin, sum_Icc_one_eq_sum_fin]; simp_rw [hgrad]

private theorem measurable_discountedFtrlOnlineLearner {d : ℕ} (α : ℕ → ℝ) {β₁ β₂ : ℝ}
    (hβ₁0 : 0 < β₁) (hβ₁1 : β₁ ≤ 1) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ ≤ 1) (t : ℕ) :
    Measurable (discountedFtrlOnlineLearner (d := d) α β₁ β₂ t) := by
  rw [show discountedFtrlOnlineLearner (d := d) α β₁ β₂ t = fun hist ↦
      WithLp.toLp 2 fun i ↦ -α t * (∑ j : Fin t, β₁ ^ (t - (j.val + 1)) * hist j i) /
        Real.sqrt (∑ j : Fin t, (β₂ ^ (t - (j.val + 1)) * hist j i) ^ 2) by
    ext hist i; exact discountedFtrlOnlineLearner_eq_adam α hβ₁0 hβ₁1 hβ₂0 hβ₂1 t hist i]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ ?_)
  have hc : ∀ j : Fin t, Measurable (fun hist : Fin t → EuclideanSpace ℝ (Fin d) ↦ hist j i) :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (measurable_pi_apply j)
  exact Measurable.div
    (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hc j)))
    (Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum _ fun j _ ↦ (measurable_const.mul (hc j)).pow_const 2))

private theorem norm_fin2_le (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ≤ |v 0| + |v 1| := by
  have hsq : ‖v‖ ^ 2 ≤ (|v 0| + |v 1|) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]
  nlinarith [norm_nonneg v, abs_nonneg (v 0), abs_nonneg (v 1)]

private theorem norm_discountedFtrlOnlineLearner_fin2_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (t : ℕ) (hist : Fin t → EuclideanSpace ℝ (Fin 2)) :
    ‖discountedFtrlOnlineLearner (fun _ ↦ 1) β β t hist‖ ≤ 2 * t := by
  have hcoord : ∀ i : Fin 2, |discountedFtrlOnlineLearner (fun _ ↦ 1) β β t hist i| ≤ t := by
    intro i; rw [discountedFtrlOnlineLearner_eq_adam (fun _ ↦ 1) hβ0 hβ1 hβ0 hβ1 t hist i]
    set S := Real.sqrt (∑ j : Fin t, (β ^ (t - (j.val + 1)) * hist j i) ^ 2)
    by_cases hS : S = 0
    · rw [hS, div_zero, abs_zero]; exact Nat.cast_nonneg t
    · have hS_pos : 0 < S := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hS)
      rw [neg_one_mul, neg_div, abs_neg, abs_div, abs_of_pos hS_pos, div_le_iff₀ hS_pos]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ S) fun j _ ↦ ?_).trans_eq (by simp))
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum
        (f := fun k : Fin t ↦ (β ^ (t - (k.val + 1)) * hist k i) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
  linarith [norm_fin2_le (discountedFtrlOnlineLearner (fun _ ↦ 1) β β t hist), hcoord 0, hcoord 1]

/-- Concrete non-vacuity witness instantiating all hypotheses of `thm_guarantee` on
`EuclideanSpace ℝ (Fin 2)` with nonconvex smooth `F(w) = cos(w_0) + w_1^2 / 2`, unbiased Rademacher
gradient oracle, `Measure.infinitePi`, `discountedFtrlOnlineLearner (fun _ ↦ 1) (1 / 2) (1 / 2)`,
`w₀ = (1, 1)`, and `T = 3`. -/
theorem thm_guarantee_nonconvex_witness :
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ Real.cos (w 0) + (w 1) ^ 2 / 2
    let ν : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let gradOracle : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun w b ↦ gradient F w + WithLp.toLp 2 ![b, 0]
    let P : Measure (ℕ → ℝ × ℝ) :=
      Measure.infinitePi (Function.const ℕ ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν))
    let learner : OnlineLearner 2 := discountedFtrlOnlineLearner (fun _ ↦ 1) (1 / 2) (1 / 2)
    let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let s : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun t ω ↦ (ω t).1
    let z : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun t ω ↦ (ω t).2
    ¬ ConvexOn ℝ Set.univ F ∧ ContDiff ℝ 1 F ∧
      Measurable (Function.uncurry gradOracle) ∧ (∀ x, Integrable (gradOracle x) ν) ∧
      (∀ x, ∫ b, gradOracle x b ∂ν = gradient F x) ∧ (∀ t, Measurable (learner t)) ∧
      IsIIDSample (fun t ω ↦ (s t ω, z t ω)) ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν) P ∧
      (∀ t < 3, Integrable (fun ω ↦
        ⟪oluGrad gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) (t + 1),
          oluUpdate gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) t⟫_ℝ) P) ∧
      Integrable (fun ω ↦ F (oluIter gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) 3)) P ∧
      ∀ u : ℕ → EuclideanSpace ℝ (Fin 2),
        ∫ ω, F (oluIter gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) 3) ∂P - F w₀ =
          ∫ ω, ((∑ t ∈ Finset.Icc 1 3,
              ⟪oluGrad gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω) t, u (t - 1)⟫_ℝ) +
            dynamicRegret (oluGrad gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω))
              (oluUpdate gradOracle learner w₀ (fun k ↦ s k ω) (fun k ↦ z k ω)) u 3) ∂P := by
  intro F ν gradOracle P learner w₀ s z
  have hiid : IsIIDSample (fun t ω ↦ (s t ω, z t ω))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν) P := by
    simpa [s, z, P] using
      isIIDSample_eval_infinitePi (ι := ℕ) ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν)
  have : IsProbabilityMeasure P := hiid.isProbabilityMeasure_left
  let π0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let π1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hnot_conv : ¬ ConvexOn ℝ Set.univ F := fun hconv ↦ by
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-Real.pi / 2, 0]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 2, 0]
    have hmid := hconv.2 (Set.mem_univ x) (Set.mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = 0 by ext i; fin_cases i <;> simp [x, y]; ring]
      at hmid
    simp [F, x, y, neg_div, Real.cos_neg, Real.cos_pi_div_two] at hmid; linarith
  have hF : ContDiff ℝ 1 F :=
    (Real.contDiff_cos.comp π0.contDiff).add (((π1.contDiff).pow 2).div_const 2)
  have hgrad : ∀ w : EuclideanSpace ℝ (Fin 2),
      gradient F w = WithLp.toLp 2 ![-Real.sin (w 0), w 1] := fun w ↦ by
    refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
    have h1d : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) (π1 w) (π1 w) := by
      convert (hasDerivAt_pow 2 (π1 w)).div_const 2 using 1; ring
    exact (((Real.hasDerivAt_cos (π0 w)).comp_hasFDerivAt w π0.hasFDerivAt).add
      (h1d.comp_hasFDerivAt w π1.hasFDerivAt)).congr_fderiv
      (by ext v; simp [π0, π1, PiLp.inner_apply, Fin.sum_univ_two, mul_comm])
  have horacle_meas : Measurable (Function.uncurry gradOracle) := by
    rw [show Function.uncurry gradOracle = fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        WithLp.toLp 2 ![-Real.sin (π0 p.1) + p.2, π1 p.1] by
      ext ⟨w, b⟩ i; rw [Function.uncurry_apply_pair]; dsimp [gradOracle]
      rw [hgrad w]; fin_cases i <;> simp [π0, π1]]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ ?_)
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      exact ((Real.continuous_sin.measurable.comp
        (π0.continuous.measurable.comp measurable_fst)).neg).add measurable_snd
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact π1.continuous.measurable.comp measurable_fst
  have horacle_int : ∀ x, Integrable (gradOracle x) ν :=
    fun _ ↦ TauCeti.Probability.integrable_rademacherMeasure _
  have horacle_unbiased : ∀ x, ∫ b, gradOracle x b ∂ν = gradient F x := fun x ↦ by
    rw [TauCeti.Probability.integral_rademacherMeasure]
    ext i; fin_cases i <;> simp [gradOracle] <;> ring
  have hlearner_meas : ∀ t, Measurable (learner t) := fun t ↦
    measurable_discountedFtrlOnlineLearner (fun _ ↦ 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) t
  have horacle_bound : ∀ R ≥ 0, ∃ M ≥ 0, ∀ x, ‖x‖ ≤ R → ∀ b : ℝ,
      ‖gradOracle x b‖ ≤ M + |b| := fun R hR ↦ by
    refine ⟨1 + R, by linarith, fun x hx b ↦ ?_⟩
    have hx1 : |x 1| ≤ R :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (1 : Fin 2) : |x 1| ≤ ‖x‖).trans hx
    have h0 : |(gradOracle x b) 0| ≤ 1 + |b| := by
      dsimp [gradOracle]; rw [hgrad x]; simp only [Matrix.cons_val_zero]
      exact (abs_add_le _ _).trans (by linarith [(abs_neg _).trans_le (Real.abs_sin_le_one (x 0))])
    have h1 : |(gradOracle x b) 1| ≤ R := by dsimp [gradOracle]; rw [hgrad x]; simpa using hx1
    linarith [norm_fin2_le (gradOracle x b)]
  have hlearner_bound : ∀ t < 3, ∃ B ≥ 0, ∀ hist, ‖learner t hist‖ ≤ B := fun t _ ↦
    ⟨2 * t, by positivity, norm_discountedFtrlOnlineLearner_fin2_le (by norm_num) (by norm_num) t⟩
  have hstep_int := integrable_oluStep_of_bounded_add_integrable P ν w₀ horacle_meas
    (TauCeti.Probability.integrable_rademacherMeasure fun b : ℝ ↦ |b|) horacle_bound
    hlearner_meas hlearner_bound hiid
  exact ⟨hnot_conv, hF, horacle_meas, horacle_int, horacle_unbiased, hlearner_meas, hiid,
    hstep_int, integrable_oluIter_obj P ν w₀ hF horacle_meas horacle_int horacle_unbiased
      hlearner_meas hiid hstep_int,
    thm_guarantee P ν w₀ hF horacle_meas horacle_int horacle_unbiased hlearner_meas hiid hstep_int⟩

/-! ### Regularized sparse hinge loss -/

/-- One-dimensional regularized hinge loss `ℓ(x) = max(0, 1 - x) + λ |x|`. -/
def regHingeLoss (lam x : ℝ) : ℝ := max 0 (1 - x) + lam * |x|

theorem regHingeLoss_def : regHingeLoss = fun lam x ↦ max 0 (1 - x) + lam * |x| := by rfl

@[simp, grind =]
theorem regHingeLoss_apply (lam x : ℝ) : regHingeLoss lam x = max 0 (1 - x) + lam * |x| := by rfl

/-- At the margin `x = 1`, `regHingeLoss λ 1 = λ`. -/
theorem regHingeLoss_one (lam : ℝ) : regHingeLoss lam 1 = lam := by simp

/-- Empirical regularized hinge loss `F(w) = (1 / d) ∑_i ℓ(y_i ⟪z_i, w⟫)` on `ℝ^d`. -/
noncomputable def sparseHingeLoss {d : ℕ} (lam : ℝ)
    (z : Fin d → EuclideanSpace ℝ (Fin d)) (y : Fin d → ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (d : ℝ)) * ∑ i : Fin d, regHingeLoss lam (y i * ⟪z i, w⟫_ℝ)

theorem sparseHingeLoss_def {d : ℕ} : sparseHingeLoss (d := d) = fun lam z y w ↦
    (1 / (d : ℝ)) * ∑ i : Fin d, regHingeLoss lam (y i * ⟪z i, w⟫_ℝ) := by rfl

@[simp, grind =]
theorem sparseHingeLoss_apply {d : ℕ} (lam : ℝ)
    (z : Fin d → EuclideanSpace ℝ (Fin d)) (y : Fin d → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    sparseHingeLoss lam z y w =
      (1 / (d : ℝ)) * ∑ i : Fin d, regHingeLoss lam (y i * ⟪z i, w⟫_ℝ) := by rfl

private theorem regHingeLoss_ge_and_eq_iff {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (x : ℝ) : lam ≤ regHingeLoss lam x ∧ (regHingeLoss lam x = lam ↔ x = 1) := by
  rw [regHingeLoss_apply]; rcases lt_or_ge x 0 with hx0 | hx0
  · rw [max_eq_right (by linarith), abs_of_neg hx0]
    exact ⟨by nlinarith, by constructor <;> intro h <;> nlinarith⟩
  · rcases le_or_gt x 1 with hx1 | hx1
    · rw [max_eq_right (by linarith), abs_of_nonneg hx0]
      exact ⟨by nlinarith, by constructor <;> intro h <;> nlinarith⟩
    · rw [max_eq_left (by linarith), abs_of_pos (by linarith)]
      exact ⟨by nlinarith, by constructor <;> intro h <;> nlinarith⟩

/-- For `0 < λ < 1`, `x = 1` is the unique global minimizer of `regHingeLoss λ` on `ℝ`. -/
theorem regHingeLoss_isMinOn_univ_iff {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (x : ℝ) :
    IsMinOn (regHingeLoss lam) Set.univ x ↔ x = 1 := by
  rw [isMinOn_iff]; refine ⟨fun hmin ↦ ?_, fun h y _ ↦ ?_⟩
  · have hge := regHingeLoss_ge_and_eq_iff hlam0 hlam1 x
    exact hge.2.mp (le_antisymm (by simpa using hmin 1 (Set.mem_univ 1)) hge.1)
  · rw [h, regHingeLoss_one]; exact (regHingeLoss_ge_and_eq_iff hlam0 hlam1 y).1

/-- For `z_i = e_i` and `y_i = 1` (`d > 0`, `0 < λ < 1`), `w` minimizes `sparseHingeLoss` on `ℝ^d`
iff `w_i = 1` for every coordinate `i`. -/
theorem sparseHingeLoss_coord_isMinOn_univ_iff {d : ℕ} (hd : 0 < d) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (w : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (sparseHingeLoss lam (fun i ↦ EuclideanSpace.single i 1) (fun _ ↦ 1))
      Set.univ w ↔ ∀ i : Fin d, w i = 1 := by
  let z : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i 1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have heq : ∀ u, sparseHingeLoss lam z (fun _ ↦ 1) u =
      (1 / (d : ℝ)) * ∑ i : Fin d, regHingeLoss lam (u i) := fun u ↦ by
    simp [sparseHingeLoss_apply, z, EuclideanSpace.inner_single_left]
  have hsum_lam : (d : ℝ) * lam = ∑ _i : Fin d, lam := by simp
  have heval : ∀ u : EuclideanSpace ℝ (Fin d), (∀ i, u i = 1) →
      sparseHingeLoss lam z (fun _ ↦ 1) u = lam := fun u hu ↦ by
    rw [heq u, Finset.sum_congr rfl (fun i _ ↦ by rw [hu i, regHingeLoss_one]), ← hsum_lam,
      one_div, inv_mul_cancel_left₀ (ne_of_gt hd_pos)]
  have hge : ∀ (u : EuclideanSpace ℝ (Fin d)) i, lam ≤ regHingeLoss lam (u i) := fun u i ↦
    (regHingeLoss_ge_and_eq_iff hlam0 hlam1 (u i)).1
  rw [isMinOn_iff]; refine ⟨fun hmin i ↦ ?_, fun hw u _ ↦ ?_⟩
  · have hle := (hmin (WithLp.toLp 2 fun _ ↦ 1) (Set.mem_univ _)).trans_eq (heval _ fun _ ↦ rfl)
    rw [heq w, one_div, inv_mul_le_iff₀ hd_pos, hsum_lam] at hle
    exact (regHingeLoss_ge_and_eq_iff hlam0 hlam1 (w i)).2.mp
      ((Finset.sum_eq_sum_iff_of_le fun j _ ↦ hge w j).mp
        (le_antisymm (Finset.sum_le_sum fun j _ ↦ hge w j) hle) i (Finset.mem_univ i)).symm
  · rw [heval w hw, heq u, one_div, le_inv_mul_iff₀ hd_pos, hsum_lam]
    exact Finset.sum_le_sum fun i _ ↦ hge u i

end Papers.arxiv_2402_01567
