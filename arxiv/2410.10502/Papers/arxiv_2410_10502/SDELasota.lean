module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Cinquini, Isacco Beretta, Salvatore
   Ruggieri, Isabel Valera, "A Practical Approach to Causal Inference over Time",
   arXiv:2410.10502 (v1), https://arxiv.org/abs/2410.10502, DOI:
   https://doi.org/10.1609/aaai.v39i14.33626. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10502.SDELasotaCore
public import Papers.arxiv_2410_10502.FinSDECompanion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Sample-Path Lasota Invariant Distribution Theorem and Lipschitz Sufficiency Bounds

Formalizes the sample-path convergence part of Theorem `\label{thm:sdetodistribution}`
(Lasota 1989), its finite-lag companion extension (`fn. 2`), and the Lipschitz sufficiency
conditions in Appendix A.4 of `arXiv:2410.10502v1`:

1. **Sample-path Markov marginals**: `MarkovSDE.map_eq_markovOp_iterate`, showing that any
   sample-path solution `X` with `X 0` independent of future i.i.d. innovations `ε` has
   marginals `(S.markovOp η)^[t] μ₀`.
2. **Lasota's invariant distribution theorem**:
   `lasota_invariant_distribution`, `lasota_invariant_distribution_of_isIIDWhiteNoise`, and
   `lasota_finSDE_invariant_distribution` via the geometrically weighted companion
   `FinSDE.toWeightedMarkovSDE`.
3. **Appendix A.4 Lipschitz bounds and multi-lag witness**: `lipschitz_implies_lasota_contraction`
   (`Lf + Lg E[‖e‖] < 1`), `lipschitz_implies_lasota_drift` (`Lf^2 + Lg^2 E[‖e‖^2] < 1`),
   `lipschitz_additive_noise_lasota` (`g ≡ 1, Lf < 1`), `finSDE_weighted_lipschitz_lasota`, and the
   concrete `2`-lag nonlinear witness `twoLagNonlinearFinSDE` (`twoLagNonlinearFinSDE_lasota`,
   `twoLagNonlinearFinSDE_nonvacuous_witness`).

## Main declarations

- `Papers.arxiv_2410_10502.MarkovSDE.map_eq_markovOp_iterate`
- `Papers.arxiv_2410_10502.lasota_invariant_distribution`
- `Papers.arxiv_2410_10502.lasota_invariant_distribution_of_isIIDWhiteNoise`
- `Papers.arxiv_2410_10502.lasota_finSDE_invariant_distribution`
- `Papers.arxiv_2410_10502.lipschitz_implies_lasota_contraction`,
  `Papers.arxiv_2410_10502.lipschitz_implies_lasota_drift`,
  `Papers.arxiv_2410_10502.lipschitz_additive_noise_lasota`,
  `Papers.arxiv_2410_10502.FinSDE.lipschitzWith_toWeightedMarkovSDE`,
  `Papers.arxiv_2410_10502.finSDE_weighted_lipschitz_lasota`,
  `Papers.arxiv_2410_10502.twoLagNonlinearFinSDE`,
  `Papers.arxiv_2410_10502.twoLagNonlinearFinSDE_lasota`,
  `Papers.arxiv_2410_10502.twoLagNonlinearFinSDE_nonvacuous_witness`

## Source correspondence

- `appendices/A-difference-equations.tex`: Section A.4
  (`\label{thm:sdetodistribution}`, including fn. 2).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Papers.arxiv_2410_10502

namespace Papers.arxiv_2410_10502

/-! ### 1. Sample-Path Marginals and Lasota's Invariant Distribution Theorem -/

section SamplePathLasota

private lemma indepFun_pair_fin_of_iIndepFun {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → E} {ε : ℕ → Ω → E}
    (hX₀ : AEMeasurable X₀ P) (hind : iIndepFun ε P) (hε : ∀ t, AEMeasurable (ε t) P)
    (hX₀_ind : IndepFun X₀ (fun ω (k : ℕ) ↦ ε (k + 1) ω) P) (t : ℕ) :
    IndepFun (fun ω ↦ (X₀ ω, fun k : Fin t ↦ ε (k + 1) ω)) (ε (t + 1)) P := by
  let E₁ : Ω → (Fin t → E) := fun ω k ↦ ε (k + 1) ω
  let E₂ : Ω → E := ε (t + 1)
  have hE₁_meas : AEMeasurable E₁ P := AEMeasurable.of_eval fun k ↦ hε (k + 1)
  have hE₂_meas : AEMeasurable E₂ P := hε (t + 1)
  let φ₁ : (↑(Finset.range t) → E) → (Fin t → E) := fun f k ↦ f ⟨k.1, Finset.mem_range.2 k.2⟩
  let φ₂ : (↑({t} : Finset ℕ) → E) → E := fun f ↦ f ⟨t, Finset.mem_singleton_self t⟩
  have hφ₁ : Measurable φ₁ :=
    measurable_pi_iff.2 fun k ↦
      measurable_pi_apply (⟨k.1, Finset.mem_range.2 k.2⟩ : ↑(Finset.range t))
  have hφ₂ : Measurable φ₂ :=
    measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : ↑({t} : Finset ℕ))
  have hE₁₂ : IndepFun E₁ E₂ P := by
    have hfin := (hind.precomp Nat.succ_injective).indepFun_finset₀ (Finset.range t) {t}
      (by simp) (fun k ↦ hε (k + 1))
    exact hfin.comp hφ₁ hφ₂
  have hX_pair : IndepFun X₀ (fun ω ↦ (E₁ ω, E₂ ω)) P := hX₀_ind.comp measurable_id
    ((measurable_pi_iff.2 fun k : Fin t ↦ measurable_pi_apply k.1).prodMk (measurable_pi_apply t))
  have hX_E₁ : IndepFun X₀ E₁ P :=
    hX₀_ind.comp measurable_id (measurable_pi_iff.2 fun k : Fin t ↦ measurable_pi_apply k.1)
  rw [indepFun_iff_map_prod_eq_prod_map_map (hX₀.prodMk hE₁_meas) hE₂_meas]
  apply MeasurableEquiv.prodAssoc.map_measurableEquiv_injective
  rw [AEMeasurable.map_map_of_aemeasurable MeasurableEquiv.prodAssoc.measurable.aemeasurable
    ((hX₀.prodMk hE₁_meas).prodMk hE₂_meas),
    hX_E₁.map_prod_eq_prod_map_map hX₀ hE₁_meas, Measure.prodAssoc_prod,
    ← hE₁₂.map_prod_eq_prod_map_map hE₁_meas hE₂_meas,
    ← hX_pair.map_prod_eq_prod_map_map hX₀ (hE₁_meas.prodMk hE₂_meas)]
  rfl

private noncomputable def iterStep {ι : Type*} (S : MarkovSDE ι) (Xset : Set (EuclideanSpace ℝ ι)) :
    (t : ℕ) → EuclideanSpace ℝ ι × (Fin t → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι
  | 0, p => p.1
  | t + 1, p => closedStepMeas S Xset
      (iterStep S Xset t (p.1, fun k : Fin t ↦ p.2 k.castSucc), p.2 (Fin.last t))

private lemma measurable_iterStep {ι : Type*} [Finite ι] (S : MarkovSDE ι)
    {Xset : Set (EuclideanSpace ℝ ι)} (hX : IsClosed Xset)
    (hdrift : ContinuousOn S.drift Xset) (hdiff : ContinuousOn S.diffusion Xset) (t : ℕ) :
    Measurable (iterStep S Xset t) := by
  induction t with
  | zero => exact measurable_fst
  | succ t ih =>
      exact (measurable_closedStepMeas S hX hdrift hdiff).comp
        ((ih.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun k ↦
          (measurable_pi_apply k.castSucc).comp measurable_snd))).prodMk
          ((measurable_pi_apply (Fin.last t)).comp measurable_snd))

/-- A sample-path solution `X` of a `MarkovSDE` driven by i.i.d. noise `ε` (with `X 0`
independent of future innovations) has marginals `P.map (X t)` given by the iterates of
`S.markovOp (P.map (ε 0))`. -/
theorem MarkovSDE.map_eq_markovOp_iterate {ι Ω : Type*} [Finite ι] [MeasurableSpace Ω]
    (S : MarkovSDE ι) {P : Measure Ω} [IsProbabilityMeasure P]
    {X ε : ℕ → Ω → EuclideanSpace ℝ ι} (hind : iIndepFun ε P)
    (hident : ∀ t : ℕ, IdentDistrib (ε t) (ε 0) P P) {Xset : Set (EuclideanSpace ℝ ι)}
    (hX : IsClosed Xset) (hdrift : ContinuousOn S.drift Xset)
    (hdiff : ContinuousOn S.diffusion Xset)
    (hinv : ∀ x ∈ Xset, ∀ᵐ ω ∂P, S.step x (ε 0 ω) ∈ Xset)
    (hX0_meas : AEMeasurable (X 0) P) (hX0_supp : ∀ᵐ ω ∂P, X 0 ω ∈ Xset)
    (hX0_ind : IndepFun (X 0) (fun ω (t : ℕ) ↦ ε (t + 1) ω) P)
    (hsol : S.IsSolution P X ε) (t : ℕ) :
    AEMeasurable (X t) P ∧ (∀ᵐ ω ∂P, X t ω ∈ Xset) ∧
      P.map (X t) = (((S.markovOp (P.map (ε 0)))^[t]
        ⟨P.map (X 0), inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)) := by
  let E := EuclideanSpace ℝ ι; let η := P.map (ε 0)
  let μ₀ : ProbabilityMeasure E := ⟨P.map (X 0), inferInstance⟩
  have hε0_meas : AEMeasurable (ε 0) P := (hident 0).aemeasurable_fst
  have : IsProbabilityMeasure η := inferInstance
  have hε_meas : ∀ s, AEMeasurable (ε s) P := fun s ↦ (hident s).aemeasurable_fst
  have hinv_η : ∀ x ∈ Xset, ∀ᵐ e ∂η, S.step x e ∈ Xset := fun x hx ↦
    (ae_mem_map_iff_of_aemeasurable hε0_meas
      (hX.measurableSet.preimage (continuous_step_snd S x).measurable)).2 (hinv x hx)
  have hm_step := measurable_closedStepMeas S hX hdrift hdiff
  have hall : ∀ s : ℕ, AEMeasurable (X s) P ∧ (∀ᵐ ω ∂P, X s ω ∈ Xset) ∧
      (X s =ᵐ[P] fun ω ↦ iterStep S Xset s (X 0 ω, fun k : Fin s ↦ ε (k + 1) ω)) ∧
      P.map (X s) = (((S.markovOp η)^[s] μ₀ : ProbabilityMeasure E) : Measure E) := by
    intro s; induction s with
    | zero => exact ⟨hX0_meas, hX0_supp, EventuallyEq.rfl, rfl⟩
    | succ s ih =>
        rcases ih with ⟨ih_meas, ih_supp, ih_eq, ih_map⟩
        have h_closed : X (s + 1) =ᵐ[P] fun ω ↦ closedStepMeas S Xset (X s ω, ε (s + 1) ω) := by
          filter_upwards [hsol s, ih_supp] with ω hω hx
          rw [hω, ← MarkovSDE.step_def, closedStepMeas_eq_step S Xset hx]
        have hmeas_next : AEMeasurable (X (s + 1)) P :=
          (hm_step.comp_aemeasurable (ih_meas.prodMk (hε_meas (s + 1)))).congr h_closed.symm
        have hind_step : IndepFun (X s) (ε (s + 1)) P :=
          ((indepFun_pair_fin_of_iIndepFun hX0_meas hind hε_meas hX0_ind s).comp
            (measurable_iterStep S hX hdrift hdiff s) measurable_id).congr
            ih_eq.symm EventuallyEq.rfl
        have hμs_supp : ∀ᵐ x ∂(((S.markovOp η)^[s] μ₀ : ProbabilityMeasure E) : Measure E),
            x ∈ Xset := by
          rw [← ih_map, ae_mem_map_iff_of_aemeasurable ih_meas hX.measurableSet]; exact ih_supp
        have hmap_next : P.map (X (s + 1)) =
            (((S.markovOp η)^[s + 1] μ₀ : ProbabilityMeasure E) : Measure E) := by
          have hε_eq : P.map (ε (s + 1)) = η := (hident (s + 1)).map_eq
          rw [Measure.map_congr h_closed, Function.iterate_succ_apply',
            markovOp_toMeasure_eq_map_closedStepMeas S hμs_supp, ← ih_map, ← hε_eq,
            ← hind_step.map_prod_eq_prod_map_map ih_meas (hε_meas (s + 1)),
            AEMeasurable.map_map_of_aemeasurable hm_step.aemeasurable
              (ih_meas.prodMk (hε_meas (s + 1)))]
          rfl
        have hsupp_next : ∀ᵐ ω ∂P, X (s + 1) ω ∈ Xset :=
          (ae_mem_map_iff_of_aemeasurable hmeas_next hX.measurableSet).1 (by
            rw [hmap_next, Function.iterate_succ_apply']
            exact markovOp_ae_mem S hX hdrift hdiff hinv_η hμs_supp)
        have heq_next : X (s + 1) =ᵐ[P] fun ω ↦
            iterStep S Xset (s + 1) (X 0 ω, fun k : Fin (s + 1) ↦ ε (k + 1) ω) := by
          filter_upwards [h_closed, ih_eq] with ω h1 h2
          simpa [iterStep, Fin.last] using h1.trans (congrArg (fun x ↦
            closedStepMeas S Xset (x, ε (s + 1) ω)) h2)
        exact ⟨hmeas_next, hsupp_next, heq_next, hmap_next⟩
  rcases hall t with ⟨h1, h2, -, h4⟩; exact ⟨h1, h2, h4⟩

/-- **Lasota's Invariant Distribution Theorem (`\label{thm:sdetodistribution}`,
`appendices/A-difference-equations.tex`, lines 139–166).** Under closedness invariance on
`Xset`, continuity of `S.drift` and `S.diffusion` on `Xset`, i.i.d. `L²` noise `ε`, strict `L¹`
contraction (iii.1), and quadratic drift condition (iii.2), there exists a unique invariant
probability measure `μ_inf` supported on `Xset` to which every SDE solution `X` starting in `Xset`
(with `X 0` independent of future noise) converges in distribution regardless of `X 0`. -/
theorem lasota_invariant_distribution {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (S : MarkovSDE ι) {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℕ → Ω → EuclideanSpace ℝ ι} (hind : iIndepFun ε P)
    (hident : ∀ t : ℕ, IdentDistrib (ε t) (ε 0) P P) (hL2 : MemLp (ε 0) 2 P)
    {Xset : Set (EuclideanSpace ℝ ι)} (hX : IsClosed Xset) (hXne : Xset.Nonempty)
    (hdrift : ContinuousOn S.drift Xset) (hdiff : ContinuousOn S.diffusion Xset)
    (hinv : ∀ x ∈ Xset, ∀ᵐ ω ∂P, S.step x (ε 0 ω) ∈ Xset)
    (hiii1 : ∀ x ∈ Xset, ∀ y ∈ Xset, x ≠ y →
      ∫ ω, ‖S.step x (ε 0 ω) - S.step y (ε 0 ω)‖ ∂P < ‖x - y‖)
    (hiii2 : ∃ α β : ℝ, α < 1 ∧ ∀ x ∈ Xset, ∫ ω, ‖S.step x (ε 0 ω)‖ ^ 2 ∂P ≤ α * ‖x‖ ^ 2 + β) :
    ∃! μ_inf : ProbabilityMeasure (EuclideanSpace ℝ ι),
      (∀ᵐ x ∂(μ_inf : Measure (EuclideanSpace ℝ ι)), x ∈ Xset) ∧
      S.markovOp (P.map (ε 0)) μ_inf = μ_inf ∧
      (∀ μ₀ : ProbabilityMeasure (EuclideanSpace ℝ ι),
        (∀ᵐ x ∂(μ₀ : Measure (EuclideanSpace ℝ ι)), x ∈ Xset) →
        Tendsto (fun t ↦ (S.markovOp (P.map (ε 0)))^[t] μ₀) atTop (𝓝 μ_inf)) ∧
      (∀ X : ℕ → Ω → EuclideanSpace ℝ ι, AEMeasurable (X 0) P →
        (∀ᵐ ω ∂P, X 0 ω ∈ Xset) →
        IndepFun (X 0) (fun ω (t : ℕ) ↦ ε (t + 1) ω) P →
        S.IsSolution P X ε →
        TendstoInDistribution X atTop id (fun _ ↦ P)
          (μ_inf : Measure (EuclideanSpace ℝ ι))) := by
  let E := EuclideanSpace ℝ ι; let η := P.map (ε 0)
  have hε0_meas : AEMeasurable (ε 0) P := (hident 0).aemeasurable_fst
  have : IsProbabilityMeasure η := inferInstance
  have hη_mom2 : TauCeti.HasFiniteMoment 2 η :=
    (TauCeti.hasFiniteMoment_map_iff_memLp_edist hε0_meas (0 : E)).2
      (by simpa [edist_zero_right] using hL2.eNorm)
  have hinv_η : ∀ x ∈ Xset, ∀ᵐ e ∂η, S.step x e ∈ Xset := fun x hx ↦
    (ae_mem_map_iff_of_aemeasurable hε0_meas
      (hX.measurableSet.preimage (continuous_step_snd S x).measurable)).2 (hinv x hx)
  have hiii1_η : ∀ x ∈ Xset, ∀ y ∈ Xset, x ≠ y → ∫ e, ‖S.step x e - S.step y e‖ ∂η < ‖x - y‖ :=
    fun x hx y hy hxy ↦ by
      dsimp only [η]
      rw [integral_map (f := fun e ↦ ‖S.step x e - S.step y e‖) hε0_meas
        ((continuous_step_snd S x).sub (continuous_step_snd S y)).norm.aestronglyMeasurable]
      exact hiii1 x hx y hy hxy
  have hiii2_η : ∃ α β : ℝ, α < 1 ∧ ∀ x ∈ Xset, ∫ e, ‖S.step x e‖ ^ 2 ∂η ≤ α * ‖x‖ ^ 2 + β := by
    rcases hiii2 with ⟨α, β, hα, hiii2⟩
    refine ⟨α, β, hα, fun x hx ↦ ?_⟩
    dsimp only [η]
    rw [integral_map (f := fun e ↦ ‖S.step x e‖ ^ 2) hε0_meas
      ((continuous_step_snd S x).norm.pow 2).aestronglyMeasurable]
    exact hiii2 x hx
  obtain ⟨μ_inf, ⟨hμ_supp, hμ_fix, hconv_op⟩, hμ_uniq⟩ :=
    lasota_markovOp_invariant_distribution S hη_mom2 hX hXne hdrift hdiff hinv_η hiii1_η hiii2_η
  refine ⟨μ_inf, ⟨hμ_supp, hμ_fix, hconv_op, fun X hX0_meas hX0_supp hX0_ind hsol ↦ ?_⟩, ?_⟩
  · have hstep := fun t ↦ S.map_eq_markovOp_iterate hind hident hX hdrift hdiff hinv hX0_meas
      hX0_supp hX0_ind hsol t
    let μ₀ : ProbabilityMeasure E := ⟨P.map (X 0), inferInstance⟩
    have hμ₀_supp : ∀ᵐ x ∂(μ₀ : Measure E), x ∈ Xset := by
      rw [ProbabilityMeasure.coe_mk, ae_mem_map_iff_of_aemeasurable hX0_meas hX.measurableSet]
      exact hX0_supp
    refine ⟨fun t ↦ (hstep t).1, measurable_id.aemeasurable, ?_⟩
    have hlaw : (fun t ↦ (⟨P.map (X t), inferInstance⟩ : ProbabilityMeasure E)) =
        fun t ↦ (S.markovOp η)^[t] μ₀ := by ext t : 1; exact Subtype.ext (hstep t).2.2
    rw [hlaw, show (⟨(μ_inf : Measure E).map id, inferInstance⟩ : ProbabilityMeasure E) = μ_inf from
      Subtype.ext Measure.map_id]
    exact hconv_op μ₀ hμ₀_supp
  · rintro ν ⟨hν_supp, hν_fix, hν_conv, -⟩; exact hμ_uniq ν ⟨hν_supp, hν_fix, hν_conv⟩

/-- Specialization of `lasota_invariant_distribution` to `IsIIDWhiteNoise` innovations on `ℤ`. -/
theorem lasota_invariant_distribution_of_isIIDWhiteNoise {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (S : MarkovSDE ι) {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℤ → Ω → EuclideanSpace ℝ ι} {covE : Matrix ι ι ℝ} (hε : IsIIDWhiteNoise ε covE P)
    {Xset : Set (EuclideanSpace ℝ ι)} (hX : IsClosed Xset) (hXne : Xset.Nonempty)
    (hdrift : ContinuousOn S.drift Xset) (hdiff : ContinuousOn S.diffusion Xset)
    (hinv : ∀ x ∈ Xset, ∀ᵐ ω ∂P, S.step x (ε 0 ω) ∈ Xset)
    (hiii1 : ∀ x ∈ Xset, ∀ y ∈ Xset, x ≠ y →
      ∫ ω, ‖S.step x (ε 0 ω) - S.step y (ε 0 ω)‖ ∂P < ‖x - y‖)
    (hiii2 : ∃ α β : ℝ, α < 1 ∧ ∀ x ∈ Xset, ∫ ω, ‖S.step x (ε 0 ω)‖ ^ 2 ∂P ≤ α * ‖x‖ ^ 2 + β) :
    ∃! μ_inf : ProbabilityMeasure (EuclideanSpace ℝ ι),
      (∀ᵐ x ∂(μ_inf : Measure (EuclideanSpace ℝ ι)), x ∈ Xset) ∧
      S.markovOp (P.map (ε 0)) μ_inf = μ_inf ∧
      (∀ μ₀ : ProbabilityMeasure (EuclideanSpace ℝ ι),
        (∀ᵐ x ∂(μ₀ : Measure (EuclideanSpace ℝ ι)), x ∈ Xset) →
        Tendsto (fun t ↦ (S.markovOp (P.map (ε 0)))^[t] μ₀) atTop (𝓝 μ_inf)) ∧
      (∀ X : ℕ → Ω → EuclideanSpace ℝ ι, AEMeasurable (X 0) P →
        (∀ᵐ ω ∂P, X 0 ω ∈ Xset) →
        IndepFun (X 0) (fun ω (t : ℕ) ↦ ε ((t : ℤ) + 1) ω) P →
        S.IsSolution P X (fun t : ℕ ↦ ε t) →
        TendstoInDistribution X atTop id (fun _ ↦ P)
          (μ_inf : Measure (EuclideanSpace ℝ ι))) := by
  rcases hε with ⟨hind, hident, hL2, -, -⟩
  let εN : ℕ → Ω → EuclideanSpace ℝ ι := fun t ↦ ε t
  obtain ⟨μ_inf, ⟨hμ_supp, hμ_fix, hconv_op, hconv_X⟩, huniq⟩ :=
    lasota_invariant_distribution S (ε := εN) (hind.precomp Nat.cast_injective)
      (fun t ↦ hident t) hL2 hX hXne hdrift hdiff hinv hiii1 hiii2
  have hε0 : εN 0 = ε 0 := by simp [εN]
  have hshift : (fun ω (t : ℕ) ↦ ε ((t : ℤ) + 1) ω) = fun ω (t : ℕ) ↦ εN (t + 1) ω := by
    ext ω t; simp [εN, Nat.cast_add, Nat.cast_one]
  refine ⟨μ_inf, ⟨hμ_supp, hε0 ▸ hμ_fix, hε0 ▸ hconv_op, fun X hm hsupp hindX hsol ↦
    hconv_X X hm hsupp (by rwa [← hshift]) hsol⟩, ?_⟩
  rintro ν ⟨hν_supp, hν_fix, hν_op, hν_X⟩
  exact huniq ν ⟨hν_supp, hε0.symm ▸ hν_fix, hε0.symm ▸ hν_op,
    fun X hm hsupp hindX hsol ↦ hν_X X hm hsupp (by rwa [hshift]) hsol⟩

/-- Companion-form Lasota invariant distribution theorem for a finite-lag `(p + 1)`-order
`FinSDE` (`\label{thm:sdetodistribution}` fn. 2, `appendices/A-difference-equations.tex:142`):
applies `lasota_invariant_distribution` to the geometrically weighted companion
`D.toWeightedMarkovSDE r` (`hr0 : 0 < r`) on `FinSDE.stackedWeightedClosedSet p r Xset` driven by
`FinSDE.stackedNoise p ε`. At `r = 1` (`p = 0`), this matches `D.toMarkovSDE`; for genuine
multi-lag `FinSDE`s (`p ≥ 1`), taking `0 < r < 1` enables strict contraction `(iii.1)` while
preserving `proj0 (FinSDE.stackedWeightedProcess p r X t) = X t`. -/
theorem lasota_finSDE_invariant_distribution {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {p : ℕ} (D : FinSDE ι (p + 1)) (r : ℝ) (hr0 : 0 < r) {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℤ → Ω → EuclideanSpace ℝ ι} {covE : Matrix ι ι ℝ} (hε : IsIIDWhiteNoise ε covE P)
    {Xset : Set (EuclideanSpace ℝ ι)} (hX : IsClosed Xset) (hXne : Xset.Nonempty)
    (hdrift : ContinuousOn D.drift (Set.pi Set.univ fun _ : Fin (p + 1) ↦ Xset))
    (hdiff : ContinuousOn D.diffusion (Set.pi Set.univ fun _ : Fin (p + 1) ↦ Xset))
    (hinv : ∀ hist : Fin (p + 1) → EuclideanSpace ℝ ι, (∀ k : Fin (p + 1), hist k ∈ Xset) →
      ∀ᵐ ω ∂P, D.drift hist + D.diffusion hist ⊙ ε 0 ω ∈ Xset)
    (hiii1 : ∀ x ∈ FinSDE.stackedWeightedClosedSet p r Xset,
      ∀ y ∈ FinSDE.stackedWeightedClosedSet p r Xset, x ≠ y →
      ∫ ω, ‖(D.toWeightedMarkovSDE r).step x (FinSDE.stackedNoise p ε 0 ω) -
        (D.toWeightedMarkovSDE r).step y (FinSDE.stackedNoise p ε 0 ω)‖ ∂P < ‖x - y‖)
    (hiii2 : ∃ α β : ℝ, α < 1 ∧ ∀ x ∈ FinSDE.stackedWeightedClosedSet p r Xset,
      ∫ ω, ‖(D.toWeightedMarkovSDE r).step x (FinSDE.stackedNoise p ε 0 ω)‖ ^ 2 ∂P ≤
        α * ‖x‖ ^ 2 + β) :
    ∃! μ_inf : ProbabilityMeasure (EuclideanSpace ℝ (Fin (p + 1) × ι)),
      (∀ᵐ z ∂(μ_inf : Measure (EuclideanSpace ℝ (Fin (p + 1) × ι))),
        z ∈ FinSDE.stackedWeightedClosedSet p r Xset) ∧
      (D.toWeightedMarkovSDE r).markovOp (P.map (FinSDE.stackedNoise p ε 0)) μ_inf = μ_inf ∧
      (∀ μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin (p + 1) × ι)),
        (∀ᵐ z ∂(μ₀ : Measure (EuclideanSpace ℝ (Fin (p + 1) × ι))),
          z ∈ FinSDE.stackedWeightedClosedSet p r Xset) →
        Tendsto (fun t ↦
          ((D.toWeightedMarkovSDE r).markovOp (P.map (FinSDE.stackedNoise p ε 0)))^[t] μ₀)
          atTop (𝓝 μ_inf)) ∧
      (∀ X : ℤ → Ω → EuclideanSpace ℝ ι,
        (∀ s : ℤ, -(p : ℤ) ≤ s → s ≤ 0 → AEMeasurable (X s) P ∧ ∀ᵐ ω ∂P, X s ω ∈ Xset) →
        IndepFun (FinSDE.stackedWeightedProcess p r X 0)
          (fun ω (t : ℕ) ↦ ε ((t : ℤ) + 1) ω) P →
        D.IsSolution P X ε →
        TendstoInDistribution (FinSDE.stackedWeightedProcess p r X) atTop id (fun _ ↦ P)
          (μ_inf : Measure (EuclideanSpace ℝ (Fin (p + 1) × ι))) ∧
        TendstoInDistribution (fun t : ℕ ↦ X (t : ℤ)) atTop
          (fun z : EuclideanSpace ℝ (Fin (p + 1) × ι) ↦ WithLp.toLp 2 fun i ↦ z (0, i))
          (fun _ ↦ P) (μ_inf : Measure (EuclideanSpace ℝ (Fin (p + 1) × ι)))) := by
  rcases hε with ⟨hind, hident, hL2, -, -⟩
  obtain ⟨hind_s, hident_s, hL2_s⟩ := FinSDE.stackedNoise_iid p hind hident hL2
  have hclosed_s := FinSDE.isClosed_stackedWeightedClosedSet (p := p) (r := r) hX
  obtain ⟨x₀, hx₀⟩ := hXne
  have hne_s : (FinSDE.stackedWeightedClosedSet p r Xset).Nonempty := by
    refine ⟨WithLp.toLp 2 fun pki ↦ r ^ (pki.1 : ℕ) * x₀ pki.2, fun k ↦ ?_⟩
    have heq : (WithLp.toLp 2 fun i ↦ (r ^ (k : ℕ))⁻¹ * (r ^ (k : ℕ) * x₀ i)) = x₀ := by
      ext i; exact inv_mul_cancel_left₀ (pow_ne_zero _ hr0.ne') (x₀ i)
    rw [heq]; exact hx₀
  obtain ⟨hdrift_s, hdiff_s⟩ := D.continuousOn_toWeightedMarkovSDE r hdrift hdiff
  have hinv_s : ∀ z ∈ FinSDE.stackedWeightedClosedSet p r Xset, ∀ᵐ ω ∂P,
      (D.toWeightedMarkovSDE r).step z (FinSDE.stackedNoise p ε 0 ω) ∈
        FinSDE.stackedWeightedClosedSet p r Xset := by
    intro z hz
    let hist : Fin (p + 1) → EuclideanSpace ℝ ι :=
      fun k ↦ WithLp.toLp 2 fun i ↦ (r ^ (k : ℕ))⁻¹ * z (k, i)
    filter_upwards [hinv hist (fun k ↦ hz k)] with ω hω ⟨k, hk⟩
    cases k with
    | zero =>
      have heq : (WithLp.toLp 2 fun i ↦ (r ^ (0 : ℕ))⁻¹ *
          ((D.toWeightedMarkovSDE r).step z (FinSDE.stackedNoise p ε 0 ω)) (⟨0, hk⟩, i)) =
          D.drift hist + D.diffusion hist ⊙ ε 0 ω := by
        ext i
        simp [MarkovSDE.step_apply, FinSDE.toWeightedMarkovSDE_drift_apply,
          FinSDE.toWeightedMarkovSDE_diffusion_apply, FinSDE.stackedNoise_apply, hist]
      change (WithLp.toLp 2 fun i ↦ (r ^ (0 : ℕ))⁻¹ *
          ((D.toWeightedMarkovSDE r).step z (FinSDE.stackedNoise p ε 0 ω)) (⟨0, hk⟩, i)) ∈ Xset
      rwa [heq]
    | succ s =>
      have h0 : (⟨s + 1, hk⟩ : Fin (p + 1)) ≠ 0 := fun h ↦
        Nat.succ_ne_zero s (congrArg Fin.val h)
      have heq : (WithLp.toLp 2 fun i ↦ (r ^ (s + 1))⁻¹ *
          ((D.toWeightedMarkovSDE r).step z (FinSDE.stackedNoise p ε 0 ω)) (⟨s + 1, hk⟩, i)) =
          WithLp.toLp 2 fun i ↦ (r ^ s)⁻¹ * z (⟨s, by omega⟩, i) := by
        ext i
        simp only [MarkovSDE.step_apply, FinSDE.toWeightedMarkovSDE_drift_apply,
          FinSDE.toWeightedMarkovSDE_diffusion_apply, FinSDE.stackedNoise_apply, h0, ↓reduceIte,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel,
          mul_zero, add_zero]
        rw [pow_succ', mul_inv_rev, mul_assoc, ← mul_assoc r⁻¹ r, inv_mul_cancel₀ hr0.ne',
          one_mul]
      change (WithLp.toLp 2 fun i ↦ (r ^ (s + 1))⁻¹ *
          ((D.toWeightedMarkovSDE r).step z (FinSDE.stackedNoise p ε 0 ω)) (⟨s + 1, hk⟩, i)) ∈ Xset
      rw [heq]
      exact hz ⟨s, by omega⟩
  obtain ⟨μ_inf, ⟨hμ_supp, hμ_fix, hconv_op, hconv_Z⟩, huniq⟩ :=
    lasota_invariant_distribution (D.toWeightedMarkovSDE r)
      (ε := fun t : ℕ ↦ FinSDE.stackedNoise p ε t)
      hind_s hident_s hL2_s hclosed_s hne_s hdrift_s hdiff_s hinv_s hiii1 hiii2
  let proj0 : EuclideanSpace ℝ (Fin (p + 1) × ι) → EuclideanSpace ℝ ι :=
    fun z ↦ WithLp.toLp 2 fun i ↦ z (0, i)
  have hproj0 : Continuous proj0 :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) ((0 : Fin (p + 1)), i)).continuous)
  refine ⟨μ_inf, ⟨hμ_supp, hμ_fix, hconv_op, fun X hXinit hindX hsol ↦ ?_⟩, ?_⟩
  · have hZ0_meas : AEMeasurable (FinSDE.stackedWeightedProcess p r X 0) P := by
      have hm_pi : AEMeasurable (fun ω (pki : Fin (p + 1) × ι) ↦
          r ^ (pki.1 : ℕ) * X ((0 : ℤ) - (pki.1 : ℕ)) ω pki.2) P := by
        rw [aemeasurable_pi_iff]
        intro ⟨k, i⟩
        have hlo : -(p : ℤ) ≤ (0 : ℤ) - (k : ℕ) := by omega
        have hhi : (0 : ℤ) - (k : ℕ) ≤ 0 := by omega
        exact (continuous_const.mul
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).measurable.comp_aemeasurable
          (hXinit _ hlo hhi).1
      exact (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable hm_pi
    have hZ0_supp : ∀ᵐ ω ∂P,
        FinSDE.stackedWeightedProcess p r X 0 ω ∈ FinSDE.stackedWeightedClosedSet p r Xset := by
      have hall : ∀ᵐ ω ∂P, ∀ k : Fin (p + 1), X ((0 : ℤ) - (k : ℕ)) ω ∈ Xset :=
        ae_all_iff.2 fun k ↦ (hXinit _ (by omega) (by omega)).2
      filter_upwards [hall] with ω hω k
      have heq : (WithLp.toLp 2 fun i ↦
          (r ^ (k : ℕ))⁻¹ * (FinSDE.stackedWeightedProcess p r X 0 ω) (k, i)) =
          X ((0 : ℤ) - (k : ℕ)) ω := by
        ext i
        simp only [FinSDE.stackedWeightedProcess_apply]
        exact inv_mul_cancel_left₀ (pow_ne_zero _ hr0.ne') _
      rw [heq]; exact hω k
    have hind_sX : IndepFun (FinSDE.stackedWeightedProcess p r X 0)
        (fun ω (t : ℕ) ↦ FinSDE.stackedNoise p ε (t + 1) ω) P := by
      let Llin : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ (Fin (p + 1) × ι) :=
        { toFun := fun v ↦ WithLp.toLp 2 fun pki ↦ if pki.1 = 0 then v pki.2 else 0
          map_add' := fun x y ↦ by ext ⟨k, i⟩; by_cases hk : k = 0 <;> simp [hk]
          map_smul' := fun c x ↦ by ext ⟨k, i⟩; by_cases hk : k = 0 <;> simp [hk] }
      let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (Fin (p + 1) × ι) :=
        Llin.toContinuousLinearMap
      let liftSeq : (ℕ → EuclideanSpace ℝ ι) → (ℕ → EuclideanSpace ℝ (Fin (p + 1) × ι)) :=
        fun f t ↦ L (f t)
      have hlift_meas : Measurable liftSeq :=
        measurable_pi_iff.2 fun t ↦ L.continuous.measurable.comp (measurable_pi_apply t)
      have heq_noise : (fun ω (t : ℕ) ↦ FinSDE.stackedNoise p ε (t + 1) ω) =
          liftSeq ∘ (fun ω (t : ℕ) ↦ ε ((t : ℤ) + 1) ω) := by
        ext ω t pki; rfl
      rw [heq_noise]
      exact hindX.comp measurable_id hlift_meas
    have hZconv := hconv_Z (FinSDE.stackedWeightedProcess p r X) hZ0_meas hZ0_supp hind_sX
      (D.toWeightedMarkovSDE_isSolution hr0.ne' hsol)
    have hXconv : TendstoInDistribution (fun t : ℕ ↦ X (t : ℤ)) atTop proj0 (fun _ ↦ P)
        (μ_inf : Measure (EuclideanSpace ℝ (Fin (p + 1) × ι))) := by
      have heq_proj : (fun n : ℕ ↦ proj0 ∘ FinSDE.stackedWeightedProcess p r X n) =
          fun t : ℕ ↦ X (t : ℤ) := by
        ext t ω i; simp [proj0, FinSDE.stackedWeightedProcess_apply]
      exact heq_proj ▸ hZconv.continuous_comp hproj0
    exact ⟨hZconv, hXconv⟩
  · rintro ν ⟨hν_supp, hν_fix, -, -⟩
    have hconst : ∀ t : ℕ,
        ((D.toWeightedMarkovSDE r).markovOp (P.map (FinSDE.stackedNoise p ε 0)))^[t] ν = ν :=
      fun t ↦ by
        induction t with
        | zero => rfl
        | succ t ih => rw [Function.iterate_succ_apply', ih, hν_fix]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun t ↦ (hconst t).symm)
      (hconv_op ν hν_supp)

end SamplePathLasota

/-! ### 2. Appendix A.4 Lipschitz Sufficiency Bounds -/

section LipschitzBounds

private lemma inner_hadamard_right {ι : Type*} [Fintype ι] (u v w : EuclideanSpace ℝ ι) :
    ⟪u, v ⊙ w⟫ = ⟪u ⊙ v, w⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hadamard_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Lipschitz sufficiency for Lasota's strict `L¹` contraction (iii.1)
(`appendices/A-difference-equations.tex`, lines 186–192):
`Lf + Lg * E[‖e‖] < 1` implies `E[‖S.step x e - S.step y e‖] < ‖x - y‖` for all `x ≠ y`. -/
theorem lipschitz_implies_lasota_contraction {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (S : MarkovSDE ι) {P : Measure Ω} [IsProbabilityMeasure P] {Lf Lg : ℝ≥0}
    (hdrift : LipschitzWith Lf S.drift) (hdiff : LipschitzWith Lg S.diffusion)
    {e : Ω → EuclideanSpace ℝ ι} (he : Integrable e P)
    (hbound : (Lf : ℝ) + (Lg : ℝ) * ∫ ω, ‖e ω‖ ∂P < 1)
    {x y : EuclideanSpace ℝ ι} (hxy : x ≠ y) :
    ∫ ω, ‖S.step x (e ω) - S.step y (e ω)‖ ∂P < ‖x - y‖ := by
  have hle_pt : ∀ ω, ‖S.step x (e ω) - S.step y (e ω)‖ ≤
      ‖S.drift x - S.drift y‖ + ‖S.diffusion x - S.diffusion y‖ * ‖e ω‖ := fun ω ↦ by
    rw [show S.step x (e ω) - S.step y (e ω) =
      (S.drift x - S.drift y) + (S.diffusion x - S.diffusion y) ⊙ e ω by
        simp only [MarkovSDE.step_def, hadamard_sub_left]; abel]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_hadamard_le _ _))
  have hint : Integrable (fun ω ↦ ‖S.step x (e ω) - S.step y (e ω)‖) P := by
    have hcont : Continuous fun v : EuclideanSpace ℝ ι ↦ ‖S.step x v - S.step y v‖ :=
      ((continuous_step_snd S x).sub (continuous_step_snd S y)).norm
    refine ((integrable_const ‖S.drift x - S.drift y‖).add
      (he.norm.const_mul ‖S.diffusion x - S.diffusion y‖)).mono'
      (hcont.comp_aestronglyMeasurable he.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hle_pt ω
  have hle_int : ∫ ω, ‖S.step x (e ω) - S.step y (e ω)‖ ∂P ≤
      ‖S.drift x - S.drift y‖ + ‖S.diffusion x - S.diffusion y‖ * ∫ ω, ‖e ω‖ ∂P := by
    calc ∫ ω, ‖S.step x (e ω) - S.step y (e ω)‖ ∂P
        ≤ ∫ ω, (‖S.drift x - S.drift y‖ + ‖S.diffusion x - S.diffusion y‖ * ‖e ω‖) ∂P :=
          integral_mono hint ((integrable_const _).add (he.norm.const_mul _)) hle_pt
      _ = ‖S.drift x - S.drift y‖ + ‖S.diffusion x - S.diffusion y‖ * ∫ ω, ‖e ω‖ ∂P := by
          rw [integral_add (integrable_const _) (he.norm.const_mul _), integral_const,
            probReal_univ, one_smul, integral_const_mul]
  have hf : ‖S.drift x - S.drift y‖ ≤ (Lf : ℝ) * ‖x - y‖ := by
    simpa [dist_eq_norm] using hdrift.dist_le_mul x y
  have hg : ‖S.diffusion x - S.diffusion y‖ ≤ (Lg : ℝ) * ‖x - y‖ := by
    simpa [dist_eq_norm] using hdiff.dist_le_mul x y
  calc ∫ ω, ‖S.step x (e ω) - S.step y (e ω)‖ ∂P
      ≤ (Lf : ℝ) * ‖x - y‖ + ((Lg : ℝ) * ‖x - y‖) * ∫ ω, ‖e ω‖ ∂P :=
        hle_int.trans (add_le_add hf (mul_le_mul_of_nonneg_right hg
          (integral_nonneg fun _ ↦ norm_nonneg _)))
    _ = ((Lf : ℝ) + (Lg : ℝ) * ∫ ω, ‖e ω‖ ∂P) * ‖x - y‖ := by ring
    _ < 1 * ‖x - y‖ := mul_lt_mul_of_pos_right hbound (norm_pos_iff.2 (sub_ne_zero.2 hxy))
    _ = ‖x - y‖ := one_mul _

/-- Lipschitz sufficiency for Lasota's quadratic drift condition (iii.2)
(`appendices/A-difference-equations.tex`, lines 194–210): for centered `L²` noise `e`,
`(Lf : ℝ) ^ 2 + (Lg : ℝ) ^ 2 * E[‖e‖ ^ 2] < 1` implies
`∃ α β : ℝ, α < 1 ∧ ∀ x, E[‖S.step x e‖ ^ 2] ≤ α * ‖x‖ ^ 2 + β`. -/
theorem lipschitz_implies_lasota_drift {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (S : MarkovSDE ι) {P : Measure Ω} [IsProbabilityMeasure P] {Lf Lg : ℝ≥0}
    (hdrift : LipschitzWith Lf S.drift) (hdiff : LipschitzWith Lg S.diffusion)
    {e : Ω → EuclideanSpace ℝ ι} (he2 : MemLp e 2 P) (hmean : ∫ ω, e ω ∂P = 0)
    (hbound : (Lf : ℝ) ^ 2 + (Lg : ℝ) ^ 2 * ∫ ω, ‖e ω‖ ^ 2 ∂P < 1) :
    ∃ α β : ℝ, α < 1 ∧
      ∀ x : EuclideanSpace ℝ ι, ∫ ω, ‖S.step x (e ω)‖ ^ 2 ∂P ≤ α * ‖x‖ ^ 2 + β := by
  let σ2 : ℝ := ∫ ω, ‖e ω‖ ^ 2 ∂P
  have hσ2 : 0 ≤ σ2 := integral_nonneg fun _ ↦ sq_nonneg _
  let a : ℝ := (Lf : ℝ) ^ 2 + (Lg : ℝ) ^ 2 * σ2
  let m : ℝ := 2 * ((Lf : ℝ) * ‖S.drift 0‖ + (Lg : ℝ) * ‖S.diffusion 0‖ * σ2)
  let b : ℝ := ‖S.drift 0‖ ^ 2 + ‖S.diffusion 0‖ ^ 2 * σ2
  let α : ℝ := (a + 1) / 2; let β : ℝ := b + m ^ 2 / (4 * (α - a))
  have ha1 : a < 1 := hbound
  refine ⟨α, β, by dsimp [α]; linarith, fun x ↦ ?_⟩
  have he1 : Integrable e P := he2.integrable one_le_two
  have he_sq_int : Integrable (fun ω ↦ ‖e ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm he2.aestronglyMeasurable).1 he2
  have hcross_eq : (fun ω ↦ 2 * ⟪S.drift x, S.diffusion x ⊙ e ω⟫) =
      fun ω ↦ 2 * ⟪S.drift x ⊙ S.diffusion x, e ω⟫ := by ext ω; rw [inner_hadamard_right]
  have hcross_int : Integrable (fun ω ↦ 2 * ⟪S.drift x, S.diffusion x ⊙ e ω⟫) P := by
    rw [hcross_eq]; exact (he1.const_inner (S.drift x ⊙ S.diffusion x)).const_mul 2
  have hcross_zero : ∫ ω, 2 * ⟪S.drift x, S.diffusion x ⊙ e ω⟫ ∂P = 0 := by
    rw [hcross_eq, integral_const_mul, integral_inner he1 (S.drift x ⊙ S.diffusion x), hmean,
      inner_zero_right, mul_zero]
  have hdiff_int : Integrable (fun ω ↦ ‖S.diffusion x ⊙ e ω‖ ^ 2) P := by
    have hcont : Continuous fun v : EuclideanSpace ℝ ι ↦ ‖S.diffusion x ⊙ v‖ ^ 2 :=
      ((continuous_hadamard.comp (continuous_const.prodMk continuous_id)).norm).pow 2
    refine (he_sq_int.const_mul (‖S.diffusion x‖ ^ 2)).mono'
      (hcont.comp_aestronglyMeasurable he2.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_hadamard_sq_le _ _
  have hstep_int : ∫ ω, ‖S.step x (e ω)‖ ^ 2 ∂P ≤ ‖S.drift x‖ ^ 2 + ‖S.diffusion x‖ ^ 2 * σ2 := by
    have hexp : ∀ ω, ‖S.step x (e ω)‖ ^ 2 =
        (‖S.drift x‖ ^ 2 + 2 * ⟪S.drift x, S.diffusion x ⊙ e ω⟫) + ‖S.diffusion x ⊙ e ω‖ ^ 2 :=
      fun ω ↦ by rw [MarkovSDE.step_def, norm_add_sq_real]
    simp_rw [hexp]
    rw [integral_add (f := fun ω ↦ ‖S.drift x‖ ^ 2 + 2 * ⟪S.drift x, S.diffusion x ⊙ e ω⟫)
      (g := fun ω ↦ ‖S.diffusion x ⊙ e ω‖ ^ 2) ((integrable_const _).add hcross_int) hdiff_int,
      integral_add (f := fun _ ↦ ‖S.drift x‖ ^ 2)
        (g := fun ω ↦ 2 * ⟪S.drift x, S.diffusion x ⊙ e ω⟫) (integrable_const _) hcross_int,
      integral_const, probReal_univ, one_smul, hcross_zero, add_zero]
    refine add_le_add le_rfl ?_
    calc ∫ ω, ‖S.diffusion x ⊙ e ω‖ ^ 2 ∂P
        ≤ ∫ ω, ‖S.diffusion x‖ ^ 2 * ‖e ω‖ ^ 2 ∂P :=
          integral_mono hdiff_int (he_sq_int.const_mul _) (fun ω ↦ norm_hadamard_sq_le _ _)
      _ = ‖S.diffusion x‖ ^ 2 * σ2 := integral_const_mul _ _
  have hf_bound : ‖S.drift x‖ ≤ (Lf : ℝ) * ‖x‖ + ‖S.drift 0‖ := by
    have hd : ‖S.drift x - S.drift 0‖ ≤ (Lf : ℝ) * ‖x‖ := by
      simpa [dist_eq_norm] using hdrift.dist_le_mul x 0
    linarith [show ‖S.drift x‖ ≤ ‖S.drift x - S.drift 0‖ + ‖S.drift 0‖ by
      simpa using norm_add_le (S.drift x - S.drift 0) (S.drift 0)]
  have hg_bound : ‖S.diffusion x‖ ≤ (Lg : ℝ) * ‖x‖ + ‖S.diffusion 0‖ := by
    have hd : ‖S.diffusion x - S.diffusion 0‖ ≤ (Lg : ℝ) * ‖x‖ := by
      simpa [dist_eq_norm] using hdiff.dist_le_mul x 0
    linarith [show ‖S.diffusion x‖ ≤ ‖S.diffusion x - S.diffusion 0‖ + ‖S.diffusion 0‖ by
      simpa using norm_add_le (S.diffusion x - S.diffusion 0) (S.diffusion 0)]
  have hcombine : ‖S.drift x‖ ^ 2 + ‖S.diffusion x‖ ^ 2 * σ2 ≤ a * ‖x‖ ^ 2 + m * ‖x‖ + b := by
    have hf_sq := pow_le_pow_left₀ (norm_nonneg _) hf_bound 2
    have hg_mul := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hg_bound 2) hσ2
    dsimp [a, m, b]; nlinarith
  have hquad : a * ‖x‖ ^ 2 + m * ‖x‖ + b ≤ α * ‖x‖ ^ 2 + β := by
    have hsq : 0 ≤ (2 * (α - a) * ‖x‖ - m) ^ 2 := sq_nonneg _
    have h4 : 0 < 4 * (α - a) := by dsimp [α]; linarith
    have hdiv : 4 * (α - a) * (m ^ 2 / (4 * (α - a))) = m ^ 2 := mul_div_cancel₀ _ h4.ne'
    have hmul : 4 * (α - a) * (m * ‖x‖) ≤
        4 * (α - a) * ((α - a) * ‖x‖ ^ 2 + m ^ 2 / (4 * (α - a))) := by nlinarith
    have hle := le_of_mul_le_mul_left hmul h4; dsimp [β]; linarith
  exact hstep_int.trans (hcombine.trans hquad)

/-- Additive-noise specialization (`appendices/A-difference-equations.tex`, lines 212–213): when
`S.diffusion ≡ onesVec ι`, `(Lf : ℝ) < 1` implies both Lasota conditions (iii.1) and (iii.2). -/
theorem lipschitz_additive_noise_lasota {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (S : MarkovSDE ι) (hdiff_eq : S.diffusion = fun _ ↦ onesVec ι)
    {P : Measure Ω} [IsProbabilityMeasure P] {Lf : ℝ≥0} (hdrift : LipschitzWith Lf S.drift)
    (hLf : (Lf : ℝ) < 1) {e : Ω → EuclideanSpace ℝ ι} (he2 : MemLp e 2 P)
    (hmean : ∫ ω, e ω ∂P = 0) :
    (∀ x y : EuclideanSpace ℝ ι, x ≠ y → ∫ ω, ‖S.step x (e ω) - S.step y (e ω)‖ ∂P < ‖x - y‖) ∧
      ∃ α β : ℝ, α < 1 ∧
        ∀ x : EuclideanSpace ℝ ι, ∫ ω, ‖S.step x (e ω)‖ ^ 2 ∂P ≤ α * ‖x‖ ^ 2 + β := by
  have hdiff : LipschitzWith 0 S.diffusion := by rw [hdiff_eq]; exact LipschitzWith.const _
  have h1 : (Lf : ℝ) + ((0 : ℝ≥0) : ℝ) * ∫ ω, ‖e ω‖ ∂P < 1 := by simpa using hLf
  have h2 : (Lf : ℝ) ^ 2 + ((0 : ℝ≥0) : ℝ) ^ 2 * ∫ ω, ‖e ω‖ ^ 2 ∂P < 1 := by
    have hnn : 0 ≤ (Lf : ℝ) := Lf.coe_nonneg
    simpa using (by nlinarith : (Lf : ℝ) ^ 2 < 1)
  exact ⟨fun x y hxy ↦
      lipschitz_implies_lasota_contraction S hdrift hdiff (he2.integrable one_le_two) h1 hxy,
    lipschitz_implies_lasota_drift S hdrift hdiff he2 hmean h2⟩

private lemma continuous_of_sum_lip {ι α : Type*} [Fintype ι] {p : ℕ}
    [NormedAddCommGroup α] (f : (Fin (p + 1) → EuclideanSpace ℝ ι) → α) (c : Fin (p + 1) → ℝ≥0)
    (hlip : ∀ h₁ h₂ : Fin (p + 1) → EuclideanSpace ℝ ι,
      ‖f h₁ - f h₂‖ ≤ ∑ k : Fin (p + 1), (c k : ℝ) * ‖h₁ k - h₂ k‖) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro h
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let C : ℝ := 1 + ∑ k : Fin (p + 1), (c k : ℝ)
  have hC : 0 < C := by positivity
  have hnb : ∀ᶠ h' in 𝓝 h, ∀ k : Fin (p + 1), h' k ∈ Metric.ball (h k) (ε / C) :=
    eventually_all.2 fun k ↦
      (continuous_apply k).tendsto h (Metric.ball_mem_nhds _ (div_pos hε hC))
  refine hnb.mono fun h' hh' ↦ ?_
  rw [dist_eq_norm]
  have hle : ‖f h' - f h‖ ≤ (∑ k : Fin (p + 1), (c k : ℝ)) * (ε / C) := by
    calc ‖f h' - f h‖ ≤ ∑ k : Fin (p + 1), (c k : ℝ) * ‖h' k - h k‖ := hlip h' h
      _ ≤ ∑ k : Fin (p + 1), (c k : ℝ) * (ε / C) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (dist_eq_norm (h' k) (h k) ▸ (Metric.mem_ball.1 (hh' k)).le) (c k).coe_nonneg
      _ = (∑ k : Fin (p + 1), (c k : ℝ)) * (ε / C) := (Finset.sum_mul _ _ _).symm
  have hlt : (∑ k : Fin (p + 1), (c k : ℝ)) * (ε / C) < C * (ε / C) :=
    mul_lt_mul_of_pos_right (by dsimp [C]; linarith) (div_pos hε hC)
  rw [mul_div_cancel₀ _ hC.ne'] at hlt
  exact hle.trans_lt hlt

/-- Per-lag Lipschitz constants `c, d : Fin (p + 1) → ℝ≥0` lift to global Lipschitz constants
`√(r² + ∑ (c k / r^k)²)` and `√(∑ (d k / r^k)²)` on `D.toWeightedMarkovSDE r`. -/
theorem FinSDE.lipschitzWith_toWeightedMarkovSDE {ι : Type*} [Fintype ι] {p : ℕ}
    (D : FinSDE ι (p + 1)) (r : ℝ) (hr0 : 0 < r) (c d : Fin (p + 1) → ℝ≥0)
    (hdrift_lip : ∀ h₁ h₂ : Fin (p + 1) → EuclideanSpace ℝ ι,
      ‖D.drift h₁ - D.drift h₂‖ ≤ ∑ k : Fin (p + 1), (c k : ℝ) * ‖h₁ k - h₂ k‖)
    (hdiff_lip : ∀ h₁ h₂ : Fin (p + 1) → EuclideanSpace ℝ ι,
      ‖D.diffusion h₁ - D.diffusion h₂‖ ≤ ∑ k : Fin (p + 1), (d k : ℝ) * ‖h₁ k - h₂ k‖) :
    LipschitzWith
        (NNReal.mk (Real.sqrt (r ^ 2 + ∑ k : Fin (p + 1), ((c k : ℝ) / r ^ (k : ℕ)) ^ 2))
          (Real.sqrt_nonneg _)) (D.toWeightedMarkovSDE r).drift ∧
      LipschitzWith
        (NNReal.mk (Real.sqrt (∑ k : Fin (p + 1), ((d k : ℝ) / r ^ (k : ℕ)) ^ 2))
          (Real.sqrt_nonneg _)) (D.toWeightedMarkovSDE r).diffusion := by
  let slice : EuclideanSpace ℝ (Fin (p + 1) × ι) → Fin (p + 1) → EuclideanSpace ℝ ι :=
    fun u k ↦ WithLp.toLp 2 fun i ↦ u (k, i)
  let unpack : EuclideanSpace ℝ (Fin (p + 1) × ι) → Fin (p + 1) → EuclideanSpace ℝ ι :=
    fun u k ↦ WithLp.toLp 2 fun i ↦ (r ^ (k : ℕ))⁻¹ * u (k, i)
  have hnorm_slice : ∀ u : EuclideanSpace ℝ (Fin (p + 1) × ι),
      ‖u‖ ^ 2 = ∑ k : Fin (p + 1), ‖slice u k‖ ^ 2 := fun u ↦ by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    exact Fintype.sum_prod_type _
  have hunpack_diff : ∀ z z' : EuclideanSpace ℝ (Fin (p + 1) × ι), ∀ k : Fin (p + 1),
      ‖unpack z k - unpack z' k‖ = (r ^ (k : ℕ))⁻¹ * ‖slice (z - z') k‖ := fun z z' k ↦ by
    have heq : unpack z k - unpack z' k = (r ^ (k : ℕ))⁻¹ • slice (z - z') k := by
      ext i; simp [unpack, slice, mul_sub]
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg hr0.le _))]
  have hsum_cast : ∀ u : EuclideanSpace ℝ (Fin (p + 1) × ι),
      ∑ m : Fin p, ‖slice u m.castSucc‖ ^ 2 ≤ ‖u‖ ^ 2 := fun u ↦ by
    rw [hnorm_slice u, Fin.sum_univ_castSucc]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hsq_sum : ∀ (w : Fin (p + 1) → ℝ≥0) (F : (Fin (p + 1) → EuclideanSpace ℝ ι) →
      EuclideanSpace ℝ ι),
      (∀ h₁ h₂, ‖F h₁ - F h₂‖ ≤ ∑ k : Fin (p + 1), (w k : ℝ) * ‖h₁ k - h₂ k‖) →
      ∀ z z' : EuclideanSpace ℝ (Fin (p + 1) × ι),
        ‖F (unpack z) - F (unpack z')‖ ^ 2 ≤
          (∑ k : Fin (p + 1), ((w k : ℝ) / r ^ (k : ℕ)) ^ 2) * ‖z - z'‖ ^ 2 := by
    intro w F hF z z'
    have h1 : ‖F (unpack z) - F (unpack z')‖ ≤
        ∑ k : Fin (p + 1), ((w k : ℝ) / r ^ (k : ℕ)) * ‖slice (z - z') k‖ := by
      refine (hF (unpack z) (unpack z')).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [hunpack_diff z z' k, div_eq_mul_inv, mul_assoc]
    have h2 : ‖F (unpack z) - F (unpack z')‖ ^ 2 ≤
        (∑ k : Fin (p + 1), ((w k : ℝ) / r ^ (k : ℕ)) * ‖slice (z - z') k‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine h2.trans ?_
    simpa [hnorm_slice (z - z')] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k : Fin (p + 1) ↦ (w k : ℝ) / r ^ (k : ℕ)) (fun k : Fin (p + 1) ↦ ‖slice (z - z') k‖)
  constructor
  · rw [lipschitzWith_iff_dist_le_mul]
    intro z z'
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mk]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    have hrad : 0 ≤ r ^ 2 + ∑ k : Fin (p + 1), ((c k : ℝ) / r ^ (k : ℕ)) ^ 2 := by positivity
    rw [mul_pow, Real.sq_sqrt hrad]
    have hdiff0 : slice ((D.toWeightedMarkovSDE r).drift z - (D.toWeightedMarkovSDE r).drift z') 0 =
        D.drift (unpack z) - D.drift (unpack z') := by
      ext i
      simp [slice, unpack, FinSDE.toWeightedMarkovSDE_drift_apply]
    have hdiff_succ (m : Fin p) :
        slice ((D.toWeightedMarkovSDE r).drift z - (D.toWeightedMarkovSDE r).drift z') m.succ =
          r • slice (z - z') m.castSucc := by
      ext i
      simp [slice, FinSDE.toWeightedMarkovSDE_drift_apply, mul_sub]
      rfl
    rw [hnorm_slice ((D.toWeightedMarkovSDE r).drift z - (D.toWeightedMarkovSDE r).drift z'),
      Fin.sum_univ_succ, hdiff0]
    have htail : ∑ m : Fin p,
        ‖slice ((D.toWeightedMarkovSDE r).drift z -
          (D.toWeightedMarkovSDE r).drift z') m.succ‖ ^ 2 ≤
        r ^ 2 * ‖z - z'‖ ^ 2 := by
      have hterm (m : Fin p) :
          ‖slice ((D.toWeightedMarkovSDE r).drift z -
            (D.toWeightedMarkovSDE r).drift z') m.succ‖ ^ 2 =
            r ^ 2 * ‖slice (z - z') m.castSucc‖ ^ 2 := by
        rw [hdiff_succ m, norm_smul, mul_pow, Real.norm_of_nonneg hr0.le]
      simp_rw [hterm, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum_cast (z - z')) (sq_nonneg r)
    have hhead := hsq_sum c D.drift hdrift_lip z z'
    linarith
  · rw [lipschitzWith_iff_dist_le_mul]
    intro z z'
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mk]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    have hrad : 0 ≤ ∑ k : Fin (p + 1), ((d k : ℝ) / r ^ (k : ℕ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [mul_pow, Real.sq_sqrt hrad]
    have hdiff0 : slice ((D.toWeightedMarkovSDE r).diffusion z -
        (D.toWeightedMarkovSDE r).diffusion z') 0 =
        D.diffusion (unpack z) - D.diffusion (unpack z') := by
      ext i
      simp [slice, unpack, FinSDE.toWeightedMarkovSDE_diffusion_apply]
    have hdiff_succ (m : Fin p) :
        slice ((D.toWeightedMarkovSDE r).diffusion z -
          (D.toWeightedMarkovSDE r).diffusion z') m.succ = 0 := by
      ext i
      simp [slice, FinSDE.toWeightedMarkovSDE_diffusion_apply]
    rw [hnorm_slice ((D.toWeightedMarkovSDE r).diffusion z -
        (D.toWeightedMarkovSDE r).diffusion z'), Fin.sum_univ_succ, hdiff0]
    simp only [hdiff_succ, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, add_zero]
    exact hsq_sum d D.diffusion hdiff_lip z z'

/-- Weighted Lipschitz sufficiency theorem for `(p + 1)`-lag `FinSDE`s (`appendix A.4`):
per-lag Lipschitz constants satisfying the weighted Lasota inequalities imply all hypotheses and
conclusions of `lasota_finSDE_invariant_distribution`. -/
theorem finSDE_weighted_lipschitz_lasota {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {p : ℕ} (D : FinSDE ι (p + 1)) (r : ℝ) (hr0 : 0 < r) {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℤ → Ω → EuclideanSpace ℝ ι} {covE : Matrix ι ι ℝ} (hε : IsIIDWhiteNoise ε covE P)
    (c d : Fin (p + 1) → ℝ≥0)
    (hdrift_lip : ∀ h₁ h₂ : Fin (p + 1) → EuclideanSpace ℝ ι,
      ‖D.drift h₁ - D.drift h₂‖ ≤ ∑ k : Fin (p + 1), (c k : ℝ) * ‖h₁ k - h₂ k‖)
    (hdiff_lip : ∀ h₁ h₂ : Fin (p + 1) → EuclideanSpace ℝ ι,
      ‖D.diffusion h₁ - D.diffusion h₂‖ ≤ ∑ k : Fin (p + 1), (d k : ℝ) * ‖h₁ k - h₂ k‖)
    (hbound1 : Real.sqrt (r ^ 2 + ∑ k : Fin (p + 1), ((c k : ℝ) / r ^ (k : ℕ)) ^ 2) +
      Real.sqrt (∑ k : Fin (p + 1), ((d k : ℝ) / r ^ (k : ℕ)) ^ 2) * ∫ ω, ‖ε 0 ω‖ ∂P < 1)
    (hbound2 : (r ^ 2 + ∑ k : Fin (p + 1), ((c k : ℝ) / r ^ (k : ℕ)) ^ 2) +
      (∑ k : Fin (p + 1), ((d k : ℝ) / r ^ (k : ℕ)) ^ 2) * ∫ ω, ‖ε 0 ω‖ ^ 2 ∂P < 1)
    {Xset : Set (EuclideanSpace ℝ ι)} (hX : IsClosed Xset) (hXne : Xset.Nonempty)
    (hinv : ∀ hist : Fin (p + 1) → EuclideanSpace ℝ ι, (∀ k : Fin (p + 1), hist k ∈ Xset) →
      ∀ᵐ ω ∂P, D.drift hist + D.diffusion hist ⊙ ε 0 ω ∈ Xset) :
    ∃! μ_inf : ProbabilityMeasure (EuclideanSpace ℝ (Fin (p + 1) × ι)),
      (∀ᵐ z ∂(μ_inf : Measure (EuclideanSpace ℝ (Fin (p + 1) × ι))),
        z ∈ FinSDE.stackedWeightedClosedSet p r Xset) ∧
      (D.toWeightedMarkovSDE r).markovOp (P.map (FinSDE.stackedNoise p ε 0)) μ_inf = μ_inf ∧
      (∀ μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin (p + 1) × ι)),
        (∀ᵐ z ∂(μ₀ : Measure (EuclideanSpace ℝ (Fin (p + 1) × ι))),
          z ∈ FinSDE.stackedWeightedClosedSet p r Xset) →
        Tendsto (fun t ↦
          ((D.toWeightedMarkovSDE r).markovOp (P.map (FinSDE.stackedNoise p ε 0)))^[t] μ₀)
          atTop (𝓝 μ_inf)) ∧
      (∀ X : ℤ → Ω → EuclideanSpace ℝ ι,
        (∀ s : ℤ, -(p : ℤ) ≤ s → s ≤ 0 → AEMeasurable (X s) P ∧ ∀ᵐ ω ∂P, X s ω ∈ Xset) →
        IndepFun (FinSDE.stackedWeightedProcess p r X 0)
          (fun ω (t : ℕ) ↦ ε ((t : ℤ) + 1) ω) P →
        D.IsSolution P X ε →
        TendstoInDistribution (FinSDE.stackedWeightedProcess p r X) atTop id (fun _ ↦ P)
          (μ_inf : Measure (EuclideanSpace ℝ (Fin (p + 1) × ι))) ∧
        TendstoInDistribution (fun t : ℕ ↦ X (t : ℤ)) atTop
          (fun z : EuclideanSpace ℝ (Fin (p + 1) × ι) ↦ WithLp.toLp 2 fun i ↦ z (0, i))
          (fun _ ↦ P) (μ_inf : Measure (EuclideanSpace ℝ (Fin (p + 1) × ι)))) := by
  obtain ⟨hlip_f, hlip_g⟩ :=
    D.lipschitzWith_toWeightedMarkovSDE r hr0 c d hdrift_lip hdiff_lip
  have hL2_s : MemLp (FinSDE.stackedNoise p ε 0) 2 P :=
    (FinSDE.stackedNoise_iid p hε.1 hε.2.1 hε.2.2.1).2.2
  have hmean_s : ∫ ω, FinSDE.stackedNoise p ε 0 ω ∂P = 0 :=
    FinSDE.integral_stackedNoise_eq_zero p (hε.2.2.1.integrable one_le_two) hε.2.2.2.1
  have hnorm1 : ∫ ω, ‖FinSDE.stackedNoise p ε 0 ω‖ ∂P = ∫ ω, ‖ε 0 ω‖ ∂P := by
    simp_rw [FinSDE.norm_stackedNoise]
  have hnorm2 : ∫ ω, ‖FinSDE.stackedNoise p ε 0 ω‖ ^ 2 ∂P = ∫ ω, ‖ε 0 ω‖ ^ 2 ∂P := by
    simp_rw [FinSDE.norm_stackedNoise]
  have hb1 : Real.sqrt (r ^ 2 + ∑ k : Fin (p + 1), ((c k : ℝ) / r ^ (k : ℕ)) ^ 2) +
      Real.sqrt (∑ k : Fin (p + 1), ((d k : ℝ) / r ^ (k : ℕ)) ^ 2) *
        ∫ ω, ‖FinSDE.stackedNoise p ε 0 ω‖ ∂P < 1 := by
    rwa [hnorm1]
  have hb2 : (Real.sqrt (r ^ 2 + ∑ k : Fin (p + 1), ((c k : ℝ) / r ^ (k : ℕ)) ^ 2)) ^ 2 +
      (Real.sqrt (∑ k : Fin (p + 1), ((d k : ℝ) / r ^ (k : ℕ)) ^ 2)) ^ 2 *
        ∫ ω, ‖FinSDE.stackedNoise p ε 0 ω‖ ^ 2 ∂P < 1 := by
    have hr1 : 0 ≤ r ^ 2 + ∑ k : Fin (p + 1), ((c k : ℝ) / r ^ (k : ℕ)) ^ 2 := by positivity
    have hr2 : 0 ≤ ∑ k : Fin (p + 1), ((d k : ℝ) / r ^ (k : ℕ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [Real.sq_sqrt hr1, Real.sq_sqrt hr2, hnorm2]
    exact hbound2
  have hiii1 : ∀ x ∈ FinSDE.stackedWeightedClosedSet p r Xset,
      ∀ y ∈ FinSDE.stackedWeightedClosedSet p r Xset, x ≠ y →
      ∫ ω, ‖(D.toWeightedMarkovSDE r).step x (FinSDE.stackedNoise p ε 0 ω) -
        (D.toWeightedMarkovSDE r).step y (FinSDE.stackedNoise p ε 0 ω)‖ ∂P < ‖x - y‖ :=
    fun x _ y _ hxy ↦ lipschitz_implies_lasota_contraction (D.toWeightedMarkovSDE r)
      hlip_f hlip_g (hL2_s.integrable one_le_two) hb1 hxy
  have hiii2 : ∃ α β : ℝ, α < 1 ∧ ∀ x ∈ FinSDE.stackedWeightedClosedSet p r Xset,
      ∫ ω, ‖(D.toWeightedMarkovSDE r).step x (FinSDE.stackedNoise p ε 0 ω)‖ ^ 2 ∂P ≤
        α * ‖x‖ ^ 2 + β := by
    obtain ⟨α, β, hα, hquad⟩ :=
      lipschitz_implies_lasota_drift (D.toWeightedMarkovSDE r) hlip_f hlip_g hL2_s hmean_s hb2
    exact ⟨α, β, hα, fun x _ ↦ hquad x⟩
  exact lasota_finSDE_invariant_distribution D r hr0 hε hX hXne
    (continuous_of_sum_lip D.drift c hdrift_lip).continuousOn
    (continuous_of_sum_lip D.diffusion d hdiff_lip).continuousOn hinv hiii1 hiii2

/-- Concrete nonlinear `2`-lag (`p = 1`) stochastic difference equation on `EuclideanSpace ℝ ι`:
`X_t = (1 / 4) X_{t-1} + (1 / 8) sin(X_{t-2}) + ε_t`. -/
def twoLagNonlinearFinSDE (ι : Type*) : FinSDE ι 2 where
  drift hist := (1 / 4 : ℝ) • hist 0 + (1 / 8 : ℝ) • WithLp.toLp 2 fun i ↦ Real.sin (hist 1 i)
  diffusion _ := onesVec ι

private lemma twoLagNonlinearFinSDE_drift_lip {ι : Type*} [Fintype ι]
    (h₁ h₂ : Fin 2 → EuclideanSpace ℝ ι) :
    ‖(twoLagNonlinearFinSDE ι).drift h₁ - (twoLagNonlinearFinSDE ι).drift h₂‖ ≤
      ∑ k : Fin 2, ((if k = 0 then (1 / 4 : ℝ≥0) else (1 / 8 : ℝ≥0) : ℝ≥0) : ℝ) *
        ‖h₁ k - h₂ k‖ := by
  let s1 := WithLp.toLp 2 fun i ↦ Real.sin (h₁ 1 i)
  let s2 := WithLp.toLp 2 fun i ↦ Real.sin (h₂ 1 i)
  have hsin_norm : ‖s1 - s2‖ ≤ ‖h₁ 1 - h₂ 1‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, s1, s2, PiLp.sub_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hli : |Real.sin (h₁ 1 i) - Real.sin (h₂ 1 i)| ≤ |h₁ 1 i - h₂ 1 i| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (h₁ 1 i) (h₂ 1 i)
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hli 2
  have heq : (twoLagNonlinearFinSDE ι).drift h₁ - (twoLagNonlinearFinSDE ι).drift h₂ =
      (1 / 4 : ℝ) • (h₁ 0 - h₂ 0) + (1 / 8 : ℝ) • (s1 - s2) := by
    simp only [twoLagNonlinearFinSDE, smul_sub, s1, s2]; abel
  rw [heq, Fin.sum_univ_two]
  simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left hsin_norm (by norm_num)

private lemma twoLagNonlinearFinSDE_lasota_hyps {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℤ → Ω → EuclideanSpace ℝ ι}
    {covE : Matrix ι ι ℝ} (hε : IsIIDWhiteNoise ε covE P) :
    ContinuousOn (twoLagNonlinearFinSDE ι).drift
        (Set.pi Set.univ fun _ : Fin 2 ↦ (Set.univ : Set (EuclideanSpace ℝ ι))) ∧
      ContinuousOn (twoLagNonlinearFinSDE ι).diffusion
        (Set.pi Set.univ fun _ : Fin 2 ↦ (Set.univ : Set (EuclideanSpace ℝ ι))) ∧
      (∀ x ∈ FinSDE.stackedWeightedClosedSet 1 (1 / 2 : ℝ) Set.univ,
        ∀ y ∈ FinSDE.stackedWeightedClosedSet 1 (1 / 2 : ℝ) Set.univ, x ≠ y →
        ∫ ω, ‖((twoLagNonlinearFinSDE ι).toWeightedMarkovSDE (1 / 2)).step x
          (FinSDE.stackedNoise 1 ε 0 ω) -
          ((twoLagNonlinearFinSDE ι).toWeightedMarkovSDE (1 / 2)).step y
            (FinSDE.stackedNoise 1 ε 0 ω)‖ ∂P < ‖x - y‖) ∧
      (∃ α β : ℝ, α < 1 ∧
        ∀ x ∈ FinSDE.stackedWeightedClosedSet 1 (1 / 2 : ℝ) Set.univ,
          ∫ ω, ‖((twoLagNonlinearFinSDE ι).toWeightedMarkovSDE (1 / 2)).step x
            (FinSDE.stackedNoise 1 ε 0 ω)‖ ^ 2 ∂P ≤ α * ‖x‖ ^ 2 + β) := by
  let c : Fin 2 → ℝ≥0 := fun k ↦ if k = 0 then 1 / 4 else 1 / 8
  obtain ⟨hlip_f, hlip_g⟩ := (twoLagNonlinearFinSDE ι).lipschitzWith_toWeightedMarkovSDE
    (1 / 2) (by norm_num) c 0 twoLagNonlinearFinSDE_drift_lip
    (fun _ _ ↦ by simp [twoLagNonlinearFinSDE])
  have hL2_s : MemLp (FinSDE.stackedNoise 1 ε 0) 2 P :=
    (FinSDE.stackedNoise_iid 1 hε.1 hε.2.1 hε.2.2.1).2.2
  have hmean_s : ∫ ω, FinSDE.stackedNoise 1 ε 0 ω ∂P = 0 :=
    FinSDE.integral_stackedNoise_eq_zero 1 (hε.2.2.1.integrable one_le_two) hε.2.2.2.1
  have hsum_c : (1 / 2 : ℝ) ^ 2 +
      ∑ k : Fin 2, ((c k : ℝ) / (1 / 2 : ℝ) ^ (k : ℕ)) ^ 2 = 3 / 8 := by
    rw [Fin.sum_univ_two]; norm_num [c]
  have hb1 : Real.sqrt ((1 / 2 : ℝ) ^ 2 +
      ∑ k : Fin 2, ((c k : ℝ) / (1 / 2 : ℝ) ^ (k : ℕ)) ^ 2) +
      Real.sqrt (∑ k : Fin 2, (((0 : Fin 2 → ℝ≥0) k : ℝ) / (1 / 2 : ℝ) ^ (k : ℕ)) ^ 2) *
        ∫ ω, ‖FinSDE.stackedNoise 1 ε 0 ω‖ ∂P < 1 := by
    rw [hsum_c]
    simp only [Pi.zero_apply, NNReal.coe_zero, zero_div, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, Finset.sum_const_zero, Real.sqrt_zero, zero_mul, add_zero]
    exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hb2 : (Real.sqrt ((1 / 2 : ℝ) ^ 2 +
      ∑ k : Fin 2, ((c k : ℝ) / (1 / 2 : ℝ) ^ (k : ℕ)) ^ 2)) ^ 2 +
      (Real.sqrt (∑ k : Fin 2, (((0 : Fin 2 → ℝ≥0) k : ℝ) / (1 / 2 : ℝ) ^ (k : ℕ)) ^ 2)) ^ 2 *
        ∫ ω, ‖FinSDE.stackedNoise 1 ε 0 ω‖ ^ 2 ∂P < 1 := by
    have hsq : Real.sqrt (3 / 8 : ℝ) ^ 2 = 3 / 8 := Real.sq_sqrt (by norm_num)
    rw [hsum_c, hsq]; norm_num
  refine ⟨(continuous_of_sum_lip _ c twoLagNonlinearFinSDE_drift_lip).continuousOn,
    (continuous_of_sum_lip _ 0 (fun _ _ ↦ by simp [twoLagNonlinearFinSDE])).continuousOn,
    fun x _ y _ hxy ↦ lipschitz_implies_lasota_contraction _ hlip_f hlip_g
      (hL2_s.integrable one_le_two) hb1 hxy, ?_⟩
  obtain ⟨α, β, hα, hquad⟩ :=
    lipschitz_implies_lasota_drift _ hlip_f hlip_g hL2_s hmean_s hb2
  exact ⟨α, β, hα, fun x _ ↦ hquad x⟩

/-- The `2`-lag nonlinear SDE `twoLagNonlinearFinSDE ι` satisfies all hypotheses of
`lasota_finSDE_invariant_distribution` on `Set.univ` with lag weight `r = 1 / 2` under any
`IsIIDWhiteNoise` innovation process `ε`. -/
theorem twoLagNonlinearFinSDE_lasota {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℤ → Ω → EuclideanSpace ℝ ι}
    {covE : Matrix ι ι ℝ} (hε : IsIIDWhiteNoise ε covE P) :
    ∃! μ_inf : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2 × ι)),
      ((twoLagNonlinearFinSDE ι).toWeightedMarkovSDE (1 / 2)).markovOp
        (P.map (FinSDE.stackedNoise 1 ε 0)) μ_inf = μ_inf ∧
      (∀ μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2 × ι)),
        Tendsto (fun t ↦
          (((twoLagNonlinearFinSDE ι).toWeightedMarkovSDE (1 / 2)).markovOp
            (P.map (FinSDE.stackedNoise 1 ε 0)))^[t] μ₀)
          atTop (𝓝 μ_inf)) ∧
      (∀ X : ℤ → Ω → EuclideanSpace ℝ ι,
        (∀ s : ℤ, -(1 : ℤ) ≤ s → s ≤ 0 → AEMeasurable (X s) P) →
        IndepFun (FinSDE.stackedWeightedProcess 1 (1 / 2) X 0)
          (fun ω (t : ℕ) ↦ ε ((t : ℤ) + 1) ω) P →
        (twoLagNonlinearFinSDE ι).IsSolution P X ε →
        TendstoInDistribution (FinSDE.stackedWeightedProcess 1 (1 / 2) X) atTop id (fun _ ↦ P)
          (μ_inf : Measure (EuclideanSpace ℝ (Fin 2 × ι))) ∧
        TendstoInDistribution (fun t : ℕ ↦ X (t : ℤ)) atTop
          (fun z : EuclideanSpace ℝ (Fin 2 × ι) ↦ WithLp.toLp 2 fun i ↦ z (0, i))
          (fun _ ↦ P) (μ_inf : Measure (EuclideanSpace ℝ (Fin 2 × ι)))) := by
  obtain ⟨hdrift, hdiff, hiii1, hiii2⟩ := twoLagNonlinearFinSDE_lasota_hyps hε
  obtain ⟨μ_inf, ⟨-, hfix, hconv_op, hconv_X⟩, huniq⟩ :=
    lasota_finSDE_invariant_distribution (twoLagNonlinearFinSDE ι) (1 / 2) (by norm_num) hε
      isClosed_univ Set.univ_nonempty hdrift hdiff
      (fun _ _ ↦ ae_of_all _ fun _ ↦ Set.mem_univ _) hiii1 hiii2
  refine ⟨μ_inf, ⟨hfix, fun μ₀ ↦ hconv_op μ₀ (ae_of_all _ fun _ _ ↦ Set.mem_univ _),
    fun X hXm hind hsol ↦ hconv_X X (fun s hlo hhi ↦ ⟨hXm s hlo hhi, ae_of_all _ fun _ ↦
      Set.mem_univ _⟩) hind hsol⟩, ?_⟩
  rintro ν ⟨hν_fix, hν_op, hν_X⟩
  exact huniq ν ⟨ae_of_all _ fun _ _ ↦ Set.mem_univ _, hν_fix, fun μ₀ _ ↦ hν_op μ₀,
    fun X hXm hind hsol ↦ hν_X X (fun s hlo hhi ↦ (hXm s hlo hhi).1) hind hsol⟩

/-- Joint intended-domain non-vacuity of `lasota_finSDE_invariant_distribution` for genuine
multi-lag (`p = 1`, `2`-lag) nonlinear SDEs on a non-singleton closed set `Set.univ`: constructs a
non-degenerate i.i.d. standard Gaussian noise sequence (`covE = 1`) and verifies all hypotheses
of `lasota_finSDE_invariant_distribution` simultaneously at `r = 1 / 2`. -/
theorem twoLagNonlinearFinSDE_nonvacuous_witness.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ε : ℤ → Ω → EuclideanSpace ℝ ι),
      (∃ x y : EuclideanSpace ℝ ι, x ∈ (Set.univ : Set (EuclideanSpace ℝ ι)) ∧
        y ∈ (Set.univ : Set (EuclideanSpace ℝ ι)) ∧ x ≠ y) ∧
      IsIIDWhiteNoise ε (1 : Matrix ι ι ℝ) P ∧
      ContinuousOn (twoLagNonlinearFinSDE ι).drift
        (Set.pi Set.univ fun _ : Fin 2 ↦ (Set.univ : Set (EuclideanSpace ℝ ι))) ∧
      ContinuousOn (twoLagNonlinearFinSDE ι).diffusion
        (Set.pi Set.univ fun _ : Fin 2 ↦ (Set.univ : Set (EuclideanSpace ℝ ι))) ∧
      (∀ hist : Fin 2 → EuclideanSpace ℝ ι,
        (∀ k : Fin 2, hist k ∈ (Set.univ : Set (EuclideanSpace ℝ ι))) →
        ∀ᵐ ω ∂P, (twoLagNonlinearFinSDE ι).drift hist +
          (twoLagNonlinearFinSDE ι).diffusion hist ⊙ ε 0 ω ∈
            (Set.univ : Set (EuclideanSpace ℝ ι))) ∧
      (∀ x ∈ FinSDE.stackedWeightedClosedSet 1 (1 / 2 : ℝ) Set.univ,
        ∀ y ∈ FinSDE.stackedWeightedClosedSet 1 (1 / 2 : ℝ) Set.univ, x ≠ y →
        ∫ ω, ‖((twoLagNonlinearFinSDE ι).toWeightedMarkovSDE (1 / 2)).step x
          (FinSDE.stackedNoise 1 ε 0 ω) -
          ((twoLagNonlinearFinSDE ι).toWeightedMarkovSDE (1 / 2)).step y
            (FinSDE.stackedNoise 1 ε 0 ω)‖ ∂P < ‖x - y‖) ∧
      (∃ α β : ℝ, α < 1 ∧
        ∀ x ∈ FinSDE.stackedWeightedClosedSet 1 (1 / 2 : ℝ) Set.univ,
          ∫ ω, ‖((twoLagNonlinearFinSDE ι).toWeightedMarkovSDE (1 / 2)).step x
            (FinSDE.stackedNoise 1 ε 0 ω)‖ ^ 2 ∂P ≤ α * ‖x‖ ^ 2 + β) ∧
      (∃! μ_inf : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2 × ι)),
        ((twoLagNonlinearFinSDE ι).toWeightedMarkovSDE (1 / 2)).markovOp
          (P.map (FinSDE.stackedNoise 1 ε 0)) μ_inf = μ_inf) := by
  let ν : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 1
  have : IsGaussian ν := show IsGaussian (multivariateGaussian 0 1) from
    (multivariateGaussian_zero_one (ι := ι)).symm ▸
      (inferInstance : IsGaussian (stdGaussian (EuclideanSpace ℝ ι)))
  let P : Measure (ℤ → EuclideanSpace ℝ ι) := Measure.infinitePi fun _ : ℤ ↦ ν
  let ε : ℤ → (ℤ → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι := fun t ω ↦ ω t
  have hind : iIndepFun ε P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hident : ∀ t : ℤ, IdentDistrib (ε t) (ε 0) P P := fun t ↦
    ⟨(measurable_pi_apply t).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      by dsimp only [P, ε]; rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩
  have hL2 : MemLp (ε 0) 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply 0).aemeasurable).1 (by
      dsimp only [P, ε]
      rw [Measure.infinitePi_map_eval]
      exact IsGaussian.memLp_id ν 2 (by norm_num))
  have hmean : ∫ ω, ε 0 ω ∂P = 0 := by
    have hmap := integral_map (μ := P) (φ := ε 0) (f := fun y : EuclideanSpace ℝ ι ↦ y)
      (measurable_pi_apply 0).aemeasurable aestronglyMeasurable_id
    dsimp only [P, ε, ν] at hmap ⊢
    rw [Measure.infinitePi_map_eval, integral_id_multivariateGaussian] at hmap
    exact hmap.symm
  have hcov : TauCeti.covMatrix (P.map (ε 0)) = 1 := by
    dsimp only [P, ε, ν]
    rw [Measure.infinitePi_map_eval]
    exact TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one
  have hε : IsIIDWhiteNoise ε (1 : Matrix ι ι ℝ) P := ⟨hind, hident, hL2, hmean, hcov⟩
  have hne : ∃ x y : EuclideanSpace ℝ ι, x ∈ (Set.univ : Set (EuclideanSpace ℝ ι)) ∧
      y ∈ (Set.univ : Set (EuclideanSpace ℝ ι)) ∧ x ≠ y := by
    refine ⟨0, onesVec ι, Set.mem_univ _, Set.mem_univ _, fun h ↦ ?_⟩
    have hi := congrArg (fun v : EuclideanSpace ℝ ι ↦ v (Classical.arbitrary ι)) h
    simp at hi
  obtain ⟨hdrift, hdiff, hiii1, hiii2⟩ := twoLagNonlinearFinSDE_lasota_hyps hε
  obtain ⟨μ_inf, ⟨hfix, hconv_op, -⟩, -⟩ := twoLagNonlinearFinSDE_lasota hε
  refine ⟨ℤ → EuclideanSpace ℝ ι, inferInstance, P, inferInstance, ε, hne, hε, hdrift, hdiff,
    fun _ _ ↦ ae_of_all _ fun _ ↦ Set.mem_univ _, hiii1, hiii2, ⟨μ_inf, hfix, fun ν' hν' ↦ ?_⟩⟩
  have hconst : ∀ t : ℕ, (((twoLagNonlinearFinSDE ι).toWeightedMarkovSDE (1 / 2)).markovOp
      (P.map (FinSDE.stackedNoise 1 ε 0)))^[t] ν' = ν' := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', ih, hν']
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun t ↦ (hconst t).symm) (hconv_op ν')

end LipschitzBounds

end Papers.arxiv_2410_10502
