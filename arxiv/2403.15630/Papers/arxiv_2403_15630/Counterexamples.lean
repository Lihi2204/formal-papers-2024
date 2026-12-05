module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Al-Jarrah, Bamdad Hosseini,
   Amirhossein Taghvaei, "Data-Driven Approximation of Stationary Nonlinear Filters with Optimal
   Transport Maps", arXiv:2403.15630, https://arxiv.org/abs/2403.15630. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15630.ConditionalOT
public import Mathlib.Probability.Distributions.Gaussian.Real
import PaperLib.MeasureTheory.Constructions.FilippovSelection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.OptimalTransport.Brenier

/-!
# Counterexamples and Extended-Real Dual Attainment for Theorem 1

Explicit Gaussian counterexamples on $\mathbb{R}$ (satisfying every standing and local hypothesis
of Theorem 1, of Al-Jarrah, Hosseini, and Taghvaei) demonstrating two
discrepancies in the published statement together with the sharp extended-real attainment repair:

1. `counterexample_nonunique_potential_shift`: for $\eta_X = \mathcal{N}(0, 1)$ and
   $\nu = \mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1)$, both $f_1(x, y) = 0$ and
   $f_2(x, y) = \sin y$ satisfy `IsCConcaveInX` and attain the minimax value $0$ with
   $\overline{T}(x, y) = x$, yet $f_2 - f_1$ depends nontrivially on $y$ (not a global constant).
2. `counterexample_real_potential_nonattainment`: for $\eta_X = \mathcal{N}(0, 1)$ and
   $\nu = \delta_0 \otimes \delta_0$, $\sup_{f \in c\text{-Concave}_x} \inf_T J_{\eta,\nu}(f, T) =
   1/2$, yet every real-valued $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ in
   $c\text{-Concave}_x$ has $\inf_T J_{\eta,\nu}(f, T) < 1/2$ and fails to attain the supremum.
3. `conditioning_dual_attainment_ereal` and `dirac_target_dual_attained_ereal`: over extended-real
   convex potentials $u : E \times F \to [-\infty, +\infty]$ (`IsCConcaveInXEReal u`, corresponding
   to $f(x, y) = \frac{1}{2}\|x\|^2 - u(x, y)$), the dual supremum is attained by the conditional
   Brenier potentials (explicitly $u(x, y) = 0$ at $x = 0$ and $+\infty$ for $x \neq 0$ for Dirac).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_15630

/-! ### 1. Standard One-Dimensional Gaussian Reference Measure -/

section GaussianSetup

/-- The standard one-dimensional Gaussian distribution `𝒩(0, 1)` as a `ProbabilityMeasure ℝ`. -/
def stdGaussianProb : ProbabilityMeasure ℝ :=
  (ProbabilityTheory.gaussianReal 0 1).toProbabilityMeasure

/-- Definitional unfolding of `stdGaussianProb`. -/
theorem stdGaussianProb_def :
    stdGaussianProb = (ProbabilityTheory.gaussianReal 0 1).toProbabilityMeasure := rfl

/-- The standard Gaussian measure `stdGaussianProb` has finite second moment. -/
theorem memLp_id_stdGaussianProb : MemLp id 2 (stdGaussianProb : Measure ℝ) :=
  stdGaussianProb_def ▸ ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2

/-- The standard Gaussian measure `stdGaussianProb` is absolutely continuous with respect to
Lebesgue measure `volume`. -/
theorem ac_stdGaussianProb : (stdGaussianProb : Measure ℝ) ≪ MeasureTheory.volume := by
  simpa [stdGaussianProb_def] using
    ProbabilityTheory.gaussianReal_absolutelyContinuous 0 one_ne_zero

/-- The mean of `stdGaussianProb` is `0`. -/
@[simp] theorem integral_id_stdGaussianProb : ∫ x : ℝ, x ∂(stdGaussianProb : Measure ℝ) = 0 := by
  simp [stdGaussianProb_def]

/-- The second moment of `stdGaussianProb` is `1`. -/
@[simp]
theorem integral_sq_stdGaussianProb : ∫ x : ℝ, x ^ 2 ∂(stdGaussianProb : Measure ℝ) = 1 := by
  have hvar := ProbabilityTheory.variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hvar
  simpa [stdGaussianProb_def] using hvar

private lemma isCConcaveInX_const_snd (c : ℝ → ℝ) :
    IsCConcaveInX (fun p : ℝ × ℝ ↦ c p.2) := fun y ↦ by
  have hquad : ConvexOn ℝ Set.univ (fun x : ℝ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
    convert (((convexOn_univ_norm (E := ℝ)).pow (fun (x : ℝ) _ ↦ norm_nonneg x) 2).smul
      (by positivity : (0 : ℝ) ≤ 1 / 2)) using 1
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  have h1 := hquad.2 (mem_univ x₁) (mem_univ x₂) ha hb hab; simp only [smul_eq_mul] at h1 ⊢
  calc (1 / 2 : ℝ) * ‖a * x₁ + b * x₂‖ ^ 2 - c y
      ≤ a * ((1 / 2 : ℝ) * ‖x₁‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖x₂‖ ^ 2) - (a + b) * c y := by
        rw [hab]; linarith
    _ = a * ((1 / 2 : ℝ) * ‖x₁‖ ^ 2 - c y) + b * ((1 / 2 : ℝ) * ‖x₂‖ ^ 2 - c y) := by ring
end GaussianSetup

/-! ### 2. Discrepancy 1: Non-Uniqueness Modulo Global Additive Constants -/
section NonuniquePotentialShift

/-- **Counterexample to uniqueness modulo global additive constant shifts**:
For `η_X = 𝒩(0, 1)` and `ν = 𝒩(0, 1) ⊗ 𝒩(0, 1)`, both `f₁(x, y) = 0` and `f₂(x, y) = sin y`
satisfy `IsCConcaveInX` and attain the minimax objective value `0` together with the optimal map
`Tbar(x, y) = x`, yet `f₂ - f₁` is not a global constant on `ℝ × ℝ`. -/
theorem counterexample_nonunique_potential_shift :
    let η_X : ProbabilityMeasure ℝ := stdGaussianProb
    let ν : Measure (ℝ × ℝ) :=
      (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)
    let η : Measure (ℝ × ℝ) := (η_X : Measure ℝ).prod (ν.map Prod.snd)
    let f₁ : ℝ × ℝ → ℝ := fun _ ↦ 0
    let f₂ : ℝ × ℝ → ℝ := fun p ↦ Real.sin p.2
    let Tbar : ℝ × ℝ → ℝ := Prod.fst
    (MemLp id 2 (η_X : Measure ℝ) ∧ (η_X : Measure ℝ) ≪ MeasureTheory.volume ∧
      MemLp Prod.fst 2 ν) ∧
    (IsCConcaveInX f₁ ∧ Integrable f₁ ν ∧ Integrable f₁ η) ∧
    (IsCConcaveInX f₂ ∧ Integrable f₂ ν ∧ Integrable f₂ η) ∧
    supDualInfMapObjective η ν = 0 ∧
    (infMapObjective η ν f₁ = 0 ∧ AdmissibleTransportMap η f₁ Tbar ∧
      otObjective η ν f₁ Tbar = 0) ∧
    (infMapObjective η ν f₂ = 0 ∧ AdmissibleTransportMap η f₂ Tbar ∧
      otObjective η ν f₂ Tbar = 0) ∧
    (∀ᵐ y ∂(ν.map Prod.snd),
      (η_X : Measure ℝ).map (fun x ↦ Tbar (x, y)) = condDistrib Prod.fst Prod.snd ν y) ∧
    ¬ ∃ c : ℝ, ∀ x y : ℝ, f₂ (x, y) - f₁ (x, y) = c := by
  dsimp only
  set γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  set η_X : ProbabilityMeasure ℝ := stdGaussianProb
  set ν : Measure (ℝ × ℝ) := γ.prod γ
  set η : Measure (ℝ × ℝ) := (η_X : Measure ℝ).prod (ν.map Prod.snd)
  set f₁ : ℝ × ℝ → ℝ := fun _ ↦ 0
  set f₂ : ℝ × ℝ → ℝ := fun p ↦ Real.sin p.2
  set Tbar : ℝ × ℝ → ℝ := Prod.fst
  have hη_eq_γ : (η_X : Measure ℝ) = γ := by simp [η_X, stdGaussianProb_def, γ]
  have hν_snd : ν.map Prod.snd = γ := by
    dsimp only [ν]; rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hη_eq_ν : η = ν := by simp [η, hη_eq_γ, hν_snd, ν]
  have hν_mem : MemLp Prod.fst 2 ν := by
    rw [memLp_two_iff_integrable_sq_norm measurable_fst.aestronglyMeasurable]
    exact ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp
      (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2)).comp_fst γ
  have hf₂_int : ∀ {σ : Measure (ℝ × ℝ)} [IsProbabilityMeasure σ], Integrable f₂ σ := fun {_} _ ↦
    Integrable.of_bound ((Real.measurable_sin.comp measurable_snd).aestronglyMeasurable) 1
      (Eventually.of_forall fun p ↦ by simpa [f₂] using Real.abs_sin_le_one p.2)
  have hval_Tbar : ∀ {f : ℝ × ℝ → ℝ}, Integrable f ν →
      AdmissibleTransportMap η f Tbar ∧ otObjective η ν f Tbar = 0 := by
    intro f hfν
    have hneg : Integrable (fun p : ℝ × ℝ ↦ -f p) η := (hη_eq_ν ▸ hfν).neg
    refine ⟨⟨measurable_fst, by simpa [Tbar] using hneg⟩, ?_⟩
    rw [otObjective_def, hη_eq_ν]
    have hsub : ∫ p : ℝ × ℝ, ((1 / 2 : ℝ) * ‖Tbar p - p.1‖ ^ 2 - f (Tbar p, p.2)) ∂ν =
        -∫ p : ℝ × ℝ, f p ∂ν := by simpa [Tbar] using integral_neg f
    rw [hsub, add_neg_cancel]
  have hinf_f₁ : infMapObjective η ν f₁ = 0 := by
    have hobj : ∀ T, otObjective η ν f₁ T =
        ∫ p : ℝ × ℝ, (1 / 2 : ℝ) * ‖T p - p.1‖ ^ 2 ∂η := fun T ↦ by
      rw [otObjective_def]; dsimp only [f₁]; simp
    rw [infMapObjective_def]
    have h0 := hval_Tbar (integrable_zero _ ℝ ν)
    refine le_antisymm (csInf_le ⟨0, fun _ ⟨T, _, hTr⟩ ↦ hTr ▸ hobj T ▸
        integral_nonneg fun _ ↦ by positivity⟩ ⟨Tbar, h0.1, h0.2⟩)
      (le_csInf ⟨0, ⟨Tbar, h0.1, h0.2⟩⟩ fun _ ⟨T, _, hTr⟩ ↦ hTr ▸ hobj T ▸
        integral_nonneg fun _ ↦ by positivity)
  have hinf_f₂ : infMapObjective η ν f₂ = 0 := by
    rw [infMapObjective_def]
    have hnonneg : ∀ r ∈ {r : ℝ | ∃ T, AdmissibleTransportMap η f₂ T ∧ otObjective η ν f₂ T = r},
        0 ≤ r := by
      rintro _ ⟨T, hT, rfl⟩
      rw [otObjective_def, hη_eq_ν]
      have hquad : Integrable (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * ‖T p - p.1‖ ^ 2) ν :=
        ((hη_eq_ν ▸ hT.2).add hf₂_int).congr (Eventually.of_forall fun p ↦ by
          dsimp [Pi.add_apply]; ring)
      rw [integral_sub hquad hf₂_int]
      have hpos : 0 ≤ ∫ p : ℝ × ℝ, (1 / 2 : ℝ) * ‖T p - p.1‖ ^ 2 ∂ν :=
        integral_nonneg fun _ ↦ by positivity
      linarith [show ∫ p : ℝ × ℝ, f₂ (T p, p.2) ∂ν = ∫ p : ℝ × ℝ, f₂ p ∂ν from rfl]
    have h0 := hval_Tbar hf₂_int
    exact le_antisymm (csInf_le ⟨0, hnonneg⟩ ⟨Tbar, h0.1, h0.2⟩)
      (le_csInf ⟨0, ⟨Tbar, h0.1, h0.2⟩⟩ hnonneg)
  have hsup_eq : supDualInfMapObjective η ν = 0 := by
    have hub : ∀ r ∈ {r : ℝ | ∃ f, IsCConcaveInX f ∧ Integrable f ν ∧ Integrable f η ∧
        infMapObjective η ν f = r}, r ≤ 0 := by
      rintro _ ⟨f, _, hfν, _, rfl⟩
      rw [infMapObjective_def]
      by_cases hbdd : BddBelow
        {r : ℝ | ∃ T, AdmissibleTransportMap η f T ∧ otObjective η ν f T = r}
      · exact csInf_le hbdd ⟨Tbar, (hval_Tbar hfν).1, (hval_Tbar hfν).2⟩
      · rw [Real.sInf_of_not_bddBelow hbdd]
    rw [supDualInfMapObjective_def]
    have hw : (0 : ℝ) ∈ {r : ℝ | ∃ f, IsCConcaveInX f ∧ Integrable f ν ∧ Integrable f η ∧
        infMapObjective η ν f = r} :=
      ⟨f₁, isCConcaveInX_const_snd (fun _ ↦ 0), integrable_zero _ ℝ ν,
        integrable_zero _ ℝ η, hinf_f₁⟩
    exact le_antisymm (csSup_le ⟨0, hw⟩ hub) (le_csSup ⟨0, hub⟩ hw)
  have hcond : ∀ᵐ y ∂(ν.map Prod.snd),
      (η_X : Measure ℝ).map (fun x ↦ Tbar (x, y)) = condDistrib Prod.fst Prod.snd ν y := by
    have hswap : ν.map (fun p : ℝ × ℝ ↦ (p.2, p.1)) = (ν.map Prod.snd) ⊗ₘ Kernel.const ℝ γ := by
      change ν.map Prod.swap = (ν.map Prod.snd) ⊗ₘ Kernel.const ℝ γ
      rw [(Measure.measurePreserving_swap (μ := γ) (ν := γ)).map_eq, hν_snd, Measure.compProd_const]
    filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
      measurable_snd measurable_fst hswap] with y hy
    simpa [Tbar, hη_eq_γ] using hy.symm
  refine ⟨⟨memLp_id_stdGaussianProb, ac_stdGaussianProb, hν_mem⟩,
    ⟨isCConcaveInX_const_snd (fun _ ↦ 0), integrable_zero _ ℝ ν, integrable_zero _ ℝ η⟩,
    ⟨isCConcaveInX_const_snd Real.sin, hf₂_int, hf₂_int⟩, hsup_eq,
    ⟨hinf_f₁, (hval_Tbar (integrable_zero _ ℝ ν)).1, (hval_Tbar (integrable_zero _ ℝ ν)).2⟩,
    ⟨hinf_f₂, (hval_Tbar hf₂_int).1, (hval_Tbar hf₂_int).2⟩, hcond, ?_⟩
  rintro ⟨c, hc⟩
  have h0 := hc 0 0; have hpi := hc 0 (Real.pi / 2)
  simp only [Real.sin_zero, Real.sin_pi_div_two] at h0 hpi; linarith

end NonuniquePotentialShift

/-! ### 3. Discrepancy 2: Non-Attainment by Real-Valued Dual Potentials -/

section RealPotentialNonattainment

/-- **Counterexample to real-valued dual attainment**:
For `η_X = 𝒩(0, 1)` and `ν = δ₀ ⊗ δ₀`, the minimax value is `supDualInfMapObjective η ν = 1 / 2`,
yet for every real-valued potential `f : ℝ × ℝ → ℝ` satisfying `IsCConcaveInX f`, there exists an
admissible transport map `T` with `otObjective η ν f T < 1 / 2`, so `infMapObjective η ν f < 1 / 2`
and no real-valued `f` attains the supremum. -/
theorem counterexample_real_potential_nonattainment :
    let η_X : ProbabilityMeasure ℝ := stdGaussianProb
    let ν : Measure (ℝ × ℝ) := (Measure.dirac (0 : ℝ)).prod (Measure.dirac (0 : ℝ))
    let η : Measure (ℝ × ℝ) := (η_X : Measure ℝ).prod (ν.map Prod.snd)
    (MemLp id 2 (η_X : Measure ℝ) ∧ (η_X : Measure ℝ) ≪ MeasureTheory.volume ∧
      MemLp Prod.fst 2 ν) ∧
    supDualInfMapObjective η ν = 1 / 2 ∧
    (∀ f : ℝ × ℝ → ℝ, IsCConcaveInX f →
      (∃ T : ℝ × ℝ → ℝ, AdmissibleTransportMap η f T ∧ otObjective η ν f T < 1 / 2) ∧
      infMapObjective η ν f < supDualInfMapObjective η ν) ∧
    ¬ ∃ f : ℝ × ℝ → ℝ, IsCConcaveInX f ∧ infMapObjective η ν f = supDualInfMapObjective η ν := by
  dsimp only
  set η_X : ProbabilityMeasure ℝ := stdGaussianProb
  set μ : Measure ℝ := (η_X : Measure ℝ)
  set ν : Measure (ℝ × ℝ) := (Measure.dirac (0 : ℝ)).prod (Measure.dirac (0 : ℝ))
  set η : Measure (ℝ × ℝ) := μ.prod (ν.map Prod.snd)
  have hν_eq : ν = Measure.dirac ((0 : ℝ), (0 : ℝ)) := Measure.dirac_prod_dirac
  have hν_snd : ν.map Prod.snd = Measure.dirac (0 : ℝ) := by
    dsimp only [ν]; rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hν_mem : MemLp Prod.fst 2 ν := by
    rw [memLp_two_iff_integrable_sq_norm measurable_fst.aestronglyMeasurable, hν_eq]
    exact integrable_dirac (by simp)
  have hη_fst : MemLp Prod.fst 2 η := by
    rw [memLp_two_iff_integrable_sq_norm measurable_fst.aestronglyMeasurable,
      integrable_prod_iff' (measurable_fst.norm.pow_const 2).aestronglyMeasurable]
    exact ⟨Eventually.of_forall fun _ ↦
      (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp memLp_id_stdGaussianProb,
      by simp only [Real.norm_of_nonneg (sq_nonneg _)]; exact integrable_const _⟩
  have hcond : ∀ᵐ y ∂(ν.map Prod.snd),
      μ.map (fun _ : ℝ ↦ (0 : ℝ)) = condDistrib Prod.fst Prod.snd ν y := by
    have hswap : ν.map (fun p : ℝ × ℝ ↦ (p.2, p.1)) =
        (ν.map Prod.snd) ⊗ₘ Kernel.const ℝ (Measure.dirac (0 : ℝ)) := by
      change ν.map Prod.swap = (ν.map Prod.snd) ⊗ₘ Kernel.const ℝ (Measure.dirac (0 : ℝ))
      dsimp only [ν]; rw [(Measure.measurePreserving_swap (μ := Measure.dirac (0 : ℝ))
        (ν := Measure.dirac (0 : ℝ))).map_eq, hν_snd, Measure.compProd_const]
    filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
      measurable_snd measurable_fst hswap] with y hy
    rw [Measure.map_const, measure_univ, one_smul]; exact hy.symm
  have hopt_zero : ∀ᵐ y ∂(ν.map Prod.snd), TauCeti.IsKantorovichOptimalTransportMap
      (fun z : ℝ × ℝ ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      μ (condDistrib Prod.fst Prod.snd ν y) (fun _ : ℝ ↦ (0 : ℝ)) := by
    filter_upwards [hcond] with y hy
    have hlaw : HasLaw (fun _ : ℝ ↦ (0 : ℝ)) (condDistrib Prod.fst Prod.snd ν y) μ :=
      ⟨measurable_const.aemeasurable, hy⟩
    refine ⟨hlaw, ?_⟩
    rw [TauCeti.transportMapCost_def]
    refine le_antisymm ?_ (TauCeti.transportCost_le_lintegral_of_hasLaw hlaw _)
    rw [TauCeti.transportCost_def]
    refine le_iInf fun π ↦ le_iInf fun hπ ↦ le_of_eq ?_
    have hae_snd : ∀ᵐ z : ℝ × ℝ ∂π, z.2 = 0 := by
      have hpre : {z : ℝ × ℝ | ¬z.2 = 0} = Prod.snd ⁻¹' {0}ᶜ := rfl
      rw [ae_iff, hpre, ← Measure.map_apply measurable_snd (measurableSet_singleton (0 : ℝ)).compl]
      change π.snd {0}ᶜ = 0
      rw [hπ.snd_eq, ← hy, Measure.map_const, measure_univ, one_smul]; simp
    calc ∫⁻ x : ℝ, ENNReal.ofReal (‖x - 0‖ ^ 2 / 2) ∂μ
        = ∫⁻ x : ℝ, ENNReal.ofReal (‖x - 0‖ ^ 2 / 2) ∂π.fst := by rw [hπ.fst_eq]
      _ = ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (‖z.1 - 0‖ ^ 2 / 2) ∂π :=
          lintegral_map (ENNReal.continuous_ofReal.comp
            (((continuous_id.sub continuous_const).norm.pow 2).div_const 2)).measurable
            measurable_fst
      _ = ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) ∂π :=
          lintegral_congr_ae (hae_snd.mono fun z hz ↦ by simp [hz])
  have hsup_eq : supDualInfMapObjective η ν = 1 / 2 := by
    obtain ⟨hduality, _⟩ := conditioning_minimax_duality (ρ := MeasureTheory.volume)
      hν_mem η_X memLp_id_stdGaussianProb ac_stdGaussianProb
    obtain ⟨_, hobj0⟩ := otObjective_conditional_brenier_eq η_X measurable_const
      (integrable_const (0 : ℝ)) measurable_const (memLp_const (0 : ℝ)) hη_fst hcond hopt_zero
    rw [otObjective_def] at hobj0
    simp only [integral_const, smul_zero, zero_add, sub_zero, zero_sub, norm_neg,
      Real.norm_eq_abs, sq_abs] at hobj0
    have hsq_prod : Integrable (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 ^ 2)
        ((η_X : Measure ℝ).prod (Measure.dirac (0 : ℝ))) := by
      simpa [sq_abs] using (((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp
        memLp_id_stdGaussianProb).const_mul (1 / 2)).comp_fst (Measure.dirac (0 : ℝ))
    rw [hduality, ← hobj0, hν_snd, integral_prod _ hsq_prod]
    simp only [integral_dirac, integral_const_mul]
    have hsq1 : ∫ x : ℝ, x ^ 2 ∂(η_X : Measure ℝ) = 1 := integral_sq_stdGaussianProb
    linarith
  have hstrict : ∀ f : ℝ × ℝ → ℝ,
      (∃ T : ℝ × ℝ → ℝ, AdmissibleTransportMap η f T ∧ otObjective η ν f T < 1 / 2) ∧
      infMapObjective η ν f < supDualInfMapObjective η ν := by
    intro f
    let u : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 - f (z, 0)
    let R : ℝ := max 1 (|u 1 - u 0| + 1)
    let T : ℝ × ℝ → ℝ := fun p ↦ if R < p.1 then 1 else 0
    have hT_meas : Measurable T :=
      Measurable.ite (measurableSet_lt measurable_const measurable_fst)
        measurable_const measurable_const
    let g : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖T (x, 0) - x‖ ^ 2 - f (T (x, 0), 0)
    have hg_eq : g = fun x : ℝ ↦
        (1 / 2 : ℝ) * x ^ 2 + u 0 + (Set.Ioi R).indicator (fun z ↦ u 1 - u 0 - z) x := by
      ext x; by_cases hx : R < x
      · simp [g, T, u, hx, show x ∈ Set.Ioi R from hx, Real.norm_eq_abs, sq_abs]; ring
      · simp [g, T, u, hx, show x ∉ Set.Ioi R from hx, Real.norm_eq_abs, sq_abs]; ring
    have hx_int : Integrable (fun x : ℝ ↦ x) μ :=
      MemLp.integrable one_le_two memLp_id_stdGaussianProb
    have hx2_int : Integrable (fun x : ℝ ↦ x ^ 2) μ := by
      simpa using (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp
        memLp_id_stdGaussianProb
    have hind_int : Integrable ((Set.Ioi R).indicator (fun z : ℝ ↦ u 1 - u 0 - z)) μ :=
      ((integrable_const (u 1 - u 0)).sub hx_int).indicator measurableSet_Ioi
    have hg_int : Integrable g μ := by
      rw [hg_eq]
      exact ((hx2_int.const_mul (1 / 2)).add (integrable_const (u 0))).add hind_int
    have hη_meas : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * ‖T p - p.1‖ ^ 2 - f (T p, p.2))
        (μ.map (fun x : ℝ ↦ (x, 0))) := by
      have hfT_meas : Measurable (fun p : ℝ × ℝ ↦ f (T p, 0)) := by
        rw [show (fun p : ℝ × ℝ ↦ f (T p, 0)) =
            fun p : ℝ × ℝ ↦ if R < p.1 then f (1, 0) else f (0, 0) by
          ext p; dsimp only [T]; split_ifs <;> rfl]
        exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
          measurable_const measurable_const
      have hae : (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * ‖T p - p.1‖ ^ 2 - f (T p, p.2)) =ᵐ[
          μ.map (fun x : ℝ ↦ (x, 0))]
          fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * ‖T p - p.1‖ ^ 2 - f (T p, 0) := by
        have hnull : (μ.map (fun x : ℝ ↦ (x, 0))) {p : ℝ × ℝ | ¬p.2 = 0} = 0 :=
          (Measure.map_apply (measurable_id'.prodMk measurable_const)
            (measurableSet_eq_fun measurable_snd measurable_const).compl).trans (by simp)
        rw [Filter.EventuallyEq, ae_iff]
        exact measure_mono_null (t := {p : ℝ × ℝ | ¬p.2 = 0})
          (fun _ hp (hp0 : _ = 0) ↦ hp (by simp [hp0])) hnull
      exact ((measurable_const.mul ((hT_meas.sub measurable_fst).norm.pow_const 2)).sub
        hfT_meas).aestronglyMeasurable.congr hae.symm
    have hη_int : Integrable (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * ‖T p - p.1‖ ^ 2 - f (T p, p.2)) η := by
      dsimp only [η]; rw [hν_snd, Measure.prod_dirac,
        integrable_map_measure hη_meas (measurable_id'.prodMk measurable_const).aemeasurable]
      exact hg_int
    have hobj_eq : otObjective η ν f T = 1 / 2 + ∫ x in Set.Ioi R, (u 1 - u 0 - x) ∂μ := by
      rw [otObjective_def, hν_eq, integral_dirac]; dsimp only [η]
      rw [hν_snd, Measure.prod_dirac,
        integral_map (measurable_id'.prodMk measurable_const).aemeasurable hη_meas]
      change f (0, 0) + ∫ x, g x ∂μ = _; rw [hg_eq]
      have h1 := integral_add ((hx2_int.const_mul (1 / 2)).add (integrable_const (u 0))) hind_int
      have h2 := integral_add (hx2_int.const_mul (1 / 2)) (integrable_const (u 0))
      dsimp only [Pi.add_apply] at h1 h2
      rw [h1, h2, integral_const_mul, integral_sq_stdGaussianProb, integral_const,
        Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
        integral_indicator measurableSet_Ioi]
      have hfu0 : f (0, 0) + u 0 = 0 := by simp [u]
      linarith
    have hpos_meas : 0 < μ.real (Set.Ioi R) := by
      have hac' : MeasureTheory.volume ≪ μ := by
        simpa [μ, η_X, stdGaussianProb_def] using
          ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero
      exact ENNReal.toReal_pos
        (fun h0 ↦ ENNReal.top_ne_zero (by rw [← Real.volume_Ioi]; exact hac' h0))
        (measure_ne_top μ _)
    have hind_le : ∫ x in Set.Ioi R, (u 1 - u 0 - x) ∂μ ≤ -μ.real (Set.Ioi R) := by
      calc ∫ x in Set.Ioi R, (u 1 - u 0 - x) ∂μ
          ≤ ∫ _ in Set.Ioi R, (-1 : ℝ) ∂μ :=
            setIntegral_mono_on (((integrable_const (u 1 - u 0)).sub hx_int).integrableOn)
              (integrableOn_const (measure_ne_top μ _)) measurableSet_Ioi fun x hx ↦ by
                have hR : |u 1 - u 0| + 1 ≤ R := le_max_right _ _
                have habs : u 1 - u 0 ≤ |u 1 - u 0| := le_abs_self _
                linarith [show R < x from hx]
        _ = -μ.real (Set.Ioi R) := by simp
    have hlt : otObjective η ν f T < 1 / 2 := by linarith
    refine ⟨⟨T, ⟨hT_meas, hη_int⟩, hlt⟩, ?_⟩
    rw [hsup_eq, infMapObjective_def]
    by_cases hbdd : BddBelow
      {r : ℝ | ∃ S, AdmissibleTransportMap η f S ∧ otObjective η ν f S = r}
    · exact (csInf_le hbdd ⟨T, ⟨hT_meas, hη_int⟩, rfl⟩).trans_lt hlt
    · rw [Real.sInf_of_not_bddBelow hbdd]; norm_num
  refine ⟨⟨memLp_id_stdGaussianProb, ac_stdGaussianProb, hν_mem⟩, hsup_eq,
    fun f _ ↦ hstrict f, fun ⟨f, _, hopt⟩ ↦ by linarith [(hstrict f).2]⟩

end RealPotentialNonattainment

/-! ### 4. Sharp Repaired Dual Attainment Over Extended-Real Convex Potentials -/

section ExtendedRealAttainment

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [MeasurableSpace F]

/-- The extended-real minimax optimal transport objective
`J_{η,ν}(u, T) = 𝔼_ν[(1/2)‖X‖² - u(X,Y)] + 𝔼_η[(1/2)‖X‖² - ⟪X, T(X,Y)⟫ + u(T(X,Y), Y)]`
for an extended-real convex potential `u : E × F → EReal` (with `u > -∞`). -/
def otObjectiveEReal (η ν : Measure (E × F)) (u : E × F → EReal) (T : E × F → E) : EReal := by
  classical
  exact if Measurable T ∧ (∀ᵐ p ∂η, u (T p, p.2) ≠ ⊤) ∧
      Integrable (fun p : E × F ↦
        (1 / 2 : ℝ) * ‖p.1‖ ^ 2 - ⟪p.1, T p⟫ + (u (T p, p.2)).toReal) η then
    ((∫ p : E × F, ((1 / 2 : ℝ) * ‖p.1‖ ^ 2 - (u p).toReal) ∂ν +
      ∫ p : E × F, ((1 / 2 : ℝ) * ‖p.1‖ ^ 2 - ⟪p.1, T p⟫ +
        (u (T p, p.2)).toReal) ∂η : ℝ) : EReal)
  else ⊤

/-- Definitional unfolding of `otObjectiveEReal`. -/
theorem otObjectiveEReal_def (η ν : Measure (E × F)) (u : E × F → EReal) (T : E × F → E) :
    otObjectiveEReal η ν u T = by
      classical
      exact if Measurable T ∧ (∀ᵐ p ∂η, u (T p, p.2) ≠ ⊤) ∧
          Integrable (fun p : E × F ↦
            (1 / 2 : ℝ) * ‖p.1‖ ^ 2 - ⟪p.1, T p⟫ + (u (T p, p.2)).toReal) η then
        ((∫ p : E × F, ((1 / 2 : ℝ) * ‖p.1‖ ^ 2 - (u p).toReal) ∂ν +
          ∫ p : E × F, ((1 / 2 : ℝ) * ‖p.1‖ ^ 2 - ⟪p.1, T p⟫ +
            (u (T p, p.2)).toReal) ∂η : ℝ) : EReal)
      else ⊤ := rfl

/-- On finite real potentials `u(x, y) = (1/2)‖x‖² - f(x, y)`, `otObjectiveEReal` coincides
with `otObjective` at every admissible transport map `T`. -/
theorem otObjectiveEReal_of_real {η ν : Measure (E × F)} {f : E × F → ℝ} {T : E × F → E}
    (hT : AdmissibleTransportMap η f T) :
    otObjectiveEReal η ν
        (fun p : E × F ↦ (((1 / 2 : ℝ) * ‖p.1‖ ^ 2 - f p : ℝ) : EReal)) T =
      (otObjective η ν f T : EReal) := by
  classical
  have hid_η : (fun p : E × F ↦ (1 / 2 : ℝ) * ‖p.1‖ ^ 2 - ⟪p.1, T p⟫ +
      ((((1 / 2 : ℝ) * ‖(T p, p.2).1‖ ^ 2 - f (T p, p.2) : ℝ) : EReal)).toReal) =
      fun p : E × F ↦ (1 / 2 : ℝ) * ‖T p - p.1‖ ^ 2 - f (T p, p.2) := by
    ext p; simp only [EReal.toReal_coe]; rw [norm_sub_sq_real, real_inner_comm]; ring
  have hid_ν : (fun p : E × F ↦ (1 / 2 : ℝ) * ‖p.1‖ ^ 2 -
      ((((1 / 2 : ℝ) * ‖p.1‖ ^ 2 - f p : ℝ) : EReal)).toReal) = f := by
    ext p; simp only [EReal.toReal_coe]; ring
  have hcond : Measurable T ∧
      (∀ᵐ p ∂η, (((1 / 2 : ℝ) * ‖(T p, p.2).1‖ ^ 2 - f (T p, p.2) : ℝ) : EReal) ≠ ⊤) ∧
      Integrable (fun p : E × F ↦ (1 / 2 : ℝ) * ‖p.1‖ ^ 2 - ⟪p.1, T p⟫ +
        ((((1 / 2 : ℝ) * ‖(T p, p.2).1‖ ^ 2 - f (T p, p.2) : ℝ) : EReal)).toReal) η :=
    ⟨hT.1, Eventually.of_forall fun _ ↦ EReal.coe_ne_top _, hid_η ▸ hT.2⟩
  rw [otObjectiveEReal_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hcond hnot,
    hid_ν, hid_η, ← otObjective_def]

/-- Inner infimum `inf_{T} J_{η,ν}(u, T)` over Borel-measurable transport maps `T : E × F → E`. -/
def infMapObjectiveEReal (η ν : Measure (E × F)) (u : E × F → EReal) : EReal :=
  ⨅ (T : E × F → E) (_ : Measurable T), otObjectiveEReal η ν u T

/-- Definitional unfolding of `infMapObjectiveEReal`. -/
theorem infMapObjectiveEReal_def (η ν : Measure (E × F)) (u : E × F → EReal) :
    infMapObjectiveEReal η ν u =
      ⨅ (T : E × F → E) (_ : Measurable T), otObjectiveEReal η ν u T := rfl

private def evalAff (s : ℕ → E × ℝ) (z : E) : EReal :=
  ⨆ n : ℕ, ((⟪z, (s n).1⟫ + (s n).2 : ℝ) : EReal)

omit [MeasurableSpace E] in
private lemma evalAff_ne_bot (s : ℕ → E × ℝ) (z : E) : evalAff s z ≠ ⊥ := by
  intro hbot
  have h0 : ((⟪z, (s 0).1⟫ + (s 0).2 : ℝ) : EReal) ≤ evalAff s z :=
    le_iSup (fun n : ℕ ↦ ((⟪z, (s n).1⟫ + (s n).2 : ℝ) : EReal)) 0
  rw [hbot, le_bot_iff] at h0
  exact EReal.coe_ne_bot _ h0

omit [MeasurableSpace E] in
private lemma convex_epigraph_evalAff (s : ℕ → E × ℝ) :
    Convex ℝ {p : E × ℝ | evalAff s p.1 ≤ p.2} := by
  rw [show {p : E × ℝ | evalAff s p.1 ≤ p.2} =
      ⋂ n : ℕ, {p : E × ℝ | ⟪p.1, (s n).1⟫ + (s n).2 ≤ p.2} by
    ext p
    simp only [mem_ofPred_eq, Set.mem_iInter, evalAff, iSup_le_iff]
    exact forall_congr' fun n ↦ EReal.coe_le_coe_iff]
  refine convex_iInter fun n p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    inner_add_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul] at hp₁ hp₂ ⊢
  calc a * ⟪p₁.1, (s n).1⟫ + b * ⟪p₂.1, (s n).1⟫ + (s n).2
      = a * (⟪p₁.1, (s n).1⟫ + (s n).2) + b * (⟪p₂.1, (s n).1⟫ + (s n).2) := by
          linear_combination -(s n).2 * hab
    _ ≤ a * p₁.2 + b * p₂.2 :=
          add_le_add (mul_le_mul_of_nonneg_left hp₁ ha) (mul_le_mul_of_nonneg_left hp₂ hb)

omit [MeasurableSpace E] in
private lemma lowerSemicontinuous_evalAff (s : ℕ → E × ℝ) :
    LowerSemicontinuous (evalAff s) :=
  lowerSemicontinuous_iSup fun _ ↦ (EReal.continuous_coe_iff.mpr
    ((continuous_id.inner continuous_const).add continuous_const)).lowerSemicontinuous

private lemma measurable_evalAff [BorelSpace E] [SecondCountableTopology E] :
    Measurable (fun q : (ℕ → E × ℝ) × E ↦ evalAff q.1 q.2) :=
  Measurable.iSup fun n ↦ (EReal.continuous_coe_iff.mpr
    ((continuous_snd.inner ((continuous_apply n).comp continuous_fst |>.fst)).add
      ((continuous_apply n).comp continuous_fst |>.snd))).measurable

private lemma measurable_inner_pair [BorelSpace E] [SecondCountableTopology E]
    {α : Type*} [MeasurableSpace α] {f g : α → E}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a : α ↦ ⟪f a, g a⟫) :=
  (continuous_fst.inner continuous_snd).measurable.comp (hf.prodMk hg)

omit [InnerProductSpace ℝ E] in
private lemma measurePreserving_transport_prod_local [SecondCountableTopology E]
    [StandardBorelSpace E] [Nonempty E]
    (μ : Measure E) [IsProbabilityMeasure μ] {ν : Measure (E × F)} [IsProbabilityMeasure ν]
    {Tbar : E × F → E} (hTbar_meas : Measurable Tbar)
    (hpush : ∀ᵐ y ∂(ν.map Prod.snd),
      μ.map (fun x ↦ Tbar (x, y)) = condDistrib Prod.fst Prod.snd ν y) :
    MeasurePreserving (fun p : E × F ↦ (Tbar p, p.2)) (μ.prod (ν.map Prod.snd)) ν := by
  let νY : Measure F := ν.map Prod.snd
  let κ : Kernel F E := condDistrib Prod.fst Prod.snd ν
  refine ⟨hTbar_meas.prodMk measurable_snd, ?_⟩
  have h1 : (μ.prod νY).map (fun p : E × F ↦ (Tbar p, p.2)) =
      ((μ.prod νY).map (fun p : E × F ↦ (p.2, Tbar p))).map Prod.swap := by
    rw [Measure.map_map measurable_swap (measurable_snd.prodMk hTbar_meas)]; rfl
  have h2 : (μ.prod νY).map (fun p : E × F ↦ (p.2, Tbar p)) = νY ⊗ₘ κ := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply (measurable_snd.prodMk hTbar_meas) hs, Measure.compProd_apply hs,
      Measure.prod_apply_symm ((measurable_snd.prodMk hTbar_meas) hs)]
    refine lintegral_congr_ae (hpush.mono fun y hy ↦ ?_)
    have hmeas_y : Measurable (fun x : E ↦ Tbar (x, y)) :=
      hTbar_meas.comp measurable_prodMk_right
    dsimp only; rw [← hy, Measure.map_apply hmeas_y (hs.preimage measurable_prodMk_left)]; rfl
  rw [h1, h2]; dsimp only [νY, κ]
  rw [compProd_map_condDistrib measurable_snd.aemeasurable measurable_fst.aemeasurable,
    Measure.map_map measurable_swap (measurable_snd.prodMk measurable_fst)]
  exact Measure.map_id

omit [MeasurableSpace E] in
private lemma exists_evalAff_eq_of_lowerSemicontinuous [FiniteDimensional ℝ E]
    {g : E → EReal} (hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (hg_bot : ∀ x : E, g x ≠ ⊥) (hg_prop : ∃ x₀ : E, g x₀ ≠ ⊤) :
    ∃ s : ℕ → E × ℝ, ∀ x : E, evalAff s x = g x := by
  let gStar : E → EReal := TauCeti.fenchelConjugate (innerₗ E) g
  have hgStar_bot : ∀ z : E, gStar z ≠ ⊥ := fun z ↦
    TauCeti.fenchelConjugate_ne_bot (innerₗ E) hg_prop.choose_spec z
  have hg_biconj := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hg_conv hg_lsc hg_bot
  let Epi : Set (E × ℝ) := {p : E × ℝ | gStar p.1 ≤ p.2}
  have hEpi_ne : Nonempty Epi := by
    by_contra hemp; rw [not_nonempty_iff] at hemp; obtain ⟨x₀, hx₀⟩ := hg_prop
    have htop : ∀ z : E, gStar z = ⊤ := fun z ↦ by
      by_contra hnt
      exact hemp.false ⟨(z, (gStar z).toReal), by simp [Epi, EReal.coe_toReal hnt (hgStar_bot z)]⟩
    exact hg_bot x₀ (by rw [← hg_biconj, TauCeti.fenchelConjugate_apply]; simp [gStar, htop])
  obtain ⟨e, he_dense⟩ := TopologicalSpace.exists_dense_seq Epi
  refine ⟨fun n ↦ ((e n).1.1, -(e n).1.2), fun x ↦ le_antisymm (iSup_le fun n ↦ ?_) ?_⟩
  · have h1 : ((⟪x, (e n).1.1⟫ : ℝ) : EReal) - ((e n).1.2 : EReal) ≤
        ((⟪x, (e n).1.1⟫ : ℝ) : EReal) - gStar (e n).1.1 := EReal.sub_le_sub le_rfl (e n).2
    have h2 : ((⟪x, (e n).1.1⟫ : ℝ) : EReal) - gStar (e n).1.1 ≤ g x := by
      rw [← hg_biconj]
      simpa [real_inner_comm] using
        TauCeti.sub_le_fenchelConjugate (innerₗ E) gStar (e n).1.1 x
    simpa [sub_eq_add_neg, EReal.coe_add] using h1.trans h2
  · by_contra hlt; push Not at hlt
    obtain ⟨t, ht1, ht2⟩ := EReal.exists_between_coe_real hlt
    rw [← hg_biconj, TauCeti.fenchelConjugate_apply] at ht2
    obtain ⟨z₀, hz₀⟩ := lt_iSup_iff.mp ht2
    have hz₀_top : gStar z₀ ≠ ⊤ := fun htop ↦ by simp [gStar, htop] at hz₀
    have hz₀_lt : t < ⟪x, z₀⟫ - (gStar z₀).toReal := by
      change (t : EReal) < ((⟪z₀, x⟫ : ℝ) : EReal) - gStar z₀ at hz₀
      rw [← EReal.coe_toReal hz₀_top (hgStar_bot z₀), ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hz₀
      simpa [real_inner_comm] using hz₀
    let p₀ : Epi := ⟨(z₀, (gStar z₀).toReal), by
      simp [Epi, EReal.coe_toReal hz₀_top (hgStar_bot z₀)]⟩
    obtain ⟨n, hn⟩ := he_dense.exists_mem_open
      (isOpen_lt continuous_const ((continuous_const.inner (continuous_fst.comp
        continuous_subtype_val)).sub (continuous_snd.comp continuous_subtype_val))) ⟨p₀, hz₀_lt⟩
    have hcoe : (t : EReal) ≤ ((⟪x, (e n).1.1⟫ + -(e n).1.2 : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.mpr (by linarith [show t < ⟪x, (e n).1.1⟫ - (e n).1.2 from hn])
    exact not_lt_of_ge (hcoe.trans (le_iSup
      (fun m : ℕ ↦ ((⟪x, (e m).1.1⟫ + -(e m).1.2 : ℝ) : EReal)) n)) ht1

omit [MeasurableSpace E] in
private lemma fenchelConjugate_eq_iSup_dense [FiniteDimensional ℝ E]
    {g : E → EReal} (hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hg_bot : ∀ x : E, g x ≠ ⊥) {x₀ : E} (hx₀ : x₀ ∈ interior {x : E | g x ≠ ⊤})
    {d : ℕ → E} (hd_dense : DenseRange d) (z : E) :
    TauCeti.fenchelConjugate (innerₗ E) g z =
      ⨆ k : ℕ, ((⟪d k, z⟫ : ℝ) : EReal) - g (d k) := by
  refine le_antisymm ?_ (iSup_le fun k ↦ by
    simpa [real_inner_comm] using
      TauCeti.sub_le_fenchelConjugate (innerₗ E) g (d k) z)
  rw [TauCeti.fenchelConjugate_apply]
  refine iSup_le fun x₁ ↦ ?_
  by_cases hx₁ : g x₁ = ⊤
  · rw [hx₁]; exact bot_le
  · by_contra hlt; push Not at hlt
    obtain ⟨t, ht1, ht2⟩ := EReal.exists_between_coe_real hlt
    rw [← EReal.coe_toReal hx₁ (hg_bot x₁), ← EReal.coe_sub, EReal.coe_lt_coe_iff] at ht2
    have hx₀_fin : g x₀ ≠ ⊤ := interior_subset hx₀
    have hdom_conv := (TauCeti.convexOn_toReal hg_conv hg_bot).1
    have hlim : Tendsto (fun s : ℝ ↦
        ⟪(1 - s) • x₁ + s • x₀, z⟫ - ((1 - s) * (g x₁).toReal + s * (g x₀).toReal))
        (𝓝[>] 0) (𝓝 (⟪x₁, z⟫ - (g x₁).toReal)) := by
      have h1 : Continuous (fun s : ℝ ↦
          ⟪(1 - s) • x₁ + s • x₀, z⟫ - ((1 - s) * (g x₁).toReal + s * (g x₀).toReal)) := by fun_prop
      have hcw : ContinuousWithinAt (fun s : ℝ ↦
          ⟪(1 - s) • x₁ + s • x₀, z⟫ - ((1 - s) * (g x₁).toReal + s * (g x₀).toReal))
          (Set.Ioi 0) 0 := h1.continuousWithinAt
      simpa [sub_zero, one_smul, zero_smul, add_zero, one_mul, zero_mul] using hcw.tendsto
    have hs1 : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
    have hs2 : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s < 1 :=
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds zero_lt_one)
    obtain ⟨s, ⟨hs_pos, hs_lt1⟩, hs_gt⟩ :=
      ((hs1.and hs2).and (hlim.eventually (eventually_gt_nhds ht2))).exists
    let xs : E := (1 - s) • x₁ + s • x₀
    have hxs_int : xs ∈ interior {x : E | g x ≠ ⊤} := by
      rw [show xs = s • x₀ + (1 - s) • x₁ by dsimp only [xs]; exact add_comm _ _]
      exact hdom_conv.combo_interior_self_mem_interior hx₀ hx₁
        hs_pos (sub_nonneg.mpr hs_lt1.le) (add_sub_cancel s 1)
    have hxs_fin : g xs ≠ ⊤ := interior_subset hxs_int
    have hxs_le : (g xs).toReal ≤ (1 - s) * (g x₁).toReal + s * (g x₀).toReal := by
      have ha' : (x₁, (g x₁).toReal) ∈ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} :=
        mem_ofPred_eq.mpr (by rw [EReal.coe_toReal hx₁ (hg_bot x₁)])
      have hb' : (x₀, (g x₀).toReal) ∈ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} :=
        mem_ofPred_eq.mpr (by rw [EReal.coe_toReal hx₀_fin (hg_bot x₀)])
      have hmem := hg_conv ha' hb' (sub_nonneg.mpr hs_lt1.le) hs_pos.le (sub_add_cancel 1 s)
      simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul] at hmem
      rwa [← EReal.coe_toReal hxs_fin (hg_bot xs), EReal.coe_le_coe_iff] at hmem
    have hopen_int : IsOpen
        (interior {x : E | g x ≠ ⊤} ∩ (fun x : E ↦ ⟪x, z⟫ - (g x).toReal) ⁻¹' Set.Ioi t) :=
      (((continuous_id.inner continuous_const).continuousOn).sub
        (TauCeti.convexOn_toReal hg_conv hg_bot).continuousOn_interior).isOpen_inter_preimage
        isOpen_interior isOpen_Ioi
    obtain ⟨k, hk_int, hk_gt⟩ := hd_dense.exists_mem_open hopen_int
      ⟨xs, hxs_int, by simp only [Set.mem_preimage, Set.mem_Ioi, xs] at hxs_le ⊢; linarith⟩
    have hcoe : (t : EReal) ≤ ((⟪d k, z⟫ : ℝ) : EReal) - g (d k) := by
      rw [← EReal.coe_toReal (interior_subset hk_int) (hg_bot (d k)), ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      exact (show t < ⟪d k, z⟫ - (g (d k)).toReal from hk_gt).le
    exact not_lt_of_ge (hcoe.trans (le_iSup
      (fun m : ℕ ↦ ((⟪d m, z⟫ : ℝ) : EReal) - g (d m)) k)) ht1

private def conjDense (d : ℕ → E) (s : ℕ → E × ℝ) (z : E) : EReal :=
  ⨆ k : ℕ, ((⟪d k, z⟫ : ℝ) : EReal) - evalAff s (d k)

omit [MeasurableSpace E] in
private lemma convex_epigraph_conjDense (d : ℕ → E) (s : ℕ → E × ℝ) :
    Convex ℝ {p : E × ℝ | conjDense d s p.1 ≤ p.2} := by
  have heq : {p : E × ℝ | conjDense d s p.1 ≤ p.2} =
      ⋂ k : ℕ, {p : E × ℝ | ((⟪d k, p.1⟫ : ℝ) : EReal) - evalAff s (d k) ≤ p.2} := by
    ext p; simp [conjDense, iSup_le_iff]
  rw [heq]; refine convex_iInter fun k ↦ ?_
  by_cases htop : evalAff s (d k) = ⊤
  · have huniv : {p : E × ℝ | ((⟪d k, p.1⟫ : ℝ) : EReal) - evalAff s (d k) ≤ p.2} = Set.univ := by
      ext p; simp [htop]
    rw [huniv]; exact convex_univ
  · have hhalf : {p : E × ℝ | ((⟪d k, p.1⟫ : ℝ) : EReal) - evalAff s (d k) ≤ p.2} =
        {p : E × ℝ | ⟪d k, p.1⟫ - (evalAff s (d k)).toReal ≤ p.2} := by
      ext p; simp only [mem_ofPred_eq]
      rw [← EReal.coe_toReal htop (evalAff_ne_bot s (d k)), ← EReal.coe_sub,
        EReal.coe_le_coe_iff, EReal.toReal_coe]
    rw [hhalf]; intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      inner_add_right, inner_smul_right, smul_eq_mul] at hp₁ hp₂ ⊢
    nlinarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb,
      show (a + b) * (evalAff s (d k)).toReal = (evalAff s (d k)).toReal by rw [hab, one_mul]]

omit [MeasurableSpace E] in
private lemma conjDense_ne_bot {d : ℕ → E} {s : ℕ → E × ℝ} {k : ℕ}
    (hk : evalAff s (d k) ≠ ⊤) (z : E) : conjDense d s z ≠ ⊥ := by
  intro hbot
  have hle : ((⟪d k, z⟫ : ℝ) : EReal) - evalAff s (d k) ≤ conjDense d s z :=
    le_iSup (fun m : ℕ ↦ ((⟪d m, z⟫ : ℝ) : EReal) - evalAff s (d m)) k
  rw [hbot, le_bot_iff, ← EReal.coe_toReal hk (evalAff_ne_bot s (d k)), ← EReal.coe_sub] at hle
  exact EReal.coe_ne_bot _ hle

private lemma measurable_conjDense [BorelSpace E] [SecondCountableTopology E] (d : ℕ → E) :
    Measurable (fun q : (ℕ → E × ℝ) × E ↦ conjDense d q.1 q.2) :=
  Measurable.iSup fun _ ↦
    (EReal.continuous_coe_iff.mpr (continuous_const.inner continuous_snd)).measurable.sub
      (measurable_evalAff.comp (measurable_fst.prodMk measurable_const))

omit [MeasurableSpace E] in
private lemma conjDense_eq_fenchelConjugate_of_ball [FiniteDimensional ℝ E]
    {d : ℕ → E} (hd_dense : DenseRange d) {s : ℕ → E × ℝ} {k m : ℕ}
    (hball : ∀ i : ℕ, dist (d i) (d k) < 1 / ((m : ℝ) + 1) → evalAff s (d i) ≤ (m : EReal))
    (z : E) :
    conjDense d s z = TauCeti.fenchelConjugate (innerₗ E) (evalAff s) z := by
  let r : ℝ := 1 / ((m : ℝ) + 1)
  have hr : 0 < r := by positivity
  have hclosed : IsClosed {x : E | evalAff s x ≤ (m : EReal)} :=
    LowerSemicontinuous.isClosed_preimage (lowerSemicontinuous_evalAff s) (m : EReal)
  have hsub_ball : Metric.ball (d k) r ⊆ {x : E | evalAff s x ≤ (m : EReal)} := by
    intro x hx
    have hcl : x ∈ closure (Metric.ball (d k) r ∩ Set.range d) := by
      rw [mem_closure_iff]
      intro V hV hxV
      obtain ⟨i, hi⟩ := hd_dense.exists_mem_open (hV.inter Metric.isOpen_ball) ⟨x, hxV, hx⟩
      exact ⟨d i, hi.1, hi.2, i, rfl⟩
    refine hclosed.closure_subset_iff.mpr ?_ hcl
    rintro _ ⟨hxi, i, rfl⟩
    exact hball i hxi
  have hdk_int : d k ∈ interior {x : E | evalAff s x ≠ ⊤} := by
    refine mem_interior.mpr ⟨Metric.ball (d k) r, fun x hx htop ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hr⟩
    have hle := hsub_ball hx
    simp only [Set.mem_ofPred_eq, htop] at hle
    simp at hle
  exact (fenchelConjugate_eq_iSup_dense (convex_epigraph_evalAff s)
    (evalAff_ne_bot s) hdk_int hd_dense z).symm

omit [MeasurableSpace E] in
private lemma evalAff_def (s : ℕ → E × ℝ) (x : E) :
    evalAff s x = ⨆ n : ℕ, ((⟪x, (s n).1⟫ + (s n).2 : ℝ) : EReal) := rfl

omit [MeasurableSpace E] in
private lemma evalAff_zero (x : E) : evalAff (fun _ ↦ (0, 0)) x = 0 := by
  simp [evalAff]

attribute [local irreducible] evalAff conjDense

private lemma brenier_fiber_aff_sequences [FiniteDimensional ℝ E] [BorelSpace E]
    {ρ : Measure E} [ρ.IsAddHaarMeasure] {μ νy : Measure E} [IsProbabilityMeasure μ]
    (hμ_mem : MemLp id 2 μ) (hνy_mem : MemLp id 2 νy) (hμ_ac : μ ≪ ρ)
    (hfin : TauCeti.transportCost
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ νy ≠ ⊤)
    {Ty : E → E} (hTy_meas : Measurable Ty)
    (hTy_opt : TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ νy Ty)
    {d : ℕ → E} (hd_dense : DenseRange d) :
    ∃ sφ : ℕ → E × ℝ,
      (∃ k m : ℕ, ∀ i : ℕ, dist (d i) (d k) < 1 / ((m : ℝ) + 1) →
        evalAff sφ (d i) ≤ (m : EReal)) ∧
      (∀ᵐ x ∂μ, evalAff sφ x ≠ ⊤ ∧ conjDense d sφ (Ty x) ≠ ⊤ ∧
        (evalAff sφ x).toReal + (conjDense d sφ (Ty x)).toReal = ⟪x, Ty x⟫) ∧
      ∫⁻ z : E, ‖(conjDense d sφ z).toReal‖ₑ ∂νy ≤
        ENNReal.ofReal (2 * ‖∫ x : E, x ∂μ‖ * ∫ z : E, ‖z‖ ∂νy +
          ∫ x : E, ‖x‖ * ‖Ty x‖ ∂μ + 1) := by
  have := TauCeti.isProbabilityMeasure_right_of_transportCost_ne_top hfin
  obtain ⟨φ₀, hφ₀_conv, hφ₀_lsc, hφ₀_bot, hφ₀_diff, _, _, huniq⟩ :=
    TauCeti.exists_isKantorovichOptimalTransportMap_gradient (ρ := ρ) hμ_ac hfin
  let S_diff : Set E := {x ∈ interior {x : E | φ₀ x ≠ ⊤} |
    DifferentiableAt ℝ (fun x' ↦ (φ₀ x').toReal) x ∧ Ty x = gradient (fun x' ↦ (φ₀ x').toReal) x}
  have hS_ae : ∀ᵐ x ∂μ, x ∈ S_diff := by
    filter_upwards [hφ₀_diff, huniq Ty hTy_opt] with x ⟨hnhds, hdiff⟩ hty
    exact ⟨mem_interior_iff_mem_nhds.mpr hnhds, hdiff, hty⟩
  have hS_ne : S_diff.Nonempty := by
    by_contra hemp; have h0 := ae_iff.mp hS_ae
    rw [Set.not_nonempty_iff_eq_empty.mp hemp] at h0; simp at h0
  obtain ⟨x₀, hx₀⟩ := hS_ne
  have hx₀_fin : φ₀ x₀ ≠ ⊤ := interior_subset hx₀.1
  have hsub_at : ∀ x ∈ S_diff, Ty x ∈ TauCeti.subdifferential (innerₗ E) φ₀ x := fun x hx ↦
    hx.2.2 ▸ TauCeti.gradient_toReal_mem_subdifferential
      hφ₀_conv hφ₀_bot (interior_subset hx.1) hx.2.1
  have hTy_mem : MemLp Ty 2 μ := by
    have hnu_sq := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hνy_mem
    rw [← hTy_opt.1.map_eq, integrable_map_measure
      (measurable_id.norm.pow_const 2).aestronglyMeasurable hTy_meas.aemeasurable] at hnu_sq
    rw [memLp_two_iff_integrable_sq_norm hTy_meas.aestronglyMeasurable]
    exact hnu_sq
  have hφ₀_int : Integrable (fun x : E ↦ (φ₀ x).toReal) μ := by
    have hlow : ∀ᵐ x ∂μ, (φ₀ x₀).toReal + ⟪x - x₀, Ty x₀⟫ ≤ (φ₀ x).toReal := by
      filter_upwards [hS_ae] with x hx
      have h1 := TauCeti.add_le_of_mem_subdifferential (innerₗ E) (hsub_at x₀ hx₀) x
      rw [← EReal.coe_toReal hx₀_fin (hφ₀_bot x₀), ← EReal.coe_toReal (interior_subset hx.1)
        (hφ₀_bot x), ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      change (φ₀ x₀).toReal + ⟪x - x₀, Ty x₀⟫ ≤ (φ₀ x).toReal at h1
      exact h1
    have hhigh : ∀ᵐ x ∂μ, (φ₀ x).toReal ≤ (φ₀ x₀).toReal + ⟪x - x₀, Ty x⟫ := by
      filter_upwards [hS_ae] with x hx
      have h1 := TauCeti.add_le_of_mem_subdifferential (innerₗ E) (hsub_at x hx) x₀
      rw [← EReal.coe_toReal hx₀_fin (hφ₀_bot x₀), ← EReal.coe_toReal (interior_subset hx.1)
        (hφ₀_bot x), ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      change (φ₀ x).toReal + ⟪x₀ - x, Ty x⟫ ≤ (φ₀ x₀).toReal at h1
      rw [inner_sub_left] at h1 ⊢; linarith
    exact integrable_of_le_of_le hφ₀_lsc.measurable.ereal_toReal.aestronglyMeasurable hlow hhigh
      ((integrable_const _).add (((MemLp.integrable one_le_two hμ_mem).sub
        (integrable_const x₀)).inner_const (Ty x₀)))
      ((integrable_const _).add (MemLp.integrable_inner (hμ_mem.sub (memLp_const x₀)) hTy_mem))
  let c₀ : ℝ := ∫ x : E, (φ₀ x).toReal ∂μ
  let φ : E → EReal := fun x ↦ φ₀ x - (c₀ : EReal)
  have hφ_bot : ∀ x : E, φ x ≠ ⊥ := fun x ↦ by
    by_cases htop : φ₀ x = ⊤
    · dsimp only [φ]; rw [htop]; simp
    · dsimp only [φ]; rw [← EReal.coe_toReal htop (hφ₀_bot x), ← EReal.coe_sub]
      exact EReal.coe_ne_bot _
  have hφ_toReal : ∀ x : E, φ₀ x ≠ ⊤ → (φ x).toReal = (φ₀ x).toReal - c₀ := fun x htop ↦ by
    dsimp only [φ]
    rw [← EReal.coe_toReal htop (hφ₀_bot x), ← EReal.coe_sub, EReal.toReal_coe, EReal.toReal_coe]
  have hφ_int : Integrable (fun x : E ↦ (φ x).toReal) μ :=
    (hφ₀_int.sub (integrable_const c₀)).congr
      (hS_ae.mono fun x hx ↦ (hφ_toReal x (interior_subset hx.1)).symm)
  have hφ_mean : ∫ x : E, (φ x).toReal ∂μ = 0 := by
    rw [integral_congr_ae (hS_ae.mono fun x hx ↦ hφ_toReal x (interior_subset hx.1)),
      integral_sub hφ₀_int (integrable_const c₀)]; simp [c₀]
  let u : E → EReal := TauCeti.fenchelConjugate (innerₗ E) φ
  have hu_bot : ∀ z : E, u z ≠ ⊥ := fun z hbot ↦ by
    have hφx₀ : φ x₀ ≠ ⊤ := by
      dsimp only [φ]; rw [← EReal.coe_toReal hx₀_fin (hφ₀_bot x₀), ← EReal.coe_sub]
      exact EReal.coe_ne_top _
    have hle := TauCeti.sub_le_fenchelConjugate (innerₗ E) φ x₀ z
    dsimp only [u] at hbot
    rw [hbot, le_bot_iff, ← EReal.coe_toReal hφx₀ (hφ_bot x₀), ← EReal.coe_sub] at hle
    exact EReal.coe_ne_bot _ hle
  obtain ⟨sφ₀, hsφ₀_eq⟩ := exists_evalAff_eq_of_lowerSemicontinuous hφ₀_conv hφ₀_lsc hφ₀_bot
    ⟨x₀, hx₀_fin⟩
  let sφ : ℕ → E × ℝ := fun n ↦ ((sφ₀ n).1, (sφ₀ n).2 - c₀)
  have hsφ_eq : ∀ x : E, evalAff sφ x = φ x := fun x ↦ by
    have h1 : evalAff sφ x = evalAff sφ₀ x - (c₀ : EReal) := by
      have heq : (fun n : ℕ ↦ ((⟪x, (sφ n).1⟫ + (sφ n).2 : ℝ) : EReal)) =
          fun n : ℕ ↦ ((⟪x, (sφ₀ n).1⟫ + (sφ₀ n).2 : ℝ) : EReal) - (c₀ : EReal) := by
        ext n; dsimp only [sφ]; rw [← EReal.coe_sub]; congr 1; ring
      rw [evalAff_def, heq, evalAff_def]
      refine le_antisymm (iSup_le fun n ↦ EReal.sub_le_sub
        (le_iSup (fun m : ℕ ↦ ((⟪x, (sφ₀ m).1⟫ + (sφ₀ m).2 : ℝ) : EReal)) n) le_rfl) ?_
      rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot c₀)) (Or.inl (EReal.coe_ne_top c₀))]
      refine iSup_le fun n ↦ ?_
      rw [← EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot c₀)) (Or.inl (EReal.coe_ne_top c₀))]
      exact le_iSup (fun m : ℕ ↦ ((⟪x, (sφ₀ m).1⟫ + (sφ₀ m).2 : ℝ) : EReal) - (c₀ : EReal)) n
    rw [h1, hsφ₀_eq x]
  have hcont_φ : ContinuousAt (fun x' : E ↦ (φ x').toReal) x₀ := by
    have hc0 := ((TauCeti.convexOn_toReal hφ₀_conv hφ₀_bot).continuousOn_interior.sub
      continuousOn_const).congr fun x' hx' ↦ hφ_toReal x' (interior_subset hx')
    exact hc0.continuousAt (isOpen_interior.mem_nhds hx₀.1)
  have hball_cond : ∃ k m : ℕ, ∀ i : ℕ, dist (d i) (d k) < 1 / ((m : ℝ) + 1) →
      evalAff sφ (d i) ≤ (m : EReal) := by
    obtain ⟨δ₁, hδ₁, hsub_int⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀.1
    obtain ⟨δ₂, hδ₂, hball_cont⟩ := Metric.continuousAt_iff.mp hcont_φ 1 zero_lt_one
    let δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    obtain ⟨m, hm2⟩ := exists_nat_gt (max (2 / δ) (|(φ x₀).toReal| + 1))
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h2m_lt : 2 / ((m : ℝ) + 1) < δ := by
      have hm_gt : 2 / δ < (m : ℝ) + 1 := by linarith [le_max_left (2 / δ) (|(φ x₀).toReal| + 1)]
      rw [div_lt_iff₀ hm_pos] at *; rw [div_lt_iff₀ hδ] at hm_gt; linarith
    obtain ⟨k, hk⟩ := Metric.mem_closure_range_iff.mp (hd_dense x₀) (1 / ((m : ℝ) + 1))
      (by positivity)
    refine ⟨k, m, fun i hi ↦ ?_⟩
    have hdist_x₀ : dist (d i) x₀ < δ := by
      have h1 : dist (d i) (d k) + dist (d k) x₀ < 2 / ((m : ℝ) + 1) := by
        rw [dist_comm (d k) x₀]
        calc dist (d i) (d k) + dist x₀ (d k)
            < 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) := add_lt_add hi hk
          _ = 2 / ((m : ℝ) + 1) := by ring
      exact ((dist_triangle (d i) (d k) x₀).trans_lt h1).trans h2m_lt
    have hdi_int : d i ∈ interior {x : E | φ₀ x ≠ ⊤} :=
      hsub_int (lt_of_lt_of_le hdist_x₀ (min_le_left _ _))
    have hdi_fin : φ (d i) ≠ ⊤ := by
      have h0 : φ₀ (d i) ≠ ⊤ := interior_subset hdi_int
      dsimp only [φ]; rw [← EReal.coe_toReal h0 (hφ₀_bot (d i)), ← EReal.coe_sub]
      exact EReal.coe_ne_top _
    have hdi_lt : |(φ (d i)).toReal - (φ x₀).toReal| < 1 :=
      Real.dist_eq _ _ ▸ hball_cont (lt_of_lt_of_le hdist_x₀ (min_le_right _ _))
    rw [hsφ_eq (d i), ← EReal.coe_toReal hdi_fin (hφ_bot (d i)), ← EReal.coe_natCast,
      EReal.coe_le_coe_iff]
    have hm_gt2 : |(φ x₀).toReal| + 1 < m :=
      lt_of_le_of_lt (le_max_right (2 / δ) (|(φ x₀).toReal| + 1)) hm2
    linarith [(abs_lt.mp hdi_lt).2, le_abs_self (φ x₀).toReal]
  obtain ⟨k₀, m₀, hball₀⟩ := hball_cond
  have hsu_eq : ∀ z : E, conjDense d sφ z = u z := fun z ↦ by
    rw [conjDense_eq_fenchelConjugate_of_ball hd_dense hball₀ z,
      show evalAff sφ = φ from funext hsφ_eq]
  have hfy : ∀ x z : E, ((⟪x, z⟫ : ℝ) : EReal) ≤ evalAff sφ x + conjDense d sφ z := fun x z ↦ by
    rw [hsφ_eq x, hsu_eq z]
    exact TauCeti.le_add_fenchelConjugate (innerₗ E) (hφ_bot x) (hu_bot z)
  have hae_eq : ∀ᵐ x ∂μ, evalAff sφ x ≠ ⊤ ∧ conjDense d sφ (Ty x) ≠ ⊤ ∧
      (evalAff sφ x).toReal + (conjDense d sφ (Ty x)).toReal = ⟪x, Ty x⟫ := by
    filter_upwards [hS_ae] with x hx
    rw [hsφ_eq x, hsu_eq (Ty x)]
    have hφ0_fin : φ₀ x ≠ ⊤ := interior_subset hx.1
    have hφ_fin : φ x ≠ ⊤ := by
      dsimp only [φ]
      rw [← EReal.coe_toReal hφ0_fin (hφ₀_bot x), ← EReal.coe_sub]
      exact EReal.coe_ne_top _
    have hsub_x : Ty x ∈ TauCeti.subdifferential (innerₗ E) φ x := by
      rw [TauCeti.mem_subdifferential_iff (innerₗ E)]
      refine ⟨hφ_bot x, hφ_fin, fun x' ↦ ?_⟩
      have h1 := TauCeti.add_le_of_mem_subdifferential (innerₗ E) (hsub_at x hx) x'
      dsimp only [φ]
      rw [← EReal.coe_toReal hφ0_fin (hφ₀_bot x)] at h1 ⊢
      rw [← EReal.coe_sub (φ₀ x).toReal c₀, ← EReal.coe_add]
      by_cases hfx' : φ₀ x' = ⊤
      · simp [hfx']
      · rw [← EReal.coe_toReal hfx' (hφ₀_bot x')] at h1 ⊢
        rw [← EReal.coe_sub (φ₀ x').toReal c₀, EReal.coe_le_coe_iff]
        linarith [EReal.coe_le_coe_iff.mp h1]
    have hfy_eq_x := (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq
      (innerₗ E)).mp hsub_x
    have hu_fin : u (Ty x) ≠ ⊤ := fun htop ↦ by
      dsimp only [u] at htop
      rw [htop, EReal.add_top_of_ne_bot (hφ_bot x)] at hfy_eq_x
      exact EReal.coe_ne_top _ hfy_eq_x.symm
    refine ⟨hφ_fin, hu_fin, ?_⟩
    dsimp only [u] at hu_fin ⊢
    rw [← EReal.coe_toReal hφ_fin (hφ_bot x), ← EReal.coe_toReal hu_fin (hu_bot (Ty x)),
      ← EReal.coe_add, EReal.coe_eq_coe_iff] at hfy_eq_x
    exact hfy_eq_x
  refine ⟨sφ, ⟨k₀, m₀, hball₀⟩, hae_eq, ?_⟩
  let mμ : E := ∫ x : E, x ∂μ
  have hsu_low : ∀ z : E, conjDense d sφ z ≠ ⊤ → ⟪mμ, z⟫ ≤ (conjDense d sφ z).toReal := by
    intro z hzt
    have hpt : ∀ᵐ x ∂μ, ⟪x, z⟫ - (φ x).toReal ≤ (conjDense d sφ z).toReal := by
      filter_upwards [hS_ae] with x hx
      have hφ_fin : φ x ≠ ⊤ := by
        dsimp only [φ]
        rw [← EReal.coe_toReal (interior_subset hx.1) (hφ₀_bot x), ← EReal.coe_sub]
        exact EReal.coe_ne_top _
      have h1 := (hfy x z).trans (add_le_add (le_of_eq (hsφ_eq x)) le_rfl)
      rw [← EReal.coe_toReal hφ_fin (hφ_bot x),
        ← EReal.coe_toReal hzt (conjDense_ne_bot (k := k₀) (fun htop ↦ by
          have hle := hball₀ k₀ (by rw [dist_self]; positivity); rw [htop] at hle
          exact not_le_of_gt (EReal.coe_lt_top _) hle) z),
        ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      linarith
    have hxz_int : Integrable (fun x : E ↦ ⟪x, z⟫) μ :=
      (MemLp.integrable one_le_two hμ_mem).inner_const z
    have hmono := integral_mono_ae (hxz_int.sub hφ_int) (integrable_const _) hpt
    dsimp only [Pi.sub_apply] at hmono
    have hid_int : ∫ x : E, ⟪x, z⟫ ∂μ = ⟪mμ, z⟫ := by
      simpa [real_inner_comm] using integral_inner (MemLp.integrable one_le_two hμ_mem) z
    rw [integral_sub hxz_int hφ_int, hid_int, hφ_mean, sub_zero, integral_const,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul] at hmono
    exact hmono
  have hsu_abs : ∀ z : E, |(conjDense d sφ z).toReal| ≤
      2 * ‖mμ‖ * ‖z‖ + (conjDense d sφ z).toReal := by
    intro z
    by_cases hzt : conjDense d sφ z = ⊤
    · simp only [hzt, EReal.toReal_top, abs_zero, add_zero]; positivity
    · have hlow := hsu_low z hzt
      have hcs := abs_le.mp (abs_real_inner_le_norm mμ z)
      rw [abs_le]
      exact ⟨by linarith [hcs.1, hcs.2, mul_nonneg (norm_nonneg mμ) (norm_nonneg z)],
        by linarith [mul_nonneg (norm_nonneg mμ) (norm_nonneg z)]⟩
  have hcorr_int : Integrable (fun x : E ↦ ⟪x, Ty x⟫) μ := MemLp.integrable_inner hμ_mem hTy_mem
  have hsu_meas : AEStronglyMeasurable (fun z : E ↦ (conjDense d sφ z).toReal) (μ.map Ty) :=
    ((measurable_conjDense d).comp
      (measurable_const.prodMk measurable_id')).ereal_toReal.aestronglyMeasurable
  have hae_sub : (fun x : E ↦ (conjDense d sφ (Ty x)).toReal) =ᵐ[μ]
      fun x : E ↦ ⟪x, Ty x⟫ - (φ x).toReal :=
    hae_eq.mono fun x hx ↦ by have hφx := hsφ_eq x; rw [hφx] at hx; linarith [hx.2.2]
  have hsu_int_νy : Integrable (fun z : E ↦ (conjDense d sφ z).toReal) νy := by
    rw [← hTy_opt.1.map_eq, integrable_map_measure hsu_meas hTy_meas.aemeasurable]
    exact (hcorr_int.sub hφ_int).congr hae_sub.symm
  have hsu_int_eq : ∫ z : E, (conjDense d sφ z).toReal ∂νy = ∫ x : E, ⟪x, Ty x⟫ ∂μ := by
    rw [← hTy_opt.1.map_eq, integral_map hTy_meas.aemeasurable hsu_meas,
      integral_congr_ae hae_sub, integral_sub hcorr_int hφ_int, hφ_mean, sub_zero]
  have hnorm_νy : Integrable (fun z : E ↦ ‖z‖) νy := (MemLp.integrable one_le_two hνy_mem).norm
  have hlint : ∫⁻ z : E, ‖(conjDense d sφ z).toReal‖ₑ ∂νy =
      ENNReal.ofReal (∫ z : E, |(conjDense d sφ z).toReal| ∂νy) := by
    simp_rw [Real.eNorm_eq_ofReal_abs]
    rw [← ofReal_integral_eq_lintegral_ofReal hsu_int_νy.abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _)]
  rw [hlint]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∫ z : E, |(conjDense d sφ z).toReal| ∂νy
      ≤ ∫ z : E, (2 * ‖mμ‖ * ‖z‖ + (conjDense d sφ z).toReal) ∂νy :=
        integral_mono hsu_int_νy.abs ((hnorm_νy.const_mul (2 * ‖mμ‖)).add hsu_int_νy) hsu_abs
    _ = 2 * ‖mμ‖ * ∫ z : E, ‖z‖ ∂νy + ∫ x : E, ⟪x, Ty x⟫ ∂μ := by
        rw [integral_add (hnorm_νy.const_mul (2 * ‖mμ‖)) hsu_int_νy, integral_const_mul,
          hsu_int_eq]
    _ ≤ 2 * ‖mμ‖ * ∫ z : E, ‖z‖ ∂νy + ∫ x : E, ‖x‖ * ‖Ty x‖ ∂μ + 1 := by
        have hle := integral_mono hcorr_int (MemLp.integrable_mul hμ_mem.norm hTy_mem.norm)
          fun x ↦ real_inner_le_norm x (Ty x)
        dsimp only [Pi.mul_apply, id_eq] at hle; linarith

private lemma measurable_ereal_add {α : Type*} [MeasurableSpace α] {f g : α → EReal}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a ↦ f a + g a) := hf.add hg

private def fenchelDefectIntegrand (d : ℕ → E) (Tbar : E × F → E)
    (p : F × (ℕ → E × ℝ)) (x : E) : ℝ≥0∞ :=
  if evalAff p.2 x = ⊤ ∨ conjDense d p.2 (Tbar (x, p.1)) = ⊤ then ⊤ else
    ENNReal.ofReal ‖(evalAff p.2 x).toReal +
      (conjDense d p.2 (Tbar (x, p.1))).toReal - ⟪x, Tbar (x, p.1)⟫‖

private lemma measurable_fenchelDefectIntegrand [BorelSpace E] [SecondCountableTopology E]
    (d : ℕ → E) {Tbar : E × F → E} (hTbar_meas : Measurable Tbar) :
    Measurable (Function.uncurry (fenchelDefectIntegrand d Tbar)) := by
  have h1 : Measurable (fun w : (F × (ℕ → E × ℝ)) × E ↦ evalAff w.1.2 w.2) :=
    measurable_evalAff.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hT_w : Measurable (fun w : (F × (ℕ → E × ℝ)) × E ↦ Tbar (w.2, w.1.1)) :=
    hTbar_meas.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
  have h2 : Measurable (fun w : (F × (ℕ → E × ℝ)) × E ↦ conjDense d w.1.2 (Tbar (w.2, w.1.1))) :=
    (measurable_conjDense d).comp ((measurable_snd.comp measurable_fst).prodMk hT_w)
  have hsum : Measurable (fun w : (F × (ℕ → E × ℝ)) × E ↦
      (evalAff w.1.2 w.2).toReal + (conjDense d w.1.2 (Tbar (w.2, w.1.1))).toReal) :=
    continuous_add.measurable.comp (h1.ereal_toReal.prodMk h2.ereal_toReal)
  have hdiff : Measurable (fun w : (F × (ℕ → E × ℝ)) × E ↦
      (evalAff w.1.2 w.2).toReal + (conjDense d w.1.2 (Tbar (w.2, w.1.1))).toReal -
        ⟪w.2, Tbar (w.2, w.1.1)⟫) :=
    continuous_sub.measurable.comp (hsum.prodMk (measurable_inner_pair measurable_snd hT_w))
  exact Measurable.ite
    ((h1 (measurableSet_singleton (⊤ : EReal))).union (h2 (measurableSet_singleton (⊤ : EReal))))
    measurable_const (ENNReal.measurable_ofReal.comp hdiff.norm)

private lemma measurableSet_graph_fenchel_defect [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [SFinite μ] (d : ℕ → E) {Tbar : E × F → E} (hTbar_meas : Measurable Tbar) :
    MeasurableSet {p : F × (ℕ → E × ℝ) | ∫⁻ x : E, fenchelDefectIntegrand d Tbar p x ∂μ = 0} :=
  measurableSet_eq_fun
    (Measurable.lintegral_prod_right' (measurable_fenchelDefectIntegrand d hTbar_meas))
    measurable_const

private lemma measurableSet_graph_conjDense_norm [BorelSpace E] [SecondCountableTopology E]
    (κ : Kernel F E) [IsSFiniteKernel κ] (d : ℕ → E)
    {C_bound : F → ℝ} (hC_meas : Measurable C_bound) :
    MeasurableSet {p : F × (ℕ → E × ℝ) |
      ∫⁻ z : E, ‖(conjDense d p.2 z).toReal‖ₑ ∂(κ p.1) ≤ ENNReal.ofReal (C_bound p.1)} := by
  have hH_meas : Measurable (fun w : (F × (ℕ → E × ℝ)) × E ↦
      ‖(conjDense d w.1.2 w.2).toReal‖ₑ) :=
    ((measurable_conjDense d).comp ((measurable_snd.comp measurable_fst).prodMk
      measurable_snd)).ereal_toReal.eNorm
  exact measurableSet_le
    (Measurable.lintegral_kernel_prod_right (κ := κ.comap Prod.fst measurable_fst) hH_meas)
    (ENNReal.measurable_ofReal.comp (hC_meas.comp measurable_fst))

private lemma brenier_measurable_aff_selector [FiniteDimensional ℝ E] [BorelSpace E]
    {ρ : Measure E} [ρ.IsAddHaarMeasure] {ν : Measure (E × F)} [IsProbabilityMeasure ν]
    (hν_mem : MemLp Prod.fst 2 ν) (η_X : ProbabilityMeasure E)
    (hη_mem : MemLp id 2 (η_X : Measure E)) (hη_ac : (η_X : Measure E) ≪ ρ)
    {Tbar : E × F → E} (hTbar_meas : Measurable Tbar)
    (hae_res : ∀ᵐ y ∂(ν.map Prod.snd),
      (η_X : Measure E).map (fun x ↦ Tbar (x, y)) = condDistrib Prod.fst Prod.snd ν y ∧
      TauCeti.IsKantorovichOptimalTransportMap
        (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        (η_X : Measure E) (condDistrib Prod.fst Prod.snd ν y) (fun x ↦ Tbar (x, y)))
    {d : ℕ → E} (hd_dense : DenseRange d) :
    ∃ qSel : F → ℕ → E × ℝ, Measurable qSel ∧
      ∀ᵐ y ∂(ν.map Prod.snd),
        (∃ k m : ℕ, ∀ i : ℕ, dist (d i) (d k) < 1 / ((m : ℝ) + 1) →
          evalAff (qSel y) (d i) ≤ (m : EReal)) ∧
        (∀ x z : E, ((⟪x, z⟫ : ℝ) : EReal) ≤ evalAff (qSel y) x + conjDense d (qSel y) z) ∧
        (∫⁻ x : E, fenchelDefectIntegrand d Tbar (y, qSel y) x ∂(η_X : Measure E) = 0) ∧
        ∫⁻ z : E, ‖(conjDense d (qSel y) z).toReal‖ₑ ∂(condDistrib Prod.fst Prod.snd ν y) ≤
          ENNReal.ofReal (2 * ‖∫ x : E, x ∂(η_X : Measure E)‖ *
            ∫ z : E, ‖z‖ ∂(condDistrib Prod.fst Prod.snd ν y) +
            ∫ x : E, ‖x‖ * ‖Tbar (x, y)‖ ∂(η_X : Measure E) + 1) := by
  let μ : Measure E := (η_X : Measure E)
  let νY : Measure F := ν.map Prod.snd
  let κ : Kernel F E := condDistrib Prod.fst Prod.snd ν
  have hswap_sq : Integrable (fun q : F × E ↦ ‖q.2‖ ^ 2) (νY ⊗ₘ κ) := by
    rw [compProd_map_condDistrib measurable_snd.aemeasurable measurable_fst.aemeasurable]
    change Integrable (fun q : F × E ↦ ‖q.2‖ ^ 2) (ν.map Prod.swap)
    rw [integrable_map_measure (measurable_snd.norm.pow_const 2).aestronglyMeasurable
      measurable_swap.aemeasurable]
    exact (memLp_two_iff_integrable_sq_norm measurable_fst.aestronglyMeasurable).mp hν_mem
  have hκ_sq := ((Measure.integrable_compProd_iff
    (measurable_snd.norm.pow_const 2).aestronglyMeasurable).mp hswap_sq).1
  have hfin_ae : ∀ᵐ y ∂νY, TauCeti.transportCost
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ (κ y) ≠ ⊤ := by
    filter_upwards [hae_res, hκ_sq] with y hy hκy
    have hcost_y := hy.2.transportMapCost_eq
    rw [TauCeti.transportMapCost_def] at hcost_y
    change TauCeti.transportCost (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      (η_X : Measure E) (condDistrib Prod.fst Prod.snd ν y) ≠ ⊤
    rw [← hcost_y]
    have hint_y : Integrable (fun x : E ↦ ‖x - Tbar (x, y)‖ ^ 2 / 2) μ := by
      have hsq_x := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hη_mem
      have hsq_T : Integrable (fun x : E ↦ ‖Tbar (x, y)‖ ^ 2) μ :=
        (integrable_map_measure (measurable_id.norm.pow_const 2).aestronglyMeasurable
          (hTbar_meas.comp measurable_prodMk_right).aemeasurable).mp (hy.1 ▸ hκy)
      refine ((hsq_x.add hsq_T).mono'
        (((measurable_id.sub (hTbar_meas.comp measurable_prodMk_right)).norm.pow_const
          2 |>.div_const 2).aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_))
      dsimp only [Pi.add_apply, id_eq]
      rw [Real.norm_of_nonneg (by positivity)]
      have htri : ‖x - Tbar (x, y)‖ ≤ ‖x‖ + ‖Tbar (x, y)‖ := norm_sub_le _ _
      nlinarith [sq_nonneg (‖x‖ - ‖Tbar (x, y)‖), norm_nonneg x, norm_nonneg (Tbar (x, y)),
        norm_nonneg (x - Tbar (x, y))]
    rw [show (fun x : E ↦ ENNReal.ofReal (‖(x, Tbar (x, y)).1 - (x, Tbar (x, y)).2‖ ^ 2 / 2)) =
        fun x : E ↦ ‖‖x - Tbar (x, y)‖ ^ 2 / 2‖ₑ by
      ext x; dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]]
    exact hint_y.2.ne
  let mμ : E := ∫ x : E, x ∂μ
  let C_bound : F → ℝ := fun y ↦
    2 * ‖mμ‖ * ∫ z : E, ‖z‖ ∂(κ y) + ∫ x : E, ‖x‖ * ‖Tbar (x, y)‖ ∂μ + 1
  let Ψ : F → Set (ℕ → E × ℝ) := fun y ↦ {s : ℕ → E × ℝ |
    (∃ k m : ℕ, ∀ i : ℕ, dist (d i) (d k) < 1 / ((m : ℝ) + 1) → evalAff s (d i) ≤ (m : EReal)) ∧
    (∫⁻ x : E, fenchelDefectIntegrand d Tbar (y, s) x ∂μ = 0) ∧
    ∫⁻ z : E, ‖(conjDense d s z).toReal‖ₑ ∂(κ y) ≤ ENNReal.ofReal (C_bound y)}
  have hΨ_ne : ∀ᵐ y ∂νY, (Ψ y).Nonempty := by
    filter_upwards [hae_res, hκ_sq, hfin_ae] with y hy hκy hfin_y
    have hκy_mem : MemLp id 2 (κ y) :=
      (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr hκy
    obtain ⟨sφ, hball_y, hae_y, hbound_y⟩ := brenier_fiber_aff_sequences (ρ := ρ)
      hη_mem hκy_mem hη_ac hfin_y (hTbar_meas.comp measurable_prodMk_right) hy.2 hd_dense
    refine ⟨sφ, hball_y, ?_, hbound_y⟩
    have hmeas_y : Measurable (fun x : E ↦ fenchelDefectIntegrand d Tbar (y, sφ) x) :=
      (measurable_fenchelDefectIntegrand d hTbar_meas).comp
        (measurable_const.prodMk measurable_id)
    rw [lintegral_eq_zero_iff hmeas_y]
    filter_upwards [hae_y] with x hx
    dsimp only [Function.comp] at hx
    simp [fenchelDefectIntegrand, hx.1, hx.2.1, hx.2.2]
  have hC_meas : Measurable C_bound := by
    have h1 : Measurable (fun y : F ↦ ∫ z : E, ‖z‖ ∂(κ y)) :=
      (StronglyMeasurable.integral_kernel_prod_right (κ := κ) (f := fun (_ : F) (z : E) ↦ ‖z‖)
        (continuous_norm.measurable.stronglyMeasurable.comp_measurable measurable_snd)).measurable
    have h2 : Measurable (fun y : F ↦ ∫ x : E, ‖x‖ * ‖Tbar (x, y)‖ ∂μ) :=
      (StronglyMeasurable.integral_prod_right (f := fun (y : F) (x : E) ↦ ‖x‖ * ‖Tbar (x, y)‖)
        ((measurable_snd.norm.mul ((hTbar_meas.comp
          (measurable_snd.prodMk measurable_fst)).norm)).stronglyMeasurable)).measurable
    exact ((measurable_const.mul h1).add h2).add measurable_const
  have hΨ_graph : MeasurableSet (SetValuedMap.graph Ψ) := by
    have hgraph_eq : SetValuedMap.graph Ψ =
        (⋃ k : ℕ, ⋃ m : ℕ, ⋂ i : ℕ,
          {p : F × (ℕ → E × ℝ) | dist (d i) (d k) < 1 / ((m : ℝ) + 1)}ᶜ ∪
          {p : F × (ℕ → E × ℝ) | evalAff p.2 (d i) ≤ (m : EReal)}) ∩
        ({p : F × (ℕ → E × ℝ) | ∫⁻ x : E, fenchelDefectIntegrand d Tbar p x ∂μ = 0} ∩
         {p : F × (ℕ → E × ℝ) | ∫⁻ z : E, ‖(conjDense d p.2 z).toReal‖ₑ ∂(κ p.1) ≤
            ENNReal.ofReal (C_bound p.1)}) := by
      ext p
      simp only [SetValuedMap.mem_graph_iff, Ψ, mem_inter_iff, mem_iUnion, mem_iInter,
        mem_union, mem_compl_iff, mem_ofPred_eq, imp_iff_not_or]
    rw [hgraph_eq]
    refine ((MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun m ↦
      MeasurableSet.iInter fun i ↦ ?_).inter
      ((measurableSet_graph_fenchel_defect μ d hTbar_meas).inter
        (measurableSet_graph_conjDense_norm κ d hC_meas)))
    exact (measurableSet_lt measurable_const measurable_const).compl.union
      (measurableSet_le (measurable_evalAff.comp (measurable_snd.prodMk measurable_const))
        measurable_const)
  obtain ⟨qSel, hqSel_meas, hqSel_ae⟩ :=
    exists_measurableSelection_of_measurableSet_graph νY hΨ_graph hΨ_ne
  refine ⟨qSel, hqSel_meas, hqSel_ae.mono fun y hy ↦ ⟨hy.1, fun x z ↦ ?_, hy.2.1, hy.2.2⟩⟩
  obtain ⟨k, m, hball_y⟩ := hy.1
  rw [conjDense_eq_fenchelConjugate_of_ball hd_dense hball_y z]
  exact TauCeti.le_add_fenchelConjugate (innerₗ E) (evalAff_ne_bot (qSel y) x)
    (TauCeti.fenchelConjugate_ne_bot (innerₗ E) (fun htop ↦ by
      have hle := hball_y k (by rw [dist_self]; positivity); rw [htop] at hle
      exact not_le_of_gt (EReal.coe_lt_top _) hle) z)

omit [InnerProductSpace ℝ E] in
private lemma memLp_fst_prod_of_memLp_id [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsProbabilityMeasure μ] {νY : Measure F}
    [IsProbabilityMeasure νY] (hμ : MemLp id 2 μ) : MemLp Prod.fst 2 (μ.prod νY) := by
  rw [memLp_two_iff_integrable_sq_norm measurable_fst.aestronglyMeasurable,
    integrable_prod_iff' (measurable_fst.norm.pow_const 2).aestronglyMeasurable]
  exact ⟨Eventually.of_forall fun _ ↦
      (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hμ,
    by simp only [Real.norm_of_nonneg (sq_nonneg _)]; exact integrable_const _⟩

private lemma ae_prod_of_ae_snd_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {νY : Measure β} [SFinite μ] [SFinite νY] {P : α × β → Prop}
    (hP_meas : MeasurableSet {q : β × α | P (q.2, q.1)})
    (hP_ae : ∀ᵐ y ∂νY, ∀ᵐ x ∂μ, P (x, y)) : ∀ᵐ p ∂(μ.prod νY), P p := by
  have h0 := ae_iff.mp ((Measure.ae_prod_iff_ae_ae hP_meas).mpr hP_ae)
  rw [← (Measure.measurePreserving_swap (μ := μ) (ν := νY)).map_eq] at h0
  change (Measure.map Prod.swap (μ.prod νY)) {q : β × α | P (q.2, q.1)}ᶜ = 0 at h0
  rw [Measure.map_apply measurable_swap hP_meas.compl] at h0
  exact ae_iff.mpr h0

private lemma brenier_dual_measurable_potentials [FiniteDimensional ℝ E] [BorelSpace E]
    {ρ : Measure E} [ρ.IsAddHaarMeasure] {ν : Measure (E × F)} [IsProbabilityMeasure ν]
    (hν_mem : MemLp Prod.fst 2 ν) (η_X : ProbabilityMeasure E)
    (hη_mem : MemLp id 2 (η_X : Measure E)) (hη_ac : (η_X : Measure E) ≪ ρ)
    {Tbar : E × F → E} (hTbar_meas : Measurable Tbar) (hTbar_mem : MemLp Tbar 2
      ((η_X : Measure E).prod (ν.map Prod.snd)))
    (hae_res : ∀ᵐ y ∂(ν.map Prod.snd),
      (η_X : Measure E).map (fun x ↦ Tbar (x, y)) = condDistrib Prod.fst Prod.snd ν y ∧
      TauCeti.IsKantorovichOptimalTransportMap
        (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        (η_X : Measure E) (condDistrib Prod.fst Prod.snd ν y) (fun x ↦ Tbar (x, y))) :
    ∃ (φBar uBar : E × F → EReal),
      IsCConcaveInXEReal uBar ∧ (∀ p : E × F, φBar p ≠ ⊥) ∧
      (∀ᵐ p ∂((η_X : Measure E).prod (ν.map Prod.snd)), φBar p ≠ ⊤) ∧
      (∀ᵐ p ∂((η_X : Measure E).prod (ν.map Prod.snd)), uBar (Tbar p, p.2) ≠ ⊤) ∧
      (∀ᵐ p ∂ν, uBar p ≠ ⊤) ∧ Integrable (fun p : E × F ↦ (uBar p).toReal) ν ∧
      (∀ᵐ p ∂((η_X : Measure E).prod (ν.map Prod.snd)),
        (φBar p).toReal + (uBar (Tbar p, p.2)).toReal = ⟪p.1, Tbar p⟫) ∧
      ∀ (T : E × F → E), Measurable T →
        ∀ᵐ p ∂((η_X : Measure E).prod (ν.map Prod.snd)),
          ((⟪p.1, T p⟫ : ℝ) : EReal) ≤ φBar p + uBar (T p, p.2) := by
  classical
  let μ : Measure E := (η_X : Measure E)
  let νY : Measure F := ν.map Prod.snd
  let η : Measure (E × F) := μ.prod νY
  let κ : Kernel F E := condDistrib Prod.fst Prod.snd ν
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq E
  have hmp_bar := measurePreserving_transport_prod_local μ hTbar_meas (hae_res.mono fun _ h ↦ h.1)
  have hη_fst : MemLp Prod.fst 2 η := memLp_fst_prod_of_memLp_id hη_mem
  obtain ⟨qSel₀, hqSel₀_meas, hqSel₀_ae⟩ := brenier_measurable_aff_selector (ρ := ρ) hν_mem η_X
    hη_mem hη_ac hTbar_meas hae_res hd_dense
  let qSel : F → ℕ → E × ℝ :=
    fun y ↦ if ∃ k : ℕ, evalAff (qSel₀ y) (d k) ≠ ⊤ then qSel₀ y else fun _ ↦ (0, 0)
  have hqSel_meas : Measurable qSel := by
    have hset : MeasurableSet {y : F | ∃ k : ℕ, evalAff (qSel₀ y) (d k) ≠ ⊤} := by
      rw [show {y : F | ∃ k : ℕ, evalAff (qSel₀ y) (d k) ≠ ⊤} =
        ⋃ k : ℕ, {y : F | evalAff (qSel₀ y) (d k) ≠ ⊤} by ext y; simp]
      exact MeasurableSet.iUnion fun k ↦
        ((measurable_evalAff.comp (hqSel₀_meas.prodMk measurable_const))
          (measurableSet_singleton (⊤ : EReal))).compl
    exact Measurable.ite hset hqSel₀_meas measurable_const
  have hqSel_ex : ∀ y : F, ∃ k : ℕ, evalAff (qSel y) (d k) ≠ ⊤ := fun y ↦ by
    dsimp only [qSel]; split_ifs with h
    · exact h
    · exact ⟨0, by simp [evalAff_zero]⟩
  have hqSel_ae : ∀ᵐ y ∂νY, qSel y = qSel₀ y := hqSel₀_ae.mono fun y hy ↦ by
    obtain ⟨k, _, hball⟩ := hy.1
    have hk : evalAff (qSel₀ y) (d k) ≠ ⊤ := fun htop ↦ by
      have hle := hball k (by rw [dist_self]; positivity); rw [htop] at hle
      exact not_le_of_gt (EReal.coe_lt_top _) hle
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨k, hk⟩ hnot
  let φBar : E × F → EReal := fun p ↦ evalAff (qSel p.2) p.1
  let uBar : E × F → EReal := fun p ↦ conjDense d (qSel p.2) p.1
  have huBar_cconc : IsCConcaveInXEReal uBar := fun y ↦ by
    dsimp only [uBar]
    exact ⟨convex_epigraph_conjDense d _, fun x ↦ by
      obtain ⟨k, hk⟩ := hqSel_ex y; exact conjDense_ne_bot hk x⟩
  have hφBar_meas : Measurable φBar :=
    measurable_evalAff.comp ((hqSel_meas.comp measurable_snd).prodMk measurable_fst)
  have huBar_meas : Measurable uBar :=
    (measurable_conjDense d).comp ((hqSel_meas.comp measurable_snd).prodMk measurable_fst)
  have hae_fiber : ∀ᵐ y ∂νY,
      (∀ x z : E, ((⟪x, z⟫ : ℝ) : EReal) ≤ φBar (x, y) + uBar (z, y)) ∧
      (∀ᵐ x ∂μ, φBar (x, y) ≠ ⊤ ∧ uBar (Tbar (x, y), y) ≠ ⊤ ∧
        (φBar (x, y)).toReal + (uBar (Tbar (x, y), y)).toReal = ⟪x, Tbar (x, y)⟫) := by
    filter_upwards [hqSel₀_ae, hqSel_ae] with y hy hq_eq
    rw [← hq_eq] at hy; refine ⟨hy.2.1, ?_⟩
    have h0 := (lintegral_eq_zero_iff ((measurable_fenchelDefectIntegrand d hTbar_meas).comp
      (measurable_const.prodMk measurable_id))).mp hy.2.2.1
    filter_upwards [h0] with x hx
    unfold fenchelDefectIntegrand at hx
    dsimp only [Function.comp_apply, Function.uncurry_apply_pair, id_eq, Pi.zero_apply] at hx
    split_ifs at hx with htop
    · exact absurd hx ENNReal.top_ne_zero
    · push Not at htop
      exact ⟨htop.1, htop.2, sub_eq_zero.mp (norm_le_zero_iff.mp (ENNReal.ofReal_eq_zero.mp hx))⟩
  have huBar_comp_ne : ∀ᵐ p ∂η, uBar (Tbar p, p.2) ≠ ⊤ :=
    ae_prod_of_ae_snd_fst
      (((huBar_meas.comp ((hTbar_meas.comp measurable_swap).prodMk measurable_fst))
        (measurableSet_singleton (⊤ : EReal))).compl)
      (hae_fiber.mono fun _ hy ↦ hy.2.mono fun _ hx ↦ hx.2.1)
  have huBar_ν_ne : ∀ᵐ p ∂ν, uBar p ≠ ⊤ := by
    rw [← hmp_bar.map_eq, ae_iff]; simp only [ne_eq, not_not]
    change (Measure.map (fun p : E × F ↦ (Tbar p, p.2)) η) (uBar ⁻¹' {⊤}) = 0
    rw [Measure.map_apply hmp_bar.measurable (huBar_meas (measurableSet_singleton (⊤ : EReal)))]
    have h0 := ae_iff.mp huBar_comp_ne; simp only [ne_eq, not_not] at h0; exact h0
  let mμ : E := ∫ x : E, x ∂μ
  let C_bound : F → ℝ := fun y ↦
    2 * ‖mμ‖ * ∫ z : E, ‖z‖ ∂(κ y) + ∫ x : E, ‖x‖ * ‖Tbar (x, y)‖ ∂μ + 1
  have hswap : ν.map Prod.swap = νY ⊗ₘ κ :=
    (compProd_map_condDistrib measurable_snd.aemeasurable measurable_fst.aemeasurable).symm
  have hC_int : Integrable C_bound νY := by
    have h1 : Integrable (fun y : F ↦ ∫ z : E, ‖z‖ ∂(κ y)) νY := by
      have h_norm : Integrable (fun q : F × E ↦ ‖q.2‖) (νY ⊗ₘ κ) := by
        rw [← hswap, integrable_map_measure measurable_snd.norm.aestronglyMeasurable
          measurable_swap.aemeasurable]
        exact (MemLp.integrable one_le_two hν_mem).norm
      simpa [Real.norm_of_nonneg (norm_nonneg _)] using
        (Measure.integrable_compProd_iff measurable_snd.norm.aestronglyMeasurable).mp h_norm |>.2
    have h2 : Integrable (fun y : F ↦ ∫ x : E, ‖x‖ * ‖Tbar (x, y)‖ ∂μ) νY := by
      have h_prod : Integrable (fun q : F × E ↦ ‖q.2‖ * ‖Tbar (q.2, q.1)‖) (νY.prod μ) := by
        have hsq1 := (memLp_two_iff_integrable_sq_norm
          measurable_fst.aestronglyMeasurable).mp hη_fst
        have hsq2 := (memLp_two_iff_integrable_sq_norm
          hTbar_meas.aestronglyMeasurable).mp hTbar_mem
        have hmul_int : Integrable (fun p : E × F ↦ ‖p.1‖ * ‖Tbar p‖) (μ.prod νY) :=
          (hsq1.add hsq2).mono' ((measurable_fst.norm.mul hTbar_meas.norm).aestronglyMeasurable)
            (Eventually.of_forall fun p ↦ by
              dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (by positivity)]
              nlinarith [sq_nonneg (‖p.1‖ - ‖Tbar p‖)])
        rw [← (Measure.measurePreserving_swap (μ := μ) (ν := νY)).map_eq]
        exact (integrable_map_measure ((measurable_snd.norm.mul (hTbar_meas.comp
          measurable_swap).norm).aestronglyMeasurable) measurable_swap.aemeasurable).mpr hmul_int
      exact h_prod.integral_prod_left
    exact ((h1.const_mul (2 * ‖mμ‖)).add h2).add (integrable_const 1)
  have huBar_ν_int : Integrable (fun p : E × F ↦ (uBar p).toReal) ν := by
    have hsel_both := hqSel₀_ae.and hqSel_ae
    have hm_swap : AEStronglyMeasurable (fun q : F × E ↦ (uBar (q.2, q.1)).toReal) (νY ⊗ₘ κ) :=
      (huBar_meas.comp measurable_swap).ereal_toReal.aestronglyMeasurable
    have h_swap_int : Integrable (fun q : F × E ↦ (uBar (q.2, q.1)).toReal) (νY ⊗ₘ κ) := by
      rw [Measure.integrable_compProd_iff hm_swap]
      refine ⟨hsel_both.mono fun y ⟨hy, hq_eq⟩ ↦ ?_, hC_int.mono'
        (StronglyMeasurable.integral_kernel_prod_right (κ := κ)
          (f := fun (y : F) (z : E) ↦ ‖(uBar (z, y)).toReal‖)
          ((huBar_meas.comp
            measurable_swap).ereal_toReal.norm.stronglyMeasurable)).measurable.aestronglyMeasurable
        (hsel_both.mono fun y ⟨hy, hq_eq⟩ ↦ ?_)⟩
      · rw [← hq_eq] at hy; dsimp only
        exact ⟨(huBar_meas.comp
          (measurable_id.prodMk measurable_const)).ereal_toReal.aestronglyMeasurable,
          lt_of_le_of_lt hy.2.2.2 ENNReal.ofReal_lt_top⟩
      · rw [← hq_eq] at hy; dsimp only
        have hm_y : AEStronglyMeasurable (fun x : E ↦ (uBar (x, y)).toReal) (κ y) :=
          (huBar_meas.comp
            (measurable_id.prodMk measurable_const)).ereal_toReal.aestronglyMeasurable
        have hC_nonneg : 0 ≤ C_bound y := by dsimp only [C_bound]; positivity
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
          integral_norm_eq_lintegral_eNorm hm_y]
        exact ENNReal.toReal_le_of_le_ofReal hC_nonneg hy.2.2.2
    rw [show ν = (νY ⊗ₘ κ).map Prod.swap by
        rw [← hswap, Measure.map_map measurable_swap measurable_swap]; simp,
      integrable_map_measure huBar_meas.ereal_toReal.aestronglyMeasurable
        measurable_swap.aemeasurable]
    exact h_swap_int
  have hφBar_η_ne : ∀ᵐ p ∂η, φBar p ≠ ⊤ := ae_prod_of_ae_snd_fst
    (((hφBar_meas.comp measurable_swap) (measurableSet_singleton (⊤ : EReal))).compl)
    (hae_fiber.mono fun _ hy ↦ hy.2.mono fun _ hx ↦ hx.1)
  have hae_eq_bar : ∀ᵐ p ∂η, (φBar p).toReal + (uBar (Tbar p, p.2)).toReal = ⟪p.1, Tbar p⟫ :=
    ae_prod_of_ae_snd_fst (measurableSet_eq_fun (continuous_add.measurable.comp
      (((hφBar_meas.comp measurable_swap).ereal_toReal).prodMk
        ((huBar_meas.comp ((hTbar_meas.comp measurable_swap).prodMk measurable_fst)).ereal_toReal)))
      (measurable_inner_pair measurable_snd (hTbar_meas.comp measurable_swap)))
      (hae_fiber.mono fun _ hy ↦ hy.2.mono fun _ hx ↦ hx.2.2)
  refine ⟨φBar, uBar, huBar_cconc, fun p ↦ evalAff_ne_bot _ p.1, hφBar_η_ne, huBar_comp_ne,
    huBar_ν_ne, huBar_ν_int, hae_eq_bar, fun T hT_meas ↦ ae_prod_of_ae_snd_fst
      (measurableSet_le (EReal.continuous_coe_iff.mpr (continuous_fst.inner continuous_snd)
        |>.measurable.comp (measurable_snd.prodMk (hT_meas.comp measurable_swap)))
        (measurable_ereal_add (hφBar_meas.comp measurable_swap)
          (huBar_meas.comp ((hT_meas.comp measurable_swap).prodMk measurable_fst))))
      (hae_fiber.mono fun y hy ↦ Eventually.of_forall fun x ↦ hy.1 x (T (x, y)))⟩

/-- **Sharp Repaired Theorem 1 (`\label{thm:conditioning}`, extended-real dual attainment)**:
Under the exact hypotheses of Theorem 1 (`MemLp Prod.fst 2 ν`, `MemLp id 2 η_X`, `η_X ≪ ρ`),
over extended-real convex potentials `u : E × F → EReal` (`IsCConcaveInXEReal u`, corresponding to
`f(x, y) = (1/2)‖x‖² - u(x, y)`):
1. Weak duality `infMapObjectiveEReal η ν u ≤ (supDualInfMapObjective η ν : EReal)` holds for
   every `u` with `IsCConcaveInXEReal u` that is `ν`-a.e. finite and `ν`-integrable.
2. There exist an extended-real potential `uBar : E × F → EReal` (`IsCConcaveInXEReal uBar`) and
   the conditional Brenier map `Tbar : E × F → E` such that `(uBar, Tbar)` attains the minimax
   value: `infMapObjectiveEReal η ν uBar = otObjectiveEReal η ν uBar Tbar =
   (supDualInfMapObjective η ν : EReal)`. -/
theorem conditioning_dual_attainment_ereal [FiniteDimensional ℝ E] [BorelSpace E]
    {ρ : Measure E} [ρ.IsAddHaarMeasure] {ν : Measure (E × F)} [IsProbabilityMeasure ν]
    (hν_mem : MemLp Prod.fst 2 ν) (η_X : ProbabilityMeasure E)
    (hη_mem : MemLp id 2 (η_X : Measure E)) (hη_ac : (η_X : Measure E) ≪ ρ) :
    (∀ u : E × F → EReal, IsCConcaveInXEReal u → (∀ᵐ p ∂ν, u p ≠ ⊤) →
      Integrable (fun p : E × F ↦ (u p).toReal) ν →
      infMapObjectiveEReal ((η_X : Measure E).prod (ν.map Prod.snd)) ν u ≤
        (supDualInfMapObjective ((η_X : Measure E).prod (ν.map Prod.snd)) ν : EReal)) ∧
    ∃ (uBar : E × F → EReal) (Tbar : E × F → E),
      IsCConcaveInXEReal uBar ∧ (∀ᵐ p ∂ν, uBar p ≠ ⊤) ∧
      Integrable (fun p : E × F ↦ (uBar p).toReal) ν ∧
      Measurable Tbar ∧ MemLp Tbar 2 ((η_X : Measure E).prod (ν.map Prod.snd)) ∧
      (∀ᵐ y ∂(ν.map Prod.snd),
        (η_X : Measure E).map (fun x ↦ Tbar (x, y)) = condDistrib Prod.fst Prod.snd ν y) ∧
      infMapObjectiveEReal ((η_X : Measure E).prod (ν.map Prod.snd)) ν uBar =
        (supDualInfMapObjective ((η_X : Measure E).prod (ν.map Prod.snd)) ν : EReal) ∧
      otObjectiveEReal ((η_X : Measure E).prod (ν.map Prod.snd)) ν uBar Tbar =
        (supDualInfMapObjective ((η_X : Measure E).prod (ν.map Prod.snd)) ν : EReal) := by
  let μ : Measure E := (η_X : Measure E); let νY : Measure F := ν.map Prod.snd
  let η : Measure (E × F) := μ.prod νY
  obtain ⟨hduality, Tbar, hTbar_meas, hTbar_mem, hae_res, _, _⟩ :=
    conditioning_minimax_duality (ρ := ρ) hν_mem η_X hη_mem hη_ac
  have hmp_bar := measurePreserving_transport_prod_local μ hTbar_meas (hae_res.mono fun _ h ↦ h.1)
  have hη_fst : MemLp Prod.fst 2 η := memLp_fst_prod_of_memLp_id hη_mem
  have hν_sq : Integrable (fun p : E × F ↦ (1 / 2 : ℝ) * ‖p.1‖ ^ 2) ν :=
    ((memLp_two_iff_integrable_sq_norm measurable_fst.aestronglyMeasurable).mp hν_mem).const_mul _
  have hη_sq : Integrable (fun p : E × F ↦ (1 / 2 : ℝ) * ‖p.1‖ ^ 2) η :=
    ((memLp_two_iff_integrable_sq_norm measurable_fst.aestronglyMeasurable).mp hη_fst).const_mul _
  have hTbar_sq : Integrable (fun p : E × F ↦ (1 / 2 : ℝ) * ‖Tbar p‖ ^ 2) η :=
    ((memLp_two_iff_integrable_sq_norm hTbar_meas.aestronglyMeasurable).mp hTbar_mem).const_mul _
  have hinner_bar : Integrable (fun p : E × F ↦ ⟪p.1, Tbar p⟫) η :=
    MemLp.integrable_inner hη_fst hTbar_mem
  have hval_Tbar : ∀ (u : E × F → EReal), (∀ᵐ p ∂ν, u p ≠ ⊤) →
      Integrable (fun p : E × F ↦ (u p).toReal) ν →
      otObjectiveEReal η ν u Tbar = (supDualInfMapObjective η ν : EReal) := by
    intro u hu_ne hu_int
    classical
    have hu_comp_int : Integrable (fun p : E × F ↦ (u (Tbar p, p.2)).toReal) η :=
      hmp_bar.integrable_comp_of_integrable hu_int
    have hcond : Measurable Tbar ∧ (∀ᵐ p ∂η, u (Tbar p, p.2) ≠ ⊤) ∧
        Integrable (fun p : E × F ↦
          (1 / 2 : ℝ) * ‖p.1‖ ^ 2 - ⟪p.1, Tbar p⟫ + (u (Tbar p, p.2)).toReal) η :=
      ⟨hTbar_meas, hmp_bar.quasiMeasurePreserving.ae hu_ne, (hη_sq.sub hinner_bar).add hu_comp_int⟩
    rw [otObjectiveEReal_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hcond hnot]
    congr 1
    have hcomp_eq : ∫ p : E × F, (u (Tbar p, p.2)).toReal ∂η = ∫ p : E × F, (u p).toReal ∂ν := by
      rw [← hmp_bar.map_eq,
        integral_map hmp_bar.measurable.aemeasurable (hmp_bar.map_eq.symm ▸ hu_int.1)]
    have hν_sq_eq : ∫ p : E × F, (1 / 2 : ℝ) * ‖p.1‖ ^ 2 ∂ν =
        ∫ p : E × F, (1 / 2 : ℝ) * ‖Tbar p‖ ^ 2 ∂η := by
      rw [← hmp_bar.map_eq,
        integral_map hmp_bar.measurable.aemeasurable (hmp_bar.map_eq.symm ▸ hν_sq.1)]
    have hquad_eq : ∫ p : E × F, (1 / 2 : ℝ) * ‖Tbar p‖ ^ 2 ∂η +
        (∫ p : E × F, (1 / 2 : ℝ) * ‖p.1‖ ^ 2 ∂η - ∫ p : E × F, ⟪p.1, Tbar p⟫ ∂η) =
        ∫ p : E × F, (1 / 2 : ℝ) * ‖Tbar p - p.1‖ ^ 2 ∂η := by
      have h1 := integral_add hTbar_sq (hη_sq.sub hinner_bar)
      have h2 := integral_sub hη_sq hinner_bar
      dsimp only [Pi.sub_apply] at h1
      have hid : ∀ p : E × F, (1 / 2 : ℝ) * ‖Tbar p‖ ^ 2 +
          ((1 / 2 : ℝ) * ‖p.1‖ ^ 2 - ⟪p.1, Tbar p⟫) = (1 / 2 : ℝ) * ‖Tbar p - p.1‖ ^ 2 := fun p ↦ by
        rw [norm_sub_sq_real, real_inner_comm]; ring
      simp_rw [hid] at h1; linarith
    have h_opt0 := (otObjective_conditional_brenier_eq η_X measurable_const
      (integrable_const (0 : ℝ)) hTbar_meas hTbar_mem hη_fst
      (hae_res.mono fun _ h ↦ h.1) (hae_res.mono fun _ h ↦ h.2)).2
    rw [otObjective_def] at h_opt0
    simp only [integral_const, smul_zero, zero_add, sub_zero] at h_opt0
    have hsub_int : Integrable (fun p : E × F ↦ (1 / 2 : ℝ) * ‖p.1‖ ^ 2 - ⟪p.1, Tbar p⟫) η :=
      hη_sq.sub hinner_bar
    rw [integral_sub hν_sq hu_int, integral_add hsub_int hu_comp_int,
      integral_sub hη_sq hinner_bar, hcomp_eq, hν_sq_eq]
    linarith [hquad_eq, h_opt0, hduality]
  have hweak : ∀ u : E × F → EReal, IsCConcaveInXEReal u → (∀ᵐ p ∂ν, u p ≠ ⊤) →
      Integrable (fun p : E × F ↦ (u p).toReal) ν →
      infMapObjectiveEReal η ν u ≤ (supDualInfMapObjective η ν : EReal) := fun u _ hu_ne hu_int ↦
    (iInf₂_le Tbar hTbar_meas).trans_eq (hval_Tbar u hu_ne hu_int)
  obtain ⟨φBar, uBar, huBar_cconc, hφBar_bot, hφBar_η_ne, huBar_comp_ne, huBar_ν_ne,
    huBar_ν_int, hae_eq_bar, hae_fy⟩ := brenier_dual_measurable_potentials (ρ := ρ) hν_mem η_X
    hη_mem hη_ac hTbar_meas hTbar_mem hae_res
  have hval_bar := hval_Tbar uBar huBar_ν_ne huBar_ν_int
  have hlower_T : ∀ (T : E × F → E), Measurable T →
      (supDualInfMapObjective η ν : EReal) ≤ otObjectiveEReal η ν uBar T := by
    intro T hT_meas
    classical
    rw [otObjectiveEReal_def]
    split_ifs with hcond
    · rw [← hval_bar, otObjectiveEReal_def,
        ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hTbar_meas, huBar_comp_ne,
          (hη_sq.sub hinner_bar).add (hmp_bar.integrable_comp_of_integrable huBar_ν_int)⟩ hnot,
        EReal.coe_le_coe_iff]
      have hae_le : ∀ᵐ p ∂η,
          (1 / 2 : ℝ) * ‖p.1‖ ^ 2 - ⟪p.1, Tbar p⟫ + (uBar (Tbar p, p.2)).toReal ≤
            (1 / 2 : ℝ) * ‖p.1‖ ^ 2 - ⟪p.1, T p⟫ + (uBar (T p, p.2)).toReal := by
        filter_upwards [hae_fy T hT_meas, hφBar_η_ne, hcond.2.1, hae_eq_bar] with
          p hfy_p hφ_ne hu_ne hbar_p
        rw [← EReal.coe_toReal hφ_ne (hφBar_bot p),
          ← EReal.coe_toReal hu_ne ((huBar_cconc p.2).2 (T p)),
          ← EReal.coe_add, EReal.coe_le_coe_iff] at hfy_p
        linarith
      have hint_le := integral_mono_ae
        ((hη_sq.sub hinner_bar).add (hmp_bar.integrable_comp_of_integrable huBar_ν_int))
        hcond.2.2 hae_le
      dsimp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply] at hint_le; linarith
    · exact le_top
  exact ⟨hweak, uBar, Tbar, huBar_cconc, huBar_ν_ne, huBar_ν_int, hTbar_meas, hTbar_mem,
    hae_res.mono fun _ h ↦ h.1,
    le_antisymm ((iInf₂_le Tbar hTbar_meas).trans_eq hval_bar) (le_iInf₂ hlower_T), hval_bar⟩

/-- **Explicit extended-real attainment in the Dirac target counterexample**:
For `η_X = 𝒩(0, 1)` and `ν = δ₀ ⊗ δ₀`, the indicator potential `uBar(x, y) = 0` for `x = 0` and
`+∞` for `x ≠ 0` (`IsCConcaveInXEReal uBar`) together with `Tbar(x, y) = 0` attains the dual
supremum `1 / 2`. -/
theorem dirac_target_dual_attained_ereal :
    let η_X : ProbabilityMeasure ℝ := stdGaussianProb
    let ν : Measure (ℝ × ℝ) := (Measure.dirac (0 : ℝ)).prod (Measure.dirac (0 : ℝ))
    let η : Measure (ℝ × ℝ) := (η_X : Measure ℝ).prod (ν.map Prod.snd)
    let uBar : ℝ × ℝ → EReal := fun p ↦ if p.1 = 0 then 0 else ⊤
    let Tbar : ℝ × ℝ → ℝ := fun _ ↦ 0
    IsCConcaveInXEReal uBar ∧
    otObjectiveEReal η ν uBar Tbar = ((1 / 2 : ℝ) : EReal) ∧
    infMapObjectiveEReal η ν uBar = (supDualInfMapObjective η ν : EReal) := by
  dsimp only
  set η_X : ProbabilityMeasure ℝ := stdGaussianProb; set μ : Measure ℝ := (η_X : Measure ℝ)
  set ν : Measure (ℝ × ℝ) := (Measure.dirac (0 : ℝ)).prod (Measure.dirac (0 : ℝ))
  set η : Measure (ℝ × ℝ) := μ.prod (ν.map Prod.snd)
  set uBar : ℝ × ℝ → EReal := fun p ↦ if p.1 = 0 then 0 else ⊤; set Tbar : ℝ × ℝ → ℝ := fun _ ↦ 0
  have hν_eq : ν = Measure.dirac ((0 : ℝ), (0 : ℝ)) := Measure.dirac_prod_dirac
  have hη_eq : η = μ.prod (Measure.dirac (0 : ℝ)) := by simp [η, ν, Measure.map_snd_prod]
  have hu_cconc : IsCConcaveInXEReal uBar := fun y ↦ ⟨fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ by
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, uBar] at hp₁ hp₂ ⊢
    by_cases hx₁ : p₁.1 = 0 <;> by_cases hx₂ : p₂.1 = 0
    · simp only [hx₁, hx₂, mul_zero, add_zero, ↓reduceIte, EReal.coe_nonneg] at hp₁ hp₂ ⊢; nlinarith
    · simp [hx₂] at hp₂
    · simp [hx₁] at hp₁
    · simp [hx₁] at hp₁, fun x ↦ by dsimp only [uBar]; split_ifs <;> simp⟩
  have hsq_fst : Integrable (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 ^ 2) η := by
    rw [hη_eq]; simpa [sq_abs] using (((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp
      memLp_id_stdGaussianProb).const_mul (1 / 2)).comp_fst (Measure.dirac (0 : ℝ))
  have hcond_bar : Measurable Tbar ∧ (∀ᵐ p ∂η, uBar (Tbar p, p.2) ≠ ⊤) ∧
      Integrable (fun p : ℝ × ℝ ↦
        (1 / 2 : ℝ) * ‖p.1‖ ^ 2 - ⟪p.1, Tbar p⟫ + (uBar (Tbar p, p.2)).toReal) η :=
    ⟨measurable_const, Eventually.of_forall fun p ↦ by simp [Tbar, uBar],
      (show (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * ‖p.1‖ ^ 2 - ⟪p.1, Tbar p⟫ +
        (uBar (Tbar p, p.2)).toReal) = fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 ^ 2 by
        ext p; simp [Tbar, uBar, sq_abs]) ▸ hsq_fst⟩
  have hobj_Tbar : otObjectiveEReal η ν uBar Tbar = ((1 / 2 : ℝ) : EReal) := by
    classical
    rw [otObjectiveEReal_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hcond_bar hnot, hν_eq,
      integral_dirac, hη_eq, integral_prod _ (hη_eq ▸ hcond_bar.2.2)]
    simp [Tbar, uBar, μ, η_X, integral_const_mul, integral_sq_stdGaussianProb]
  have hinf_eq : infMapObjectiveEReal η ν uBar = ((1 / 2 : ℝ) : EReal) := by
    rw [infMapObjectiveEReal_def]
    refine le_antisymm ((iInf₂_le Tbar measurable_const).trans_eq hobj_Tbar) (le_iInf₂ fun T _ ↦ ?_)
    classical
    rw [← hobj_Tbar, otObjectiveEReal_def, otObjectiveEReal_def,
      ite_eq_left_iff.mpr fun hnot ↦ absurd hcond_bar hnot]
    split_ifs with hcond
    · rw [EReal.coe_le_coe_iff, hν_eq, integral_dirac, hη_eq,
        integral_prod _ (hη_eq ▸ hcond_bar.2.2), integral_prod _ (hη_eq ▸ hcond.2.2)]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        uBar, Tbar, ↓reduceIte, EReal.toReal_zero, sub_self, integral_dirac, zero_add,
        inner_zero_right, add_zero, Real.norm_eq_abs, sq_abs]
      have hae_T : ∀ᵐ x ∂μ, T (x, 0) = 0 := by
        have h1 : ∀ᵐ p ∂(μ.prod (Measure.dirac (0 : ℝ))), uBar (T p, p.2) ≠ ⊤ := hη_eq ▸ hcond.2.1
        rw [Measure.prod_dirac] at h1; dsimp only [uBar] at h1
        exact ((ae_map_iff (measurable_id'.prodMk measurable_const).aemeasurable
          (measurableSet_eq_fun (Measurable.ite (measurableSet_eq_fun hcond.1 measurable_const)
            measurable_const measurable_const) measurable_const).compl).mp h1).mono fun x hx ↦ by
          change (if T (x, 0) = 0 then (0 : EReal) else ⊤) ≠ ⊤ at hx
          split_ifs at hx with h0 <;> simp at hx; exact h0
      exact le_of_eq (integral_congr_ae (hae_T.mono fun x hx ↦ by simp [hx]))
    · exact le_top
  exact ⟨hu_cconc, hobj_Tbar, hinf_eq.trans
    (congrArg ((↑) : ℝ → EReal) counterexample_real_potential_nonattainment.2.1.symm)⟩
end ExtendedRealAttainment
end Papers.arxiv_2403_15630
